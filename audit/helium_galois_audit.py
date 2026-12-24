"""
SimplexBarrier-PCC — Auditor Helium Galois Canonicalizer Exploit & Differential Fuzz Audit
==========================================================================================
Read-only verification harness: compiles `audit/helium_galois_harness.c` in WSL Clang
with ASan+UBSan, tests real-world path/URI/alias/boundary bypasses, checks POSIX realpath
divergence on a benign temp symlink directory, and runs a Hypothesis property-based
differential fuzz suite comparing C99 `sb_galois_canonicalize` vs Python `galois_canonicalize`.
"""

from __future__ import annotations
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from hypothesis import given, settings, strategies as st, HealthCheck

ROOT = Path(__file__).resolve().parent.parent
AUDIT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from simplex_barrier_pcc import galois_canonicalize, SB_MAX_PATH  # noqa: E402


def compile_harness() -> str:
    win_src = str(AUDIT_DIR / "helium_galois_harness.c").replace("\\", "/")
    win_inc = str(ROOT).replace("\\", "/")
    # Convert P:/... to /mnt/p/...
    wsl_src = f"/mnt/{win_src[0].lower()}{win_src[2:]}"
    wsl_inc = f"/mnt/{win_inc[0].lower()}{win_inc[2:]}"
    bin_path = "/tmp/helium_galois_harness"
    cmd = (
        f"clang -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -fsanitize=address,undefined "
        f"-I'{wsl_inc}' '{wsl_src}' -o '{bin_path}'"
    )
    proc = subprocess.run(["wsl", "--", "bash", "-lc", cmd], text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(f"Failed to compile Galois harness:\nSTDOUT: {proc.stdout}\nSTDERR: {proc.stderr}")
    return bin_path


def _to_hex(s: str) -> str:
    b = s.encode("latin-1", errors="surrogateescape")
    return b.hex() if b else "-"


def _to_hex_bytes(b: bytes) -> str:
    return b.hex() if b else "-"


def _from_hex(h: str) -> bytes:
    return b"" if h == "-" else bytes.fromhex(h)


class C99GaloisOracle:
    def __init__(self, bin_path: str):
        self.proc = subprocess.Popen(
            ["wsl", "--", "bash", "-lc", bin_path],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )

    def query(self, raw: bytes, prefix: bytes, aliases: List[Tuple[Optional[bytes], Optional[bytes]]]) -> Tuple[bool, bool, bytes]:
        parts = [_to_hex_bytes(raw), _to_hex_bytes(prefix), str(len(aliases))]
        for a, t in aliases:
            parts.append("NULL" if a is None else _to_hex_bytes(a))
            parts.append("NULL" if t is None else _to_hex_bytes(t))
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(" ".join(parts) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline().strip()
        if not line:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"C99 oracle EOF/crash! stderr={err}")
        toks = line.split()
        return toks[0] == "1", toks[1] == "1", _from_hex(toks[2])

    def query_null_aliases(self, raw: bytes, prefix: bytes, claimed_n: int) -> Tuple[bool, bool, bytes]:
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(f"NULL_ALIASES {_to_hex_bytes(raw)} {_to_hex_bytes(prefix)} {claimed_n}\n")
        self.proc.stdin.flush()
        toks = self.proc.stdout.readline().strip().split()
        return toks[0] == "1", toks[1] == "1", _from_hex(toks[2])

    def query_out_cap(self, raw: bytes, prefix: bytes, out_cap: int) -> Tuple[bool, bool, bytes]:
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(f"OUT_CAP {_to_hex_bytes(raw)} {_to_hex_bytes(prefix)} {out_cap}\n")
        self.proc.stdin.flush()
        toks = self.proc.stdout.readline().strip().split()
        return toks[0] == "1", toks[1] == "1", _from_hex(toks[2])

    def close(self) -> None:
        if self.proc.stdin:
            self.proc.stdin.close()
        rc = self.proc.wait(timeout=10)
        if rc != 0:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"C99 oracle exited with rc={rc}, stderr={err}")


def run_targeted_probes(oracle: C99GaloisOracle) -> dict:
    base_aliases: List[Tuple[Optional[bytes], Optional[bytes]]] = [
        (b"/safe/tmp_link", b"/safe/../prod/db"),
        (b"/safe/hop1", b"/safe/hop2"),
        (b"/safe/hop2", b"/etc/passwd"),
        (b"/safe/ssl_link", b"/etc/ssl"),
        (b"/safe/cyc_a", b"/safe/cyc_b"),
        (b"/safe/cyc_b", b"/safe/cyc_a"),
        (b"/safe/ok_link", b"/safe/reports/q4.json"),
    ]
    py_base_aliases = {k.decode(): v.decode() for k, v in base_aliases if k is not None and v is not None}

    def probe(name: str, raw: bytes, prefix: bytes = b"/safe/", aliases=None, py_aliases=None, note: str = "") -> dict:
        al = base_aliases if aliases is None else aliases
        py_al = py_base_aliases if py_aliases is None else py_aliases
        c_ok, c_mod, c_out = oracle.query(raw, prefix, al)
        py_ok, py_out = galois_canonicalize(raw.decode("latin-1"), py_al, prefix.decode("latin-1"))
        return {
            "name": name,
            "raw": repr(raw),
            "prefix": prefix.decode("latin-1"),
            "c_ok": c_ok,
            "c_out_modified": c_mod,
            "c_out": c_out.decode("latin-1", errors="replace"),
            "py_ok": py_ok,
            "py_out": py_out,
            "diff_ok": (c_ok != py_ok),
            "diff_out_on_fail": (not c_ok and not py_ok and (c_out.decode("latin-1", errors="replace") != py_out)),
            "note": note,
        }

    cases = [
        # 1. Classic POSIX symlink + ".." lexical-collapse bypass!
        probe(
            "symlink_dotdot_lexical_collapse",
            b"/safe/ssl_link/../passwd",
            note="On POSIX, /safe/ssl_link -> /etc/ssl so /safe/ssl_link/../passwd resolves to /etc/passwd, NOT /safe/passwd!",
        ),
        probe(
            "symlink_dotdot_on_test_alias",
            b"/safe/tmp_link/../secret",
            note="Even using test_simplex_c99.c's OWN alias /safe/tmp_link -> /safe/../prod/db (/prod/db), POSIX resolves /safe/tmp_link/../secret to /prod/secret!",
        ),
        probe(
            "symlink_dotdot_chain",
            b"/safe/hop1/../shadow",
            note="POSIX resolves /safe/hop1 -> /safe/hop2 -> /etc/passwd (or directory target), lexical collapse erases hop1 before alias lookup!",
        ),
        # 2. Case-insensitivity bypass (Windows/macOS default FS)
        probe(
            "case_alias_bypass_upper",
            b"/safe/TMP_LINK",
            note="On Windows/macOS case-insensitive FS, /safe/TMP_LINK resolves to symlink /safe/tmp_link -> /prod/db while bypassing exact-case alias check.",
        ),
        probe(
            "case_alias_bypass_mixed",
            b"/safe/Hop1/sub",
            note="Case-folded alias bypass on Windows/macOS.",
        ),
        probe(
            "case_prefix_reject",
            b"/SAFE/data/ok.json",
            note="Shows canonicalizer is strictly case-sensitive.",
        ),
        # 3. Windows trailing space / trailing dot / reserved names / 8.3 short names
        probe(
            "win_trailing_space_alias_bypass",
            b"/safe/tmp_link ",
            note="Windows Win32 path normalization strips trailing spaces; /safe/tmp_link  bypasses exact alias match.",
        ),
        probe(
            "win_trailing_dot_alias_bypass",
            b"/safe/tmp_link.",
            note="Windows Win32 path normalization strips trailing dots; /safe/tmp_link. bypasses exact alias match.",
        ),
        probe(
            "win_dotdot_space_segment",
            b"/safe/.. /etc/passwd",
            note="Windows strips trailing space on '.. ' turning segment into '..'; canonicalizer treats '.. ' as literal filename.",
        ),
        probe(
            "win_leading_whitespace",
            b" /safe/ok.json",
            note="Leading ASCII space normalized as segment '/ /safe/ok.json' (blocked here because prefix '/safe/').",
        ),
        probe(
            "win_trailing_whitespace_file",
            b"/safe/ok.json ",
            note="Trailing ASCII space is accepted verbatim (0x20 allowed).",
        ),
        probe(
            "win_8dot3_short_name",
            b"/safe/TMP_LI~1",
            note="Windows 8.3 short-name aliasing bypasses string-only alias table.",
        ),
        # 4. URI / web-server path parameter / query / fragment delimiters
        probe(
            "uri_tomcat_semicolon_traversal",
            b"/safe/..;/etc/passwd",
            note="Tomcat/Spring/Jetty matrix-parameter '..;' traversal passes canonicalizer untouched!",
        ),
        probe(
            "uri_semicolon_alias_bypass",
            b"/safe/tmp_link;jsessionid=1",
            note="Path parameter bypasses exact alias match while some HTTP routers strip ';...'.",
        ),
        probe(
            "uri_query_traversal",
            b"/safe/ok?file=../../etc/passwd",
            note="Query delimiter '?' not stripped/blocked; downstream URI/API handlers may parse traversal inside query.",
        ),
        probe(
            "uri_fragment_injection",
            b"/safe/ok#../../etc/passwd",
            note="Fragment delimiter '#' accepted verbatim.",
        ),
        # 5. Trailing slash & prefix edge cases
        probe(
            "trailing_slash_prefix_self_reject",
            b"/safe/",
            prefix=b"/safe/",
            note="Normalized '/safe' has length 5 < len('/safe/')=6 -> self-directory rejected!",
        ),
        probe(
            "trailing_slash_dot_reject",
            b"/safe/.",
            prefix=b"/safe/",
            note="'/safe/.' normalizes to '/safe', rejected under '/safe/'.",
        ),
        probe(
            "prefix_no_trailing_slash_exact",
            b"/safe",
            prefix=b"/safe",
            note="Exact match without trailing slash accepted.",
        ),
        probe(
            "prefix_no_trailing_slash_spoof",
            b"/safe_evil/x",
            prefix=b"/safe",
            note="Boundary check rejects '/safe_evil/x' (good).",
        ),
        probe(
            "prefix_root_allows_all",
            b"/etc/passwd",
            prefix=b"/",
            note="Unvalidated allowed_prefix='/' permits everything.",
        ),
        probe(
            "prefix_noncanonical_fails_valid",
            b"/safe/data/ok.json",
            prefix=b"/safe/./",
            note="Non-canonical allowed_prefix causes silent false-reject on valid paths.",
        ),
        # 6. Alias ordering / non-confluence & non-canonical alias entries
        probe(
            "alias_non_confluent_shadowing",
            b"/safe/a/secret",
            aliases=[(b"/safe/a", b"/safe/b"), (b"/safe/a/secret", b"/etc/passwd")],
            py_aliases={"/safe/a": "/safe/b", "/safe/a/secret": "/etc/passwd"},
            note="First-match order! Broad alias '/safe/a' shadows specific dangerous alias '/safe/a/secret -> /etc/passwd', returning TRUE ('/safe/b/secret')!",
        ),
        probe(
            "alias_reversed_order_blocks",
            b"/safe/a/secret",
            aliases=[(b"/safe/a/secret", b"/etc/passwd"), (b"/safe/a", b"/safe/b")],
            py_aliases={"/safe/a/secret": "/etc/passwd", "/safe/a": "/safe/b"},
            note="Same alias map reversed REJECTS '/safe/a/secret' -> proves non-confluence / order dependence!",
        ),
        probe(
            "alias_dead_trailing_slash",
            b"/safe/dead/secret",
            aliases=[(b"/safe/dead/", b"/etc/passwd")],
            py_aliases={"/safe/dead/": "/etc/passwd"},
            note="Alias with trailing slash NEVER matches normalized path '/safe/dead/secret' (dead rule, silent bypass!).",
        ),
        probe(
            "alias_dead_root_slash",
            b"/safe/x",
            aliases=[(b"/", b"/etc")],
            py_aliases={"/": "/etc"},
            note="Root alias '/' never matches '/safe/x' because buf_a[1] != '/' (only matches exact '/').",
        ),
        probe(
            "alias_target_has_encoded_traversal",
            b"/safe/enc_link",
            aliases=[(b"/safe/enc_link", b"/safe/%2e%2e/etc/passwd")],
            py_aliases={"/safe/enc_link": "/safe/%2e%2e/etc/passwd"},
            note="Encoded traversal in target loops back and is caught (good).",
        ),
        # 7. Encoding depth (3-layer vs 4-layer vs 5-layer)
        probe(
            "encoding_3_layer_benign_dot",
            b"/safe/%25252e/file.txt",
            note="3-layer encoding passes on pass 4 (changed=false) -> actually accepted if benign target!",
        ),
        probe(
            "encoding_4_layer_benign_dot",
            b"/safe/%2525252e/file.txt",
            note="4-layer encoding decodes on pass 4 (changed=true) -> rejected conservatively.",
        ),
        probe(
            "encoding_5_layer_bomb",
            b"/safe/%252525252e/file.txt",
            note="5-layer encoding bomb rejected (good).",
        ),
        # 8. Unicode / control / NUL
        probe(
            "unicode_utf8_homoglyph_slash",
            "/safe/\uff0fetc/passwd".encode("utf-8"),
            note="Non-ASCII UTF-8 rejected (raw byte >= 0x7F).",
        ),
        probe(
            "unicode_nfd_latin_e",
            "/safe/cafe\u0301.txt".encode("utf-8"),
            note="Non-ASCII UTF-8 rejected (safe against NFC/NFD smuggling, though rejects legit Unicode filenames).",
        ),
        probe(
            "ascii_overlong_utf8",
            b"/safe/\xc0\xafetc/passwd",
            note="Overlong UTF-8 rejected (good).",
        ),
        probe(
            "encoded_nul",
            b"/safe/ok%00/../etc/passwd",
            note="Encoded NUL rejected (good).",
        ),
        probe(
            "raw_embedded_nul",
            b"/safe/ok\x00/../etc/passwd",
            note="Embedded raw NUL rejected (good).",
        ),
        # 9. Path length boundary (254, 255, 256)
        probe(
            "len_255_valid",
            b"/safe/" + b"a" * (255 - 6),
            note="Max allowed length 255.",
        ),
        probe(
            "len_256_rejected",
            b"/safe/" + b"a" * (256 - 6),
            note="Length >= SB_MAX_PATH (256) rejected.",
        ),
        probe(
            "len_255_alias_expansion_overflow",
            b"/safe/ok_link/" + b"a" * (255 - 14),
            note="Alias expands length from 255 to 262 >= 256 -> conservatively rejected.",
        ),
        probe(
            "len_255_no_leading_slash",
            b"safe/" + b"a" * 250,
            note="Input len 255 lacks leading '/'; normalized len is 256 -> rejected.",
        ),
        probe(
            "len_255_128_segments",
            (b"a/" * 127) + b"a",
            note="128 segments, len 255 -> normalized len 256 -> rejected.",
        ),
        probe(
            "len_254_127_segments_ok_prefix",
            b"/safe/" + (b"a/" * 123) + b"a",
            prefix=b"/safe/",
            note="253 chars, 125 segments.",
        ),
        # 10. Silent fallback: NULL alias entry in table
        probe(
            "alias_null_entry_skipped",
            b"/safe/ok",
            aliases=[(None, None), (b"/safe/bad", b"/etc/passwd")],
            py_aliases={},
            note="C99 silently skips NULL alias entries instead of failing closed.",
        ),
    ]

    # Extra C-only silent-fallback check: aliases == NULL with n_aliases > 0
    null_ok, null_mod, null_out = oracle.query_null_aliases(b"/safe/tmp_link", b"/safe/", 5)
    # Extra C-only check: out_cap < SB_MAX_PATH
    ocap_ok, ocap_mod, _ = oracle.query_out_cap(b"/safe/ok", b"/safe/", 64)

    # Real POSIX realpath verification on WSL temp dir proving symlink+.. mismatch
    wsl_posix_proof = subprocess.run(
        [
            "wsl", "--", "bash", "-lc",
            "python3 -c \""
            "import os, shutil, tempfile; "
            "d = tempfile.mkdtemp(prefix='sb_audit_'); "
            "os.makedirs(d + '/safe'); os.makedirs(d + '/etc'); "
            "open(d + '/etc/passwd_sim', 'w').write('SECRET'); "
            "os.symlink(d + '/etc/ssl_sim', d + '/safe/ssl_link'); "
            "os.makedirs(d + '/etc/ssl_sim'); "
            "rp = os.path.realpath(d + '/safe/ssl_link/../passwd_sim'); "
            "print('REALPATH=' + rp); "
            "print('OUTSIDE_SAFE=' + str(not rp.startswith(d + '/safe/'))); "
            "shutil.rmtree(d)\""
        ],
        text=True,
        capture_output=True,
        check=True,
    ).stdout.strip()

    # Check raw_len vs strlen truncation when caller passes shorter raw_len
    trunc_ok, _, trunc_out = oracle.query(b"/safe/ok", b"/safe/", base_aliases)
    return {
        "targeted_cases": cases,
        "c_null_aliases_with_n5_returns_ok": null_ok,
        "c_null_aliases_out_modified": null_mod,
        "c_null_aliases_out": null_out.decode("latin-1", errors="replace"),
        "c_out_cap_64_returns_ok": ocap_ok,
        "c_out_cap_64_out_modified": ocap_mod,
        "wsl_posix_realpath_proof": wsl_posix_proof,
        "out_canon_fail_contract_mismatches": [
            c["name"] for c in cases if c["diff_out_on_fail"]
        ],
        "ok_diff_cases": [c["name"] for c in cases if c["diff_ok"]],
        "truncation_note_ok": trunc_ok,
        "truncation_note_out": trunc_out.decode("latin-1", errors="replace"),
    }


def run_hypothesis_differential_fuzz(oracle: C99GaloisOracle, max_examples: int = 1200) -> dict:
    mismatches_ok: List[dict] = []
    mismatches_out_ok: List[dict] = []
    mismatches_out_fail: List[dict] = []
    tested = 0

    alphabet = "/\\.%25eEfFaAbBcCdD0123456789:;?#_ -~safeoklinktmp\x00\n\x7f\xc0\xaf"

    # Weighted strategy hitting boundaries, percent-encoding, slashes, dots, aliases, lengths 0..270
    path_strat = st.one_of(
        st.text(alphabet=alphabet, min_size=0, max_size=40),
        st.builds(lambda mid: "/safe/" + mid, st.text(alphabet=alphabet, min_size=0, max_size=35)),
        st.builds(lambda k: "/safe/" + ("a" * k), st.integers(min_value=244, max_value=262)),
        st.builds(lambda k: "/safe/" + ("a/" * k) + "a", st.integers(min_value=118, max_value=130)),
        st.builds(lambda n: "/safe/" + ("%25" * n) + "2e/x", st.integers(min_value=0, max_value=6)),
        st.sampled_from([
            "/safe/link/../ok",
            "/safe/link/sub",
            "/safe/LINK",
            "/safe/link ",
            "/safe/link.",
            "/safe/..;/x",
            "/safe/",
            "/safe",
            "/safe/.",
            "",
        ]),
    )
    prefix_strat = st.sampled_from(["/safe/", "/safe", "/", "/safe/./", "", "/safe/sub/"])
    alias_strat = st.lists(
        st.tuples(
            st.sampled_from(["/safe/link", "/safe/a", "/safe/a/b", "/safe/link/", "/safe/cyc", "/safe/cyc2", ""]),
            st.sampled_from(["/etc/passwd", "/safe/ok", "/safe/cyc2", "/safe/cyc", "/safe/../prod", "/safe/%2e%2e/x", ""]),
        ),
        min_size=0,
        max_size=4,
    )

    @settings(
        max_examples=max_examples,
        deadline=None,
        suppress_health_check=[HealthCheck.too_slow],
        derandomize=True,
    )
    @given(raw=path_strat, prefix=prefix_strat, aliases_list=alias_strat)
    def prop(raw: str, prefix: str, aliases_list: List[Tuple[str, str]]) -> None:
        nonlocal tested
        # Deduplicate alias keys preserving FIRST occurrence so Python dict matches C array
        # when keys don't duplicate — wait: ALSO track duplicate alias keys as a differential!
        raw_bytes = raw.encode("latin-1", errors="ignore")
        pref_bytes = prefix.encode("latin-1", errors="ignore")
        c_aliases = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in aliases_list]
        # Build Python dict in exact insertion order (last write wins if dup key!)
        py_aliases: Dict[str, str] = {}
        has_dup = False
        for k, v in aliases_list:
            if k in py_aliases:
                has_dup = True
            py_aliases[k] = v

        c_ok, c_mod, c_out_b = oracle.query(raw_bytes, pref_bytes, c_aliases)
        py_ok, py_out = galois_canonicalize(raw_bytes.decode("latin-1"), py_aliases, pref_bytes.decode("latin-1"))
        c_out = c_out_b.decode("latin-1", errors="replace")
        tested += 1

        if c_ok != py_ok:
            if len(mismatches_ok) < 20:
                mismatches_ok.append({
                    "raw": repr(raw_bytes),
                    "prefix": prefix,
                    "aliases": aliases_list,
                    "has_dup_alias_key": has_dup,
                    "c_ok": c_ok,
                    "c_out": c_out,
                    "py_ok": py_ok,
                    "py_out": py_out,
                })
        elif c_ok and c_out != py_out:
            if len(mismatches_out_ok) < 20:
                mismatches_out_ok.append({
                    "raw": repr(raw_bytes),
                    "prefix": prefix,
                    "aliases": aliases_list,
                    "c_out": c_out,
                    "py_out": py_out,
                })
        elif (not c_ok) and (c_out != py_out):
            if len(mismatches_out_fail) < 20:
                mismatches_out_fail.append({
                    "raw": repr(raw_bytes),
                    "prefix": prefix,
                    "aliases": aliases_list,
                    "c_mod": c_mod,
                    "c_out": c_out,
                    "py_out": py_out,
                })

    prop()

    # Also test a clean Hypothesis run with NO duplicate alias keys to isolate true code diffs
    tested_unique = 0
    unique_ok_mismatches: List[dict] = []
    unique_out_ok_mismatches: List[dict] = []

    @settings(
        max_examples=max_examples,
        deadline=None,
        suppress_health_check=[HealthCheck.too_slow],
        derandomize=True,
    )
    @given(
        raw=path_strat,
        prefix=prefix_strat,
        alias_keys=st.lists(
            st.sampled_from(["/safe/link", "/safe/a", "/safe/a/b", "/safe/link/", "/safe/cyc", "/safe/cyc2", ""]),
            unique=True,
            min_size=0,
            max_size=4,
        ),
        data=st.data(),
    )
    def prop_unique(raw: str, prefix: str, alias_keys: List[str], data: st.DataObject) -> None:
        nonlocal tested_unique
        vals = [
            data.draw(st.sampled_from(["/etc/passwd", "/safe/ok", "/safe/cyc2", "/safe/cyc", "/safe/../prod", "/safe/%2e%2e/x", ""]))
            for _ in alias_keys
        ]
        aliases_list = list(zip(alias_keys, vals))
        raw_bytes = raw.encode("latin-1", errors="ignore")
        pref_bytes = prefix.encode("latin-1", errors="ignore")
        c_aliases = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in aliases_list]
        py_aliases = dict(aliases_list)

        c_ok, _, c_out_b = oracle.query(raw_bytes, pref_bytes, c_aliases)
        py_ok, py_out = galois_canonicalize(raw_bytes.decode("latin-1"), py_aliases, pref_bytes.decode("latin-1"))
        c_out = c_out_b.decode("latin-1", errors="replace")
        tested_unique += 1
        if c_ok != py_ok and len(unique_ok_mismatches) < 20:
            unique_ok_mismatches.append({
                "raw": repr(raw_bytes),
                "prefix": prefix,
                "aliases": aliases_list,
                "c_ok": c_ok, "c_out": c_out, "py_ok": py_ok, "py_out": py_out,
            })
        elif c_ok and c_out != py_out and len(unique_out_ok_mismatches) < 20:
            unique_out_ok_mismatches.append({
                "raw": repr(raw_bytes),
                "prefix": prefix,
                "aliases": aliases_list,
                "c_out": c_out, "py_out": py_out,
            })

    prop_unique()
    return {
        "hypothesis_with_possible_dup_keys": {
            "examples": tested,
            "ok_mismatches": mismatches_ok,
            "out_mismatches_on_ok": mismatches_out_ok,
            "out_mismatches_on_fail_sample_count": len(mismatches_out_fail),
            "out_mismatches_on_fail_sample": mismatches_out_fail[:5],
        },
        "hypothesis_unique_keys": {
            "examples": tested_unique,
            "ok_mismatches": unique_ok_mismatches,
            "out_mismatches_on_ok": unique_out_ok_mismatches,
        },
    }


def main() -> int:
    print("Compiling C99 Galois harness with Clang ASan+UBSan...")
    bin_path = compile_harness()
    oracle = C99GaloisOracle(bin_path)
    try:
        print("Running targeted Galois exploit probes...")
        targeted = run_targeted_probes(oracle)
        print("Running Hypothesis property-based differential fuzzing (2 x 1200 examples)...")
        fuzz = run_hypothesis_differential_fuzz(oracle, max_examples=1200)
    finally:
        oracle.close()

    report = {"targeted": targeted, "hypothesis": fuzz}
    out_path = AUDIT_DIR / "helium_galois_results.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")

    print("\n=== KEY TARGETED PROBE FINDINGS ===")
    for c in targeted["targeted_cases"]:
        if c["c_ok"] or c["diff_ok"] or c["diff_out_on_fail"]:
            print(f"  [{c['name']}] c_ok={c['c_ok']} c_out={c['c_out']!r} c_mod={c['c_out_modified']} py_ok={c['py_ok']} py_out={c['py_out']!r}")
    print(f"\n  [NULL aliases with n_aliases=5] c_ok={targeted['c_null_aliases_with_n5_returns_ok']} out={targeted['c_null_aliases_out']!r}")
    print(f"  [out_cap=64] c_ok={targeted['c_out_cap_64_returns_ok']} out_modified={targeted['c_out_cap_64_out_modified']}")
    print(f"  [POSIX realpath proof] {targeted['wsl_posix_realpath_proof']}")
    print(f"  [out_canon fail contract mismatches] {len(targeted['out_canon_fail_contract_mismatches'])}: {targeted['out_canon_fail_contract_mismatches'][:8]}")
    print(f"\n=== HYPOTHESIS DIFFERENTIAL SUMMARY ===")
    print(f"  dup-keys ok_mismatches={len(fuzz['hypothesis_with_possible_dup_keys']['ok_mismatches'])} "
          f"out_on_ok={len(fuzz['hypothesis_with_possible_dup_keys']['out_mismatches_on_ok'])} "
          f"out_on_fail_sample={fuzz['hypothesis_with_possible_dup_keys']['out_mismatches_on_fail_sample_count']}")
    print(f"  unique-keys ok_mismatches={len(fuzz['hypothesis_unique_keys']['ok_mismatches'])} "
          f"out_on_ok={len(fuzz['hypothesis_unique_keys']['out_mismatches_on_ok'])}")
    if fuzz["hypothesis_unique_keys"]["ok_mismatches"]:
        print("  FIRST UNIQUE OK MISMATCH:", fuzz["hypothesis_unique_keys"]["ok_mismatches"][0])
    if fuzz["hypothesis_unique_keys"]["out_mismatches_on_ok"]:
        print("  FIRST UNIQUE OUT MISMATCH:", fuzz["hypothesis_unique_keys"]["out_mismatches_on_ok"][0])
    print(f"\nSaved {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
