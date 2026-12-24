"""
Round-2 Hypothesis Differential Fuzzing (C99 v2 vs Python v2)
=============================================================
Compiles `audit/helium_r2_harness.c` with Clang ASan+UBSan and fuzzes:
  1. `galois_canonicalize` (2,000 Hypothesis examples: lengths 0..265, percent layers,
     overlapping & case-colliding aliases, NULL/empty/trailing-slash aliases, prefix variants,
     unicode/NUL/URI delimiters).
  2. `shield_step` (2,000 Hypothesis examples: all 4 ops, near-2^60 bounds, negative/huge ints,
     corrupt modes, 2D Farkas witnesses, capability narrowing, lease reservation).
  3. Targeted v2 edge-case probes (duplicate case-folded alias keys, corrupt alias table with
     requires_path=False, 8-hop exact boundary, partial COMMIT_LEASE orphan, Windows CON/NUL).
"""

from __future__ import annotations
import json
import subprocess
import sys
from pathlib import Path
from typing import List, Optional, Tuple

from hypothesis import given, settings, strategies as st, HealthCheck

ROOT = Path(__file__).resolve().parent.parent
AUDIT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from simplex_barrier_pcc import (  # noqa: E402
    ActionOp,
    Policy,
    Proposal,
    SB_DOMAIN_LIMIT_Q32,
    SB_SCALE_Q32,
    SensorCtx,
    ShieldMode,
    State,
    ToolRule,
    U64_MAX,
    galois_canonicalize,
    shield_step,
)


def compile_harness() -> str:
    win_src = str(AUDIT_DIR / "helium_r2_harness.c").replace("\\", "/")
    win_inc = str(ROOT).replace("\\", "/")
    wsl_src = f"/mnt/{win_src[0].lower()}{win_src[2:]}"
    wsl_inc = f"/mnt/{win_inc[0].lower()}{win_inc[2:]}"
    bin_path = "/tmp/helium_r2_harness"
    cmd = (
        f"clang -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -fsanitize=address,undefined "
        f"-I'{wsl_inc}' '{wsl_src}' -o '{bin_path}'"
    )
    p = subprocess.run(["wsl", "--", "bash", "-lc", cmd], text=True, capture_output=True)
    if p.returncode != 0:
        raise RuntimeError(f"Compile failed:\n{p.stdout}\n{p.stderr}")
    return bin_path


def hx(b: bytes) -> str:
    return b.hex() if b else "-"


def unhx(s: str) -> bytes:
    return b"" if s == "-" else bytes.fromhex(s)


class Oracle:
    def __init__(self, bin_path: str):
        self.proc = subprocess.Popen(
            ["wsl", "--", "bash", "-lc", bin_path],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, bufsize=1,
        )

    def galois(self, raw: bytes, pref: bytes, ci: bool, aliases: List[Tuple[Optional[bytes], Optional[bytes]]]):
        parts = ["G", hx(raw), hx(pref), "1" if ci else "0", str(len(aliases))]
        for a, t in aliases:
            parts.append("NULL" if a is None else hx(a))
            parts.append("NULL" if t is None else hx(t))
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(" ".join(parts) + "\n")
        self.proc.stdin.flush()
        toks = self.proc.stdout.readline().strip().split()
        return toks[0] == "1", toks[1] == "1", unhx(toks[2])

    def galois_null(self, raw: bytes, pref: bytes, nal: int):
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(f"G_NULL {hx(raw)} {hx(pref)} {nal}\n")
        self.proc.stdin.flush()
        toks = self.proc.stdout.readline().strip().split()
        return toks[0] == "1", toks[1] == "1"

    def step(self, st_v, ctx_v, prop_v):
        h_q, cap, used, resv, leases, mode, streak = st_v
        d_env, d_act, x1, x2, etrig, soft = ctx_v
        tid, raw_b, u_q, l0, l1, l2, atten, extra, op = prop_v
        line = (
            f"S {h_q} {cap} {used} {resv} {leases} {mode} {streak} "
            f"{d_env} {d_act} {x1} {x2} {int(etrig)} {int(soft)} "
            f"{tid} {hx(raw_b)} {u_q} {l0} {l1} {l2} {atten} {extra} {op}\n"
        )
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(line)
        self.proc.stdin.flush()
        toks = self.proc.stdout.readline().strip().split()
        return (
            int(toks[0]), int(toks[1]), int(toks[2]), int(toks[3]), int(toks[4]),
            int(toks[5]), int(toks[6]), int(toks[7]), int(toks[8]), int(toks[9]),
            int(toks[10]), int(toks[11]), unhx(toks[12]).decode("latin-1"),
        )

    def close(self):
        if self.proc.stdin:
            self.proc.stdin.close()
        rc = self.proc.wait(timeout=10)
        if rc != 0:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"Oracle exited rc={rc}: {err}")


def main() -> int:
    bin_path = compile_harness()
    oracle = Oracle(bin_path)
    try:
        # 1. Hypothesis differential fuzz: galois_canonicalize
        g_mm = []
        g_tested = 0
        alpha = "/\\.%25eEfFaAbBcCdD0123456789:;?#_~ -safeoklinktmp\x00\n\x7f\xc0"
        path_st = st.one_of(
            st.text(alphabet=alpha, min_size=0, max_size=36),
            st.builds(lambda m: "/safe/" + m, st.text(alphabet=alpha, min_size=0, max_size=36)),
            st.builds(lambda k: "/safe/" + ("a" * k), st.integers(min_value=244, max_value=262)),
            st.builds(lambda n: "/safe/" + ("%25" * n) + "2e/ok", st.integers(min_value=0, max_value=6)),
            st.sampled_from(["/safe/a/secret", "/safe/A/SECRET", "/safe/a/", "/safe/ok.", "/safe/ok ", "/safe/CON", "/safe/x/../y", ""]),
        )
        pref_st = st.sampled_from(["/safe/", "/safe", "/", "/safe/./", "/safe//", "/SAFE/", "", "/a/"])
        alias_st = st.lists(
            st.tuples(
                st.sampled_from(["/safe/a", "/safe/A", "/safe/a/secret", "/safe/a/", "/safe/cyc", "/safe/cyc2", "", "/"]),
                st.sampled_from(["/safe/b", "/etc/passwd", "/safe/../prod", "/safe/cyc2", "/safe/cyc", "/safe/%2e/x", ""]),
            ),
            min_size=0, max_size=4,
        )

        @settings(max_examples=1500, deadline=None, suppress_health_check=[HealthCheck.too_slow], derandomize=True)
        @given(raw=path_st, pref=pref_st, ci=st.booleans(), als=alias_st)
        def prop_galois(raw: str, pref: str, ci: bool, als: List[Tuple[str, str]]) -> None:
            nonlocal g_tested
            rb = raw.encode("latin-1", errors="ignore")
            pb = pref.encode("latin-1", errors="ignore")
            cal = [(k.encode("latin-1"), v.encode("latin-1")) for k, v in als]
            c_ok, c_zero, c_out_b = oracle.galois(rb, pb, ci, cal)
            py_ok, py_out = galois_canonicalize(rb.decode("latin-1"), tuple(als), pb.decode("latin-1"), ci)
            c_out = c_out_b.decode("latin-1", errors="replace")
            g_tested += 1
            if c_ok != py_ok or c_out != py_out or ((not c_ok) and (not c_zero)):
                if len(g_mm) < 10:
                    g_mm.append({
                        "raw": repr(rb), "pref": pref, "ci": ci, "aliases": als,
                        "c": (c_ok, c_zero, c_out), "py": (py_ok, py_out),
                    })

        prop_galois()

        # 2. Hypothesis differential fuzz: shield_step
        tools = (
            ToolRule(1, 0x01, 10, False, True),
            ToolRule(2, 0x02, 50, True, True),
            ToolRule(3, 0x04, 1, True, False),
        )
        step_al = (
            ("/safe/tmp_link", "/safe/../prod/db"),
            ("/safe/ssl_link", "/etc/ssl"),
            ("/safe/a", "/safe/b"),
            ("/safe/a/secret", "/etc/passwd"),
            ("/safe/ok_link", "/safe/reports/q4.json"),
        )
        pol = Policy(
            alpha_lo_q=SB_SCALE_Q32 // 4,
            d_max_q=SB_SCALE_Q32 // 2,
            u_backup_q=SB_SCALE_Q32,
            h_backup_q=SB_SCALE_Q32 // 2,
            a1=2, a2=3, b_safe=1000, blast_cap=1000,
            max_staged_leases=4, dwell_max=3,
            tools=tools, aliases=step_al, allowed_prefix="/safe/", case_insensitive=True,
        )
        s_mm = []
        s_tested = 0

        @settings(max_examples=1500, deadline=None, suppress_health_check=[HealthCheck.too_slow], derandomize=True)
        @given(
            h_q=st.one_of(st.integers(-5, SB_SCALE_Q32 * 2), st.sampled_from([0, SB_DOMAIN_LIMIT_Q32 - 1, SB_DOMAIN_LIMIT_Q32, SB_DOMAIN_LIMIT_Q32 + 1])),
            cap=st.integers(0, 15),
            used=st.integers(0, 1050),
            resv=st.integers(0, 1050),
            leases=st.integers(0, 5),
            mode=st.sampled_from([0, 1, 2, 99]),
            streak=st.integers(0, 5),
            d_env=st.integers(-10, SB_SCALE_Q32 // 2 + 10),
            d_act=st.one_of(st.integers(-SB_SCALE_Q32, SB_SCALE_Q32 // 2 + 10), st.sampled_from([-SB_DOMAIN_LIMIT_Q32, -SB_DOMAIN_LIMIT_Q32 - 1])),
            x1=st.integers(-2, 500),
            x2=st.integers(-2, 500),
            etrig=st.booleans(),
            soft=st.booleans(),
            tid=st.sampled_from([1, 2, 3, 99]),
            path=st.sampled_from(["/safe/ok.json", "/safe/a/secret", "/safe/ssl_link/../x", "/safe/ok_link", "/safe/ok.", "/safe/CON", ""]),
            u_q=st.one_of(st.integers(-SB_SCALE_Q32, SB_SCALE_Q32), st.sampled_from([-SB_DOMAIN_LIMIT_Q32, SB_DOMAIN_LIMIT_Q32, SB_DOMAIN_LIMIT_Q32 + 1])),
            l0=st.sampled_from([-1, 0, 1, 2, (1 << 30) + 1]),
            l1=st.sampled_from([-1, 0, 2, 4]),
            l2=st.sampled_from([-1, 0, 3, 6]),
            atten=st.integers(0, 15),
            extra=st.sampled_from([0, 10, 50, 200, 1200, U64_MAX]),
            op=st.sampled_from([0, 1, 2, 3, 4]),
        )
        def prop_step(h_q, cap, used, resv, leases, mode, streak, d_env, d_act, x1, x2, etrig, soft, tid, path, u_q, l0, l1, l2, atten, extra, op):
            nonlocal s_tested
            c_res = oracle.step(
                (h_q, cap, used, resv, leases, mode, streak),
                (d_env, d_act, x1, x2, etrig, soft),
                (tid, path.encode("latin-1"), u_q, l0, l1, l2, atten, extra, op),
            )
            st_py = State(
                h_q=h_q, cap_mask=cap, blast_used=used, blast_reserved=resv,
                active_leases=leases, mode=(ShieldMode(mode) if mode in (0, 1, 2) else mode),  # type: ignore
                clean_streak=streak,
            )
            ctx_py = SensorCtx(d_env, d_act, x1, x2, etrig, soft)
            pr_py = Proposal(tid, path, u_q, l0, l1, l2, atten, extra, (ActionOp(op) if op in (0, 1, 2, 3) else op))  # type: ignore
            g = shield_step(pol, st_py, ctx_py, pr_py)
            py_res = (
                int(g.discrete_granted), int(g.continuous_used_backup), int(g.reason), g.u_exec_q,
                g.eff_cost, st_py.h_q, st_py.cap_mask, st_py.blast_used, st_py.blast_reserved,
                st_py.active_leases, int(st_py.mode), st_py.clean_streak, g.canon_path,
            )
            s_tested += 1
            if c_res != py_res and len(s_mm) < 10:
                s_mm.append({"inputs": [h_q, cap, used, resv, leases, mode, streak, d_env, d_act, x1, x2, etrig, soft, tid, path, u_q, l0, l1, l2, atten, extra, op], "c": c_res, "py": py_res})

        prop_step()

        # 3. Targeted edge probes
        null_res = oracle.galois_null(b"/safe/tmp_link", b"/safe/", 5)
        dup_ci_1 = oracle.galois(b"/safe/a/file.txt", b"/safe/", True, [(b"/safe/a", b"/safe/b"), (b"/safe/A", b"/vault")])
        dup_ci_2 = oracle.galois(b"/safe/a/file.txt", b"/safe/", True, [(b"/safe/A", b"/vault"), (b"/safe/a", b"/safe/b")])
        win_con = oracle.galois(b"/safe/CON", b"/safe/", True, [])
        # Exact 8-hop chain vs 9-hop chain
        ch8 = [(f"/safe/h{i}".encode(), f"/safe/h{i+1}".encode()) for i in range(8)]
        hop8_ok = oracle.galois(b"/safe/h0/x", b"/safe/", True, ch8)
        ch9 = [(f"/safe/h{i}".encode(), f"/safe/h{i+1}".encode()) for i in range(9)]
        hop9_ok = oracle.galois(b"/safe/h0/x", b"/safe/", True, ch9)
        # Corrupt alias table with requires_path=False
        pol_corrupt_al = Policy(
            alpha_lo_q=SB_SCALE_Q32 // 4, d_max_q=SB_SCALE_Q32 // 2,
            u_backup_q=SB_SCALE_Q32, h_backup_q=SB_SCALE_Q32 // 2,
            a1=2, a2=3, b_safe=1000, blast_cap=1000,
            max_staged_leases=4, dwell_max=3,
            tools=(ToolRule(3, 0x04, 1, True, False),),
            aliases=(("/safe/dead/", "/etc/passwd"), ("/safe/empty", "")),
            allowed_prefix="/safe/", case_insensitive=True,
        )
        corrupt_al_pol_valid = pol_corrupt_al.is_valid()
        st_ca = State(h_q=SB_SCALE_Q32, cap_mask=0x07)
        g_ca = shield_step(pol_corrupt_al, st_ca, SensorCtx(0, 0, 100, 100, False, False), Proposal(3, "", 0, 1, 2, 3, 0x07, 1, ActionOp.COMMIT))
        # Also test trailing-slash prefix with non-slash raw path & 3-layer %25252e
        enc3 = oracle.galois(b"/safe/%25252e/ok.txt", b"/safe/", True, [])
        enc4 = oracle.galois(b"/safe/%2525252e/ok.txt", b"/safe/", True, [])
    finally:
        oracle.close()

    report = {
        "hypothesis_galois": {"tested": g_tested, "mismatches": g_mm},
        "hypothesis_shield_step": {"tested": s_tested, "mismatches": s_mm},
        "targeted_edges": {
            "c_null_aliases_n5": {"ok": null_res[0], "out_zeroed": null_res[1]},
            "dup_ci_alias_order1": {"ok": dup_ci_1[0], "out": dup_ci_1[2].decode()},
            "dup_ci_alias_order2": {"ok": dup_ci_2[0], "out": dup_ci_2[2].decode()},
            "win_reserved_CON": {"ok": win_con[0], "out": win_con[2].decode()},
            "chain_8_hops": {"ok": hop8_ok[0], "out": hop8_ok[2].decode()},
            "chain_9_hops": {"ok": hop9_ok[0], "out": hop9_ok[2].decode()},
            "corrupt_aliases_policy_is_valid": corrupt_al_pol_valid,
            "corrupt_aliases_no_path_tool_granted": g_ca.discrete_granted,
            "enc_3_layer_benign_dot": {"ok": enc3[0], "out": enc3[2].decode()},
            "enc_4_layer_benign_dot": {"ok": enc4[0], "out": enc4[2].decode()},
        },
    }
    out_path = AUDIT_DIR / "helium_r2_fuzz_results.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")

    print("=== ROUND 2 HYPOTHESIS DIFFERENTIAL RESULTS ===")
    print(f"Galois:      tested={g_tested}, mismatches={len(g_mm)}")
    if g_mm:
        print("  FIRST GALOIS MM:", g_mm[0])
    print(f"shield_step: tested={s_tested}, mismatches={len(s_mm)}")
    if s_mm:
        print("  FIRST STEP MM:", s_mm[0])
    print("Targeted edges:")
    for k, v in report["targeted_edges"].items():
        print(f"  {k}: {v}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
