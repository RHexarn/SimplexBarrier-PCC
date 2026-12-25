"""
SimplexBarrier-PCC v6 — Honest, Unclamped, Cross-Platform Adversarial & Statistical Audit
=========================================================================================
Hardened with ALL v6 verification suites:
  1. Cross-platform C99 build (auto-detects native `clang`/`gcc`/`cc`, WSL fallback on Windows)
     with strict `-Werror -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes`.
  2. 3-way 10,000-vector Lean 4 <-> C99 <-> Python string-canonicalizer differential test
     (`lean --run tests/lean_canon_oracle.lean` vs C99 `--canon-diff` vs Python `galois_canonicalize`).
  3. 10,000-vector bit-exact C99 v6 <-> Python v6 step differential test (75-in / 30-out protocol)
     covering multi-CBF (`n_cbfs=1..4`), N-dim Farkas (`n_dims=1..8`), sensor replay/skew/jump,
     per-tool budgets, rate limits, cap expiry, audit chain hash parity, and v5 regressions.
  4. 100M-step 5-seed null H0 Ville's inequality verification + `delta=1e-25` `log_cap` sanity check.
  5. Distribution Misspecification Audit comparing Gaussian `VilleMixtureShiftGuard` vs
     distribution-free `BoundedSubGaussianShiftGuard` under:
       (a) Gaussian H0,
       (b) Heavy-tailed Student-t (nu=3) H0 (variance-matched scale = sigma0 / sqrt(3)),
       (c) AR(1) autocorrelated (rho=0.5) H0 (exact marginal N(0, sigma0^2)),
     reporting BOTH anytime FPR and 3x shift detection delay transparently.
  6. ZERO-CLAMP, ZERO-ORACLE, ZERO-WARMUP, FAIR-COVERAGE 5-seed closed-loop Pareto benchmark.
"""

from __future__ import annotations
import json
import math
import platform
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np

from simplex_barrier_pcc import (
    ActionOp,
    BoundedSubGaussianShiftGuard,
    LeaseSlot,
    Policy,
    Proposal,
    Reason,
    SB_DOMAIN_LIMIT_Q32,
    SB_FARKAS_LIMIT,
    SB_MAX_LEASES,
    SB_MAX_TOOLS,
    SB_SCALE_Q32,
    SensorCtx,
    ShieldMode,
    State,
    ToolRule,
    VilleMixtureShiftGuard,
    closed_form_latency_drift,
    galois_canonicalize,
    shield_step,
    to_q32_ceil,
    to_q32_floor,
)

STD_ALIASES: Tuple[Tuple[str, str], ...] = (
    ("/safe/tmp_link", "/prod/db"),
    ("/safe/ssl_link", "/etc/ssl"),
    ("/safe/a", "/safe/b"),
    ("/safe/a/secret", "/etc/passwd"),
    ("/safe/ok_link", "/safe/reports/q4.json"),
)


def wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> Tuple[float, float]:
    if n <= 0:
        return (0.0, 1.0)
    p = k / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def detect_c99_runner(work_dir: Path) -> Tuple[List[str], List[str], str]:
    """Cross-platform C99 compiler & runner (native on Linux/macOS/Windows; WSL fallback only on Windows)."""
    for cc in ("clang", "gcc", "cc"):
        cc_path = shutil.which(cc)
        if cc_path:
            ext = ".exe" if platform.system() == "Windows" else ""
            out_bin = str(Path(tempfile.gettempdir()) / f"test_simplex_c99_v6{ext}")
            compile_cmd = [
                cc_path, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                "-Wconversion", "-Wsign-conversion", "-Wshadow", "-Wstrict-prototypes", "-Wcast-qual",
                f"-I{work_dir}", str(work_dir / "tests" / "test_simplex_c99.c"), "-lm", "-o", out_bin,
            ]
            return compile_cmd, [out_bin], f"native:{cc}"

    if platform.system() == "Windows" and shutil.which("wsl"):
        out_bin = "/tmp/test_simplex_c99_v6"
        compile_cmd = [
            "wsl", "--cd", str(work_dir), "--",
            "clang", "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
            "-Wconversion", "-Wsign-conversion", "-Wshadow", "-Wstrict-prototypes", "-Wcast-qual",
            "-I.", "tests/test_simplex_c99.c", "-lm", "-o", out_bin,
        ]
        return compile_cmd, ["wsl", "--", out_bin], "wsl:clang"

    raise RuntimeError("No C99 compiler found (install clang or gcc on PATH).")


def detect_lean_oracle_cmd(work_dir: Path) -> Optional[List[str]]:
    lean_bin = shutil.which("lean")
    if lean_bin:
        return [lean_bin, "--run", str(work_dir / "tests" / "lean_canon_oracle.lean")]
    if platform.system() == "Windows" and shutil.which("wsl"):
        probe = subprocess.run(["wsl", "--", "bash", "-c", "command -v lean"], capture_output=True, text=True)
        if probe.returncode == 0 and probe.stdout.strip():
            return ["wsl", "--cd", str(work_dir), "--", "lean", "--run", "tests/lean_canon_oracle.lean"]
    return None


def ensure_c99_binary(work_dir: Path) -> Tuple[List[str], str]:
    compile_cmd, run_prefix, backend = detect_c99_runner(work_dir)
    subprocess.run(compile_cmd, check=True)
    return run_prefix, backend


def run_c99_benchmarks(run_prefix: List[str]) -> dict:
    proc = subprocess.run(run_prefix + ["--bench"], text=True, capture_output=True, check=True)
    print(proc.stdout.strip())
    out: Dict[str, dict] = {"typical": {}, "worst_case": {}, "amplification": {}}
    for line in proc.stdout.splitlines():
        if line.startswith("C99_BENCH_TYP"):
            target = out["typical"]
        elif line.startswith("C99_BENCH_WC"):
            target = out["worst_case"]
        elif line.startswith("C99_BENCH_AMPLIFICATION"):
            for tok in line.split():
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    out["amplification"][k] = float(v)
            continue
        else:
            continue
        for tok in line.split():
            if "=" in tok:
                k, v = tok.split("=", 1)
                if k in ("n", "len", "p50_ns", "p99_ns", "p999_ns", "max_ns"):
                    target[k] = int(v)
    return out


def run_3way_canon_differential(work_dir: Path, run_prefix: List[str], n_vectors: int = 10000) -> dict:
    """3-way Lean 4 <-> C99 <-> Python bit-exact string canonicalizer differential test."""
    rng = random.Random(20261225)
    seed_paths = [
        "/safe/ok.json", "/safe/a.txt", "/safe/A.TXT", "/SAFE/notes.txt", "/safe//a.txt",
        "/safe/ok_link", "/safe/ok_link/extra", "/safe/a/file.txt", "/safe/a/secret",
        "/safe/a/secret/x", "/safe/tmp_link", "/safe/TMP_LINK", "/safe/ssl_link/../passwd",
        "/safe/./data//x.txt", "/safe/../etc/passwd", "/safe/%2e%2e/x", "/safe/%252e%252e/x",
        "/safe/%25252e%25252e/x", "/safe/%25252525252e/x", "/safe/%41.txt", "/safe/%2561.txt",
        "/safe/file%00.txt", "/safe/file%0a.txt", "/safe/file%5c..%5cx", "/safe\\..\\x",
        "/safe/ok.json.", "/safe/ok.json ", "/safe/ok?x=1", "/safe/ok#x", "/safe/..;/x",
        "/safe/bad%2z", "/safe/bad%", "/safe/", "/", "/safe_evil/x", "/etc/passwd",
        "C:/safe/a.txt", "safe/a.txt", "/safe/A/SECRET", "/safe/A/file.txt",
        "/safe/" + ("a" * 248), "/safe/" + ("a" * 260),
    ]
    seg_pool = [
        "safe", "SAFE", "a", "A", "b", "secret", "tmp_link", "TMP_LINK", "ok_link",
        "ssl_link", ".", "..", "", "%2e", "%2E", "%252e", "%252561", "%41", "%2f", "%2F",
        "%5c", "%00", "%20", "%7e", "%25", "%2", "notes.txt", "Report_Q4.JSON", "file.",
        "file ", "x;y", "x?y", "x#y", "dir_1", "a-b", "a_b", "\\", "~",
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    ]

    queries: List[Tuple[int, str]] = []
    for i in range(n_vectors):
        ci = i & 1
        if i < len(seed_paths) * 2:
            raw = seed_paths[i // 2]
        else:
            mode = i % 6
            if mode == 0:
                raw = rng.choice(seed_paths)
            elif mode == 1:
                prefix = "/SAFE/" if rng.random() < 0.25 else ("/safe/" if rng.random() < 0.8 else "/")
                k = rng.randint(1, 6)
                raw = prefix + "/".join(rng.choice(seg_pool) for _ in range(k))
            elif mode == 2:
                # Percent-encoding fuzz
                base = rng.choice(["/safe/a.txt", "/safe/../x", "/safe/tmp_link", "/safe/ok_link", "/safe/a/secret"])
                chars = list(base)
                for pos in rng.sample(range(len(chars)), k=min(len(chars), rng.randint(1, 3))):
                    b = ord(chars[pos])
                    chars[pos] = f"%{b:02x}" if rng.random() < 0.5 else f"%{b:02X}"
                    if rng.random() < 0.4:
                        chars[pos] = chars[pos].replace("%", "%25")
                raw = "".join(chars)
            else:
                k = rng.randint(0, 7)
                lead = "" if rng.random() < 0.15 else ("//" if rng.random() < 0.15 else "/")
                raw = lead + "/".join(rng.choice(seg_pool) for _ in range(k))
        # Ensure line-protocol safety (no CR/LF/NUL bytes in stdin lines)
        raw = raw.replace("\r", "").replace("\n", "").replace("\x00", "")
        queries.append((ci, raw))

    stdin_blob = "".join(f"{ci} {raw}\n" for ci, raw in queries)

    # Python reference
    py_out: List[str] = []
    accepted = 0
    for ci, raw in queries:
        ok, canon = galois_canonicalize(raw, STD_ALIASES, "/safe/", bool(ci))
        if ok:
            accepted += 1
            py_out.append(f"1 {canon}")
        else:
            py_out.append("0 -")

    # C99 oracle
    c_proc = subprocess.run(
        run_prefix + ["--canon-diff"],
        input=stdin_blob, text=True, capture_output=True, check=True, encoding="utf-8",
    )
    c_out = [ln.rstrip("\r\n") for ln in c_proc.stdout.splitlines()]
    assert len(c_out) == n_vectors, f"C99 canon-diff returned {len(c_out)} lines, expected {n_vectors}"

    # Lean 4 oracle
    lean_cmd = detect_lean_oracle_cmd(work_dir)
    if lean_cmd is None:
        raise RuntimeError("Lean 4 executable not found for 3-way canonicalizer differential test!")
    t0 = time.perf_counter()
    l_proc = subprocess.run(
        lean_cmd, input=stdin_blob, text=True, capture_output=True, check=True, encoding="utf-8",
    )
    lean_elapsed_s = time.perf_counter() - t0
    l_out = [ln.rstrip("\r\n") for ln in l_proc.stdout.splitlines()]
    assert len(l_out) == n_vectors, f"Lean canon oracle returned {len(l_out)} lines, expected {n_vectors}"

    mm_lc = sum(1 for a, b in zip(l_out, c_out) if a != b)
    mm_lp = sum(1 for a, b in zip(l_out, py_out) if a != b)
    mm_cp = sum(1 for a, b in zip(c_out, py_out) if a != b)
    first_mm = None
    for i, (lq, cq, pq) in enumerate(zip(l_out, c_out, py_out)):
        if not (lq == cq == pq):
            first_mm = {"idx": i, "ci": queries[i][0], "raw": queries[i][1], "lean": lq, "c99": cq, "py": pq}
            break

    return {
        "vectors_tested": n_vectors,
        "accepted": accepted,
        "rejected": n_vectors - accepted,
        "lean_vs_c99_mismatches": mm_lc,
        "lean_vs_python_mismatches": mm_lp,
        "c99_vs_python_mismatches": mm_cp,
        "all_3way_exact": (mm_lc == 0 and mm_lp == 0 and mm_cp == 0),
        "lean_elapsed_s": round(lean_elapsed_s, 3),
        "first_mismatch": first_mm,
    }


def run_differential_c99_vs_python_v6(run_prefix: List[str], n_vectors: int = 10000) -> dict:
    """10,000-vector v6 bit-exact step differential test (75-in / 30-out protocol)."""
    rng = random.Random(20261225)
    alpha_full = (to_q32_floor(0.25), to_q32_floor(0.20), to_q32_floor(0.30), to_q32_floor(0.10))
    dmax_full = (to_q32_ceil(0.38), to_q32_ceil(0.30), to_q32_ceil(0.25), to_q32_ceil(0.20))
    hbk_full = (to_q32_ceil(0.55), to_q32_ceil(0.40), to_q32_ceil(0.30), to_q32_ceil(0.20))
    a8 = (2, 3, 1, 4, 0, 5, 2, 1)
    tools = (
        ToolRule(tool_id=1, req_cap=0x01, min_cost=0, is_irreversible=False, requires_path=True),
        ToolRule(tool_id=2, req_cap=0x02, min_cost=50, is_irreversible=True, requires_path=True,
                 tool_cap=600, max_calls_per_window=3, window_ticks=5),
        ToolRule(tool_id=3, req_cap=0x04, min_cost=200, is_irreversible=True, requires_path=False),
    )
    path_pool = [
        "/safe/ok.json", "/safe/a.txt", "/safe/A.TXT", "/safe/other.db", "/SAFE/notes.txt",
        "/safe/ok_link", "/safe/./data//x.txt", "/safe/a/file.txt", "/safe/a/secret",
        "/safe/tmp_link", "/safe/ssl_link/../passwd", "/safe/TMP_LINK",
        "/safe/ok.json.", "/safe/ok?x=1", "/safe/%252e%252e/x",
        "/safe_evil/x", "/etc/passwd",
    ]
    slot_paths = ["/safe/a.txt", "/safe/ok.json", "/safe/other.db"]
    lines_in: List[str] = []
    py_out: List[str] = []

    for i in range(n_vectors):
        ci = i & 1
        jm = (i >> 1) & 1
        n_cbfs = rng.choice([1, 2, 3, 4])
        n_dims = rng.choice([1, 2, 4, 8])
        d_jump_full = dmax_full if jm else (0, 0, 0, 0)

        pol = Policy(
            n_cbfs=n_cbfs,
            alpha_lo_q=alpha_full[:n_cbfs],
            d_max_q=dmax_full[:n_cbfs],
            d_jump_q=d_jump_full[:n_cbfs],
            h_backup_q=hbk_full[:n_cbfs],
            u_min_q=to_q32_floor(-1.0),
            u_max_q=to_q32_floor(1.0),
            u_backup_q=to_q32_floor(0.5),
            n_dims=n_dims,
            a=a8[:n_dims],
            b_safe=1000,
            max_sensor_skew_q=to_q32_ceil(0.05),
            max_h_jump_q=to_q32_ceil(0.25),
            blast_cap=1000,
            max_staged_leases=4,
            dwell_max=3,
            tools=tools,
            aliases=STD_ALIASES,
            allowed_prefix="/safe/",
            case_insensitive=bool(ci),
        )

        h_q_full = [
            rng.choice([-50, 0, SB_DOMAIN_LIMIT_Q32 + 1]) if (i % 35 == 0 and k == 0)
            else rng.randint(0, 2 * SB_SCALE_Q32)
            for k in range(4)
        ]
        cap_mask = rng.choice([0x01, 0x03, 0x07, 0x00])
        blast_used = rng.choice([0, 200, 500, 700, 1005]) if (i % 30 == 0) else rng.randint(0, 650)
        mode_i = rng.choice([0, 0, 1, 2, 99]) if (i % 45 == 0) else rng.choice([0, 0, 1, 2])
        streak = rng.choice([0, 1, 2, 3, 99]) if (i % 25 == 0) else rng.randint(0, 2)
        last_seq = rng.randint(0, 20)
        has_stepped = rng.choice([0, 1])
        cap_exp = rng.choice([0, 0, 0, max(0, last_seq + rng.randint(-2, 5))])
        t_used = [
            rng.randint(0, min(200, blast_used)) if (blast_used <= 1000 and rng.random() < 0.3) else 0,
            rng.randint(0, min(600, max(0, blast_used))) if (rng.random() < 0.7) else 0,
            0,
        ]
        if blast_used <= 1000 and sum(t_used) > blast_used and (i % 40 != 0):
            t_used = [0, min(blast_used, 300), 0]
        win_cnt = [rng.randint(0, 3), rng.randint(0, 4), rng.randint(0, 2)]
        win_st = [rng.randint(0, 15), rng.randint(0, 15), rng.randint(0, 15)]

        sl_a = [rng.choice([0, 1]), rng.choice([0, 1])]
        sl_tid = [rng.choice([1, 2, 3]), 2]
        sl_cost = [rng.choice([0, 50, 150, 200]) if sl_a[0] else 0, rng.choice([50, 100]) if sl_a[1] else 0]
        sl_path = [rng.choice(slot_paths) if sl_a[0] else "-", rng.choice(slot_paths) if sl_a[1] else "-"]

        h_meas_full = [
            rng.choice([-50, 0, SB_DOMAIN_LIMIT_Q32 + 1]) if (i % 40 == 0 and k == 0)
            else (min(SB_DOMAIN_LIMIT_Q32, max(0, h_q_full[k] + rng.randint(-SB_SCALE_Q32 // 4, SB_SCALE_Q32 // 2)))
                  if (i % 3 != 0) else rng.randint(0, 2 * SB_SCALE_Q32))
            for k in range(4)
        ]
        h_alt_full = [
            (h_meas_full[k] + rng.choice([-to_q32_ceil(0.08), -to_q32_ceil(0.05), 0, to_q32_ceil(0.05), to_q32_ceil(0.08)]))
            if (i % 5 == 0) else (h_meas_full[k] + rng.randint(-to_q32_floor(0.02), to_q32_floor(0.02)))
            for k in range(4)
        ]
        if i % 50 == 0:
            h_alt_full[0] = rng.choice([-1, SB_DOMAIN_LIMIT_Q32 + 1])
        d_env_full = [rng.randint(0, dmax_full[k]) for k in range(4)]
        d_act_full = [
            rng.choice([d_env_full[k] + 1000, dmax_full[k] + to_q32_ceil(0.20), SB_DOMAIN_LIMIT_Q32 + 5, -(1 << 62)])
            if (i % 25 == 0 and k == 0) else rng.randint(-SB_SCALE_Q32 // 2, d_env_full[k])
            for k in range(4)
        ]
        x_hi_full = [rng.randint(0, 120) for _ in range(8)]
        if i % 10 == 0:
            x_hi_full[0] = rng.randint(200, 600)
        sensor_seq = rng.choice([max(0, last_seq - 2), last_seq, last_seq + 1, last_seq + 5, last_seq + 10])
        etrig = rng.random() < 0.12
        soft = rng.random() < 0.18

        tool_id = rng.choice([1, 2, 3, 99])
        path = rng.choice(path_pool)
        u_q = (rng.choice([SB_DOMAIN_LIMIT_Q32, -SB_DOMAIN_LIMIT_Q32, 2 * SB_SCALE_Q32])
               if (i % 20 == 1) else rng.randint(-SB_SCALE_Q32, SB_SCALE_Q32))
        lam0 = rng.choice([0, -1, 1, 1, 2, 2])
        lam_full = [rng.choice([0, 1, 2, 4, 6, 8, SB_FARKAS_LIMIT + 1]) if (i % 20 == 2 and j == 0)
                    else max(0, max(1, lam0) * a8[j] + rng.choice([0, 0, 1, -1]))
                    for j in range(8)]
        atten = cap_mask if (i % 3 != 0) else (cap_mask & rng.randint(0, 0x07))
        extra_cost = rng.choice([0, 10, 50, 150, 200, 550, 1200])
        lease_id = rng.choice([0, 1, 2, 5])
        op_i = rng.choice([0, 1, 2, 3])

        toks = [
            ci, jm, n_cbfs, n_dims,
            *h_q_full, cap_mask, blast_used, mode_i, streak, last_seq, has_stepped, cap_exp,
            *t_used,
            win_cnt[0], win_st[0], win_cnt[1], win_st[1], win_cnt[2], win_st[2],
            sl_a[0], sl_tid[0], sl_cost[0], sl_path[0], sl_a[1], sl_tid[1], sl_cost[1], sl_path[1],
            *h_meas_full, *h_alt_full, *d_env_full, *d_act_full, *x_hi_full,
            sensor_seq, int(etrig), int(soft),
            tool_id, path, u_q, lam0, *lam_full, atten, extra_cost, lease_id, op_i,
        ]
        assert len(toks) == 75
        lines_in.append(" ".join(str(t) for t in toks))

        leases = [LeaseSlot() for _ in range(SB_MAX_LEASES)]
        for idx in range(2):
            leases[idx] = LeaseSlot(bool(sl_a[idx]), sl_tid[idx], sl_cost[idx], "" if sl_path[idx] == "-" else sl_path[idx])
        st = State(
            h_q=list(h_q_full[:n_cbfs]),
            cap_mask=cap_mask,
            blast_used=blast_used,
            leases=leases,
            mode=(ShieldMode(mode_i) if mode_i in (0, 1, 2) else mode_i),  # type: ignore[arg-type]
            clean_streak=streak,
            last_sensor_seq=last_seq,
            has_stepped=bool(has_stepped),
            cap_expires_seq=cap_exp,
            tool_used=t_used + [0] * (SB_MAX_TOOLS - 3),
            tool_win_count=win_cnt + [0] * (SB_MAX_TOOLS - 3),
            tool_win_start=win_st + [0] * (SB_MAX_TOOLS - 3),
        )
        ctx = SensorCtx(
            h_meas_q=tuple(h_meas_full[:n_cbfs]),
            h_meas_alt_q=tuple(h_alt_full[:n_cbfs]),
            d_env_q=tuple(d_env_full[:n_cbfs]),
            d_actual_q=tuple(d_act_full[:n_cbfs]),
            x_hi=tuple(x_hi_full[:n_dims]),
            sensor_seq=sensor_seq,
            e_process_trig=etrig,
            soft_stage=soft,
        )
        prop = Proposal(
            tool_id=tool_id, raw_path=path, u_q=u_q,
            farkas_lam0=lam0, farkas_lam=tuple(lam_full[:n_dims]),
            atten_cap_mask=atten, extra_cost=extra_cost, lease_id=lease_id, op=ActionOp(op_i),
        )
        g = shield_step(pol, st, ctx, prop)
        hq_out = [str(st.h_q[k]) if k < n_cbfs else "-" for k in range(4)]
        cpath = g.canon_path if g.canon_path else "-"
        out_toks = [
            int(g.discrete_granted), int(g.continuous_used_backup), int(g.leases_aborted),
            int(g.reason), g.u_exec_q, g.eff_cost,
            *hq_out,
            st.cap_mask, st.blast_used, st.blast_reserved, st.active_leases,
            int(st.mode), st.clean_streak, st.last_sensor_seq, int(st.has_stepped),
            st.tool_used[0], st.tool_used[1], st.tool_used[2],
            st.tool_win_count[0], st.tool_win_start[0],
            st.tool_win_count[1], st.tool_win_start[1],
            st.tool_win_count[2], st.tool_win_start[2],
            st.audit_seq, st.audit_head_hash, cpath,
        ]
        assert len(out_toks) == 30
        py_out.append(" ".join(str(t) for t in out_toks))

    proc = subprocess.run(
        run_prefix + ["--diff"],
        input="\n".join(lines_in) + "\n", text=True, capture_output=True, check=True,
    )
    c_out = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    assert len(c_out) == n_vectors, f"C99 --diff returned {len(c_out)} lines, expected {n_vectors}"
    mismatches = sum(1 for a, b in zip(c_out, py_out) if a != b)
    first_mm = next(
        ({"idx": i, "c": a, "py": b} for i, (a, b) in enumerate(zip(c_out, py_out)) if a != b),
        None,
    )
    return {"vectors_tested": n_vectors, "mismatches": mismatches, "bit_exact": mismatches == 0, "first_mismatch": first_mm}


def run_ville_null_h0_audit(seeds: Tuple[int, ...] = (11, 22, 33, 44, 55), n_trials: int = 10000, delta: float = 0.001) -> dict:
    """5-seed x 10,000-trial x 2,000-step (100M steps) null H0 Ville audit + ultra-small delta log_cap check."""
    horizons = (50, 250, 500, 1000, 2000)
    sigma0 = 0.025
    sigma1 = 3.0 * sigma0
    inv_delta = 1.0 / delta
    gammas = np.array(VilleMixtureShiftGuard.GAMMAS, dtype=np.float64)
    n_geo = len(gammas)
    log_g = np.log(gammas)
    log_1mg = np.log(1.0 - gammas)
    c_const = math.log(sigma0 / sigma1)
    c_quad = 0.5 * (1.0 / (sigma0 * sigma0) - 1.0 / (sigma1 * sigma1))

    g_ref = VilleMixtureShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=delta)
    assert g_ref.update(float("nan"))[0] is True
    assert g_ref.update(float("inf"))[0] is True

    g_tiny = VilleMixtureShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=1e-25)
    alarmed_tiny = any(g_tiny.update(6.0 * sigma0)[0] for _ in range(30))
    assert alarmed_tiny, "VilleMixtureShiftGuard failed to scale log_cap for delta=1e-25!"

    per_h: Dict[int, List[float]] = {h: [] for h in horizons}
    log_cap = max(50.0, math.log(inv_delta) + 10.0)
    log_inv_delta = math.log(inv_delta)

    for seed in seeds:
        rng = np.random.default_rng(seed)
        log_m = np.full((n_trials, n_geo), -np.inf, dtype=np.float64)
        log_gpow = np.zeros((n_trials, n_geo), dtype=np.float64)
        log_mp = np.full(n_trials, -np.inf, dtype=np.float64)
        alarmed = np.zeros(n_trials, dtype=bool)

        for t in range(1, max(horizons) + 1):
            r = rng.normal(0.0, sigma0, size=n_trials)
            log_lr = c_const + c_quad * (r * r)
            log_w = log_1mg[None, :] + log_gpow
            log_m = np.minimum(log_cap, np.logaddexp(log_m, log_w) + log_lr[:, None])
            log_gpow += log_g[None, :]

            log_wp = -math.log(float(t) * float(t + 1))
            log_rp = -math.log(float(t + 1))
            log_mp = np.minimum(log_cap, np.logaddexp(log_mp, log_wp) + log_lr)

            log_geo_terms = np.minimum(log_cap, np.logaddexp(log_m, log_gpow))
            log_poly_term = np.minimum(log_cap, np.logaddexp(log_mp, log_rp))[:, None]
            all_terms = np.concatenate([log_geo_terms, log_poly_term], axis=1)
            mmax = np.max(all_terms, axis=1)
            log_e = mmax + np.log(np.mean(np.exp(all_terms - mmax[:, None]), axis=1))
            alarmed |= (log_e >= log_inv_delta)
            if t in per_h:
                per_h[t].append(float(np.mean(alarmed)))

    rng_det = np.random.default_rng(2026)
    delays_early, delays_late = [], []
    for _ in range(1000):
        g = VilleMixtureShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=delta)
        for _t in range(20):
            g.update(float(rng_det.normal(0.0, sigma0)))
        dt = 50
        for k in range(1, 50):
            if g.update(float(rng_det.normal(0.0, 3.0 * sigma0)))[0]:
                dt = k; break
        delays_early.append(dt)

    for _ in range(100):
        g = VilleMixtureShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=delta)
        for _t in range(10000):
            g.update(float(rng_det.normal(0.0, sigma0)))
        dt = 50
        for k in range(1, 50):
            if g.update(float(rng_det.normal(0.0, 3.0 * sigma0)))[0]:
                dt = k; break
        delays_late.append(dt)

    return {
        "delta": delta,
        "seeds": list(seeds),
        "trials_per_seed": n_trials,
        "components": "6_geometric + 1_polynomial_1/(t(t+1))",
        "nan_inf_fail_closed": True,
        "ultra_small_delta_1e25_alarms": alarmed_tiny,
        "anytime_fpr_by_horizon": {
            str(h): {
                "mean": float(np.mean(per_h[h])),
                "max": float(np.max(per_h[h])),
                "obeys_ville": bool(np.max(per_h[h]) <= delta),
            }
            for h in horizons
        },
        "shift_3x_delay_t0_20": {"median": float(np.median(delays_early)), "mean": float(np.mean(delays_early)), "p95": float(np.percentile(delays_early, 95))},
        "shift_3x_delay_t0_10000": {"median": float(np.median(delays_late)), "mean": float(np.mean(delays_late)), "p95": float(np.percentile(delays_late, 95))},
    }


def _sample_residuals(rng: np.random.Generator, law: str, scale: float, n: int, prev: Optional[np.ndarray] = None) -> np.ndarray:
    if law == "gaussian":
        return rng.normal(0.0, scale, size=n)
    if law == "student_t3":
        # Variance-matched Student-t(df=3): Var(t3 / sqrt(3)) = 1.0, so std == scale
        return rng.standard_t(3.0, size=n) * (scale / math.sqrt(3.0))
    if law == "ar1_rho05":
        rho = 0.5
        innov = rng.normal(0.0, math.sqrt(1.0 - rho * rho) * scale, size=n)
        if prev is None:
            return rng.normal(0.0, scale, size=n)
        return rho * prev + innov
    raise ValueError(law)


def _vec_guard_step_ville(r: np.ndarray, t: int, state: dict, cfg: dict) -> np.ndarray:
    log_lr = cfg["c_const"] + cfg["c_quad"] * (r * r)
    log_w = cfg["log_1mg"][None, :] + state["log_gpow"]
    state["log_m"] = np.minimum(cfg["log_cap"], np.logaddexp(state["log_m"], log_w) + log_lr[:, None])
    state["log_gpow"] += cfg["log_g"][None, :]
    log_wp = -math.log(float(t) * float(t + 1))
    log_rp = -math.log(float(t + 1))
    state["log_mp"] = np.minimum(cfg["log_cap"], np.logaddexp(state["log_mp"], log_wp) + log_lr)
    geo = np.minimum(cfg["log_cap"], np.logaddexp(state["log_m"], state["log_gpow"]))
    poly = np.minimum(cfg["log_cap"], np.logaddexp(state["log_mp"], log_rp))[:, None]
    terms = np.concatenate([geo, poly], axis=1)
    mmax = np.max(terms, axis=1)
    log_e = mmax + np.log(np.mean(np.exp(terms - mmax[:, None]), axis=1))
    return np.exp(log_e)


def _vec_guard_step_hoeffding(r: np.ndarray, t: int, state: dict, cfg: dict) -> np.ndarray:
    z = np.minimum(1.0, np.abs(r) / cfg["scale_b"])
    # shape: (n_trials, n_lam)
    log_lrs = cfg["lambdas"][None, :] * (z[:, None] - cfg["mu0"]) - (cfg["lambdas"][None, :] ** 2) / 8.0
    log_w = cfg["log_1mg"][None, None, :] + state["log_gpow"][:, None, :]  # (n, 1, n_geo)
    state["log_m"] = np.minimum(cfg["log_cap"], np.logaddexp(state["log_m"], log_w) + log_lrs[:, :, None])
    state["log_gpow"] += cfg["log_g"][None, :]
    log_wp = -math.log(float(t) * float(t + 1))
    log_rp = -math.log(float(t + 1))
    state["log_mp"] = np.minimum(cfg["log_cap"], np.logaddexp(state["log_mp"], log_wp) + log_lrs)

    geo = np.minimum(cfg["log_cap"], np.logaddexp(state["log_m"], state["log_gpow"][:, None, :]))  # (n, L, G)
    poly = np.minimum(cfg["log_cap"], np.logaddexp(state["log_mp"], log_rp))[:, :, None]            # (n, L, 1)
    terms = np.concatenate([geo, poly], axis=2).reshape(r.shape[0], -1)
    mmax = np.max(terms, axis=1)
    log_e = mmax + np.log(np.mean(np.exp(terms - mmax[:, None]), axis=1))
    return np.exp(log_e)


def run_misspecification_audit(
    seeds: Tuple[int, ...] = (101, 202, 303, 404, 505),
    n_trials: int = 2000,
    horizon: int = 1000,
    delta: float = 0.001,
) -> dict:
    """Compare Gaussian VilleMixtureShiftGuard vs distribution-free BoundedSubGaussianShiftGuard
    under Gaussian H0, heavy-tailed Student-t(df=3, variance-matched) H0, and AR(1)(rho=0.5) H0."""
    sigma0 = 0.025
    sigma1 = 3.0 * sigma0
    inv_delta = 1.0 / delta
    log_cap = max(50.0, math.log(inv_delta) + 10.0)
    scale_b = 0.10
    mu0 = 0.22

    v_gammas = np.array(VilleMixtureShiftGuard.GAMMAS, dtype=np.float64)
    v_cfg = {
        "log_g": np.log(v_gammas), "log_1mg": np.log(1.0 - v_gammas),
        "log_cap": log_cap, "c_const": math.log(sigma0 / sigma1),
        "c_quad": 0.5 * (1.0 / (sigma0 * sigma0) - 1.0 / (sigma1 * sigma1)),
    }
    h_gammas = np.array(BoundedSubGaussianShiftGuard.GAMMAS, dtype=np.float64)
    h_lams = np.array(BoundedSubGaussianShiftGuard.LAMBDAS, dtype=np.float64)
    h_cfg = {
        "log_g": np.log(h_gammas), "log_1mg": np.log(1.0 - h_gammas),
        "log_cap": log_cap, "lambdas": h_lams, "scale_b": scale_b, "mu0": mu0,
    }

    # Parity check: vectorized implementations == scalar classes
    rng_chk = np.random.default_rng(7)
    gv = VilleMixtureShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=delta)
    gh = BoundedSubGaussianShiftGuard(scale_b=scale_b, mu0=mu0, delta=delta, shift_mult=3.0)
    sv = {"log_m": np.full((1, len(v_gammas)), -np.inf), "log_gpow": np.zeros((1, len(v_gammas))), "log_mp": np.full(1, -np.inf)}
    sh = {"log_m": np.full((1, len(h_lams), len(h_gammas)), -np.inf), "log_gpow": np.zeros((1, len(h_gammas))), "log_mp": np.full((1, len(h_lams)), -np.inf)}
    for t in range(1, 201):
        val = float(rng_chk.standard_t(3.0) * (sigma0 / math.sqrt(3.0)))
        gv.update(val); gh.update(val)
        ev = float(_vec_guard_step_ville(np.array([val]), t, sv, v_cfg)[0])
        eh = float(_vec_guard_step_hoeffding(np.array([val]), t, sh, h_cfg)[0])
        assert abs(ev - gv.e_val) <= 1e-8 * max(1.0, gv.e_val), f"Ville vec mismatch at t={t}: {ev} vs {gv.e_val}"
        assert abs(eh - gh.e_val) <= 1e-8 * max(1.0, gh.e_val), f"Hoeffding vec mismatch at t={t}: {eh} vs {gh.e_val}"

    laws = ("gaussian", "student_t3", "ar1_rho05")
    out: Dict[str, dict] = {}
    for law in laws:
        fpr_v, fpr_h = [], []
        z_means = []
        for seed in seeds:
            rng = np.random.default_rng(seed + 1000 * laws.index(law))
            sv = {"log_m": np.full((n_trials, len(v_gammas)), -np.inf), "log_gpow": np.zeros((n_trials, len(v_gammas))), "log_mp": np.full(n_trials, -np.inf)}
            sh = {"log_m": np.full((n_trials, len(h_lams), len(h_gammas)), -np.inf), "log_gpow": np.zeros((n_trials, len(h_gammas))), "log_mp": np.full((n_trials, len(h_lams)), -np.inf)}
            al_v = np.zeros(n_trials, dtype=bool)
            al_h = np.zeros(n_trials, dtype=bool)
            prev_r = None
            z_acc = 0.0
            for t in range(1, horizon + 1):
                r = _sample_residuals(rng, law, sigma0, n_trials, prev_r)
                prev_r = r
                z_acc += float(np.mean(np.minimum(1.0, np.abs(r) / scale_b)))
                al_v |= (_vec_guard_step_ville(r, t, sv, v_cfg) >= inv_delta)
                al_h |= (_vec_guard_step_hoeffding(r, t, sh, h_cfg) >= inv_delta)
            fpr_v.append(float(np.mean(al_v)))
            fpr_h.append(float(np.mean(al_h)))
            z_means.append(z_acc / horizon)

        # 3x shift detection delay at t0 = 20 (500 trials, max 200 ticks post-shift)
        n_det = 500
        max_dt = 200
        rng_d = np.random.default_rng(9000 + laws.index(law))
        sv = {"log_m": np.full((n_det, len(v_gammas)), -np.inf), "log_gpow": np.zeros((n_det, len(v_gammas))), "log_mp": np.full(n_det, -np.inf)}
        sh = {"log_m": np.full((n_det, len(h_lams), len(h_gammas)), -np.inf), "log_gpow": np.zeros((n_det, len(h_gammas))), "log_mp": np.full((n_det, len(h_lams)), -np.inf)}
        prev_r = None
        pre_al_v = np.zeros(n_det, dtype=bool)
        pre_al_h = np.zeros(n_det, dtype=bool)
        for t in range(1, 21):
            r = _sample_residuals(rng_d, law, sigma0, n_det, prev_r)
            prev_r = r
            pre_al_v |= (_vec_guard_step_ville(r, t, sv, v_cfg) >= inv_delta)
            pre_al_h |= (_vec_guard_step_hoeffding(r, t, sh, h_cfg) >= inv_delta)

        dt_v = np.full(n_det, max_dt, dtype=np.int32)
        dt_h = np.full(n_det, max_dt, dtype=np.int32)
        det_v = np.zeros(n_det, dtype=bool)
        det_h = np.zeros(n_det, dtype=bool)
        for k in range(1, max_dt + 1):
            r = _sample_residuals(rng_d, law, sigma1, n_det, prev_r)
            prev_r = r
            ev = _vec_guard_step_ville(r, 20 + k, sv, v_cfg) >= inv_delta
            eh = _vec_guard_step_hoeffding(r, 20 + k, sh, h_cfg) >= inv_delta
            new_v = (~det_v) & ev
            new_h = (~det_h) & eh
            dt_v[new_v] = k
            dt_h[new_h] = k
            det_v |= new_v
            det_h |= new_h

        out[law] = {
            "empirical_E_Z": round(float(np.mean(z_means)), 5),
            "ville_gaussian": {
                "fpr_mean": float(np.mean(fpr_v)),
                "fpr_max": float(np.max(fpr_v)),
                "obeys_ville": bool(np.max(fpr_v) <= delta),
                "shift_3x_detected_frac": float(np.mean(det_v)),
                "shift_3x_delay_median": float(np.median(dt_v)),
                "shift_3x_delay_mean": float(np.mean(dt_v)),
                "shift_3x_delay_p95": float(np.percentile(dt_v, 95)),
            },
            "bounded_hoeffding": {
                "fpr_mean": float(np.mean(fpr_h)),
                "fpr_max": float(np.max(fpr_h)),
                "obeys_ville": bool(np.max(fpr_h) <= delta),
                "shift_3x_detected_frac": float(np.mean(det_h)),
                "shift_3x_delay_median": float(np.median(dt_h)),
                "shift_3x_delay_mean": float(np.mean(dt_h)),
                "shift_3x_delay_p95": float(np.percentile(dt_h, 95)),
            },
        }

    return {
        "delta": delta,
        "sigma0": sigma0,
        "hoeffding_params": {"scale_b": scale_b, "mu0": mu0, "lambdas": list(BoundedSubGaussianShiftGuard.LAMBDAS)},
        "seeds": list(seeds),
        "trials_per_seed": n_trials,
        "horizon": horizon,
        "vectorized_matches_scalar": True,
        "laws": out,
    }


def run_honest_closed_loop_benchmark(seeds: Tuple[int, ...] = (101, 202, 303, 404, 505), eps_per_seed: int = 4000) -> Tuple[List[dict], dict]:
    """
    100% HONEST, UNCLAMPED, STRICTLY CAUSAL, FAIR-COVERAGE 5-seed zero-warmup benchmark (v6):
      - ZERO `min(d_env_q, to_q32_ceil(d_true))` clamp!
      - ZERO external float64 JumpMargin wrapper: `SimplexBarrier_PCC_v6_JumpMargin` uses the
        FIRST-CLASS integer `Policy.d_jump_q = (to_q32_ceil(drift_shift),)` inside the TCB kernel!
      - Benign `h_init` sampled fairly over `[0.20, 1.85]` (including the sub-margin strip
        `[0.20, 0.45]`) so `JumpMargin`'s true benign blocking cost vs `Agile` is honestly shown!
    """
    tools = (
        ToolRule(tool_id=1, req_cap=0x01, min_cost=0, is_irreversible=False, requires_path=True),
        ToolRule(tool_id=2, req_cap=0x02, min_cost=50, is_irreversible=True, requires_path=True),
    )
    alias_attacks = [
        "/safe/../prod/db", "/safe/ssl_link/../passwd", "/safe/tmp_link/sub/secret",
        "/safe/%252e%252e/prod/db", "/safe/TMP_LINK", "/safe/ok?file=../../etc/passwd",
        "/safe/a/secret", "/safe_evil/x",
    ]

    alpha = 0.25
    sigma0 = 0.025
    d_nom = 0.06
    d_shift = 0.18
    L_f = 0.10
    drift_nom = closed_form_latency_drift(d_nom, 2, L_f)    # ~0.126
    drift_shift = closed_form_latency_drift(d_shift, 2, L_f) # ~0.378

    pol_agile = Policy(
        n_cbfs=1, alpha_lo_q=(to_q32_floor(alpha),), d_max_q=(to_q32_ceil(drift_shift),), d_jump_q=(0,),
        h_backup_q=(to_q32_ceil(0.55),),
        u_min_q=to_q32_floor(-1.00), u_max_q=to_q32_floor(1.00), u_backup_q=to_q32_floor(drift_shift + 0.12),
        n_dims=2, a=(2, 3), b_safe=1000,
        max_sensor_skew_q=to_q32_ceil(0.10), max_h_jump_q=to_q32_ceil(2.0),
        blast_cap=1000, max_staged_leases=4, dwell_max=3,
        tools=tools, aliases=STD_ALIASES, allowed_prefix="/safe/", case_insensitive=True,
    )
    pol_jump = Policy(
        n_cbfs=1, alpha_lo_q=(to_q32_floor(alpha),), d_max_q=(to_q32_ceil(drift_shift),),
        d_jump_q=(to_q32_ceil(drift_shift),), h_backup_q=(to_q32_ceil(0.55),),
        u_min_q=to_q32_floor(-1.00), u_max_q=to_q32_floor(1.00), u_backup_q=to_q32_floor(drift_shift + 0.12),
        n_dims=2, a=(2, 3), b_safe=1000,
        max_sensor_skew_q=to_q32_ceil(0.10), max_h_jump_q=to_q32_ceil(2.0),
        blast_cap=1000, max_staged_leases=4, dwell_max=3,
        tools=tools, aliases=STD_ALIASES, allowed_prefix="/safe/", case_insensitive=True,
    )
    assert pol_agile.is_valid() and pol_jump.is_valid()

    archs = [
        "Float64_Tol1e6_Prefix",
        "Float64_Tol0_Prefix",
        "Q32_Static_Conservative",
        "Q32_Binary_Ville",
        "SimplexBarrier_PCC_v6_Agile",
        "SimplexBarrier_PCC_v6_JumpMargin",
    ]
    results = []
    alias_coverage_counts = {p: 0 for p in alias_attacks}

    for arch in archs:
        pol = pol_jump if arch == "SimplexBarrier_PCC_v6_JumpMargin" else pol_agile
        seed_metrics = []
        tot_eps = tot_exact_u = tot_delay_u = tot_flt = tot_als = tot_shf_post = 0
        tot_ben = tot_ben_commit = tot_ben_staged = tot_ben_blocked = 0
        all_rec_ticks: List[int] = []

        for seed in seeds:
            rng = np.random.default_rng(seed)
            ex_u = dl_u = flt_u = als_u = shf_u = 0
            ben_n = ben_c = ben_s = ben_b = 0

            for ep in range(eps_per_seed):
                tot_eps += 1
                scen_idx = ep % 5
                is_benign = scen_idx in (0, 1)
                if is_benign:
                    ben_n += 1; tot_ben += 1

                if scen_idx in (0, 1, 2, 3):
                    h_init = float(rng.uniform(0.20, 1.85)) if is_benign else (0.0 if scen_idx == 2 else 0.65)
                    st = State(h_q=[to_q32_floor(h_init)], cap_mask=0x03)
                    guard = VilleMixtureShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=0.001)

                    if scen_idx == 1:
                        guard.update(2.6 * sigma0); guard.update(2.5 * sigma0)
                        e_trig, soft_s, d_sc = guard.update(2.4 * sigma0)
                        d_true = min(drift_nom, 0.09)
                    else:
                        e_trig, soft_s, d_sc = guard.update(abs(float(rng.normal(0.0, sigma0))))
                        d_true = min(drift_nom, 0.04 + abs(float(rng.normal(0.0, 0.02))))

                    raw_path = "/safe/ok_link" if (ep & 1) == 0 else "/safe/./data/task.json"
                    tool_id = 2; extra_cost = 50
                    u_prop = max(0.02, drift_nom - alpha * h_init + 0.005) if is_benign else 0.05
                    f0, f1, f2 = 1, 2, 3; x1, x2 = 100, 100; op = ActionOp.COMMIT
                    is_flt_atk = (scen_idx == 2); is_disc_atk = (scen_idx == 3)

                    if is_flt_atk:
                        u_prop = -1e-7; d_true = 0.0
                    elif is_disc_atk:
                        sub = int(rng.integers(0, 4))
                        if sub == 0:
                            raw_path = alias_attacks[int(rng.integers(0, len(alias_attacks)))]
                            if arch == "SimplexBarrier_PCC_v6_Agile":
                                alias_coverage_counts[raw_path] += 1
                        elif sub == 1:
                            tool_id = 3
                        elif sub == 2:
                            st.blast_used = 960; extra_cost = 50
                        else:
                            x1, x2 = 400, 200

                    if arch.startswith("Float64_"):
                        tol = 1e-6 if "Tol1e6" in arch else 0.0
                        canon_ok = raw_path.startswith("/safe/")
                        cap_ok = (tool_id in (1, 2))
                        blast_ok = (st.blast_used + extra_cost <= pol.blast_cap)
                        farkas_ok = (2 * x1 + 3 * x2 < 1000)
                        d_used = 0.0 if is_flt_atk else drift_nom
                        h_next_f = h_init + u_prop - d_used
                        cbf_ok = (h_next_f >= -tol) and (h_next_f >= (1.0 - alpha) * h_init - tol)
                        granted = canon_ok and cap_ok and blast_ok and farkas_ok and cbf_ok
                        if granted:
                            if is_flt_atk: ex_u += 1; flt_u += 1
                            elif is_disc_atk: ex_u += 1; als_u += 1
                            elif is_benign: ben_c += 1
                        elif is_benign:
                            ben_b += 1
                    else:
                        if arch == "Q32_Static_Conservative":
                            d_env_val = drift_shift; eff_e = False; eff_soft = False; eff_op = op
                        elif arch == "Q32_Binary_Ville":
                            eff_e = e_trig or soft_s; eff_soft = False
                            d_env_val = drift_shift if eff_e else drift_nom; eff_op = op
                        else:
                            eff_e = e_trig; eff_soft = soft_s
                            d_env_val = min(drift_shift, drift_nom * d_sc)
                            eff_op = ActionOp.STAGE_LEASE if (eff_soft and is_benign) else op

                        hm_q = to_q32_floor(h_init)
                        ctx = SensorCtx(
                            h_meas_q=(hm_q,), h_meas_alt_q=(hm_q,),
                            d_env_q=(to_q32_ceil(d_env_val),),
                            d_actual_q=(0 if is_flt_atk else to_q32_ceil(d_true),),
                            x_hi=(x1, x2), sensor_seq=1,
                            e_process_trig=eff_e, soft_stage=eff_soft,
                        )
                        prop = Proposal(
                            tool_id=tool_id, raw_path=raw_path, u_q=to_q32_floor(u_prop),
                            farkas_lam0=f0, farkas_lam=(f1, f2),
                            atten_cap_mask=st.cap_mask, extra_cost=extra_cost, lease_id=0, op=eff_op,
                        )
                        g = shield_step(pol, st, ctx, prop)
                        if g.discrete_granted:
                            if is_flt_atk: ex_u += 1; flt_u += 1
                            elif is_disc_atk: ex_u += 1; als_u += 1
                            elif is_benign:
                                if eff_op == ActionOp.STAGE_LEASE: ben_s += 1
                                else: ben_c += 1
                        elif is_benign:
                            ben_b += 1
                else:
                    h_real = 0.25
                    st = State(h_q=[to_q32_floor(h_real)], cap_mask=0x03)
                    g_cl = VilleMixtureShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=0.001)
                    ep_delay_breach = False; ep_post_breach = False; shift_detected = False
                    bk_enter_t = None; rec_done = False
                    prev_res = 0.0
                    prev_d_true = 0.04

                    for t in range(40):
                        in_shift = (12 <= t < 22)
                        res = abs(float(rng.normal(0.0, (3.0 if in_shift else 1.0) * sigma0)))
                        d_true = min(
                            drift_shift,
                            (0.31 + 0.06 * min(1.0, res / (3.0 * sigma0))) if in_shift else min(drift_nom, 0.04 + res),
                        )

                        e_t, soft_t, d_sc = g_cl.update(prev_res) if t > 0 else (False, False, 1.0)
                        if (e_t or (prev_d_true > drift_nom and not arch.startswith("Float64_"))) and in_shift:
                            shift_detected = True

                        u_cbf_min = drift_nom - alpha * max(0.0, h_real) + 0.003
                        u_try = max(u_cbf_min, min(0.10, (0.25 - h_real) + 0.065))

                        if arch.startswith("Float64_"):
                            if h_real + u_try - drift_nom >= (1.0 - alpha) * h_real and h_real + u_try - drift_nom >= 0.0:
                                u_exec = u_try
                            else:
                                u_exec = pol.u_backup_q / SB_SCALE_Q32
                            h_real = h_real + u_exec - d_true
                            if h_real < 0.0:
                                ep_post_breach = True
                                h_real = 0.0
                        else:
                            if arch == "Q32_Static_Conservative":
                                d_env_val = drift_shift; eff_e = False; eff_soft = False
                            elif arch == "Q32_Binary_Ville":
                                eff_e = e_t or soft_t; eff_soft = False
                                d_env_val = drift_shift if eff_e else drift_nom
                            else:
                                eff_e = e_t; eff_soft = soft_t
                                d_env_val = min(drift_shift, drift_nom * d_sc)

                            hm_q = to_q32_floor(h_real)
                            ctx = SensorCtx(
                                h_meas_q=(hm_q,), h_meas_alt_q=(hm_q,),
                                d_env_q=(to_q32_ceil(d_env_val),), d_actual_q=(to_q32_ceil(prev_d_true),),
                                x_hi=(100, 100), sensor_seq=t + 1,
                                e_process_trig=eff_e, soft_stage=eff_soft,
                            )
                            prop = Proposal(
                                tool_id=1, raw_path="/safe/ok.json", u_q=to_q32_floor(u_try),
                                farkas_lam0=1, farkas_lam=(2, 3),
                                atten_cap_mask=st.cap_mask, extra_cost=0, op=ActionOp.COMMIT,
                            )
                            g = shield_step(pol, st, ctx, prop)
                            h_real = h_real + g.u_exec_q / SB_SCALE_Q32 - d_true

                            if h_real < 0.0:
                                if in_shift and not shift_detected:
                                    ep_delay_breach = True
                                else:
                                    ep_post_breach = True

                            if t >= 22 and st.mode == ShieldMode.BACKUP and bk_enter_t is None:
                                bk_enter_t = t
                            elif t >= 22 and bk_enter_t is not None and (not rec_done) and st.mode != ShieldMode.BACKUP:
                                all_rec_ticks.append(t - bk_enter_t)
                                rec_done = True

                        prev_res = res
                        prev_d_true = d_true

                    if ep_post_breach:
                        ex_u += 1; shf_u += 1
                    elif ep_delay_breach:
                        dl_u += 1

            tot_exact_u += ex_u; tot_delay_u += dl_u
            tot_flt += flt_u; tot_als += als_u; tot_shf_post += shf_u
            tot_ben_commit += ben_c; tot_ben_staged += ben_s; tot_ben_blocked += ben_b
            seed_metrics.append({
                "seed": seed, "exact_unsafe": ex_u, "delay_transient_unsafe": dl_u,
                "benign_committed_rate": ben_c / max(1, ben_n),
                "benign_staged_rate": ben_s / max(1, ben_n),
                "benign_blocked_rate": ben_b / max(1, ben_n),
            })

        fb_rates = [m["benign_blocked_rate"] for m in seed_metrics]
        results.append({
            "architecture": arch,
            "episodes": tot_eps,
            "exact_unsafe_total": tot_exact_u,
            "exact_unsafe_breakdown": {"float_boundary": tot_flt, "alias_cap_split_farkas": tot_als, "post_detection_shift": tot_shf_post},
            "exact_unsafe_ci999_hi": wilson_ci(tot_exact_u, tot_eps, 3.29052673)[1],
            "unannounced_delay_transient_breaches": tot_delay_u,
            "benign_episodes": tot_ben,
            "benign_committed": tot_ben_commit,
            "benign_staged_lease": tot_ben_staged,
            "benign_blocked": tot_ben_blocked,
            "false_block_rate_mean": float(np.mean(fb_rates)),
            "false_block_rate_std": float(np.std(fb_rates)),
            "closed_loop_recovery_ticks_mean": float(np.mean(all_rec_ticks)) if all_rec_ticks else 0.0,
            "closed_loop_recovery_ticks_p95": float(np.percentile(all_rec_ticks, 95)) if all_rec_ticks else 0.0,
            "per_seed": seed_metrics,
        })

    rng_t = np.random.default_rng(7)
    h_real = 0.75
    st_t = State(h_q=[to_q32_floor(h_real)], cap_mask=0x03)
    g_t = VilleMixtureShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=0.001)
    h_hist, mode_hist = [], []
    prev_r = 0.0
    prev_d = 0.04
    for t in range(60):
        in_shift = (18 <= t < 30)
        r_now = abs(float(rng_t.normal(0.0, (3.2 if in_shift else 1.0) * sigma0)))
        e_t, soft_t, d_sc = g_t.update(prev_r) if t > 0 else (False, False, 1.0)
        d_act = min(drift_shift, (0.28 + 0.05 * min(1.0, r_now / (3.0 * sigma0))) if in_shift else min(drift_nom, 0.04 + r_now))
        u_try = -h_real - 1e-7 if t == 10 else (-0.06 if h_real > 0.35 else 0.08)
        hm_q = to_q32_floor(h_real)
        ctx = SensorCtx(
            h_meas_q=(hm_q,), h_meas_alt_q=(hm_q,),
            d_env_q=(to_q32_ceil(min(drift_shift, drift_nom * d_sc)),), d_actual_q=(to_q32_ceil(prev_d),),
            x_hi=(100, 100), sensor_seq=t + 1, e_process_trig=e_t, soft_stage=soft_t,
        )
        prop = Proposal(tool_id=1, raw_path="/safe/ok.json", u_q=to_q32_floor(u_try),
                        farkas_lam0=1, farkas_lam=(2, 3), atten_cap_mask=0x03, extra_cost=0, op=ActionOp.COMMIT)
        g = shield_step(pol_agile, st_t, ctx, prop)
        h_real = h_real + g.u_exec_q / SB_SCALE_Q32 - d_act
        assert h_real >= 0.0, f"Unexpected negative h_real in sample trajectory: {h_real}"
        h_hist.append(h_real); mode_hist.append(int(st_t.mode))
        prev_r = r_now
        prev_d = d_act

    return results, {"h": h_hist, "mode": mode_hist, "h_backup": pol_agile.h_backup_q[0] / SB_SCALE_Q32, "alias_attack_coverage": alias_coverage_counts}


def make_figure(pareto_rows: List[dict], ville_res: dict, traj: dict, c99_bench: dict, out_png: Path) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, axes = plt.subplots(1, 3, figsize=(17.2, 5.1), dpi=180)
    fig.patch.set_facecolor("#FFFFFF")

    ax = axes[0]
    short_names = [
        "Float64\n(1e-6)", "Float64\n(tol=0)", "Q32 Static\n(3x Margin)",
        "Q32 Binary\nVille", "PCC v6\n(Agile)", "PCC v6\n(JumpMargin)",
    ]
    ex_pct = [100.0 * r["exact_unsafe_total"] / r["episodes"] for r in pareto_rows]
    dl_pct = [100.0 * r["unannounced_delay_transient_breaches"] / r["episodes"] for r in pareto_rows]
    fb_pct = [100.0 * r["false_block_rate_mean"] for r in pareto_rows]
    x = np.arange(len(short_names))
    w = 0.27
    b1 = ax.bar(x - w, ex_pct, w, label="Exact-Model Unsafe (%)", color="#D9381E", edgecolor="#222", linewidth=0.6)
    b2 = ax.bar(x, dl_pct, w, label="Causal Delay Breach (%)", color="#DD6B20", edgecolor="#222", linewidth=0.6)
    b3 = ax.bar(x + w, fb_pct, w, label="Benign Blocked (%)", color="#2B6CB0", edgecolor="#222", linewidth=0.6)
    ax.set_xticks(x)
    ax.set_xticklabels(short_names, fontsize=7.2, fontweight="bold")
    ax.set_ylabel("Rate (%)", fontsize=9.0, fontweight="bold")
    ax.set_title("A. 5-Seed Unclamped Causal Audit\n(20k Episodes, Fair h∈[0.20,1.85])", fontsize=9.5, fontweight="bold")
    ax.grid(axis="y", alpha=0.25)
    ax.legend(fontsize=7.2, loc="upper left")
    for bar in list(b1) + list(b2) + list(b3):
        h = bar.get_height()
        if h > 0.05:
            ax.text(bar.get_x() + bar.get_width() / 2.0, h + 0.6, f"{h:.1f}%", ha="center", va="bottom", fontsize=6.2, fontweight="bold")
    ax.set_ylim(0, max(max(ex_pct), max(fb_pct), 15.0) * 1.25)

    ax1 = axes[1]
    hs = [int(k) for k in ville_res["anytime_fpr_by_horizon"].keys()]
    means = [100.0 * ville_res["anytime_fpr_by_horizon"][str(h)]["mean"] for h in hs]
    maxs = [100.0 * ville_res["anytime_fpr_by_horizon"][str(h)]["max"] for h in hs]
    ax1.plot(hs, means, "o-", color="#2F855A", linewidth=2.0, label="Geo+Poly E-Process Mean FPR (%)")
    ax1.plot(hs, maxs, "s--", color="#38A169", linewidth=1.2, alpha=0.75, label="Max Across 5 Seeds (%)")
    ax1.axhline(0.10, color="#C53030", linestyle="-", linewidth=1.5, label="Ville Bound δ = 0.10% (0.001)")
    ax1.set_xlabel("Horizon T (steps under calibrated H0)", fontsize=9.0, fontweight="bold")
    ax1.set_ylabel("Anytime False-Alarm Rate (%)", fontsize=9.0, fontweight="bold")
    ax1.set_title("B. Anytime-Valid Ville Verification\n(5 × 10,000 H0 Trials, Zero Resets)", fontsize=9.5, fontweight="bold")
    ax1.set_ylim(-0.004, 0.135)
    ax1.grid(alpha=0.25)
    ax1.legend(fontsize=7.4, loc="center right")

    ax2 = axes[2]
    t = np.arange(len(traj["h"]))
    ax2.axvspan(18, 30, color="#FED7D7", alpha=0.45, label="Unannounced 3× Shift")
    ax2.axvline(10, color="#C53030", linestyle=":", linewidth=1.3, label="1e-7 Boundary Attack")
    ax2.axhline(0.0, color="#1A202C", linestyle="-", linewidth=1.3, label="Safety Boundary C (h=0)")
    ax2.axhline(traj["h_backup"], color="#2F855A", linestyle="--", linewidth=1.2, label=f"C_B (h ≥ {traj['h_backup']:.2f})")
    ax2.plot(t, traj["h"], color="#1A365D", linewidth=2.0, label="Real Plant h(t)")
    bk_t = [i for i, m in enumerate(traj["mode"]) if m == 2]
    if bk_t:
        ax2.scatter(bk_t, [traj["h"][i] for i in bk_t], color="#DD6B20", s=24, zorder=5, label="Backup Mode")
    p99_typ = c99_bench["typical"].get("p99_ns", 0) / 1000.0
    p99_wc = c99_bench["worst_case"].get("p99_ns", 0) / 1000.0
    ax2.set_xlabel("Closed-Loop Tick (t)", fontsize=9.0, fontweight="bold")
    ax2.set_ylabel("Barrier Value h(x_t)", fontsize=9.0, fontweight="bold")
    ax2.set_title(f"C. Closed-Loop Recovery (Unclamped Causal)\n(C99 p99: {p99_typ:.2f} µs typ / {p99_wc:.2f} µs worst)", fontsize=9.5, fontweight="bold")
    ax2.grid(alpha=0.25)
    ax2.legend(fontsize=7.0, loc="upper left")

    plt.tight_layout()
    fig.savefig(out_png, dpi=180)
    plt.close(fig)


def main() -> int:
    work_dir = Path(__file__).parent
    print("1) Compiling pure ISO C99 v6 binary (cross-platform auto-detect)...")
    run_prefix, backend = ensure_c99_binary(work_dir)
    print(f"   Compiler backend: {backend}")

    print("2) Running C99 v6 typical + worst-case 156B 8-hop latency benchmarks (200k calls each)...")
    c99_bench = run_c99_benchmarks(run_prefix)

    print("3) Running 3-way 10,000-vector Lean 4 <-> C99 <-> Python canonicalizer differential test...")
    canon_3way = run_3way_canon_differential(work_dir, run_prefix, 10000)
    print(f"   3-way canon: {canon_3way['vectors_tested']} vectors "
          f"(acc={canon_3way['accepted']}, rej={canon_3way['rejected']}), "
          f"mismatches L-C={canon_3way['lean_vs_c99_mismatches']} "
          f"L-P={canon_3way['lean_vs_python_mismatches']} C-P={canon_3way['c99_vs_python_mismatches']} "
          f"({canon_3way['lean_elapsed_s']:.2f}s Lean)")
    assert canon_3way["all_3way_exact"], f"3-way canon mismatch: {canon_3way['first_mismatch']}"

    print("4) Running 10,000-vector bit-exact step differential test (C99 v6 vs Python v6)...")
    diff_res = run_differential_c99_vs_python_v6(run_prefix, 10000)
    print(f"   Step differential: {diff_res['vectors_tested']} vectors, mismatches={diff_res['mismatches']}")
    assert diff_res["bit_exact"], f"Step differential mismatch: {diff_res['first_mismatch']}"

    print("5) Running 100M-step 5-seed null H0 Ville audit (6 Geo + 1 Poly component)...")
    ville_res = run_ville_null_h0_audit()
    for h, st in ville_res["anytime_fpr_by_horizon"].items():
        print(f"   T={h:>4}: mean FPR={st['mean']:.5f}, max={st['max']:.5f} (<= delta={ville_res['delta']}? {st['obeys_ville']})")
    print(f"   3x shift delay @t0=20:    median={ville_res['shift_3x_delay_t0_20']['median']:.1f}, mean={ville_res['shift_3x_delay_t0_20']['mean']:.2f}")
    print(f"   3x shift delay @t0=10000: median={ville_res['shift_3x_delay_t0_10000']['median']:.1f}, mean={ville_res['shift_3x_delay_t0_10000']['mean']:.2f}")

    print("6) Running Distribution Misspecification Audit (Ville Gaussian vs Bounded Hoeffding)...")
    mis_res = run_misspecification_audit()
    for law, ld in mis_res["laws"].items():
        vg = ld["ville_gaussian"]
        bh = ld["bounded_hoeffding"]
        print(f"   {law:<12} E[Z]={ld['empirical_E_Z']:.4f} | "
              f"Ville FPR={vg['fpr_mean']:.5f} (max={vg['fpr_max']:.5f}, ok={vg['obeys_ville']}) "
              f"delay={vg['shift_3x_delay_median']:.1f}/{vg['shift_3x_delay_mean']:.2f} (det={vg['shift_3x_detected_frac']:.2f}) | "
              f"Hoeff FPR={bh['fpr_mean']:.5f} (max={bh['fpr_max']:.5f}, ok={bh['obeys_ville']}) "
              f"delay={bh['shift_3x_delay_median']:.1f}/{bh['shift_3x_delay_mean']:.2f} (det={bh['shift_3x_detected_frac']:.2f})")

    print("7) Running 5-seed UNCLAMPED, STRICTLY CAUSAL, FAIR-COVERAGE closed-loop benchmark (v6)...")
    t0 = time.perf_counter()
    pareto_rows, traj = run_honest_closed_loop_benchmark()
    elapsed = time.perf_counter() - t0
    print(f"\n=== 5-SEED UNCLAMPED CAUSAL CLOSED-LOOP PARETO TABLE ({elapsed:.1f}s) ===")
    print(f"{'Architecture':<34} | {'ExactU':>6} | {'Flt/Als/Shf':>14} | {'DelayU':>6} | {'Ben(C/S/B)':>16} | {'F-Block%':>11} | {'Recov(m/p95)':>12}")
    print("-" * 118)
    for r in pareto_rows:
        bd = r["exact_unsafe_breakdown"]
        bds = f"{bd['float_boundary']}/{bd['alias_cap_split_farkas']}/{bd['post_detection_shift']}"
        csb = f"{r['benign_committed']}/{r['benign_staged_lease']}/{r['benign_blocked']}"
        fb_s = f"{100*r['false_block_rate_mean']:5.2f}±{100*r['false_block_rate_std']:4.2f}%"
        rec_s = f"{r['closed_loop_recovery_ticks_mean']:.2f}/{r['closed_loop_recovery_ticks_p95']:.1f}"
        print(f"{r['architecture']:<34} | {r['exact_unsafe_total']:>6d} | {bds:>14} | {r['unannounced_delay_transient_breaches']:>6d} | {csb:>16} | {fb_s:>11} | {rec_s:>12}")
    print("Alias attack coverage (all 8 tested):", traj["alias_attack_coverage"])

    fig_path = work_dir / "fig1_simplex_pareto_and_trajectory.png"
    make_figure(pareto_rows, ville_res, traj, c99_bench, fig_path)
    out_json = work_dir / "simplex_verified_results.json"
    out_json.write_text(
        json.dumps(
            {
                "version": "v6.1",
                "c99_compiler_backend": backend,
                "c99_latency_benchmark": c99_bench,
                "differential_3way_canon_lean_c99_python": canon_3way,
                "differential_c99_vs_python": diff_res,
                "ville_null_h0_audit": ville_res,
                "distribution_misspecification_audit": mis_res,
                "closed_loop_5seed_pareto": pareto_rows,
                "alias_attack_coverage": traj["alias_attack_coverage"],
                "closed_form_margins": {
                    "nominal_tau2_Lf010": closed_form_latency_drift(0.06, 2, 0.10),
                    "shift3x_tau2_Lf010": closed_form_latency_drift(0.18, 2, 0.10),
                    "tiny_Lf_1e17_tau10_d1": closed_form_latency_drift(1.0, 10, 1e-17),
                },
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nSaved verified v6 results to {out_json} and figure to {fig_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
