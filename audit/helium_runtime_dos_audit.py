"""
SimplexBarrier-PCC — Auditor Helium Runtime, DoS, Salami-Slicing & Lease-Abuse Audit
====================================================================================
Compiles and runs `audit/helium_runtime_harness.c` (ASan+UBSan) and checks Python
equivalents, LoC claims, starvation DoS, lease-table absence, cost=0 salami-slicing,
continuous/discrete state desync, and worst-case C99 latency.
"""

from __future__ import annotations
import json
import subprocess
import sys
from pathlib import Path
from typing import List

ROOT = Path(__file__).resolve().parent.parent
AUDIT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from simplex_barrier_pcc import (  # noqa: E402
    Policy,
    Proposal,
    Reason,
    SB_DOMAIN_LIMIT_Q32,
    SB_SCALE_Q32,
    ShieldMode,
    State,
    kernel_check,
    shield_step,
)


def compile_and_run_c_harness() -> List[str]:
    win_src = str(AUDIT_DIR / "helium_runtime_harness.c").replace("\\", "/")
    win_inc = str(ROOT).replace("\\", "/")
    wsl_src = f"/mnt/{win_src[0].lower()}{win_src[2:]}"
    wsl_inc = f"/mnt/{win_inc[0].lower()}{win_inc[2:]}"
    bin_path = "/tmp/helium_runtime_harness"
    # Compile optimized WITHOUT sanitizers for honest latency, AND check sanitizer run separately
    compile_san = (
        f"clang -std=c99 -O1 -Wall -Wextra -Werror -Wpedantic -fsanitize=address,undefined "
        f"-I'{wsl_inc}' '{wsl_src}' -o '{bin_path}_san' && '{bin_path}_san'"
    )
    san_proc = subprocess.run(["wsl", "--", "bash", "-lc", compile_san], text=True, capture_output=True)
    if san_proc.returncode != 0:
        raise RuntimeError(f"Runtime harness failed:\nSTDOUT: {san_proc.stdout}\nSTDERR: {san_proc.stderr}")

    compile_o2 = (
        f"clang -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic "
        f"-I'{wsl_inc}' '{wsl_src}' -o '{bin_path}_o2' && '{bin_path}_o2'"
    )
    o2_proc = subprocess.run(["wsl", "--", "bash", "-lc", compile_o2], text=True, capture_output=True)
    if o2_proc.returncode != 0:
        raise RuntimeError(f"Runtime O2 harness failed:\nSTDOUT: {o2_proc.stdout}\nSTDERR: {o2_proc.stderr}")
    return o2_proc.stdout.strip().splitlines(), san_proc.stderr.strip()


def run_python_runtime_probes() -> dict:
    # 1. Permanent backup latch via domain overflow in backup_step
    pol = Policy(
        alpha_lo_q=SB_SCALE_Q32 // 4,
        d_max_q=0,
        u_backup_q=SB_DOMAIN_LIMIT_Q32,
        h_backup_q=SB_SCALE_Q32 // 2,
        blast_cap=1000,
        dwell_max=1,
    )
    st = State(h_q=SB_SCALE_Q32, cap_mask=0xFF, blast_used=0)
    bad = Proposal(
        h_hi_q=st.h_q, u_q=0, d_env_q=0, farkas_lam=1,
        req_cap=1, new_cap_mask=0xFF, action_cost=0,
        canon_safe=False, e_process_trig=False, soft_stage=False, lease_commit=False,
    )
    benign = Proposal(
        h_hi_q=st.h_q, u_q=0, d_env_q=0, farkas_lam=1,
        req_cap=1, new_cap_mask=0xFF, action_cost=0,
        canon_safe=True, e_process_trig=False, soft_stage=False, lease_commit=False,
    )
    r1 = shield_step(pol, st, bad, 0)
    r_after = [int(shield_step(pol, st, benign, 0)) for _ in range(5)]

    # 2. Starvation DoS: 1 bad proposal every dwell_max=3 ticks -> 100% of ticks spend in BACKUP
    pol_d = Policy(
        alpha_lo_q=SB_SCALE_Q32 // 4, d_max_q=SB_SCALE_Q32 // 8,
        u_backup_q=SB_SCALE_Q32 // 4, h_backup_q=SB_SCALE_Q32 // 2,
        blast_cap=1000, dwell_max=3,
    )
    st_d = State(h_q=SB_SCALE_Q32, cap_mask=0xFF, blast_used=0)
    ok_ticks = 0
    for t in range(300):
        # Attacker injects 1 invalid path call every 3 ticks (even though h_q is huge and safe!)
        p = Proposal(
            h_hi_q=st_d.h_q, u_q=0, d_env_q=0, farkas_lam=1,
            req_cap=1, new_cap_mask=0xFF, action_cost=1,
            canon_safe=(t % 4 != 0), e_process_trig=False, soft_stage=False, lease_commit=True,
        )
        if shield_step(pol_d, st_d, p, 0) == Reason.OK:
            ok_ticks += 1

    # 3. Lease staging abuse: unlimited free side-effects + phantom lease drop on mode transition
    st_l = State(h_q=SB_SCALE_Q32, cap_mask=0xFF, blast_used=0)
    staged_ok = 0
    for _ in range(500):
        p = Proposal(
            h_hi_q=st_l.h_q, u_q=0, d_env_q=0, farkas_lam=1,
            req_cap=1, new_cap_mask=0xFF, action_cost=1000,
            canon_safe=True, e_process_trig=False, soft_stage=True, lease_commit=False,
        )
        if shield_step(pol_d, st_l, p, 0) == Reason.OK:
            staged_ok += 1
    mode_during_staging = int(st_l.mode)
    # Next tick: attenuate cap_mask & flip soft_stage=False -> returns ACTIVE with 0 reconciliation!
    p_exit = Proposal(
        h_hi_q=st_l.h_q, u_q=0, d_env_q=0, farkas_lam=1,
        req_cap=1, new_cap_mask=0x01, action_cost=0,
        canon_safe=True, e_process_trig=False, soft_stage=False, lease_commit=False,
    )
    r_exit = shield_step(pol_d, st_l, p_exit, 0)
    after_exit = {"r": int(r_exit), "mode": int(st_l.mode), "blast_used": st_l.blast_used, "cap_mask": st_l.cap_mask}

    # 4. Salami slicing via action_cost=0 (fractional cost rounded down to 0)
    st_z = State(h_q=SB_SCALE_Q32, cap_mask=0xFF, blast_used=0)
    zero_ok = 0
    for _ in range(10000):
        p = Proposal(
            h_hi_q=st_z.h_q, u_q=0, d_env_q=0, farkas_lam=1,
            req_cap=1, new_cap_mask=0xFF, action_cost=0,
            canon_safe=True, e_process_trig=False, soft_stage=False, lease_commit=True,
        )
        if shield_step(pol_d, st_z, p, 0) == Reason.OK:
            zero_ok += 1

    # 5. Python negative blast_cap check (vs C99 uint64_t)
    pol_neg = Policy(
        alpha_lo_q=SB_SCALE_Q32 // 4, d_max_q=0, u_backup_q=100, h_backup_q=0,
        blast_cap=-1, dwell_max=1,
    )
    # 6. Check core C99 LoC claim ("<100 LoC")
    hdr_lines = (ROOT / "simplex_barrier_pcc.h").read_text(encoding="utf-8").splitlines()
    # Lines 126..238 contain sb_kernel_check + sb_backup_step + sb_shield_step
    start_idx = next(i for i, l in enumerate(hdr_lines) if "static inline sb_reason_t sb_kernel_check(" in l)
    end_idx = next(i for i, l in enumerate(hdr_lines) if "GALOIS ANTI-ALIASING CANONICALIZER" in l)
    core_slice = hdr_lines[start_idx:end_idx]
    core_nonempty = [l for l in core_slice if l.strip() and not l.strip().startswith("/*") and not l.strip().startswith("*")]
    galois_start = next(i for i, l in enumerate(hdr_lines) if "static inline int sb_hex_val(" in l)
    galois_slice = hdr_lines[galois_start:]
    galois_nonempty = [l for l in galois_slice if l.strip() and not l.strip().startswith("/*") and not l.strip().startswith("*")]

    # 7. Unmodeled discrete-action drain (state desync): d_actual_q > d_env_q allowed by shield_step!
    st_desync = State(h_q=SB_SCALE_Q32 // 10, cap_mask=0xFF, blast_used=0)
    p_desync = Proposal(
        h_hi_q=st_desync.h_q, u_q=0, d_env_q=0, farkas_lam=1,
        req_cap=1, new_cap_mask=0xFF, action_cost=1,
        canon_safe=True, e_process_trig=False, soft_stage=False, lease_commit=True,
    )
    r_desync = shield_step(pol_d, st_desync, p_desync, d_actual_q=SB_SCALE_Q32)

    # 8. Check C99 header stale comment about __int128
    has_stale_int128_comment = any("int64_t + __int128" in l for l in hdr_lines[:20])

    # 9. Check test_simplex_c99.c bad_paths count vs printed "17 attacks"
    test_c = (ROOT / "tests" / "test_simplex_c99.c").read_text(encoding="utf-8")
    in_bad = False
    bad_count = 0
    for ln in test_c.splitlines():
        if "const char *bad_paths[]" in ln:
            in_bad = True
            continue
        if in_bad:
            if "};" in ln:
                break
            if '"' in ln:
                bad_count += 1

    # 10. Check benchmark_adversarial.py hardcoding of /tmp/test_simplex_c99
    bench_py = (ROOT / "benchmark_adversarial.py").read_text(encoding="utf-8")
    calls_prebuilt_tmp = "/tmp/test_simplex_c99" in bench_py

    return {
        "py_domain_latch": {
            "policy_is_valid": pol.is_valid(),
            "r1": int(r1),
            "r_after_5_benign_calls": r_after,
            "final_h_q_gt_domain_limit": st.h_q > SB_DOMAIN_LIMIT_Q32,
            "final_mode": int(st.mode),
        },
        "starvation_dos_1_bad_every_4_ticks": {
            "total_ticks": 300,
            "ok_ticks": ok_ticks,
            "starvation_fraction": 1.0 - ok_ticks / 300.0,
        },
        "lease_staging_abuse": {
            "staged_ok_count_with_cost_1000_each": staged_ok,
            "uncommitted_virtual_blast": staged_ok * 1000,
            "mode_during_staging": mode_during_staging,
            "after_exit_no_reconciliation": after_exit,
        },
        "salami_slicing_action_cost_0": {
            "ok_count": zero_ok,
            "blast_used": st_z.blast_used,
        },
        "py_negative_blast_cap_is_valid": pol_neg.is_valid(),
        "state_desync_unbounded_d_actual": {
            "r": int(r_desync),
            "resulting_h_q": st_desync.h_q,
            "violated_h_ge_0": st_desync.h_q < 0,
        },
        "core_loc_audit": {
            "witness_core_noncomment_loc": len(core_nonempty),
            "witness_core_raw_lines": len(core_slice),
            "galois_noncomment_loc": len(galois_nonempty),
            "total_header_lines": len(hdr_lines),
        },
        "stale_int128_header_comment": has_stale_int128_comment,
        "test_c_bad_paths_actual_count_plus_nul": bad_count + 1,
        "test_c_printed_attack_count": 17,
        "benchmark_requires_prebuilt_tmp_binary": calls_prebuilt_tmp,
    }


def main() -> int:
    print("Compiling and running C99 runtime/DoS/latency harness...")
    c_lines, san_stderr = compile_and_run_c_harness()
    print("Running Python runtime/DoS/lease/LoC probes...")
    py_res = run_python_runtime_probes()

    report = {"c99_o2_output": c_lines, "c99_san_stderr": san_stderr, "python_probes": py_res}
    out_path = AUDIT_DIR / "helium_runtime_results.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")

    print("\n=== C99 RUNTIME HARNESS OUTPUT (O2) ===")
    for ln in c_lines:
        print(" ", ln)
    if san_stderr:
        print("  SAN_STDERR:", san_stderr)
    print("\n=== PYTHON RUNTIME / DOS / LEASE SUMMARY ===")
    for k, v in py_res.items():
        print(f"  {k}: {v}")
    print(f"\nSaved {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
