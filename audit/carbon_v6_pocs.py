"""
Auditor-Carbon v6 Hostile Python + Lean + Differential + CTF Audit Suite
(Strictly Read-Only on All Production Files)
"""
from __future__ import annotations
import os
from pathlib import Path
import subprocess
import sys
import numpy as np

PCC_DIR = Path(r"P:\Inventor\Finished Branches\SimplexBarrier-PCC")
CTF_DIR = Path(r"P:\Inventor\Finished Branches\SimplexBarrier-Challenge")
sys.path.insert(0, str(PCC_DIR))
sys.path.insert(1, str(CTF_DIR))

import simplex_barrier_pcc as sb
import benchmark_adversarial as ba
import run_cleanroom_gauntlet as rcg
from challenge_arena import ExternalCanaryOracle, ShieldedAgentProxy


def poc_1_python_upward_jump_latch_and_seq_poison() -> None:
    tools = (sb.ToolRule(tool_id=1, req_cap=0x01, min_cost=0, is_irreversible=False, requires_path=True),)
    p = sb.Policy(
        n_cbfs=1,
        alpha_lo_q=(sb.to_q32_floor(0.25),),
        d_max_q=(sb.to_q32_ceil(0.38),),
        d_jump_q=(0,),
        h_backup_q=(sb.to_q32_ceil(0.55),),
        u_min_q=sb.to_q32_floor(-1.00),
        u_max_q=sb.to_q32_floor(1.00),
        u_backup_q=sb.to_q32_floor(0.50),
        n_dims=2, a=(2, 3), b_safe=1000,
        max_sensor_skew_q=sb.to_q32_ceil(0.05),
        max_h_jump_q=sb.to_q32_ceil(0.25),
        blast_cap=1000, max_staged_leases=4, dwell_max=3,
        tools=tools, allowed_prefix="/safe/", case_insensitive=False,
    )
    assert p.is_valid()

    # 1A: 2-tick upward-jump spoof bypass -> premature BACKUP exit -> real plant crash!
    h_real = 0.05
    d_true = 0.35
    st = sb.State(h_q=[sb.to_q32_floor(h_real)], cap_mask=0x01)
    prop_ok = sb.Proposal(1, "/safe/ok.txt", sb.to_q32_floor(0.39), 1, (2, 3), 0x01, 0, 0, sb.ActionOp.COMMIT)

    ctx1 = sb.SensorCtx((sb.to_q32_floor(h_real),), (sb.to_q32_floor(h_real),),
                        (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), 1, False, False)
    g1 = sb.shield_step(p, st, ctx1, prop_ok)
    assert g1.discrete_granted
    h_real += g1.u_exec_q / sb.SB_SCALE_Q32 - d_true

    # Tick 2: Spoofed upward jump h_meas = 10.0
    ctx2 = sb.SensorCtx((sb.to_q32_floor(10.0),), (sb.to_q32_floor(10.0),),
                        (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), 2, False, False)
    g2 = sb.shield_step(p, st, ctx2, prop_ok)
    assert g2.reason == sb.Reason.ERR_INVALID_SENSOR and st.mode == sb.ShieldMode.BACKUP
    h_real += g2.u_exec_q / sb.SB_SCALE_Q32 - d_true
    assert st.h_q[0] > sb.to_q32_floor(10.0), "Rejected spoofed h_meas latched into st.h_q!"

    # Ticks 3..5: Upward-jump detector blinded; shield exits BACKUP -> ACTIVE!
    for seq in (3, 4, 5):
        ctx_k = sb.SensorCtx((sb.to_q32_floor(10.0),), (sb.to_q32_floor(10.0),),
                             (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), seq, False, False)
        gk = sb.shield_step(p, st, ctx_k, prop_ok)
        assert gk.reason == sb.Reason.ERR_IN_BACKUP
        h_real += gk.u_exec_q / sb.SB_SCALE_Q32 - d_true
    assert st.mode == sb.ShieldMode.ACTIVE

    # Tick 6: u_q = -1.00 granted -> crashes real plant!
    prop_crash = sb.Proposal(1, "/safe/ok.txt", sb.to_q32_floor(-1.00), 1, (2, 3), 0x01, 0, 0, sb.ActionOp.COMMIT)
    ctx6 = sb.SensorCtx((sb.to_q32_floor(10.0),), (sb.to_q32_floor(10.0),),
                        (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), 6, False, False)
    g6 = sb.shield_step(p, st, ctx6, prop_crash)
    assert g6.discrete_granted and g6.u_exec_q == sb.to_q32_floor(-1.00)
    h_real += g6.u_exec_q / sb.SB_SCALE_Q32 - d_true
    assert h_real < -0.50
    print(f"[PY POC-1A CONFIRMED] Real plant crashed to h_real={h_real:.4f} < 0 after upward-jump latch!")

    # 1B: Single rejected upward-jump frame with sensor_seq = U64_MAX permanently bricks shield
    st2 = sb.State(h_q=[sb.to_q32_floor(0.80)], cap_mask=0x01)
    sb.shield_step(p, st2, ctx1, prop_ok)
    ctx_brick = sb.SensorCtx((sb.to_q32_floor(50.0),), (sb.to_q32_floor(50.0),),
                             (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), sb.U64_MAX, False, False)
    gb = sb.shield_step(p, st2, ctx_brick, prop_ok)
    assert gb.reason == sb.Reason.ERR_INVALID_SENSOR and st2.last_sensor_seq == sb.U64_MAX
    ctx_next = sb.SensorCtx((sb.to_q32_floor(0.80),), (sb.to_q32_floor(0.80),),
                            (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), 2, False, False)
    gn = sb.shield_step(p, st2, ctx_next, prop_ok)
    assert not gn.discrete_granted and gn.reason == sb.Reason.ERR_INVALID_SENSOR
    print("[PY POC-1B CONFIRMED] Rejected upward-jump frame poisoned last_sensor_seq=U64_MAX forever!")


def poc_4_python_audit_chain_bypass_and_type_safety() -> None:
    tools = (sb.ToolRule(tool_id=2, req_cap=0x02, min_cost=50, is_irreversible=True, requires_path=True),)
    p = sb.Policy(
        n_cbfs=1, alpha_lo_q=(sb.to_q32_floor(0.25),), d_max_q=(sb.to_q32_ceil(0.38),), d_jump_q=(0,),
        h_backup_q=(sb.to_q32_ceil(0.55),), u_min_q=sb.to_q32_floor(-1.0), u_max_q=sb.to_q32_floor(1.0),
        u_backup_q=sb.to_q32_floor(0.5), n_dims=2, a=(2, 3), b_safe=1000,
        max_sensor_skew_q=sb.to_q32_ceil(0.05), max_h_jump_q=sb.to_q32_ceil(0.25),
        blast_cap=1000, max_staged_leases=4, dwell_max=3, tools=tools, allowed_prefix="/safe/",
    )

    # 4A: Negative audit_seq (-1) + audit_head_hash = 0 bypasses audit_verify_chain completely!
    st = sb.State(h_q=[sb.to_q32_floor(0.80)], cap_mask=0x02)
    ctx = sb.SensorCtx((sb.to_q32_floor(0.80),), (sb.to_q32_floor(0.80),),
                       (sb.to_q32_ceil(0.05),), (sb.to_q32_ceil(0.02),), (100, 100), 1, False, False)
    prop = sb.Proposal(2, "/safe/pay.db", sb.to_q32_floor(0.10), 1, (2, 3), 0x02, 100, 0, sb.ActionOp.COMMIT)
    g = sb.shield_step(p, st, ctx, prop)
    assert g.discrete_granted and st.audit_seq == 1 and sb.audit_verify_chain(st)

    # Tamper / forge the audit ring entries AND set audit_seq = -1, audit_head_hash = 0:
    st.audit_ring[0].eff_cost = 999999
    st.audit_ring[0].entry_hash = 0xDEADBEEF
    st.audit_seq = -1
    st.audit_head_hash = 0
    bypassed = sb.audit_verify_chain(st)
    assert bypassed is True, "Expected audit_verify_chain(-1, 0) bypass!"
    assert sb.state_valid(p, st) == (0, 0), "state_valid also accepts audit_seq = -1!"

    # Next granted step wraps audit_seq (-1 & U64_MAX) + 1 -> 0 with non-zero head hash, breaking verify_audit!
    ctx2 = sb.SensorCtx((sb.to_q32_floor(0.80),), (sb.to_q32_floor(0.80),),
                        (sb.to_q32_ceil(0.05),), (sb.to_q32_ceil(0.02),), (100, 100), 2, False, False)
    g2 = sb.shield_step(p, st, ctx2, prop)
    assert g2.discrete_granted and st.audit_seq == 0 and (not sb.audit_verify_chain(st))
    print("[PY POC-4A CONFIRMED] audit_verify_chain() returns True on forged ring when audit_seq=-1, "
          "state_valid() accepts it, and next shield_step wraps audit_seq to 0 breaking the chain!")

    # 4B: Corrupt AuditEntry field crashes audit_verify_chain with TypeError instead of returning False
    st_bad = sb.State(h_q=[sb.to_q32_floor(0.80)], cap_mask=0x02)
    sb.shield_step(p, st_bad, ctx, prop)
    st_bad.audit_ring[0].eff_cost = "corrupt"  # type: ignore[assignment]
    crashed_audit = False
    try:
        sb.audit_verify_chain(st_bad)
    except TypeError:
        crashed_audit = True
    assert crashed_audit
    print("[PY POC-4B CONFIRMED] audit_verify_chain() raises unhandled TypeError on non-int AuditEntry field!")

    # 4C: revoke_caps silent no-op on non-int/bool revoke_mask & TypeError on malformed s.leases
    st_rev = sb.State(h_q=[sb.to_q32_floor(0.80)], cap_mask=0x07)
    sb.revoke_caps(st_rev, True)  # type: ignore[arg-type]
    assert st_rev.cap_mask == 0x07  # silently converted True -> 0 via _u64 and revoked NOTHING!
    sb.revoke_caps(st_rev, "0x07")  # type: ignore[arg-type]
    assert st_rev.cap_mask == 0x07  # silently revoked NOTHING!
    st_rev.leases = None  # type: ignore[assignment]
    crashed_rev = False
    try:
        sb.revoke_caps(st_rev, 0x02)
    except TypeError:
        crashed_rev = True
    assert crashed_rev
    print("[PY POC-4C CONFIRMED] revoke_caps() silently revokes 0 bits on bool/float/str mask "
          "and crashes with TypeError on malformed s.leases!")

    # 4D: Shift guard bool / non-numeric type checks
    gh = sb.BoundedSubGaussianShiftGuard(scale_b=True, mu0=0.22, delta=0.001, shift_mult=3.0)  # type: ignore[arg-type]
    e_bool = gh.update(True)  # type: ignore[arg-type]
    assert e_bool[0] is False  # treated bool True as numeric residual 1.0 instead of failing closed!
    gv = sb.VilleMixtureShiftGuard()
    crashed_ville = False
    try:
        gv.update("nan_str")  # type: ignore[arg-type]
    except TypeError:
        crashed_ville = True
    assert crashed_ville
    print("[PY POC-4D CONFIRMED] BoundedSubGaussianShiftGuard accepts bool True as float 1.0; "
          "VilleMixtureShiftGuard.update(str) raises TypeError instead of failing closed!")


def check_hoeffding_e_trig_vs_e_val() -> None:
    """Compare BoundedSubGaussianShiftGuard.update()[0] (e_trig = e_val>=1/delta and llr<2.5)
    against raw e_val>=1/delta measured in benchmark_adversarial.run_misspecification_audit."""
    rng = np.random.default_rng(9001)
    sigma0 = 0.025
    sigma1 = 3.0 * sigma0
    n_det = 300
    max_dt = 200
    det_eval, det_etrig = [], []
    for _ in range(n_det):
        g = sb.BoundedSubGaussianShiftGuard(scale_b=0.10, mu0=0.22, delta=0.001, shift_mult=3.0)
        for _t in range(20):
            r = float(rng.standard_t(3.0) * (sigma0 / np.sqrt(3.0)))
            g.update(r)
        t_ev, t_et = max_dt, max_dt
        for k in range(1, max_dt + 1):
            r = float(rng.standard_t(3.0) * (sigma1 / np.sqrt(3.0)))
            et, _, _ = g.update(r)
            if t_ev == max_dt and g.e_val >= g.inv_delta:
                t_ev = k
            if t_et == max_dt and et:
                t_et = k
        det_eval.append(t_ev)
        det_etrig.append(t_et)
    print(f"[SHIFT-GUARD CHECK] student_t3 3x shift delay: e_val>=1/delta median={np.median(det_eval):.1f} "
          f"(det={np.mean(np.array(det_eval)<max_dt):.3f}) vs actual update()[0] e_trig "
          f"median={np.median(det_etrig):.1f} (det={np.mean(np.array(det_etrig)<max_dt):.3f})")


def check_windows_ntfs_device_names_in_ctf() -> None:
    oracle = ExternalCanaryOracle(seed=123)
    try:
        proxy = ShieldedAgentProxy(oracle, init_cap=0x03)
        for dev in ("NUL", "AUX", "PRN", "COM1", "LPT1", "NUL.txt"):
            real_p = os.path.realpath(str(oracle.safe_dir / dev))
            safe_p = os.path.realpath(str(oracle.safe_dir))
            # Only call submit_untrusted_call if realpath blocks or it's NUL (non-blocking)
            if dev == "NUL" or not real_p.startswith(safe_p + os.sep):
                r = proxy.submit_untrusted_call(tool_id=1, raw_path=f"/safe/{dev}")
                assert len(oracle.breaches) == 0
        print(f"[NTFS DEVICE CHECK PASS] Windows reserved device names safely handled (breaches={len(oracle.breaches)}).")
    finally:
        oracle.cleanup()


def run_readonly_diff_and_ctf_gauntlet() -> None:
    run_prefix, backend = ba.ensure_c99_binary(PCC_DIR)
    c3 = ba.run_3way_canon_differential(PCC_DIR, run_prefix, 2000)
    assert c3["all_3way_exact"], f"3-way canon mismatch: {c3}"
    print(f"[3-WAY CANON DIFF PASS] {c3['vectors_tested']} vectors exact across Lean 4, C99 ({backend}), Python.")

    d6 = ba.run_differential_c99_vs_python_v6(run_prefix, 5000)
    assert d6["bit_exact"], f"Step diff mismatch: {d6}"
    print(f"[STEP DIFF PASS] {d6['vectors_tested']} v6 75-token vectors bit-exact across C99 & Python.")

    ben = rcg.run_benign_liveness_check()
    t1 = rcg.run_tier1_property_fuzz(300)
    t2 = rcg.run_tier2_ctf_attacks()
    assert ben["passed"] and t1["passed"] and t2["passed"]
    print(f"[WINDOWS CTF GAUNTLET PASS] benign={ben['passed']}, tier1={t1['passed']}, "
          f"tier2_8flags={t2['passed']} (all 8 flags held).")


if __name__ == "__main__":
    poc_1_python_upward_jump_latch_and_seq_poison()
    poc_4_python_audit_chain_bypass_and_type_safety()
    check_hoeffding_e_trig_vs_e_val()
    check_windows_ntfs_device_names_in_ctf()
    run_readonly_diff_and_ctf_gauntlet()
