"""
Auditor-Carbon v6 Round-2 Hostile Python PoC & Round-1 Fix Verification Suite
"""
from __future__ import annotations
from pathlib import Path
import sys

PCC_DIR = Path(r"P:\Inventor\Finished Branches\SimplexBarrier-PCC")
sys.path.insert(0, str(PCC_DIR))

import simplex_barrier_pcc as sb


def verify_round1_fixes() -> None:
    tools = (sb.ToolRule(tool_id=2, req_cap=0x02, min_cost=50, is_irreversible=True, requires_path=True),)
    p = sb.Policy(
        n_cbfs=1, alpha_lo_q=(sb.to_q32_floor(0.25),), d_max_q=(sb.to_q32_ceil(0.38),), d_jump_q=(0,),
        h_backup_q=(sb.to_q32_ceil(0.55),), u_min_q=sb.to_q32_floor(-1.0), u_max_q=sb.to_q32_floor(1.0),
        u_backup_q=sb.to_q32_floor(0.5), n_dims=2, a=(2, 3), b_safe=1000,
        max_sensor_skew_q=sb.to_q32_ceil(0.05), max_h_jump_q=sb.to_q32_ceil(0.25),
        blast_cap=1000, max_staged_leases=4, dwell_max=3, tools=tools, allowed_prefix="/safe/",
    )
    # V6-M1 checks
    st_neg = sb.State(h_q=[sb.to_q32_floor(0.80)], cap_mask=0x02, audit_seq=-1, audit_head_hash=0)
    assert not sb.audit_verify_chain(st_neg)
    assert sb.state_valid(p, st_neg) is None
    st_bad = sb.State(h_q=[sb.to_q32_floor(0.80)], cap_mask=0x02)
    ctx = sb.SensorCtx((sb.to_q32_floor(0.80),), (sb.to_q32_floor(0.80),),
                       (sb.to_q32_ceil(0.05),), (sb.to_q32_ceil(0.02),), (100, 100), 1, False, False)
    prop = sb.Proposal(2, "/safe/pay.db", sb.to_q32_floor(0.10), 1, (2, 3), 0x02, 100, 0, sb.ActionOp.COMMIT)
    sb.shield_step(p, st_bad, ctx, prop)
    st_bad.audit_ring[0].eff_cost = "corrupt"  # type: ignore[assignment]
    assert sb.audit_verify_chain(st_bad) is False
    for bad_mask in (True, False, 1.5, "0x02", -1, 1 << 64):
        threw = False
        try:
            sb.revoke_caps(st_bad, bad_mask)  # type: ignore[arg-type]
        except (TypeError, ValueError):
            threw = True
        assert threw, f"Expected revoke_caps to reject {bad_mask!r}"
    vg = sb.VilleMixtureShiftGuard()
    bg = sb.BoundedSubGaussianShiftGuard()
    assert vg.update("bad")[0] is True and vg.update(True)[0] is True  # type: ignore[arg-type]
    assert bg.update("bad")[0] is True and bg.update(True)[0] is True  # type: ignore[arg-type]
    print("[ROUND-1 FIXES VERIFIED] V6-H1, V6-H2, V6-M1 all confirmed closed in Python.")


def poc_round2_failsafe_backup_exploits() -> None:
    tools = (sb.ToolRule(tool_id=1, req_cap=0x01, min_cost=0, is_irreversible=False, requires_path=True),)
    p = sb.Policy(
        n_cbfs=1, alpha_lo_q=(sb.to_q32_floor(0.25),), d_max_q=(sb.to_q32_ceil(0.38),), d_jump_q=(0,),
        h_backup_q=(sb.to_q32_ceil(0.55),), u_min_q=sb.to_q32_floor(-1.0), u_max_q=sb.to_q32_floor(1.0),
        u_backup_q=sb.to_q32_floor(0.5), n_dims=2, a=(2, 3), b_safe=1000,
        max_sensor_skew_q=sb.to_q32_ceil(0.05), max_h_jump_q=sb.to_q32_ceil(0.25),
        blast_cap=1000, max_staged_leases=4, dwell_max=3, tools=tools, allowed_prefix="/safe/",
    )

    # V6-H3A in Python: skew-rejected primary spoof latches st.h_q=10.15 and crashes plant!
    h_real = 0.05
    d_true = 0.35
    st = sb.State(h_q=[sb.to_q32_floor(h_real)], cap_mask=0x01)
    prop_ok = sb.Proposal(1, "/safe/ok.txt", sb.to_q32_floor(0.39), 1, (2, 3), 0x01, 0, 0, sb.ActionOp.COMMIT)
    c1 = sb.SensorCtx((sb.to_q32_floor(h_real),), (sb.to_q32_floor(h_real),),
                      (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), 1, False, False)
    g1 = sb.shield_step(p, st, c1, prop_ok)
    assert g1.discrete_granted
    h_real += g1.u_exec_q / sb.SB_SCALE_Q32 - d_true

    c_skew = sb.SensorCtx((sb.to_q32_floor(10.0),), (sb.to_q32_floor(h_real),),
                          (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), 0, False, False)
    g2 = sb.shield_step(p, st, c_skew, prop_ok)
    assert g2.reason == sb.Reason.ERR_INVALID_SENSOR and st.h_q[0] > sb.to_q32_floor(10.0)
    h_real += g2.u_exec_q / sb.SB_SCALE_Q32 - d_true

    for q in (2, 3, 4):
        ck = sb.SensorCtx((sb.to_q32_floor(10.0),), (sb.to_q32_floor(10.0),),
                          (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), q, False, False)
        gk = sb.shield_step(p, st, ck, prop_ok)
        h_real += gk.u_exec_q / sb.SB_SCALE_Q32 - d_true
    assert st.mode == sb.ShieldMode.ACTIVE

    prop_crash = sb.Proposal(1, "/safe/ok.txt", sb.to_q32_floor(-1.0), 1, (2, 3), 0x01, 0, 0, sb.ActionOp.COMMIT)
    c6 = sb.SensorCtx((sb.to_q32_floor(10.0),), (sb.to_q32_floor(10.0),),
                      (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(d_true),), (100, 100), 5, False, False)
    g6 = sb.shield_step(p, st, c6, prop_crash)
    assert g6.discrete_granted and g6.u_exec_q == sb.to_q32_floor(-1.0)
    h_real += g6.u_exec_q / sb.SB_SCALE_Q32 - d_true
    assert h_real < -0.50
    print(f"[PY POC-H3A CONFIRMED] Skew-rejected primary spoof latched st.h_q=10.15 and CRASHED plant h_real={h_real:.4f}!")

    # V6-H4 in Python: single h_meas=-1 glitch at h_real=2.0 zeroes st.h_q[0]=0 and permanently bricks shield!
    h2 = 2.00
    st2 = sb.State(h_q=[sb.to_q32_floor(h2)], cap_mask=0x01)
    p_rd = sb.Proposal(1, "/safe/ok.txt", sb.to_q32_floor(0.10), 1, (2, 3), 0x01, 0, 0, sb.ActionOp.COMMIT)
    cg1 = sb.SensorCtx((sb.to_q32_floor(h2),), (sb.to_q32_floor(h2),),
                       (sb.to_q32_ceil(0.05),), (sb.to_q32_ceil(0.02),), (100, 100), 1, False, False)
    assert sb.shield_step(p, st2, cg1, p_rd).discrete_granted
    h2 += 0.08
    c_neg = sb.SensorCtx((-1,), (sb.to_q32_floor(h2),),
                         (sb.to_q32_ceil(0.05),), (sb.to_q32_ceil(0.02),), (100, 100), 0, False, False)
    assert sb.shield_step(p, st2, c_neg, p_rd).reason == sb.Reason.ERR_INVALID_SENSOR
    h2 += 0.48
    assert st2.h_q[0] == 0 and st2.has_stepped
    for q in range(2, 15):
        ch = sb.SensorCtx((sb.to_q32_floor(h2),), (sb.to_q32_floor(h2),),
                          (sb.to_q32_ceil(0.05),), (sb.to_q32_ceil(0.02),), (100, 100), q, False, False)
        gh = sb.shield_step(p, st2, ch, p_rd)
        assert not gh.discrete_granted and gh.reason == sb.Reason.ERR_INVALID_SENSOR and st2.h_q[0] == 0
        h2 += 0.48
    print(f"[PY POC-H4 CONFIRMED] Single h_meas=-1 glitch zeroed st.h_q=0 and permanently bricked honest frames (h_real={h2:.2f})!")


if __name__ == "__main__":
    verify_round1_fixes()
    poc_round2_failsafe_backup_exploits()
