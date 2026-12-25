"""opus v6.1 round-2 PoCs: re-check F1/F1b/F2 and new residual F1c (invalid frame w/ low consistent h_meas)."""
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from simplex_barrier_pcc import (Policy, ToolRule, SensorCtx, Proposal, State, ShieldMode, Reason,
                                 shield_step, SB_SCALE_Q32 as S)

def pol(**kw):
    base = dict(n_cbfs=1, alpha_lo_q=(S // 4,), d_max_q=(S // 10,), d_jump_q=(0,), h_backup_q=(S // 2,),
                u_min_q=-S, u_max_q=S, u_backup_q=S // 5, n_dims=1, a=(1,), b_safe=1000,
                max_sensor_skew_q=S // 20, max_h_jump_q=S // 4, blast_cap=10000, max_staged_leases=4,
                dwell_max=3, tools=(ToolRule(1, 0, 0, False, False),), aliases=(), allowed_prefix="/safe/")
    base.update(kw); p = Policy(**base); assert p.is_valid(); return p

def ctx(seq, h, x=10, d_act=S // 20):
    return SensorCtx((h,), (h,), (S // 10,), (d_act,), (x,), seq, False, False)

PROP = Proposal(1, "/safe/x", S // 5, 1, (1,), 0, 0)
H = 10 * S
def run(bad):
    p = pol(); s = State(h_q=[H], cap_mask=0)
    shield_step(p, s, ctx(1, H), PROP)
    shield_step(p, s, bad, PROP)
    hq = s.h_q[0]
    rs = [shield_step(p, s, ctx(3 + i, H), PROP).reason.name for i in range(200)]
    return dict(h_q_after_bad=hq, honest_reasons=sorted(set(rs)), final_mode=s.mode.name)

out = {
    "F1_dact_gt_2p60": run(SensorCtx((H,), (H,), (S // 10,), ((1 << 60) + 1,), (10,), 2, False, False)),
    "F1b_dact_2p60": run(SensorCtx((H,), (H,), (S // 10,), (1 << 60,), (10,), 2, False, False)),
    # F1c: frame invalid ONLY because x_hi<0; h_meas/alt are a consistent glitch to 0 -> trusted for down-anchor
    "F1c_xhi_neg_low_h": run(ctx(2, 0, x=-1)),
    # F1d: same with the sensor-invalid cause being d_env > d_max on channel itself excluded; use x_hi > 2^27
    "F1d_xhi_huge_low_h": run(ctx(2, 0, x=(1 << 27) + 1)),
}
p = pol(); s = State(h_q=[H], cap_mask=0); shield_step(p, s, ctx(1, H), PROP)
g = shield_step(p, s, ctx(2, H), None)
out["F2_none_prop"] = dict(reason=g.reason.name, mode=s.mode.name)
for k, v in out.items():
    print(k, v)
