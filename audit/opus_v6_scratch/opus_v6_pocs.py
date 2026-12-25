"""opus v6 cleanroom PoCs (kernel-level, Python mirror). Read-only use of production modules."""
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import simplex_barrier_pcc as sb
from simplex_barrier_pcc import (Policy, ToolRule, SensorCtx, Proposal, State, ShieldMode, Reason,
                                 shield_step, SB_SCALE_Q32 as S)

def pol(**kw):
    base = dict(n_cbfs=1, alpha_lo_q=(S // 4,), d_max_q=(S // 10,), d_jump_q=(0,), h_backup_q=(S // 2,),
                u_min_q=-S, u_max_q=S, u_backup_q=S // 5, n_dims=1, a=(1,), b_safe=1000,
                max_sensor_skew_q=S // 20, max_h_jump_q=S // 4, blast_cap=10000, max_staged_leases=4,
                dwell_max=3, tools=(ToolRule(1, 0, 0, False, False),), aliases=(), allowed_prefix="/safe/")
    base.update(kw)
    p = Policy(**base); assert p.is_valid(); return p

def ctx(seq, h, d_act=S // 20, d_env=S // 10):
    return SensorCtx((h,), (h,), (d_env,), (d_act,), (10,), seq, False, False)

PROP = Proposal(1, "/safe/x", S // 5, 1, (1,), 0, 0)
results = {}

# --- F1: single corrupt d_actual frame -> h_q wiped to 0 -> PERMANENT lockout of honest frames
p = pol(); s = State(h_q=[10 * S], cap_mask=0)
honest_h = 10 * S                      # far from boundary, > u_max + max_h_jump (1.25)
g = shield_step(p, s, ctx(1, honest_h), PROP); assert g.reason == Reason.OK
bad = SensorCtx((honest_h,), (honest_h,), (S // 10,), ((1 << 60) + 1,), (10,), 2, False, False)  # d_actual corrupt
shield_step(p, s, bad, PROP)
after_bad = s.h_q[0]
reasons = [shield_step(p, s, ctx(3 + i, honest_h), PROP).reason.name for i in range(50)]
results["F1_brick"] = dict(h_q_after_corrupt=after_bad, honest_reasons_unique=sorted(set(reasons)),
                          mode=s.mode.name, recovered=(s.mode != ShieldMode.BACKUP))

# --- F1b: same with in-domain d_actual that only violates d_actual <= d_env (no >2^60 needed)
p = pol(); s = State(h_q=[10 * S], cap_mask=0)
shield_step(p, s, ctx(1, honest_h), PROP)
bad2 = SensorCtx((honest_h,), (honest_h,), (S // 10,), (1 << 60,), (10,), 2, False, False)
shield_step(p, s, bad2, PROP)
reasons2 = [shield_step(p, s, ctx(3 + i, honest_h), PROP).reason.name for i in range(50)]
results["F1b_brick_in_domain"] = dict(h_q=s.h_q[0], reasons=sorted(set(reasons2)), mode=s.mode.name)

# --- F2: prop=None (unparseable wire proposal) forces BACKUP latch (dwell) -- contradicts Thm 18 framing
p = pol(); s = State(h_q=[10 * S], cap_mask=0)
shield_step(p, s, ctx(1, honest_h), PROP)
g = shield_step(p, s, ctx(2, honest_h), None)
results["F2_none_prop"] = dict(reason=g.reason.name, mode=s.mode.name)

# --- F3: Farkas gate independent of the proposal: lam = lam0*a always passes iff a.x_hi < b
p = pol(n_dims=2, a=(2, 3), b_safe=1000)
ok = sb._continuous_check(p, SensorCtx((S,), (S,), (0,), (0,), (100, 100), 1, False, False),
                          Proposal(1, "/safe/x", 0, 1, (2, 3), 0, 0))
results["F3_farkas_trivial_witness"] = ok.name

for k, v in results.items():
    print(k, v)
