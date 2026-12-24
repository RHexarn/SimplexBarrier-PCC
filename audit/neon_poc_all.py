"""
neon_poc_all.py — Hostile Formal & Statistical Audit PoC Suite (auditor-neon)
=============================================================================
Independently tests and produces runnable counterexamples for:
  P1: AnytimeValidShiftGuard VIOLATES Ville's Inequality & Supermartingale Property
      (Analytical E[E_1 | H0] = 1.4843 > 1 + Monte Carlo empirical false-alarm rate
       vs claimed delta = 0.001, contrasted with a genuine mixture e-process).
  P2: AnytimeValidShiftGuard.update(float('nan')) SILENTLY RESETS shift alarm to nominal!
  P3: closed_form_latency_drift catastrophic cancellation to 0.0 for small positive L_f.
  P4: Python trust-boundary spoofing & unchecked negative int (cap_mask = -1, blast_used = -1000).
  P5: Multi-step real-vs-quantized drift AND Z3 proof that `hHi` is mathematically redundant
      for additive dynamics `H+U-D` (contradicting HOSTILE_AUDIT_REPORT Bug #1 claim) while
      still failing if `s.h_q` ever overestimates `H_t * S` (uncoupled real plant).
  P6: 1-step SB_DOMAIN_LIMIT_Q32 permanent deadlock & Lean <-> Python/C99 spec drift.
  P7: Z3 SAT counterexamples exposing gaps in verify_z3_certificates.py Proofs 1 & 3.
"""

from __future__ import annotations
import math
import sys
from decimal import Decimal, getcontext
from pathlib import Path

import numpy as np
import z3

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from simplex_barrier_pcc import (
    AnytimeValidShiftGuard,
    Policy,
    Proposal,
    Reason,
    SB_DOMAIN_LIMIT_Q32,
    SB_SCALE_Q32,
    ShieldMode,
    State,
    closed_form_latency_drift,
    kernel_check,
    shield_step,
    to_q32_ceil,
    to_q32_floor,
)


def poc_p1_ville_inequality_violation() -> None:
    print("\n=== PoC P1 (CRITICAL): AnytimeValidShiftGuard Violates Ville's Inequality ===")
    sigma0 = 0.025
    shift_mult = 3.0
    sigma1 = sigma0 * shift_mult
    delta = 0.001
    log_thresh = math.log(1.0 / delta)

    # 1. Exact analytical E_{H0}[tilde_E_1] where tilde_E_1 = max(1, L_1)
    c = math.sqrt((2.0 * math.log(shift_mult)) / (1.0 - 1.0 / (shift_mult ** 2)))
    p_below = math.erf(c / math.sqrt(2.0))
    p_h1_tail = math.erfc((c / shift_mult) / math.sqrt(2.0))
    exact_e1 = p_below + p_h1_tail
    print(f"  Analytical threshold |Z| >= c = {c:.6f}")
    print(f"  P_H0(L_1 < 1) = {p_below:.6f}, E_H0[L_1 * 1(L_1 >= 1)] = {p_h1_tail:.6f}")
    print(f"  EXACT E_H0[tilde_E_1] = {exact_e1:.6f}  (MUST be <= 1.0 for supermartingale -> STRICT SUBMARTINGALE!)")

    rng = np.random.default_rng(20261224)
    a_const = math.log(sigma0 / sigma1)
    b_const = 0.5 * (1.0 / (sigma0 * sigma0) - 1.0 / (sigma1 * sigma1))

    # Cross-check exact class parity against vectorized implementation
    for _ in range(5):
        g = AnytimeValidShiftGuard(sigma0=sigma0, shift_mult=shift_mult, delta=delta)
        xs = rng.normal(0.0, sigma0, size=200)
        log_e_v = 0.0
        llr_v = 4.0
        for x in xs:
            et_cls, _, _ = g.update(float(x))
            llr_inc = a_const + b_const * (float(x) ** 2)
            log_e_v = max(0.0, min(20.0, log_e_v + llr_inc))
            llr_v = max(-10.0, min(6.0, 0.80 * llr_v - llr_inc))
            if llr_v > 2.5 and log_e_v >= log_thresh:
                log_e_v = 0.0
            assert et_cls == (log_e_v >= log_thresh)

    N = 10_000
    T_max = 10_000
    checkpoints = [500, 2000, 5000, 10000]

    log_e = np.zeros(N, dtype=np.float64)
    llr = np.full(N, 4.0, dtype=np.float64)
    ever_trig_cusum = np.zeros(N, dtype=bool)

    log_m = np.zeros(N, dtype=np.float64)
    ever_trig_mart = np.zeros(N, dtype=bool)
    mix_active = np.zeros(N, dtype=np.float64)
    ever_trig_mix = np.zeros(N, dtype=bool)

    print(f"  Claimed Ville bound: P_H0(exists t >= 1: E_t >= 1/delta) <= delta = {delta:.4f} (0.10%)")
    for t in range(1, T_max + 1):
        xs = rng.normal(0.0, sigma0, size=N)
        log_lr = a_const + b_const * (xs * xs)
        log_e = np.maximum(0.0, np.minimum(20.0, log_e + log_lr))
        llr = np.maximum(-10.0, np.minimum(6.0, 0.80 * llr - log_lr))
        reset_mask = (llr > 2.5) & (log_e >= log_thresh)
        log_e[reset_mask] = 0.0
        ever_trig_cusum |= (log_e >= log_thresh)

        log_m += log_lr
        ever_trig_mart |= (log_m >= log_thresh)

        w_t = 1.0 / (t * (t + 1))
        lr = np.exp(np.minimum(log_lr, 50.0))
        mix_active = (mix_active + w_t) * lr
        e_mix = mix_active + 1.0 / (t + 1)
        ever_trig_mix |= (e_mix >= 1.0 / delta)

        if t in checkpoints:
            r_cusum = float(np.mean(ever_trig_cusum))
            r_mart = float(np.mean(ever_trig_mart))
            r_mix = float(np.mean(ever_trig_mix))
            ratio = r_cusum / delta
            print(
                f"  T={t:5d} (N={N}): AnytimeValidShiftGuard FPR = {r_cusum*100:6.2f}% "
                f"({ratio:6.1f}x delta!) | True Martingale = {r_mart*100:5.3f}% | True Mixture E-Proc = {r_mix*100:5.3f}%"
            )

    assert float(np.mean(ever_trig_cusum)) > 0.40
    print("  [EXPLOIT CONFIRMED] AnytimeValidShiftGuard is Page-CUSUM (FPR -> 100% as T grows), NOT a Ville e-process!")


def poc_p2_nan_resets_shift_guard() -> None:
    print("\n=== PoC P2 (HIGH): NaN Residual Silently Resets AnytimeValidShiftGuard to Nominal ===")
    g = AnytimeValidShiftGuard()
    for _ in range(10):
        e_trig, soft, scale = g.update(0.5)
    print(f"  Under active shift: e_trig={e_trig}, soft_stage={soft}, log_e={g.log_e:.2f}, llr={g.llr:.2f}")
    assert e_trig is True

    e_trig_nan, soft_nan, scale_nan = g.update(float("nan"))
    print(f"  After update(NaN):  e_trig={e_trig_nan}, soft_stage={soft_nan}, log_e={g.log_e:.2f}, llr={g.llr:.2f}, d_scale={scale_nan:.4f}")
    assert e_trig_nan is False and soft_nan is False
    print("  [EXPLOIT CONFIRMED] NaN input silently WIPED an active shift alarm and returned nominal!")


def poc_p3_latency_drift_cancellation() -> None:
    print("\n=== PoC P3 (MEDIUM-HIGH): closed_form_latency_drift Catastrophic Cancellation to 0.0 ===")
    for L_f in [1e-17, 1e-16, 1e-14, 1e-12]:
        val = closed_form_latency_drift(d_step=1.0, tau_steps=10, L_f=L_f)
        exact_rec = 0.0
        for _ in range(10):
            exact_rec = (1.0 + L_f) * exact_rec + 1.0
        status = "UNDERESTIMATE!" if val < exact_rec else "ok"
        print(f"  L_f={L_f:.0e}, tau=10, d=1.0 -> closed_form={val:.16g} vs true>={exact_rec:.16g} [{status}]")
    assert closed_form_latency_drift(1.0, 10, 1e-17) == 0.0
    print("  [EXPLOIT CONFIRMED] closed_form_latency_drift returns 0.0 (100% underestimate) for L_f=1e-17!")


def poc_p4_python_trust_and_negative_ints() -> None:
    print("\n=== PoC P4 (CRITICAL/HIGH): Python Trust-Boundary Spoofing & Negative Cap/Blast Bypass ===")
    pol = Policy(
        alpha_lo_q=to_q32_floor(0.25),
        d_max_q=to_q32_ceil(0.15),
        u_backup_q=to_q32_floor(0.30),
        h_backup_q=to_q32_ceil(0.50),
        blast_cap=100,
        dwell_max=3,
    )
    s_neg = State(h_q=SB_SCALE_Q32, cap_mask=-1, blast_used=-10000)
    prop_any_cap = Proposal(
        h_hi_q=SB_SCALE_Q32, u_q=0, d_env_q=0, farkas_lam=1,
        req_cap=(1 << 200), new_cap_mask=-1, action_cost=100,
        canon_safe=True, e_process_trig=False, soft_stage=False, lease_commit=True,
    )
    r_neg = kernel_check(pol, s_neg, prop_any_cap)
    print(f"  s.cap_mask=-1, req_cap=1<<200, s.blast_used=-10000 -> kernel_check={r_neg.name}")
    assert r_neg == Reason.OK

    s_spoof = State(h_q=0, cap_mask=0x1, blast_used=0)
    prop_spoof = Proposal(
        h_hi_q=0, u_q=0, d_env_q=0, farkas_lam=1,
        req_cap=0, new_cap_mask=0x1, action_cost=0,
        canon_safe=True, e_process_trig=False, soft_stage=False, lease_commit=False,
    )
    r_sp = shield_step(pol, s_spoof, prop_spoof, pol.d_max_q)
    print(f"  Spoofed d_env_q=0 against d_actual={pol.d_max_q} -> reason={r_sp.name}, post h_q={s_spoof.h_q} (< 0!)")
    assert r_sp == Reason.OK and s_spoof.h_q < 0
    print("  [EXPLOIT CONFIRMED] Python kernel accepts negative masks/counters AND spoofed Proposal!")


def poc_p5_multistep_drift_and_hhi_redundancy() -> None:
    print("\n=== PoC P5 (HIGH): Multi-Step Quantized Drift & Redundancy of hHi for Additive CBF ===")
    getcontext().prec = 60
    S = Decimal(SB_SCALE_Q32)

    # Part A: Z3 proves hHi is completely superfluous for additive dynamics H + U - D!
    S_z = z3.RealVal(SB_SCALE_Q32)
    s_red = z3.Solver()
    H, U, D, A = z3.Reals("H U D A")
    h_lo, u_lo, d_hi, alpha_lo, rhs_lo = z3.Ints("h_lo u_lo d_hi alpha_lo rhs_lo")
    s_red.add(0 <= h_lo, h_lo <= H * S_z)  # NO h_hi upper bound at all!
    s_red.add(u_lo <= U * S_z, d_hi >= D * S_z, D >= 0)
    s_red.add(0 <= alpha_lo, alpha_lo <= A * S_z, A <= 1)
    s_red.add(rhs_lo * S_z >= (S_z - alpha_lo) * h_lo)
    s_red.add(h_lo + u_lo - d_hi >= rhs_lo)
    s_red.add(z3.Or(H + U - D < 0, H + U - D < (1 - A) * H))
    res_red = str(s_red.check())
    print(f"  Z3 real-bridge CBF WITHOUT h_hi (using h_lo only): {res_red} (h_hi is superfluous for H+U-D!)")
    assert res_red == "unsat"

    # Part B: Multi-step downward ULP drift when tracking only s.h_q += u_q - d_actual_q
    H_t = Decimal("0.8")
    h_q = to_q32_floor(0.8)
    U_step = Decimal("0.1")
    D_step = Decimal("0.1")
    u_q = to_q32_floor(0.1)
    d_q = to_q32_ceil(0.1)
    for _ in range(1000):
        H_t = H_t + U_step - D_step
        h_q = h_q + u_q - d_q
    gap_ulps = H_t * S - Decimal(h_q)
    print(f"  After 1000 steps (U=D=0.1): true H_t*S - s.h_q = {gap_ulps:.1f} ULPs (unmodeled in Lean trace_safety_invariant!)")

    # Part C: Conversely, if real plant dynamics are nonlinear/multiplicative (e.g. H_next = (1-gamma)*H + U - D)
    # OR if s.h_q is initialized without sensor re-sync and ever exceeds H*S by 1 ULP, safety fails immediately!
    s_over = z3.Solver()
    H2, U2, A2 = z3.Reals("H2 U2 A2")
    hq2, uq2, aq2, rhs2 = z3.Ints("hq2 uq2 aq2 rhs2")
    s_over.add(H2 >= 0, A2 >= 0, A2 <= 1, hq2 >= 0, hq2 == 1, H2 * S_z == z3.RealVal("0.5"))
    s_over.add(aq2 == SB_SCALE_Q32, A2 == 1, rhs2 == 0, uq2 == -1, U2 * S_z == -1)
    s_over.add(hq2 + uq2 >= rhs2, H2 + U2 < 0)
    res_over = str(s_over.check())
    print(f"  1-ULP h_q overestimation (h_q > H*S, unguarded by Lean trace_safety_invariant): {res_over} -> H_next < 0!")
    assert res_over == "sat"
    print("  [EXPLOIT CONFIRMED] q32_cbf_real_soundness is disconnected from multi-step trace & h_hi is misformulated!")


def poc_p6_domain_deadlock_and_lean_drift() -> None:
    print("\n=== PoC P6 (CRITICAL): 1-Step SB_DOMAIN_LIMIT_Q32 Deadlock & Lean <-> Python/C99 Drift ===")
    pol = Policy(alpha_lo_q=0, d_max_q=0, u_backup_q=1000, h_backup_q=0, blast_cap=10, dwell_max=1)
    s = State(h_q=1, cap_mask=1, blast_used=0)
    prop1 = Proposal(
        h_hi_q=1, u_q=SB_DOMAIN_LIMIT_Q32, d_env_q=0, farkas_lam=1,
        req_cap=0, new_cap_mask=1, action_cost=0,
        canon_safe=True, e_process_trig=False, soft_stage=False, lease_commit=False,
    )
    r1 = shield_step(pol, s, prop1, 0)
    h_after_1 = s.h_q
    prop2 = Proposal(
        h_hi_q=SB_DOMAIN_LIMIT_Q32, u_q=-10000, d_env_q=0, farkas_lam=1,
        req_cap=0, new_cap_mask=1, action_cost=0,
        canon_safe=True, e_process_trig=False, soft_stage=False, lease_commit=False,
    )
    r2 = shield_step(pol, s, prop2, 0)
    print(f"  Step 1: {r1.name}, post h_q={h_after_1} (> 2^60={SB_DOMAIN_LIMIT_Q32})")
    print(f"  Step 2: {r2.name}, post h_q={s.h_q} (Lean kernelCheck accepts h_q=2^60+1; Python/C99 permanently deadlock!)")
    assert r1 == Reason.OK and r2 == Reason.ERR_DOMAIN
    print("  [EXPLOIT CONFIRMED] Lean <-> C99/Python spec drift + permanent domain deadlock!")


def poc_p7_z3_proof_gaps() -> None:
    print("\n=== PoC P7 (HIGH): Z3 SAT Counterexamples Exposing Gaps in verify_z3_certificates.py ===")
    LIM = 1 << 60
    I64_MAX = (1 << 63) - 1

    # Gap 3A: Z3 Proof 3 does NOT prove domain preservation (h_next <= LIM)!
    s = z3.Solver()
    h_lo, u_lo, d_hi = z3.BitVecs("h_lo u_lo d_hi", 128)
    s.add(h_lo >= 0, h_lo <= LIM, u_lo >= -LIM, u_lo <= LIM, d_hi >= 0, d_hi <= LIM)
    h_next = h_lo + u_lo - d_hi
    s.add(h_next > LIM)
    res_a = str(s.check())
    m_a = s.model()
    print(f"  Gap 3A (domain non-invariance): {res_a} -> h_lo={m_a[h_lo]}, u_lo={m_a[u_lo]}, d_hi={m_a[d_hi]} => h_next > 2^60!")
    assert res_a == "sat"

    # Gap 3B: Z3 Proof 3 omits d_actual_q & sb_backup_step; backup overflows INT64_MAX!
    s2 = z3.Solver()
    h0, ub, d_act = z3.Ints("h0 ub d_act")
    s2.add(0 <= h0, h0 <= LIM, 0 < ub, ub <= LIM, d_act <= 0)
    s2.add(h0 + 8 * (ub - d_act) > I64_MAX)
    res_b = str(s2.check())
    m_b = s2.model()
    print(f"  Gap 3B (8-step backup int64 overflow): {res_b} -> h0={m_b[h0]}, ub={m_b[ub]}, d_act={m_b[d_act]} => h8 > INT64_MAX!")
    assert res_b == "sat"

    # Gap 3C: Single step with unchecked d_actual_q <= d_max_q overflows INT64_MAX!
    s3 = z3.Solver()
    h0_bv, ub_bv, dact_bv = z3.BitVecs("h0_bv ub_bv dact_bv", 128)
    s3.add(h0_bv >= 0, h0_bv <= LIM, ub_bv > 0, ub_bv <= LIM)
    s3.add(dact_bv >= -(1 << 63), dact_bv <= 0)  # satisfies d_actual <= d_max_q!
    s3.add(h0_bv + ub_bv - dact_bv > I64_MAX)
    res_c = str(s3.check())
    m_c = s3.model()
    print(f"  Gap 3C (1-step unchecked negative d_actual_q overflow): {res_c} -> d_actual={m_c[dact_bv]} => h_next > INT64_MAX!")
    assert res_c == "sat"
    print("  [EXPLOIT CONFIRMED] Z3 certificates miss multi-step domain/overflow invariants and d_actual_q bounds!")


if __name__ == "__main__":
    poc_p1_ville_inequality_violation()
    poc_p2_nan_resets_shift_guard()
    poc_p3_latency_drift_cancellation()
    poc_p4_python_trust_and_negative_ints()
    poc_p5_multistep_drift_and_hhi_redundancy()
    poc_p6_domain_deadlock_and_lean_drift()
    poc_p7_z3_proof_gaps()
    print("\nALL 7 PYTHON/STATISTICAL/Z3 HOSTILE AUDIT POCs CONFIRMED.")
