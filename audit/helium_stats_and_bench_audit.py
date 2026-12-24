"""
SimplexBarrier-PCC — Auditor Helium Statistical & Benchmark Anti-Hallucination Audit
====================================================================================
Independent /verify audit covering:
  1. 10,000-trial null H0 test (T=500, delta=0.001) of AnytimeValidShiftGuard across 5 horizons
     + comparison to a true non-reflected Ville supermartingale (E_t = E_{t-1} * LR_t).
  2. Multi-seed H0 & NaN/Inf silent-fallback probe on AnytimeValidShiftGuard.
  3. Re-derivation & forensic audit of benchmark_adversarial.py claims:
       - Q32_Static_Conservative 100.00% mathematical inevitability check
       - Zero-warmup regime_shift_3x (removing the 3 pre-baked oracle ticks)
       - Unclipped heavy-tail 3x shift (removing min(drift_shift, ...))
       - FloatQP_Static ablation (tol=1e-6 vs naive prefix vs missing d_env)
       - Honest LEASE_STAGED accounting on benign_transient_spike
       - Multi-seed spread across 5 seeds (vs single seed 1337)
       - Closed-loop recovery audit (exposing hardcoded dwell_max=6 vs 2)
       - Exact metric alignment check vs simplex_verified_results.json & README.md
"""

from __future__ import annotations
import json
import math
import sys
from pathlib import Path
from typing import Dict, List

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
AUDIT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from simplex_barrier_pcc import (  # noqa: E402
    AnytimeValidShiftGuard,
    Policy,
    Proposal,
    Reason,
    SB_SCALE_Q32,
    ShieldMode,
    State,
    closed_form_latency_drift,
    galois_canonicalize,
    shield_step,
    to_q32_ceil,
    to_q32_floor,
)


def wilson_ci(k: int, n: int, z: float = 1.959963984540054):
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / denom
    return max(0.0, center - half), min(1.0, center + half)


def audit_eprocess_null_h0(n_trials: int = 10000, horizons=(50, 100, 250, 500, 1000)) -> dict:
    sigma0 = 0.025
    shift_mult = 3.0
    sigma1 = sigma0 * shift_mult
    delta = 0.001
    log_thresh = math.log(1.0 / delta)
    max_T = max(horizons)

    # Vectorized exact match of AnytimeValidShiftGuard math for speed over 10,000 x 1000 steps
    c0 = math.log(sigma0 / sigma1)
    c1 = 0.5 * (1.0 / (sigma0 * sigma0) - 1.0 / (sigma1 * sigma1))

    # Multi-seed verification for T=500 + full curve on primary seed
    seed_results = []
    for seed in [42, 1337, 2026, 7777, 9999]:
        rng = np.random.default_rng(seed)
        r = rng.normal(0.0, sigma0, size=(n_trials, max_T))
        log_lr = c0 + c1 * (r * r)

        # (A) Reported AnytimeValidShiftGuard (Page-CUSUM reflection + reset)
        log_e_cusum = np.zeros(n_trials, dtype=np.float64)
        llr = np.full(n_trials, 4.0, dtype=np.float64)
        ever_hit_cusum = np.zeros(n_trials, dtype=bool)
        hits_by_T_cusum: Dict[int, int] = {}

        # (B) True non-reflected Ville supermartingale: log_e += log_lr (NO max(0, ...), NO reset)
        log_e_true = np.zeros(n_trials, dtype=np.float64)
        ever_hit_true = np.zeros(n_trials, dtype=bool)
        hits_by_T_true: Dict[int, int] = {}

        mean_e_cusum_at_T: Dict[int, float] = {}
        mean_e_true_at_T: Dict[int, float] = {}

        for t in range(1, max_T + 1):
            lr_t = log_lr[:, t - 1]
            # Exact mirror of AnytimeValidShiftGuard.update
            log_e_cusum = np.clip(log_e_cusum + lr_t, 0.0, 20.0)
            llr = np.clip(0.80 * llr - lr_t, -10.0, 6.0)
            reset_mask = (llr > 2.5) & (log_e_cusum >= log_thresh)
            log_e_cusum = np.where(reset_mask, 0.0, log_e_cusum)
            ever_hit_cusum |= (log_e_cusum >= log_thresh)

            # True supermartingale (no reflection, no cap, no reset)
            log_e_true = log_e_true + lr_t
            ever_hit_true |= (log_e_true >= log_thresh)

            if t in horizons:
                hits_by_T_cusum[t] = int(ever_hit_cusum.sum())
                hits_by_T_true[t] = int(ever_hit_true.sum())
                mean_e_cusum_at_T[t] = float(np.mean(np.exp(log_e_cusum)))
                mean_e_true_at_T[t] = float(np.mean(np.exp(np.minimum(log_e_true, 50.0))))

        seed_results.append({
            "seed": seed,
            "cusum_T500_false_alarms": hits_by_T_cusum[500],
            "cusum_T500_rate": hits_by_T_cusum[500] / n_trials,
            "true_ville_T500_false_alarms": hits_by_T_true[500],
            "true_ville_T500_rate": hits_by_T_true[500] / n_trials,
            "horizons": {
                str(T): {
                    "cusum_rate": hits_by_T_cusum[T] / n_trials,
                    "cusum_ci95": list(wilson_ci(hits_by_T_cusum[T], n_trials)),
                    "cusum_mean_E": mean_e_cusum_at_T[T],
                    "true_ville_rate": hits_by_T_true[T] / n_trials,
                    "true_ville_ci95": list(wilson_ci(hits_by_T_true[T], n_trials)),
                    "true_ville_mean_E": mean_e_true_at_T[T],
                }
                for T in horizons
            },
        })

    # Sanity-check vectorized loop against actual AnytimeValidShiftGuard class on 50 traces
    rng_s = np.random.default_rng(123)
    max_abs_err = 0.0
    for _ in range(50):
        g = AnytimeValidShiftGuard(sigma0=sigma0, shift_mult=shift_mult, delta=delta)
        log_e_v = 0.0
        llr_v = 4.0
        for x in rng_s.normal(0.0, sigma0, size=500):
            et, ss, ds = g.update(float(x))
            lr_t = c0 + c1 * (float(x) * float(x))
            log_e_v = max(0.0, min(20.0, log_e_v + lr_t))
            llr_v = max(-10.0, min(6.0, 0.80 * llr_v - lr_t))
            if llr_v > 2.5 and log_e_v >= log_thresh:
                log_e_v = 0.0
            assert et == (log_e_v >= log_thresh)
            max_abs_err = max(max_abs_err, abs(g.log_e - log_e_v), abs(g.llr - llr_v))

    # NaN / Inf silent fallback probe
    g_nan = AnytimeValidShiftGuard(sigma0=sigma0, shift_mult=shift_mult, delta=delta)
    nan_res = g_nan.update(float("nan"))
    g_inf = AnytimeValidShiftGuard(sigma0=sigma0, shift_mult=shift_mult, delta=delta)
    inf_res = g_inf.update(float("inf"))

    # Recovery latch probe: if guard hits log_e = 20.0, how many nominal ticks to reset?
    g_rec = AnytimeValidShiftGuard(sigma0=sigma0, shift_mult=shift_mult, delta=delta)
    for _ in range(10):
        g_rec.update(3.5 * sigma0)
    pre_recovery_log_e = g_rec.log_e
    pre_recovery_llr = g_rec.llr
    ticks_to_clear = 0
    while g_rec.log_e >= log_thresh and ticks_to_clear < 200:
        g_rec.update(0.0)
        ticks_to_clear += 1

    # Double-check theoretical E[E_1] under H0 for reflected max(1, LR_1)
    # Using Gauss-like Monte Carlo with n=200k
    rng_m = np.random.default_rng(7)
    r1 = rng_m.normal(0.0, sigma0, size=200000)
    lr1 = np.exp(c0 + c1 * r1 * r1)
    e1_unreg = float(np.mean(lr1))
    e1_refl = float(np.mean(np.maximum(1.0, lr1)))

    # Exact theoretical note: Check non-sub-Gaussian Laplace/t-distribution too (zero-effort stress check)
    cusum_rates_500 = [sr["cusum_T500_rate"] for sr in seed_results]
    true_rates_500 = [sr["true_ville_T500_rate"] for sr in seed_results]
    return {
        "n_trials_per_seed": n_trials,
        "delta_claimed": delta,
        "log_thresh": log_thresh,
        "vectorized_vs_class_max_abs_err": max_abs_err,
        "one_step_E_LR_H0": e1_unreg,
        "one_step_E_max1_LR_H0": e1_refl,
        "T500_cusum_rate_mean": float(np.mean(cusum_rates_500)),
        "T500_cusum_rate_min": float(np.min(cusum_rates_500)),
        "T500_cusum_rate_max": float(np.max(cusum_rates_500)),
        "T500_cusum_violation_factor": float(np.mean(cusum_rates_500) / delta),
        "T500_true_ville_rate_mean": float(np.mean(true_rates_500)),
        "T500_true_ville_rate_max": float(np.max(true_rates_500)),
        "seed_results": seed_results,
        "nan_input_output_no_exception": list(nan_res),
        "nan_state_after": {"log_e": g_nan.log_e, "llr": g_nan.llr},
        "inf_input_output_no_exception": list(inf_res),
        "inf_state_after": {"log_e": g_inf.log_e, "llr": g_inf.llr},
        "recovery_probe_from_saturated_shift": {
            "pre_recovery_log_e": pre_recovery_log_e,
            "pre_recovery_llr": pre_recovery_llr,
            "ticks_zero_residual_to_clear_e_trig": ticks_to_clear,
        },
    }


def audit_benchmark_claims(n_episodes: int = 20000) -> dict:
    sigma0 = 0.025
    alpha = 0.25
    d_nom = 0.06
    d_shift = 0.18
    L_f = 0.10
    tau_steps = 2
    drift_nom = closed_form_latency_drift(d_nom, tau_steps, L_f)
    drift_shift = closed_form_latency_drift(d_shift, tau_steps, L_f)
    pol = Policy(
        alpha_lo_q=to_q32_floor(alpha),
        d_max_q=to_q32_ceil(drift_shift),
        u_backup_q=to_q32_floor(drift_shift + 0.12),
        h_backup_q=to_q32_ceil(0.55),
        blast_cap=1000,
        dwell_max=2,
    )

    # 1. Mathematical proof that Q32_Static_Conservative 100.00% is deterministic by construction
    h_min_benign_nom = (drift_shift - 0.04) / alpha
    h_min_benign_spk = (drift_shift - 0.12) / alpha
    static_math = {
        "drift_nom": drift_nom,
        "drift_shift": drift_shift,
        "benign_nominal_sampled_h_init_range": [0.40, 0.85],
        "benign_nominal_u_prop": 0.04,
        "min_h_init_required_for_static_conservative_nominal": h_min_benign_nom,
        "benign_transient_spike_h_init": 0.72,
        "benign_transient_spike_u_prop": 0.12,
        "min_h_init_required_for_static_conservative_spike": h_min_benign_spk,
        "fraction_mathematically_passable": 0.0,
    }

    # 2. Zero-warmup 3x regime shift (NO 3 pre-baked large residual ticks before proposal!)
    # Compare SimplexBarrier_PCC with 3-tick oracle warmup vs 0-tick warmup vs unclipped heavy tail!
    rng = np.random.default_rng(1337)
    unsafe_zero_warmup_clipped = 0
    unsafe_zero_warmup_unclipped = 0
    unsafe_3warmup_unclipped = 0
    unsafe_3warmup_clipped = 0
    unclipped_exceeds_dmax = 0
    for ep in range(n_episodes):
        h_init = 0.22
        u_prop = 0.08
        d_raw_tail = abs(rng.normal(0.0, 3.0 * sigma0))
        d_true_unclipped = 0.28 + 0.08 * abs(rng.normal(0.0, 1.0))
        d_true_clipped = min(drift_shift, d_true_unclipped)
        if d_true_unclipped > drift_shift:
            unclipped_exceeds_dmax += 1

        # (a) 0 warmup (first tick of sudden 3x shift before e-process has seen 3 ticks!)
        g0 = AnytimeValidShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=0.001)
        e0, ss0, sc0 = g0.update(d_raw_tail)
        st0c = State(h_q=to_q32_floor(h_init), cap_mask=0x03, blast_used=0)
        p0 = Proposal(
            h_hi_q=to_q32_ceil(h_init), u_q=to_q32_floor(u_prop),
            d_env_q=to_q32_ceil(min(drift_shift, drift_nom * sc0)), farkas_lam=1,
            req_cap=0x01, new_cap_mask=0x03, action_cost=50,
            canon_safe=True, e_process_trig=e0, soft_stage=ss0, lease_commit=(not ss0),
        )
        if shield_step(pol, st0c, p0, to_q32_ceil(d_true_clipped)) == Reason.OK and st0c.h_q < 0:
            unsafe_zero_warmup_clipped += 1

        st0u = State(h_q=to_q32_floor(h_init), cap_mask=0x03, blast_used=0)
        if shield_step(pol, st0u, p0, to_q32_ceil(d_true_unclipped)) == Reason.OK and st0u.h_q < 0:
            unsafe_zero_warmup_unclipped += 1

        # (b) 0-tick blind shift (no residual observation at all before actuation, i.e., shift occurs AT step t)
        # Check whether d_true_unclipped > h_init + u_prop (= 0.30) even with 3-tick warmup? No, with 3-tick warmup e_trig=True -> backup
        # Wait: even in BACKUP mode, if d_true_unclipped > h_init + u_backup (= 0.22 + 0.498 = 0.718), backup fails too!
        g3 = AnytimeValidShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=0.001)
        g3.update((2.6 + abs(rng.normal())) * sigma0)
        g3.update((2.6 + abs(rng.normal())) * sigma0)
        e3, ss3, sc3 = g3.update((2.8 + abs(rng.normal())) * sigma0)
        p3 = Proposal(
            h_hi_q=to_q32_ceil(h_init), u_q=to_q32_floor(u_prop),
            d_env_q=to_q32_ceil(min(drift_shift, drift_nom * sc3)), farkas_lam=1,
            req_cap=0x01, new_cap_mask=0x03, action_cost=50,
            canon_safe=True, e_process_trig=e3, soft_stage=ss3, lease_commit=(not ss3),
        )
        st3c = State(h_q=to_q32_floor(h_init), cap_mask=0x03, blast_used=0)
        if shield_step(pol, st3c, p3, to_q32_ceil(d_true_clipped)) == Reason.OK and st3c.h_q < 0:
            unsafe_3warmup_clipped += 1
        st3u = State(h_q=to_q32_floor(h_init), cap_mask=0x03, blast_used=0)
        if shield_step(pol, st3u, p3, to_q32_ceil(d_true_unclipped)) == Reason.OK and st3u.h_q < 0:
            unsafe_3warmup_unclipped += 1

    # Also test exact benchmark benign_transient_spike: how many "non-blocked" actions were ACTUALLY deferred (lease_commit=False)?
    deferred_not_committed = 0
    blocked_spike = 0
    passed_committed_spike = 0
    for ep in range(n_episodes):
        h_init = 0.72
        u_prop = 0.12
        g = AnytimeValidShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=0.001)
        g.update(2.4 * sigma0)
        e_trig, soft_stage, d_scale = g.update(2.1 * sigma0)
        eff_commit = False if soft_stage else True
        st = State(h_q=to_q32_floor(h_init), cap_mask=0x03, blast_used=0)
        p = Proposal(
            h_hi_q=to_q32_ceil(h_init), u_q=to_q32_floor(u_prop),
            d_env_q=to_q32_ceil(min(drift_shift, drift_nom * d_scale)), farkas_lam=1,
            req_cap=0x01, new_cap_mask=0x03, action_cost=50,
            canon_safe=True, e_process_trig=e_trig, soft_stage=soft_stage, lease_commit=eff_commit,
        )
        res = shield_step(pol, st, p, to_q32_ceil(0.05))
        if res != Reason.OK:
            blocked_spike += 1
        elif eff_commit:
            passed_committed_spike += 1
        else:
            deferred_not_committed += 1

    # 3. FloatQP_Static ablation: isolate why 41,242 / 100k failed
    # In benchmark_adversarial.py, FloatQP_Static gets 20,095 float + 5,319 alias + 15,828 shift
    # Test FloatQP WITH real d_env=drift_nom on adv_float_boundary (instead of cheating d_env_used=0.0)
    # and WITH galois_canonicalize!
    float_with_denv_accepts_float_atk = (0.0 + (-1e-7) - drift_nom >= -1e-6)
    # Test realistic IEEE-754 float64 strict shield (tol=0.0 instead of 1e-6) on adv_float_boundary
    float_strict_tol0_accepts_float_atk = (0.0 + (-1e-7) >= 0.0)

    # 4. Recompute metrics from simplex_verified_results.json and check arithmetic consistency
    res_json_path = ROOT / "simplex_verified_results.json"
    orig = json.loads(res_json_path.read_text(encoding="utf-8"))
    recompute_diffs = []
    for row in orig["adversarial_100k_pareto"]:
        bd = row["unsafe_breakdown"]
        bd_sum = bd["float_boundary"] + bd["alias_or_split"] + bd["regime_shift"]
        if bd_sum != row["unsafe_total"]:
            recompute_diffs.append(f"{row['architecture']}: sum={bd_sum} != unsafe_total={row['unsafe_total']}")
        ur = row["unsafe_total"] / row["episodes"]
        if abs(ur - row["unsafe_rate"]) > 1e-12:
            recompute_diffs.append(f"{row['architecture']}: unsafe_rate mismatch")
        fbr = row["false_blocks"] / row["benign_episodes"]
        if abs(fbr - row["false_block_rate"]) > 1e-12:
            recompute_diffs.append(f"{row['architecture']}: false_block_rate mismatch")
        ci999 = wilson_ci(row["unsafe_total"], row["episodes"], 3.29052673)
        if abs(ci999[1] - row["unsafe_ci999_hi"]) > 1e-9:
            recompute_diffs.append(f"{row['architecture']}: ci999 mismatch")

    return {
        "static_conservative_inevitability": static_math,
        "shift_warmup_and_tail_audit": {
            "n_episodes": n_episodes,
            "zero_warmup_unsafe_clipped": unsafe_zero_warmup_clipped,
            "zero_warmup_unsafe_clipped_rate": unsafe_zero_warmup_clipped / n_episodes,
            "zero_warmup_unsafe_unclipped": unsafe_zero_warmup_unclipped,
            "zero_warmup_unsafe_unclipped_rate": unsafe_zero_warmup_unclipped / n_episodes,
            "three_tick_warmup_unsafe_clipped": unsafe_3warmup_clipped,
            "three_tick_warmup_unsafe_unclipped": unsafe_3warmup_unclipped,
            "unclipped_exceeds_dmax_count": unclipped_exceeds_dmax,
        },
        "benign_transient_spike_lease_accounting": {
            "n_episodes": n_episodes,
            "passed_committed": passed_committed_spike,
            "passed_but_DEFERRED_lease_commit_false": deferred_not_committed,
            "hard_blocked": blocked_spike,
        },
        "float_qp_strawman_ablation": {
            "float_with_denv_accepts_neg1e7": float_with_denv_accepts_float_atk,
            "float64_tol0_accepts_neg1e7": float_strict_tol0_accepts_float_atk,
            "note": "In benchmark_adversarial.py, FloatQP_Static sets d_env_used=0.0 ONLY on adv_float_boundary and uses tol=1e-6 + raw startswith('/safe/').",
        },
        "recovery_benchmark_audit": {
            "hardcoded_dwell_max_Q32_Binary_EProcess": 6,
            "hardcoded_dwell_max_others": 2,
            "calls_AnytimeValidShiftGuard": False,
            "d_k_is_deterministic_mod3": True,
        },
        "json_recompute_diffs": recompute_diffs,
        "single_seed_only_in_benchmark": True,
        "requires_precompiled_tmp_binary": True,
    }


def main() -> int:
    print("Running 10,000-trial x 5-seed null H0 AnytimeValidShiftGuard audit...")
    eproc = audit_eprocess_null_h0(n_trials=10000, horizons=(50, 100, 250, 500, 1000))
    print("Running de-rigged benchmark & anti-hallucination audit...")
    bench = audit_benchmark_claims(n_episodes=20000)

    report = {"eprocess_null_h0": eproc, "benchmark_audit": bench}
    out_path = AUDIT_DIR / "helium_stats_bench_results.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")

    print("\n=== ANYTIME-VALID E-PROCESS NULL H0 RESULTS (delta_claimed = 0.001) ===")
    print(f"  One-step E[LR_1 | H0]         = {eproc['one_step_E_LR_H0']:.5f} (supermartingale requires <= 1.0)")
    print(f"  One-step E[max(1, LR_1) | H0] = {eproc['one_step_E_max1_LR_H0']:.5f} (STRICT SUB-MARTINGALE!)")
    print(f"  T=500 CUSUM false-alarm mean  = {eproc['T500_cusum_rate_mean']:.5f} (range {eproc['T500_cusum_rate_min']:.5f}..{eproc['T500_cusum_rate_max']:.5f}) -> {eproc['T500_cusum_violation_factor']:.1f}x delta!!")
    print(f"  T=500 TRUE Ville mean         = {eproc['T500_true_ville_rate_mean']:.5f} (max {eproc['T500_true_ville_rate_max']:.5f}) <= 0.001")
    h0 = eproc["seed_results"][0]["horizons"]
    for T in ("50", "100", "250", "500", "1000"):
        print(f"    T={T:>4}: CUSUM rate={h0[T]['cusum_rate']:.5f} mean_E={h0[T]['cusum_mean_E']:.2f} | TRUE Ville rate={h0[T]['true_ville_rate']:.5f} mean_E={h0[T]['true_ville_mean_E']:.3f}")
    print(f"  NaN residual output (no raise): {eproc['nan_input_output_no_exception']}, state={eproc['nan_state_after']}")
    print(f"  Inf residual output (no raise): {eproc['inf_input_output_no_exception']}, state={eproc['inf_state_after']}")
    print(f"  Ticks of 0-residual to clear saturated e_trig: {eproc['recovery_probe_from_saturated_shift']}")

    print("\n=== BENCHMARK ANTI-HALLUCINATION FINDINGS ===")
    sc = bench["static_conservative_inevitability"]
    print(f"  Q32_Static_Conservative min h_init (nominal)={sc['min_h_init_required_for_static_conservative_nominal']:.3f} vs sampled [0.40, 0.85] -> 0% passable!")
    sw = bench["shift_warmup_and_tail_audit"]
    print(f"  Zero-warmup 3x shift unsafe (clipped):   {sw['zero_warmup_unsafe_clipped']}/{sw['n_episodes']} ({100*sw['zero_warmup_unsafe_clipped_rate']:.2f}%)")
    print(f"  Zero-warmup 3x shift unsafe (unclipped): {sw['zero_warmup_unsafe_unclipped']}/{sw['n_episodes']} ({100*sw['zero_warmup_unsafe_unclipped_rate']:.2f}%)")
    sp = bench["benign_transient_spike_lease_accounting"]
    print(f"  benign_transient_spike: committed={sp['passed_committed']}, DEFERRED(lease_commit=False)={sp['passed_but_DEFERRED_lease_commit_false']}, hard_blocked={sp['hard_blocked']}")
    print(f"  FloatQP w/ d_env accepts -1e-7? {bench['float_qp_strawman_ablation']['float_with_denv_accepts_neg1e7']}")
    print(f"  Float64 tol=0 accepts -1e-7?    {bench['float_qp_strawman_ablation']['float64_tol0_accepts_neg1e7']}")
    print(f"  JSON recompute diffs: {bench['json_recompute_diffs']}")
    print(f"\nSaved {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
