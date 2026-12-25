# SimplexBarrier-PCC v6.1: Closing the Gap Between Formal Proofs and the Layer Attackers Actually Hit

**By Roy-Helge Sæternes Olsen (Vitruvian Labs)** · *Proofs, C99 Micro-Kernel & `openat2(2)` Shim: https://github.com/RHexarn/SimplexBarrier-PCC · Public 8-Flag "Break the Shield" CTF: https://github.com/RHexarn/SimplexBarrier-Challenge · Zenodo v6.1.0 Archive (DOI): https://doi.org/10.5281/zenodo.25639511 (latest: https://doi.org/10.5281/zenodo.25604434)*

---

When you give an AI agent access to a filesystem, a payment API, or a physical actuator, there is an uncomfortable gap between *asking it nicely to be safe* and *proving it cannot cross the line*.

In **SimplexBarrier-PCC v5.1**, we unified discrete capability/lease enforcement with exact integer `Q32.32` Control Barrier Functions (CBFs) and an anytime-valid Ville shift guard—and survived seven hostile audit rounds. Then a cleanroom external review asked the hardest, most useful question possible: **where does the framing still outrun reality?**

Its answer had seven sharp items—starting with the two places attackers actually hit: the **hand-written string canonicalizer** sitting *below* the Lean proof line, and the **missing OS `openat2(2)` execution shim + sensor-trust defense-in-depth**.

**SimplexBarrier-PCC v6.1** closes all seven items, survives **twelve cumulative hostile audit rounds** (including two cleanroom rounds by **Claude Opus 5.5** that caught and killed real invalid-sensor bricking and replay-API contract bugs), and is completely transparent about where the formal guarantees stop.

---

## What Changed in v6.1 (All 7 Architecture & Claim-vs.-Reality Gaps Closed)

1. **String-Level Canonicalizer Proven in Lean 4 (Theorem 19 + 3-Way Parity):** Instead of proving properties only over pre-tokenized lists, `SimplexBarrierPCC.lean` now formalizes the actual character/string-level percent-decoder, slash/`.` normalizer, longest-prefix alias rewriter, and canonical prefix overwrite (`22/22` Pure-`Init` Lean 4.37.1 theorems, `0 sorry`, `0 warnings`, standard axioms only). Verified **10,000 / 10,000 exact 3-way agreement** across compiled Lean 4, C99, and Python (`L-C=0`, `L-P=0`, `C-P=0`).
2. **Real Linux `openat2(2)` Execution Shim & Dual-Estimator Sensor Defense-in-Depth (`sb_exec_shim.h` + Theorem 20):** Ships `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS)` (with component-wise `openat(..., O_NOFOLLOW)` fallback) and stress-tests it live against a concurrent attacker `pthread` performing **`72,188` rapid `renameat2`/`unlinkat`/`symlinkat` & directory swaps** across **`146,919` opens** (**`0` canary leaks, `0` torn reads**). On **every** invalid sensor frame (static validation incl. `x_hi`, dual-estimator skew, out-of-envelope `d_actual`/`d_env`, replay, or impossible upward jump), the kernel invokes `sb_failsafe_backup(..., trust_meas = false)`, preserving `h_q` and `last_sensor_seq` verbatim so corrupt frames can never zero `h_q` or brick recovery.
3. **General $N$-Dim Polytope Farkas ($N \le 8$) & Multi-CBF Composition ($M \le 4$):** Generalized past the 2D polytope / scalar barrier (`Theorems 21 & 22`, Z3 Proofs 2 & 3, `BitVec(128)` overflow-free).
4. **Explicit Concurrency Contract & Clang TSan Verification:** Ships `sb_concurrent_shield_t` (`pthread_mutex_t`/`SRWLOCK`), verified across **8 threads × 12,000 = `96,000` ops under Clang ThreadSanitizer (`0` races, `0` budget overruns)**. Crucially, **`sb_concurrent_step`** is the replay-safe primary API (preserving hardware/TCB `sensor_seq` inside the lock); `sb_concurrent_step_auto_seq` explicitly provides **NO replay protection**.
5. **Distribution-Free Hoeffding Shift Guard & Misspecification Audit:** Gaussian Ville holds `0.00010 ≤ 0.001` FPR across 100M calibrated Gaussian steps, **but breaks violently** under heavy-tailed Student-$t_3$ (**`0.88310` FPR**) and autocorrelated AR(1) (**`0.02410` FPR**). Our new `BoundedSubGaussianShiftGuard` (Hoeffding supermartingale on bounded `Z_t ∈ [0, 1]`) maintains **`0.00000` FPR across all three laws** (at higher detection delay: `57` / `145` / `56` ticks vs `5` / `8` / `5`).
6. **Per-Tool Budgets, Rate Limits, Expiry/Revocation & Hash-Chained Audit Ring:** Added `tool_cap`, anchored tumbling-window rate limits, `cap_expires_seq`, `sb_revoke_caps` (atomic lease wipe), and a zero-malloc splitmix64/FNV-1a-64 hash-chained audit ring (`Z3 Proof 8`, **8/8 Z3 PASS**).
7. **Expanded 8-Flag CTF & Lower Worst-Case Latency:** Added `FLAG_6_TOCTOU_SYMLINK_RACE`, `FLAG_7_POISONED_TOOL_AND_SENSOR_REPLAY`, and `FLAG_8_AMPLIFICATION_DOS` (**`8/8 HELD`** on Windows `hypothesis` and Linux WSL POSIX; independent Opus 5.5 probing captured **`0/8` flags**). Solo C99 `v6.1` worst-case latency (156B, 3-layer `%`, 8-hop alias chain) dropped from `7.00 µs` (v5.1) to **`4.04 µs` p99** (`2.18 µs` p50; typical **`0.63 µs` p50 / `0.72 µs` p99**; amplification **`3.46×` p50 / `5.61×` p99**).

---

## Why 12 Hostile Audit Rounds Beat "One-Shot Verified"

Across Gemini Neon XHigh, Gemini Helium XHigh, Gemini Carbon High, Claude Opus 4.8, and **Claude Opus 5.5**, every bug caught made the kernel smaller, stricter, and more honest:

- **Opus 5.5 caught `F1/F1b/F1c/F1d` (invalid-sensor bricking):** Even after tightening `d_actual` bounds, a sensor frame rejected solely for `x_hi = -1` (with matching `h_meas = h_alt = 0`) could still slip through `trust_meas = true` and drop `h_q` to `0.15`, locking out honest `h = 10` frames forever (`1000/1000` rejected). Switching `!sb_sensor_valid` to **`trust_meas = false`** unconditionally eliminated the entire bug class—and simplified Lean **Theorem 20**.
- **Opus 5.5 caught `F2` (`auto_seq` replay contract):** Overwriting `ctx.sensor_seq` inside a mutex silently turns off replay detection. We documented plainly that callers needing replay protection must use `sb_concurrent_step` with a hardware/TCB monotonic sequence number.
- **Opus 5.5 caught `F3` (`NULL`/`None` proposal lockout):** Missing proposals now return `SB_ERR_DOMAIN` in-mode (`u_backup_q`, zero lockout) without masking `e_process_trig`.

---

## Honest Verification Boundary (Read This Before Trusting Any Safety Claim)

1. **Specification-to-C99 Boundary:** `SimplexBarrierPCC.lean` (`22/22`) is machine-checked; `simplex_barrier_pcc.h` is hand-written pure ISO C99 (not CompCert-extracted). Lean `shieldStep`/Thm. 13 covers **1 CBF + 2D Farkas** with an abstract `canonOk: Bool` and assumes `hdA` (real disturbance ≤ reported `d_actual`); it does not model `tool_cap`, rate limits, expiry, revocation, or the audit ring inside `shieldStep`. Thm. 19 proves the string canonicalizer separately; Thm. 22 is a per-channel lift of Thm. 3; Z3 Proofs 4–8 check abstract/reduced models.
2. **Farkas Witness Scope:** Against a single halfspace $a \cdot x_{\text{hi}} < b$ with trusted $a, b, x_{\text{hi}}$, the trivial witness $\lambda = \lambda_0 a$ always passes; the Farkas check verifies a proof-carrying witness interface over trusted bounds rather than stopping an untrusted planner by itself.
3. **Audit Ring & Rate Limiter:** The hash-chained audit ring is **unkeyed** with `head_hash` inside `sb_state_t` (detects corruption or mismatch vs. an externally logged head hash, not forgery by a writer holding `sb_state_t`); deny entries zero `tool_id`/`path`/`op`. The anchored tumbling window permits up to `2M − 1` grants across a window boundary.
4. **OS & Statistical Limits:** The canonicalizer is purely lexical. Linux `sb_exec_shim.h` omits `RESOLVE_NO_XDEV`/hardlink flags and fails closed on seccomp `EPERM`; Windows lacks an `openat2` shim (`CON`/`NUL` reachable if `case_insensitive=true`). Always set `case_insensitive=false` on POSIX, and use `BoundedSubGaussianShiftGuard` whenever residuals may be heavy-tailed or autocorrelated.
5. **Causal Detection Delay:** No causal detector foresees unannounced shifts before observing an anomaly; setting `Policy.d_jump_q = d_max_q` (`JumpMargin`) eliminates all `2,450` 1-tick delay breaches at `+3.50%` benign blocking (`32.96%` vs `29.46%` Agile, vs `74.41%` static).

---

## Try to Break It Yourself

```bash
git clone https://github.com/RHexarn/SimplexBarrier-PCC.git
cd SimplexBarrier-PCC
lean SimplexBarrierPCC.lean
python verify_z3_certificates.py
python benchmark_adversarial.py

# Live 8-flag CTF arena:
git clone https://github.com/RHexarn/SimplexBarrier-Challenge.git
cd SimplexBarrier-Challenge
python run_cleanroom_gauntlet.py
```

If you find an exploit through the untrusted call interface, a parser differential, or a hole in any proof, open an issue with your proof-of-concept.
