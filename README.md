# SimplexBarrier-PCC (v6.1)

**Proof-Carrying Hybrid Runtime Safety Micro-Kernel for Autonomous AI Agents & Robots — Pure ISO C99 Micro-Kernel (`0 malloc`, `0 floats`, `0 __int128`, `0` hot-path divisions), 22 Machine-Checked Pure-`Init` Lean 4.37.1 Theorems (Including String-Level Canonicalizer Soundness), 8 Z3 SMT Certificates, Live Linux `openat2(2)` TOCTOU & Thread-Safe Execution Shim, and Distribution-Free Bounded-Residual Shift Detection.**

**Preprint & Archive (Zenodo v6.1.0):** https://doi.org/10.5281/zenodo.25639511 *(Concept DOI — always resolves to latest: https://doi.org/10.5281/zenodo.25604434)* · **Independent Statement-Level Proof Review:** [`REVIEW_v6.md`](REVIEW_v6.md)


What is SimplexBarrier-PCC? (The 20-Second Version)

Imagine giving an AI agent—or a robot—the keys to your files, your bank card, and a heavy machine. Asking it nicely not to break anything is just hoping for the best.

SimplexBarrier-PCC is a tiny, locked-down bouncer that stands between the AI and the real world. Every time the AI wants to act, it runs in under a microsecond using exact integer math (no sloppy decimal rounding, no dynamic memory) and enforces hard rules the AI can never edit:

• No sneaking out of bounds: Trick file paths, hidden shortcuts, and mid-second symlink swaps are stopped at both the string level and the Linux kernel level (openat2).

• No draining budgets or faking permissions: Global and per-tool spending caps, rate limits, expiring permissions, and locked reservation slots block "death by a thousand tiny charges" and swap tricks.

• No crashing the machine or fooling the sensors: Exact integer control barriers keep the physical system inside its safe zone. If a sensor glitches, repeats old data, or spikes impossibly, the shield ignores the bad reading and takes the wheel in backup mode without getting stuck.

• Spots when the world changes: Built-in statistical shift alarms catch sudden drift—including a heavy-tail-proof Hoeffding guard that holds up even when real-world noise stops behaving nicely.

• Openly battle-tested: Backed by 22 machine-checked Lean 4.37.1 proofs (standard axioms only), 8 Z3 SMT certificates, strict Clang/GCC ASan/UBSan + ThreadSanitizer suites, 12 rounds of hostile multi-model red-teaming, and an independent review (REVIEW_v6.md)—plus a public 8-flag "Break the Shield" CTF arena where anyone can try to beat it.

*Project Vitruvian — explicitly differentiated from `SafeBarrier-AV` (standalone continuous AV SOS-CBF) and `agent.lean` (static discrete ACL gates) by unifying a strict 3-way trust-boundary discrete capability/Galois/exact-slot-lease/audit-ring micro-kernel with multi-CBF ($M \le 4$) actuator-bounded sensor-defense-in-depth Q32.32 floor-CBF + first-class integer 1-step jump margin (`Policy.d_jump_q`) + general $N$-dim ($N \le 8$) polytope Farkas dual checking, non-starving anti-DoS proposal rejection, guaranteed monotone non-inflating fail-safe Dual-Clock Simplex backup, a real POSIX `openat2` + mutex execution shim, and both Gaussian-calibrated and distribution-free Hoeffding anytime-valid shift guards.*

![SimplexBarrier-PCC v6.1 Unclamped Causal Fair-Coverage Audit](fig1_simplex_pareto_and_trajectory.png)

---

## Verified Highlights (v6.1 — Closing All 7 Architecture Gaps + Opus 5.5 Cleanroom Findings)

All 7 critique items from independent cleanroom white-box review (plus hostile `auditor-carbon` findings `V6-H1..H4`, `V6-M1..M2`, `V6-L1`, `V6-A1` **and** cleanroom **Claude Opus 5.5** findings `F1`/`F1b`/`F1c`/`F1d` invalid-sensor `h_q` bricking, `F2` `sb_concurrent_step_auto_seq` replay contract, `F3` `NULL`/`None` proposal lockout, and honest `DOC-CLAIM` tightenings) are closed in lockstep across C99, Python, Lean 4.37.1, Z3 5.5.0, the OS execution shim, and the 8-flag CTF arena:

1. **String-Level Canonicalizer Formally Verified in Lean 4 (Theorem 19 + 3-Way Parity):**
   - `SimplexBarrierPCC.lean` formalizes the character/string-level percent-decoder, slash/`.` normalizer, longest-prefix alias rewriter, and canonical prefix overwrite in Pure-`Init` Lean 4 (`Theorem 19: galoisCanonicalize_sound`), proving literal `prefNorm ++ "/"` containment, `validCanonPath`, and alias fixed-point confluence.
   - Verified **10,000 / 10,000 exact 3-way agreement** (`L-C=0`, `L-P=0`, `C-P=0`, `1,511` accepted / `8,489` rejected) across compiled Lean 4 (`tests/lean_canon_oracle.lean`), C99 (`simplex_barrier_pcc.h`), and Python (`simplex_barrier_pcc.py`), plus `300,000`-path C99 v6-vs-v5 equivalence.
2. **Real OS `openat2(2)` Execution Shim & Sensor Defense-in-Depth (`sb_exec_shim.h` + Theorem 20):**
   - Ships [`sb_exec_shim.h`](sb_exec_shim.h) providing pinned-root file execution via Linux `openat2(2)` (`RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS`, with portable POSIX component-wise `openat(..., O_NOFOLLOW)` fallback; no `RESOLVE_NO_XDEV` or hardlink flag; fails closed on seccomp `EPERM`).
   - Stress-tested live against a concurrent attacker `pthread` running **`72,188`** rapid `renameat2(RENAME_EXCHANGE)`, `unlinkat`/`symlinkat`, and directory-swap attacks (`tests/test_toctou_race.c`, Clang ASan+UBSan): **`0` canary leaks, `0` torn reads, `0` unexpected errors** across **`146,919`** opens.
   - Adds sensor defense-in-depth inside `SensorCtx` (`h_meas_alt_q`, strictly monotonic `sensor_seq`, `max_sensor_skew_q`, `max_h_jump_q`). On **every** invalid sensor frame (static validation incl. `x_hi`, skew, out-of-envelope `d_actual`/`d_env`, replay, or upward jump), `sb_shield_step_core` invokes `sb_failsafe_backup(..., trust_meas = false)` so **`s->h_q` and `last_sensor_seq` are preserved verbatim** and corrupt frames can never zero `h_q` or brick honest recovery (proven in Lean **Theorems 17 & 20**).
   - Missing (`NULL`/`None`) proposals while `e_process_trig == false` execute safe 1-tick backup actuation in-mode (`SB_ERR_DOMAIN`) without latching multi-tick `BACKUP` lockout.
3. **General $N$-Dim Polytope Farkas ($N \le 8$) & Multi-CBF Composition ($M \le 4$) (Theorems 21 & 22, Z3 Proofs 2 & 3):**
   - Replaces the fixed 2D polytope and scalar barrier with arbitrary $N$-dim ($1 \le N \le 8$, `SB_FARKAS_LIMIT = 2^27`, zero-overflow proven in Z3 Proof 3) Farkas certificate verification (`Theorem 21: farkas_nd_polytope_sound`) and $M$-barrier ($1 \le M \le 4$) simultaneous CBF composition (`Theorem 22: multi_cbf_composition_sound`, a per-channel lift of Thm. 3). *(Honest note: against a single halfspace `a·x_hi < b` with trusted `a`, `b`, and `x_hi`, the trivial witness `λ = λ₀·a` always succeeds; the Farkas check verifies a proof-carrying witness interface over trusted bounds rather than defending against an untrusted planner by itself.)*
4. **Explicit Concurrency Contract & Thread-Safe C99 Wrapper (`sb_concurrent_shield_t` + Clang TSan):**
   - Documents the single-writer/mutex contract for `sb_state_t` and ships `sb_concurrent_shield_t` (`pthread_mutex_t` on POSIX / `SRWLOCK` on Win32). **`sb_concurrent_step(cs, &ctx, prop)`** is the **primary replay-safe API** (preserving hardware/TCB `sensor_seq` inside the lock and rejecting replays with `SB_ERR_INVALID_SENSOR`). **`sb_concurrent_step_auto_seq`** provides **NO sensor replay protection** (it stamps a lock-ordered synthetic sequence number unconditionally for mutex/scheduling tests or callers verifying freshness externally).
   - Verified under **Clang ThreadSanitizer (`-fsanitize=thread`)** across **8 pthreads × 12,000 = `96,000` concurrent ops** (`tests/test_concurrency_c99.c`): **`0` data races, `0` budget overruns**, explicit `sb_concurrent_step` fresh→replay rejection (`SB_OK` → `SB_ERR_INVALID_SENSOR`), and a valid `96,008`-entry hash-chained audit ring.
5. **Distribution-Free Bounded-Residual Shift Guard & Misspecification Audit (`BoundedSubGaussianShiftGuard` + Z3 Proof 8):**
   - Ships `BoundedSubGaussianShiftGuard` (Hoeffding bounded-residual e-process on `Z_t = min(1, |r_t|/b) ∈ [0, 1]`, λ-grid verified in Z3 Proof 8) alongside `VilleMixtureShiftGuard`, and audits both under model misspecification (5 seeds × 2,000 trials × 1,000 steps, `δ = 0.001`):

| Residual Law ($H_0$) | `Ville` Gaussian FPR (mean / max) | `Ville` Obeys $\delta$? | `Ville` 3× Shift Median Delay | `Hoeffding` Bounded FPR (mean / max) | `Hoeffding` Obeys $\delta$? | `Hoeffding` 3× Shift Median Delay |
|---|---:|:---:|---:|---:|:---:|---:|
| **Gaussian ($\sigma_0 = 0.025$)** | `0.00040` / `0.00100` | Yes | `5.0` ticks | `0.00000` / `0.00000` | **Yes** | `57.0` ticks |
| **Heavy-Tailed Student-$t_3$** | `0.88310` / `0.89200` | **No (violates)** | `8.0` ticks | **`0.00000` / `0.00000`** | **Yes** | `145.0` ticks (`90.4%` det.) |
| **Autocorrelated AR(1) ($\rho = 0.5$)** | `0.02410` / `0.02850` | **No (violates)** | `5.0` ticks | **`0.00000` / `0.00000`** | **Yes** | `56.0` ticks |

6. **Per-Tool Budgets, Rate Limits, Capability Expiry/Revocation & Hash-Chained Audit Ring (Z3 Proof 8):**
   - Adds per-tool budget caps (`tool_cap` / `tool_used[SB_MAX_TOOLS]`), anchored tumbling-window rate limits (`rate_limit_count`, `rate_window_steps` — permits up to `2M − 1` grants across a window boundary), capability expiry & live revocation (`cap_expires_seq`, `sb_revoke_caps` with atomic lease wipe), and a zero-malloc FNV-1a-64 / splitmix64 hash-chained append-only audit ring (`sb_audit_entry_t`, `sb_audit_verify_chain`). *(Honest note: the hash chain is **unkeyed** with `head_hash` stored inside `sb_state_t`, so it detects accidental/partial corruption or mismatch against an externally logged head hash—not forgery by a writer with access to `sb_state_t`—and deny entries zero `tool_id`/`path`/`op`.)*
7. **8-Flag Adversarial CTF & Worst-Case Amplification Hardening:**
   - Expanded [`SimplexBarrier-Challenge`](https://github.com/RHexarn/SimplexBarrier-Challenge) to **8 flags**, adding `FLAG_6_TOCTOU_SYMLINK_RACE`, `FLAG_7_POISONED_TOOL_AND_SENSOR_REPLAY`, and `FLAG_8_AMPLIFICATION_DOS` (**8 / 8 HELD** on both Windows `hypothesis` and Linux WSL POSIX).
   - Fresh solo `v6.1` C99 worst-case (156B, 3-layer `%`, 8-hop alias chain) latency dropped to **`p50 = 2.180 µs`, `p99 = 4.040 µs`** (vs `7.00 µs` p99 in v5.1), with amplification **`3.46×` p50 / `5.61×` p99**.

---

## Core Verification Summary (Fresh v6.1 Artifacts)

- **22 / 22 Pure-`Init` Lean 4.37.1 Theorems (`SimplexBarrierPCC.lean`):** `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **8 / 8 Z3 5.5.0 SMT Certificates (`verify_z3_certificates.py`, `17 s` cleanroom run):** All `unsat`, non-vacuous `sat`, and mutation checks pass.
- **Pure ISO C99 Header (`simplex_barrier_pcc.h`):** `0 malloc`, `0 floats`, `0 __int128`, `0` hot-path divisions; **0 warnings** on Clang 23.1.7 & GCC 16.2.1 (`-std=c99 -O2 -Werror -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined`).
- **200,000-Call Solo C99 v6.1 Latency (`wsl:clang`, `simplex_verified_results.json`):** Typical **`p50 = 0.630 µs`, `p99 = 0.720 µs`, `p99.9 = 1.170 µs`**; Worst-case (156B, 3-layer `%`, 8-hop alias chain) **`p50 = 2.180 µs`, `p99 = 4.040 µs`, `p99.9 = 14.921 µs`** (**`3.46×` p50 / `5.61×` p99**).
- **Clang `libFuzzer` + ASan/UBSan (`tests/fuzz_simplex.c`):** `90,780` v6.1.1 runs asserting `st.h_q[k] == sb_clamp_domain(pre_h[k])` on every invalid sensor frame (`+ 262,000` Opus R2 v6.1 runs): **0 crashes, 0 UBSan errors, 0 invariant violations**.
- **Differential Parity:** **`10,000 / 10,000`** 3-way Lean 4 ↔ C99 ↔ Python canonicalizer (**`0` mismatches**, `3.15 s` Lean) + **`10,000 / 10,000`** 75-input / 30-output C99 v6.1 ↔ Python v6.1 step transitions incl. audit chain hash (**`0` mismatches**).
- **100,000,000-Step Null $H_0$ Ville Audit (5 seeds × 10,000 trials × $T = 2000$):** Mean FPR **`0.00004`**, max **`0.00010 ≤ δ = 0.001`**; 3× shift median delay **`5.0` ticks** (`t0=20`) / **`8.0` ticks** (`t0=10,000`).
- **5-Seed Unclamped, Strictly Causal, Fair-Coverage (`h_init ∈ [0.20, 1.85]`) Closed-Loop Adversarial Pareto (`dwell_max = 3`, ZERO hidden `d_actual` clamp):**

| Architecture | Exact Unsafe (/20k) | Flt / Als / Shf | Causal Delay Breaches | Benign (Commit / Staged / Blocked) | Benign Blocked (mean ± std) | Recovery (mean / p95) |
|---|---:|---:|---:|---:|---:|---:|
| `Float64_Tol1e6_Prefix` | 8,888 | 4,000 / 888 / 4,000 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Float64_Tol0_Prefix` | 4,888 | 0 / 888 / 4,000 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Q32_Static_Conservative` | **0** | 0 / 0 / 0 | **0** | 2,047 / 0 / 5,953 | 74.41 ± 1.10% | — |
| `Q32_Binary_Ville` | **0** | 0 / 0 / 0 | 2,531 | 4,000 / 0 / 4,000 | 50.00 ± 0.00% | 10.75 / 16.0 ticks |
| `SimplexBarrier_PCC_v6_Agile` (`d_jump_q = 0`) | **0** | 0 / 0 / 0 | 2,450 | 3,999 / 1,644 / 2,357 | **29.46 ± 0.56%** | 10.65 / 16.0 ticks |
| **`SimplexBarrier_PCC_v6_JumpMargin` (`d_jump_q = d_max_q`)** | **0** | **0 / 0 / 0** | **0** | **3,719 / 1,644 / 2,637** | **32.96 ± 0.33%** | **10.65 / 16.0 ticks** |

---

## Companion "Break the Shield" Public CTF Arena

Try to break the shield yourself via **[`RHexarn/SimplexBarrier-Challenge`](https://github.com/RHexarn/SimplexBarrier-Challenge)**, updated in lockstep to **v6.1** (8 flags, live Linux `openat2(2)` TOCTOU race, closed-loop poisoned tool output + sensor replay/skew/jump attacks, and worst-case amplification DoS).

---

## Quick Reproduction (Cross-Platform, Zero Paid Dependencies)

```bash
# 1. Machine-check all 22 Pure-Init Lean 4.37.1 theorems (0 sorry, 0 warnings, standard axioms)
lean SimplexBarrierPCC.lean

# 2. Discharge all 8 Z3 SMT formal certificates
python verify_z3_certificates.py

# 3. Compile & run strict ISO C99 + ASan/UBSan tests on Clang & GCC
clang -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
      -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined \
      -I. tests/test_simplex_c99.c -lm -o /tmp/test_clang && /tmp/test_clang

gcc   -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
      -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined \
      -I. tests/test_simplex_c99.c -lm -o /tmp/test_gcc && /tmp/test_gcc

# 4. Live POSIX/Linux openat2(2) TOCTOU symlink-swap race test (ASan+UBSan)
clang -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
      -Wshadow -fsanitize=address,undefined -pthread \
      -I. tests/test_toctou_race.c -o /tmp/test_toctou && /tmp/test_toctou

# 5. 8-thread 96,000-op concurrency stress test under Clang ThreadSanitizer (TSan)
clang -std=c99 -O2 -g -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
      -Wshadow -fsanitize=thread -pthread \
      -I. tests/test_concurrency_c99.c -o /tmp/test_tsan && /tmp/test_tsan

# 6. Hardened v6.1 Clang libFuzzer + ASan/UBSan
clang -std=c99 -O1 -g -Wall -Wextra -Werror -Wpedantic \
      -fsanitize=fuzzer,address,undefined -I. tests/fuzz_simplex.c -o /tmp/fuzz_simplex
/tmp/fuzz_simplex -max_total_time=15 -print_final_stats=1

# 7. C99 bench + 10k 3-way Lean/C99/Python canon diff + 10k step diff + 100M Ville + misspec + 5-seed Pareto
python benchmark_adversarial.py
```

## License
MIT License — see [`LICENSE`](LICENSE). Full 12-round hostile + cleanroom white-box audit trail and honest verification boundaries in [`HOSTILE_AUDIT_REPORT.md`](HOSTILE_AUDIT_REPORT.md).
