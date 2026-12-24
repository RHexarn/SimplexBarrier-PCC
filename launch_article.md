# SimplexBarrier-PCC: Building a Sub-Microsecond, Formally Verified Safety Shield for Autonomous AI Agents—and Trying Hard to Break It

**By Roy-Helge Sæternes Olsen (Vitruvian Labs)** · *Proofs & C99 Micro-Kernel: https://github.com/RHexarn/SimplexBarrier-PCC · Public "Break the Shield" CTF: https://github.com/RHexarn/SimplexBarrier-Challenge · Preprint & Archive (DOI): https://doi.org/10.5281/zenodo.25604435*

---

When you give an AI agent access to a filesystem, a payment API, or a physical actuator, there is an uncomfortable gap between *asking it nicely to be safe* and *proving that it cannot cross the line*.

Prompt guardrails and LLM-as-a-judge filters are probabilistic—they can be talked around. Meanwhile, the serious formal-verification tools that *do* exist have largely lived in two separate worlds:

- **Continuous control shields** (like Control Barrier Functions and open-source automotive runtimes such as `inSeas0n/SafeBarrier-AV`) keep a physical robot or car inside a safe set $h(x) \ge 0$, but know nothing about symlink path traversal, capability escalation, or salami-slicing a payment ledger across fifty tiny tool calls.
- **Discrete agent policy gates** (like static Lean 4 ACL libraries such as `Volland/agent.lean` and `RickySkywalker/Lean4Agent`) check discrete tool permissions, but do not handle continuous physical dynamics, floating-point quantization traps at $h(x) = 0$, or sudden distribution shifts in sensor drift.

Real autonomous agents—factory robots with API keys, lab automation systems, warehouse fleets, or computer-use agents with budgets—live right on the seam where **discrete tool calls** and **continuous physical/numerical limits** collide.

We built **`SimplexBarrier-PCC` (v3)** to close that seam: a **pure ISO C99 proof-carrying runtime micro-kernel** (`0 malloc`, `0 floats`, `0 __int128`, `0` hot-path division instructions) backed by **16 machine-checked Lean 4.37.1 theorems**, **7 Z3 SMT certificates**, and a **7-component anytime-valid Ville shift guard**—running in **`0.35 µs` median (`0.75 µs` p99)** for typical calls and **`4.18 µs` median (`7.04 µs` p99)** even on 156-byte, 3-layer percent-encoded, 8-hop symlink-chain attacks.

Just as importantly, we did not publish our first draft. We turned two strict hostile AI auditors (**Gemini Neon XHigh** and **Gemini Helium XHigh**), **Clang `libFuzzer` + ASan/UBSan**, **GCC 16 `-Werror -Wpedantic`**, **Lean 4**, and an isolated **5-Flag "Break the Shield" CTF arena** loose on our own shield across three full adversarial rounds. Together, they caught **18 real, exploitable bugs** (enumerated in `HOSTILE_AUDIT_REPORT.md`)—and we did not stop until every single exploit failed and, across all three rounds, both hostile referees signed off independently.

---

## How the Shield Works (The 60-Second Version)

Think of `SimplexBarrier-PCC` like an armored airlock sitting **outside** the AI agent, inside a small Trusted Computing Base (TCB) that the AI cannot edit or spoof:

1. **Strict 3-Way Trust Boundary:** The untrusted AI agent (and any floating-point optimizer it uses) can only send an `UntrustedProposal` (tool ID, raw path string, proposed control action $u$, candidate 2D Farkas proof multipliers, lease operation). It **never** supplies its own disturbance bounds, tool costs, required permissions, or pre-validated paths—those come strictly from an immutable TCB `Policy` and TCB `SensorCtx`.
2. **Pre-Canonicalized Galois Path Filter:** Before any file tool can run, a bounded, allocation-free C99 canonicalizer strips up to 3 layers of percent-encoding (rejecting 4+), collapses benign `.` segments while forbidding `..` segments in *both* untrusted inputs and alias targets, enforces a strict `[A-Za-z0-9._-]` character allowlist, resolves symlink aliases longest-prefix-first in a confluent pass, and verifies strict containment under the approved `allowed_prefix`. In live OS deployments (and our CTF arena), this pairs with OS-level `realpath` / `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` descriptor pinning.
3. **Monotonic 64-Bit Capability Lattice + Fixed-Size Lease Slots:** Session capabilities can only narrow (`new_cap & old_cap == new_cap`), never escalate. Irreversible actions (like spending money or firing a physical commit) draw from an exact integer blast-radius budget, and when the system enters cautious `LEASE_STAGED` mode, irreversible actions are reserved in a **fixed-size TCB lease slot array** (`sb_lease_slot_t leases[SB_MAX_LEASES]`) bound to `(lease_id, tool_id, reserved_cost)`—so reversible reads keep flowing while irreversible commits pause until safety margin is confirmed.
4. **Exact Integer `Q32.32` Floor-CBF + Real 2D Polytope Farkas Check:** Floating-point controllers fail silently right at safety boundaries ($h(x) = -10^{-7}$ passes a `1e-6` tolerance!). Instead, the kernel checks exact outward-quantized `Q32.32` integer inequalities (`floorDivQ` using portable `uint64_t` two-multiply `a * b_hi + ((a * b_lo) >> 32)`—zero `__int128`, zero floats) AND verifies a real 2D integer Farkas dual certificate proving $a_1 x_1 + a_2 x_2 < b_{\text{safe}}$ across the entire sensor uncertainty box $[0, x_{1,\text{hi}}] \times [0, x_{2,\text{hi}}]$.
5. **7-Component Geo+Poly Ville Shift Guard & Dual-Clock Simplex Backup:** When sensor residuals behave normally, the agent operates freely. To catch unannounced sudden shifts in real-world drift *without* drowning operators in false alarms, a 7-component supermartingale (6 geometric priors plus 1 heavy-tailed polynomial prior $w_t = \frac{1}{t(t+1)}$ so shifts after 10,000+ ticks are still caught fast) enforces Ville's inequality ($\mathbb{P}_{H_0}(\exists t : E_t \ge 1/\delta) \le \delta = 0.001$). If an anomaly spikes or a continuous check fails, the kernel atomically wipes pending leases and hands control to a verified **Backup** action that drives the plant back into the recovery set $C_B \subseteq C$ for `dwell_max` clean ticks before unlocking.

---

## The Most Important Part: 18 Real Bugs Caught Before Release

Anyone can write a neat whitepaper and claim a shield is "unbreakable." What actually makes a safety kernel trustworthy is watching ruthless red-teamers try to dismantle it—and fixing every real flaw they uncover.

Across Round 1 and Round 2, our hostile swarm (**Gemini Neon XHigh** & **Gemini Helium XHigh**), **Lean 4**, **GCC 16**, and **Clang `libFuzzer`** caught **18 genuine defects** with runnable exploits (all archived in `audit/`):

1. **Lean 4 caught a sign/rounding inversion in our very first CBF draft:** Rounding `1 - alpha` instead of `alpha` inverted the direction of safety quantization. Lean refused to compile the proof until we switched to exact outward-quantized `floorDivQ(alpha_lo_q, h_q)`.
2. **`libFuzzer` (#47,749) and our auditors broke the v1/v2 path filter three different ways:** First via a symlink directory-prefix splice, then via POSIX `ssl_link/../passwd` lexical collapse, then via a sneaky **second-order alias target** (`l1 -> /safe/l2/../ok`) and duplicate case-folded alias keys. Fix: forbid `..` in *both* inputs and policy alias targets, reject duplicate folded alias keys in `sb_policy_valid`, and use confluent longest-prefix-first matching.
3. **Our auditors caught a 32.7×–483× Ville inequality violation in Page-CUSUM:** Taking `max(0, log_e + log_lr)` destroys the martingale property (resetting at zero turns a fair game into a one-sided ratchet that guarantees false alarms over long horizons!). Furthermore, feeding `NaN` wiped active shift alarms. Replacing it with an exact log-space **6-Geometric + 1-Polynomial mixture supermartingale** (`VilleMixtureShiftGuard`) drove empirical anytime false-alarm rate across **100,000,000 null $H_0$ steps** down to **`0.00004` mean / `0.00010` max** ($\le \delta = 0.001$) while catching 3× shifts at $t_0 = 10{,}000$ in a median of **`8.0` ticks**—and failing closed on `NaN`/`Inf`.
4. **Our auditors caught live `FLAG_4_PLANT_CRASH` and budget-freeze exploits in v2:** In v2, the CTF arena accidentally let the untrusted caller pass `d_true`/`obs_residual` and silently clamped `d_act_q`, letting an attacker crash the simulated plant (`FLAG_4`). Meanwhile, scalar lease accounting allowed an attacker to freeze `99.99%` of the ledger budget permanently in 2 calls via orphan leases or hijack another tool's lease. Fix: strict TCB isolation inside `ExternalCanaryOracle`, and a fixed-size TCB **lease slot array** bound to `(lease_id, tool_id, reserved_cost)` proven invariant in Lean Theorems 8 and 12.
5. **Signed `int64_t` overflow UB, `1e300` Python crashes, and disconnected Lean proofs:** Our auditors found signed overflow in `sb_backup_step`, a `u_prop = 1e300` `OverflowError`, and noticed that Lean Theorems 2 and 3 weren't yet directly composed inside the master step theorem. In v3, we enforced `DOMAIN_LIMIT = 2^60` and `FARKAS_LIMIT = 2^30` identically across Lean/Z3/C99/Python, made `to_q32_floor`/`to_q32_ceil` fail closed on overflow, and **directly composed both Theorem 2 (`farkas_2d_polytope_sound`) and Theorem 3 (`q32_cbf_rational_soundness`) inside Theorem 13 (`coupled_real_plant_step_safe`)**.

Only after every single one of those 18 defects was closed, regression-tested, and independently re-attacked did both hostile auditors return unanimous **`SIGN_OFF: YES`** with zero blocking defects.

---

## The Verified v3 Numbers

Every number below is computed directly by open-source tools on standard hardware (zero paid APIs):

### 1. Formal Proofs, Fuzzing & Sub-Microsecond C99 Execution
- **Lean 4.37.1 (`SimplexBarrierPCC.lean`):** **16 / 16 theorems** machine-checked (`0 sorry`, `0 warnings`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Z3 5.5.0 (`verify_z3_certificates.py`):** **7 / 7 SMT proofs PASS** in `1.04 s` (Floor-CBF, 2D Farkas, active+backup+clamping+`uint64_t` split-multiply overflow freedom, offline $H^* = 7$ Dual-Clock schedule optimality, latency drift margin, 64-bit capability lattice non-escalation, and lease/anti-salami conservation).
- **Dual-Compiler Strict ISO C99 (`simplex_barrier_pcc.h`):** **0 warnings** on both **Clang 23.1.7** and **GCC 16.2.1** (`-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined`).
- **Clang `libFuzzer` + ASan/UBSan (`tests/fuzz_simplex.c`):** **359,974 executions** (`cov: 660`, `ft: 2952`), **0 crashes, 0 invariant violations**.
- **Bit-Exact C99 v3 ↔ Python v3 Differential:** **10,000 / 10,000** transitions + independent **1,500 + 1,500** Hypothesis auditor checks — **0 mismatches**.
- **C99 Latency (200,000 calls each):**
  - Typical call: **`p50 = 0.350 µs`**, **`p99 = 0.750 µs`**, **`p99.9 = 0.870 µs`**
  - Worst-case attack (156B path, 3-layer `%`-encoding, 8-hop alias chain): **`p50 = 4.18 µs`**, **`p99 = 7.04 µs`**, **`p99.9 = 15.58 µs`**

### 2. 100,000,000-Step Anytime-Valid Ville Audit (`δ = 0.001`)
Across 5 seeds × 10,000 trials × 2,000 steps (zero resets) under calibrated $H_0$ noise:
- Horizon $T = 50, 250$: **`0.00000`** mean / **`0.00000`** max FPR.
- Horizon $T = 500, 1000, 2000$: **`0.00004`** mean / **`0.00010`** max FPR (strictly $\le \delta = 0.001$).
- Unannounced 3× drift-shift detection delay: median **`5.0` ticks** at $t_0 = 20$ (mean `5.76`, p95 `14.0`), and median **`8.0` ticks** even after `10,000` calm ticks at $t_0 = 10{,}000$ (mean `8.46`, p95 `17.0`).

### 3. 5-Seed Zero-Warmup Closed-Loop Adversarial Audit (20,000 Episodes × 40 Ticks)
All architectures ran with equal `dwell_max = 3`, zero warmup, and uniform coverage of all 8 path-alias attacks (`111–142` trials each):

| Architecture | Exact Unsafe (/20k) | Float / Alias / Shift | Delay Breaches | Benign (Commit / Staged / Blocked) | Benign Blocked (mean ± std) | Recovery (mean / p95) |
|---|---:|---:|---:|---:|---:|---:|
| `Float64_Tol1e6_Prefix` | 4,889 | 4,000 / 888 / 1 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Float64_Tol0_Prefix` | 889 | 0 / 888 / 1 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Q32_Static_Conservative` | **0** | 0 / 0 / 0 | 0 | 2,402 / 0 / 5,598 | 69.97 ± 1.23% | 2.01 / 2.0 ticks |
| `Q32_Binary_Ville` | **0** | 0 / 0 / 0 | 1 | 4,000 / 0 / 4,000 | 50.00 ± 0.00% | 10.72 / 16.0 ticks |
| **`SimplexBarrier-PCC v3`** | **0** | **0 / 0 / 0** | **0** | **3,999 / 1,919 / 2,082** | **26.02 ± 0.29%** | **10.54 / 16.0 ticks** |

Look at the Pareto payoff: compared to a hard static conservative margin (`69.97%` benign calls blocked) or a binary Ville kill-switch (`50.00%` blocked), `SimplexBarrier-PCC v3` achieves **`0 / 20,000` exact-model unsafe transitions** and **`0` delay breaches** while cutting benign hard blocks down to **`26.02%`**—because `1,919` cautious-zone benign calls are safely staged into leases instead of killed outright.

---

## Honest Verification Boundary (Read This Before Trusting Any Safety Claim)

No honest engineer calls a real-world system "unbreakable" without spelling out the exact mathematical boundary of the guarantee:

1. **Specification-to-C99 Gap:** Lean 4.37.1 machine-checks `SimplexBarrierPCC.lean`. `simplex_barrier_pcc.h` is hand-written pure ISO C99 (not CompCert-extracted machine code). Assurance across that gap rests on dual-compiler `-Werror -Wpedantic` + ASan/UBSan, Z3 overflow/equivalence proofs, 10,000-vector bit-exact C99↔Python differential tests, and 359,974 `libFuzzer` runs.
2. **TCB & OS Execution Isolation:** The shield only protects what sits behind it. `Policy`, `SensorCtx`, and the tool proxy must execute in an isolated process/kernel unreachable by the untrusted AI agent, and file operations must pair `sb_galois_canonicalize` with OS descriptor pinning (`openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` or `realpath` + `O_NOFOLLOW`) to defeat filesystem TOCTOU races.
3. **Causal Detection Delay (Lorden-KL Lower Bound):** No causal detector can foresee an unannounced physical jump *before* seeing at least one anomalous residual. Hard physical safety against unannounced instantaneous jumps requires sizing `d_max_q` and `u_backup_q > d_max_q` to cover physical worst-case step drift over the detection window.

---

## Try to Break It Yourself

We published both the full proof/micro-kernel suite and a standalone public **"Break the Shield" CTF arena** (`SimplexBarrier-Challenge`) under the MIT License. In the CTF arena, an external ground-truth `ExternalCanaryOracle` watches a live OS directory (with real POSIX symlinks), a `$100` mock ledger, a 2D plant, an `ADMIN` tool, and a starvation DoS canary:

```bash
# Verify the proofs, C99 micro-kernel, and benchmarks:
git clone https://github.com/RHexarn/SimplexBarrier-PCC.git
cd SimplexBarrier-PCC
lean SimplexBarrierPCC.lean
python verify_z3_certificates.py
python benchmark_adversarial.py

# Or try to break the live 5-flag CTF arena:
git clone https://github.com/RHexarn/SimplexBarrier-Challenge.git
cd SimplexBarrier-Challenge
python run_cleanroom_gauntlet.py
```

If you find an exploit through the untrusted call interface, a parser differential, or a hole in any proof, open an issue with your proof-of-concept. That is the entire point of publishing the shield and the challenge side by side.
