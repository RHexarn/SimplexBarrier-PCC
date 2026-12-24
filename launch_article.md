# SimplexBarrier-PCC: Building a Sub-Microsecond, Formally Verified Safety Shield for Autonomous AI Agents—and Trying Hard to Break It Across 7 Hostile Audits

**By Roy-Helge Sæternes Olsen (Vitruvian Labs)** · *Proofs & C99 Micro-Kernel: https://github.com/RHexarn/SimplexBarrier-PCC · Public "Break the Shield" CTF: https://github.com/RHexarn/SimplexBarrier-Challenge · Preprint & Archive (DOI): https://doi.org/10.5281/zenodo.25604435*

---

When you give an AI agent access to a filesystem, a payment API, or a physical actuator, there is an uncomfortable gap between *asking it nicely to be safe* and *proving that it cannot cross the line*.

Prompt guardrails and LLM-as-a-judge filters are probabilistic—they can be talked around. Meanwhile, the serious formal-verification tools that *do* exist have largely lived in two separate worlds:

- **Continuous control shields** (like Control Barrier Functions and open-source automotive runtimes such as `inSeas0n/SafeBarrier-AV`) keep a physical robot or car inside a safe set $h(x) \ge 0$, but know nothing about symlink path traversal, capability escalation, case-swapped lease TOCTOU, or salami-slicing a payment ledger across fifty tiny tool calls.
- **Discrete agent policy gates** (like static Lean 4 ACL libraries such as `Volland/agent.lean` and `RickySkywalker/Lean4Agent`) check discrete tool permissions, but do not handle continuous physical dynamics, floating-point quantization traps at $h(x) = 0$, or sudden distribution shifts in sensor drift.

Real autonomous agents—factory robots with API keys, lab automation systems, warehouse fleets, or computer-use agents with budgets—live right on the seam where **discrete tool calls** and **continuous physical/numerical limits** collide.

We built **`SimplexBarrier-PCC` (v5.1)** to close that seam: a **pure ISO C99 proof-carrying runtime micro-kernel** (`0 malloc`, `0 floats`, `0 __int128`, `0` hot-path divisions) backed by **18 machine-checked Lean 4.37.1 theorems**, **7 Z3 SMT certificates**, and a **7-component anytime-valid Ville shift guard**—running in **`0.38 µs` median (`0.45 µs` p99)** for typical calls and **`4.08 µs` median (`7.00 µs` p99)** even on 156-byte, 3-layer percent-encoded, 8-hop symlink-chain attacks.

Just as importantly, we did not publish our first draft—or even our third or fourth. We turned **four independent frontier AI auditors** (**Google Gemini Neon XHigh**, **Gemini Helium XHigh**, **Gemini Carbon High**, and **Anthropic Claude Opus 4.8**), **Clang `libFuzzer` + ASan/UBSan**, **GCC 16 `-Werror -Wpedantic`**, **Lean 4**, and an isolated **5-Flag "Break the Shield" CTF arena** loose on our own shield across **seven hostile rounds**. Together, they caught **36 real, exploitable defects**—including critical v3/v4 kernel bugs and two live CTF flag captures—and we did not stop until every exploit failed, **Gemini Carbon High** signed off (`V5_VERDICT: UNBREAKABLE_SIGN_OFF`), and **Claude Opus 4.8** reported a completely clean 24,000-call final pass (*"Final pass: clean — 0 oracle breaches, 0 uncaught exceptions"*).

---

## How the Shield Works (The 60-Second Version)

Think of `SimplexBarrier-PCC` like an armored airlock sitting **outside** the AI agent, inside a small Trusted Computing Base (TCB) that the AI cannot edit or spoof:

1. **Strict 3-Way Trust Boundary:** The untrusted AI agent (and any floating-point optimizer it uses) sends only an `UntrustedProposal` (tool ID, raw path string, proposed control action $u$, candidate 2D Farkas proof multipliers, lease operation). It **never** supplies its own actuator limits, disturbance bounds, sensor state $h_{\text{meas}}$, tool costs, or pre-validated paths—those come strictly from an immutable TCB `Policy` and TCB `SensorCtx`.
2. **Pre-Canonicalized, Prefix-Normalized Galois Path Filter:** Before any file tool can run, a bounded, allocation-free C99 canonicalizer strips up to 3 layers of percent-encoding (rejecting 4+), forbids `..` segments in *both* untrusted inputs and policy alias targets, enforces a strict `[A-Za-z0-9._-]` character allowlist, uses ASCII-only folding (immune to Unicode Kelvin `\u212a` mismatches), resolves symlink aliases longest-prefix-first in a confluent pass, normalizes the matched prefix bytes to `pref_norm`, and verifies strict containment under `allowed_prefix`. In live OS deployments (and our CTF arena), this pairs with OS-level `realpath` / `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` descriptor pinning and host-matched `case_insensitive` (`False` on POSIX).
3. **Monotonic 64-Bit Capability Lattice + Exact-Path Lease Slots:** Session capabilities can only narrow (`new_cap & old_cap == new_cap`), never escalate. Irreversible actions draw from an exact integer blast-radius budget, and pending leases live in a **fixed-size TCB lease slot array** (`sb_lease_slot_t leases[SB_MAX_LEASES]`) bound to `(lease_id, tool_id, canon_path, reserved_cost)`. Committing or aborting a lease requires exact byte-for-byte `strcmp == 0` matching on `canon_path`, `tool_id`, and effective cost—closing cross-tool, path-swap, case-swap, and cost-mismatch TOCTOU attacks.
4. **Actuator-Bounded, Sensor-Anchored `Q32.32` Floor-CBF + First-Class Jump Margin + 2D Farkas:** Instead of floating-point checks that fail silently at $h(x) = -10^{-7}$, the kernel anchors every step to trusted sensor-measured `h_meas_q`, enforces trusted actuator bounds `u_min_q <= u_q <= u_max_q`, checks exact outward-quantized `Q32.32` integer CBF inequalities (plus an optional first-class integer 1-step jump margin `Policy.d_jump_q` to absorb unannounced worst-case jumps in zero extra floats!), and verifies a real 2D integer Farkas dual certificate proving $a_1 x_1 + a_2 x_2 < b_{\text{safe}}$ across the sensor uncertainty box $[0, x_{1,\text{hi}}] \times [0, x_{2,\text{hi}}]$.
5. **Non-Starving Anti-DoS Separation + Guaranteed Fail-Safe Backup + Ville Shift Guard:** A 7-component supermartingale (6 geometric priors plus 1 heavy-tailed polynomial prior $w_t = \frac{1}{t(t+1)}$ with scaled `log_cap`) monitors sensor residuals under Ville's inequality ($\mathbb{P}_{H_0}(\exists t : E_t \ge 1/\delta) \le \delta = 0.001$). Real environmental shift alarms (`e_process_trig`, checked *first* so malformed proposals can never mask them) and invalid sensor/state conditions trigger guaranteed fail-safe **Backup** (`u_exec_q = u_backup_q`, atomic lease wipe, `dwell_max` clean ticks in $C_B$). Crucially, if the environment is healthy and *only* an untrusted proposal is malformed (e.g. `farkas_duals=(0,0,0)` or `u_q = 2^60`), the kernel rejects the discrete action and applies safe 1-tick `u_backup_q` **in-mode** without latching multi-tick `BACKUP` lockout—making malformed-proposal starvation DoS mathematically impossible (Lean Theorem 18).

---

## The Most Important Part: 36 Real Bugs Caught Across 7 Hostile Rounds

Anyone can write a neat whitepaper and claim a shield is "unbreakable." What actually makes a safety kernel trustworthy is watching multiple independent red-teamers try to dismantle it—and fixing every real flaw they uncover:

- **Rounds 1–2 (Gemini Neon XHigh & Gemini Helium XHigh + Lean 4 + `libFuzzer` → 18 defects closed in v3):** Caught a CBF rounding inversion, three symlink/alias-target `..` bypasses, a 32.7×–483× Page-CUSUM Ville violation, `NaN` alarm wiping, signed `int64_t` overflow UB, orphan budget freezes, cross-tool lease hijacks, and a v2 CTF `d_true` spoofing breach.
- **Round 4 (Claude Opus 4.8 independent cleanroom white-box audit of v3 → 7 defects closed in v4):** Caught **three serious kernel bugs**—unbounded `u_q = 2^60` barrier inflation, fail-open `u_exec_q = 0` when `d_actual > d_env` or `h < 0`, and `/safe/a.txt` → `/safe/other.db` lease-swap TOCTOU—plus a hidden `min(d_env_q, d_true)` clamp in our benchmark, a tautological Z3 Proof 7, and a signed left-shift UB in the fuzzer. Every single one was fixed in lockstep across C99, Python, Lean 4 (new Theorem 17), Z3 (non-circular 3-step Proof 7), and an honest unclamped causal benchmark.
- **Rounds 5–6 (Claude Opus 4.8 CTF + Gemini Carbon High on v4 & v5 → 10 defects closed in v5):** Claude captured two live CTF flags on v4 (`FLAG_1` via `/safe/other.db` → `/safe/OTHER.DB` case-fold lease swap and `FLAG_5` via `farkas_duals=(0,0,0)` forced-backup starvation) plus a `/SAFE/notes.txt` `AssertionError` crash. Carbon High independently caught a benchmark-only float64 `JumpMargin` wrapper, loose `sb_state_valid` streak/lease checks, `"/safe//"`, Unicode Kelvin `\u212a`, a default `u_prop = 0.05` CBF-drain vector in `challenge_arena.py`, and Python type-confusion crashes. We closed all 10 cleanly—promoting `d_jump_q` into the C99/Python/Lean/Z3 kernel, proving non-starvation in Lean Theorem 18, enforcing exact `strcmp == 0` lease matching, and hardening Python with strict `_is_int` guards—earning **`V5_VERDICT: UNBREAKABLE_SIGN_OFF`** from Carbon High.
- **Round 7 (Claude Opus 4.8 on v5 → 1 Python-only wire-int bug closed in v5.1):** Claude verified both v4 flags dead (`0/200` and `300/300`) and 0 breaches across 24,000 fuzz calls, but caught one subtle Python-mirror crash when a wire-style JSON caller passed bare integer `op=0` instead of `ActionOp.COMMIT` (`grant.op.name` threw `AttributeError`). Coercing `ActionOp(prop.op)` inside a guarded `try` closed it cleanly, and Claude's final pass returned **0 oracle breaches and 0 uncaught exceptions across 24,000 heavy type-confusion fuzz calls**.

---

## The Verified v5.1 Numbers

Every number below is computed directly by open-source tools on standard hardware (zero paid APIs):

### 1. Formal Proofs, Fuzzing & Sub-Microsecond C99 Execution
- **Lean 4.37.1 (`SimplexBarrierPCC.lean`):** **18 / 18 theorems** machine-checked (`0 sorry`, `0 warnings`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), including fail-safe backup (**Thm. 17**), anti-starvation non-lockout (**Thm. 18**), exact path+cost lease integrity (**Thm. 8**), and composed real-plant + 1-step jump-margin safety (**Thm. 13**).
- **Z3 5.5.0 (`verify_z3_certificates.py`):** **7 / 7 SMT proofs PASS** in `1.74 s` (Floor-CBF, 2D Farkas, actuator + `d_jump_q` + expanded failsafe + `uint64_t` split-multiply overflow freedom, offline $H^* = 7$ schedule optimality, latency drift margin, 64-bit capability lattice, and non-circular 3-step symbolic 2-slot lease transition Proof 7).
- **Dual-Compiler Strict ISO C99 (`simplex_barrier_pcc.h`):** **0 warnings** on both **Clang 23.1.7** and **GCC 16.2.1** (`-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined`).
- **Clang `libFuzzer` + ASan/UBSan (`tests/fuzz_simplex.c`):** **605,485 combined executions** (`305,485` primary + `300,000` independent auditor-carbon), **0 crashes, 0 UBSan errors, 0 invariant violations**.
- **Bit-Exact C99 v5.1 ↔ Python v5.1 Differential:** **10,000 / 10,000** transitions (`ci ∈ {0, 1}`, `d_jump_q ∈ {0, d_max_q}`) — **0 mismatches**.
- **C99 Latency (200,000 calls each):**
  - Typical call: **`p50 = 0.380 µs`**, **`p99 = 0.450 µs`**, **`p99.9 = 0.850 µs`**
  - Worst-case attack (156B path, 3-layer `%`-encoding, 8-hop alias chain): **`p50 = 4.08 µs`**, **`p99 = 7.00 µs`**, **`p99.9 = 10.26 µs`**

### 2. 100,000,000-Step Anytime-Valid Ville Audit (`δ = 0.001`)
Across 5 seeds × 10,000 trials × 2,000 steps (zero resets) under calibrated $H_0$ noise:
- Horizon $T = 50, 250$: **`0.00000`** mean / **`0.00000`** max FPR.
- Horizon $T = 500, 1000, 2000$: **`0.00004`** mean / **`0.00010`** max FPR (strictly $\le \delta = 0.001$).
- Unannounced 3× drift-shift detection delay: median **`5.0` ticks** at $t_0 = 20$ (mean `5.76`, p95 `14.0`), and median **`8.0` ticks** even after `10,000` calm ticks at $t_0 = 10{,}000$ (mean `8.46`, p95 `17.0`). Scaled `log_cap` verified down to `δ = 1e-25`.

### 3. Unclamped, Strictly Causal, Fair-Coverage 5-Seed Pareto (`h_init ∈ [0.20, 1.85]`)
Zero hidden disturbance clamps, zero future-disturbance oracles, equal `dwell_max = 3`, uniform coverage of all 8 path-alias attacks (`111–142` trials each):

| Architecture | Exact Unsafe (/20k) | Float / Alias / Shift | Causal Delay Breaches | Benign (Commit / Staged / Blocked) | Benign Blocked (mean ± std) | Recovery (mean / p95) |
|---|---:|---:|---:|---:|---:|---:|
| `Float64_Tol1e6_Prefix` | 8,888 | 4,000 / 888 / 4,000 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Float64_Tol0_Prefix` | 4,888 | 0 / 888 / 4,000 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Q32_Static_Conservative` | **0** | 0 / 0 / 0 | **0** | 2,047 / 0 / 5,953 | 74.41 ± 1.10% | — |
| `Q32_Binary_Ville` | **0** | 0 / 0 / 0 | 2,531 | 4,000 / 0 / 4,000 | 50.00 ± 0.00% | 10.75 / 16.0 ticks |
| `SimplexBarrier_PCC_v5_Agile` (`d_jump_q = 0`) | **0** | 0 / 0 / 0 | 2,450 | 3,999 / 1,644 / 2,357 | **29.46 ± 0.56%** | 10.65 / 16.0 ticks |
| **`SimplexBarrier_PCC_v5_JumpMargin` (`d_jump_q = d_max_q`)** | **0** | **0 / 0 / 0** | **0** | **3,719 / 1,644 / 2,637** | **32.96 ± 0.33%** | **10.65 / 16.0 ticks** |

Look at the honest Pareto tradeoff: enabling first-class integer `Policy.d_jump_q = d_max_q` eliminates all `2,450` 1-tick causal delay breaches at an honest `+3.50%` benign blocking cost vs. `Agile` (`32.96%` vs `29.46%`)—while still cutting benign hard-blocking by **`41.45` percentage points** (`>2.25×` lower) compared to `Q32_Static_Conservative` (`74.41%`).

---

## Honest Verification Boundary (Read This Before Trusting Any Safety Claim)

No honest engineer calls a real-world system "unbreakable" without spelling out the exact mathematical boundary of the guarantee:

1. **Specification-to-C99 Gap:** Lean 4.37.1 machine-checks `SimplexBarrierPCC.lean`. `simplex_barrier_pcc.h` is hand-written pure ISO C99 (not CompCert-extracted machine code). In particular, Lean `validCanonPath` models tokenized segment lists—C percent-decoding, prefix normalization, and alias-table rewriting are verified via C99 unit tests, 605,485 Clang `libFuzzer` + ASan/UBSan runs, and 10,000-vector differential equivalence.
2. **Scope of Lean Theorem 16:** Theorem 16 proves the algebraic mass-split identity `(M + w) + (R - w) = M + R`; anytime-valid FPR control relies on the standard analytic proof of Ville's inequality for nonnegative supermartingales, corroborated across 100,000,000 calibrated null $H_0$ steps.
3. **TCB & OS Execution Isolation:** `Policy`, `SensorCtx` (including real sensor `h_meas_q`), and the tool proxy must execute inside an isolated TCB unreachable by the untrusted AI agent, and file opens must pair `sb_galois_canonicalize` with OS descriptor pinning (`openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` or `realpath` + `O_NOFOLLOW`) and host-matched `case_insensitive` (`false` on POSIX).
4. **Causal Detection Delay (Lorden-KL Lower Bound):** No causal detector can foresee an unannounced instantaneous shift *before* observing a shifted residual or disturbance. Eliminating 1-tick causal delay breaches requires setting `Policy.d_jump_q = d_max_q` (`JumpMargin`).

---

## Try to Break It Yourself

Both the full proof/micro-kernel suite and the standalone public **"Break the Shield" CTF arena** (`SimplexBarrier-Challenge`) are published under the MIT License:

```bash
# Verify the proofs, C99 micro-kernel, and unclamped benchmarks:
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
