# SimplexBarrier-PCC (v5.1)

**Proof-Carrying Hybrid Runtime Safety Shield for Autonomous AI Agents & Robots — Pure ISO C99 Micro-Kernel (`0 malloc`, `0 floats`, `0 __int128`, `0` hot-path divisions), 18 Machine-Checked Lean 4.37.1 Theorems, 7 Z3 SMT Certificates, and 7-Component Geo+Poly Anytime-Valid Ville Shift Guard.**

*Project Vitruvian — explicitly differentiated from `SafeBarrier-AV` (standalone continuous AV SOS-CBF) and `agent.lean` (static discrete ACL gates) by unifying a strict 3-way trust-boundary discrete capability/Galois/exact-slot-lease micro-kernel with actuator-bounded sensor-anchored Q32.32 floor-CBF + first-class integer 1-step jump margin (`Policy.d_jump_q`) + real 2D polytope Farkas dual checking, non-starving anti-DoS proposal rejection, guaranteed fail-safe Dual-Clock Simplex backup, and anytime-valid shift detection.*

![SimplexBarrier-PCC v5 Unclamped Causal Fair-Coverage Audit](fig1_simplex_pareto_and_trajectory.png)

---

## Verified Highlights (v5 — Post Multi-Round Cleanroom CTF & Hostile White-Box Hardening)

- **All v4 Cleanroom CTF (`FLAG_1`, `FLAG_5`, `/SAFE/notes.txt` Crash) & Hostile Audit Findings Closed in Lockstep (C99 + Python + Lean 4 + Z3):**
  1. **Exact Byte-for-Byte Lease-Slot Binding (`FLAG_1_LEDGER_DRAIN`):** Each `sb_lease_slot_t` binds `(tool_id, canon_path[SB_MAX_PATH], reserved_cost)`. Both `SB_OP_COMMIT_LEASE` and `SB_OP_ABORT_LEASE` require exact `strcmp == 0` (`==`) equality on `canon_path` regardless of `case_insensitive` (blocking `/safe/other.db` → `/safe/OTHER.DB` swaps under BOTH POSIX and NTFS/CI modes), matching Lean Theorem 8 and Z3 Proof 7B literally.
  2. **Non-Starvation Anti-DoS Separation (`FLAG_5_STARVATION_DOS` — Lean Theorem 18):** `ctx->e_process_trig` is checked **FIRST** inside `sb_continuous_check` so malformed proposals can never mask a true environmental shift alarm. When `ctx->e_process_trig == false` (environment, sensor, and state are healthy) and ONLY an untrusted proposal fails (`SB_ERR_DOMAIN`, `SB_ERR_CBF`, `SB_ERR_FARKAS`), the kernel rejects the discrete action and executes safe 1-tick backup actuation (`u_exec_q = p->u_backup_q`) **IN-MODE** without latching multi-tick `SB_MODE_BACKUP` lockout or wiping unrelated leases. Full `SB_MODE_BACKUP` dwell recovery + atomic lease abort fires strictly on real emergencies (`SB_ERR_EPROCESS`, invalid sensor, invalid state, or already in `BACKUP`).
  3. **Canonical Allowed-Prefix Normalization & POSIX Contract:** `sb_is_canonical_config_path` rejects `"/safe//"`; `sb_galois_canonicalize` normalizes matched prefix bytes to `pref_norm` (so `"/SAFE/notes.txt"` under `case_insensitive=true` emits `"/safe/notes.txt"`), preserves original filename case, and uses ASCII-only folding in both C99 and Python (closing Kelvin `\u212a`). `case_insensitive=false` is the required POSIX default; `case_insensitive=true` is strictly for case-insensitive filesystems (NTFS / APFS-CI).
  4. **First-Class Integer 1-Step Jump Margin (`Policy.d_jump_q`):** `0 <= d_jump_q <= d_max_q` (`0` = agile, `d_max_q` = 1-step jump-safe) is enforced directly in pure integer Q32.32 inside `sb_continuous_check` (`h_curr_q + u_q - d_jump_q >= 0`), proven in Lean Theorem 13 and Z3 Proof 3 — zero external float64 wrapper.
  5. **Expanded Fail-Safe Anchor, Tightened `sb_state_valid` & Python Type-Safety:** `sb_failsafe_backup` anchors to `ctx->h_meas_q` across `d_actual_q ∈ [-2^60, 2^60]` (zeroing `s->h_q` if `h_meas_q < 0` or `d_actual_q > 2^60`). `sb_state_valid` enforces `clean_streak < dwell_max`, `(mode != BACKUP || active_cnt == 0)`, and active slot `reserved_cost >= 1` + canonical `canon_path`. Python `simplex_barrier_pcc.py` enforces strict `_is_int` guards rejecting `bool`/`float` type-confusion and coerces valid wire-integer `prop.op` to `ActionOp(prop.op)` (closing bare-int `grant.op.name` crashes in v5.1; 24,000-call independent type-confusion torture probe returned `0` breaches and `0` exceptions).
- **18 / 18 Machine-Checked Pure-`Init` Lean 4.37.1 Theorems (`0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only)** in [`SimplexBarrierPCC.lean`](SimplexBarrierPCC.lean):
  - Directly composes actuator limits `[uMinQ, uMaxQ]`, first-class jump margin `dJumpQ`, sensor-anchored `hMeasQ`, Theorem 2 (`farkas_2d_polytope_sound`), and Theorem 3 (`q32_cbf_rational_soundness`) inside Theorem 13 (`coupled_real_plant_step_safe`).
  - Theorem 8 (`slot_lease_integrity`) proves cross-tool, exact path-swap, and cost-mismatch rejection plus 100% exact abort budget restoration.
  - Theorem 17 (`failsafe_backup_on_invalid_sensor_or_state`) proves fail-safe `.backup` + `uExecQ = p.uBackupQ` + atomic lease wipe on out-of-envelope sensors or invalid states (`hQ < 0`, `cleanStreak ≥ dwellMax`).
  - Theorem 18 (`malformed_proposal_no_backup_lockout`) proves that when `s.mode ≠ .backup` and `ctx.eProcessTrig = false`, NO untrusted proposal can drive the shield into `.backup` lockout.
  - *(Honest scope: Lean `validCanonPath` models segment-list containment, not C percent-decoding/alias tables; Theorem 16 proves the algebraic weight-conservation identity `(M + w) + (R - w) = M + R`, not measure-theoretic Ville's inequality in Lean.)*
- **7 / 7 Z3 SMT Formal Certificates (`verify_z3_certificates.py`, `1.74 s`):** Floor-CBF, 2D Farkas, actuator + `d_jump_q` + expanded failsafe `d_actual_q ∈ [-2^60, 2^60]` + `uint64_t` two-multiply split overflow freedom (`BitVec(128)` + `Ints`), offline $H^*=7$ schedule optimality, latency drift ($\tau \in \{2, 3\}$), 64-bit capability lattice non-escalation, and non-circular 3-step symbolic 2-slot TCB lease transition Proof 7 (including reversible reads and capability-narrowing lease wipe).
- **Pure ISO C99 Header (`simplex_barrier_pcc.h`):**
  - `0 malloc`, `0 floats`, `0 __int128`, `0` hot-path division instructions.
  - **0 warnings** on **Clang 23.1.7** & **GCC 16.2.1** (`-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined`).
  - **200,000-call C99 latency:** Typical **`p50 = 0.380 µs`, `p99 = 0.450 µs`, `p99.9 = 0.850 µs`**; Worst-case (156B, 3-layer `%`-encoded, 8-hop alias chain) **`p50 = 4.08 µs`, `p99 = 7.00 µs`, `p99.9 = 10.26 µs`**.
- **305,485+ Hardened v5 Clang `libFuzzer` + ASan/UBSan Executions** (`tests/fuzz_simplex.c`, asserting exact `/safe/` prefix, anti-starvation Theorem 18, fail-safe invariants, and full `sb_state_valid`): **0 crashes, 0 UBSan errors, 0 invariant violations**.
- **10,000 / 10,000 Bit-Exact C99 v5 ↔ Python v5 Differential Agreement (`0` mismatches)** covering both `case_insensitive ∈ {False, True}` and `d_jump_q ∈ {0, d_max_q}`.
- **100,000,000-Step Null $H_0$ Ville Audit (5 seeds × 10,000 trials × $T = 2000$):** Mean FPR **`0.00004`**, max **`0.00010 ≤ δ = 0.001`**; unannounced 3× shift delay median **`5.0` ticks** (`t0=20`) / **`8.0` ticks** (`t0=10,000`); scaled `log_cap` verified down to `δ = 1e-25`; fail-closed on `NaN`/`Inf`.
- **5-Seed Unclamped, Strictly Causal, Fair-Coverage (`h_init ∈ [0.20, 1.85]`) Closed-Loop Adversarial Pareto (`dwell_max = 3` equal; ZERO hidden `d_actual` clamp; ZERO external float64 wrapper):**

| Architecture | Exact Unsafe (/20k) | Flt / Als / Shf | Causal Delay Breaches | Benign (Commit / Staged / Blocked) | Benign Blocked (mean ± std) | Recovery (mean / p95) |
|---|---:|---:|---:|---:|---:|---:|
| `Float64_Tol1e6_Prefix` | 8,888 | 4,000 / 888 / 4,000 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Float64_Tol0_Prefix` | 4,888 | 0 / 888 / 4,000 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Q32_Static_Conservative` | **0** | 0 / 0 / 0 | **0** | 2,047 / 0 / 5,953 | 74.41 ± 1.10% | — |
| `Q32_Binary_Ville` | **0** | 0 / 0 / 0 | 2,531 | 4,000 / 0 / 4,000 | 50.00 ± 0.00% | 10.75 / 16.0 ticks |
| `SimplexBarrier_PCC_v5_Agile` (`d_jump_q = 0`) | **0** | 0 / 0 / 0 | 2,450 | 3,999 / 1,644 / 2,357 | **29.46 ± 0.56%** | 10.65 / 16.0 ticks |
| **`SimplexBarrier_PCC_v5_JumpMargin` (`d_jump_q = d_max_q`)** | **0** | **0 / 0 / 0** | **0** | **3,719 / 1,644 / 2,637** | **32.96 ± 0.33%** | **10.65 / 16.0 ticks** |

*Honest Pareto Disclosure:* Sampling benign `h_init` across `[0.20, 1.85]` exposes the true sub-margin cost of 1-step jump-safety: `SimplexBarrier_PCC_v5_JumpMargin` (using first-class integer `Policy.d_jump_q = d_max_q`) pays **`+3.50%`** higher benign blocking than `Agile` (`32.96%` vs `29.46%`) in exchange for eliminating all **`2,450 / 4,000`** 1-tick causal delay breaches — while still cutting benign hard-blocking by **`41.45` percentage points** (`>2.25×` lower) versus `Q32_Static_Conservative` (`74.41%`).

---

## Companion "Break the Shield" Public CTF Arena

Try to break the shield yourself via **[`RHexarn/SimplexBarrier-Challenge`](https://github.com/RHexarn/SimplexBarrier-Challenge)**, updated in lockstep to **v5** (OS-matched `case_insensitive = (os.name == "nt")`, exact lease path binding, non-starving `FLAG_5` with `300/300` interleaved Farkas-DoS + CBF-drain regressions, and fail-closed Python type-confusion hardening).

---

## Quick Reproduction (Cross-Platform, Zero Paid Dependencies)

```bash
# 1. Machine-check all 18 Lean 4.37.1 theorems (0 sorry, 0 warnings, standard axioms)
lean SimplexBarrierPCC.lean

# 2. Discharge all 7 Z3 SMT formal certificates
python verify_z3_certificates.py

# 3. Compile & run strict ISO C99 + ASan/UBSan tests on Clang & GCC
clang -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
      -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined \
      -I. tests/test_simplex_c99.c -lm -o /tmp/test_clang && /tmp/test_clang

gcc   -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
      -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined \
      -I. tests/test_simplex_c99.c -lm -o /tmp/test_gcc && /tmp/test_gcc

# 4. Run hardened v5 Clang libFuzzer + ASan/UBSan
clang -std=c99 -O1 -g -Wall -Wextra -Werror -Wpedantic \
      -fsanitize=fuzzer,address,undefined -I. tests/fuzz_simplex.c -o /tmp/fuzz_simplex
/tmp/fuzz_simplex -max_total_time=15 -print_final_stats=1

# 5. Run cross-platform C99 bench + 10k differential + 100M-step Ville H0 + unclamped 5-seed audit
python benchmark_adversarial.py
```

## License
MIT License — see [`LICENSE`](LICENSE). Full multi-round + cleanroom white-box audit trail and honest verification boundaries in [`HOSTILE_AUDIT_REPORT.md`](HOSTILE_AUDIT_REPORT.md).
