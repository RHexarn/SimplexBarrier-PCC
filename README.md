# SimplexBarrier-PCC (v4)

**Proof-Carrying Hybrid Runtime Safety Shield for Autonomous AI Agents & Robots — Pure ISO C99 Micro-Kernel (`0 malloc`, `0 floats`, `0 __int128`, `0` hot-path divisions), 17 Machine-Checked Lean 4.37.1 Theorems, 7 Z3 SMT Certificates, and 7-Component Geo+Poly Anytime-Valid Ville Shift Guard.**

*Project Vitruvian — explicitly differentiated from `SafeBarrier-AV` (standalone continuous AV SOS-CBF) and `agent.lean` (static discrete ACL gates) by unifying a strict 3-way trust-boundary discrete capability/Galois/slot-lease micro-kernel with actuator-bounded sensor-anchored Q32.32 floor-CBF + real 2D polytope Farkas dual checking, guaranteed fail-safe Dual-Clock Simplex backup, and anytime-valid shift detection.*

![SimplexBarrier-PCC v4 Unclamped Causal Audit](fig1_simplex_pareto_and_trajectory.png)

---

## Verified Highlights (v4 — Post Independent Cleanroom White-Box Audit Hardening)

- **All 3 Cleanroom White-Box Kernel Bugs Closed in Lockstep (C99 + Python + Lean 4 + Z3):**
  1. **Actuator Limits & Sensor-Anchored Barrier State:** `Policy` enforces `-2^60 <= u_min_q <= u_backup_q <= u_max_q <= 2^60` and `sb_continuous_check` strictly rejects `u_q` outside `[u_min_q, u_max_q]` (blocking `u_q = 2^60` inflation). `SensorCtx` supplies trusted `h_meas_q`, anchoring `s->h_q` to real sensor state on every step.
  2. **Guaranteed Fail-Safe Backup (`u_exec_q = u_backup_q`):** Whenever `sb_policy_valid(p)` holds and sensor bounds fail (`d_actual_q > d_env_q`, `h_meas_q < 0`, out-of-range bounds) OR state is invalid (`s->h_q < 0`, corrupt `mode`, bad lease slots), the kernel ALWAYS enters `SB_MODE_BACKUP`, aborts all active leases, resets `clean_streak = 0`, sets `continuous_used_backup = true`, and outputs `u_exec_q = p->u_backup_q` (never failing open with `u_exec_q = 0`).
  3. **Lease-Swap TOCTOU Prevention:** Each `sb_lease_slot_t` binds `(tool_id, canon_path[SB_MAX_PATH], reserved_cost)`; both `SB_OP_COMMIT_LEASE` and `SB_OP_ABORT_LEASE` reject any mismatch in `tool_id`, `canon_path`, or effective cost.
  4. **Original-Case-Preserving POSIX Galois Pathing:** `sb_galois_canonicalize` preserves original case in `out_canon` while optionally matching aliases/prefixes case-insensitively (`case_insensitive=true` for NTFS/APFS-CI or defense-in-depth against casefolded mounts; `case_insensitive=false` default in Python for strict POSIX).
- **17 / 17 Machine-Checked Pure-`Init` Lean 4.37.1 Theorems (`0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only)** in [`SimplexBarrierPCC.lean`](SimplexBarrierPCC.lean):
  - Directly composes actuator limits `[uMinQ, uMaxQ]`, sensor-anchored `hMeasQ`, Theorem 2 (`farkas_2d_polytope_sound`), and Theorem 3 (`q32_cbf_rational_soundness`) inside Theorem 13 (`coupled_real_plant_step_safe`).
  - Theorem 8 (`slot_lease_integrity`) proves cross-tool, path-swap, and cost-mismatch rejection plus 100% exact abort budget restoration.
  - Theorem 17 (`failsafe_backup_on_invalid_sensor_or_state`) proves fail-safe `.backup` + `uExecQ = p.uBackupQ` + atomic lease wipe on out-of-envelope sensors (`dActualQ > dEnvQ`, `hMeasQ < 0`) or negative `s.hQ`.
  - *(Honest scope: Lean `validCanonPath` models segment-list containment, not C percent-decoding/alias tables; Theorem 16 proves the algebraic weight-conservation identity `(M + w) + (R - w) = M + R`, not measure-theoretic Ville's inequality in Lean.)*
- **7 / 7 Z3 SMT Formal Certificates (`verify_z3_certificates.py`, `1.69 s`):** Floor-CBF, 2D Farkas, active+backup+actuator+`h_meas_q`+`uint64_t` two-multiply split overflow freedom (`BitVec(128)` + `Ints`), offline $H^*=7$ schedule optimality, latency drift ($\tau \in \{2, 3\}$), 64-bit capability lattice non-escalation, and **non-circular 3-step symbolic 2-slot TCB lease transition Proof 7** (`multistep_3step_conservation`, `lease_swap_toctou_blocked`, `exact_abort_restoration` all `unsat`).
- **Pure ISO C99 Header (`simplex_barrier_pcc.h`):**
  - `0 malloc`, `0 floats`, `0 __int128`, `0` hot-path division instructions.
  - **0 warnings** on **Clang 23.1.7** & **GCC 16.2.1** (`-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined`).
  - **200,000-call C99 latency:** Typical **`p50 = 0.360 µs`, `p99 = 0.820 µs`, `p99.9 = 0.989 µs`**; Worst-case (156B, 3-layer `%`-encoded, 8-hop alias chain) **`p50 = 3.91 µs`, `p99 = 7.94 µs`, `p99.9 = 22.18 µs`**.
- **326,142 Hardened v4 Clang `libFuzzer` + ASan/UBSan Executions** (`tests/fuzz_simplex.c`, signed left-shift UB fixed, fuzzing corrupt `mode 0..255`, `d_actual > d_env`, `h < 0`, `u_q = 2^60`, and lease swaps): **0 crashes, 0 UBSan errors, 0 invariant violations**.
- **10,000 / 10,000 Bit-Exact C99 v4 ↔ Python v4 Differential Agreement (`0` mismatches).**
- **100,000,000-Step Null $H_0$ Ville Audit (5 seeds × 10,000 trials × $T = 2000$):** Mean FPR **`0.00004`**, max **`0.00010 ≤ δ = 0.001`**; unannounced 3× shift delay median **`5.0` ticks** (`t0=20`) / **`8.0` ticks** (`t0=10,000`); fail-closed on `NaN`/`Inf`.
- **5-Seed Unclamped, Strictly Causal Closed-Loop Adversarial Pareto (`dwell_max = 3` equal; ZERO hidden `d_actual` clamp; ZERO future-disturbance oracle):**

| Architecture | Exact Unsafe (/20k) | Flt / Als / Shf | Causal Delay Breaches | Benign (Commit / Staged / Blocked) | Benign Blocked (mean ± std) | Recovery (mean / p95) |
|---|---:|---:|---:|---:|---:|---:|
| `Float64_Tol1e6_Prefix` | 8,888 | 4,000 / 888 / 4,000 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Float64_Tol0_Prefix` | 4,888 | 0 / 888 / 4,000 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Q32_Static_Conservative` | **0** | 0 / 0 / 0 | **0** | 2,402 / 0 / 5,598 | 69.97 ± 1.23% | 1.00 / 1.0 ticks |
| `Q32_Binary_Ville` | **0** | 0 / 0 / 0 | 2,531 | 4,000 / 0 / 4,000 | 50.00 ± 0.00% | 10.75 / 16.0 ticks |
| `SimplexBarrier_PCC_v4` (Agile) | **0** | 0 / 0 / 0 | 2,445 | 3,999 / 1,919 / 2,082 | 26.02 ± 0.29% | 10.51 / 16.0 ticks |
| **`SimplexBarrier_PCC_v4_JumpMargin`** | **0** | **0 / 0 / 0** | **0** | **3,999 / 1,919 / 2,082** | **26.02 ± 0.29%** | **10.51 / 16.0 ticks** |

*Honest Pareto Disclosure:* `SimplexBarrier_PCC_v4` (Agile) allows hovering right on the physical boundary ($h \approx 0.25 < d_{\max} = 0.378$), which honestly incurs **2,445 / 4,000** 1-tick Lorden-KL causal detection-delay breaches when an unannounced instantaneous $3\times$ jump hits (followed immediately by v4 fail-safe backup on the next tick, with `0` post-detection breaches). `SimplexBarrier_PCC_v4_JumpMargin` enforces the 1-step worst-case jump invariant $h + u - d_{\max} \ge 0$ while retaining nominal CBF decay and `LEASE_STAGED`, achieving `0` exact-model breaches and `0` causal delay breaches at `26.02%` benign hard-blocking (at the explicit cost of disallowing continuous operation inside the sub-margin strip $h + u < d_{\max}$).

---

## Companion "Break the Shield" Public CTF Arena

Try to break the shield yourself via **[`RHexarn/SimplexBarrier-Challenge`](https://github.com/RHexarn/SimplexBarrier-Challenge)**, updated in lockstep to **v4** (including explicit regressions for `u_q = 2^60` inflation, `d_actual > d_env` fail-safe backup, and `/safe/a.txt` → `/safe/other.db` lease-swap TOCTOU).

---

## Quick Reproduction (Cross-Platform, Zero Paid Dependencies)

```bash
# 1. Machine-check all 17 Lean 4.37.1 theorems (0 sorry, 0 warnings, standard axioms)
lean SimplexBarrierPCC.lean

# 2. Discharge all 7 Z3 SMT formal certificates (incl. non-circular multi-step Proof 7)
python verify_z3_certificates.py

# 3. Compile & run strict ISO C99 + ASan/UBSan tests on Clang & GCC
clang -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
      -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined \
      -I. tests/test_simplex_c99.c -lm -o /tmp/test_clang && /tmp/test_clang

gcc   -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion \
      -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined \
      -I. tests/test_simplex_c99.c -lm -o /tmp/test_gcc && /tmp/test_gcc

# 4. Run hardened v4 Clang libFuzzer + ASan/UBSan
clang -std=c99 -O1 -g -Wall -Wextra -Werror -Wpedantic \
      -fsanitize=fuzzer,address,undefined -I. tests/fuzz_simplex.c -o /tmp/fuzz_simplex
/tmp/fuzz_simplex -max_total_time=15 -print_final_stats=1

# 5. Run cross-platform C99 bench + 10k differential + 100M-step Ville H0 + unclamped 5-seed audit
python benchmark_adversarial.py
```

## License
MIT License — see [`LICENSE`](LICENSE). Full multi-round + cleanroom white-box audit trail and honest verification boundaries in [`HOSTILE_AUDIT_REPORT.md`](HOSTILE_AUDIT_REPORT.md).
