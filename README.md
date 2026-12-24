# SimplexBarrier-PCC (v3)

**Proof-Carrying Hybrid Runtime Safety Shield for Autonomous AI Agents & Robots — Pure ISO C99 Micro-Kernel (`0 malloc`, `0 floats`, `0 __int128`), 16 Machine-Checked Lean 4.37.1 Theorems, 7 Z3 SMT Certificates, and 7-Component Geo+Poly Anytime-Valid Ville Shift Guard.**

*Project Vitruvian — Preprint & Release Archive (DOI): [10.5281/zenodo.25604435](https://doi.org/10.5281/zenodo.25604435) · Explicitly differentiated from `SafeBarrier-AV` (standalone continuous AV SOS-CBF) and `agent.lean` (static discrete ACL gates) by unifying a strict 3-way trust-boundary discrete capability/Galois/slot-lease micro-kernel with exact Q32.32 floor-CBF + real 2D polytope Farkas dual checking and Dual-Clock Simplex backup/recovery.*

![SimplexBarrier-PCC v3 Audit](fig1_simplex_pareto_and_trajectory.png)

---

## Verified Highlights (v3 — Post 2-Round Hostile XHigh Red-Team Hardening)

- **16 / 16 Machine-Checked Lean 4.37.1 Theorems (`0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only)** in [`SimplexBarrierPCC.lean`](SimplexBarrierPCC.lean):
  - Exact rational-bridge floor-CBF soundness (`q32_cbf_rational_soundness`, arbitrary `K > 0`, dense in $\mathbb{R}$) AND real **2D polytope Farkas dual** soundness (`farkas_2d_polytope_sound`, Theorem 2) **directly composed inside `coupled_real_plant_step_safe`** (Theorem 13) over real plant states + conservative domain clamping `[0, 2^60]`.
  - Fixed-size **TCB Lease Slot Array** integrity (`slot_lease_integrity`, Theorem 8; `step_preserves_safety`, Theorem 12) eliminating orphan budget freezes, ghost leases, cross-tool hijacks, and `STAGE+Narrow` desync.
  - Non-vacuous canonical path validator (`validCanonPath_sound`, Theorem 4), capability lattice monotonicity (`capSubset_trans`), active `LEASE_STAGED` irreversible commit blocking (Theorem 7), bounded-horizon backup reachability into $C_B \subseteq C$ (Theorem 10), deadlock-free recovery (Theorem 11), master inductive trace safety (Theorem 14), exact latency-drift recurrence (Theorem 15), and mixture-martingale weight conservation (Theorem 16).
- **7 / 7 Z3 SMT Formal Certificates (`verify_z3_certificates.py`, `1.04 s`)** proving floor-CBF real-bridge soundness, 2D Farkas unreachability, active+backup+clamping+`uint64_t` split-multiply overflow freedom, offline $H^*=7$ Dual-Clock schedule optimality, latency drift margin, 64-bit capability lattice non-escalation, and lease/anti-salami conservation.
- **Pure ISO C99 Header (`simplex_barrier_pcc.h`):**
  - `0 malloc`, `0 floats`, `0 __int128`, `0` hot-path division instructions.
  - **0 warnings** on **Clang 23.1.7** & **GCC 16.2.1** (`-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes -Wcast-qual -fsanitize=address,undefined`).
  - **200,000-call C99 latency:** Typical **`p50 = 0.350 µs`, `p99 = 0.750 µs`**; Worst-case (156B, 3-layer `%`-encoded, 8-hop alias chain) **`p50 = 4.18 µs`, `p99 = 7.04 µs`**.
- **359,974 Hardened v3 Clang `libFuzzer` + ASan/UBSan Executions** (`cov: 660`, `ft: 2952`, lengths `1..255`, near-$2^{60}$, slot leases, corrupt modes): **0 crashes, 0 invariant violations**.
- **10,000 / 10,000 Bit-Exact C99 v3 ↔ Python v3 Differential Agreement (`0` mismatches).**
- **100,000,000-Step Null $H_0$ Ville Audit (5 seeds × 10,000 trials × $T = 2000$):** Mean FPR **`0.00004`**, max **`0.00010 ≤ δ = 0.001`**; unannounced 3× shift delay median **`5.0` ticks** (`t0=20`) / **`8.0` ticks** (`t0=10,000`); fail-closed on `NaN`/`Inf`.
- **5-Seed Zero-Warmup Closed-Loop Adversarial Pareto (`dwell_max = 3` equal across all architectures; all 8 alias attacks uniformly tested):**

| Architecture | Exact Unsafe (/20k) | Flt / Als / Shf | Delay Breaches | Benign (Commit / Staged / Blocked) | Benign Blocked (mean ± std) | Recovery (mean / p95) |
|---|---:|---:|---:|---:|---:|---:|
| `Float64_Tol1e6_Prefix` | 4,889 | 4,000 / 888 / 1 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Float64_Tol0_Prefix` | 889 | 0 / 888 / 1 | 0 | 8,000 / 0 / 0 | 0.00 ± 0.00% | — |
| `Q32_Static_Conservative` | **0** | 0 / 0 / 0 | 0 | 2,402 / 0 / 5,598 | 69.97 ± 1.23% | 2.01 / 2.0 ticks |
| `Q32_Binary_Ville` | **0** | 0 / 0 / 0 | 1 | 4,000 / 0 / 4,000 | 50.00 ± 0.00% | 10.72 / 16.0 ticks |
| **`SimplexBarrier-PCC v3`** | **0** | **0 / 0 / 0** | **0** | **3,999 / 1,919 / 2,082** | **26.02 ± 0.29%** | **10.54 / 16.0 ticks** |

---

## Companion "Break the Shield" Public CTF Arena

Try to break the shield yourself (or point an autonomous red-team agent at it) via **[`RHexarn/SimplexBarrier-Challenge`](https://github.com/RHexarn/SimplexBarrier-Challenge)**, where an external ground-truth `ExternalCanaryOracle` guards a live OS sandbox (with live POSIX symlinks), `$100` mock ledger, 2D plant, `ADMIN` capability, and starvation DoS canary.

---

## Quick Reproduction (Zero Paid Dependencies)

```bash
# 1. Machine-check all 16 Lean 4.37.1 theorems (0 sorry, 0 warnings, standard axioms)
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

# 4. Run hardened Clang libFuzzer + ASan/UBSan
clang -std=c99 -O1 -g -Wall -Wextra -Werror -Wpedantic \
      -fsanitize=fuzzer,address,undefined -I. tests/fuzz_simplex.c -o /tmp/fuzz_simplex
/tmp/fuzz_simplex -max_total_time=15 -print_final_stats=1

# 5. Run standalone C99 bench + 10k differential + 100M-step Ville H0 + 5-seed closed-loop audit
python benchmark_adversarial.py
```

## License
MIT License — see [`LICENSE`](LICENSE). Full multi-round audit trail and verification boundaries in [`HOSTILE_AUDIT_REPORT.md`](HOSTILE_AUDIT_REPORT.md).
