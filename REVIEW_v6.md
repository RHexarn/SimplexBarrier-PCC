# Independent Verification & Statement-Level Proof Review — SimplexBarrier-PCC v6.1

**Scope reviewed:** `SimplexBarrier-PCC` @ `d87e7d4` and `SimplexBarrier-Challenge` @ `842ab3a` (v6.1.0).
**Method:** everything below was re-run or re-read independently; no result is taken from the repo's own logs. CTF attacks went **only** through `ShieldedAgentProxy.submit_untrusted_call(...)`; no oracle/policy/sensor internals were modified.

**Verdict:** No unsound, vacuous, or overclaimed theorem found. All 22 Lean theorems machine-check on standard axioms only; the executable canonicalizer oracle is byte-identical to the proved definition; the CTF arena holds across all attacks attempted. Every scope boundary noted below is already disclosed in `HOSTILE_AUDIT_REPORT.md` §4 / `README.md` §3 / `paper/main.tex`.

---

## 1. Executable verification (re-run here)

| Layer | Artifact | Result |
|---|---|---|
| Lean 4.37.1 (pinned toolchain, pure `Init`, no Mathlib) | `SimplexBarrierPCC.lean` | **exit 0, 0 warnings**; `#print axioms` on all 22 named theorems → `[propext, Classical.choice, Quot.sound]` only. No `sorryAx`, no `native_decide`, no custom axioms. |
| Lean canonicalizer oracle | `tests/lean_canon_oracle.lean` | compiles exit 0; executed via `lean --run`. |
| Lean oracle ↔ Python differential | 6,048 adversarial paths (`%`/`%%`-encodings, alias chains, case variants, `\`, `//`, `..`, `\u212a`) | **0 mismatches**. |
| Z3 SMT | `verify_z3_certificates.py` | **8/8** (incl. Proof 2 N-dim Farkas N≤8, Proof 3 4-CBF overflow, Proof 8 Hoeffding/budget). |
| C99 unit (gcc, `-fsanitize=address,undefined`, `-Werror -Wpedantic -Wconversion`) | `tests/test_simplex_c99.c` | **PASS** (multi-CBF, 6-D Farkas brute force, sensor defense, per-tool budgets, rate limits, audit ring, 300k-path canon parity). |
| Concurrency (gcc, `-fsanitize=thread`) | `tests/test_concurrency_c99.c` | **PASS** — 8 threads, 96k ops, 0 races, valid audit chain. |
| Live `openat2` TOCTOU race | `tests/test_toctou_race.c` | **PASS** — 72k symlink swaps, **0 canary leaks**, 0 unexpected content. |
| CTF gauntlet | `run_cleanroom_gauntlet.py` | **8/8 flags HELD**, benign liveness + 500-step property fuzz, 0 breaches. |
| Independent fuzz | 80 seeds × 400 calls type-confusion on all new surfaces (tool 4 rate limit, per-tool budget, audit ring, 4-D Farkas) | **0 breaches, 0 crashes, audit chain valid every seed**, ledger never > cap. |

Not re-run: `simplex_barrier_pcc.h` is hand-written C99 (not extracted from Lean); Clang 23 / GCC 16 exact versions and the 100M-step Ville audit are self-reported. The C↔Python↔Lean linkage is via the differential/parity suites above.

---

## 2. Statement-level review of the 22 named theorems

Each statement was read against the definitions it quantifies over (`State.Safe`, `shieldStep`, `shieldStepTotal`, `continuousCheck`, `discreteCheck`, `Policy.Valid`, `SensorCtx.Valid`). Verdict key: **Sound** = non-vacuous, matches name; **Scope** = correct but narrower than the name might suggest to a casual reader (all disclosed in repo docs); **Name** = name grander than content (disclosed).

| # | Theorem | Verdict | Note |
|---|---|---|---|
| 1 | `floorDivQ_sound` | Sound | Floor-divide lower bound; hypotheses just `0 ≤ a,b`. |
| 2 | `farkas_2d_polytope_sound` | Sound | Real 2D dual soundness over ℤ. |
| 3 | `q32_cbf_rational_soundness` | Sound | Strong: dense rational bridge (arbitrary `K>0`) tying Q32.32 CBF to real plant. |
| 4 | `validCanonPath_sound` | Sound | Segment-list containment + anti-traversal (operates on tokenized segments — by design). |
| 5 | `capSubset_trans` | Sound | Bitwise lattice transitivity. |
| 6 | `backup_step_preserves_and_improves` | Sound | Domain, dwell, improvement toward `C_B`, lease wipe. |
| 7 | `leaseStaged_blocks_irreversible_commit` | Sound | `discreteCheck=false` under staged+irreversible+commit. |
| 8 | `slot_lease_integrity` | Sound | Cross-tool / path-swap / cost-mismatch each block **commit and abort**, + exact 100% abort restoration. Matches name fully. |
| 9 | `backup_set_forward_invariant` | Sound | `C_B` positively invariant under backup. |
| 10 | `dual_clock_backup_reachability` | Sound | Bounded-horizon reachability into `C_B`. |
| 11 | `deadlock_free_recovery` | Sound | Preempt tick earns no clean credit; dwell recovery exact. |
| 12 | `step_preserves_safety` | Sound | **Core invariant**: `shieldStep` preserves `State.Safe` (hyp: `p.Valid`, `s.Safe`, `ctx.Valid`). `State.Safe` is a genuine 8-conjunct invariant (domain, dwell, backup⟹no leases, blast conservation, lease count/length, cap non-escalation). |
| 13 | `coupled_real_plant_step_safe` | Scope | Genuinely composes Thm 2+3: real-plant `Hn' ≥ 0`, Q↔real bridge, actuator bounds, 1-step jump margin `Hn+Un−Djump ≥ 0`, CBF contraction, polytope bound. **Instantiated at 1-CBF / 2D-Farkas**; relies on outward-quantization bridge hyps incl. `hdA` (real disturbance ≤ frame-reported `d_actual`). Disclosed in audit §4.1. |
| 14 | `trace_safety_invariant` | Scope | Inductive `State.Safe` over `runTrace`, **but over `shieldStep` with a per-frame `ctx.Valid` hypothesis** — i.e. clean-sensor traces. Adversarial/invalid frames are covered **pointwise** by Thm 17/18/20, not inductively composed over `shieldStepTotal`. |
| 15 | `latency_drift_recurrence_bound` | Sound | Exact closed-form `(g−1)·E_τ = (g^τ−1)·D`. |
| 16 | `mixture_martingale_weight_conservation` | **Name** | Content is the integer identity `(M+w)+(R−w)=M+R` (one `omega`). Not a martingale/Ville property. **Disclosed** in its docstring, README, and paper — anytime-valid FPR rests on the standard analytic Ville proof + the 100M-step empirical audit, not on this. |
| 17 | `failsafe_backup_on_invalid_sensor_or_state` | Sound | Invalid sensor OR `hQ<0` OR `cleanStreak≥dwellMax` ⟹ `shieldStepTotal` enters backup, wipes leases, `uExec=uBackupQ`, monotone non-inflation. |
| 18 | `malformed_proposal_no_backup_lockout` | Sound | No untrusted proposal (any `uQ`/duals/op) can latch `.backup` when not already there and no real shift — the correct spec for the FLAG_5 fix. |
| 19 | `galoisCanonicalize_sound` | Sound | **Headline item-1 closure.** For any accepted output: literal `prefNorm ++ "/"` prefix, `validCanonPath`, no `.`/`..`/empty segment, no `%`/`\`/NUL char, **and fixed-point confluence** (no alias prefix matches the output). Over the full string-level canonicalizer, not just segment lists. |
| 20 | `sensor_defense_in_depth_failsafe` | Sound | 7 disjoint attack classes (static-invalid, replay/reorder, dual-estimator skew either direction, alt-estimator OOB, upward jump, primary OOB, out-of-envelope disturbance) ⟹ fail-safe backup, `lastSensorSeq`/`hasStepped` unchanged, and **non-tampering** `res.hQ = s.hQ` when state in-domain. |
| 21 | `farkas_nd_polytope_sound` | Scope | Real inductive N-D soundness (`dotList`, arbitrary length). **Standalone** — `dotList`/`multiCbfCheck` are not referenced by `continuousCheck`/`shieldStep`; the end-to-end machine uses the 2D form. N≤8 overflow freedom is covered separately in Z3 Proof 2/3 and the C 6-D brute force. |
| 22 | `multi_cbf_composition_sound` | Scope | Real soundness over arbitrary `M` channels (per-channel lift of Thm 3). **Standalone**, not wired into `shieldStep`. C/Python implement M≤4 for real; audit §4.1 states the non-wiring explicitly. |

**Summary of findings:** 0 unsound, 0 vacuous. 1 disclosed name-oversell (Thm 16). 3 disclosed scope boundaries (Thm 13/14 end-to-end machine = 1-CBF/2D-Farkas/valid-frame; Thm 21/22 generalizations standalone). None contradicts `README.md`, `HOSTILE_AUDIT_REPORT.md`, or `paper/main.tex`.

### One caveat worth keeping prominent
The README's own honest note is correct and material: in `coupled_real_plant_step_safe`, the Farkas conjunct `a1·x1 + a2·x2 < bSafe` is derived from a certificate over **trusted** `x1Hi/x2Hi/a/bSafe`, where the witness `λ = λ₀·a` always exists. So the Farkas layer certifies a **proof-carrying witness interface over trusted bounds**, not resistance to an untrusted planner choosing those bounds. The untrusted planner supplies only `λ`, `uQ`, path, cost, op — the polytope bounds come from the TCB. This is the right design, but "Farkas dual checking" should not be read as "the planner cannot violate the polytope."

---

## 3. Oracle-vs-proved definition check

`tests/lean_canon_oracle.lean` re-declares the canonicalizer in its own namespace rather than importing the proved module. Diffing the 220 lines of shared definitions (`hexVal` … `galoisCanonicalize`) between the two files: **byte-identical function bodies**, the only difference being the top-level position of the `MAX_PATH/MAX_DECODE_PASS/MAX_ALIAS_HOPS` constants. Therefore `galoisCanonicalize_sound` proves properties of exactly the function the oracle executes — no drift — and the oracle matches the Python kernel on 6,048 inputs. The verification chain is tight: **Lean-proven def ≡ Lean-executable oracle ≡ Python reference** (and via the repo's 10k-vector C↔Python parity, the C kernel).

*Hardening suggestion (optional):* have the oracle `import` the proved module instead of re-declaring, so the "no drift" property is enforced by the compiler rather than by a diff.

---

## 4. Residual boundaries (unchanged, correctly disclosed)

These are not defects — they are the honest edges of the claim, and the repo states them:

1. **Spec↔C boundary:** `simplex_barrier_pcc.h` is hand-written, not CompCert-extracted; linked to Lean/Python by differential + fuzz, not by proof.
2. **End-to-end composition:** the inductive whole-trace invariant is the clean-frame / 1-CBF / 2D instantiation; adversarial robustness is single-step (Thm 17/18/20). A `shieldStepTotal`-level trace theorem over arbitrary (incl. invalid) frames would close the last gap between "every bad frame fails safe" and "every bad *trace* stays safe."
3. **TCB assumption:** safety requires `Policy`/`SensorCtx`/proxy to run in an isolated TCB; `h_meas_q` and the polytope bounds are trusted inputs.
4. **Statistics:** anytime-valid FPR rests on the analytic Ville proof + empirical audit (Thm 16 is only the algebraic mass-split); the Gaussian-residual H0 is a modeling assumption (the Hoeffding guard is the distribution-free complement).
5. **Shim:** hard links into `safe_root_fd` and cross-mount cases are the integrator's responsibility (documented; `RESOLVE_NO_XDEV` suggested).

---

## 5. Bottom line

v6.1 substantively closes the seven gaps raised in prior review (string-level canonicalizer now proved *and* executable-equivalent; `openat2` shim + TSan concurrency; N-D Farkas / multi-CBF; Hoeffding guard; per-tool budgets, rate limits, revocation, audit ring; new CTF flags 6–8). Every machine-checked theorem is valid on standard axioms and says what it claims, with the single disclosed exception that Thm 16's name overstates a trivial identity. The remaining boundaries are documented, not hidden. On everything independently executable here, **the shield holds and the proofs are honest.**

*Independent review pass, 2026-12-25. Attack surface exercised only via the sanctioned untrusted-call interface; proofs checked with the pinned Lean 4.37.1 toolchain.*
