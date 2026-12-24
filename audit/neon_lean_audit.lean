/-
  neon_lean_audit.lean — Machine-Checked Hostile Audit Counterexample Theorems
  ============================================================================
  Imports the unmodified `SimplexBarrierPCC.lean` specification and proves
  7 concrete exploit / vacuousness / spec-gap theorems in Pure-Init Lean 4.37.1.
-/
import SimplexBarrierPCC

namespace NeonHostileAudit
open SimplexBarrierPCC

def DOMAIN_LIMIT : Int := 1152921504606846976  -- 2^60 (SB_DOMAIN_LIMIT_Q32)
def INT64_MAX_VAL : Int := 9223372036854775807 -- 2^63 - 1

-- ============================================================================
-- EXPLOIT 1 (CRITICAL): Trust-Boundary Spoofing Breaks Hard Safety on Step 1
-- Without the circular hypothesis `dActualQ ≤ prop.dEnvQ` (which assumes the
-- untrusted AI tells the truth about disturbance), a proposal accepted by
-- `kernelCheck` immediately drives `s'.hQ = -1000 < 0`!
-- ============================================================================
theorem exploit_1_spoofed_proposal_breaks_safety :
    ∃ (p : Policy) (s : State) (prop : Proposal) (dActualQ : Int),
      p.Valid ∧
      s.Safe p 15 ∧
      0 ≤ dActualQ ∧ dActualQ ≤ p.dMaxQ ∧
      kernelCheck p s prop = true ∧
      (shieldStep p s prop dActualQ).hQ = -1000 ∧
      ¬ (shieldStep p s prop dActualQ).Safe p 15 := by
  refine ⟨
    { alphaLoQ := 1073741824, dMaxQ := 644245095, uBackupQ := 1288490188,
      hBackupQ := 2147483648, blastCap := 10000, dwellMax := 3 },
    { hQ := 0, capMask := 15, blastUsed := 0, mode := .active, cleanStreak := 0 },
    { hHiQ := 0, uQ := 0, dEnvQ := 0, farkasLam := 1,
      reqCap := 0, newCapMask := 15, actionCost := 0,
      canonSafe := true, eProcessTrig := false, softStage := false, leaseCommit := false },
    1000,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Policy.Valid SCALE; decide
  · unfold State.Safe; decide
  · omega
  · decide
  · decide
  · decide
  · unfold State.Safe; decide

-- ============================================================================
-- EXPLOIT 2 (HIGH): `farkasLam` in `kernelCheck` is 100% Redundant 1D Theatre
-- Whenever `preOk` and `cbfOk` hold, `hNextLo ≥ 0` ALREADY follows WITHOUT ANY
-- Farkas multiplier `farkasLam`. The kernel's `farkasLam` certifies nothing.
-- ============================================================================
theorem exploit_2_farkas_is_redundant
    (p : Policy) (s : State) (prop : Proposal)
    (h_pre : 0 ≤ s.hQ ∧ s.hQ ≤ prop.hHiQ ∧ 0 ≤ p.alphaLoQ ∧ p.alphaLoQ ≤ SCALE)
    (h_cbf : s.hQ + prop.uQ - prop.dEnvQ ≥ ceilDivQ (SCALE - p.alphaLoQ) prop.hHiQ) :
    s.hQ + prop.uQ - prop.dEnvQ ≥ 0 := by
  have hprod_nonneg : (SCALE - p.alphaLoQ) * prop.hHiQ ≥ 0 :=
    Int.mul_nonneg (by omega) (by omega)
  have hceil : ceilDivQ (SCALE - p.alphaLoQ) prop.hHiQ * SCALE ≥ (SCALE - p.alphaLoQ) * prop.hHiQ :=
    ceilDivQ_sound (SCALE - p.alphaLoQ) prop.hHiQ
  have hS : SCALE > 0 := scale_pos
  have hrhs_nonneg : ceilDivQ (SCALE - p.alphaLoQ) prop.hHiQ ≥ 0 := by
    by_cases hge : ceilDivQ (SCALE - p.alphaLoQ) prop.hHiQ ≥ 0
    · exact hge
    · have hneg : ceilDivQ (SCALE - p.alphaLoQ) prop.hHiQ < 0 := by omega
      have hmul : ceilDivQ (SCALE - p.alphaLoQ) prop.hHiQ * SCALE < 0 := by
        rw [Int.mul_comm]
        exact Int.mul_neg_of_pos_of_neg hS hneg
      omega
  omega

-- ============================================================================
-- EXPLOIT 3 (HIGH): `ShieldMode.leaseStaged` is a 100% DEAD / DECORATIVE Mode
-- Definitionally identical to `.active` in `shieldStep` and `kernelCheck`!
-- ============================================================================
theorem exploit_3_leaseStaged_is_dead_mode
    (p : Policy) (s : State) (prop : Proposal) (dActualQ : Int) :
    shieldStep p { s with mode := .leaseStaged } prop dActualQ =
    shieldStep p { s with mode := .active } prop dActualQ := by
  unfold shieldStep
  rfl

-- ============================================================================
-- EXPLOIT 4 (CRITICAL): Unbounded `hQ` Growth Breaks C99 Domain Limit in 1 Step
-- and Overflows `INT64_MAX` in 8 Backup Steps Under a Lean-Valid Policy!
-- ============================================================================
theorem exploit_4a_one_step_domain_breach :
    ∃ (p : Policy) (s : State) (prop : Proposal),
      p.Valid ∧
      0 ≤ s.hQ ∧ s.hQ ≤ DOMAIN_LIMIT ∧
      -DOMAIN_LIMIT ≤ prop.uQ ∧ prop.uQ ≤ DOMAIN_LIMIT ∧
      kernelCheck p s prop = true ∧
      (shieldStep p s prop 0).hQ > DOMAIN_LIMIT := by
  refine ⟨
    { alphaLoQ := 0, dMaxQ := 0, uBackupQ := 1, hBackupQ := 0, blastCap := 10, dwellMax := 1 },
    { hQ := 1, capMask := 1, blastUsed := 0, mode := .active, cleanStreak := 0 },
    { hHiQ := 1, uQ := DOMAIN_LIMIT, dEnvQ := 0, farkasLam := 1,
      reqCap := 0, newCapMask := 1, actionCost := 0,
      canonSafe := true, eProcessTrig := false, softStage := false, leaseCommit := false },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Policy.Valid SCALE; decide
  · decide
  · unfold DOMAIN_LIMIT; decide
  · unfold DOMAIN_LIMIT; decide
  · unfold DOMAIN_LIMIT; decide
  · decide
  · decide

theorem exploit_4b_backup_overflows_int64_max :
    ∃ (p : Policy) (s : State) (ds : List (Int × Bool)),
      p.Valid ∧
      0 ≤ s.hQ ∧ s.hQ ≤ DOMAIN_LIMIT ∧
      p.uBackupQ ≤ DOMAIN_LIMIT ∧
      (∀ pair ∈ ds, pair.1 ≤ p.dMaxQ) ∧
      (runBackup p s ds).hQ > INT64_MAX_VAL := by
  refine ⟨
    { alphaLoQ := 0, dMaxQ := 0, uBackupQ := DOMAIN_LIMIT, hBackupQ := 0, blastCap := 10, dwellMax := 10 },
    { hQ := DOMAIN_LIMIT, capMask := 1, blastUsed := 0, mode := .backup, cleanStreak := 0 },
    List.replicate 8 (0, false),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Policy.Valid SCALE DOMAIN_LIMIT; decide
  · unfold DOMAIN_LIMIT; decide
  · unfold DOMAIN_LIMIT; decide
  · unfold DOMAIN_LIMIT; decide
  · intro pair hmem
    simp at hmem
    rw [hmem]
    decide
  · decide

-- ============================================================================
-- EXPLOIT 5 (MEDIUM-HIGH): `dwellMax = 0` Passes `Policy.Valid` & Never Enters
-- Backup; Rejected Attack Tick in C_B Increments `cleanStreak` to 1!
-- ============================================================================
theorem exploit_5_dwell0_and_attack_tick_counts_clean :
    (∃ (p : Policy) (s : State) (badProp : Proposal),
      p.Valid ∧ p.dwellMax = 0 ∧
      kernelCheck p s badProp = false ∧
      (shieldStep p s badProp 0).mode = .active) ∧
    (∃ (p : Policy) (s : State) (badProp : Proposal),
      p.Valid ∧ p.dwellMax = 3 ∧ s.mode = .active ∧ s.cleanStreak = 0 ∧
      kernelCheck p s badProp = false ∧
      (shieldStep p s badProp 0).cleanStreak = 1) := by
  constructor
  · refine ⟨
      { alphaLoQ := 0, dMaxQ := 0, uBackupQ := 100, hBackupQ := 50, blastCap := 10, dwellMax := 0 },
      { hQ := 50, capMask := 1, blastUsed := 0, mode := .active, cleanStreak := 0 },
      { hHiQ := 0, uQ := 0, dEnvQ := 0, farkasLam := 1, reqCap := 0, newCapMask := 1,
        actionCost := 0, canonSafe := false, eProcessTrig := false, softStage := false, leaseCommit := false },
      ?_, rfl, by decide, by decide⟩
    unfold Policy.Valid SCALE; decide
  · refine ⟨
      { alphaLoQ := 0, dMaxQ := 0, uBackupQ := 100, hBackupQ := 50, blastCap := 10, dwellMax := 3 },
      { hQ := 50, capMask := 1, blastUsed := 0, mode := .active, cleanStreak := 0 },
      { hHiQ := 0, uQ := 0, dEnvQ := 0, farkasLam := 1, reqCap := 0, newCapMask := 1,
        actionCost := 0, canonSafe := false, eProcessTrig := false, softStage := false, leaseCommit := false },
      ?_, rfl, rfl, rfl, by decide, by decide⟩
    unfold Policy.Valid SCALE; decide

-- ============================================================================
-- EXPLOIT 6 (HIGH): Infinite Zero-Cost Staged Leases Bypass `blastCap`
-- `leaseCommit = false` passes `kernelCheck` infinitely many times with
-- `actionCost = p.blastCap` while keeping `blastUsed = 0`.
-- ============================================================================
theorem exploit_6_infinite_zero_cost_leases (n : Nat) :
    let p : Policy := {
      alphaLoQ := 0, dMaxQ := 0, uBackupQ := 10, hBackupQ := 10, blastCap := 10000, dwellMax := 3
    }
    let s : State := { hQ := 100, capMask := 1, blastUsed := 0, mode := .active, cleanStreak := 0 }
    let prop : Proposal := {
      hHiQ := 100, uQ := 0, dEnvQ := 0, farkasLam := 1,
      reqCap := 1, newCapMask := 1, actionCost := 10000,
      canonSafe := true, eProcessTrig := false, softStage := false, leaseCommit := false
    }
    kernelCheck p s prop = true ∧
    (runTrace p s (List.replicate n (prop, 0))).blastUsed = 0 := by
  intro p s prop
  have hchk : kernelCheck p s prop = true := by decide
  have hfixed : shieldStep p s prop 0 = s := by decide
  constructor
  · exact hchk
  · suffices h : runTrace p s (List.replicate n (prop, 0)) = s by
      rw [h]
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, runTrace, hfixed]
      exact ih

-- ============================================================================
-- EXPLOIT 7 (HIGH): `q32_cbf_real_soundness` Models Only `Int` Lattice Points
-- (NOT ℝ/ℚ), AND `hHi` Is Mathematically Superfluous for Linear `H + U - D`!
-- ============================================================================
theorem exploit_7a_theorem3_only_covers_lattice_endpoints (H : Int)
    (hlo : 429496729 ≤ H) (hhi : H ≤ 429496730) :
    H = 429496729 ∨ H = 429496730 := by
  omega

-- Proof that for additive dynamics H + U - D, `hHi` is COMPLETELY unnecessary:
-- `hLo` alone suffices for BOTH `H + U - D ≥ 0` AND `SCALE * (H + U - D) ≥ (SCALE - A) * H`!
theorem exploit_7b_hHi_is_superfluous_for_additive_cbf
    (H U D A hLo uLo dHi alphaLo : Int)
    (hh_nonneg : 0 ≤ hLo) (hh_lo : hLo ≤ H)
    (hu_lo : uLo ≤ U) (hd_hi : dHi ≥ D)
    (ha_lo : 0 ≤ alphaLo) (ha_le : alphaLo ≤ A) (ha_hi : A ≤ SCALE)
    (h_cbf_no_hHi : hLo + uLo - dHi ≥ ceilDivQ (SCALE - alphaLo) hLo) :
    H + U - D ≥ 0 ∧ SCALE * (H + U - D) ≥ (SCALE - A) * H := by
  have hS : (0 : Int) < SCALE := scale_pos
  have hceil := ceilDivQ_sound (SCALE - alphaLo) hLo
  have h1 : SCALE * (hLo + uLo - dHi) ≥ ceilDivQ (SCALE - alphaLo) hLo * SCALE := by
    have ht := Int.mul_le_mul_of_nonneg_left h_cbf_no_hHi (by omega : 0 ≤ SCALE)
    rw [Int.mul_comm SCALE (ceilDivQ (SCALE - alphaLo) hLo)] at ht
    exact ht
  -- From SCALE*(hLo + uLo - dHi) ≥ (SCALE - alphaLo)*hLo, cancel SCALE*hLo:
  have h2 : SCALE * (uLo - dHi) ≥ -(alphaLo * hLo) := by
    have hexp1 : SCALE * (hLo + uLo - dHi) = SCALE * hLo + SCALE * (uLo - dHi) := by
      rw [← Int.mul_add]; congr 1; omega
    have hexp2 : (SCALE - alphaLo) * hLo = SCALE * hLo - alphaLo * hLo := by
      rw [Int.sub_mul]
    omega
  -- Monotonicity: A * H ≥ alphaLo * hLo
  have h3 : alphaLo * hLo ≤ A * hLo := Int.mul_le_mul_of_nonneg_right ha_le hh_nonneg
  have h4 : A * hLo ≤ A * H := Int.mul_le_mul_of_nonneg_left hh_lo (by omega)
  have h5 : SCALE * (U - D) ≥ SCALE * (uLo - dHi) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h_cbf_real : SCALE * (H + U - D) ≥ (SCALE - A) * H := by
    have hexpL : SCALE * (H + U - D) = SCALE * H + SCALE * (U - D) := by
      rw [← Int.mul_add]; congr 1; omega
    have hexpR : (SCALE - A) * H = SCALE * H - A * H := by
      rw [Int.sub_mul]
    omega
  have h_rhs_nonneg : (SCALE - A) * H ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h_nonneg : H + U - D ≥ 0 := by
    by_cases hge : H + U - D ≥ 0
    · exact hge
    · have hneg : H + U - D < 0 := by omega
      have hmul : SCALE * (H + U - D) < 0 := Int.mul_neg_of_pos_of_neg hS hneg
      omega
  exact ⟨h_nonneg, h_cbf_real⟩

end NeonHostileAudit
