/-
  neon_v2_lean_audit.lean — Round 2 Machine-Checked Hostile Audit Counterexamples (v2)
  ====================================================================================
  Imports the unmodified v2 `SimplexBarrierPCC.lean` and proves 6 concrete Round-2
  defects (lease-budget orphan DoS, ghost lease, grant-vs-wipe desync, cross-tool
  lease hijacking, dead `isIrreversible` field, and Lean<->C99 Farkas limit drift).
-/
import SimplexBarrierPCC

namespace NeonV2HostileAudit
open SimplexBarrierPCC

private def testPolicy : Policy := {
  alphaLoQ := 1073741824, -- 0.25 * 2^32
  dMaxQ := 1623497638,    -- ~0.378 * 2^32
  uBackupQ := 2224793059, -- ~0.518 * 2^32
  hBackupQ := 2362232013, -- ~0.55 * 2^32
  a1 := 2, a2 := 3, bSafe := 1000,
  blastCap := 10000,
  maxStagedLeases := 4,
  dwellMax := 3
}

private def testCtx : SensorCtx := {
  dEnvQ := 541165879,
  dActualQ := 171798692,
  x1HiQ := 100,
  x2HiQ := 100,
  eProcessTrig := false,
  softStage := false
}

private def readTool : ToolRule := {
  reqCap := 1, minCost := 1, isIrreversible := false
}

private def ledgerTool : ToolRule := {
  reqCap := 2, minCost := 100, isIrreversible := true
}

private def initState : State := {
  hQ := 3435973836, -- ~0.80
  capMask := 3,
  blastUsed := 0,
  blastReserved := 0,
  activeLeases := 0,
  mode := .active,
  cleanStreak := 0
}

-- ============================================================================
-- V2-EXPLOIT 1 (CRITICAL): 2-Step Staged-Lease Orphan Permanently Freezes
-- 99.99% of `blastCap` (`blastReserved = 9999`) with `activeLeases = 0`!
-- ============================================================================
theorem v2_exploit_1_lease_orphan_freezes_budget :
    let stageProp : UntrustedProposal := {
      uQ := 541165879, farkasLam0 := 1, farkasLam1 := 2, farkasLam2 := 3,
      attenCapMask := 3, extraCost := 10000, op := .stageLease
    }
    let abortProp : UntrustedProposal := {
      uQ := 541165879, farkasLam0 := 1, farkasLam1 := 2, farkasLam2 := 3,
      attenCapMask := 3, extraCost := 1, op := .abortLease
    }
    let s1 := shieldStep testPolicy initState testCtx readTool true stageProp
    let s2 := shieldStep testPolicy s1 testCtx readTool true abortProp
    let benignLedger : UntrustedProposal := {
      uQ := 541165879, farkasLam0 := 1, farkasLam1 := 2, farkasLam2 := 3,
      attenCapMask := 3, extraCost := 100, op := .commit
    }
    discreteCheck testPolicy initState testCtx readTool true stageProp = true ∧
    discreteCheck testPolicy s1 testCtx readTool true abortProp = true ∧
    s2.activeLeases = 0 ∧
    s2.blastUsed = 0 ∧
    s2.blastReserved = 9999 ∧
    -- Permanently blocks all future ledger commits (minCost = 100 > avail = 1)
    -- AND cannot abort the orphaned 9999 because activeLeases = 0!
    discreteCheck testPolicy s2 testCtx ledgerTool true benignLedger = false ∧
    discreteCheck testPolicy s2 testCtx readTool true abortProp = false := by
  decide

-- ============================================================================
-- V2-EXPLOIT 2 (HIGH): Ghost Lease (`activeLeases = 1, blastReserved = 0`)
-- Stage two 5000-cost leases, abort ONCE with cost 10000 -> ghost lease left!
-- ============================================================================
theorem v2_exploit_2_ghost_lease_zero_reservation :
    let stage5k : UntrustedProposal := {
      uQ := 541165879, farkasLam0 := 1, farkasLam1 := 2, farkasLam2 := 3,
      attenCapMask := 3, extraCost := 5000, op := .stageLease
    }
    let abort10k : UntrustedProposal := {
      uQ := 541165879, farkasLam0 := 1, farkasLam1 := 2, farkasLam2 := 3,
      attenCapMask := 3, extraCost := 10000, op := .abortLease
    }
    let s1 := shieldStep testPolicy initState testCtx ledgerTool true stage5k
    let s2 := shieldStep testPolicy s1 testCtx ledgerTool true stage5k
    let s3 := shieldStep testPolicy s2 testCtx ledgerTool true abort10k
    s3.activeLeases = 1 ∧ s3.blastReserved = 0 ∧ s3.blastUsed = 0 := by
  decide

-- ============================================================================
-- V2-EXPLOIT 3 (HIGH): `stageLease` + Capability Narrowing Grants the Lease
-- (`discreteCheck = true`) While Atomically Wiping `blastReserved = 0`!
-- ============================================================================
theorem v2_exploit_3_stage_plus_narrow_desync :
    let prop : UntrustedProposal := {
      uQ := 541165879, farkasLam0 := 1, farkasLam1 := 2, farkasLam2 := 3,
      attenCapMask := 2, -- drops bit 0x01 simultaneously with stageLease!
      extraCost := 10000, op := .stageLease
    }
    let s1 := shieldStep testPolicy initState testCtx ledgerTool true prop
    continuousCheck testPolicy initState testCtx prop = true ∧
    discreteCheck testPolicy initState testCtx ledgerTool true prop = true ∧
    s1.blastReserved = 0 ∧ s1.activeLeases = 0 ∧ s1.capMask = 2 := by
  decide

-- ============================================================================
-- V2-EXPLOIT 4 (HIGH): Cross-Tool Lease Hijacking
-- Lease staged on read-only `readTool` can be committed via `ledgerTool`!
-- ============================================================================
theorem v2_exploit_4_cross_tool_lease_hijack :
    let stageRead : UntrustedProposal := {
      uQ := 541165879, farkasLam0 := 1, farkasLam1 := 2, farkasLam2 := 3,
      attenCapMask := 3, extraCost := 5000, op := .stageLease
    }
    let commitLedger : UntrustedProposal := {
      uQ := 541165879, farkasLam0 := 1, farkasLam1 := 2, farkasLam2 := 3,
      attenCapMask := 3, extraCost := 5000, op := .commitLease
    }
    let s1 := shieldStep testPolicy initState testCtx readTool true stageRead
    let s2 := shieldStep testPolicy s1 testCtx ledgerTool true commitLedger
    discreteCheck testPolicy s1 testCtx ledgerTool true commitLedger = true ∧
    s2.blastUsed = 5000 ∧ s2.blastReserved = 0 ∧ s2.activeLeases = 0 := by
  decide

-- ============================================================================
-- V2-EXPLOIT 5 (MEDIUM): `ToolRule.isIrreversible` Is a 100% Dead Field!
-- Definitionally identical (`rfl`) whether `isIrreversible` is `true` or `false`!
-- ============================================================================
theorem v2_exploit_5_isIrreversible_is_dead
    (p : Policy) (s : State) (ctx : SensorCtx) (rule : ToolRule)
    (canonOk : Bool) (prop : UntrustedProposal) :
    shieldStep p s ctx { rule with isIrreversible := true } canonOk prop =
    shieldStep p s ctx { rule with isIrreversible := false } canonOk prop := by
  unfold shieldStep discreteCheck effCost
  rfl

-- ============================================================================
-- V2-EXPLOIT 6 (MEDIUM): Lean <-> C99/Python Spec Drift on `SB_FARKAS_LIMIT`
-- Lean `continuousCheck` accepts `farkasLam1 = 2^30 + 1` (and `a1/x1 > 2^30`),
-- whereas C99/Python reject with `SB_ERR_FARKAS` / `SB_ERR_INVALID_SENSOR`!
-- ============================================================================
theorem v2_exploit_6_farkas_limit_spec_drift :
    let prop : UntrustedProposal := {
      uQ := 541165879,
      farkasLam0 := 1,
      farkasLam1 := 1073741825, -- 2^30 + 1 (rejected by C99/Python SB_FARKAS_LIMIT!)
      farkasLam2 := 3,
      attenCapMask := 3, extraCost := 100, op := .commit
    }
    let ctx0 : SensorCtx := { testCtx with x1HiQ := 0 }
    continuousCheck testPolicy initState ctx0 prop = true := by
  decide

end NeonV2HostileAudit
