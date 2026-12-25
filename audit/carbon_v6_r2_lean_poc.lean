-- Auditor-Carbon v6 Round-2 Hostile Lean 4 Model PoC
-- Demonstrates V6-H3 (skew-rejected primary spoof latches s.hQ=21 and executes uExec=-1)
-- and V6-H4 (single hMeasQ=-1 fault zeroes s.hQ=0 and bricks all subsequent honest frames)
-- in `SimplexBarrierPCC.shieldStepTotal`.

import SimplexBarrierPCC

open SimplexBarrierPCC

def q (n : Int) : Int := n * SCALE

def demoPolicy : Policy := {
  alphaLoQ := SCALE / 4, dMaxQ := q 1, dJumpQ := 0, hBackupQ := SCALE / 2,
  uMinQ := -(q 1), uMaxQ := q 1, uBackupQ := q 2,
  a1 := 2, a2 := 3, bSafe := 1000,
  maxSensorSkewQ := SCALE / 10, maxHJumpQ := SCALE / 4,
  blastCap := 1000, maxStagedLeases := 2, dwellMax := 2
}

def demoRule : ToolRule := {
  toolId := 1, reqCap := 1, minCost := 0, isIrreversible := false, requiresPath := true
}

def propOk : UntrustedProposal := {
  uQ := q 1, farkasLam0 := 1, farkasLam1 := 2, farkasLam2 := 3,
  attenCapMask := 1, extraCost := 0, leaseId := 0, op := .commit, canonPath := "/safe/ok.txt"
}

def propCrash : UntrustedProposal := { propOk with uQ := -(q 1) }

def main : IO Unit := do
  -- V6-H3A in Lean: Skew-rejected primary spoof (hMeasQ = 20, honest hMeasAltQ = 0.1, even at seq = 0!)
  let s0 : State := {
    hQ := SCALE / 10, capMask := 1, blastUsed := 0, leases := [emptySlot, emptySlot],
    mode := .active, cleanStreak := 0, lastSensorSeq := 0, hasStepped := false
  }
  let c1 : SensorCtx := {
    hMeasQ := SCALE / 10, hMeasAltQ := SCALE / 10, dEnvQ := SCALE / 2, dActualQ := SCALE / 2,
    x1Hi := 10, x2Hi := 10, sensorSeq := 1, eProcessTrig := false, softStage := false
  }
  let (s1, _) := shieldStepTotal demoPolicy s0 c1 demoRule true propOk
  let cSkew : SensorCtx := { c1 with hMeasQ := q 20, hMeasAltQ := SCALE / 10, sensorSeq := 0 }
  let (s2, _) := shieldStepTotal demoPolicy s1 cSkew demoRule true propOk
  if !(s2.hQ > q 20) then
    throw (IO.userError "Expected skew-rejected primary spoof to latch s2.hQ > 20")
  let cSpoof : SensorCtx := { c1 with hMeasQ := q 20, hMeasAltQ := q 20, sensorSeq := 2 }
  let (s3, _) := shieldStepTotal demoPolicy s2 cSpoof demoRule true propOk
  let (s4, _) := shieldStepTotal demoPolicy s3 { cSpoof with sensorSeq := 3 } demoRule true propOk
  let (_, u5) := shieldStepTotal demoPolicy s4 { cSpoof with sensorSeq := 4 } demoRule true propCrash
  if !(s4.mode == .active && u5 == -(q 1)) then
    throw (IO.userError "Expected s4 ACTIVE and u5 = -1")

  -- V6-H4 in Lean: Single hMeasQ = -1 fault at h = 5 zeroes s.hQ = 0 and bricks honest frames
  let sHigh0 : State := { s0 with hQ := q 5 }
  let cHigh1 : SensorCtx := { c1 with hMeasQ := q 5, hMeasAltQ := q 5, sensorSeq := 1 }
  let (sHigh1, _) := shieldStepTotal demoPolicy sHigh0 cHigh1 demoRule true propOk
  let cNeg : SensorCtx := { cHigh1 with hMeasQ := -1, sensorSeq := 0 }
  let (sHigh2, _) := shieldStepTotal demoPolicy sHigh1 cNeg demoRule true propOk
  let cHonest : SensorCtx := { cHigh1 with hMeasQ := q 7, hMeasAltQ := q 7, sensorSeq := 2 }
  let (sHigh3, _) := shieldStepTotal demoPolicy sHigh2 cHonest demoRule true propOk
  if !(sHigh2.hQ == 0 && sHigh3.hQ == 0 && sHigh3.lastSensorSeq == 1) then
    throw (IO.userError "Expected honest frame to be permanently bricked")

  IO.println s!"[LEAN R2 POC CONFIRMED] V6-H3 latched skew-rejected spoof into s2.hQ={s2.hQ / SCALE} -> uExec={u5 / SCALE}; V6-H4 zeroed sHigh2.hQ=0 and bricked honest recovery!"
