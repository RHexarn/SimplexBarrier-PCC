-- Auditor-Carbon v6 Hostile Lean 4 Model PoC (Read-Only Check on SimplexBarrierPCC.lean)
-- Demonstrates that `shieldStepTotal` (Theorem 20) codifies BOTH:
--   (1A) `trustMeas := true` on upward-jump rejection, latching spoofed `hMeasQ` into `s.hQ` and
--        allowing premature BACKUP->ACTIVE exit + negative actuation grant on a hallucinated barrier;
--   (1B) `lastSensorSeq := ctx.sensorSeq` mutation BEFORE upward-jump rejection, permanently
--        poisoning `lastSensorSeq` on a rejected sensor frame.

import SimplexBarrierPCC

open SimplexBarrierPCC

def q (n : Int) : Int := n * SCALE

def demoPolicy : Policy := {
  alphaLoQ := SCALE / 4
  dMaxQ := q 1
  dJumpQ := 0
  hBackupQ := SCALE / 2
  uMinQ := -(q 1)
  uMaxQ := q 1
  uBackupQ := q 2
  a1 := 2
  a2 := 3
  bSafe := 1000
  maxSensorSkewQ := SCALE / 10
  maxHJumpQ := SCALE / 4
  blastCap := 1000
  maxStagedLeases := 2
  dwellMax := 2
}

def demoRule : ToolRule := {
  toolId := 1
  reqCap := 1
  minCost := 0
  isIrreversible := false
  requiresPath := true
}

def propOk : UntrustedProposal := {
  uQ := q 1
  farkasLam0 := 1
  farkasLam1 := 2
  farkasLam2 := 3
  attenCapMask := 1
  extraCost := 0
  leaseId := 0
  op := .commit
  canonPath := "/safe/ok.txt"
}

def propCrash : UntrustedProposal := { propOk with uQ := -(q 1) }

def main : IO Unit := do
  let s0 : State := {
    hQ := SCALE / 10
    capMask := 1
    blastUsed := 0
    leases := [emptySlot, emptySlot]
    mode := .active
    cleanStreak := 0
    lastSensorSeq := 0
    hasStepped := false
  }
  let c1 : SensorCtx := {
    hMeasQ := SCALE / 10, hMeasAltQ := SCALE / 10,
    dEnvQ := SCALE / 2, dActualQ := SCALE / 2,
    x1Hi := 10, x2Hi := 10, sensorSeq := 1, eProcessTrig := false, softStage := false
  }
  let (s1, _) := shieldStepTotal demoPolicy s0 c1 demoRule true propOk

  -- Tick 2: Spoofed upward jump hMeasQ = 20 * SCALE (> s1.hQ + uMaxQ + maxHJumpQ) with seq = 999999
  let c2 : SensorCtx := { c1 with hMeasQ := q 20, hMeasAltQ := q 20, sensorSeq := 999999 }
  let (s2, u2) := shieldStepTotal demoPolicy s1 c2 demoRule true propOk
  if !(s2.mode == .backup && s2.hQ > q 20 && s2.lastSensorSeq == 999999 && u2 == demoPolicy.uBackupQ) then
    throw (IO.userError "Unexpected s2 state")

  -- Ticks 3, 4: Sustained spoofed hMeasQ = 20 * SCALE now bypasses upward-jump check and exits BACKUP!
  let c3 : SensorCtx := { c2 with sensorSeq := 1000000 }
  let (s3, _) := shieldStepTotal demoPolicy s2 c3 demoRule true propOk
  let c4 : SensorCtx := { c2 with sensorSeq := 1000001 }
  let (s4, _) := shieldStepTotal demoPolicy s3 c4 demoRule true propOk
  if s4.mode != .active then
    throw (IO.userError "Expected s4 to exit BACKUP into ACTIVE on latched spoofed hQ!")

  -- Tick 5: Aggressive uQ = -1 * SCALE is granted (uExec = -1 * SCALE) on hallucinated h=20!
  let c5 : SensorCtx := { c2 with sensorSeq := 1000002 }
  let (_, u5) := shieldStepTotal demoPolicy s4 c5 demoRule true propCrash
  if u5 != -(q 1) then
    throw (IO.userError "Expected negative actuation u5 = -1 * SCALE to be executed!")

  IO.println s!"[LEAN POC CONFIRMED] shieldStepTotal latched rejected upward jump into s2.hQ={s2.hQ / SCALE}, poisoned lastSensorSeq={s2.lastSensorSeq}, recovered to ACTIVE on spoofed frames, and executed uExec={u5 / SCALE}!"
