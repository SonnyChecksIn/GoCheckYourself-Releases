/-
  QuantumDQIGF212Inverter_planted_fail.lean
  Mandatory planted negative controls for QuantumDQIGF212Inverter.lean:
    1. Drops a single leading Toffoli (`CCX`) gate from `stage1Norm15T` (`65` Toffolis
       instead of `66`), breaking exact inversion on `1,024 / 4,095` nonzero inputs.
    2. Drops a single `CZ` phase-cancellation pair from the leading `HMR` block of
       `reverseMBUC0TNetlist`, breaking exact MBUC phase cancellation.
  Each false theorem MUST fail Lean 4.34.1 compilation (`EXIT = 1`).
-/

import QuantumDQIGF212Inverter

namespace QuantumDQIGF212InverterPlantedFail

set_option maxRecDepth 16384

open QuantumDQIGF212Inverter

def dropLeadingCCX : List RevGate → List RevGate
  | [] => []
  | .ccx _ _ _ :: rest => rest
  | g :: rest => g :: dropLeadingCCX rest

def corruptedStages65T : List (List RevGate) := [
  dropLeadingCCX stage1Norm15T,
  stage2M3_6T,
  stage3M3Inv3T,
  stage4NInv12T,
  stage5aSpInvLo15T,
  stage5bSpInvHi15T
]

def verifyCorrupted65T : Bool :=
  let st0 := initState42
  let st1 := execRevStages corruptedStages65T st0
  let prodTree := tower12MulBitSliced st1 0 30
  wGet prodTree 0 == nonzeroMask4096

def dropLeadingCZ : List MBUCOp → List MBUCOp
  | [] => []
  | .hmr q zs (_ :: czRest) :: rest => .hmr q zs czRest :: rest
  | op :: rest => op :: dropLeadingCZ rest

def verifyCorruptedMBUC : Bool :=
  let st0 := initState42
  let stMid := execRevStages forwardInv66Stages st0
  let (_, allPhasesCancel) := execMBUCTree (dropLeadingCZ reverseMBUC0TNetlist) stMid
  allPhasesCancel

-- Planted Control 1: dropping 1 Toffoli still preserves exact GF(2^12) inversion (FALSE)
theorem planted_false_65_toffoli_inverter :
    verifyCorrupted65T = true := by
  decide

-- Planted Control 2: dropping 1 MBUC CZ phase term still cancels all phases (FALSE)
theorem planted_false_corrupted_mbuc_phase :
    verifyCorruptedMBUC = true := by
  decide

end QuantumDQIGF212InverterPlantedFail
