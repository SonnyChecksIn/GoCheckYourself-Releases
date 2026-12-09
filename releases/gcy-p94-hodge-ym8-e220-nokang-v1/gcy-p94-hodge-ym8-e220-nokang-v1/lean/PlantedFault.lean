/-
  PlantedFault.lean
  Negative controls: must FAIL (`exit 1`) with kernel `decide` refutations.
-/

import HodgeChecker
import BridgeProofs

open HodgeCheck
open BridgeProofs

theorem planted_bad_lefschetz_link :
    checkHodge [1, 110, 112, 217] 220 = true := by
  decide

theorem planted_bad_e220_rem6 :
    checkHodge [38, 58, 78, 110, 158, 217] 220 = true := by
  decide

theorem planted_bad_w110_unit :
    sortNat (scaleTuple 110 107 red110FromE220) = orbW110b := by
  decide

theorem planted_bad_phi220_parity :
    phi220DotMod2 twoW110b = 0 := by
  decide
