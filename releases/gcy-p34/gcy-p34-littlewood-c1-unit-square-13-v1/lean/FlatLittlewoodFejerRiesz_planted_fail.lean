/-
  FlatLittlewoodFejerRiesz_planted_fail.lean
  Paired negative control for FlatLittlewoodFejerRiesz.lean:
  attempts to prove diagonal dominance with K71 tightened by -2 (dropping the exact slack=1
  margin to -1, violating non-strict <=), which MUST fail kernel typechecking with a non-zero exit code.
-/
import FlatLittlewoodFejerRiesz

namespace FlatLittlewoodSOSPlantedFail

def bad_res_head : Int := (FlatLittlewoodSOS.residualList (FlatLittlewoodSOS.K71 - 2) FlatLittlewoodSOS.D71 FlatLittlewoodSOS.g71 FlatLittlewoodSOS.H71).headD 0
def bad_res_tail : List Int := (FlatLittlewoodSOS.residualList (FlatLittlewoodSOS.K71 - 2) FlatLittlewoodSOS.D71 FlatLittlewoodSOS.g71 FlatLittlewoodSOS.H71).tail

theorem planted_false_diag_dom :
    2 * FlatLittlewoodSOS.sumAbsInt bad_res_tail ≤ bad_res_head := by
  decide

end FlatLittlewoodSOSPlantedFail
