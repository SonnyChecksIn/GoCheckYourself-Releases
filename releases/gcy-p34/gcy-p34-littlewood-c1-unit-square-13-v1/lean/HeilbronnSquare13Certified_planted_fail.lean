/-
  HeilbronnSquare13Certified_planted_fail.lean
  Paired negative control for HeilbronnSquare13Certified.lean:
  attempts to certify a deliberately false lower bound (T13 + 1), which MUST fail
  kernel typechecking with a non-zero exit code.
-/
import HeilbronnSquare13Certified

namespace HeilbronnSquare13PlantedFail

theorem planted_false_triangle_bound :
    HeilbronnSquare13.allTriAreaGe (HeilbronnSquare13.T13 + 1) HeilbronnSquare13.pts13 = true := by
  decide

end HeilbronnSquare13PlantedFail
