/-
  Erdos36Paper41Foundations_planted_fail.lean
  Paired negative control for Erdos36Paper41Foundations.lean:
  attempts to claim a gapped R^2 harmonic interval partition covers [0, 100]
  (missing (40, 45)), which MUST fail kernel typechecking with a non-zero exit code.
-/
import Erdos36Paper41Foundations

namespace Erdos36Paper41FoundationsPlantedFail

theorem planted_false_r2_cover :
    Erdos36Paper41Foundations.coversIntervalBool 0 100 [(0, 40), (45, 100)] = true := by
  decide

end Erdos36Paper41FoundationsPlantedFail
