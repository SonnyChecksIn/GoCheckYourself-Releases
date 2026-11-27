/-
  Erdos36Paper41CertifiedBounds_planted_fail.lean
  Paired negative control for Erdos36Paper41CertifiedBounds.lean:
  attempts to claim all 1,199 shift overlaps of the 600-step witness are <= maxAllowedS600 - 1,
  which MUST fail kernel typechecking with a non-zero exit code.
-/
import Erdos36Paper41CertifiedBounds

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

namespace Erdos36Paper41BoundsPlantedFail

theorem planted_false_overlap_cap :
    Erdos36Paper41Bounds.checkDigitsLe Erdos36Paper41Bounds.kroneckerBase
      (Erdos36Paper41Bounds.maxAllowedS600 - 1)
      (2 * Erdos36Paper41Bounds.nSteps600 - 1)
      (Erdos36Paper41Bounds.packBase Erdos36Paper41Bounds.kroneckerBase Erdos36Paper41Bounds.pList600 *
       Erdos36Paper41Bounds.packBase Erdos36Paper41Bounds.kroneckerBase Erdos36Paper41Bounds.gRevList600) = true := by
  decide

end Erdos36Paper41BoundsPlantedFail
