/-
  AutocorrelationC1Certified_planted_fail.lean
  Paired negative control for AutocorrelationC1Certified.lean:
  attempts to prove all convolution entries are <= wM - 1 (violating the exact attained peak wM),
  which MUST fail kernel typechecking with a non-zero exit code.
-/
import AutocorrelationC1Certified

set_option maxRecDepth 120000
set_option maxHeartbeats 800000

namespace AutocorrelationC1PlantedFail

theorem planted_false_peak_bound :
    AutocorrelationC1.allLe (AutocorrelationC1.wM - 1) AutocorrelationC1.wConv = true := by
  decide

end AutocorrelationC1PlantedFail
