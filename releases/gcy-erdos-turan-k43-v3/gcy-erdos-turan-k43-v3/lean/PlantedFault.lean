import TuranK43Spec

open TuranK43Spec

-- Deliberate false claim: exact K4^(3) bound is strictly below 0.561665 (false: 0.561665739 > 0.561665)
theorem planted_fault_k43_false_tight_bound :
    boundStrictlyBelowCeiling k43BoundNum k43BoundDen 561665 1000000 = true := by
  decide
