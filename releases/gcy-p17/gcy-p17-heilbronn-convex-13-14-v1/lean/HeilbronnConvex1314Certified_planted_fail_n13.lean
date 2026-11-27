/-
  HeilbronnConvex1314Certified_planted_fail_n13.lean
  Paired planted negative control (n = 13): claims an unattainable lower bound
  30937207922 / 10^12 (exceeding the true exact ratio 0.03093720792147476741... of pts13).
  MUST FAIL Lean 4 compilation (exit code != 0, decide refutation).
-/
import HeilbronnConvex1314Certified

open HeilbronnConvex1314

theorem planted_false_bound_n13_must_fail :
    allTriplesAboveAux 30937207922 1000000000000 (shoelace2 hull13) pts13 = true := by
  decide
