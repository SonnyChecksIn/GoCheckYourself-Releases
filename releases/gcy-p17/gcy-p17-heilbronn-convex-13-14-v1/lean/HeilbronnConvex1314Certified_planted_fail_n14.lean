/-
  HeilbronnConvex1314Certified_planted_fail_n14.lean
  Paired planted negative control (n = 14): claims an unattainable lower bound
  27835580518 / 10^12 (exceeding the true exact ratio 0.02783558051737733121... of pts14).
  MUST FAIL Lean 4 compilation (exit code != 0, decide refutation).
-/
import HeilbronnConvex1314Certified

open HeilbronnConvex1314

theorem planted_false_bound_n14_must_fail :
    allTriplesAboveAux 27835580518 1000000000000 (shoelace2 hull14) pts14 = true := by
  decide
