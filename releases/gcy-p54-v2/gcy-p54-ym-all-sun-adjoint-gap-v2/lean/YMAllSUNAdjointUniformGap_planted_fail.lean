/-
  YMAllSUNAdjointUniformGap_planted_fail.lean
  Planted negative control for YMAllSUNAdjointUniformGap: MUST FAIL Lean 4.34.1 compilation (EXIT != 0).
  Imports the real module definitions (`sAdjNum`, `sAdjDen`) and asserts a false SU(2) bare-g
  relative bandwidth suppression value (40 instead of exact 42) or false Z^2 2nd-order SW shift sign
  (claiming 7*7 - 2*4*5 <= 0 instead of +9 > 0).

  Author: Sonny
-/

import YMAllSUNAdjointUniformGap

open YMAllSUNAdjointUniformGap

theorem planted_fail_false_su2_suppression_and_z2_sign :
    (sAdjNum 2 = 40 * sAdjDen 2) ∨ ((7 : Int) * 7 - 2 * 4 * 5 ≤ 0) := by
  decide
