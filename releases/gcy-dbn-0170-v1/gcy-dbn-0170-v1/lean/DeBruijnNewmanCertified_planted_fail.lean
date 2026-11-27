/-
  DeBruijnNewmanCertified_planted_fail.lean
  Paired genuine Lean 4.34.1 negative controls for DeBruijnNewmanCertified.
  Compiling this file MUST fail (exit != 0): every planted theorem below mutates
  a real certificate inequality into a false statement and is refuted by the kernel.
-/

import DeBruijnNewmanCertified

namespace DeBruijnNewmanPlantedControls

/-- Plant 1 (Inward theta export from WRONG-DIRECTION-CONTROL.json): MUST FAIL. -/
theorem plant1_inward_theta_export_must_fail :
    (8086471649187489 : Int) * (4503599627370496 : Int) <=
      (7283646141204571 : Int) * (5000000000000000 : Int) := by
  decide

/-- Plant 2 (Tightened 0.170 bound by 10^-5: 17/100 <= 16999/100000): MUST FAIL. -/
theorem plant2_tightened_tuple_bound_must_fail :
    ((3279 : Int) + 11 * 11) * 100000 <= (16999 : Int) * 20000 := by
  decide

/-- Plant 3 (Lowered 0.170 height ceiling Y by 2e-6: (409908/500000)^2 >= 1 - 2*3279/20000): MUST FAIL. -/
theorem plant3_lowered_Y_cover_must_fail :
    ((409908 : Int) * 2) ^ 2 >= 1000000000000 - 2 * 3279 * 50000000 := by
  decide

/-- Plant 4 (Raised X past Platt-Trudgian height 2 * 3,000,175,332,800): MUST FAIL. -/
theorem plant4_exceeded_verified_height_must_fail :
    (6000350665602 : Int) <= 2 * 3000175332800 := by
  decide

end DeBruijnNewmanPlantedControls
