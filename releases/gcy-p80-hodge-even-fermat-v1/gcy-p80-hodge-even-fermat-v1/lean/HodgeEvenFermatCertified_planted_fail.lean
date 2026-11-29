/-
  HodgeEvenFermatCertified_planted_fail.lean
  10 planted false mathematical claims across odd/even Hodge characters, Shioda-Katsura
  simple CM factor dimensions, sparse dual obstructions, and isogeny equivalence.
  EVERY theorem below is FALSE and MUST be individually refuted by Lean 4.34.1 kernel `decide`
  (non-zero exit code, 10/10 kernel refutations).
-/

import HodgeEvenFermatCertified

namespace HodgeEvenPlantedFail

open HodgeEvenFermatCertified

/-- PF01: Planted non-Hodge 6-tuple [1, 2, 14, 24, 28, 30] at m = 33 (sum = 99) falsely claimed Hodge. -/
theorem pf01_planted_non_hodge_m33 :
    isHodgeTuple 33 [1, 2, 14, 24, 28, 30] = true := by
  decide

/-- PF02: Imprimitive lift 2 * orb33 = [2, 8, 32, 44, 50, 62] at m = 66 falsely claimed primitive. -/
theorem pf02_imprimitive_lift_not_primitive :
    isPrimitive 66 [2, 8, 32, 44, 50, 62] = true := by
  decide

/-- PF03: Bogus d_min = 5 claim on W_70's best Shioda-Katsura 4-triple tree. -/
theorem pf03_bogus_dmin5_on_W70 :
    checkFourTripleCMCert 70 (1, 7, 62) (35, 42, 63) (15, 20, 35) (24, 55, 61)
      [2, 3, 12, 12] [2, 3, 12, 12] 5 = true := by
  decide

/-- PF04: Bogus Ramon Mari (all simple dims <= 2) claim on W_114 orb #2. -/
theorem pf04_bogus_ramon_mari_on_W114 :
    checkFourTripleCMCert 114 (1, 13, 100) (14, 28, 72) (32, 86, 110) (43, 82, 103)
      [2, 2, 2, 2] [2, 2] 4 = true := by
  decide

/-- PF05: Corrupted simple CM factor dimension (claiming dim = 10 instead of 20) on W_110 triple [1, 24, 85]. -/
theorem pf05_corrupted_factor_dim_W110 :
    (tripleSimpleDim 110 (1, 24, 85) (unitsAll 110) (unitsHalf 110) == 10) = true := by
  decide

/-- PF06: Bogus *-split claim on W_70 = [1, 20, 24, 42, 61, 62]. -/
theorem pf06_bogus_star_split_W70 :
    hasStarSplit6 70 [1, 20, 24, 42, 61, 62] = true := by
  decide

/-- PF07: Bogus quasi-decomposition claim on W_110 orb #1 = [1, 24, 62, 71, 81, 91]. -/
theorem pf07_bogus_quasi_decomp_W110 :
    hasQuasiDecomp6 110 [1, 24, 62, 71, 81, 91] = true := by
  decide

/-- PF08: Corrupted dual obstruction claim (claiming phi_70 vanishes on W_70). -/
theorem pf08_corrupted_dual_phi70_vanishes :
    (evalSparseDual 70 dual70Terms [1, 20, 24, 42, 61, 62] == 0) = true := by
  decide

/-- PF09: Corrupted isogeny claim denying [1, 6, 37] ~ [5, 9, 30] on m = 44 (claiming d_min = 31). -/
theorem pf09_corrupted_m44_sixfold_dmin31 :
    checkFourTripleCMCert 44 (1, 6, 37) (8, 38, 42) (5, 9, 30) (14, 33, 41)
      [1, 10, 10, 10] [1, 10, 10, 10] 31 = true := by
  decide

/-- PF10: Corrupted two-pair quadruple [1, 22, 23, 40] (wrong sum / non-Hodge) on m = 44. -/
theorem pf10_corrupted_two_pair_quad_m44 :
    checkTwoPairToQuasi 44 [1, 12, 23, 26, 34, 36] [1, 22, 23, 40]
      [2, 12, 22, 26, 34, 36] [12, 20, 22, 34] [2, 24, 26, 36] 22 2 20 = true := by
  decide

end HodgeEvenPlantedFail
