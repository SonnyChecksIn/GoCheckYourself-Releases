/-
  YMUvInterfaceCertified_planted_fail.lean
  10 standalone planted false Lean 4.34.1 negative controls spanning all 4 theorem groups
  of `YMUvInterfaceCertified.lean`.
  Every single theorem below is FALSE and must be individually refuted by kernel `decide`.
-/
import YMUvInterfaceCertified

namespace YMUvInterfacePlantedFail

-- Control 1 (Group 1: falsified dyadic short-distance bound 4^2 = 16 <= 2^3 = 8)
theorem planted_01_false_dyadic_sq : (3 + 1) * (3 + 1) ≤ 2 ^ 3 := by
  decide

-- Control 2 (Group 1: falsified finite-band positivity witness 2*1 <= 2*0 + 1)
theorem planted_02_false_finite_band : 2 * 1 ≤ 2 * 0 + 1 := by
  decide

-- Control 3 (Group 2: falsified alpha = 1/5 barrier floor boundary u = 6: 6^2 <= 5*6)
theorem planted_03_false_barrier_u6 : 6 * 6 ≤ 5 * 6 := by
  decide

-- Control 4 (Group 2: falsified 4D L=3 vs L=2 tile savings 16 + 60 = 81)
theorem planted_04_false_d4_tile_diff : 16 + 60 = 81 := by
  decide

-- Control 5 (Group 2: falsified alpha = 2 dominance at u = 1: 2*1^2 <= 1)
theorem planted_05_false_alpha2_dom : 2 * (1 * 1) ≤ 1 := by
  decide

-- Control 6 (Group 2: falsified RP Chessboard magnetic-field no-go wall 6*3 <= 15)
theorem planted_06_false_nogo_wall : 6 * 3 ≤ 15 := by
  decide

-- Control 7 (Group 3: falsified unified island-entropy percolation threshold 8*8*1 < 64)
theorem planted_07_false_percolation_threshold : 8 * 8 * 1 < 64 := by
  decide

-- Control 8 (Group 3: falsified unbuffered n_bad = 4, kappa = 1 pocket stability (6 - 8) + 1 > 0)
theorem planted_08_false_pocket_stable : (0 : Int) < (6 - 2 * 4) + 1 := by
  decide

-- Control 9 (Group 3: falsified SU(2) frustrated S^2 Goldstone minimum 8 <= 6 at m = 1, d = 2)
theorem planted_09_false_goldstone_min :
    (2 * (2 * 2) : Int) ≤ 2 * (1 * 1) + 2 * (2 * 1) * (2 - 1) := by
  decide

-- Control 10 (Group 4: falsified off-center Drake spacing without 2*R_blk margin 6 + 2*3 <= 10)
theorem planted_10_false_drake_offcenter : 6 + 2 * 3 ≤ 10 := by
  decide

end YMUvInterfacePlantedFail
