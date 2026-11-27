/-
  MinMaxDistanceRatioCertified_planted_fail.lean
  Paired planted negative controls for MinMaxDistanceRatioCertified.lean.
  Each declaration asserts an unattainable bound tightened by 1 ULP below the
  true rational ratio of `pts3d14` or `pts2d16`. Every theorem MUST be refuted
  by kernel `decide` (non-zero Lean 4 exit code).
-/
import MinMaxDistanceRatioCertified

open MinMaxDistCertified

/-- 3D n = 14 squared ratio tightened from 4.1657834746 to 4.1657834745 (below 4.165783474598...). -/
theorem planted_false_3d14_ub_must_fail :
    hi3d14 * 10000000000 < 41657834745 * lo3d14 := by
  decide

/-- 3D n = 14 square-root ratio tightened from 2.0410251039 to 2.0410251038 (below 2.041025103862...). -/
theorem planted_false_3d14_sqrt_must_fail :
    hi3d14 * (10000000000 * 10000000000) < (20410251038 * 20410251038) * lo3d14 := by
  decide

/-- 2D n = 16 squared ratio tightened from 12.889229908 to 12.889229907 (below 12.889229907789...). -/
theorem planted_false_2d16_ub_must_fail :
    hi2d16 * 1000000000 < 12889229907 * lo2d16 := by
  decide

/-- 2D n = 16 square-root ratio tightened from 3.5901573654 to 3.5901573653 (below 3.590157365323...). -/
theorem planted_false_2d16_sqrt_must_fail :
    hi2d16 * (10000000000 * 10000000000) < (35901573653 * 35901573653) * lo2d16 := by
  decide
