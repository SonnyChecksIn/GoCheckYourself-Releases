/-
  Erdos36V2Certified_planted_fail.lean
  4 genuine planted negative controls for `Erdos36V2Certified.lean`.
  EVERY ONE of these 4 false theorems references module definitions and MUST be refuted
  by the Lean 4.34.1 kernel (`decide`).
-/

import Erdos36V2Certified

open Erdos36V2Certified

-- Control 1: Dropping Leaf 1 (15, 30) creates a gap in [0, 1] -> must be refuted!
theorem planted_fail_1_cover_gap :
    isGapFreeCover 0 10000 (frozen17Leaves.take 1 ++ frozen17Leaves.drop 2) = true := by
  decide

-- Control 2: Claiming the rounded-down 12-dec upper bound 0.380871622312 for Step1200 -> must be refuted!
theorem planted_fail_2_rounded_down_step_ub :
    step1200Num * 1000000000000 ≤ 380871622312 * step1200Den := by
  decide

-- Control 3: Negative alpha = -1 breaks 2-endpoint minimum for `quadBound` (q(0)=q(2)=10 > q(1)=9) -> must be refuted!
theorem planted_fail_3_negative_alpha_concavity_failure :
    quadBound (-1) (-2) 10 0 ≤ quadBound (-1) (-2) 10 1 := by
  decide

-- Control 4: Claiming outer [0.006, 1.000] lower bound fails to beat PWL600 upper witness -> must be refuted!
theorem planted_fail_4_false_localization_order :
    outer0006LbFloor12 ≤ pwl600UbCeil12 := by
  decide
