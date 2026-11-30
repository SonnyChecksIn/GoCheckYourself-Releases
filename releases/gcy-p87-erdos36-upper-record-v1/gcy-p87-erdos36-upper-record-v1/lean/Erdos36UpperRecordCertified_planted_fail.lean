/-
  Erdos36UpperRecordCertified_planted_fail.lean
  12 isolated planted negative controls for Lean 4.34.1 B3+ anti-spoofing audit.
  Every `PLANTED_CONTROL_i` block contains a deliberately FALSE mathematical claim that MUST
  be rejected individually by Lean 4.34.1 (`lean -DwarningAsError=true`).
  Tested one-by-one inside isolated temporary files by `scripts/verify_bundle.py`.
-/

import Erdos36UpperRecordCertified
open Erdos36UpperRecordCertified

-- PLANTED_CONTROL_1: Asymmetric vector f = [1, 1, 0, 0] (D=1) does NOT satisfy M_f(+1) = M_f(-1)
theorem planted1_asymmetric_overlap_breaks_symmetry :
    sumRange 3 (fun i => (if i < 2 then (1 : Int) else 0) * (1 - (if i + 1 < 2 then (1 : Int) else 0))) =
    sumRange 3 (fun i => (if i + 1 < 2 then (1 : Int) else 0) * (1 - (if i < 2 then (1 : Int) else 0))) := by
  decide

-- PLANTED_CONTROL_2: Corrupted 2x-upsampling even-shift seesaw (wrong sign +2*d1*d2 instead of -2*d1*d2)
theorem planted2_wrong_sign_subcell_seesaw :
    ((2 : Int) - 1) * (4 - (2 - 1)) + (2 + 1) * (4 - (2 + 1)) = 2 * (2 * (4 - 2)) + 2 * (1 * 1) := by
  decide

-- PLANTED_CONTROL_3: Block-mean mismatch breaks staggered mass preservation
theorem planted3_block_mass_mismatch :
    sumRange 2 (fun i => if i = 0 then (3 : Int) else 1) =
    sumRange 2 (fun i => if i = 0 then (2 : Int) else 1) := by
  decide

-- PLANTED_CONTROL_4: Corrupted affine endpoint bound cannot hold for U - 1 when (v0, v1) = (9, 10) at midpoint
theorem planted4_affine_endpoint_overtight_spoof :
    ((2 : Int) - 1) * 9 + 1 * 10 ≤ 2 * (10 - 1) := by
  decide

-- PLANTED_CONTROL_5: Inadmissible DG-1 slope (A = 1, S = 3, D = 1 -> R = 2 > D) violates |S| <= A
theorem planted5_inadmissible_dg1_slope_exceeds_box :
    (3 : Int) ≤ 1 := by
  decide

-- PLANTED_CONTROL_6: Corrupted DG-1 cubic continuity (wrong sign +ss1 instead of -ss1 when ab1=1, ss1=1)
theorem planted6_corrupted_dg1_cubic_continuity :
    (3 * (1 : Int) - 1) = 3 * 1 + 1 := by
  decide

-- PLANTED_CONTROL_7: Cubic Bernstein with negative interior control point b1 = -10 is NOT nonnegative at u=1, v=1
theorem planted7_negative_bernstein_coeff_not_nonneg :
    0 ≤ bern3 1 (-10) 1 1 1 1 := by
  decide

-- PLANTED_CONTROL_8: Corrupted de Casteljau midpoint (missing factor 3 on b1, b2) breaks exact split identity
theorem planted8_corrupted_de_casteljau_midpoint :
    bern3 (8 * 1) (4 * (1 + 2)) (2 * (1 + 4 + 3)) (1 + 2 + 3 + 4) 1 1 =
    bern3 1 2 3 4 (2 * 1 + 1) 1 := by
  decide

-- PLANTED_CONTROL_9: False claim that Step(75,264) did NOT strictly beat PR #467 (0.3808556354299993)
theorem planted9_false_step75264_not_below_pr467 :
    pr467N75264Ub16 * strikeStep75264Den ≤ strikeStep75264Num * 10000000000000000 := by
  decide

-- PLANTED_CONTROL_10: Over-tight false margin claim that Step(75,264) beat PR #467 by > 5.0e-12
theorem planted10_overtight_margin_vs_pr467 :
    50000 * strikeStep75264Den <
      pr467N75264Ub16 * strikeStep75264Den - strikeStep75264Num * 10000000000000000 := by
  decide

-- PLANTED_CONTROL_11: False claim that DG-1(18,816) did NOT beat PR #467 (0.3808556354299993)
theorem planted11_false_dg1_18816_not_below_pr467 :
    pr467N75264Ub16 * strikeDg118816Den ≤ strikeDg118816Num * 10000000000000000 := by
  decide

-- PLANTED_CONTROL_12: Over-tight improvement ratio claim (> 631x instead of > 630x vs gcy-p84 gap)
theorem planted12_overtight_631x_ratio :
    631 * (gcy84Step75264Num * 10000000000000000 - pr467N75264Ub16 * gcy84Step75264Den) * strikeStep75264Den <
      (pr467N75264Ub16 * strikeStep75264Den - strikeStep75264Num * 10000000000000000) * gcy84Step75264Den := by
  decide
