/-
  ZhangZagierLLLCertified_planted_fail.lean
  8 planted Lean 4.34.1 negative controls against `ZhangZagierLLLCertified`.
  Every single theorem below MUST be genuinely refuted by the Lean kernel
  (`Tactic `decide` proved that the proposition ... is false`) — NOT by syntax error!
-/

import ZhangZagierLLLCertified

open ZhangZagierLLL

-- Control 1: False claim that our certified upper target 2518731/10000000 falls below 1/4
theorem planted_fail_1_upper_below_quarter :
    qLt zzUpperTargetNum zzUpperTargetDen 1 4 = true := by
  decide

-- Control 2: False claim that open PR #330 (0.2519694759) beats our certified target 0.2518731
theorem planted_fail_2_pr330_beats_zz_lll :
    qLt 2519694759 10000000000 zzUpperTargetNum zzUpperTargetDen = true := by
  decide

-- Control 3: Non-monic denominator (lc = 2) inserted into our upper-bound certificate
theorem planted_fail_3_non_monic_denom :
    allDenMonicPos ({ deg := 112, mult := 1, lc := 2 } :: zzUpperRecordDens) = true := by
  decide

-- Control 4: Zero multiplicity denominator inserted into our upper-bound certificate
theorem planted_fail_4_zero_mult_denom :
    allDenMonicPos ({ deg := 112, mult := 0, lc := 1 } :: zzUpperRecordDens) = true := by
  decide

-- Control 5: Doche H2 degree violation (deg A >= D via extra numerator mass)
theorem planted_fail_5_degA_exceeds_D :
    upperCertStructuralValid zzUpperQDen zzUpperRecordDens
      ({ deg := 10, qNum := 10000000000000, qDen := 1048576, lc := 1 } :: zzUpperRecordNums) = true := by
  decide

-- Control 6: Corrupted Bezout cofactor sign in CRT identity mod Q4
theorem planted_fail_6_corrupted_bezout_Q4 :
    polyAdd (polyMul [3, 1, -1] polyQ12) (polyMul bezV124 polyQ4) = [1] := by
  decide

-- Control 7: Non-primitive polynomial (2 * Q4) passed to isMonicPrimitive
theorem planted_fail_7_non_primitive_poly :
    isMonicPrimitive [2, -6, 8, -4, 2] = true := by
  decide

-- Control 8: False claim that our margin below PR #330 exceeds 1/10000 = 0.0001
theorem planted_fail_8_overstated_margin :
    qLt 1 10000 (2519694759 - zzUpperTargetNum * 1000) 10000000000 = true := by
  decide
