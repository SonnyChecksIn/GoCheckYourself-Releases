/-
  ZhangZagier82aCertified_planted_fail.lean
  8 planted Lean 4.34.1 negative controls against `ZhangZagier82aCertified`.
  Every single theorem below MUST be genuinely refuted by the Lean kernel
  (`Tactic `decide` proved that the proposition ... is false`) — NOT by syntax error!
-/

import ZhangZagier82aCertified

open ZhangZagier82a

-- Control 1: False claim that our certified lower bound 999329/4000000 exceeds 1/4
theorem planted_fail_1_quarter_barrier :
    qLt 1 4 lowerTargetNum lowerTargetDen = true := by
  decide

-- Control 2: Lower certificate budget violation (a0 raised so budget == denom, slack == 0)
theorem planted_fail_2_budget_equals_one :
    lowerCertStructuralValid lowerDenom (lowerA0Num + 4897955330575436) lowerRecordPolys = true := by
  decide

-- Control 3: Non-primitive polynomial (2 * Q_2 = [-2, 2], gcd = 2)
theorem planted_fail_3_non_primitive_poly :
    isPrimitivePosLead { weightNum := 1000, deg := 1, coeffsAsc := [-2, 2] } = true := by
  decide

-- Control 4: Negative leading coefficient (-Q_2 = [1, -1])
theorem planted_fail_4_neg_lead_poly :
    isPrimitivePosLead { weightNum := 1000, deg := 1, coeffsAsc := [1, -1] } = true := by
  decide

-- Control 5: Duplicate polynomial in lower-bound pool
theorem planted_fail_5_duplicate_poly :
    lowerCertStructuralValid lowerDenom lowerA0Num
      ({ weightNum := 1, deg := 1, coeffsAsc := [0, 1] } :: lowerRecordPolys) = true := by
  decide

-- Control 6: Non-monic denominator (lc = 2) in upper-bound certificate
theorem planted_fail_6_non_monic_upper_den :
    allDenMonicPos ({ deg := 28, mult := 1, lc := 2 } :: upperRecordDens) = true := by
  decide

-- Control 7: Upper-bound degree violation (deg A >= D via extra numerator mass)
theorem planted_fail_7_degA_exceeds_D :
    upperCertStructuralValid upperQDen upperRecordDens
      ({ deg := 10, qNum := 10000000000000, qDen := 1048576, lc := 1 } :: upperRecordNums) = true := by
  decide

-- Control 8: False claim that our PR-#330-free upper target 0.253383 beats open PR #330 (0.2519694759)
theorem planted_fail_8_beats_pr330_false :
    qLt upperTargetNum upperTargetDen 2519694759 10000000000 = true := by
  decide
