/-
  HodgeDSCovered_planted_fail.lean
  12 isolated planted false controls — EVERY SINGLE theorem MUST fail kernel `decide`!
-/
import HodgeDSCovered
open HodgeDSCovered

-- PC1: False non-Hodge character claimed Hodge at m = 70
theorem planted_fail_01 : isHodgeTuple 70 [1, 20, 24, 42, 60, 63] = true := by decide

-- PC2: False claim that W_70_1 is decomposable
theorem planted_fail_02 : isDecomposable 70 orbW70 = true := by decide

-- PC3: False claim that W_70_1 has a 3+3 *-split
theorem planted_fail_03 : hasStarSplit6 70 orbW70 = true := by decide

-- PC4: False claim that W_70_1 admits a linear weighted Delsarte column
theorem planted_fail_04 : hasLinearDelsarteCol6 70 orbW70 = true := by decide

-- PC5: False claim that Y_{W_70} has h^{4,0} = 1
theorem planted_fail_05 : twistedQuotientHodge 70 orbW70 = [1, 4, 40, 4, 1] := by decide

-- PC6: False claim that Y_{W_110_2} has h^{4,0} = 0 (uniruled)
theorem planted_fail_06 : twistedQuotientHodge 110 orbW110b = [0, 6, 41, 6, 0] := by decide

-- PC7: False claim that Y_{W_114_1} has h^{4,0} = 0 (uniruled)
theorem planted_fail_07 : twistedQuotientHodge 114 orbW114a = [0, 18, 70, 18, 0] := by decide

-- PC8: False claim that W_70_1 has even parity under mod2Supp70
theorem planted_fail_08 : evalSupportParity 70 mod2Supp70 orbW70 = 0 := by decide

-- PC9: False claim that W_110_1 has even parity under mod2Supp110
theorem planted_fail_09 : evalSupportParity 110 mod2Supp110 orbW110a = 0 := by decide

-- PC10: False claim that W_114_1 has even parity under mod2Supp114
theorem planted_fail_10 : evalSupportParity 114 mod2Supp114 orbW114a = 0 := by decide

-- PC11: False claim that W_110_1 hits p_g = 1 on X_110^2 x X_110^2
theorem planted_fail_11 : surfaceSplitMinPg 110 orbW110a = 1 := by decide

-- PC12: Tampered 3D cone determinant claim (!= 140) on Stratum B
theorem planted_fail_12 : ((3 : Int) * (0 * 1 - 8 * 0) - 2 * (2 * 1 - 8 * 9) + 3 * (2 * 0 - 0 * 9) = 70) := by decide
