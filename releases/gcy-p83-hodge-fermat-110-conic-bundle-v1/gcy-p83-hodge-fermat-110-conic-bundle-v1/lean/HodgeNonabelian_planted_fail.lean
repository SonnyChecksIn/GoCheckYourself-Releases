import HodgeNonabelian

namespace HodgeNonabelianPlanted

-- Control 1: false normalizer u = 23 for W_110_2
theorem fail_01_wrong_u_W110_2 :
    HodgeNonabelian.applyPerm6 [1, 4, 2, 0, 5, 3] HodgeNonabelian.orbW110b =
    HodgeNonabelian.scaleTuple 110 23 HodgeNonabelian.orbW110b := by
  decide

-- Control 2: false Hodge diamond for twisted Z_{110,2} claiming [0, 0, 9, 0, 0]
theorem fail_02_wrong_hodge_Z110_2 :
    HodgeNonabelian.twistedZ1102Hodge 2 = [0, 0, 9, 0, 0] := by
  decide

-- Control 3: false claim that Z_{110,2} j=2 Reid-Tai age <= 1 (11 <= 5)
theorem fail_03_wrong_reid_tai_bound :
    (1 + 2 + 4 + 4 : Nat) <= 5 := by
  decide

-- Control 4: false claim that P_0 on Z_{110,2} has a fixed point (2 % 5 == 0)
theorem fail_04_false_P0_fixed_point :
    2 % 5 == 0 := by
  decide

-- Control 5: false Newton p_11 evaluation at [5, 10, 10, 5, 1]
theorem fail_05_wrong_p11_eval :
    HodgeNonabelian.evalPoly5 HodgeNonabelian.p11Terms [5, 10, 10, 5, 1] = 11 := by
  decide

-- Control 6: false conic fiber discriminant or point equation on Z''
theorem fail_06_wrong_conic_point :
    ((1 : Int) * 1 = (-1 : Int) * ((-88 : Int) * (-1) * (-1) + 341 * (-1) + 427)) := by
  decide

-- Control 7: false S_5-descent block count != 8
theorem fail_07_wrong_mord_blocks :
    HodgeNonabelian.checkMordW110bS5Descent = false := by
  decide

-- Control 8: false W_110_1 - W_110_2 link quad [24, 55, 62, 78]
theorem fail_08_wrong_W110_link_quad :
    HodgeNonabelian.isHodgeTuple 110 [24, 55, 62, 78] = true := by
  decide

-- Control 9: false W_114_1 witness distinctness on a repeated tuple
theorem fail_09_repeated_beta_distinct6 :
    HodgeNonabelian.pairsDistinct6 [27, 9, 21, 6, 45, 6] = true := by
  decide

-- Control 10: false claim that W_114_2 witness sums to 114
theorem fail_10_wrong_W114_2_witness_sum :
    ([9, 3, 45, 40, 15, 3] : List Nat).foldl (· + ·) 0 = 114 := by
  decide

end HodgeNonabelianPlanted
