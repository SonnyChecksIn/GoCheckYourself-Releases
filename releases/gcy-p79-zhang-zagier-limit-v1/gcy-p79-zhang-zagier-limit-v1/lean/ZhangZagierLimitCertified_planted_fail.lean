/-
  ZhangZagierLimitCertified_planted_fail.lean
  Planted negative-control module: EVERY theorem below is FALSE and MUST be
  genuinely refuted by Lean 4.34.1 kernel `decide`.
-/
import ZhangZagierLimitCertified

namespace ZhangZagierLimitPlantedFail

open ZhangZagierLimit

-- F1: False claim that H_cap_lo < 1/4
theorem fail_hcap_below_quarter :
    qLt hCapLoNum hCapDen 1 4 = true := by
  decide

-- F2: False claim that H_cap_lo < PR #330 (0.251969476)
theorem fail_hcap_below_pr330 :
    qLt hCapLoNum hCapDen 251969476 1000000000 = true := by
  decide

-- F3: False claim that certified primal ceiling V_5 exceeds 1/4
theorem fail_V5_above_quarter :
    qLt 1 4 249835 1000000 = true := by
  decide

-- F4: False claim that pure-energy V_0 exceeds 1/4
theorem fail_V0_above_quarter :
    qLt 1 4 199853 1000000 = true := by
  decide

-- F5: Mutated primal5Bins with wrong weight sum (weightDen - 1)
set_option maxRecDepth 8192 in
theorem fail_primal5_wrong_mass :
    primalCertStructuralValid primal5PiDen (primal5WeightDen - 1) primal5Bins = true := by
  decide

-- F6: Mutated primal bins with overlapping intervals
theorem fail_overlapping_bins :
    primalCertStructuralValid 100 100
      [ { aNum := 10, bNum := 30, wNum := 50 }
      , { aNum := 25, bNum := 40, wNum := 50 }
      ] = true := by
  decide

-- F7: Mutated primal bin straddling pi/3 (a=30, b=40 with piDen=100 => 3*30 < 100 < 3*40)
theorem fail_bin_straddles_pi3 :
    primalCertStructuralValid 100 100
      [ { aNum := 30, bNum := 40, wNum := 100 }
      ] = true := by
  decide

-- F8: Non-primitive polynomial 2*Q_2 = [-2, 2]
theorem fail_non_primitive_poly :
    polyPrimitivePosLead [-2, 2] = true := by
  decide

-- F9: False claim that cap(w(E_0)) = 27/64 >= 1
theorem fail_cap_w_E0_ge_one :
    qLt 1 1 27 64 = true := by
  decide

-- F10: False claim that unconditional strict budget B_max > 1
theorem fail_budget_bound_gt_one :
    qLt 1 1 (10000 - 1165) 10000 = true := by
  decide

end ZhangZagierLimitPlantedFail
