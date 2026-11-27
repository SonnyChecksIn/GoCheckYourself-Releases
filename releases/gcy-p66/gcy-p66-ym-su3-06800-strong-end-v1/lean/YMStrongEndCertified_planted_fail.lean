/-
  YMStrongEndCertified_planted_fail.lean
  Four genuine planted Lean 4.34.1 negative controls importing `YMStrongEndCertified`.
  Each proposition asserts a deliberately mutated false mathematical claim and MUST be
  refuted by the Lean kernel (`Tactic decide proved that the proposition ... is false`, exit != 0):
    1. Corrupted S-P_1 inverse entry (`g_d + 1` violates M * G = I_6)
    2. False SU(3) Bakry-Emery curvature positivity at beta_W = 0.7600 > 3/4
    3. False bare 4-link plaquette incidence ceiling (4/15 >= 1/2)
    4. False U(1) consistency violation (0.1618 >= 1.0100)

  Author: Sonny
-/

import YMStrongEndCertified

namespace YMStrongEndCertifiedPlantedFail

theorem planted_fail_1_corrupted_SP1_inverse :
    let D : Int := 10000000
    let cS : Int := 612848
    let cD : Int := 117404
    let a : Int := cS + 2 * cD
    let b : Int := 2 * cD
    let denG : Int := 486791470052759091
    let g_d : Int := 506671336085000001  -- mutated by +1
    let g_a : Int := 14716250000 * 3838053
    let g_o : Int := 31047885158750000
    D * g_d - 4 * a * g_a - b * g_o = D * denG := by
  decide

theorem planted_fail_2_su3_curvature_past_three_quarters :
    (3 * 10000 : Int) > 4 * 7600 := by
  decide

theorem planted_fail_3_bare_4link_ceiling_ge_half :
    (4 * 2 : Nat) ≥ 15 * 1 := by
  decide

theorem planted_fail_4_u1_consistency_breach :
    (1618 : Nat) ≥ 10100 := by
  decide

end YMStrongEndCertifiedPlantedFail
