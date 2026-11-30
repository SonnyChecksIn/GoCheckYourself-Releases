/-
  YMC8Certified_planted_fail.lean
  12 Isolated Planted False Lean 4.34.1 Negative Controls for Track YM-C8.
  Every single control MUST be REJECTED (exit != 0) when compiled independently against
  YMC8Certified.olean under `lean -DwarningAsError=true`!

  Author: Sonny
-/

import YMC8Certified

namespace YMC8PlantedFail

open YMC8Certified

-- PLANTED_CONTROL_01: False claim that Z_2 odd twist character sign equals +1 instead of -1
theorem planted_01_false_z2_odd_plus_one :
    z2Sign 1 = 1 := by
  dsimp [z2Sign]; omega

-- PLANTED_CONTROL_02: False claim that SU(3) Z_3 center twist on fundamental (1,0) gives +2 instead of -1
theorem planted_02_false_z3_fund_trivial :
    z3TwistTwiceRe 1 0 = 2 := by
  dsimp [z3TwistTwiceRe]; omega

-- PLANTED_CONTROL_03: False claim that D_4 o P_4 4th-power factor increases strict sub-unit weight 1 < 2
theorem planted_03_false_4th_power_reversal :
    intPow 2 4 < intPow 1 4 := by
  dsimp [intPow]; omega

-- PLANTED_CONTROL_04: False claim that two-sided Tomboulis ratio bound holds on flip instance (Z_tw=1, Z_per=2, Z_tw'=2, Z_per'=3, F0=1)
theorem planted_04_false_tomboulis_two_sided_holds :
    (1 : Int) * 2 ≤ 1 ∧ (2 : Int) ≤ 1 * 3 := by
  omega

-- PLANTED_CONTROL_05: False claim that 2^4 -> 1^4 Ito-Seiler rational factor is >= 1
theorem planted_05_false_ito_seiler_ge_one :
    qLe qOne itoSeilerQ := by
  dsimp [qLe, qOne, qOfInt, itoSeilerQ, qOfFrac, itoSeilerNum, itoSeilerDen]; omega

-- PLANTED_CONTROL_06: False claim that Tomboulis interpolating window [1, 0.9213] is non-empty at beta_W = 2.25
theorem planted_06_false_alpha_window_nonempty_at_225 :
    ∃ a : QRat, qLe qOne a ∧ qLe a (qOfFrac 9213 10000 (by omega)) := by
  exact ⟨qOne, qLe_refl qOne, by dsimp [qLe, qOne, qOfInt, qOfFrac]; omega⟩

-- PLANTED_CONTROL_07: False claim that 2^4 SU(2) weak-coupling toron slope (3) is smaller than 1^4 slope (9/4)
theorem planted_07_false_toron_slope_no_flip :
    qLt (qOfInt 3) (qOfFrac 9 4 (by omega)) := by
  dsimp [qLt, qOfInt, qOfFrac]; omega

-- PLANTED_CONTROL_08: False claim that 4D U(1) half-flux classical 2^4 energy factor is < 4.686
theorem planted_08_false_u1_energy_below_4686 :
    qLt (qMul (qOfInt 16) (qSub qOne (qOfFrac 70711 100000 (by omega)))) (qOfFrac 4686 1000 (by omega)) := by
  dsimp [qLt, qMul, qSub, qOne, qOfInt, qOfFrac]; omega

-- PLANTED_CONTROL_09: False claim that SU(2) toron anti-commutator [V_0, V_1] equals +I_2 instead of -I_2
theorem planted_09_false_su2_toron_comm_plus_id :
    qMulSU2 (qMulSU2 qToronV0 qToronV1) (qMulSU2 (qConjSU2 qToronV0) (qConjSU2 qToronV1)) = qIdSU2 := by
  rfl

-- PLANTED_CONTROL_10: False claim that strictly expansive 5D flow starting at 2 > 1 drops below 1
theorem planted_10_false_5d_expansive_reaches_basin :
    ∃ k : Nat, iterateExp (fun x => qAdd x qOne) (qOfInt 2) k = qOfInt 1 := by
  exact ⟨0, by dsimp [iterateExp, qOfInt]; omega⟩

-- PLANTED_CONTROL_11: False claim that 18 steps of 4D SU(2) at rate 1/4 from beta=5 fails to reach <= 0.5325
theorem planted_11_false_su2_k18_above_05325 :
    qLt (qOfFrac 5325 10000 (by omega)) (qSub (qOfInt 5) (qMul (qOfInt 18) (qOfFrac 1 4 (by omega)))) := by
  dsimp [qLt, qSub, qMul, qOfInt, qOfFrac]; omega

-- PLANTED_CONTROL_12: False claim that 1-step Wilson 4D SU(2) crossover exceeds 1.60
theorem planted_12_false_wilson_crossover_above_160 :
    qLt (qOfFrac 160 100 (by omega)) (qOfFrac 158915 100000 (by omega)) := by
  dsimp [qLt, qOfFrac]; omega

end YMC8PlantedFail
