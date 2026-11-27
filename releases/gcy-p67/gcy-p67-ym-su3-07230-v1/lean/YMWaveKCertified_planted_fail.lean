/-
  YMWaveKCertified_planted_fail.lean
  Nine deliberately false propositions importing YMWaveKCertified,
  confirming that the Lean 4.34.1 kernel refutes false tightenings and invalid bounds
  across all nine structural reduction checks (1-9).
-/

import YMWaveKCertified

open YMWaveKCertified

/-- Plant 1: Claiming su(3) traceless trace-norm ratio is 7/9 instead of sharp 8/9. -/
theorem plant1_false_traceless_7_9 :
    3 * ((2 + 1 + 1) * (2 + 1 + 1)) ≤ 7 * (2 * 2 + (-1 : Int) * (-1) + (-1 : Int) * (-1)) := by
  decide

/-- Plant 2: Claiming a non-zero torus root weight (e_0 - e_1) + (e_0 - e_2) vanishes on k=0. -/
theorem plant2_false_torus_weight_zero :
    rootWeight 0 1 0 2 1 0 = 0 := by
  decide

/-- Plant 3: Claiming Hermitian/skew-Hermitian 8/9 + 2/3 theorem holds with 7/9 instead of 8/9. -/
theorem plant3_false_hermitian_skew_7_9 :
    3 * ((2 + 1 + 1) * (2 + 1 + 1)) + 6 * (0 : Int) ≤ 7 * (2 * 2 + 1 * 1 + 1 * 1) := by
  decide

/-- Plant 4: Claiming Pythagorean coupled H_S concavity holds when 2*gam*tau > e0. -/
theorem plant4_false_pythagorean_hs_violates_concavity :
    (2 : Int) * 6 + 1 * 2 * 5 ≤ 2 * 9 := by
  decide

/-- Plant 5: Claiming CD(K,8) Lichnerowicz boost holds with factor 9/(7+8) instead of 8/(7+8). -/
theorem plant5_false_cd_k8_overboost :
    (1 + 1 : Int) * (9 * 1 * 15 - 1 * 0) * 1 ≤ 1 * (8 * 1 + 7 * 1) * 16 := by
  decide

/-- Plant 6: Claiming SU(2) Holder M_6 cross-moment holds with coefficient 4 instead of 3. -/
theorem plant6_false_holder_m6_coeff4 :
    4 * ((1 : Int) * 1 * 1) ≤ 2 * (1 * 1 * 1) + 1 * 1 * 1 := by
  decide

/-- Plant 7: Claiming Weyl transfer-matrix gap holds when lam1_hi + eps >= lam0_lo. -/
theorem plant7_false_weyl_gap_overlap :
    (95 : Int) + 6 < (100 : Int) := by
  decide

/-- Plant 8: Claiming Schur-Horn Delta_{2/3} simplex cap is 1/2 instead of sharp 2/3
    (counterexample p=(2,1,0), S=1, c=(10,0,0): p.c = 20 > 15 = S * (3/2 * 10)). -/
theorem plant8_false_simplex_cap_too_tight :
    (2 : Int) * 10 + 1 * 0 + 0 * 0 ≤ 15 := by
  decide

/-- Plant 9: Claiming B_2 root-edge orbit weights sum to 30 instead of exact 31 = 2^5 - 1. -/
theorem plant9_false_b2_orbit_sum_30 :
    orbitWeightedCount [(4,1),(2,1),(4,1),(4,1),(1,1),(1,1),(4,1),(2,1),(4,1),(4,1),(1,1)] = 30 := by
  decide
