import ENSCount3

-- Paired True Twins for Planted Lean Negative Controls 1-5 (MUST compile cleanly with
-- `-DwarningAsError=true` using the exact same tactics: `decide` for 1, 2, 5 and `rfl` for 3, 4).

-- True Twin 1: Exact step-3 ceiling D = 48 holds for s = 1000, R_3 = 2000, q = 4.
theorem planted_twin_ok_step3_ceiling :
    4 * 2000 * ENSCount3.fallFact 48 3 ≤ ENSCount3.fallFact (1000 - 48 + 3) 3 := by
  decide

-- True Twin 2: Exact degree-3 loose-triangle Euler characteristic chi_3 = 855 at n = 28, c = 3, T_3 = 826.
theorem planted_twin_ok_euler_triangle :
    (((3 - 1) * (3 - 1) * (3 - 1)) * (28 * 28 * 28 : Int) +
      (-27 * (3 * 3 * 3) + 54 * (3 * 3) - 33 * 3 + 6) * (28 * 28) +
      (216 * (3 * 3 * 3) - 297 * (3 * 3) + 116 * 3 - 11) * 28 + 6) - 6 * 826 = 6 * 855 := by
  decide

-- True Twin 3: Exact Arf-1 annihilator dimension 36 at rank t = 4, degree d = 4.
theorem planted_twin_ok_arf1_ann :
    ENSCount3.annOddDim 4 4 = 36 := by
  rfl

-- True Twin 4: Exact dummy-variable annihilator difference 24 = 2^3 * monDim(2, 1) at t = 3, m = 2, d = 4.
theorem planted_twin_ok_dummy_diff :
    ENSCount3.dummyLift (ENSCount3.annEvenDim 3) 2 4 =
      ENSCount3.dummyLift (ENSCount3.annOddDim 3) 2 4 + 24 := by
  rfl

-- True Twin 5: Exact Reed-Muller minimum-weight floor 2^{6 - 2} = 16 attained at s = 6, d = 2.
theorem planted_twin_ok_rm_weight :
    ENSCount3.pow2 4 ≤ ENSCount3.polyWt (ENSCount3.minWeightWitnessPoly 6 2) := by
  decide
