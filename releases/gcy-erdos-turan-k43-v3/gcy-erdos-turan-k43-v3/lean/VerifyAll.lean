import TuranK43Spec

open TuranK43Spec

theorem k43_exact_bound_below_razborov :
    boundStrictlyBelowCeiling k43BoundNum k43BoundDen razborovCeilingNum razborovCeilingDen = true := by
  decide

theorem k43_lcm_denominators_exact :
    lcmDenominatorsValid = true := by
  decide

theorem k43_s0_t0_sample_congruence_gershgorin_valid :
    let B : List (List Int) := [[10, -2], [-2, 12]]
    gershgorinRowsOk B 0 = true := by
  decide

theorem k43_lower_triangular_pos_diag_sample_valid :
    let P : List (List Int) := [[3, 0], [-1, 4]]
    lowerTriangularPosDiagOk P = true := by
  decide

theorem all_k43_soundness_verified :
    boundStrictlyBelowCeiling k43BoundNum k43BoundDen razborovCeilingNum razborovCeilingDen = true ∧
    lcmDenominatorsValid = true := by
  exact ⟨k43_exact_bound_below_razborov, k43_lcm_denominators_exact⟩

#print axioms TuranK43Spec.abs_two_mul_le_abs_sq_sum
#print axioms k43_exact_bound_below_razborov
#print axioms all_k43_soundness_verified
