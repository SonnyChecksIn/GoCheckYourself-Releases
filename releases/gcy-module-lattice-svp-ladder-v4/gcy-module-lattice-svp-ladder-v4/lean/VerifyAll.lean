import LadderSpec
import LadderCerts

theorem all_ladder_soundness_verified :
    LadderCerts.allCerts.length = 65 ∧
    LadderCerts.allCerts.all LadderCerts.rowValid = true ∧
    LadderCerts.rowValid
      { instId := 0, dim := 32, rank := 3, q := 3329, tag := 3,
        rLow := 2967466, rUpper := 2967467, gammaMilli := 1001 } = true ∧
    1000000 * 61134 ≤ 1453 * 1453 * 28980 := by
  exact ⟨LadderCerts.cert_count_65,
         LadderCerts.all_certs_valid,
         LadderCerts.c10c_anchor_exact,
         LadderCerts.last_gap_rational_bound⟩

#check LadderSpec.sublattice_index_eq_one_of_det_sq_eq
#check LadderSpec.proper_sublattice_det_sq_gt
#check LadderSpec.scaled_interval_step_sound
#check LadderSpec.pruning_exclusion_sound
#check LadderSpec.t3_exact_lambda1_sound
#check LadderSpec.gap_factor_rational_sound

#print axioms LadderSpec.sublattice_index_eq_one_of_det_sq_eq
#print axioms LadderSpec.proper_sublattice_det_sq_gt
#print axioms LadderSpec.scaled_interval_step_sound
#print axioms LadderSpec.pruning_exclusion_sound
#print axioms LadderSpec.t3_exact_lambda1_sound
#print axioms LadderSpec.gap_factor_rational_sound
#print axioms LadderCerts.cert_count_65
#print axioms LadderCerts.all_certs_valid
#print axioms LadderCerts.c10c_anchor_exact
#print axioms LadderCerts.last_gap_rational_bound
#print axioms all_ladder_soundness_verified
