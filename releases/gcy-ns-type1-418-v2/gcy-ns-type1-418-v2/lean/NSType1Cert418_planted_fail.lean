/-
  NSType1Cert418_planted_fail.lean
  Author: Sonny
  Five planted Lean 4.34.1 negative controls exercising NSType1Cert418 definitions.
  Every single control MUST be refuted by kernel `decide` (5/5 refutations).
-/

import NSType1Cert418

namespace NSType1Cert418PlantedFail

open NSType1Cert418

-- Control 1: Exact SOS identity holds, symmetric D, but diagonal dominance margin = 0 (not strictly > 0)
def badCertZeroDD : MatrixSOSCert := {
  dim := 2,
  degR := 0,
  kScale := 1,
  M := [[[2], [-2]], [[-2], [2]]],
  A := [],
  B := [],
  D := [[[2, -2], [-2, 2]]]
}

theorem planted_1_broken_diag_dom : checkMatrixSOS badCertZeroDD = true := by
  decide

-- Control 2: Asymmetric remainder matrix D (D[0][1] != D[1][0])
def badCertAsymD : MatrixSOSCert := {
  dim := 2,
  degR := 0,
  kScale := 1,
  M := [[[4], [1]], [[0], [4]]],
  A := [],
  B := [],
  D := [[[4, 1], [0, 4]]]
}

theorem planted_2_asymmetric_D : checkMatrixSOS badCertAsymD = true := by
  decide

-- Control 3: Strict diagonal dominance holds, but SOS polynomial identity M != recon fails
def badCertIdentityMismatch : MatrixSOSCert := {
  dim := 2,
  degR := 0,
  kScale := 1,
  M := [[[3], [0]], [[0], [4]]],
  A := [],
  B := [],
  D := [[[4, 0], [0, 4]]]
}

theorem planted_3_sos_identity_mismatch : checkMatrixSOS badCertIdentityMismatch = true := by
  decide

-- Control 4: Negative coefficient breaks evalPoly_nonneg_of_all_nonneg predicate
theorem planted_4_negative_ellipticity_poly :
    ([Int.ofNat 5, Int.negSucc 0, Int.ofNat 3]).all (fun c => decide (0 ≤ c)) = true := by
  decide

-- Control 5: Branch I Pareto inequality fails outside [0, 3/4] at theta = 4/5 (t=4, d=5, p=1, q=0, w=0)
theorem planted_5_false_pareto_theta_4_5 :
    (5 : Int) * ((2 * 4 * 1) ^ 2 + (2 * 4 * 0 + (5 - 4) * 0) ^ 2)
      ≤ 4 * (3 * 5 ^ 2 * 1 ^ 2 + 4 * 5 ^ 2 * 0 ^ 2) + (5 - 4) * 5 ^ 2 * 0 ^ 2 := by
  decide

end NSType1Cert418PlantedFail
