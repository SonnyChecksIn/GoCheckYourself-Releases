/-
  HodgeCorpus_planted_fail.lean
  13 Planted Negative Controls spanning all 4 standalone zero-Mathlib Lean 4.34.1 modules
  (HodgeFermatPhase01, HodgeAllFermatLane, HodgeTurn2ACM, HodgeTurn2BDelsarte).
  EVERY control MUST fail to typecheck under `decide` (rc != 0, 13/13 refuted).
-/

import HodgeFermatPhase01
import HodgeAllFermatLane
import HodgeTurn2ACM
import HodgeTurn2BDelsarte

namespace HodgeCorpusPlantedFail

-- PF01 (HodgeFermatPhase01): invalid length-4 tuple mod 66 (violates Shioda weights)
theorem pf01_h1_false_m66_tuple :
    HodgeFermatPhase01.isHodgeTuple 66 [1, 2, 3, 60] = true := by
  decide

-- PF02 (HodgeFermatPhase01): odd-length tuple mod 44 (missing m/2 = 22)
theorem pf02_h1_odd_len_m44 :
    HodgeFermatPhase01.isHodgeTuple 44 [7, 11, 16, 19, 27, 31, 43] = true := by
  decide

-- PF03 (HodgeFermatPhase01): decomposable double-(m/2) tuple mod 66
theorem pf03_h1_decomposable_m66 :
    HodgeFermatPhase01.isHodgeTuple 66 [1, 33, 33, 65] = true := by
  decide

-- PF04 (HodgeAllFermatLane): false claim that chi4 vanishes on delta_{44, 11, 1}
theorem pf04_h2_chi4_kills_pdist_44 :
    HodgeAllFermatLane.sumChi4Prog 11 - HodgeAllFermatLane.chi4 11 = 0 := by
  decide

-- PF05 (HodgeAllFermatLane): tampered Shioda domination scale s = 38 on Klein-65
theorem pf05_h2_delsarte65_wrong_scale :
    HodgeAllFermatLane.verifyDelsarteDomination
      HodgeAllFermatLane.A_klein65 HodgeAllFermatLane.B_klein65 [1, 1, 1, 1, 1, 1] 65 38 20 = true := by
  decide

-- PF06 (HodgeAllFermatLane): false kernel vector [1, 1, 1, 1] on J(C_7) Weil fourfold
theorem pf06_h2_cm7_wrong_kernel :
    HodgeAllFermatLane.matVecMul HodgeAllFermatLane.R_cm7 [1, 1, 1, 1] = [0, 0, 0] := by
  decide

-- PF07 (HodgeTurn2ACM): false kernel vector on stably non-degenerate Z/8 CM fourfold
theorem pf07_t2a_z8_false_kernel :
    HodgeTurn2ACM.checkKernelVec
      (HodgeTurn2ACM.matOfList 4 4 HodgeTurn2ACM.R_z8_nd)
      (HodgeTurn2ACM.vecOfList 4 [1, 1, 1, 1]) = true := by
  decide

-- PF08 (HodgeTurn2ACM): false kernel vector [1,...,1] on strictly non-Weil Z/4 x Z/4 eightfold
theorem pf08_t2a_z4xz4_wrong_kernel :
    HodgeTurn2ACM.checkKernelVec
      (HodgeTurn2ACM.matOfList 8 8 HodgeTurn2ACM.R_z4xz4_nonweil_g8)
      (HodgeTurn2ACM.vecOfList 8 [1, 1, 1, 1, 1, 1, 1, 1]) = true := by
  decide

-- PF09 (HodgeTurn2ACM): false kernel vector on simple non-abelian Z/2 x A_4 Weil fourfold
theorem pf09_t2a_fourfold4B_wrong_vec :
    HodgeTurn2ACM.checkKernelVec
      (HodgeTurn2ACM.matOfList 12 4 HodgeTurn2ACM.R_fourfold_4B_simple_A4)
      (HodgeTurn2ACM.vecOfList 4 [1, -1, 1, -1]) = true := by
  decide

-- PF10 (HodgeTurn2BDelsarte): invalid length-4 tuple mod 108
theorem pf10_t2b_invalid_m108_tuple :
    HodgeTurn2BDelsarte.isHodgeTuple 108 [1, 2, 3, 102] = true := by
  decide

-- PF11 (HodgeTurn2BDelsarte): false claim that 4*Psi_{44, 4} vanishes on L_4(missing_m44)
theorem pf11_t2b_psi4k4_vanishes_miss44 :
    HodgeTurn2BDelsarte.evalPsi4K4Sparse HodgeTurn2BDelsarte.miss44_k4_sparse = 0 := by
  decide

-- PF12 (HodgeTurn2BDelsarte): divisorial-paired triples falsely claimed non-divisorial codim-2
theorem pf12_t2b_divisorial_pair_codim2 :
    HodgeTurn2BDelsarte.checkCodim2FourTriples 44 (1, 6, 37) (43, 38, 7) (5, 9, 30) (39, 35, 14) = true := by
  decide

-- PF13 (HodgeTurn2BDelsarte, P1): singular branching cubic y_0^3 + y_0*y_1^2 + y_0*y_2^2
-- (singular at (0 : 1 : i); col 0 has in-degree 2 > 1) MUST be rejected as non-smooth
theorem pf13_t2b_singular_branching_delsarte :
    HodgeTurn2BDelsarte.checkSmoothOrdinaryDelsarte [[3, 0, 0], [1, 2, 0], [1, 0, 2]] = true := by
  decide

end HodgeCorpusPlantedFail
