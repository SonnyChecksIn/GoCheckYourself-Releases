/-
  EnsFoundationsF2Certified_planted_fail.lean
  Six standalone planted false Lean negative controls for `gcy-p72-ens-foundations-f2-v1`.
  Every theorem below MUST FAIL compilation with kernel `decide` proving the proposition false.
-/

import EnsFoundationsF2Certified

open EnsFoundationsF2Certified

-- Control 1: Falsely claim the 3-variable single-block selector system `(x, y, z)` admits a degree-1 affine completion.
theorem planted_threeVar_has_affine_completion :
    ∃ (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool),
      ∀ x y z : Bool,
        let s := xor (xor (aff3 a0 a1 a2 a3 x y z && x) (aff3 b0 b1 b2 b3 x y z && y))
                     (aff3 c0 c1 c2 c3 x y z && z)
        (x && !s) = false ∧ (y && !s) = false ∧ (z && !s) = false := by
  decide

-- Control 2: Falsely claim the `TwoBit.Three` sharpness witness `tbThreeQ ∈ C_5 \ R_5` omits monomial `7` (`x0 x1 x2`).
theorem planted_tbThree_q_omits_deg3_monomial :
    tbThreeQ.has 7 = false := by
  decide

-- Control 3: Falsely claim the `H_5` degree-2 completion `h5Sigma` for `h5P25` has degree at most `e = 1`.
theorem planted_h5_completion_degree_one :
    checkIsCompletion 24 21 1 h5P25 h5Sigma = true := by
  decide

-- Control 4: Falsely claim the trivial `{0}` functional is a valid degree-3 base design for `smBase`.
theorem planted_trivial_functional_is_smBase_design :
    checkBaseDesignSet 6 3 smBase (MaskSet.mk 1) = true := by
  decide

-- Control 5: Falsely claim the rank-2 `F_2` 3x3 orthogonal-pair count `40/64 = 5/8` is at most `32/64 = 1/2`.
theorem planted_f2_rank2_pair_survival_at_most_half :
    countOrthPairs 2 3 3 [[1, 0, 0], [0, 1, 0], [0, 0, 0]] ≤ 32 := by
  decide

-- Control 6: Falsely claim the `TableDesigns` index gadget `tdIdx s true false` is stifled to `true`.
theorem planted_td_index_stifle_mismatched_data :
    ∀ s : Bool, tdIdx s true false = true := by
  decide
