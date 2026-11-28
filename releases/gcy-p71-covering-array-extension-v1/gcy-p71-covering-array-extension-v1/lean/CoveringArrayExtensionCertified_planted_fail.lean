/-
  CoveringArrayExtensionCertified_planted_fail.lean
  Six standalone planted false Lean negative controls for `gcy-p71-covering-array-extension-v1`.
  Every theorem below MUST FAIL compilation with kernel `decide` proving the proposition false.
-/

import CoveringArrayExtensionCertified

open CoveringArrayExtensionCertified

-- Control 1: Falsely claim the 1120 independent size-4 subsets at m = 4 (k = 18) fit under the cubic bound 988.
theorem planted_padding_four_satisfies_cubic_ub :
    pad4SelectionCount ≤ (18 * 18 * 18 + 5 * 18 + 6) / 6 := by
  decide

-- Control 2: Falsely claim the size-4 hub row count 18 + 2 * 1120 = 2258 fits under the cubic row bound 1994.
theorem planted_padding_four_row_satisfies_cubic_ub :
    18 + 2 * pad4SelectionCount ≤ (18 * 18 * 18 + 8 * 18 + 6) / 3 := by
  decide

-- Control 3: Falsely claim CA(12; 3, 6, 2) admits a valid splitting column.
theorem planted_ca12_extends_via_backtrack :
    ca12NoValidFrom 12 [] = false := by
  decide

-- Control 4: Falsely claim the 7-line Fano plane admits a 2-coloring splitting every line.
theorem planted_fano_has_nae_coloring :
    (List.range 128).any (fun mask =>
      finAll (fun j : Fin 7 =>
        finAny (fun v : Fin 7 => fanoClauses j v && !((mask >>> v.val) &&& 1 == 1)) &&
        finAny (fun v : Fin 7 => fanoClauses j v && ((mask >>> v.val) &&& 1 == 1)))) = true := by
  decide

-- Control 5: Falsely claim the 4 x 4 identity control `tiny4x4` covers the all-false 4-tuple.
theorem planted_tiny4x4_covers_all_false :
    ∃ r : Fin 4, ∀ i : Fin 4, tiny4x4 r i = false := by
  decide

-- Control 6: Falsely claim the m = 1 hub-row padding count equals 14 (true exact count is 15).
theorem planted_hub_m1_padding_tightened :
    (hubPadList 1).length = 14 := by
  decide
