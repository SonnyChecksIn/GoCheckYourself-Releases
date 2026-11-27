/-
  CoveringArrayCAN4Cert_planted_fail.lean
  Mandatory planted negative controls for CoveringArrayCAN4Cert.lean (all 3 test real
  non-trivial covering-array mutations; zero tautological constant checks):
    1. Flips bit `(row 0, col 0)` of certified `CA(24; 4, 12, 2)`.
    2. Flips bit `(row 55, col 10)` of `public_k348_N170_slice12` — matching the exact
       single-bit mutation in `certificates/can4/controls/k348-N170_one_flip.txt`.
    3. Duplicates column `0` onto column `1` of `public_k382_N174_slice12` — a structural
       duplicated-column mutation destroying mixed patterns on `(0, 1, *, *)`.
  Every false theorem MUST be refuted by Lean 4.34.1 `decide` (`EXIT = 1`).
-/

import CoveringArrayCAN4Cert

namespace CoveringArrayCAN4CertPlantedFail

open CoveringArrayCAN4Cert

def flipBitAt : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | 0, row, c :: rest => (c ^^^ (1 <<< row)) :: rest
  | col + 1, row, c :: rest => c :: flipBitAt col row rest

def dupCol0Onto1 : List Nat → List Nat
  | c0 :: _ :: rest => c0 :: c0 :: rest
  | xs => xs

-- Planted Control 1: flipping (row 0, col 0) in CA(24; 4, 12, 2) preserves coverage (FALSE)
theorem planted_false_1bit_flipped_ca24_12 :
    checkCA4 24 (flipBitAt 0 0 ca24_12_cols) = true := by
  decide

-- Planted Control 2: flipping (row 55, col 10) in k348-N170 slice12 preserves coverage (FALSE)
theorem planted_false_1bit_flipped_k348_slice12 :
    checkCA4 170 (flipBitAt 10 55 public_k348_N170_slice12) = true := by
  decide

-- Planted Control 3: duplicating column 0 onto column 1 in k382-N174 slice12 preserves coverage (FALSE)
theorem planted_false_dupcol_k382_slice12 :
    checkCA4 174 (dupCol0Onto1 public_k382_N174_slice12) = true := by
  decide

end CoveringArrayCAN4CertPlantedFail
