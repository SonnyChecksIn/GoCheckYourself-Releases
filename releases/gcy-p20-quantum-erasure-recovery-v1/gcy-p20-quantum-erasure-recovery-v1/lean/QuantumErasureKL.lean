import QuantumErasureData

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace QuantumErasure

theorem scaled_isometry_entries :
    ∀ i k : Logical, mul (transpose W) W i k = if i = k then 2 else 0 := by
  decide

theorem scaled_isometry :
    mul (transpose W) W = fun i k => if i = k then 2 else 0 := by
  funext i k
  exact scaled_isometry_entries i k

theorem erasure_complete_entries :
    ∀ (j : Fin 4) (r s : Physical),
      sumFin (fun b : Logical =>
        mul (transpose (erasureKraus j b)) (erasureKraus j b) r s) =
      eye 16 r s := by
  decide

theorem all_knill_laflamme_entries :
    ∀ (j : Fin 4) (a b i k : Logical),
      mul (mul (transpose W) (localUnit j a b)) W i k =
        if a = b ∧ i = k then 1 else 0 := by
  decide

theorem all_knill_laflamme (j : Fin 4) (a b : Logical) :
    mul (mul (transpose W) (localUnit j a b)) W =
      fun i k => if a = b ∧ i = k then 1 else 0 := by
  funext i k
  exact all_knill_laflamme_entries j a b i k

theorem two_erasure_obstruction :
    mul (mul (transpose W) pairProjector02) W 0 0 ≠
      mul (mul (transpose W) pairProjector02) W 1 1 := by
  decide

theorem two_erasure_obstruction_01 :
    mul (mul (transpose W) (pairUnit 0 1 0 0 1 1)) W 0 1 ≠ 0 := by
  decide

theorem two_erasure_obstruction_03 :
    mul (mul (transpose W) (pairUnit 0 3 0 0 0 0)) W 0 0 ≠
      mul (mul (transpose W) (pairUnit 0 3 0 0 0 0)) W 1 1 := by
  decide

theorem two_erasure_obstruction_12 :
    mul (mul (transpose W) (pairUnit 1 2 0 0 0 0)) W 0 0 ≠
      mul (mul (transpose W) (pairUnit 1 2 0 0 0 0)) W 1 1 := by
  decide

theorem two_erasure_obstruction_13 :
    mul (mul (transpose W) (pairUnit 1 3 0 0 0 0)) W 0 0 ≠
      mul (mul (transpose W) (pairUnit 1 3 0 0 0 0)) W 1 1 := by
  decide

theorem two_erasure_obstruction_23 :
    mul (mul (transpose W) (pairUnit 2 3 0 0 1 1)) W 0 1 ≠ 0 := by
  decide

theorem all_six_two_erasure_obstructions :
    ∀ (j k : Fin 4), j.val < k.val →
      ∃ (a1 a2 b1 b2 : Logical),
        let M := mul (mul (transpose W) (pairUnit j k a1 a2 b1 b2)) W
        M 0 0 ≠ M 1 1 ∨ M 0 1 ≠ 0 := by
  decide

theorem wrong_codeword_obstruction :
    mul (mul (transpose wrongW) (localUnit 1 0 0)) wrongW 0 0 ≠
      mul (mul (transpose wrongW) (localUnit 1 0 0)) wrongW 1 1 := by
  decide

end QuantumErasure
