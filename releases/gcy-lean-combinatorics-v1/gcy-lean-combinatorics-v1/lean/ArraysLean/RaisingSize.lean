import ArraysLean.Raising
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

namespace ArraysLean

theorem padding_bound (C : Type*) [Fintype C] (t : ℕ) :
    Fintype.card (Padding C t) ≤ (Fintype.card C + 1) ^ (t + 1) := by
  classical
  let enc : Padding C t → (Fin (t + 1) → Option C) := fun Z i =>
    if h : i.val < Z.val.card then some (((Z.val.equivFin).symm ⟨i.val, h⟩).val)
    else none
  have hm (Z : Padding C t) (i : Fin (t + 1)) (x : C)
      (h : enc Z i = some x) : x ∈ Z.val := by
    dsimp [enc] at h
    split at h
    next hi =>
      have he := Option.some_injective C h
      rw [← he]
      exact ((Z.val.equivFin).symm ⟨i.val, hi⟩).property
    next => simp at h
  have he (Z : Padding C t) (x : C) (hx : x ∈ Z.val) :
      ∃ i, enc Z i = some x := by
    let j := Z.val.equivFin ⟨x, hx⟩
    have hj : j.val < t + 1 := lt_of_lt_of_le j.isLt Z.property
    refine ⟨⟨j.val, hj⟩, ?_⟩
    have hlt : j.val < Z.val.card := j.isLt
    dsimp [enc]
    rw [if_pos hlt]
    change some (((Z.val.equivFin).symm j).val) = some x
    simp [j]
  have hinj : Function.Injective enc := by
    intro Z W h
    apply Subtype.ext
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := he Z x hx
      exact hm W i x (by rw [← congrFun h i]; exact hi)
    · intro x hx
      obtain ⟨i, hi⟩ := he W x hx
      exact hm Z i x (by rw [congrFun h i]; exact hi)
  have h := Fintype.card_le_of_injective enc hinj
  simpa [Fintype.card_fun] using h

theorem raised_row_bound {R C : Type*} [Fintype R] [Fintype C] (t : ℕ) :
    Fintype.card (R ⊕ (Padding C t × Bool)) ≤
      Fintype.card R + 2 * (Fintype.card C + 1) ^ (t + 1) := by
  classical
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have h := padding_bound C t
  omega

end ArraysLean
