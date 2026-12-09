import ArraysLean.Raising
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

namespace ArraysLean

theorem repeated_row_lemma {R C : Type*} (M : R → C → Bool) (s : ℕ)
    (hM : Strength M (s + 1)) (r0 r1 : R) (hne : r0 ≠ r1)
    (heq : ∀ j, M r0 j = M r1 j) :
    Extends M (s + 1) ↔ ∃ c, Strength (append M c) (s + 1) ∧
      c r0 = false ∧ c r1 = true := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let d : R → Bool := fun r => if r = r0 then false else if r = r1 then true else c r
    refine ⟨d, (class_lemma M d s hM).mpr ?_, by simp [d], by simp [d, Ne.symm hne]⟩
    intro S hS x b
    by_cases h0 : ∀ j ∈ S, M r0 j = x j
    · cases b
      · exact ⟨r0, h0, by simp [d]⟩
      · exact ⟨r1, fun j hj => (heq j).symm.trans (h0 j hj), by simp [d, Ne.symm hne]⟩
    · obtain ⟨r, hr, hb⟩ := (class_lemma M c s hM).mp hc S hS x b
      have hn0 : r ≠ r0 := fun h => h0 (h ▸ hr)
      have hn1 : r ≠ r1 := by
        intro h
        apply h0
        intro j hj
        exact (heq j).trans (h ▸ hr j hj)
      exact ⟨r, hr, by simpa [d, hn0, hn1] using hb⟩
  · rintro ⟨c, hc, _, _⟩
    exact ⟨c, hc⟩

theorem outside_column_transfer {R C : Type*} (M : R → C → Bool) (s : ℕ)
    (hM : Strength M (s + 1)) (S : Finset C) (hS : S.card = s)
    (x : C → Bool) (j : C) (hj : j ∉ S) (b : Bool) :
    ∃ r, (∀ z ∈ S, M r z = x z) ∧ M r j = b := by
  classical
  have hT : (insert j S).card = s + 1 := by simp [hj, hS]
  obtain ⟨r, hr⟩ := hM (insert j S) hT (fun z => if z = j then b else x z)
  refine ⟨r, ?_, ?_⟩
  · intro z hz
    have hn : z ≠ j := fun h => hj (h ▸ hz)
    simpa [hn] using hr z (by simp [hz])
  · simpa using hr j (by simp)

theorem uncolorable_classes_cover {R C I : Type*} (M : R → C → Bool) (s : ℕ)
    (hM : Strength M (s + 1)) (S : I → Finset C) (hS : ∀ i, (S i).card = s)
    (x : I → C → Bool)
    (hno : ¬ ∃ c : R → Bool, ∀ i b, ∃ r,
      (∀ z ∈ S i, M r z = x i z) ∧ c r = b) :
    ∀ j, ∃ i, j ∈ S i := by
  classical
  intro j
  by_contra hn
  have hnot : ∀ i, j ∉ S i := by simpa using hn
  apply hno
  refine ⟨fun r => M r j, fun i b => ?_⟩
  exact outside_column_transfer M s hM (S i) (hS i) (x i) j (hnot i) b

theorem uncolorable_class_count {R C I : Type*} [Fintype C] [Fintype I]
    (M : R → C → Bool) (s : ℕ) (hM : Strength M (s + 1))
    (S : I → Finset C) (hS : ∀ i, (S i).card = s) (x : I → C → Bool)
    (hno : ¬ ∃ c : R → Bool, ∀ i b, ∃ r,
      (∀ z ∈ S i, M r z = x i z) ∧ c r = b) :
    Fintype.card C ≤ s * Fintype.card I := by
  classical
  have hcover : (Finset.univ : Finset C) ⊆ Finset.univ.biUnion S := by
    intro j _
    obtain ⟨i, hi⟩ := uncolorable_classes_cover M s hM S hS x hno j
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have h := (Finset.card_le_card hcover).trans (Finset.card_biUnion_le)
  simpa [hS, Nat.mul_comm] using h

end ArraysLean
