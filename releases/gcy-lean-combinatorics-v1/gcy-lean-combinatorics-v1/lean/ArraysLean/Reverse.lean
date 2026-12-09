import ArraysLean.Anchored
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

namespace ArraysLean

theorem hits_transversals_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (X : Finset V) :
    Hits (transversals G) X ↔ ∃ A ∈ G, A ⊆ X := by
  classical
  constructor
  · intro h
    by_contra hn
    have hc : Hits G Xᶜ := by
      intro A hA
      have hns : ¬ A ⊆ X := fun hsub => hn ⟨A, hA, hsub⟩
      obtain ⟨v, hvA, hvX⟩ := Finset.not_subset.mp hns
      exact ⟨v, by simpa using hvX, hvA⟩
    obtain ⟨Y, hYX, hY⟩ := minimal_hit_subset G Xᶜ hc
    have hm : Y ∈ transversals G := by simp [transversals, hY]
    obtain ⟨v, hvX, hvY⟩ := h Y hm
    exact (Finset.mem_compl.mp (hYX hvY)) hvX
  · rintro ⟨A, hA, hAX⟩ Y hY
    have hy : MinHit G Y := by simpa [transversals] using hY
    obtain ⟨v, hvY, hvA⟩ := hy.1 A hA
    exact ⟨v, hAX hvA, hvY⟩

abbrev Edge {V : Type*} (G : Finset (Finset V)) := {T : Finset V // T ∈ G}

def symFamily {V : Type*} [DecidableEq V] (G H : Finset (Finset V)) :
    Option (Edge G ⊕ Edge H) → Finset (V ⊕ Bool)
  | none => {Sum.inr false, Sum.inr true}
  | some (Sum.inl A) => insert (Sum.inr false) (A.val.image Sum.inl)
  | some (Sum.inr B) => insert (Sum.inr true) (B.val.image Sum.inl)

theorem reverse_support_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G H : Finset (Finset V)) (hGn : G.Nonempty)
    (hH : ∀ B ∈ H, MinHit G B) :
    (∃ X, ValidSupport (symFamily G H) X) ↔ transversals G ≠ H := by
  classical
  constructor
  · rintro ⟨X, hX⟩ heq
    let Y := Finset.univ.filter (fun v => Sum.inl v ∈ X)
    have hsplit := hX none
    have hyz : Sum.inr false ∈ X ∨ Sum.inr true ∈ X := by
      obtain ⟨v, hvX, hv⟩ := hsplit.1
      simp only [symFamily, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inl hvX
      · exact Or.inr hvX
    have hnotboth : ¬ (Sum.inr false ∈ X ∧ Sum.inr true ∈ X) := by
      rintro ⟨hy, hz⟩
      obtain ⟨v, hv, hvX⟩ := hsplit.2.1
      simp only [symFamily, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hvX hy
      · exact hvX hz
    rcases hyz with hy | hz
    · have hnz : Sum.inr true ∉ X := fun hz => hnotboth ⟨hy, hz⟩
      have hitH : Hits H Y := by
        intro B hB
        obtain ⟨v, hvX, hv⟩ := (hX (some (Sum.inr ⟨B, hB⟩))).1
        cases v with
        | inl v => exact ⟨v, by simpa [Y] using hvX, by simpa [symFamily] using hv⟩
        | inr b =>
          have hb : b = true := by simpa [symFamily] using hv
          subst b
          exact (hnz hvX).elim
      have hitTr : Hits (transversals G) Y := heq ▸ hitH
      obtain ⟨A, hA, hAY⟩ := (hits_transversals_iff G Y).mp hitTr
      obtain ⟨v, hv, hvX⟩ := (hX (some (Sum.inl ⟨A, hA⟩))).2.1
      cases v with
      | inl v =>
        have hvA : v ∈ A := by simpa [symFamily] using hv
        exact hvX (by simpa [Y] using hAY hvA)
      | inr b =>
        have hb : b = false := by simpa [symFamily] using hv
        subst b
        exact hvX hy
    · have hny : Sum.inr false ∉ X := fun hy => hnotboth ⟨hy, hz⟩
      have hitG : Hits G Y := by
        intro A hA
        obtain ⟨v, hvX, hv⟩ := (hX (some (Sum.inl ⟨A, hA⟩))).1
        cases v with
        | inl v => exact ⟨v, by simpa [Y] using hvX, by simpa [symFamily] using hv⟩
        | inr b =>
          have hb : b = false := by simpa [symFamily] using hv
          subst b
          exact (hny hvX).elim
      obtain ⟨B, hBY, hB⟩ := minimal_hit_subset G Y hitG
      have hm : B ∈ H := heq ▸ (by simp [transversals, hB] : B ∈ transversals G)
      obtain ⟨v, hv, hvX⟩ := (hX (some (Sum.inr ⟨B, hm⟩))).2.1
      cases v with
      | inl v =>
        have hvB : v ∈ B := by simpa [symFamily] using hv
        exact hvX (by simpa [Y] using hBY hvB)
      | inr b =>
        have hb : b = true := by simpa [symFamily] using hv
        subst b
        exact hvX hz
  · intro hneq
    have hsub : H ⊆ transversals G := by
      intro B hB
      simp [transversals, hH B hB]
    obtain ⟨Y, hYT, hYH⟩ : ∃ Y, Y ∈ transversals G ∧ Y ∉ H := by
      by_contra hn
      push_neg at hn
      exact hneq (Finset.Subset.antisymm hn hsub)
    have hY : MinHit G Y := by simpa [transversals] using hYT
    let X : Finset (V ⊕ Bool) := insert (Sum.inr true) (Y.image Sum.inl)
    have hYne : Y.Nonempty := by
      obtain ⟨A, hA⟩ := hGn
      obtain ⟨v, hvY, _⟩ := hY.1 A hA
      exact ⟨v, hvY⟩
    refine ⟨X, ?_⟩
    intro j
    cases j with
    | none =>
      obtain ⟨v, hv⟩ := hYne
      exact ⟨⟨Sum.inr true, by simp [X], by simp [symFamily]⟩,
        ⟨Sum.inr false, by simp [symFamily], by simp [X]⟩,
        ⟨Sum.inl v, by simp [X, hv], by simp [symFamily]⟩⟩
    | some j =>
      cases j with
      | inl A =>
        obtain ⟨v, hvY, hvA⟩ := hY.1 A.val A.property
        exact ⟨⟨Sum.inl v, by simp [X, hvY], by simp [symFamily, hvA]⟩,
          ⟨Sum.inr false, by simp [symFamily], by simp [X]⟩,
          ⟨Sum.inr true, by simp [X], by simp [symFamily]⟩⟩
      | inr B =>
        have hB := hH B.val B.property
        have hBY : ¬ B.val ⊆ Y := by
          intro h
          have he : B.val = Y := Finset.Subset.antisymm h (hY.2 _ h hB.1)
          exact hYH (he ▸ B.property)
        have hYB : ¬ Y ⊆ B.val := by
          intro h
          have he : B.val = Y := Finset.Subset.antisymm (hB.2 _ h hY.1) h
          exact hYH (he ▸ B.property)
        obtain ⟨v, hvB, hvY⟩ := Finset.not_subset.mp hBY
        obtain ⟨w, hwY, hwB⟩ := Finset.not_subset.mp hYB
        exact ⟨⟨Sum.inr true, by simp [X], by simp [symFamily]⟩,
          ⟨Sum.inl v, by simp [symFamily, hvB], by simp [X, hvY]⟩,
          ⟨Sum.inl w, by simp [X, hwY], by simp [symFamily, hwB]⟩⟩

theorem sym_strength {V : Type*} [Fintype V] [DecidableEq V]
    (G H : Finset (Finset V)) (hGn : G.Nonempty) (hHn : H.Nonempty)
    (hG : ∀ A ∈ G, MinHit H A) (hH : ∀ B ∈ H, MinHit G B) :
    Strength (anchored (symFamily G H)) 2 := by
  classical
  have gne (A : Edge G) : A.val.Nonempty := by
    obtain ⟨B, hB⟩ := hHn
    obtain ⟨v, hv, _⟩ := (hG A.val A.property).1 B hB
    exact ⟨v, hv⟩
  have hne (B : Edge H) : B.val.Nonempty := by
    obtain ⟨A, hA⟩ := hGn
    obtain ⟨v, hv, _⟩ := (hH B.val B.property).1 A hA
    exact ⟨v, hv⟩
  have dg (A B : Edge G) (hab : A ≠ B) : ∃ v, v ∈ A.val ∧ v ∉ B.val := by
    apply Finset.not_subset.mp
    intro hsub
    exact hab (Subtype.ext (Finset.Subset.antisymm hsub
      ((hG B.val B.property).2 _ hsub (hG A.val A.property).1)))
  have dh (A B : Edge H) (hab : A ≠ B) : ∃ v, v ∈ A.val ∧ v ∉ B.val := by
    apply Finset.not_subset.mp
    intro hsub
    exact hab (Subtype.ext (Finset.Subset.antisymm hsub
      ((hH B.val B.property).2 _ hsub (hH A.val A.property).1)))
  rw [anchored_strength_iff]
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      cases j with
      | inl A => exact ⟨⟨Sum.inr false, by simp [symFamily], by simp [symFamily]⟩,
          ⟨Sum.inr true, by simp [symFamily], by simp [symFamily]⟩⟩
      | inr B => exact ⟨⟨Sum.inr true, by simp [symFamily], by simp [symFamily]⟩,
          ⟨Sum.inr false, by simp [symFamily], by simp [symFamily]⟩⟩
  | some i =>
    cases i with
    | inl A =>
      cases j with
      | none =>
        obtain ⟨v, hv⟩ := gne A
        exact ⟨⟨Sum.inr false, by simp [symFamily], by simp [symFamily]⟩,
          ⟨Sum.inl v, by simp [symFamily, hv], by simp [symFamily]⟩⟩
      | some j =>
        cases j with
        | inl B =>
          obtain ⟨v, hvA, hvB⟩ := dg A B (fun he => hij (by rw [he]))
          exact ⟨⟨Sum.inr false, by simp [symFamily], by simp [symFamily]⟩,
            ⟨Sum.inl v, by simp [symFamily, hvA], by simp [symFamily, hvB]⟩⟩
        | inr B =>
          obtain ⟨v, hvB, hvA⟩ := (hH B.val B.property).1 A.val A.property
          exact ⟨⟨Sum.inl v, by simp [symFamily, hvA], by simp [symFamily, hvB]⟩,
            ⟨Sum.inr false, by simp [symFamily], by simp [symFamily]⟩⟩
    | inr A =>
      cases j with
      | none =>
        obtain ⟨v, hv⟩ := hne A
        exact ⟨⟨Sum.inr true, by simp [symFamily], by simp [symFamily]⟩,
          ⟨Sum.inl v, by simp [symFamily, hv], by simp [symFamily]⟩⟩
      | some j =>
        cases j with
        | inl B =>
          obtain ⟨v, hvA, hvB⟩ := (hH A.val A.property).1 B.val B.property
          exact ⟨⟨Sum.inl v, by simp [symFamily, hvA], by simp [symFamily, hvB]⟩,
            ⟨Sum.inr true, by simp [symFamily], by simp [symFamily]⟩⟩
        | inr B =>
          obtain ⟨v, hvA, hvB⟩ := dh A B (fun he => hij (by rw [he]))
          exact ⟨⟨Sum.inr true, by simp [symFamily], by simp [symFamily]⟩,
            ⟨Sum.inl v, by simp [symFamily, hvA], by simp [symFamily, hvB]⟩⟩

theorem reverse_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (G H : Finset (Finset V)) (hGn : G.Nonempty) (hHn : H.Nonempty)
    (hG : ∀ A ∈ G, MinHit H A) (hH : ∀ B ∈ H, MinHit G B) :
    Strength (anchored (symFamily G H)) 2 ∧
    (Extends (anchored (symFamily G H)) 2 ↔ transversals G ≠ H) := by
  have hs := sym_strength G H hGn hHn hG hH
  exact ⟨hs, (anchored_extension_iff _ hs).trans (reverse_support_iff G H hGn hH)⟩

theorem reverse_counts {V : Type*} [Fintype V] [DecidableEq V]
    (G H : Finset (Finset V)) :
    Fintype.card (Option (V ⊕ Bool)) = Fintype.card V + 3 ∧
    Fintype.card (Option (Edge G ⊕ Edge H)) = G.card + H.card + 1 := by
  classical
  simp [Fintype.card_option, Fintype.card_sum, Fintype.card_bool, Nat.add_assoc]

end ArraysLean
