import ArraysLean.Clutters

namespace ArraysLean

def LocalPair {V : Type*} (G H : Finset (Finset V)) : Prop :=
  G.Nonempty ∧ H.Nonempty ∧ (∀ A ∈ G, MinHit H A) ∧ (∀ B ∈ H, MinHit G B)

theorem dual_implies_local {V : Type*} [Fintype V] [DecidableEq V]
    (G H : Finset (Finset V)) (hGC : Clutter G)
    (hGE : ∀ A ∈ G, A.Nonempty) (hHE : ∀ B ∈ H, B.Nonempty)
    (heq : transversals G = H) : LocalPair G H := by
  classical
  have hGn : G.Nonempty := by
    by_contra hn
    have hzero : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hm : MinHit G ∅ := by
      subst G
      exact ⟨by simp [Hits], fun Y _ _ => Finset.empty_subset Y⟩
    have hh : ∅ ∈ H := heq ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    exact Finset.not_nonempty_empty (hHE _ hh)
  have hHn : H.Nonempty := by
    have hu : Hits G Finset.univ := by
      intro A hA
      obtain ⟨v, hv⟩ := hGE A hA
      exact ⟨v, Finset.mem_univ _, hv⟩
    obtain ⟨Y, _, hY⟩ := minimal_hit_subset G Finset.univ hu
    exact ⟨Y, heq ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩)⟩
  have hg : G = transversals H := by
    rw [← heq, transversals_involution G hGC]
  refine ⟨hGn, hHn, ?_, ?_⟩
  · intro A hA
    have hm : A ∈ transversals H := hg ▸ hA
    exact (Finset.mem_filter.mp hm).2
  · intro B hB
    have hm : B ∈ transversals G := heq.symm ▸ hB
    exact (Finset.mem_filter.mp hm).2

def fixedYes : (Bool × Bool) → Bool → Bool := fun r j => if j then r.2 else r.1

theorem fixed_yes_correct : Strength fixedYes 2 ∧ Extends fixedYes 2 := by
  have hm : Strength fixedYes 2 := by
    intro S _ x
    refine ⟨(x false, x true), ?_⟩
    intro j _
    cases j <;> rfl
  refine ⟨hm, ⟨fun r => Bool.xor r.1 r.2, (class_lemma _ _ 1 hm).mpr ?_⟩⟩
  intro S hS x b
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS
  cases j
  · refine ⟨(x false, Bool.xor (x false) b), ?_, ?_⟩
    · simp [fixedYes]
    · cases h : x false <;> cases b <;> rfl
  · refine ⟨(Bool.xor b (x true), x true), ?_, ?_⟩
    · simp [fixedYes]
    · cases h : x true <;> cases b <;> rfl

structure FiniteTable where
  Row : Type
  Col : Type
  rowFinite : Fintype Row
  colFinite : Fintype Col
  entry : Row → Col → Bool

attribute [instance] FiniteTable.rowFinite FiniteTable.colFinite

noncomputable def reverseTable {V : Type} [Fintype V] [DecidableEq V]
    (G H : Finset (Finset V)) : FiniteTable := by
  classical
  exact if LocalPair G H then {
    Row := Option (V ⊕ Bool)
    Col := Option (Edge G ⊕ Edge H)
    rowFinite := inferInstance
    colFinite := inferInstance
    entry := anchored (symFamily G H)
  } else {
    Row := Bool × Bool
    Col := Bool
    rowFinite := inferInstance
    colFinite := inferInstance
    entry := fixedYes
  }

def ReductionCorrect (A : FiniteTable) (answer : Prop) : Prop :=
  Strength A.entry 2 ∧ (Extends A.entry 2 ↔ answer)

theorem total_reverse_correct {V : Type} [Fintype V] [DecidableEq V]
    (G H : Finset (Finset V)) (hGC : Clutter G)
    (hGE : ∀ A ∈ G, A.Nonempty) (hHE : ∀ B ∈ H, B.Nonempty) :
    ReductionCorrect (reverseTable G H) (transversals G ≠ H) := by
  classical
  unfold reverseTable
  split
  next hl =>
    exact reverse_reduction G H hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
  next hl =>
    have hn : transversals G ≠ H := fun heq => hl (dual_implies_local G H hGC hGE hHE heq)
    exact ⟨fixed_yes_correct.1, ⟨fun _ => hn, fun _ => fixed_yes_correct.2⟩⟩

theorem total_reverse_sizes {V : Type} [Fintype V] [DecidableEq V]
    (G H : Finset (Finset V)) :
    Fintype.card (reverseTable G H).Row ≤ Fintype.card V + 4 ∧
    Fintype.card (reverseTable G H).Col ≤ G.card + H.card + 2 ∧
    Fintype.card (reverseTable G H).Row * Fintype.card (reverseTable G H).Col ≤
      (Fintype.card V + 4) * (G.card + H.card + 2) := by
  classical
  have hR : Fintype.card (reverseTable G H).Row ≤ Fintype.card V + 4 := by
    by_cases hl : LocalPair G H
    · simp [reverseTable, hl, Fintype.card_option, Fintype.card_sum, Fintype.card_bool]
    · simp [reverseTable, hl, Fintype.card_prod, Fintype.card_bool]
  have hC : Fintype.card (reverseTable G H).Col ≤ G.card + H.card + 2 := by
    by_cases hl : LocalPair G H
    · simp [reverseTable, hl, Fintype.card_option, Fintype.card_sum]
    · simp [reverseTable, hl, Fintype.card_bool]
  exact ⟨hR, hC, Nat.mul_le_mul hR hC⟩

theorem reverse_promise_sizes {V : Type} [Fintype V] [DecidableEq V]
    (G H : Finset (Finset V)) :
    4 ≤ Fintype.card (reverseTable G H).Row ∧
    2 ≤ Fintype.card (reverseTable G H).Col := by
  classical
  by_cases hl : LocalPair G H
  · obtain ⟨A, hA⟩ := hl.1
    obtain ⟨B, hB⟩ := hl.2.1
    obtain ⟨v, _, _⟩ := (hl.2.2.1 A hA).1 B hB
    have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hg := Finset.card_pos.mpr hl.1
    have hh := Finset.card_pos.mpr hl.2.1
    simp only [reverseTable, if_pos hl, Fintype.card_option, Fintype.card_sum,
      Fintype.card_bool, Fintype.card_coe]
    omega
  · simp [reverseTable, hl, Fintype.card_prod, Fintype.card_bool]

end ArraysLean
