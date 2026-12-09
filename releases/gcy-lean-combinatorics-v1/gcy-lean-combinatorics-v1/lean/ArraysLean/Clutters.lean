import ArraysLean.Normalization
import ArraysLean.Reverse

namespace ArraysLean

def Clutter {V : Type*} (G : Finset (Finset V)) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ⊆ B → B ⊆ A

noncomputable def minimize {V : Type*} (G : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact G.filter (fun A => ∀ B ∈ G, B ⊆ A → A ⊆ B)

theorem minimize_correct {V : Type*} (G : Finset (Finset V)) :
    Clutter (minimize G) ∧ (minimize G).card ≤ G.card ∧
    ∀ X, Hits (minimize G) X ↔ Hits G X := by
  classical
  refine ⟨?_, Finset.card_filter_le _ _, ?_⟩
  · intro A hA B hB hAB
    exact (Finset.mem_filter.mp hB).2 A (Finset.mem_filter.mp hA).1 hAB
  · intro X
    constructor
    · intro h A hA
      obtain ⟨B, hBA, hB, hmin⟩ :=
        exists_minimal_le_of_wellFoundedLT (fun B : Finset V => B ∈ G) A hA
      have hm : B ∈ minimize G := by
        simp only [minimize, Finset.mem_filter]
        exact ⟨hB, fun C hC hCB => hmin hC hCB⟩
      obtain ⟨v, hvX, hvB⟩ := h B hm
      exact ⟨v, hvX, hBA hvB⟩
    · intro h A hA
      exact h A (Finset.mem_filter.mp hA).1

theorem transversals_minimize {V : Type*} [Fintype V] (G : Finset (Finset V)) :
    transversals (minimize G) = transversals G := by
  classical
  ext X
  simp only [transversals, Finset.mem_filter, Finset.mem_univ, true_and, MinHit]
  simp only [(minimize_correct G).2.2]

theorem transversals_clutter {V : Type*} [Fintype V] (G : Finset (Finset V)) :
    Clutter (transversals G) := by
  classical
  intro A hA B hB hAB
  have hAM : MinHit G A := by simpa [transversals] using hA
  have hBM : MinHit G B := by simpa [transversals] using hB
  exact hBM.2 A hAB hAM.1

theorem transversals_involution {V : Type*} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (hG : Clutter G) : transversals (transversals G) = G := by
  classical
  ext X
  constructor
  · intro hX
    have hmin : MinHit (transversals G) X := (Finset.mem_filter.mp hX).2
    obtain ⟨A, hA, hAX⟩ := (hits_transversals_iff G X).mp hmin.1
    have hh : Hits (transversals G) A := (hits_transversals_iff G A).mpr ⟨A, hA, le_rfl⟩
    have he : A = X := Finset.Subset.antisymm hAX (hmin.2 A hAX hh)
    exact he ▸ hA
  · intro hX
    have hh : Hits (transversals G) X := (hits_transversals_iff G X).mpr ⟨X, hX, le_rfl⟩
    have hmin : MinHit (transversals G) X := by
      refine ⟨hh, ?_⟩
      intro Y hYX hY
      obtain ⟨A, hA, hAY⟩ := (hits_transversals_iff G Y).mp hY
      exact (hG A hA X hX (hAY.trans hYX)).trans hAY
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin⟩

theorem forward_clutter_reduction {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] (M : R → C → Bool) (r0 : R)
    (hk : 2 ≤ Fintype.card C) (hM : Strength M 2) :
    Clutter (minimize (primal (normalizedFamily M r0))) ∧
    Clutter (badList (normalizedFamily M r0)) ∧
    (Extends M 2 ↔ transversals (minimize (primal (normalizedFamily M r0))) ≠
      badList (normalizedFamily M r0)) ∧
    (minimize (primal (normalizedFamily M r0))).card ≤ 2 * Fintype.card C ∧
    (badList (normalizedFamily M r0)).card ≤ Fintype.card C * (Fintype.card R - 1) := by
  classical
  have hs := normalized_reduction_sizes M r0
  refine ⟨(minimize_correct _).1, ?_, ?_, ?_, hs.2.2⟩
  · intro A hA B hB hAB
    have ha : MinHit (primal (normalizedFamily M r0)) A := (Finset.mem_filter.mp hA).2
    have hb : MinHit (primal (normalizedFamily M r0)) B := (Finset.mem_filter.mp hB).2
    exact hb.2 A hAB ha.1
  · rw [transversals_minimize]
    exact full_forward_reduction M r0 hk hM
  · exact (minimize_correct _).2.1.trans hs.2.1

theorem forward_nonempty_edges {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] (M : R → C → Bool) (r0 : R)
    (hk : 2 ≤ Fintype.card C) (hM : Strength M 2) :
    (∀ T ∈ minimize (primal (normalizedFamily M r0)), T.Nonempty) ∧
    (∀ X ∈ badList (normalizedFamily M r0), X.Nonempty) := by
  classical
  let F := normalizedFamily M r0
  have hnorm : Strength (anchored F) 2 := by
    rw [show F = normalizedFamily M r0 from rfl, normalized_array_eq]
    exact (strength_row_equiv _ (anchorEquiv r0) 2).mpr
      ((strength_flip_iff M (M r0) 2).mpr hM)
  have hp := (anchored_strength_iff F).mp hnorm
  have other (j : C) : ∃ i, i ≠ j := by
    by_contra hn
    have hall : ∀ i, i = j := by simpa using hn
    have hinj : Function.Injective (fun _ : C => ()) := by
      intro a b _
      exact (hall a).trans (hall b).symm
    have hc := Fintype.card_le_of_injective (fun _ : C => ()) hinj
    simp only [Fintype.card_unique] at hc
    omega
  constructor
  · intro T hT
    have hraw : T ∈ primal F := by
      change T ∈ minimize (primal F) at hT
      simp only [minimize, Finset.mem_filter] at hT
      exact hT.1
    simp only [primal, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hraw
    rcases hraw with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨i, hij⟩ := other j
      obtain ⟨v, hv, _⟩ := (hp j i (Ne.symm hij)).1
      exact ⟨v, hv⟩
    · obtain ⟨i, hij⟩ := other j
      obtain ⟨v, _, hv⟩ := (hp i j hij).2
      exact ⟨v, by simpa using hv⟩
  · intro X hX
    have hm : MinHit (primal F) X := (Finset.mem_filter.mp hX).2
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C)
    obtain ⟨v, hv, _⟩ := hm.1 (F j) (by simp [primal])
    exact ⟨v, hv⟩

end ArraysLean
