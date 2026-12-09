import ArraysLean.Core
import Mathlib.Order.Minimal
import Mathlib.Data.Fintype.Prod

namespace ArraysLean

def Hits {V : Type*} (F : Finset (Finset V)) (X : Finset V) : Prop :=
  ∀ T ∈ F, ∃ v, v ∈ X ∧ v ∈ T

def MinHit {V : Type*} (F : Finset (Finset V)) (X : Finset V) : Prop :=
  Hits F X ∧ ∀ Y : Finset V, Y ⊆ X → Hits F Y → X ⊆ Y

noncomputable def transversals {V : Type*} [Fintype V] (F : Finset (Finset V)) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter (MinHit F)

def ValidSupport {V C : Type*} (F : C → Finset V) (X : Finset V) : Prop :=
  ∀ j, (∃ v, v ∈ X ∧ v ∈ F j) ∧
    (∃ v, v ∈ F j ∧ v ∉ X) ∧ (∃ v, v ∈ X ∧ v ∉ F j)

noncomputable def primal {V C : Type*} [Fintype V] [Fintype C]
    (F : C → Finset V) : Finset (Finset V) := by
  classical
  exact (Finset.univ.image F) ∪ (Finset.univ.image (fun j => (F j)ᶜ))

noncomputable def badCandidates {V C : Type*} [Fintype V] [Fintype C]
    (F : C → Finset V) : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset (C × V)).filter (fun p => p.2 ∉ F p.1) |>.image
    (fun p => insert p.2 (F p.1))

noncomputable def badList {V C : Type*} [Fintype V] [Fintype C]
    (F : C → Finset V) : Finset (Finset V) := by
  classical
  exact (badCandidates F).filter (MinHit (primal F))

theorem minimal_hit_subset {V : Type*} (G : Finset (Finset V)) (X : Finset V)
    (hX : Hits G X) : ∃ Y, Y ⊆ X ∧ MinHit G Y := by
  obtain ⟨Y, hYX, hY, hmin⟩ := exists_minimal_le_of_wellFoundedLT (Hits G) X hX
  exact ⟨Y, hYX, hY, fun Z hZY hZ => hmin hZ hZY⟩

theorem hits_primal {V C : Type*} [Fintype V] [Fintype C]
    (F : C → Finset V) (X : Finset V) : Hits (primal F) X ↔
    ∀ j, (∃ v, v ∈ X ∧ v ∈ F j) ∧ (∃ v, v ∈ X ∧ v ∉ F j) := by
  classical
  constructor
  · intro h j
    exact ⟨h (F j) (by simp [primal]), by
      simpa using h ((F j)ᶜ) (by simp [primal])⟩
  · intro h T hT
    simp only [primal, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hT
    rcases hT with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (h j).1
    · simpa using (h j).2

theorem forward_nonddual {V C : Type*} [Fintype V] [Fintype C]
    (F : C → Finset V)
    (hcross : ∀ i j, i ≠ j →
      (∃ v, v ∈ F i ∧ v ∈ F j) ∧ (∃ v, v ∈ F i ∧ v ∉ F j))
    (hne : ∀ j, (F j).Nonempty) :
    (∃ X, ValidSupport F X) ↔ transversals (primal F) ≠ badList F := by
  classical
  have candHit (B : Finset V) (hB : B ∈ badCandidates F) : Hits (primal F) B := by
    simp only [badCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hB
    obtain ⟨⟨j, v⟩, hv, rfl⟩ := hB
    rw [hits_primal]
    intro i
    by_cases hij : j = i
    · subst i
      obtain ⟨w, hw⟩ := hne j
      exact ⟨⟨w, by simp [hw], hw⟩, ⟨v, by simp, hv⟩⟩
    · obtain ⟨⟨w, hwj, hwi⟩, ⟨z, hzj, hzi⟩⟩ := hcross j i hij
      exact ⟨⟨w, by simp [hwj], hwi⟩, ⟨z, by simp [hzj], hzi⟩⟩
  have bad_iff (X : Finset V) (hX : MinHit (primal F) X) :
      X ∈ badList F ↔ ∃ j, F j ⊆ X := by
    constructor
    · intro h
      simp only [badList, Finset.mem_filter] at h
      simp only [badCandidates, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at h
      obtain ⟨⟨⟨j, v⟩, hv, he⟩, _⟩ := h
      refine ⟨j, ?_⟩
      rw [← he]
      exact Finset.subset_insert _ _
    · rintro ⟨j, hj⟩
      obtain ⟨v, hvX, hv⟩ := ((hits_primal F X).mp hX.1 j).2
      have hsub : insert v (F j) ⊆ X := Finset.insert_subset hvX hj
      have hc : insert v (F j) ∈ badCandidates F := by
        simp only [badCandidates, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨(j, v), hv, rfl⟩
      have he : insert v (F j) = X := Finset.Subset.antisymm hsub
        (hX.2 _ hsub (candHit _ hc))
      simp only [badList, Finset.mem_filter]
      exact ⟨he ▸ hc, hX⟩
  constructor
  · rintro ⟨X, hX⟩ heq
    have hh : Hits (primal F) X := (hits_primal F X).mpr (fun j =>
      ⟨(hX j).1, (hX j).2.2⟩)
    obtain ⟨Y, hYX, hY⟩ := minimal_hit_subset _ X hh
    have hm : Y ∈ transversals (primal F) := by simp [transversals, hY]
    have hb : Y ∈ badList F := heq ▸ hm
    obtain ⟨j, hj⟩ := (bad_iff Y hY).mp hb
    obtain ⟨v, hv, hnv⟩ := (hX j).2.1
    exact hnv (hYX (hj hv))
  · intro hneq
    have hsub : badList F ⊆ transversals (primal F) := by
      intro X hX
      simp only [badList, Finset.mem_filter] at hX
      simp [transversals, hX.2]
    obtain ⟨X, hm, hb⟩ : ∃ X, X ∈ transversals (primal F) ∧ X ∉ badList F := by
      by_contra hn
      push_neg at hn
      exact hneq (Finset.Subset.antisymm hn hsub)
    have hX : MinHit (primal F) X := by simpa [transversals] using hm
    refine ⟨X, fun j => ?_⟩
    have hh := (hits_primal F X).mp hX.1 j
    have hnsub : ¬ F j ⊆ X := fun h => hb ((bad_iff X hX).mpr ⟨j, h⟩)
    obtain ⟨v, hv, hnv⟩ := Finset.not_subset.mp hnsub
    exact ⟨hh.1, ⟨v, hv, hnv⟩, hh.2⟩

theorem forward_size_bounds {V C : Type*} [Fintype V] [Fintype C]
    (F : C → Finset V) :
    (primal F).card ≤ 2 * Fintype.card C ∧
    (badList F).card ≤ Fintype.card C * Fintype.card V := by
  classical
  constructor
  · unfold primal
    exact (Finset.card_union_le _ _).trans (by
      have h₁ := Finset.card_image_le (s := Finset.univ) (f := F)
      have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun j => (F j)ᶜ)
      simp only [Finset.card_univ] at h₁ h₂
      omega)
  · unfold badList badCandidates
    exact (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans
      ((Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])))

end ArraysLean
