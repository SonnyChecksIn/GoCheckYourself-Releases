import ArraysLean.Hypergraph

namespace ArraysLean

def anchored {V C : Type*} [DecidableEq V] (F : C → Finset V) : Option V → C → Bool
  | none, _ => false
  | some v, j => if v ∈ F j then true else false

theorem anchored_extension_iff {V C : Type*} [Fintype V] [DecidableEq V]
    (F : C → Finset V) (hM : Strength (anchored F) 2) :
    Extends (anchored F) 2 ↔ ∃ X, ValidSupport F X := by
  classical
  rw [extension_iff_two_coloring (anchored F) 1 hM]
  constructor
  · rintro ⟨c, hc⟩
    let X := Finset.univ.filter (fun v => c (some v) ≠ c none)
    have hnot : ∀ b : Bool, (!b) ≠ b := by decide
    have get (j : C) (a b : Bool) :
        ∃ r, anchored F r j = a ∧ c r = b := by
      obtain ⟨r, hr, hb⟩ := hc {j} (by simp) (fun _ => a) b
      exact ⟨r, hr j (by simp), hb⟩
    refine ⟨X, fun j => ?_⟩
    have hi : ∃ v, v ∈ X ∧ v ∈ F j := by
      obtain ⟨r, hr, hb⟩ := get j true (!(c none))
      cases r with
      | none => simp [anchored] at hr
      | some v =>
        refine ⟨v, ?_, ?_⟩
        · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hb]
          exact hnot _
        · simpa [anchored] using hr
    have ho : ∃ v, v ∈ F j ∧ v ∉ X := by
      obtain ⟨r, hr, hb⟩ := get j true (c none)
      cases r with
      | none => simp [anchored] at hr
      | some v => exact ⟨v, by simpa [anchored] using hr, by simp [X, hb]⟩
    have he : ∃ v, v ∈ X ∧ v ∉ F j := by
      obtain ⟨r, hr, hb⟩ := get j false (!(c none))
      cases r with
      | none => exact (hnot _ hb.symm).elim
      | some v =>
        refine ⟨v, ?_, ?_⟩
        · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hb]
          exact hnot _
        · simpa [anchored] using hr
    exact ⟨hi, ho, he⟩
  · rintro ⟨X, hX⟩
    let c : Option V → Bool := fun r => r.elim false (fun v => decide (v ∈ X))
    refine ⟨c, ?_⟩
    intro S hS x b
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS
    cases ha : x j <;> cases b
    · exact ⟨none, by simp [anchored, ha], rfl⟩
    · obtain ⟨v, hvX, hvF⟩ := (hX j).2.2
      exact ⟨some v, by simp [anchored, hvF, ha], by simp [c, hvX]⟩
    · obtain ⟨v, hvF, hvX⟩ := (hX j).2.1
      exact ⟨some v, by simp [anchored, hvF, ha], by simp [c, hvX]⟩
    · obtain ⟨v, hvX, hvF⟩ := (hX j).1
      exact ⟨some v, by simp [anchored, hvF, ha], by simp [c, hvX]⟩

theorem anchored_strength_iff {V C : Type*} [DecidableEq V] (F : C → Finset V) :
    Strength (anchored F) 2 ↔ ∀ i j, i ≠ j →
      (∃ v, v ∈ F i ∧ v ∈ F j) ∧ (∃ v, v ∈ F i ∧ v ∉ F j) := by
  classical
  constructor
  · intro h i j hne
    have hs : ({i, j} : Finset C).card = 2 := by simp [hne]
    constructor
    · obtain ⟨r, hr⟩ := h {i, j} hs (fun _ => true)
      cases r with
      | none => simpa [anchored] using hr i (by simp)
      | some v =>
        exact ⟨v, by simpa [anchored] using hr i (by simp),
          by simpa [anchored] using hr j (by simp)⟩
    · obtain ⟨r, hr⟩ := h {i, j} hs (fun z => if z = i then true else false)
      cases r with
      | none => simpa [anchored] using hr i (by simp)
      | some v =>
        exact ⟨v, by simpa [anchored] using hr i (by simp),
          by simpa [anchored, Ne.symm hne] using hr j (by simp)⟩
  · intro h S hS x
    obtain ⟨i, j, hne, rfl⟩ := Finset.card_eq_two.mp hS
    cases hi : x i <;> cases hj : x j
    · exact ⟨none, by simp [anchored, hi, hj]⟩
    · obtain ⟨v, hvj, hvi⟩ := (h j i (Ne.symm hne)).2
      exact ⟨some v, by simp [anchored, hvi, hvj, hi, hj]⟩
    · obtain ⟨v, hvi, hvj⟩ := (h i j hne).2
      exact ⟨some v, by simp [anchored, hvi, hvj, hi, hj]⟩
    · obtain ⟨v, hvi, hvj⟩ := (h i j hne).1
      exact ⟨some v, by simp [anchored, hvi, hvj, hi, hj]⟩

theorem anchored_forward_reduction {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq V] (F : C → Finset V) (hk : 2 ≤ Fintype.card C)
    (hM : Strength (anchored F) 2) :
    Extends (anchored F) 2 ↔ transversals (primal F) ≠ badList F := by
  classical
  rw [anchored_extension_iff F hM]
  apply forward_nonddual F ((anchored_strength_iff F).mp hM)
  intro j
  obtain ⟨r, hr⟩ := strength_on_small_set (anchored F) hk hM {j}
    (by simp) (fun _ => true)
  cases r with
  | none => simpa [anchored] using hr j (by simp)
  | some v => exact ⟨v, by simpa [anchored] using hr j (by simp)⟩

end ArraysLean
