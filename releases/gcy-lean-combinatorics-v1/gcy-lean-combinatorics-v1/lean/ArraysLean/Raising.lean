import ArraysLean.Core
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

namespace ArraysLean

abbrev Padding (C : Type*) [Fintype C] (t : ℕ) := {Z : Finset C // Z.card ≤ t + 1}

def raised {R C : Type*} [Fintype C] [DecidableEq C] (M : R → C → Bool) (t : ℕ) :
    (R ⊕ (Padding C t × Bool)) → Option C → Bool
  | Sum.inl r, none => false
  | Sum.inl r, some j => M r j
  | Sum.inr _, none => true
  | Sum.inr (z, _), some j => if j ∈ z.val then false else true

theorem raised_strength {R C : Type*} [Fintype C] [DecidableEq C] (M : R → C → Bool)
    (t : ℕ) (hM : Strength M t) : Strength (raised M t) (t + 1) := by
  classical
  intro S hS x
  by_cases hold : none ∈ S ∧ x none = false
  · have hc : S.eraseNone.card = t := by
      rw [Finset.card_eraseNone_of_mem hold.1, hS]
      omega
    obtain ⟨r, hr⟩ := hM S.eraseNone hc (fun j => x (some j))
    refine ⟨Sum.inl r, ?_⟩
    intro j hj
    cases j with
    | none => simpa [raised] using hold.2.symm
    | some j => exact hr j (Finset.mem_eraseNone.mpr hj)
  · let Z := S.eraseNone.filter (fun j => x (some j) = false)
    have hZ : Z.card ≤ t + 1 :=
      (Finset.card_filter_le _ _).trans ((Finset.card_eraseNone_le S).trans (by omega))
    refine ⟨Sum.inr (⟨Z, hZ⟩, false), ?_⟩
    intro j hj
    cases j with
    | none =>
      have hx : x none = true := by
        cases hb : x none
        · exact (hold ⟨hj, hb⟩).elim
        · rfl
      simp [raised, hx]
    | some j =>
      have hmem : j ∈ S.eraseNone := Finset.mem_eraseNone.mpr hj
      cases hb : x (some j) <;> simp [raised, Z, hmem, hb]

theorem raised_extends_iff {R C : Type*} [Fintype C] [DecidableEq C] (M : R → C → Bool)
    (s : ℕ) (hM : Strength M (s + 1)) :
    Extends (raised M (s + 1)) (s + 2) ↔ Extends M (s + 1) := by
  classical
  have hraise := raised_strength M (s + 1) hM
  constructor
  · rintro ⟨d, hd⟩
    have hs := (class_lemma (raised M (s + 1)) d (s + 1) hraise).mp hd
    refine ⟨fun r => d (Sum.inl r), (class_lemma M _ s hM).mpr ?_⟩
    intro S hS x b
    let T : Finset (Option C) := insert none (S.image some)
    have hT : T.card = s + 1 := by
      simp [T, Finset.card_image_of_injective S (Option.some_injective C), hS]
    obtain ⟨r, hr, hb⟩ := hs T hT (fun j => j.elim false x) b
    cases r with
    | inl r =>
      refine ⟨r, ?_, hb⟩
      intro j hj
      exact hr (some j) (by simp [T, hj])
    | inr p =>
      have he := hr none (by simp [T])
      simp [raised] at he
  · rintro ⟨c, hc⟩
    have hs := (class_lemma M c s hM).mp hc
    let d : R ⊕ (Padding C (s + 1) × Bool) → Bool :=
      fun r => Sum.elim c (fun p => p.2) r
    refine ⟨d, (class_lemma (raised M (s + 1)) d (s + 1) hraise).mpr ?_⟩
    intro S hS x b
    by_cases hold : none ∈ S ∧ x none = false
    · have hcS : S.eraseNone.card = s := by
        rw [Finset.card_eraseNone_of_mem hold.1, hS]
        omega
      obtain ⟨r, hr, hb⟩ := hs S.eraseNone hcS (fun j => x (some j)) b
      refine ⟨Sum.inl r, ?_, hb⟩
      intro j hj
      cases j with
      | none => simpa [raised] using hold.2.symm
      | some j => exact hr j (Finset.mem_eraseNone.mpr hj)
    · let Z := S.eraseNone.filter (fun j => x (some j) = false)
      have hZ : Z.card ≤ (s + 1) + 1 :=
        (Finset.card_filter_le _ _).trans ((Finset.card_eraseNone_le S).trans (by omega))
      refine ⟨Sum.inr (⟨Z, hZ⟩, b), ?_, rfl⟩
      intro j hj
      cases j with
      | none =>
        have hx : x none = true := by
          cases hb : x none
          · exact (hold ⟨hj, hb⟩).elim
          · rfl
        simp [raised, hx]
      | some j =>
        have hmem : j ∈ S.eraseNone := Finset.mem_eraseNone.mpr hj
        cases hb : x (some j) <;> simp [raised, Z, hmem, hb]

theorem raised_counts {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C] (t : ℕ) :
    Fintype.card (Option C) = Fintype.card C + 1 ∧
    Fintype.card (R ⊕ (Padding C t × Bool)) =
      Fintype.card R + 2 * Fintype.card (Padding C t) := by
  classical
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  exact ⟨trivial, by omega⟩

end ArraysLean
