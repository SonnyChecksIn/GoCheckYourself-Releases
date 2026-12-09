import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Powerset

/- Indexed rows; exact column-set strength. -/
namespace ArraysLean

def Covers {R C : Type*} (M : R → C → Bool) (S : Finset C) (x : C → Bool) : Prop :=
  ∃ r, ∀ j ∈ S, M r j = x j

def Strength {R C : Type*} (M : R → C → Bool) (t : ℕ) : Prop :=
  ∀ S : Finset C, S.card = t → ∀ x : C → Bool, Covers M S x

def append {R C : Type*} (M : R → C → Bool) (c : R → Bool) : R → Option C → Bool :=
  fun r j => j.elim (c r) (M r)

def Splits {R C : Type*} (M : R → C → Bool) (c : R → Bool) (s : ℕ) : Prop :=
  ∀ S : Finset C, S.card = s → ∀ x : C → Bool, ∀ b : Bool,
    ∃ r, (∀ j ∈ S, M r j = x j) ∧ c r = b

def Extends {R C : Type*} (M : R → C → Bool) (t : ℕ) : Prop :=
  ∃ c : R → Bool, Strength (append M c) t

theorem class_lemma {R C : Type*} (M : R → C → Bool) (c : R → Bool) (s : ℕ)
    (hM : Strength M (s + 1)) : Strength (append M c) (s + 1) ↔ Splits M c s := by
  classical
  constructor
  · intro h S hS x b
    let T : Finset (Option C) := insert none (S.image some)
    have hT : T.card = s + 1 := by
      simp [T, Finset.card_image_of_injective S (Option.some_injective C), hS]
    obtain ⟨r, hr⟩ := h T hT (fun j => j.elim b x)
    refine ⟨r, ?_, ?_⟩
    · intro j hj
      exact hr (some j) (by simp [T, hj])
    · exact hr none (by simp [T])
  · intro h S hS x
    by_cases hn : none ∈ S
    · have hc : S.eraseNone.card = s := by
        rw [Finset.card_eraseNone_of_mem hn, hS]
        omega
      obtain ⟨r, hr, hb⟩ := h S.eraseNone hc (fun j => x (some j)) (x none)
      refine ⟨r, ?_⟩
      intro j hj
      cases j with
      | none => exact hb
      | some j => exact hr j (Finset.mem_eraseNone.mpr hj)
    · have hc : S.eraseNone.card = s + 1 := by
        rw [Finset.card_eraseNone_of_not_mem hn, hS]
      obtain ⟨r, hr⟩ := hM S.eraseNone hc (fun j => x (some j))
      refine ⟨r, ?_⟩
      intro j hj
      cases j with
      | none => exact (hn hj).elim
      | some j => exact hr j (Finset.mem_eraseNone.mpr hj)

theorem extension_iff_two_coloring {R C : Type*} (M : R → C → Bool) (s : ℕ)
    (hM : Strength M (s + 1)) : Extends M (s + 1) ↔ ∃ c, Splits M c s := by
  exact exists_congr (fun c => class_lemma M c s hM)

theorem support_criterion {R C : Type*} (M : R → C → Bool) (c : R → Bool)
    (hM : Strength M 4) : Strength (append M c) 4 ↔
      ∀ S : Finset C, S.card = 3 → ∀ x : C → Bool,
        (∃ r, (∀ j ∈ S, M r j = x j) ∧ c r = false) ∧
        (∃ r, (∀ j ∈ S, M r j = x j) ∧ c r = true) := by
  rw [class_lemma M c 3 hM]
  constructor
  · intro h S hS x
    exact ⟨h S hS x false, h S hS x true⟩
  · intro h S hS x b
    cases b
    · exact (h S hS x).1
    · exact (h S hS x).2

theorem strength_mono {R C : Type*} [Fintype C] (M : R → C → Bool)
    {s t : ℕ} (hst : s ≤ t) (hcard : t ≤ Fintype.card C)
    (hM : Strength M t) : Strength M s := by
  classical
  intro S hS x
  obtain ⟨T, hST, _, hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) (by omega : S.card ≤ t) (by simpa using hcard)
  obtain ⟨r, hr⟩ := hM T hT x
  exact ⟨r, fun j hj => hr j (hST hj)⟩

theorem strength_on_small_set {R C : Type*} [Fintype C] (M : R → C → Bool)
    {t : ℕ} (hcard : t ≤ Fintype.card C) (hM : Strength M t)
    (S : Finset C) (hS : S.card ≤ t) (x : C → Bool) : Covers M S x := by
  exact strength_mono M hS hcard hM S rfl x

end ArraysLean
