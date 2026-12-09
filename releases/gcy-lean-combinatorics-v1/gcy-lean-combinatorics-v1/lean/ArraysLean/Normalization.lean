import ArraysLean.Anchored
import Mathlib.Data.Fintype.Option

namespace ArraysLean

def flip {R C : Type*} (M : R → C → Bool) (mask : C → Bool) : R → C → Bool :=
  fun r j => Bool.xor (M r j) (mask j)

theorem strength_flip_iff {R C : Type*} (M : R → C → Bool) (mask : C → Bool)
    (t : ℕ) : Strength (flip M mask) t ↔ Strength M t := by
  have invol : ∀ a b : Bool, Bool.xor (Bool.xor a b) b = a := by decide
  have forward (A : R → C → Bool) (h : Strength A t) : Strength (flip A mask) t := by
    intro S hS x
    obtain ⟨r, hr⟩ := h S hS (fun j => Bool.xor (x j) (mask j))
    exact ⟨r, fun j hj => by rw [flip, hr j hj, invol]⟩
  constructor
  · intro h
    have he : flip (flip M mask) mask = M := by
      funext r j
      exact invol _ _
    exact he ▸ forward _ h
  · exact forward M

theorem extension_flip_iff {R C : Type*} (M : R → C → Bool) (mask : C → Bool)
    (t : ℕ) : Extends (flip M mask) t ↔ Extends M t := by
  unfold Extends
  apply exists_congr
  intro c
  have he : append (flip M mask) c =
      flip (append M c) (fun j => j.elim false mask) := by
    funext r j
    cases j <;> simp [append, flip]
  rw [he, strength_flip_iff]

theorem strength_row_equiv {R R' C : Type*} (M : R → C → Bool) (e : R' ≃ R)
    (t : ℕ) : Strength (fun r => M (e r)) t ↔ Strength M t := by
  constructor
  · intro h S hS x
    obtain ⟨r, hr⟩ := h S hS x
    exact ⟨e r, hr⟩
  · intro h S hS x
    obtain ⟨r, hr⟩ := h S hS x
    exact ⟨e.symm r, by simpa using hr⟩

theorem extension_row_equiv {R R' C : Type*} (M : R → C → Bool) (e : R' ≃ R)
    (t : ℕ) : Extends (fun r => M (e r)) t ↔ Extends M t := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun r => c (e.symm r), ?_⟩
    have he : (fun r => append M (fun r => c (e.symm r)) (e r)) =
        append (fun r => M (e r)) c := by
      funext r j
      cases j <;> simp [append]
    apply (strength_row_equiv _ e t).mp
    exact he.symm ▸ hc
  · rintro ⟨c, hc⟩
    exact ⟨fun r => c (e r), (strength_row_equiv (append M c) e t).mpr hc⟩

noncomputable def anchorEquiv {R : Type*} (r0 : R) : Option {r : R // r ≠ r0} ≃ R := by
  classical
  exact {
    toFun := fun r => r.elim r0 Subtype.val
    invFun := fun r => if h : r = r0 then none else some ⟨r, h⟩
    left_inv := by
      intro r
      cases r with
      | none => simp
      | some r => simp [r.property]
    right_inv := by
      intro r
      dsimp
      split
      next h => exact h.symm
      next => rfl }

noncomputable def normalizedFamily {R C : Type*} [Fintype R]
    (M : R → C → Bool) (r0 : R) : C → Finset {r : R // r ≠ r0} := by
  classical
  exact fun j => Finset.univ.filter (fun r => Bool.xor (M r.val j) (M r0 j) = true)

theorem normalized_array_eq {R C : Type*} [Fintype R] [DecidableEq R]
    (M : R → C → Bool) (r0 : R) :
    anchored (normalizedFamily M r0) =
      fun r => flip M (M r0) (anchorEquiv r0 r) := by
  classical
  funext r j
  cases r with
  | none => simp [anchored, anchorEquiv, flip]
  | some r =>
    cases hi : M r.val j <;> cases hj : M r0 j <;>
      simp [anchored, normalizedFamily, anchorEquiv, flip, hi, hj]

theorem full_forward_reduction {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] (M : R → C → Bool) (r0 : R)
    (hk : 2 ≤ Fintype.card C) (hM : Strength M 2) :
    Extends M 2 ↔
      transversals (primal (normalizedFamily M r0)) ≠ badList (normalizedFamily M r0) := by
  classical
  have hnorm : Strength (anchored (normalizedFamily M r0)) 2 := by
    rw [normalized_array_eq]
    exact (strength_row_equiv _ (anchorEquiv r0) 2).mpr
      ((strength_flip_iff M (M r0) 2).mpr hM)
  have hext : Extends (anchored (normalizedFamily M r0)) 2 ↔ Extends M 2 := by
    rw [normalized_array_eq, extension_row_equiv, extension_flip_iff]
  exact hext.symm.trans (anchored_forward_reduction _ hk hnorm)

theorem normalized_reduction_sizes {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] (M : R → C → Bool) (r0 : R) :
    Fintype.card {r : R // r ≠ r0} = Fintype.card R - 1 ∧
    (primal (normalizedFamily M r0)).card ≤ 2 * Fintype.card C ∧
    (badList (normalizedFamily M r0)).card ≤ Fintype.card C * (Fintype.card R - 1) := by
  classical
  have hc : Fintype.card {r : R // r ≠ r0} = Fintype.card R - 1 := by
    simpa using Fintype.card_subtype_compl (fun r : R => r = r0)
  have hs := forward_size_bounds (normalizedFamily M r0)
  exact ⟨hc, hs.1, hc ▸ hs.2⟩

end ArraysLean
