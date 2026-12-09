import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

/- The Protocol. Public restriction, boundary peeling and full-size accounting.
   These lemmas do not formalise the whole probabilistic or proof-size theorem. -/

namespace PublicRecipe

def NAE (x y z : Bool) : Prop := ¬ (x = y ∧ y = z)

def recolour {α : Type*} [DecidableEq α] (a : α → Bool) (v u i : α) : Bool :=
  if i = v then !(a u) else a i

theorem recolour_other {α : Type*} [DecidableEq α]
    (a : α → Bool) (v u i : α) (h : i ≠ v) :
    recolour a v u i = a i := by
  simp [recolour, h]

theorem leaf_edge_extend {α : Type*} [DecidableEq α]
    (a : α → Bool) (v u w : α) (hu : u ≠ v) (hw : w ≠ v) :
    NAE (recolour a v u v) (recolour a v u u) (recolour a v u w) := by
  simp only [recolour, if_pos rfl, if_neg hu, if_neg hw]
  cases h : a u <;> simp [NAE, h]

theorem preserve_other_edge {α : Type*} [DecidableEq α]
    (a : α → Bool) (v u i j k : α)
    (hi : i ≠ v) (hj : j ≠ v) (hk : k ≠ v) :
    NAE (recolour a v u i) (recolour a v u j) (recolour a v u k) ↔
      NAE (a i) (a j) (a k) := by
  simp [recolour, hi, hj, hk]

theorem boundary_count (t vertices boundary : Nat)
    (hexpand : 7 * t < 4 * vertices)
    (hincidence : 2 * vertices ≤ 3 * t + boundary) :
    t < 2 * boundary := by
  omega

theorem full_size_normalisation (N C m k : Nat)
    (hsize : N ≤ C * (m + 1) ^ 6)
    (hthreshold : C * k ^ 6 < N) :
    k < m + 1 := by
  by_contra h
  have hmk : m + 1 ≤ k := by omega
  have hpow : C * (m + 1) ^ 6 ≤ C * k ^ 6 :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left hmk 6)
  omega

theorem identity_not_stifled : ¬ (∀ b : Bool, ∀ x : Bool, x = b) := by
  intro h
  have hh : true = false := h false true
  cases hh

#print axioms recolour_other
#print axioms leaf_edge_extend
#print axioms preserve_other_edge
#print axioms boundary_count
#print axioms full_size_normalisation
#print axioms identity_not_stifled

end PublicRecipe
