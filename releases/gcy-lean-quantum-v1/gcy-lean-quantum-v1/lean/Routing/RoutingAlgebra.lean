import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/- The Protocol. Capture-matrix bookkeeping for the stated routing condition.
   The analytic observability and decay bridge is a written theorem, not encoded here. -/
namespace Routing

def Routes {J : Type*} [DecidableEq J] (q : J → J → ℝ) : Prop :=
  ∀ j l, q j l = if j = l then 1 else 0

theorem routes_iff_diagonal_and_no_cross {J : Type*} [DecidableEq J]
    (q : J → J → ℝ) : Routes q ↔
      (∀ j, q j j = 1) ∧ (∀ j l, j ≠ l → q j l = 0) := by
  constructor
  · intro h
    exact ⟨fun j => by simpa using h j j,
      fun j l hne => by simpa [hne] using h j l⟩
  · rintro ⟨hd, hx⟩ j l
    by_cases h : j = l
    · subst l; simpa using hd j
    · simpa [h] using hx j l h

theorem full_from_balance {J : Type*} [Fintype J] [DecidableEq J]
    (q : J → ℝ) (residual : ℝ) (a : J)
    (balance : (∑ j, q j) + residual = 1)
    (no_cross : ∀ j, j ≠ a → q j = 0)
    (no_residual : residual = 0) : q a = 1 := by
  have hs : (∑ j, q j) = q a := by
    apply Finset.sum_eq_single a
    · intro b _ hba; exact no_cross b hba
    · simp
  rw [hs, no_residual, add_zero] at balance
  exact balance

theorem route_from_balance {J : Type*} [Fintype J] [DecidableEq J]
    (q : J → J → ℝ) (residual : J → ℝ)
    (balance : ∀ l, (∑ j, q j l) + residual l = 1)
    (no_cross : ∀ j l, j ≠ l → q j l = 0)
    (no_residual : ∀ l, residual l = 0) : Routes q := by
  apply (routes_iff_diagonal_and_no_cross q).2
  exact ⟨fun l => full_from_balance (fun j => q j l) (residual l) l
    (balance l) (fun j hj => no_cross j l hj) (no_residual l), no_cross⟩

theorem passive_symmetric_copy_bound (fa fb : ℝ)
    (budget : fa + fb ≤ 1) (symmetric : fa = fb) : fa ≤ 1/2 := by
  linarith

theorem nonorthogonal_overlap_obstruction (s : ℝ)
    (positive : 0 < s) (below_one : s < 1) : s ≠ s*s := by
  nlinarith

theorem disconnected_example : Routes (fun (j l : Fin 2) =>
    if j = l then (1:ℝ) else 0) := by
  intro j l; rfl

#print axioms routes_iff_diagonal_and_no_cross
#print axioms full_from_balance
#print axioms route_from_balance
#print axioms passive_symmetric_copy_bound
#print axioms nonorthogonal_overlap_obstruction
#print axioms disconnected_example
end Routing
