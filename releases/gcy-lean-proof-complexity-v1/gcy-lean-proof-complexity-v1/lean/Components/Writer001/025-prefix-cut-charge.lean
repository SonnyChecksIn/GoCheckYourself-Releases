import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace PrefixCutBudget
variable {ι : Type*} [DecidableEq ι]

theorem sum_cubes_le (s : Finset ι) (w : ι → ℕ) :
    (∑ i ∈ s, (w i)^3) ≤ (∑ i ∈ s, w i)^3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have h1 : 0 ≤ (w a)^2 * (∑ i ∈ s, w i) := Nat.zero_le _
    have h2 : 0 ≤ w a * (∑ i ∈ s, w i)^2 := Nat.zero_le _
    nlinarith

theorem prefix_charge (s : Finset ι) (l : ι → ℕ) (L : ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ l i) (hL : (∑ i ∈ s, l i) ≤ L) :
    (∑ i ∈ s, (l i + 1)^3) ≤ 8 * L^3 := by
  have hpoint : ∀ i ∈ s, (l i + 1)^3 ≤ 8 * (l i)^3 := by
    intro i hi
    have hi1 := hpos i hi
    have hp := Nat.pow_le_pow_left (by omega : l i + 1 ≤ 2 * l i) 3
    simpa [mul_pow] using hp
  calc
    (∑ i ∈ s, (l i + 1)^3) ≤ ∑ i ∈ s, (8 * (l i)^3) := Finset.sum_le_sum hpoint
    _ = 8 * (∑ i ∈ s, (l i)^3) := by rw [Finset.mul_sum]
    _ ≤ 8 * (∑ i ∈ s, l i)^3 := Nat.mul_le_mul_left 8 (sum_cubes_le s l)
    _ ≤ 8 * L^3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hL 3)

theorem input_polynomial_charge (s : Finset ι) (l : ι → ℕ) (K N : ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ l i) (hL : (∑ i ∈ s, l i) ≤ K*(N+1)^4) :
    (∑ i ∈ s, (l i + 1)^3) ≤ 8*K^3*(N+1)^12 := by
  have h := prefix_charge s l (K*(N+1)^4) hpos hL
  simpa [mul_pow,← pow_mul,Nat.mul_assoc] using h

#print axioms PrefixCutBudget.sum_cubes_le
#print axioms PrefixCutBudget.prefix_charge
#print axioms PrefixCutBudget.input_polynomial_charge
end PrefixCutBudget
