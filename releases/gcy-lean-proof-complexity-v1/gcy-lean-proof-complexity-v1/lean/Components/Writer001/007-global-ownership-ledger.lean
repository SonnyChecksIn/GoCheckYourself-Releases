import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace OwnerLedger
theorem anchor_balance {ι : Type*} (owners : Finset ι) (old anchor : ι → ℕ)
    (ha : ∀ v ∈ owners, anchor v ≤ old v) :
    (∑ v ∈ owners, anchor v) =
    (∑ v ∈ owners, old v) - (∑ v ∈ owners, (old v - anchor v)) := by
  have h : (∑ v ∈ owners, ((old v - anchor v) + anchor v)) = ∑ v ∈ owners, old v := by
    apply Finset.sum_congr rfl
    intro v hv
    exact Nat.sub_add_cancel (ha v hv)
  rw [Finset.sum_add_distrib] at h
  omega

theorem global_ownership {ι : Type*} (owners : Finset ι)
    (old anchor extra : ι → ℕ) (refund : ℕ)
    (ha : ∀ v ∈ owners, anchor v ≤ old v) :
    ((∑ v ∈ owners, anchor v) + (∑ v ∈ owners, extra v)) - refund =
    (∑ v ∈ owners, old v) - (∑ v ∈ owners, (old v - anchor v)) +
      (∑ v ∈ owners, extra v) - refund := by
  rw [anchor_balance owners old anchor ha]

#print axioms OwnerLedger.anchor_balance
#print axioms OwnerLedger.global_ownership
end OwnerLedger
