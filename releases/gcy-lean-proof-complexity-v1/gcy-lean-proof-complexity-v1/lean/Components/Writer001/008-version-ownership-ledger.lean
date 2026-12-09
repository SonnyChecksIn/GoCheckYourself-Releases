import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace VersionLedger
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

theorem version_ownership {ι : Type*} (owners : Finset ι)
    (old primary : ι → ℕ) (versions repairs : ℕ)
    (ha : ∀ v ∈ owners, primary v ≤ old v) :
    (∑ v ∈ owners, primary v) + versions + repairs =
    (∑ v ∈ owners, old v) - (∑ v ∈ owners, (old v - primary v)) +
      versions + repairs := by
  rw [anchor_balance owners old primary ha]

#print axioms VersionLedger.anchor_balance
#print axioms VersionLedger.version_ownership
end VersionLedger
