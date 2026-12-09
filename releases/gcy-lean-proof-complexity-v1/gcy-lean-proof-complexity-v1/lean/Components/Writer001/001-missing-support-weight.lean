import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace SupportWeight

theorem distinct_weight_le_record_weight {α : Type*} [DecidableEq α]
    (w : α → ℕ) (records : List α) :
    (∑ s ∈ records.toFinset, w s) ≤ (records.map w).sum := by
  induction records with
  | nil => simp
  | cons a records ih =>
    by_cases h : a ∈ records.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem h]
      simpa using le_trans ih (Nat.le_add_left _ _)
    · simpa [List.toFinset_cons, Finset.sum_insert h] using Nat.add_le_add_left ih (w a)

theorem missing_weight_le_record_weight {α : Type*} [DecidableEq α]
    (w : α → ℕ) (old : Finset α) (records : List α) :
    (∑ s ∈ records.toFinset \ old, w s) ≤ (records.map w).sum := by
  calc
    _ ≤ ∑ s ∈ records.toFinset, w s :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    _ ≤ _ := distinct_weight_le_record_weight w records

#print axioms SupportWeight.distinct_weight_le_record_weight
#print axioms SupportWeight.missing_weight_le_record_weight
end SupportWeight
