import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace RankedReuse
variable {α : Type*} [DecidableEq α]

inductive Derives (seed : α → Prop) (rule : Finset α → α → Prop) : α → Prop
  | leaf {s} : seed s → Derives seed rule s
  | step {s} (premises : Finset α) : rule premises s →
      (∀ p ∈ premises, Derives seed rule p) → Derives seed rule s

theorem ranked_pool_sound (seed : α → Prop) (rule : Finset α → α → Prop)
    (U : Finset α) (rank : α → ℕ)
    (hw : ∀ s ∈ U, seed s ∨ ∃ P, rule P s ∧ P ⊆ U ∧
      ∀ p ∈ P, rank p < rank s) : ∀ s ∈ U, Derives seed rule s := by
  have hgen : ∀ n, ∀ s ∈ U, rank s = n → Derives seed rule s := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs he
      rcases hw s hs with hseed | ⟨P,hr,hP,hlt⟩
      · exact Derives.leaf hseed
      · apply Derives.step P hr
        intro p hp
        exact ih (rank p) (by rw [← he]; exact hlt p hp) p (hP hp) rfl
  intro s hs
  exact hgen (rank s) s hs rfl

theorem pool_weight_bound (U old extra : Finset α) (w : α → ℕ) (T : ℕ)
    (hU : U ⊆ old ∪ extra) (hold : (∑ s ∈ old, w s) ≤ T) :
    (∑ s ∈ U, w s) ≤ T + (∑ s ∈ extra \ old, w s) := by
  have heq : old ∪ extra = old ∪ (extra \ old) := by ext s; simp
  have hd : Disjoint old (extra \ old) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    exact (Finset.mem_sdiff.mp ht).2 hs
  calc
    (∑ s ∈ U, w s) ≤ ∑ s ∈ old ∪ extra, w s := Finset.sum_le_sum_of_subset hU
    _ = (∑ s ∈ old, w s) + (∑ s ∈ extra \ old, w s) := by rw [heq,Finset.sum_union hd]
    _ ≤ _ := Nat.add_le_add_right hold _

#print axioms RankedReuse.ranked_pool_sound
#print axioms RankedReuse.pool_weight_bound
end RankedReuse
