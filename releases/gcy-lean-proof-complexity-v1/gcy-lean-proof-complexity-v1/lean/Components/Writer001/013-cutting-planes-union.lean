import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace CPResolution
variable {L : Type*} [DecidableEq L]

theorem double_count (C D : Finset L) (w : L → ℤ) :
    (∑ l ∈ C, w l) + (∑ l ∈ D, w l) +
      (∑ l ∈ C \ D, w l) + (∑ l ∈ D \ C, w l) =
      2 * (∑ l ∈ C ∪ D, w l) := by
  have hC := Finset.sum_sdiff (f := w) (Finset.subset_union_left (s₁ := C) (s₂ := D))
  have hD := Finset.sum_sdiff (f := w) (Finset.subset_union_right (s₁ := C) (s₂ := D))
  have eC : (C ∪ D) \ C = D \ C := by ext l; simp; tauto
  have eD : (C ∪ D) \ D = C \ D := by ext l; simp; tauto
  rw [eC] at hC
  rw [eD] at hD
  omega

theorem corrected_union (C D : Finset L) (w : L → ℤ) (z : ℤ)
    (hC : 1 ≤ (∑ l ∈ C, w l) + z)
    (hD : 1 ≤ (∑ l ∈ D, w l) + (1-z))
    (h0 : ∀ l ∈ C ∪ D, 0 ≤ w l) :
    1 ≤ 2 * (∑ l ∈ C ∪ D, w l) := by
  have hc : 0 ≤ ∑ l ∈ C \ D, w l :=
    Finset.sum_nonneg (fun l hl => h0 l (Finset.mem_union_left D (Finset.mem_sdiff.mp hl).1))
  have hd : 0 ≤ ∑ l ∈ D \ C, w l :=
    Finset.sum_nonneg (fun l hl => h0 l (Finset.mem_union_right C (Finset.mem_sdiff.mp hl).1))
  have h := double_count C D w
  omega

theorem integer_half_round (r : ℤ) (h : 1 ≤ 2*r) : 1 ≤ r := by omega

#print axioms CPResolution.double_count
#print axioms CPResolution.corrected_union
#print axioms CPResolution.integer_half_round
end CPResolution
