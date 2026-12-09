import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

                                                
                                                                               
set_option autoImplicit false
open scoped BigOperators
namespace LocalizedCorrection

theorem scalar_square_identity (x c : ℝ) :
    x^2 + 2*x*c + 2*c^2 = x^2/2 + (x+2*c)^2/2 := by ring

theorem scalar_square_lower (x c : ℝ) :
    x^2/2 ≤ x^2 + 2*x*c + 2*c^2 := by
  rw [scalar_square_identity]
  nlinarith [sq_nonneg (x+2*c)]

theorem weighted_square_lower {ι : Type*} (s : Finset ι)
    (w x c : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (x i)^2)/2 ≤
      ∑ i ∈ s, w i * ((x i)^2 + 2*x i*c i + 2*(c i)^2) := by
  have h : ∑ i ∈ s, w i * ((x i)^2/2) ≤
      ∑ i ∈ s, w i * ((x i)^2 + 2*x i*c i + 2*(c i)^2) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (scalar_square_lower (x i) (c i)) (hw i hi)
  simpa only [mul_div_assoc, Finset.sum_div] using h

theorem cancellation_forces_zero (f g : ℝ → ℝ)
    (h : ∀ x : ℝ, 2*f x - (2*x+1)*g x = 0) :
    f (-(1:ℝ)/2) = 0 := by
  have hx := h (-(1:ℝ)/2)
  norm_num at hx
  linarith

theorem no_positive_exact_saturation (f g : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < f x) :
    ¬ (∀ x : ℝ, 2*f x - (2*x+1)*g x = 0) := by
  intro h
  have hz := cancellation_forces_zero f g h
  have hp := hf (-(1:ℝ)/2)
  linarith

noncomputable def j (k : ℝ) : ℝ :=
  (1281513 + 16863783*k + 87612867*k^2 + 184358981*k^3)/2707250

noncomputable def g (k : ℝ) : ℝ :=
  (-327104 - 4445976*k - 20069304*k^2 - 29719432*k^3)/54145

theorem seed_quintic_positive (k : ℝ) (hk : 0 ≤ k) : 0 < j k := by
  unfold j
  positivity

theorem seed_quartic_negative (k : ℝ) (hk : 0 ≤ k) : g k < 0 := by
  have h2 : 0 ≤ k^2 := sq_nonneg k
  have h3 : 0 ≤ k^3 := pow_nonneg hk 3
  unfold g
  nlinarith

#print axioms scalar_square_identity
#print axioms scalar_square_lower
#print axioms weighted_square_lower
#print axioms cancellation_forces_zero
#print axioms no_positive_exact_saturation
#print axioms seed_quintic_positive
#print axioms seed_quartic_negative
end LocalizedCorrection
