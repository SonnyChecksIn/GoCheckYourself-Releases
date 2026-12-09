import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

                                                
                                                                    
set_option autoImplicit false
namespace LocalizedNecessary

theorem heat_inverse_unique {ι : Type*} (h a b r : ι → ℝ)
    (hh : ∀ i, 0 < h i) (ha : ∀ i, h i * a i = r i)
    (hb : ∀ i, h i * b i = r i) : a = b := by
  funext i
  exact mul_left_cancel₀ (ne_of_gt (hh i)) ((ha i).trans (hb i).symm)

theorem four_count_reindex (s : ℚ) :
    (2*((s^2-1)/2)+1) *
      (8*((s^2-1)/2)^2+8*((s^2-1)/2)+3)/3 = (2*s^6+s^2)/3 := by
  ring

theorem fifth_count_reindex (s : ℚ) :
    (115*((s^2-1)/2)^4+230*((s^2-1)/2)^3+
      185*((s^2-1)/2)^2+70*((s^2-1)/2)+12)/12 =
        (115*s^8+50*s^4+27)/192 := by ring

theorem fourth_count_lower (s : ℝ) :
    (2:ℝ)/3*s^6 ≤ (2*s^6+s^2)/3 := by nlinarith [sq_nonneg s]

theorem fifth_count_lower (s : ℝ) :
    s^8/2 ≤ (115*s^8+50*s^4+27)/192 := by
  have h4 : 0 ≤ s^4 := by positivity
  have h8 : 0 ≤ s^8 := by positivity
  nlinarith

noncomputable def w5 (k : ℝ) : ℝ :=
    12216367/696846150 + (40338941/696846150)*k +
      (91819723/232282050)*k^2 + (6835479461/2090538450)*k^3

theorem fifth_seed_positive (k : ℝ) (hk : 0 ≤ k) : 0 < w5 k := by
  unfold w5
  positivity

theorem quintic_dominance (s b c A : ℝ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hc : 0 < c) (hA : 1 ≤ A) (hbound : s+b < c*A) :
    s*A^2+b*A^4 < c*A^5 := by
  have hAp : 0 < A := by linarith
  have h2 : 1 ≤ A^2 := by nlinarith [sq_nonneg (A-1)]
  have h24 : A^2 ≤ A^4 := by nlinarith [sq_nonneg (A^2-1)]
  have hsum : s*A^2+b*A^4 ≤ (s+b)*A^4 := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr h24)]
  have hmul := mul_lt_mul_of_pos_right hbound (pow_pos hAp 4)
  nlinarith

#print axioms heat_inverse_unique
#print axioms four_count_reindex
#print axioms fifth_count_reindex
#print axioms fourth_count_lower
#print axioms fifth_count_lower
#print axioms fifth_seed_positive
#print axioms quintic_dominance
end LocalizedNecessary
