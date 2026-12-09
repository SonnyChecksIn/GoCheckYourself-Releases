import WeightedConvolution
import Mathlib.Analysis.PSeries

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

def integerDecay (n : ℤ) : ℝ := 1/(1+(n : ℝ)^2)

theorem integerDecay_summable : Summable integerDecay := by
  have hs : Summable (fun n : ℤ => 1/(n : ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hh : ∀ᶠ n : ℤ in Filter.cofinite,
      (if n=0 then (1:ℝ) else 1/(n:ℝ)^2) = 1/(n:ℝ)^2 := by
    filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with n hn
    simp [hn]
  have hs' := (summable_congr_cofinite hh).mpr hs
  apply Summable.of_nonneg_of_le (fun n => by dsimp [integerDecay]; positivity) _ hs'
  intro n
  by_cases hn : n=0
  · subst n; simp [integerDecay]
  · simp only [hn,ite_false]
    exact one_div_le_one_div_of_le (by exact sq_pos_of_ne_zero (by exact_mod_cast hn))
      (by nlinarith : (n:ℝ)^2 ≤ 1+(n:ℝ)^2)

def threeCoordinates : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) where
  toFun k := (k 0,k 1,k 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv := by intro k; funext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨a,b,c⟩; rfl

theorem three_coordinate_decay_summable :
    Summable (fun k : Fin 3 → ℤ => integerDecay (k 0)*integerDecay (k 1)*integerDecay (k 2)) := by
  have h0 : ∀ n : ℤ, 0 ≤ integerDecay n := by intro n; dsimp [integerDecay]; positivity
  have hpair := integerDecay_summable.mul_of_nonneg integerDecay_summable h0 h0
  have hp0 : ∀ p : ℤ × ℤ, 0 ≤ integerDecay p.1*integerDecay p.2 :=
    fun p => mul_nonneg (h0 _) (h0 _)
  have htriple := integerDecay_summable.mul_of_nonneg hpair h0 hp0
  have hh := htriple.comp_injective threeCoordinates.injective
  change Summable (fun k : Fin 3 → ℤ =>
    integerDecay (k 0)*(integerDecay (k 1)*integerDecay (k 2))) at hh
  simpa only [mul_assoc] using hh

theorem summable_of_product_decay {f : (Fin 3 → ℤ) → ℝ} (C : ℝ)
    (hf : ∀ k, 0 ≤ f k)
    (hb : ∀ k, f k ≤ C*(integerDecay (k 0)*integerDecay (k 1)*integerDecay (k 2))) :
    Summable f :=
  Summable.of_nonneg_of_le hf hb (three_coordinate_decay_summable.mul_left C)

#print axioms integerDecay_summable
#print axioms threeCoordinates
#print axioms three_coordinate_decay_summable
#print axioms summable_of_product_decay
end ForcedBreakdown
