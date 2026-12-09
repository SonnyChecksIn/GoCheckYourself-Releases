import HeatSmoothing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

def fourierDot (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) : ℂ :=
  ∑ i, (k i : ℂ)*v i

def squaredLength (k : Fin 3 → ℝ) : ℝ := ∑ i, (k i)^2

def fourierProject (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  v j-(k j : ℂ)/(squaredLength k : ℂ)*fourierDot k v

def componentNorm (v : Fin 3 → ℂ) : ℝ := ∑ i, ‖v i‖

theorem fourierProject_of_divergence_zero (k : Fin 3 → ℝ) (v : Fin 3 → ℂ)
    (hv : fourierDot k v = 0) : fourierProject k v = v := by
  funext j
  simp [fourierProject,hv]

theorem fourierDot_gradient (k : Fin 3 → ℝ) (z : ℂ) :
    fourierDot k (fun i => (k i : ℂ)*z) = (squaredLength k : ℂ)*z := by
  simp only [fourierDot,squaredLength,Complex.ofReal_sum,Complex.ofReal_pow]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fourierProject_gradient (k : Fin 3 → ℝ) (hk : squaredLength k ≠ 0) (z : ℂ) :
    fourierProject k (fun i => (k i : ℂ)*z) = 0 := by
  have hkc : (squaredLength k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  funext j
  simp only [fourierProject,fourierDot_gradient,Pi.zero_apply]
  field_simp
  ring

theorem fourierDot_norm_le (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) (r : ℝ)
    (hkr : ∀ i, |k i| ≤ r) : ‖fourierDot k v‖ ≤ r*componentNorm v := by
  calc
    _ ≤ ∑ i, ‖(k i : ℂ)*v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, r*‖v i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hkr i) (norm_nonneg _)
    _ = _ := by simp only [componentNorm,Finset.mul_sum]

theorem fourierProject_component_bound (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) (r : ℝ)
    (hr : 0 < r) (hkr : ∀ i, |k i| ≤ r) (hks : squaredLength k = r^2)
    (j : Fin 3) : ‖fourierProject k v j‖ ≤ ‖v j‖+componentNorm v := by
  have hcn : 0 ≤ componentNorm v := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hratio : ‖(k j : ℂ)/(squaredLength k : ℂ)‖ ≤ r/r^2 := by
    rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,hks,
      abs_of_pos (sq_pos_of_pos hr)]
    exact div_le_div_of_nonneg_right (hkr j) (sq_nonneg _)
  calc
    _ ≤ ‖v j‖+‖(k j : ℂ)/(squaredLength k : ℂ)*fourierDot k v‖ := norm_sub_le _ _
    _ ≤ ‖v j‖+(r/r^2)*(r*componentNorm v) := by
      rw [norm_mul]
      gcongr
      exact fourierDot_norm_le k v r hkr
    _ = _ := by field_simp

theorem fourierProject_norm_bound (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) (r : ℝ)
    (hr : 0 < r) (hkr : ∀ i, |k i| ≤ r) (hks : squaredLength k = r^2) :
    componentNorm (fourierProject k v) ≤ 4*componentNorm v := by
  calc
    _ ≤ ∑ j, (‖v j‖+componentNorm v) :=
      Finset.sum_le_sum (fun j _ => fourierProject_component_bound k v r hr hkr hks j)
    _ = _ := by simp [Finset.sum_add_distrib,componentNorm]; ring

#print axioms fourierProject_of_divergence_zero
#print axioms fourierDot_gradient
#print axioms fourierProject_gradient
#print axioms fourierDot_norm_le
#print axioms fourierProject_component_bound
#print axioms fourierProject_norm_bound
end ForcedBreakdown
