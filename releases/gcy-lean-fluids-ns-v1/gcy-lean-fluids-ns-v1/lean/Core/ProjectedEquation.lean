import FourierProjection

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

theorem fourierProject_add (k : Fin 3 → ℝ) (v w : Fin 3 → ℂ) :
    fourierProject k (v+w) = fourierProject k v+fourierProject k w := by
  funext j
  simp only [fourierProject,fourierDot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem fourierProject_neg (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    fourierProject k (-v) = -fourierProject k v := by
  funext j
  simp [fourierProject,fourierDot,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  ring

theorem fourierProject_sub (k : Fin 3 → ℝ) (v w : Fin 3 → ℂ) :
    fourierProject k (v-w) = fourierProject k v-fourierProject k w := by
  rw [sub_eq_add_neg,fourierProject_add,fourierProject_neg,← sub_eq_add_neg]

theorem fourierProject_smul (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) (z : ℂ) :
    fourierProject k (z • v) = z • fourierProject k v := by
  have heq : fourierDot k (z • v) = z*fourierDot k v := by
    simp only [fourierDot,Pi.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  funext j
  simp only [fourierProject,Pi.smul_apply,smul_eq_mul,heq]
  ring

theorem projected_equation (k : Fin 3 → ℝ) (c dc B : Fin 3 → ℂ) (a q : ℂ)
    (hk : squaredLength k ≠ 0) (hc : fourierDot k c = 0) (hdc : fourierDot k dc = 0)
    (heq : dc = -a • c-B-(fun i => (k i : ℂ)*q)) :
    dc = -a • c-fourierProject k B := by
  have h := congrArg (fourierProject k) heq
  rw [fourierProject_sub,fourierProject_sub,fourierProject_smul,
    fourierProject_of_divergence_zero k dc hdc,
    fourierProject_of_divergence_zero k c hc,
    fourierProject_gradient k hk q,sub_zero] at h
  exact h

theorem componentNorm_smul (z : ℂ) (v : Fin 3 → ℂ) :
    componentNorm (z • v) = ‖z‖*componentNorm v := by
  simp only [componentNorm,Pi.smul_apply,smul_eq_mul,norm_mul,Finset.mul_sum]

theorem componentNorm_single_le (v : Fin 3 → ℂ) (j : Fin 3) :
    ‖v j‖ ≤ componentNorm v :=
  Finset.single_le_sum (fun i _ => norm_nonneg (v i)) (Finset.mem_univ j)

#print axioms fourierProject_add
#print axioms fourierProject_neg
#print axioms fourierProject_sub
#print axioms fourierProject_smul
#print axioms projected_equation
#print axioms componentNorm_smul
#print axioms componentNorm_single_le
end ForcedBreakdown
