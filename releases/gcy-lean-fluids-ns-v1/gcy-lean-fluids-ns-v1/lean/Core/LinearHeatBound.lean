import GrowingRadius
import FiniteComponents

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

theorem capped_linear_heat_bound (ν t r N : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    Real.exp (Real.sqrt (ν*t)*min r N-ν*r^2*t) ≤ Real.exp (1/4) := by
  have hs := Real.sq_sqrt (mul_nonneg hν ht)
  calc
    _ ≤ Real.exp (Real.sqrt (ν*t)*r-(Real.sqrt (ν*t)*r)^2) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left (min_le_left r N) (Real.sqrt_nonneg (ν*t))
      nlinarith
    _ ≤ _ := by simpa only [one_mul,one_pow] using heat_weight_bound 1 (Real.sqrt (ν*t)*r)

theorem weighted_linear_family_bound {G : Type*} (ell : G → ℝ) (c : G → Fin 3 → ℂ)
    (hc : Summable (fun k => componentNorm (c k))) (ν t N : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    let F := fun p : G × Fin 3 => Real.exp (Real.sqrt (ν*t)*min (ell p.1) N)*
      ‖(Real.exp (-ν*(ell p.1)^2*t) : ℂ)*c p.1 p.2‖
    Summable F ∧ (∑' p, F p) ≤ Real.exp (1/4)*(∑' k, componentNorm (c k)) := by
  dsimp only
  have hpair := norm_component_family_summable c hc
  have hp (p : G × Fin 3) :
      Real.exp (Real.sqrt (ν*t)*min (ell p.1) N)*‖(Real.exp (-ν*(ell p.1)^2*t) : ℂ)*c p.1 p.2‖ ≤
      Real.exp (1/4)*‖c p.1 p.2‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add]
    simpa only [neg_mul,sub_eq_add_neg] using
      mul_le_mul_of_nonneg_right (capped_linear_heat_bound ν t (ell p.1) N hν ht) (norm_nonneg (c p.1 p.2))
  have hf := Summable.of_nonneg_of_le (fun p => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    hp (hpair.mul_left (Real.exp (1/4)))
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∑' p : G × Fin 3, Real.exp (1/4)*‖c p.1 p.2‖ := hf.tsum_le_tsum hp (hpair.mul_left _)
    _ = _ := by
      rw [tsum_mul_left,finite_component_family_total (fun k j => ‖c k j‖) (fun k j => norm_nonneg _) hc]
      rfl

#print axioms capped_linear_heat_bound
#print axioms weighted_linear_family_bound
end ForcedBreakdown
