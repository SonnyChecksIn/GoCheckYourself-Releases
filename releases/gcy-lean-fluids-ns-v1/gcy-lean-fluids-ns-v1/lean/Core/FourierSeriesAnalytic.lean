import ExponentialSeries
import ZeroMode
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section
open Set
open scoped BigOperators NNReal ENNReal Topology InnerProductSpace
namespace ReconstructionAttempt
open ZeroModeAttempt
abbrev Space := EuclideanSpace ℝ (Fin 3)

def characterLinear (k : Frequency) : Space →L[ℝ] ℂ :=
  (((2*Real.pi : ℝ) : ℂ)*Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (wave k)))

theorem characterLinear_apply (k : Frequency) (x : Space) :
    characterLinear k x = ((2*Real.pi*⟪wave k,x⟫_ℝ : ℝ) : ℂ)*Complex.I := by
  simp only [characterLinear,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,innerSL_apply_apply,smul_eq_mul]
  push_cast
  ring

theorem characterLinear_norm_le (k : Frequency) :
    ‖characterLinear k‖ ≤ 2*Real.pi*modeRadius k := by
  apply (characterLinear k).opNorm_le_bound
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (norm_nonneg (wave k)))
  intro x
  rw [characterLinear_apply,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)*Real.pi)]
  have hi := abs_real_inner_le_norm (wave k) x
  nlinarith [Real.pi_pos]

theorem character_exp_unit_norm (k : Frequency) (x : Space) :
    ‖Complex.exp (characterLinear k x)‖ = 1 := by
  rw [characterLinear_apply]
  exact Complex.norm_exp_ofReal_mul_I _

theorem fourier_series_analytic (b : Frequency → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : Summable (fun k => Real.exp (ρ*modeRadius k)*‖b k‖)) :
    AnalyticOnNhd ℝ (fun y : Space => ∑' k, b k*Complex.exp (characterLinear k y)) univ := by
  let r : ℝ≥0 := ⟨ρ/(4*Real.pi),by positivity⟩
  have hr : 0 < r := by change 0 < ρ/(4*Real.pi); positivity
  have hscale (k : Frequency) : 2*(r:ℝ)*‖characterLinear k‖ ≤ ρ*modeRadius k := by
    calc
      _ ≤ 2*(r:ℝ)*(2*Real.pi*modeRadius k) :=
        mul_le_mul_of_nonneg_left (characterLinear_norm_le k) (by positivity)
      _ = _ := by change 2*(ρ/(4*Real.pi))*(2*Real.pi*modeRadius k) = _; field_simp; ring
  have hweighted : Summable (fun k => ‖b k‖*Real.exp (2*(r:ℝ)*‖characterLinear k‖)) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ hb
    intro k
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hscale k)) (norm_nonneg (b k))
    simpa only [mul_comm] using h
  intro x _
  exact analyticAt_exponential_series b characterLinear x r hr (fun k => character_exp_unit_norm k x) hweighted

#print axioms characterLinear_apply
#print axioms characterLinear_norm_le
#print axioms character_exp_unit_norm
#print axioms fourier_series_analytic
end ReconstructionAttempt
