import PowerSeriesSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Set Filter
open scoped BigOperators NNReal ENNReal Topology
namespace ReconstructionAttempt
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def centeredExpSeries (b : ℂ) (L : E →L[ℝ] ℂ) (x : E) : FormalMultilinearSeries ℝ E ℂ :=
  (b*Complex.exp (L x)) • (NormedSpace.expSeries ℝ ℂ).compContinuousLinearMap L

theorem centeredExpSeries_entire (b : ℂ) (L : E →L[ℝ] ℂ) (x : E) :
    HasFPowerSeriesOnBall (fun y => b*Complex.exp (L y)) (centeredExpSeries b L x) x ⊤ := by
  have hb : HasFPowerSeriesOnBall Complex.exp (NormedSpace.expSeries ℝ ℂ) (L 0) ⊤ := by
    simpa [Complex.exp_eq_exp_ℂ,NormedSpace.expSeries_radius_eq_top] using
      (NormedSpace.hasFPowerSeriesOnBall_exp_of_radius_pos (NormedSpace.expSeries_radius_pos ℝ ℂ))
  have hc := hb.compContinuousLinearMap (u := L) (x := (0:E))
  have hc' : HasFPowerSeriesOnBall (Complex.exp ∘ L)
      ((NormedSpace.expSeries ℝ ℂ).compContinuousLinearMap L) 0 ⊤ := by
    simpa [ENNReal.top_div_of_ne_top (enorm_ne_top)] using hc
  have hh := (hc'.const_smul (c := b*Complex.exp (L x))).comp_sub x
  convert hh using 1
  · ext y
    simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_sub,Complex.exp_sub]
    field_simp
  all_goals simp only [centeredExpSeries,zero_add]

theorem centeredExpSeries_norm_bound (b : ℂ) (L : E →L[ℝ] ℂ) (x : E)
    (hphase : ‖Complex.exp (L x)‖ = 1) (n : ℕ) :
    ‖centeredExpSeries b L x n‖ ≤ ‖b‖*((n.factorial : ℝ)⁻¹*‖L‖^n) := by
  have hc := (NormedSpace.expSeries ℝ ℂ n).norm_compContinuousLinearMap_le
    (fun _ : Fin n => L)
  have hn : ‖NormedSpace.expSeries ℝ ℂ n‖ = (n.factorial : ℝ)⁻¹ := by
    simp [NormedSpace.expSeries,norm_smul,ContinuousMultilinearMap.norm_mkPiAlgebraFin]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hn] at hc
  change ‖(b*Complex.exp (L x)) •
    (NormedSpace.expSeries ℝ ℂ n).compContinuousLinearMap (fun _ : Fin n => L)‖ ≤ _
  rw [norm_smul,norm_mul,hphase,mul_one]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg b)

                                                                      
                                                                             
theorem analyticAt_exponential_series
    (b : ι → ℂ) (L : ι → E →L[ℝ] ℂ) (x : E) (r : ℝ≥0) (hr : 0 < r)
    (hphase : ∀ i, ‖Complex.exp (L i x)‖ = 1)
    (hb : Summable (fun i => ‖b i‖*Real.exp (2*(r:ℝ)*‖L i‖))) :
    AnalyticAt ℝ (fun y => ∑' i, b i*Complex.exp (L i y)) x := by
  have hg : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hdom : Summable (fun z : ι × ℕ =>
      (‖b z.1‖*Real.exp (2*(r:ℝ)*‖L z.1‖))*(1/2:ℝ)^z.2) := by
    apply (summable_prod_of_nonneg (f := fun z : ι × ℕ =>
      (‖b z.1‖*Real.exp (2*(r:ℝ)*‖L z.1‖))*(1/2:ℝ)^z.2) (fun z => by positivity)).mpr
    constructor
    · intro i; simpa only [Prod.fst,Prod.snd] using
        hg.mul_left (‖b i‖*Real.exp (2*(r:ℝ)*‖L i‖))
    · simpa only [Prod.fst,Prod.snd,tsum_mul_left] using hb.mul_right (∑' n : ℕ, (1/2:ℝ)^n)
  apply analyticAt_tsum_of_entire_series _ (fun i => centeredExpSeries (b i) (L i) x) x r hr
    (fun i => centeredExpSeries_entire (b i) (L i) x)
  apply Summable.of_nonneg_of_le (fun z => by positivity) _ hdom
  rintro ⟨i,n⟩
  have hid : ‖L i‖^n*(r:ℝ)^n = (2*(r:ℝ)*‖L i‖)^n*(1/2:ℝ)^n := by
    rw [← mul_pow,← mul_pow]
    congr 1
    ring
  calc
    ‖centeredExpSeries (b i) (L i) x n‖*(r:ℝ)^n ≤
        (‖b i‖*((n.factorial:ℝ)⁻¹*‖L i‖^n))*(r:ℝ)^n :=
      mul_le_mul_of_nonneg_right (centeredExpSeries_norm_bound _ _ _ (hphase i) n) (by positivity)
    _ = ‖b i‖*((2*(r:ℝ)*‖L i‖)^n/(n.factorial:ℝ))*(1/2:ℝ)^n := by
      rw [mul_assoc, mul_assoc, hid]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp
        (2*(r:ℝ)*‖L i‖) (by positivity) n) (norm_nonneg _))
      (by positivity)

#print axioms centeredExpSeries_entire
#print axioms centeredExpSeries_norm_bound
#print axioms analyticAt_exponential_series
end ReconstructionAttempt
