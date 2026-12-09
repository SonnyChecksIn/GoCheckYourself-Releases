import ZeroMode
import MeanBalance
import OneSlice
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace SmoothingTargetsAttempt
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open ZeroModeAttempt OneSliceAttempt

def spatialPhase (k : Frequency) (x : Space) : ℝ := -2*Real.pi*(∑ i, (k i : ℝ)*x i)
                                                                             
def cubeCoeff (v : Space → Space) (j : Fin 3) (k : Frequency) : ℂ :=
  cubeIntegral (fun x => Complex.exp ((spatialPhase k x : ℂ)*Complex.I) * (v x j : ℂ))

theorem cubeCoeff_zero (v : Space → Space) (j : Fin 3) :
    cubeCoeff v j 0 = ((cubeIntegral (fun x => v x j) : ℝ) : ℂ) := by
  simp only [cubeCoeff,spatialPhase,Pi.zero_apply,Int.cast_zero,zero_mul,
    Finset.sum_const_zero,mul_zero,Complex.ofReal_zero,Complex.exp_zero,one_mul]
  exact integral_ofReal

                                                                             
def NonzeroGevreySlice : Prop :=
  ∀ (ν τ : ℝ) (u : VelocityField) (q : PressureField), 0 < ν → τ < 1 →
    ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ) →
    ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ) →
    UnitSpatialPeriodsOn (Ioo τ 1) u →
    UnitSpatialPeriodsOn (Ioo τ 1) q →
    (∀ t ∈ Ioo τ 1, ∀ x, spatialDivergence u t x = 0) →
    (∀ t ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q t x = 0) →
    ∃ s ∈ Ioo τ 1, ∃ ρ : ℝ, 0 < ρ ∧ ∀ j : Fin 3,
      Summable (fun k => Real.exp (ρ*modeRadius k) *
        ‖eraseZero (cubeCoeff (fun x => u (s,x)) j) k‖)

                                                                    
                                                                           
def FourierAnalyticReconstruction : Prop :=
  ∀ v : Space → Space, ContDiff ℝ ∞ v → UnitPeriods v →
    (∃ ρ : ℝ, 0 < ρ ∧ ∀ j : Fin 3,
      Summable (fun k => Real.exp (ρ*modeRadius k) * ‖cubeCoeff v j k‖)) →
    AnalyticOnNhd ℝ v univ

                                                                      
                                                                                    
theorem split_inputs_imply_one_slice (hN : NonzeroGevreySlice)
    (hR : FourierAnalyticReconstruction) : PeriodicOneAnalyticSlice := by
  intro ν τ u q hν hτ hu hq hup hqp hdiv hNS
  obtain ⟨s,hs,ρ,hρ,hweighted⟩ := hN ν τ u q hν hτ hu hq hup hqp hdiv hNS
  have hus : ContDiff ℝ ∞ (fun x => u (s,x)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨hs,mem_univ x⟩)
  refine ⟨s,hs,hR _ hus (hup s hs) ⟨ρ,hρ,?_⟩⟩
  intro j
  exact (weighted_summable_iff_eraseZero (cubeCoeff (fun x => u (s,x)) j) ρ).mpr (hweighted j)

#print NonzeroGevreySlice
#print FourierAnalyticReconstruction
#print axioms cubeCoeff_zero
#print axioms split_inputs_imply_one_slice
end SmoothingTargetsAttempt
