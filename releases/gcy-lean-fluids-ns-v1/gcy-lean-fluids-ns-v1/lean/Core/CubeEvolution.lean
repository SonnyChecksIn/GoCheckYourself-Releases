import CoefficientTransport
import CubeFlux
import CubeElliptic

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness
open ZeroModeAttempt SmoothingTargetsAttempt

def fourierBeta : ℂ := ((2*Real.pi : ℝ) : ℂ)*Complex.I
def physicalDiffusion (ν : ℝ) (k : Frequency) : ℝ :=
  4*Real.pi^2*ν*(∑ i : Fin 3, (k i : ℝ)^2)
def cubePressureCoeff (q : PressureField) (t : ℝ) (k : Frequency) : ℂ :=
  cubeTransform (fun x => (q (t,x) : ℂ)) k
def cubeFluxSource (u : VelocityField) (t : ℝ) (k : Frequency) (j : Fin 3) : ℂ :=
  ∑ i : Fin 3, (k i : ℂ)*cubeTransform (fun x => ((u (t,x) i*u (t,x) j : ℝ) : ℂ)) k

theorem actual_cubeCoeff_equation {ν τ t : ℝ} {u : VelocityField} {q : PressureField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hq : ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u) (hqp : UnitSpatialPeriodsOn (Ioo τ 1) q)
    (hdiv : ∀ s ∈ Ioo τ 1, ∀ x, spatialDivergence u s x = 0)
    (hNS : ∀ s ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q s x = 0)
    (ht : t ∈ Ioo τ 1) (j : Fin 3) (k : Frequency) :
    HasDerivAt (fun s => cubeCoeff (fun x => u (s,x)) j k)
      (-(physicalDiffusion ν k : ℂ)*cubeCoeff (fun x => u (t,x)) j k-
        fourierBeta*cubeFluxSource u t k j-
        fourierBeta*(k j : ℂ)*cubePressureCoeff q t k) t := by
  have hus : ContDiff ℝ ∞ (fun x => u (t,x)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)
  have hqs : ContDiff ℝ ∞ (fun x => q (t,x)) :=
    hq.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)
  have hA : Continuous (fun x => advection u t x j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
      ((hus.continuous_fderiv (by simp)).clm_apply hus.continuous)
  have hG : Continuous (fun x => pressureGradient q t x j) := by
    simpa only [MeanBalanceAttempt.gradient_component] using continuous_partial (hqs.of_le (by simp)) j
  have hL : Continuous (fun x => spatialLaplacian u t x j) := by
    simp_rw [MeanBalanceAttempt.laplacian_component hus]
    exact continuous_finsetSum _ (fun i _ => continuous_partial
      ((component_contDiff (spatial_partial_contDiff hus i) j).of_le (by simp)) i)
  have heq (x : Space) : temporalDerivative u t x j =
      ν*spatialLaplacian u t x j-advection u t x j-pressureGradient q t x j := by
    have h := congrArg (fun v : Space => v j) (hNS t ht x)
    simp only [NavierStokesR3.ProblemStatement.navierStokesResidual,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply] at h
    linarith
  have hfun : (fun x => (temporalDerivative u t x j : ℂ)) =
      (fun x => (ν:ℂ)*(spatialLaplacian u t x j : ℂ)-(advection u t x j : ℂ)-
        (pressureGradient q t x j : ℂ)) := by
    funext x
    rw [heq]
    push_cast
    rfl
  have hLC : Continuous (fun x => (spatialLaplacian u t x j : ℂ)) := Complex.continuous_ofReal.comp hL
  have hAC : Continuous (fun x => (advection u t x j : ℂ)) := Complex.continuous_ofReal.comp hA
  have hGC : Continuous (fun x => (pressureGradient q t x j : ℂ)) := Complex.continuous_ofReal.comp hG
  have hνLC : Continuous (fun x => (ν:ℂ)*(spatialLaplacian u t x j : ℂ)) := continuous_const.mul hLC
  have hLeft : Continuous (fun x => (ν:ℂ)*(spatialLaplacian u t x j : ℂ)-(advection u t x j : ℂ)) :=
    hνLC.sub hAC
  have hd := actual_cubeCoeff_hasDerivAt hu ht j k
  change HasDerivAt (fun s => cubeCoeff (fun x => u (s,x)) j k)
    (cubeTransform (fun x => (temporalDerivative u t x j : ℂ)) k) t at hd
  rw [hfun,cubeTransform_sub hLeft hGC,
    cubeTransform_sub hνLC hAC,cubeTransform_const_mul,
    cubeTransform_velocityLaplacian hus (hup t ht),
    cubeTransform_advection hus (hup t ht) (hdiv t ht),
    cubeTransform_pressureGradient hqs (hqp t ht)] at hd
  convert hd using 1
  dsimp only [physicalDiffusion,fourierBeta,cubeFluxSource,cubePressureCoeff]
  push_cast
  ring

#print axioms actual_cubeCoeff_equation
end ForcedBreakdownCube
