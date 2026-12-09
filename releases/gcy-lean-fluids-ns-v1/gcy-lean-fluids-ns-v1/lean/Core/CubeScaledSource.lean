import CoefficientTransport
import CubeDuhamel
import CubeWeights
import ScaledKernel

noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness ZeroModeAttempt SmoothingTargetsAttempt

theorem physicalDiffusion_eq (ν : ℝ) (k : Frequency) :
    physicalDiffusion ν k = ν*(ForcedBreakdown.physicalRadius k)^2 := by
  simp only [physicalDiffusion,ForcedBreakdown.physicalRadius,mul_pow,ForcedBreakdown.modeRadius_squared]
  ring

theorem cubeFluxSource_eq_sequenceFlux {τ t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (hup : UnitSpatialPeriodsOn (Ioo τ 1) u)
    (ht : t ∈ Ioo τ 1) (k : Frequency) :
    cubeFluxSource u t k = ForcedBreakdown.sequenceFlux (fun p => actualCoefficients u t p) k := by
  have hus : ContDiff ℝ ∞ (fun x => u (t,x)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)
  funext j
  simpa [ForcedBreakdown.sequenceFlux,ForcedBreakdown.fourierDot,actualCoefficients] using
    cubeFluxSource_convolution hus (hup t ht) k j

theorem cubeProjectedSource_eq_scaledConvection {τ t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (hup : UnitSpatialPeriodsOn (Ioo τ 1) u)
    (ht : t ∈ Ioo τ 1) (k : Frequency) :
    cubeProjectedSource u t k = ForcedBreakdown.scaledConvection (fun p => actualCoefficients u t p) k := by
  funext j
  rw [cubeProjectedSource,cubeFluxSource_eq_sequenceFlux hu hup ht k]
  rfl

theorem actual_finite_source_heat_bound {τ a ν s t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (hup : UnitSpatialPeriodsOn (Ioo τ 1) u)
    (hν : 0 < ν) (hs : 0 ≤ s) (hst : s < t) (hmem : a+s ∈ Ioo τ 1)
    (N : ℕ) (Q : Finset (Frequency × Fin 3)) :
    (∑ p ∈ Q, Real.exp (Real.sqrt (ν*t)*min (ForcedBreakdown.physicalRadius p.1) (N:ℝ))*
      ‖(Real.exp (-physicalDiffusion ν p.1*(t-s)) : ℂ)*cubeProjectedSource u (a+s) p.1 p.2‖) ≤
      nonlinearBudget ν*(t-s)^(-(1:ℝ)/2)*(actualWeightedSum u a ν N s)^2 := by
  let c : Frequency → Fin 3 → ℂ := fun p => actualCoefficients u (a+s) p
  have hc : Summable (fun p => ForcedBreakdown.componentNorm (c p)) := actual_component_sum_summable hu hup hmem
  have hfs : Summable (fun p => Real.exp (Real.sqrt (ν*s)*min (ForcedBreakdown.physicalRadius p) (N:ℝ))*
      ForcedBreakdown.componentNorm (c p)) :=
    ForcedBreakdown.bounded_weight_summable ForcedBreakdown.physicalRadius (fun p => ForcedBreakdown.componentNorm (c p))
      (fun p => ForcedBreakdown.componentNorm_nonneg _) hc (Real.sqrt (ν*s)) (N:ℝ) (Real.sqrt_nonneg _)
  have h := ForcedBreakdown.finite_heat_source_sum_bound c hc ν s t (N:ℝ) hν hs hst (by positivity) hfs Q
  simp_rw [physicalDiffusion_eq,cubeProjectedSource_eq_scaledConvection hu hup hmem]
  simpa only [neg_mul,c,nonlinearBudget,actualWeightedSum,ForcedBreakdown.boundedWeightSum,
    actualCoefficients,ForcedBreakdown.componentNorm,componentCoefficientSum] using h

#print axioms physicalDiffusion_eq
#print axioms cubeFluxSource_eq_sequenceFlux
#print axioms cubeProjectedSource_eq_scaledConvection
#print axioms actual_finite_source_heat_bound
end ForcedBreakdownCube
