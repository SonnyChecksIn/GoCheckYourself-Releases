import CoefficientTransport
import CubeScaledSource
import LinearHeatBound
import DuhamelSum

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open ZeroModeAttempt SmoothingTargetsAttempt

theorem actual_weighted_integral_estimate {ν τ a t : ℝ} {u : VelocityField} {q : PressureField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hq : ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u) (hqp : UnitSpatialPeriodsOn (Ioo τ 1) q)
    (hdiv : ∀ s ∈ Ioo τ 1, ∀ x, spatialDivergence u s x = 0)
    (hNS : ∀ s ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q s x = 0)
    (hν : 0 < ν) (ht : 0 ≤ t) (hslab : Icc a (a+t) ⊆ Ioo τ 1) (N : ℕ) :
    actualWeightedSum u a ν N t ≤ linearBudget u a+
      nonlinearBudget ν*(∫ s in (0:ℝ)..t,
        (t-s)^(-(1:ℝ)/2)*(actualWeightedSum u a ν N s)^2) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let w : Frequency × Fin 3 → ℝ := fun p => Real.exp (Real.sqrt (ν*t)*min (ForcedBreakdown.physicalRadius p.1) (N:ℝ))
  let c : Frequency × Fin 3 → ℂ := fun p => actualCoefficients u (a+t) p.1 p.2
  let a0 : Frequency × Fin 3 → ℂ := fun p =>
    (Real.exp (-physicalDiffusion ν p.1*t) : ℂ)*actualCoefficients u a p.1 p.2
  let F : (Frequency × Fin 3) → ℝ → ℂ := fun p s =>
    (Real.exp (-physicalDiffusion ν p.1*(t-s)) : ℂ)*cubeProjectedSource u (a+s) p.1 p.2
  let H : ℝ → ℝ := fun s => nonlinearBudget ν*((t-s)^(-(1:ℝ)/2)*(actualWeightedSum u a ν N s)^2)
  have hstart : a ∈ Ioo τ 1 := hslab ⟨le_rfl,by linarith⟩
  have hc0 : Summable (fun k => ForcedBreakdown.componentNorm (actualCoefficients u a k)) :=
    actual_component_sum_summable hu hup hstart
  have hlin := ForcedBreakdown.weighted_linear_family_bound ForcedBreakdown.physicalRadius
    (fun k => actualCoefficients u a k) hc0 ν t (N:ℝ) hν.le ht
  have hA : Summable (fun p => w p*‖a0 p‖) := by
    simpa only [w,a0,physicalDiffusion_eq,neg_mul] using hlin.1
  have hAb : (∑' p, w p*‖a0 p‖) ≤ linearBudget u a := by
    simpa only [w,a0,physicalDiffusion_eq,neg_mul,linearBudget,
      ForcedBreakdown.componentNorm,actualCoefficients,componentCoefficientSum] using hlin.2
  have hd (p : Frequency × Fin 3) : c p = a0 p+∫ s, F p s ∂μ := by
    have h := actual_cubeDuhamel hu hq hup hqp hdiv hNS ht hslab p.1 p.2
    rw [intervalIntegral.integral_of_le ht] at h
    exact h
  have hFi (p : Frequency × Fin 3) : Integrable (F p) μ := by
    have he : Continuous (fun s : ℝ => (Real.exp (-physicalDiffusion ν p.1*(t-s)) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have hs : ContinuousOn (fun s => cubeProjectedSource u (a+s) p.1 p.2) (Icc 0 t) :=
      (cubeProjectedSource_continuousOn hu hslab p.1 p.2).comp
        (continuous_const.add continuous_id).continuousOn
        (fun s hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩)
    have hFcont : ContinuousOn (F p) (Icc 0 t) := he.continuousOn.mul hs
    exact hFcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hW : ContinuousOn (actualWeightedSum u a ν N) (Icc 0 t) :=
    actualWeightedSum_continuousOn hu hup hν hslab N
  have hHi : Integrable H μ := (ForcedBreakdown.quadratic_kernel_integrable
    (actualWeightedSum u a ν N) t (nonlinearBudget ν) ht hW).1
  have hb (Q : Finset (Frequency × Fin 3)) : ∀ᵐ s ∂μ, (∑ p ∈ Q, w p*‖F p s‖) ≤ H s := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc (0:ℝ) t) from measurableSet_Ioc),
      ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ t from by simp [ae_iff,measure_singleton])] with s hs hne
    have hst : s < t := lt_of_le_of_ne hs.2 hne
    have hmem : a+s ∈ Ioo τ 1 := hslab ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have h := actual_finite_source_heat_bound hu hup hν hs.1.le hst hmem N Q
    simpa only [w,F,H,mul_assoc] using h
  have hresult := ForcedBreakdown.weighted_duhamel_sum μ w (fun p => (Real.exp_pos _).le)
    c a0 F H (linearBudget u a) hFi hHi hd hA hAb hb
  have htotal : (∑' p, w p*‖c p‖) = actualWeightedSum u a ν N t := by
    rw [hresult.1.tsum_prod]
    simp only [tsum_fintype,w,c,actualCoefficients,actualWeightedSum,
      ForcedBreakdown.boundedWeightSum,componentCoefficientSum,Finset.mul_sum]
  have hint : (∫ s, H s ∂μ) = nonlinearBudget ν*(∫ s in (0:ℝ)..t,
      (t-s)^(-(1:ℝ)/2)*(actualWeightedSum u a ν N s)^2) := by
    rw [intervalIntegral.integral_of_le ht]
    exact integral_const_mul _ _
  have h := hresult.2
  rw [htotal,hint] at h
  exact h

#print axioms actual_weighted_integral_estimate
end ForcedBreakdownCube
