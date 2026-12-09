import CoefficientTransport
import CubeConvolution
import ProjectedEquation

noncomputable section
open Set Filter
open scoped ContDiff BigOperators Topology
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open ZeroModeAttempt SmoothingTargetsAttempt

def frequencyReal (k : Frequency) (i : Fin 3) : ℝ := (k i : ℝ)
def actualCoefficients (u : VelocityField) (t : ℝ) (k : Frequency) (j : Fin 3) : ℂ :=
  cubeCoeff (fun x => u (t,x)) j k
def cubeDerivative (ν : ℝ) (u : VelocityField) (q : PressureField) (t : ℝ) (k : Frequency) (j : Fin 3) : ℂ :=
  -(physicalDiffusion ν k : ℂ)*actualCoefficients u t k j-
    fourierBeta*cubeFluxSource u t k j-fourierBeta*(k j : ℂ)*cubePressureCoeff q t k

theorem frequency_squaredLength_ne_zero {k : Frequency} (hk : k ≠ 0) :
    ForcedBreakdown.squaredLength (frequencyReal k) ≠ 0 := by
  intro hz
  apply hk
  funext i
  have hi : (k i : ℝ)^2 ≤ ForcedBreakdown.squaredLength (frequencyReal k) :=
    Finset.single_le_sum (fun j _ => sq_nonneg (frequencyReal k j)) (Finset.mem_univ i)
  rw [hz] at hi
  have hki : (k i : ℝ) = 0 := sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  exact_mod_cast hki

section Actual
variable {ν τ : ℝ} {u : VelocityField} {q : PressureField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hq : ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u) (hqp : UnitSpatialPeriodsOn (Ioo τ 1) q)
    (hdiv : ∀ s ∈ Ioo τ 1, ∀ x, spatialDivergence u s x = 0)
    (hNS : ∀ s ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q s x = 0)

include hu hup hdiv in
theorem actual_coefficients_divergence {t : ℝ} (ht : t ∈ Ioo τ 1) (k : Frequency) :
    ForcedBreakdown.fourierDot (frequencyReal k) (actualCoefficients u t k) = 0 := by
  have hus : ContDiff ℝ ∞ (fun x => u (t,x)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)
  simpa [ForcedBreakdown.fourierDot,frequencyReal,actualCoefficients] using
    cubeTransform_divergence_zero hus (hup t ht) (hdiv t ht) k

include hu hq hup hqp hdiv hNS in
theorem actual_derivative_divergence {t : ℝ} (ht : t ∈ Ioo τ 1) (k : Frequency) :
    ForcedBreakdown.fourierDot (frequencyReal k) (cubeDerivative ν u q t k) = 0 := by
  have hd (j : Fin 3) : HasDerivAt (fun s => actualCoefficients u s k j)
      (cubeDerivative ν u q t k j) t :=
    actual_cubeCoeff_equation hu hq hup hqp hdiv hNS ht j k
  have hsum : HasDerivAt (fun s => ForcedBreakdown.fourierDot (frequencyReal k) (actualCoefficients u s k))
      (ForcedBreakdown.fourierDot (frequencyReal k) (cubeDerivative ν u q t k)) t :=
    HasDerivAt.fun_sum (fun j _ => (hd j).const_mul (frequencyReal k j : ℂ))
  have hz : HasDerivAt (fun _ : ℝ => (0:ℂ))
      (ForcedBreakdown.fourierDot (frequencyReal k) (cubeDerivative ν u q t k)) t :=
    hsum.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (actual_coefficients_divergence hu hup hdiv hs k).symm)
  exact hz.unique (hasDerivAt_const t (0:ℂ))

include hu hq hup hqp hdiv hNS in
theorem actual_projected_coeff_equation {t : ℝ} (ht : t ∈ Ioo τ 1) {k : Frequency} (hk : k ≠ 0)
    (j : Fin 3) :
    HasDerivAt (fun s => actualCoefficients u s k j)
      (-(physicalDiffusion ν k : ℂ)*actualCoefficients u t k j-
        fourierBeta*ForcedBreakdown.fourierProject (frequencyReal k) (cubeFluxSource u t k) j) t := by
  have hc := actual_coefficients_divergence hu hup hdiv ht k
  have hdc := actual_derivative_divergence hu hq hup hqp hdiv hNS ht k
  have heq : cubeDerivative ν u q t k =
      -(physicalDiffusion ν k : ℂ) • actualCoefficients u t k-
        fourierBeta • cubeFluxSource u t k-
        (fun i => (frequencyReal k i : ℂ)*(fourierBeta*cubePressureCoeff q t k)) := by
    funext i
    simp only [cubeDerivative,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,frequencyReal]
    push_cast
    ring
  have hp := ForcedBreakdown.projected_equation (frequencyReal k) (actualCoefficients u t k)
    (cubeDerivative ν u q t k) (fourierBeta • cubeFluxSource u t k) (physicalDiffusion ν k)
    (fourierBeta*cubePressureCoeff q t k) (frequency_squaredLength_ne_zero hk) hc hdc heq
  rw [ForcedBreakdown.fourierProject_smul] at hp
  have hval := congrFun hp j
  have hd : HasDerivAt (fun s => actualCoefficients u s k j)
      (cubeDerivative ν u q t k j) t := actual_cubeCoeff_equation hu hq hup hqp hdiv hNS ht j k
  simpa only [hval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using hd

end Actual
#print axioms frequency_squaredLength_ne_zero
#print axioms actual_coefficients_divergence
#print axioms actual_derivative_divergence
#print axioms actual_projected_coeff_equation
end ForcedBreakdownCube
