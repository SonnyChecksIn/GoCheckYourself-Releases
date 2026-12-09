import CoefficientTransport
import CubeProjection
import LinearDuhamel

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness ZeroModeAttempt SmoothingTargetsAttempt

def cubeProjectedSource (u : VelocityField) (t : ℝ) (k : Frequency) (j : Fin 3) : ℂ :=
  -fourierBeta*ForcedBreakdown.fourierProject (frequencyReal k) (cubeFluxSource u t k) j

theorem cubeProductCoeff_continuousOn {τ a b : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (hab : Icc a b ⊆ Ioo τ 1)
    (k : Frequency) (i j : Fin 3) :
    ContinuousOn (fun t => cubeTransform (fun x => ((u (t,x) i*u (t,x) j : ℝ) : ℂ)) k) (Icc a b) := by
  have huc : ContinuousOn u (Icc a b ×ˢ univ) :=
    hu.continuousOn.mono (Set.prod_mono hab Subset.rfl)
  have hi : ContinuousOn (fun z => u z i) (Icc a b ×ˢ univ) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn huc
  have hj : ContinuousOn (fun z => u z j) (Icc a b ×ˢ univ) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp_continuousOn huc
  have hp : ContinuousOn (fun z : ℝ × Space => ((u z i*u z j : ℝ) : ℂ)) (Icc a b ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn (hi.mul hj)
  have hchar : ContinuousOn (fun z : ℝ × Space => analysisCharacter k z.2) (Icc a b ×ˢ univ) :=
    ((analysisCharacter_contDiff k).continuous.comp continuous_snd).continuousOn
  have hF : ContinuousOn (fun z : ℝ × Space =>
      analysisCharacter k z.2*((u z i*u z j : ℝ) : ℂ)) (Icc a b ×ˢ univ) := hchar.mul hp
  exact cubeIntegral_continuousOn_Icc hF

theorem cubeFluxSource_continuousOn {τ a b : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (hab : Icc a b ⊆ Ioo τ 1)
    (k : Frequency) (j : Fin 3) : ContinuousOn (fun t => cubeFluxSource u t k j) (Icc a b) :=
  continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (cubeProductCoeff_continuousOn hu hab k i j))

theorem cubeProjectedSource_continuousOn {τ a b : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (hab : Icc a b ⊆ Ioo τ 1)
    (k : Frequency) (j : Fin 3) : ContinuousOn (fun t => cubeProjectedSource u t k j) (Icc a b) := by
  have hB := cubeFluxSource_continuousOn hu hab k
  have hd : ContinuousOn (fun t => ForcedBreakdown.fourierDot (frequencyReal k) (cubeFluxSource u t k)) (Icc a b) :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (hB i))
  have hp : ContinuousOn (fun t => ForcedBreakdown.fourierProject (frequencyReal k) (cubeFluxSource u t k) j) (Icc a b) :=
    (hB j).sub (continuousOn_const.mul hd)
  exact continuousOn_const.mul hp

section Actual
variable {ν τ : ℝ} {u : VelocityField} {q : PressureField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hq : ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u) (hqp : UnitSpatialPeriodsOn (Ioo τ 1) q)
    (hdiv : ∀ s ∈ Ioo τ 1, ∀ x, spatialDivergence u s x = 0)
    (hNS : ∀ s ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q s x = 0)

include hu hq hup hqp hdiv hNS in
theorem actual_projected_coeff_equation_all {t : ℝ} (ht : t ∈ Ioo τ 1) (k : Frequency) (j : Fin 3) :
    HasDerivAt (fun s => actualCoefficients u s k j)
      (-(physicalDiffusion ν k : ℂ)*actualCoefficients u t k j+cubeProjectedSource u t k j) t := by
  by_cases hk : k=0
  · subst k
    have hd := actual_cubeCoeff_equation hu hq hup hqp hdiv hNS ht j 0
    simpa [actualCoefficients,cubeProjectedSource,physicalDiffusion,cubeFluxSource,
      frequencyReal,ForcedBreakdown.fourierProject,ForcedBreakdown.fourierDot] using hd
  · have hd := actual_projected_coeff_equation hu hq hup hqp hdiv hNS ht hk j
    simpa only [cubeProjectedSource,neg_mul,sub_eq_add_neg] using hd

include hu hq hup hqp hdiv hNS in
theorem actual_cubeDuhamel {a T : ℝ} (hT : 0 ≤ T) (hslab : Icc a (a+T) ⊆ Ioo τ 1)
    (k : Frequency) (j : Fin 3) :
    actualCoefficients u (a+T) k j =
      (Real.exp (-physicalDiffusion ν k*T) : ℂ)*actualCoefficients u a k j+
      ∫ s in (0:ℝ)..T, (Real.exp (-physicalDiffusion ν k*(T-s)) : ℂ)*cubeProjectedSource u (a+s) k j := by
  let c : ℝ → ℂ := fun s => actualCoefficients u (a+s) k j
  let F : ℝ → ℂ := fun s => cubeProjectedSource u (a+s) k j
  have htime (s : ℝ) (hs : s ∈ Icc 0 T) : a+s ∈ Ioo τ 1 :=
    hslab ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt c (-(physicalDiffusion ν k : ℂ)*c s+F s) s := by
    have hshift : HasDerivAt (fun r : ℝ => a+r) 1 s := by
      simpa only [id_eq] using (hasDerivAt_id s).const_add a
    have h := (actual_projected_coeff_equation_all hu hq hup hqp hdiv hNS (htime s hs) k j).scomp s hshift
    simpa only [Function.comp_def,one_smul] using h
  have hc : ContinuousOn c (Icc 0 T) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hF : ContinuousOn F (Icc 0 T) :=
    (cubeProjectedSource_continuousOn hu hslab k j).comp
      (continuous_const.add continuous_id).continuousOn
      (fun s hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  have h := ForcedBreakdown.linear_duhamel c F (physicalDiffusion ν k) T hT hc hF
    (fun s hs => hd s ⟨hs.1.le,hs.2.le⟩)
  simpa only [c,F,add_zero] using h

end Actual
#print axioms cubeProductCoeff_continuousOn
#print axioms cubeFluxSource_continuousOn
#print axioms cubeProjectedSource_continuousOn
#print axioms actual_projected_coeff_equation_all
#print axioms actual_cubeDuhamel
end ForcedBreakdownCube
