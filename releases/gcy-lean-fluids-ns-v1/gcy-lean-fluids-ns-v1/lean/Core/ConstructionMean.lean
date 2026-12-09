import GluingMean
import NavierStokes.R3CompactCandidate
import NavierStokes.R3.PositiveTimeForce
import NavierStokes.R3.ViscosityScaling
import NavierStokes.R3.ParabolicDefinitions
import NavierStokes.PeriodicPaperSupport

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology
set_option maxHeartbeats 2000000
namespace ConstructionMean
open NavierStokes.ProblemStatement
open NavierStokes

theorem outerCutoff_compact : HasCompactSupport R3CompactCandidate.outerCutoff := by
  apply R3CompactCandidate.outerSupport_compact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ R3CompactCandidate.outerSupport_compact.isClosed
  intro x hx
  by_contra hn
  exact hx (R3CompactCandidate.outerCutoff_zero_outside hn)

theorem localized_flow {A B : VelocityField} {P : PressureField} {f : VelocityField}
    (h : CandidateProperties (R3CompactCandidate.periodicVelocity A B)
      (R3CompactCandidate.periodicPressure P) f) :
    ForceMean.CompactFlow 1 (R3CompactCandidate.velocity A B)
      (R3CompactCandidate.pressure P) (R3CompactCandidate.compactForce f)
      SpatialLocalization.supportCylinder := by
  have hc := R3CompactCandidate.of_localized_fields h
  refine ⟨hc.velocity_smooth,hc.pressure_smooth,SpatialLocalization.isCompact_supportCylinder,
    ?_,?_,hc.divergence_free,?_⟩
  · intro t _
    apply closure_minimal _ SpatialLocalization.isClosed_supportCylinder
    intro x hx
    by_contra hn
    exact hx (R3CompactCandidate.velocity_supported A B t x hn)
  · intro t _
    apply closure_minimal _ SpatialLocalization.isClosed_supportCylinder
    intro x hx
    by_contra hn
    exact hx (R3CompactCandidate.pressure_supported P t x hn)
  · intro t ht x
    simpa only [NavierStokesR3.ProblemStatement.residual_at_viscosity_one] using
      hc.navier_stokes t ht x

theorem compact_force_mean_before_one {A B : VelocityField} {P : PressureField}
    {f : VelocityField} (h : CandidateProperties (R3CompactCandidate.periodicVelocity A B)
      (R3CompactCandidate.periodicPressure P) f) (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ x : Space, R3CompactCandidate.compactForce f (t,x)) = 0 := by
  have hI : Integrable (fun x : Space => R3CompactCandidate.compactForce f (t,x)) volume :=
    (R3CompactCandidate.outerCutoff_smooth.continuous.smul
      (hf.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      outerCutoff_compact.smul_right
  ext j
  change (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
    (∫ x : Space, R3CompactCandidate.compactForce f (t,x)) = 0
  rw [← (EuclideanSpace.proj j : Space →L[ℝ] ℝ).integral_comp_comm hI]
  exact ForceMean.candidate_force_mean_zero_before_one (localized_flow h) ht j

/-- Exact all-time mean for the source's Borel continuation formula. -/
theorem compact_borel_force_mean_zero {f : VelocityField} {F : SpaceTime → Space}
    (hF : ContDiffOn ℝ ∞ F (SpacetimeGluing.past 1))
    (hformula : f = SpacetimeGluing.smoothExtension 1 F hF)
    {A B : VelocityField} {P : PressureField}
    (h : CandidateProperties (R3CompactCandidate.periodicVelocity A B)
      (R3CompactCandidate.periodicPressure P) f)
    (hz : ∀ t ≤ (0 : ℝ), ∀ x : Space, f (t,x) = 0) (t : ℝ) :
    (∫ x : Space, R3CompactCandidate.compactForce f (t,x)) = 0 := by
  subst f
  change (∫ x : Space, R3CompactCandidate.outerCutoff x •
    SpacetimeGluing.smoothExtension 1 F hF (t,x)) = 0
  refine GluingMean.weighted_smoothExtension_mean_zero_of_lt hF
    R3CompactCandidate.outerCutoff R3CompactCandidate.outerCutoff_smooth
    outerCutoff_compact ?_ t
  intro r hr
  by_cases hr0 : 0 < r
  · exact compact_force_mean_before_one h (SpacetimeGluing.smoothExtension_contDiff hF)
      ⟨hr0,hr⟩
  · simp only [hz r (le_of_not_gt hr0),smul_zero,integral_zero]
theorem positive_time_force_mean_zero {f : VelocityField}
    (hM : ∀ t : ℝ, (∫ x : Space, f (t,x)) = 0) (t : ℝ) :
    (∫ x : Space, NavierStokesR3.PositiveTimeForce.force f (t,x)) = 0 := by
  simp only [NavierStokesR3.PositiveTimeForce.force,integral_smul,hM,smul_zero]

theorem spatial_rescale_mean_zero {f : VelocityField}
    (hM : ∀ t : ℝ, (∫ x : Space, f (t,x)) = 0) (a b t : ℝ) :
    (∫ x : Space, NavierStokesR3.ViscosityScaling.rescale a b f (t,x)) = 0 := by
  simp only [NavierStokesR3.ViscosityScaling.rescale,integral_smul]
  rw [Measure.integral_comp_smul volume (fun x : Space => f (t,x)) b]
  simp only [hM,smul_zero]

theorem parabolic_force_mean_zero {f : VelocityField}
    (hM : ∀ t : ℝ, (∫ x : Space, f (t,x)) = 0) (l t : ℝ) :
    (∫ x : Space, NavierStokesR3.ParabolicScaling.force l f (t,x)) = 0 := by
  unfold NavierStokesR3.ParabolicScaling.force NavierStokesR3.ParabolicScaling.pull
  rw [integral_smul,Measure.integral_comp_smul volume
    (fun x : Space => f (NavierStokesR3.ParabolicScaling.clock l t,x)) l]
  simp only [hM,smul_zero]

theorem fundamentalCube_measurable : MeasurableSet PeriodicPaper.fundamentalCube := by
  have h : IsClosed PeriodicPaper.fundamentalCube := by
    have he : PeriodicPaper.fundamentalCube =
        ⋂ i : Fin 3, {x : Space | |x i| ≤ (1/2 : ℝ)} := by
      ext x
      simp only [PeriodicPaper.fundamentalCube,mem_iInter,mem_setOf_eq]
    rw [he]
    exact isClosed_iInter (fun i => isClosed_le
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.abs continuous_const)
  exact h.measurableSet

/-- The centered unit-cell integral of the periodized compact force is
exactly its whole-space integral, with no numerical approximation. -/
theorem periodize_cell_integral {f : VelocityField} {r : ℝ}
    (hf : PeriodicLocalization.SupportedInCube r f) (hr : r < 1/2) (t : ℝ) :
    (∫ x in PeriodicPaper.fundamentalCube, PeriodicLocalization.periodize f (t,x)) =
      ∫ x : Space, f (t,x) := by
  calc
    (∫ x in PeriodicPaper.fundamentalCube, PeriodicLocalization.periodize f (t,x)) =
        ∫ x in PeriodicPaper.fundamentalCube, f (t,x) := by
      apply setIntegral_congr_fun fundamentalCube_measurable
      intro x hx
      exact PeriodicLocalization.periodize_eq_on_unitCube hf hr hx t
    _ = ∫ x : Space, f (t,x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      by_contra hn
      apply hx
      intro i
      exact (hf (t,x) hn i).trans hr.le

#print axioms compact_force_mean_before_one
#print axioms compact_borel_force_mean_zero
#print axioms positive_time_force_mean_zero
#print axioms spatial_rescale_mean_zero
#print axioms parabolic_force_mean_zero
#print axioms periodize_cell_integral
end ConstructionMean
