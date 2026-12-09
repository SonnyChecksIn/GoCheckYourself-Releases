import TemporalMode

noncomputable section
open Set
open scoped ContDiff
namespace ForcedBreakdownMode
open NavierStokes.ProblemStatement

theorem reciprocal_mode_smooth :
    ContDiffOn ℝ ∞ (temporalMode (fun s => (1-s)⁻¹)) preSingularDomain := by
  have h : ContDiffOn ℝ ∞ (fun z : SpaceTime => 1-z.1) preSingularDomain :=
    (contDiff_const.sub contDiff_fst).contDiffOn
  have hi : ContDiffOn ℝ ∞ (fun z : SpaceTime => (1-z.1)⁻¹) preSingularDomain := by
    apply (contDiffOn_inv ℝ).comp h
    intro z hz
    change 1-z.1 ≠ 0
    exact sub_ne_zero.mpr (ne_of_gt hz.1.2)
  exact hi.smul contDiffOn_const

theorem constant_mode_smooth : ContDiff ℝ ∞ (temporalMode (fun _ => (1:ℝ))) := by
  unfold temporalMode
  simpa only [one_smul] using
    (contDiff_const : ContDiff ℝ ∞ (fun _ : SpaceTime => coordinateVector (0 : Fin 3)))

theorem reciprocal_force_smooth :
    ContDiffOn ℝ ∞ (temporalMode (fun s => ((1-s)^2)⁻¹)) preSingularDomain := by
  have h : ContDiffOn ℝ ∞ (fun z : SpaceTime => 1-z.1) preSingularDomain :=
    (contDiff_const.sub contDiff_fst).contDiffOn
  have hi : ContDiffOn ℝ ∞ (fun z : SpaceTime => (1-z.1)⁻¹) preSingularDomain := by
    apply (contDiffOn_inv ℝ).comp h
    intro z hz
    change 1-z.1 ≠ 0
    exact sub_ne_zero.mpr (ne_of_gt hz.1.2)
  unfold temporalMode
  have hf := (hi.pow 2).smul
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceTime => coordinateVector (0 : Fin 3)) preSingularDomain)
  change ContDiffOn ℝ ∞ (fun z : SpaceTime => ((1-z.1)⁻¹)^2 • coordinateVector 0) preSingularDomain at hf
  convert hf using 1
  funext z
  rw [inv_pow]

theorem force_change_counterexample (ν : ℝ) :
    ∃ (u v f : VelocityField) (p q : PressureField),
      ContDiffOn ℝ ∞ u preSingularDomain ∧ ContDiff ℝ ∞ v ∧ ContDiffOn ℝ ∞ f preSingularDomain ∧
      UnitSpatialPeriodsOn (Ico (0:ℝ) 1) u ∧ UnitSpatialPeriodsOn (Ico (0:ℝ) 1) v ∧
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q ∧
      UnitSpatialPeriodsOn (Ico (0:ℝ) 1) p ∧ UnitSpatialPeriodsOn (Ico (0:ℝ) 1) q ∧
      (∀ t x, spatialDivergence u t x = 0) ∧
      (∀ t x, spatialDivergence v t x = 0) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ x,
        NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t,x)) ∧
      (∀ t x, NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x = 0) ∧
      (∀ x, u (0,x)=v (0,x)) ∧ SpeedUnboundedAtOne u ∧ ¬ SpeedUnboundedAtOne v := by
  refine ⟨temporalMode (fun s => (1-s)⁻¹),temporalMode (fun _ => 1),
    temporalMode (fun s => ((1-s)^2)⁻¹),(fun _ => 0),(fun _ => 0),
    reciprocal_mode_smooth,constant_mode_smooth,reciprocal_force_smooth,temporalMode_periodic _ _,temporalMode_periodic _ _,
    contDiff_const,contDiff_const,?_,?_,temporalMode_divergence _,temporalMode_divergence _,?_,
    constant_mode_unforced ν,same_initial_mode,reciprocal_mode_unbounded,constant_mode_not_unbounded⟩
  · intro t ht x i; rfl
  · intro t ht x i; rfl
  · intro t ht x
    exact reciprocal_mode_residual ν t x (ne_of_lt ht.2)

#print force_change_counterexample
#print axioms reciprocal_mode_smooth
#print axioms constant_mode_smooth
#print axioms reciprocal_force_smooth
#print axioms force_change_counterexample
end ForcedBreakdownMode
