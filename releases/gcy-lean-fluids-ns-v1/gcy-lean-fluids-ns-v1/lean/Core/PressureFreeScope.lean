import FullMean

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace PressureFreeScope
open NavierStokes.ProblemStatement

/-- The free-velocity, zero-pressure-gradient smooth competitor class. -/
structure FreeCompetitor (ν : ℝ) (f : VelocityField) where
  velocity : VelocityField
  pressure : PressureField
  velocity_smooth : ContDiffOn ℝ ∞ velocity futureDomain
  pressure_smooth : ContDiffOn ℝ ∞ pressure futureDomain
  zero_initial_velocity : ∀ x : Space, velocity (0,x) = 0
  divergence_free : ∀ t ∈ Ici (0 : ℝ), ∀ x : Space, spatialDivergence velocity t x = 0
  navier_stokes : ∀ t > (0 : ℝ), ∀ x : Space,
    NavierStokesR3.ProblemStatement.navierStokesResidual ν velocity pressure t x = f (t,x)
  pressure_gradient_zero : ∀ t > (0 : ℝ), ∀ x : Space, pressureGradient pressure t x = 0

/-- The same unrestricted velocity problem, with the pressure removed. -/
structure IncompressibleBurgers (ν : ℝ) (f : VelocityField) where
  velocity : VelocityField
  velocity_smooth : ContDiffOn ℝ ∞ velocity futureDomain
  zero_initial_velocity : ∀ x : Space, velocity (0,x) = 0
  divergence_free : ∀ t ∈ Ici (0 : ℝ), ∀ x : Space, spatialDivergence velocity t x = 0
  equation : ∀ t > (0 : ℝ), ∀ x : Space,
    temporalDerivative velocity t x + advection velocity t x -
      ν • spatialLaplacian velocity t x = f (t,x)

theorem zero_pressure_gradient (t : ℝ) (x : Space) :
    pressureGradient (fun _ : SpaceTime => (0 : ℝ)) t x = 0 := by
  simp [pressureGradient]

def FreeCompetitor.toBurgers {ν : ℝ} {f : VelocityField} (v : FreeCompetitor ν f) :
    IncompressibleBurgers ν f := by
  refine ⟨v.velocity,v.velocity_smooth,v.zero_initial_velocity,v.divergence_free,?_⟩
  intro t ht x
  have h := v.navier_stokes t ht x
  unfold NavierStokesR3.ProblemStatement.navierStokesResidual at h
  simpa only [v.pressure_gradient_zero t ht x,add_zero] using h

def IncompressibleBurgers.toFree {ν : ℝ} {f : VelocityField}
    (v : IncompressibleBurgers ν f) : FreeCompetitor ν f := by
  refine ⟨v.velocity,(fun _ => 0),v.velocity_smooth,contDiffOn_const,
    v.zero_initial_velocity,v.divergence_free,?_,?_⟩
  · intro t ht x
    simpa only [NavierStokesR3.ProblemStatement.navierStokesResidual,zero_pressure_gradient,add_zero]
      using v.equation t ht x
  · intro t _ x
    exact zero_pressure_gradient t x

/-- This equivalence is a reduction, not a decision of either existence claim. -/
theorem pressure_free_iff_incompressible_burgers (ν : ℝ) (f : VelocityField) :
    Nonempty (FreeCompetitor ν f) ↔ Nonempty (IncompressibleBurgers ν f) :=
  ⟨fun ⟨v⟩ => ⟨v.toBurgers⟩,fun ⟨v⟩ => ⟨v.toFree⟩⟩

theorem periodic_burgers_excluded {ν : ℝ} (hν : 0 < ν)
    {U f : VelocityField} {P : PressureField} {K : Set Space}
    (h : NavierStokes.PeriodicPaper.CandidateProperties ν U P f K)
    (v : IncompressibleBurgers ν f)
    (hv : UnitSpatialPeriodsOn (Ici (0 : ℝ)) v.velocity) : False := by
  have vg : NavierStokes.PeriodicPaper.GlobalSmoothSolution ν f := {
    velocity := v.velocity
    pressure := fun _ => 0
    velocity_smooth := v.velocity_smooth
    pressure_smooth := contDiffOn_const
    velocity_periodic := hv
    pressure_periodic := fun _ _ _ _ => rfl
    zero_initial_velocity := v.zero_initial_velocity
    divergence_free := v.divergence_free
    navier_stokes := by
      intro t ht x
      simpa only [NavierStokesR3.ProblemStatement.navierStokesResidual,zero_pressure_gradient,add_zero]
        using v.equation t ht x
  }
  exact h.no_global_solution hν ⟨vg⟩

theorem construction_burgers_boundary (ν : ℝ) (hν : 0 < ν) :
    ∃ U : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      NavierStokes.PeriodicPaper.CandidateProperties ν U P f K ∧
      (∀ t : ℝ, (∫ x in NavierStokes.PeriodicPaper.fundamentalCube, f (t,x)) = 0) ∧
      (∀ v : IncompressibleBurgers ν f, ¬ UnitSpatialPeriodsOn (Ici (0 : ℝ)) v.velocity) := by
  obtain ⟨U,P,f,K,h,_,hM⟩ := FullMean.periodic_zero_mean_force ν hν
  exact ⟨U,P,f,K,h,hM,fun v hv => periodic_burgers_excluded hν h v hv⟩

#print axioms pressure_free_iff_incompressible_burgers
#print axioms periodic_burgers_excluded
#print axioms construction_burgers_boundary
end PressureFreeScope
