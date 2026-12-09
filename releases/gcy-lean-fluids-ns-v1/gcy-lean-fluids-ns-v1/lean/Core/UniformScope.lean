import PrintedClassScope
import PressureFreeScope

noncomputable section
open Set
open scoped ContDiff
namespace UniformScope
open NavierStokes.ProblemStatement

def PeriodicPressureFree (ν : ℝ) (f : VelocityField) :=
  {v : PrintedClassScope.PrintedCompetitor ν f //
    ∀ t > (0 : ℝ), ∀ x : Space, pressureGradient v.pressure t x = 0}

def PeriodicBurgers (ν : ℝ) (f : VelocityField) :=
  {v : PressureFreeScope.IncompressibleBurgers ν f //
    UnitSpatialPeriodsOn (Ici (0 : ℝ)) v.velocity}

def toBurgers {ν : ℝ} {f : VelocityField}
    (v : PeriodicPressureFree ν f) : PeriodicBurgers ν f := by
  let w : PressureFreeScope.FreeCompetitor ν f := {
    velocity := v.val.velocity
    pressure := v.val.pressure
    velocity_smooth := v.val.velocity_smooth
    pressure_smooth := v.val.pressure_smooth
    zero_initial_velocity := v.val.zero_initial_velocity
    divergence_free := v.val.divergence_free
    navier_stokes := v.val.navier_stokes
    pressure_gradient_zero := v.property
  }
  exact ⟨w.toBurgers,v.val.velocity_periodic⟩

def toPressureFree {ν : ℝ} {f : VelocityField}
    (v : PeriodicBurgers ν f) : PeriodicPressureFree ν f := by
  let w := v.val.toFree
  refine ⟨{
    velocity := w.velocity
    pressure := w.pressure
    velocity_smooth := w.velocity_smooth
    pressure_smooth := w.pressure_smooth
    velocity_periodic := v.property
    zero_initial_velocity := w.zero_initial_velocity
    divergence_free := w.divergence_free
    navier_stokes := w.navier_stokes
  },w.pressure_gradient_zero⟩

theorem periodic_existence_iff (ν : ℝ) (f : VelocityField) :
    Nonempty (PeriodicPressureFree ν f) ↔ Nonempty (PeriodicBurgers ν f) :=
  ⟨fun ⟨v⟩ => ⟨toBurgers v⟩,fun ⟨v⟩ => ⟨toPressureFree v⟩⟩

/-- The force remains outside the viscosity quantifier on both sides. -/
theorem fixed_force_uniform_exclusion_iff (f : VelocityField) :
    (∀ ν : ℝ, 0 < ν → ¬ Nonempty (PeriodicPressureFree ν f)) ↔
      (∀ ν : ℝ, 0 < ν → ¬ Nonempty (PeriodicBurgers ν f)) := by
  constructor
  · intro h ν hν hv
    exact h ν hν ((periodic_existence_iff ν f).mpr hv)
  · intro h ν hν hv
    exact h ν hν ((periodic_existence_iff ν f).mp hv)

/-- The force chosen for ν is excluded at that same ν. This theorem
contains no assertion at a different viscosity. -/
theorem construction_matching_exclusion (ν : ℝ) (hν : 0 < ν) :
    ∃ U : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      NavierStokes.PeriodicPaper.CandidateProperties ν U P f K ∧
      ¬ Nonempty (PeriodicBurgers ν f) := by
  obtain ⟨U,P,f,K,h,_,_⟩ := FullMean.periodic_zero_mean_force ν hν
  refine ⟨U,P,f,K,h,?_⟩
  rintro ⟨v⟩
  exact PressureFreeScope.periodic_burgers_excluded hν h v.val v.property

#print axioms periodic_existence_iff
#print axioms fixed_force_uniform_exclusion_iff
#print axioms construction_matching_exclusion
end UniformScope
