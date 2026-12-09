import FullMean
import PressureMean
import SpatialShift

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology
set_option maxHeartbeats 2000000
namespace PrintedClassScope
open NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration

/-- The printed class: velocity periodic, pressure unrestricted. -/
structure PrintedCompetitor (ν : ℝ) (f : VelocityField) where
  velocity : VelocityField
  pressure : PressureField
  velocity_smooth : ContDiffOn ℝ ∞ velocity futureDomain
  pressure_smooth : ContDiffOn ℝ ∞ pressure futureDomain
  velocity_periodic : UnitSpatialPeriodsOn (Ici (0 : ℝ)) velocity
  zero_initial_velocity : ∀ x : Space, velocity (0,x) = 0
  divergence_free : ∀ t ∈ Ici (0 : ℝ), ∀ x : Space, spatialDivergence velocity t x = 0
  navier_stokes : ∀ t > (0 : ℝ), ∀ x : Space,
    NavierStokesR3.ProblemStatement.navierStokesResidual ν velocity pressure t x = f (t,x)

def MeanZeroVelocity (u : VelocityField) : Prop :=
  ∀ t ≥ (0 : ℝ), (∫ x in NavierStokes.PeriodicPaper.fundamentalCube, u (t,x)) = 0

/-- The force mean theorem plus periodic mean balance gives the exclusion for OpenAI's forced periodic force
for the zero-mean-velocity printed class, at the matching viscosity. -/
theorem matching_zero_mean_competitor_excluded {ν : ℝ} (hν : 0 < ν)
    {U f : VelocityField} {P : PressureField} {K : Set Space}
    (h : NavierStokes.PeriodicPaper.CandidateProperties ν U P f K)
    (hM : ∀ t : ℝ, (∫ x in NavierStokes.PeriodicPaper.fundamentalCube, f (t,x)) = 0)
    (v : PrintedCompetitor ν f) (hvM : MeanZeroVelocity v.velocity) : False := by
  let c := CellMean.center
  let us := SpatialShift.field c v.velocity
  let ps := SpatialShift.field c v.pressure
  let fs := SpatialShift.field c f
  have hu : ContDiffOn ℝ ∞ us futureDomain := SpatialShift.smooth c v.velocity_smooth
  have hp : ContDiffOn ℝ ∞ ps futureDomain := SpatialShift.smooth c v.pressure_smooth
  have hf : ContDiffOn ℝ ∞ fs futureDomain := SpatialShift.smooth c h.force_smooth.contDiffOn
  have hup : UnitSpatialPeriodsOn (Ioi (0 : ℝ)) us := by
    intro t ht x i
    exact SpatialShift.periodic c v.velocity_periodic t
      (le_of_lt (show 0 < t from ht)) x i
  have hfp : UnitSpatialPeriodsOn (Ioi (0 : ℝ)) fs := by
    intro t ht x i
    exact SpatialShift.periodic c h.force_periodic t
      (le_of_lt (show 0 < t from ht)) x i
  have hMu : ∀ t > (0 : ℝ), cubeIntegral (fun x => us (t,x)) = 0 := by
    intro t ht
    change cubeIntegral (fun x => v.velocity (t,x+CellMean.center)) = 0
    rw [← CellMean.centered_integral_eq_cubeIntegral (fun x => v.velocity (t,x))]
    exact hvM t ht.le
  have hMf : ∀ t > (0 : ℝ), cubeIntegral (fun x => fs (t,x)) = 0 := by
    intro t _
    change cubeIntegral (fun x => f (t,x+CellMean.center)) = 0
    rw [← CellMean.centered_integral_eq_cubeIntegral (fun x => f (t,x))]
    exact hM t
  have hd : ∀ t > (0 : ℝ), ∀ x : Space, spatialDivergence us t x = 0 := by
    intro t ht x
    rw [SpatialShift.divergence_eq]
    exact v.divergence_free t ht.le (x+c)
  have hn : ∀ t > (0 : ℝ), ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν us ps t x = fs (t,x) := by
    intro t ht x
    rw [SpatialShift.residual_eq]
    exact v.navier_stokes t ht (x+c)
  have hps := PressureMean.pressure_periodic_positive hu hp hf hup hfp hMu hMf hd hn
  have hpo : UnitSpatialPeriodsOn (Ioi (0 : ℝ)) v.pressure := by
    intro t ht x i
    have he := hps t ht (x-c) i
    change v.pressure (t,((x-c)+coordinateVector i)+c) = v.pressure (t,(x-c)+c) at he
    have hl : ((x-c)+coordinateVector i)+c = x+coordinateVector i := by abel
    simpa only [hl,sub_add_cancel] using he
  have hpc := PressureMean.periodic_closed_of_positive v.pressure_smooth hpo
  have vg : NavierStokes.PeriodicPaper.GlobalSmoothSolution ν f := {
    velocity := v.velocity
    pressure := v.pressure
    velocity_smooth := v.velocity_smooth
    pressure_smooth := v.pressure_smooth
    velocity_periodic := v.velocity_periodic
    pressure_periodic := hpc
    zero_initial_velocity := v.zero_initial_velocity
    divergence_free := v.divergence_free
    navier_stokes := v.navier_stokes
  }
  exact h.no_global_solution hν ⟨vg⟩

theorem periodic_zero_mean_exclusion (ν : ℝ) (hν : 0 < ν) :
    ∃ U : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      NavierStokes.PeriodicPaper.CandidateProperties ν U P f K ∧
      (∀ t : ℝ, (∫ x in NavierStokes.PeriodicPaper.fundamentalCube, f (t,x)) = 0) ∧
      (∀ v : PrintedCompetitor ν f, ¬ MeanZeroVelocity v.velocity) := by
  obtain ⟨U,P,f,K,h,_,hM⟩ := FullMean.periodic_zero_mean_force ν hν
  exact ⟨U,P,f,K,h,hM,fun v hv => matching_zero_mean_competitor_excluded hν h hM v hv⟩

#print axioms matching_zero_mean_competitor_excluded
#print axioms periodic_zero_mean_exclusion
end PrintedClassScope
