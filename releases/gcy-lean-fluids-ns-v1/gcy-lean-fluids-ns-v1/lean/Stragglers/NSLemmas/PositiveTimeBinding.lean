import FinalTheorem
import NSLemmas.PositiveTime

/- GCY. Binding of the positive-time exclusion to the exact force of OpenAI's
Corollary 10.6 (`NavierStokes.PeriodicPaper.periodic_corollary`). -/
noncomputable section
open Set
open scoped ContDiff
namespace NSLemmas.PositiveTime
open NavierStokes NavierStokes.ProblemStatement NavierStokes.ComparatorBridge

/-- For every viscosity, the candidate of Corollary 10.6 and its exact force admit
no competitor that repeats in velocity and pressure, is continuous from `t = 0`,
is smooth only for `t > 0`, and starts from rest. -/
theorem positive_time_exclusion_exact_force {ν : ℝ} (hν : 0 < ν) :
    ∃ (u : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space),
      NavierStokes.PeriodicPaper.CandidateProperties ν u p f K ∧
      ∀ (v : VelocityField) (q : PressureField),
        ContinuousOn v futureDomain →
        ContDiffOn ℝ ∞ v (Ioi (0 : ℝ) ×ˢ (univ : Set Space)) →
        ContDiffOn ℝ ∞ q (Ioi (0 : ℝ) ×ˢ (univ : Set Space)) →
        UnitSpatialPeriodsOn (Ici (0 : ℝ)) v →
        UnitSpatialPeriodsOn (Ici (0 : ℝ)) q →
        (∀ x, v (0, x) = 0) →
        (∀ t : ℝ, 0 < t → ∀ x, spatialDivergence v t x = 0) →
        (∀ t : ℝ, 0 < t → ∀ x,
          NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x = f (t, x)) →
        False := by
  obtain ⟨u, p, f, K, h, _⟩ := NavierStokes.PeriodicPaper.periodic_corollary ν hν
  refine ⟨u, p, f, K, h, ?_⟩
  intro v q hvc hv hq hpv hpq hv0 hdv hNS
  exact S_exclusion hν h.velocity_smooth h.pressure_smooth h.velocity_periodic
    h.pressure_periodic h.zero_initial_velocity h.divergence_free h.navier_stokes
    h.speed_unbounded hvc hv hq hpv hpq hv0 hdv hNS

end NSLemmas.PositiveTime

#print axioms NSLemmas.PositiveTime.positive_time_exclusion_exact_force
