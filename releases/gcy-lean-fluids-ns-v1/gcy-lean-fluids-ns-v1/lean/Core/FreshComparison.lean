import FreshReference
import ExtractionProjection
import FinalTheorem

noncomputable section
open Set
open scoped ContDiff
namespace FreshComparison
open JustCheckin JustCheckin.StatementBridge

theorem force_iff (g : Space → ℝ → Space) :
    FreshReference.ForceConditionPeriodic g ↔
      NavierStokes.Comparator.ForceConditionPeriodic g := by
  constructor <;> intro h <;> exact ⟨⟨h.smooth⟩, h.isOnePeriodic, h.decay⟩

theorem initial_iff (u₀ : Space → Space) :
    FreshReference.InitialVelocityConditionPeriodic u₀ ↔
      NavierStokes.Comparator.InitialVelocityConditionPeriodic u₀ := by
  constructor <;> intro h <;> exact ⟨⟨h.div_free,h.smooth⟩,h.isOnePeriodic⟩

theorem solution_iff (ν : ℝ) (u₀ : Space → Space) (g v : Space → ℝ → Space)
    (p : Space → ℝ → ℝ) :
    FreshReference.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ g v p ↔
      NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ g v p := by
  constructor <;> intro h <;>
    exact ⟨⟨h.navier_stokes,h.div_free,h.initial_condition,h.velocity_smooth,h.pressure_smooth⟩,
      h.isOnePeriodic_velocity,h.isOnePeriodic_pressure⟩

                                                                                     
theorem reference_D (ν : ℝ) (hν : ν > 0) :
    ∃ (u₀ : Space → Space) (f : Space → ℝ → Space),
      FreshReference.InitialVelocityConditionPeriodic u₀ ∧
      FreshReference.ForceConditionPeriodic f ∧
      ¬ (∃ v p, FreshReference.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ f v p) := by
  obtain ⟨f,hf,hno⟩ := ForcedBreakdown.forced_periodic_from_rest ν hν
  refine ⟨fun _ => 0, curryField f,
    (initial_iff _).mpr NavierStokes.ComparatorBridge.zero_initial_condition,
    (force_iff _).mpr ((ForcedBreakdown.printed_force_iff_comparator f).mp hf), ?_⟩
  rintro ⟨v,p,h⟩
  apply hno
  refine ⟨Function.uncurry v,Function.uncurry p,?_⟩
  exact (periodic_solution_iff ν f _ _).mpr ((solution_iff ν _ _ _ _).mp h)

                                                                         
                                                                                     
theorem globally_smooth_force_from_rest (ν : ℝ) (hν : 0 < ν) :
    ∃ f : Velocity, ContDiff ℝ ∞ f ∧ ForcedBreakdown.PrintedForce f ∧
      ¬ (∃ u : Velocity, ∃ p : Pressure,
        Statement.PrintedSolution ν f u p ∧ Statement.Periodic p) := by
  obtain ⟨u,p,f,K,h,hno⟩ := NavierStokes.PeriodicPaper.periodic_corollary ν hν
  have he := NavierStokes.ComparatorBridge.option_D_same_force_of_paper_candidate h hno
  refine ⟨Function.uncurry (NavierStokes.ComparatorBridge.toComparator f), ?_,
    (ForcedBreakdown.printed_force_iff_comparator _).mpr he.2.1, ?_⟩
  · exact h.force_smooth.comp (contDiff_snd.prodMk contDiff_fst)
  · rintro ⟨v,q,hs⟩
    exact he.2.2 ⟨curryField v,curryField q,(periodic_solution_iff ν _ v q).mp hs⟩

end FreshComparison
#print axioms FreshComparison.reference_D
#print axioms FreshComparison.globally_smooth_force_from_rest
