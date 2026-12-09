import FinalSpec
import NavierStokes.ComparatorTheorem
noncomputable section
namespace ForcedBreakdown
open JustCheckin StatementBridge

                                                                                       
theorem forced_periodic_from_rest : ForcedPeriodicStatement := by
  intro ν hν
  obtain ⟨u,p,f,K,h,hno⟩ := NavierStokes.PeriodicPaper.periodic_corollary ν hν
  have he := NavierStokes.ComparatorBridge.option_D_same_force_of_paper_candidate h hno
  refine ⟨Function.uncurry (NavierStokes.ComparatorBridge.toComparator f), (printed_force_iff_comparator _).mpr he.2.1, ?_⟩
  rintro ⟨v,q,hsol⟩
  exact he.2.2 ⟨curryField v,curryField q,
    (periodic_solution_iff ν _ v q).mp hsol⟩
end ForcedBreakdown
#print axioms ForcedBreakdown.forced_periodic_from_rest

