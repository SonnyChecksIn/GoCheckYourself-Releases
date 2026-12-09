import ForcePrinted
import StatementBridge
noncomputable section
namespace ForcedBreakdown
open JustCheckin

                                                                 
                                                                      
def ForcedPeriodicStatement : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ f : Velocity, PrintedForce f ∧
    ¬ (∃ u : Velocity, ∃ p : Pressure,
      Statement.PrintedSolution ν f u p ∧ Statement.Periodic p)
end ForcedBreakdown
