/-
c-closures, 27 Oct 2026. GCY.
ZERO-EXTENDED-IDENTITY at the level of the statement (C): there EXIST a start satisfying the book's Lean
class of printed starts (condition (4)) and a force satisfying the book's Lean class of printed forces
(condition (5)) for which no weak solution of the zero-extended identity exists, for each of the four
sign choices of the identity.
-/
import ZeroExtended
import ZeroExtendedStart
import SettleCommonForce

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace CClosures
open JustCheckin JustCheckin.Statement NSLemmas.Targets

/-- The statement (C) with the zero-extended identity required for divergence-free tests, together with ANY
further condition `Q` on the weak solution (a pressure condition, an energy condition, an erratum condition):
no solution exists. -/
theorem C_zero_extended_identity_extra (σ τ ν : ℝ) (hσ : σ ^ 2 = 1)
    (Q : Velocity → Pressure → Prop) :
    ∃ (u₀ : R3 → R3) (f : R3 → ℝ → R3),
      NavierStokes.Comparator.InitialVelocityConditionDecay u₀ ∧
      NavierStokes.Comparator.ForceConditionDecay f ∧
      ¬ ∃ (u : Velocity) (p : Pressure), LocallySquareIntegrable u ∧ HasInitialTrace u u₀ ∧
          ZeroExtendedIdentitySol σ τ ν (fun z => f z.1 z.2) u p ∧ Q u p := by
  refine ⟨startField, fun _ _ => 0, startField_clay, zero_force_decay, ?_⟩
  rintro ⟨u, p, h1, h2, h3, -⟩
  exact no_weak_solution_zero_extended_sol startField startField_smooth startField_compact
    startField_div startField_ne_zero σ τ ν hσ ⟨u, p, h1, h2, h3⟩

theorem C_zero_extended_identity (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ∃ (u₀ : R3 → R3) (f : R3 → ℝ → R3),
      NavierStokes.Comparator.InitialVelocityConditionDecay u₀ ∧
      NavierStokes.Comparator.ForceConditionDecay f ∧
      ¬ ∃ (u : Velocity) (p : Pressure), LocallySquareIntegrable u ∧ HasInitialTrace u u₀ ∧
          ZeroExtendedIdentity σ τ ν (fun z => f z.1 z.2) u p := by
  refine ⟨startField, fun _ _ => 0, startField_clay, zero_force_decay, ?_⟩
  exact no_weak_solution_zero_extended startField startField_smooth startField_compact
    startField_div startField_ne_zero σ τ ν hσ

end CClosures
