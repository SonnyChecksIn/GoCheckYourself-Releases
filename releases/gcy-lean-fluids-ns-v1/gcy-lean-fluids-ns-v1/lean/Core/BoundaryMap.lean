/- Boundary map for the periodic-pressure question. GCY, 2026.
(a),(b): the checked escape theorem and its periodic-pressure obstruction;
the pressure distinction is credited to Tao (arXiv 2011; Analysis & PDE 2013).
(c): a corollary of OpenAI's periodic construction (NavierStokesAndEuler,
commit f9e8bc5, Apache-2.0). OpenAI supplies the smooth forced breakdown
proof. Elgindi (2019) is a related forced-Euler precedent at C^{1,alpha}, not
a proof of this smooth Navier-Stokes theorem. No assertion of (A) or (B).
-/
import StatementBridge
import PressureEscapeRefutation
import NavierStokes.ComparatorTheorem

noncomputable section
open Set
open scoped ContDiff
namespace JustCheckin.BoundaryMap
open JustCheckin Statement
open StatementBridge

/-- (a) Printed pressure class: the full nonzero-tail escape theorem. -/
theorem printed_escape :
    ∀ ν : ℝ, 0 < ν → ∀ f : Velocity, Statement.ForceAdmissible f →
      ∃ (u w : Velocity) (p π : Pressure) (Y : ℝ → Space),
        Statement.EscapeConclusion ν f u w p π Y :=
  A3.PressureBoundary.printed_escape_from_rest

/-- (b) Keeping the exact escape conclusion while requiring periodic pressure is false. -/
theorem periodic_escape_refuted :
    ¬ (∀ ν : ℝ, 0 < ν → ∀ f : Velocity, Statement.ForceAdmissible f →
      ∃ (u w : Velocity) (p π : Pressure) (Y : ℝ → Space),
        Statement.EscapeConclusion ν f u w p π Y ∧ Statement.Periodic p) :=
  A3.PressureBoundary.no_periodic_pressure_escape_statement

/-- The zero-datum strengthening in OpenAI's construction, before its
final existential (D) wrapper. No zero-datum conclusion is inferred solely
from that weaker existential wrapper. -/
theorem openai_periodic_breakdown_from_rest (ν : ℝ) (hν : 0 < ν) :
    ∃ g : Space → ℝ → Space, NavierStokes.Comparator.ForceConditionPeriodic g ∧
      ¬ (∃ v p, NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic
        ν (fun _ => 0) g v p) := by
  obtain ⟨u,p,f,K,h,hno⟩ := NavierStokes.PeriodicPaper.periodic_corollary ν hν
  have he := NavierStokes.ComparatorBridge.option_D_same_force_of_paper_candidate h hno
  exact ⟨_,he.2.1,he.2.2⟩

/-- (c) Even after deleting every escape-tail requirement, universal smooth
existence with periodic pressure is false, from rest, for every positive ν.
The universal input class here is smooth periodic forcing. OpenAI's witness
satisfies the stronger all-joint-derivatives rapid-decay class. -/
theorem periodic_smooth_existence_refuted (ν : ℝ) (hν : 0 < ν) :
    ¬ (∀ f : Velocity, Smooth f → Statement.Periodic f →
      ∃ u : Velocity, ∃ p : Pressure,
        Statement.PrintedSolution ν f u p ∧ Statement.Periodic p) := by
  obtain ⟨g,hg,hno⟩ := openai_periodic_breakdown_from_rest ν hν
  intro hall
  obtain ⟨u,p,hu⟩ := hall (Function.uncurry g) hg.smooth
    ((periodic_iff (Function.uncurry g)).mpr hg.isOnePeriodic)
  exact hno ⟨curryField u,curryField p,
    (periodic_solution_iff ν (Function.uncurry g) u p).mp hu⟩

/-- The corresponding exact force-class corollary in OpenAI's vocabulary. -/
theorem periodic_decay_existence_refuted (ν : ℝ) (hν : 0 < ν) :
    ¬ (∀ g : Space → ℝ → Space, NavierStokes.Comparator.ForceConditionPeriodic g →
      ∃ v p, NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic
        ν (fun _ => 0) g v p) := by
  obtain ⟨g,hg,hno⟩ := openai_periodic_breakdown_from_rest ν hν
  intro hall
  exact hno (hall g hg)

/-- The immediate corollary of the final existential (D) wrapper, with its
initial-data quantifier retained exactly. -/
theorem openai_D_universal_existence_refuted (ν : ℝ) (hν : 0 < ν) :
    ¬ (∀ u₀ : Space → Space, NavierStokes.Comparator.InitialVelocityConditionPeriodic u₀ →
      ∀ g : Space → ℝ → Space, NavierStokes.Comparator.ForceConditionPeriodic g →
      ∃ v p, NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ g v p) := by
  obtain ⟨u₀,g,hu,hg,hno⟩ := NavierStokes.ComparatorBridge.navier_stokes_breakdown_periodic ν hν
  intro hall
  exact hno (hall u₀ hu g hg)

/-- Removing the escape tail allows the zero solution for zero force.
This is a control for the statement boundary, not an attempt at (A) or (B). -/
theorem zero_force_periodic_solution (ν : ℝ) :
    Statement.PrintedSolution ν (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
      Statement.Periodic (fun _ : SpaceTime => (0 : ℝ)) := by
  refine ⟨⟨contDiffOn_const,contDiffOn_const,?_,?_,(by intro x; rfl),
    (by intro z hz j; rfl)⟩,(by intro z hz j; rfl)⟩
  · intro z hz
    have hpartial (j : Fin 3) :
        Statement.partial j (fun _ : SpaceTime => (0 : Space)) = (fun _ => 0) := by
      funext q
      simp [Statement.partial,Statement.derivative]
    have hL : Statement.laplacian (fun _ => 0) z = 0 := by
      unfold Statement.laplacian
      simp only [hpartial]
      simp
    have hG : Statement.gradient (fun _ => 0) z = 0 := by
      unfold Statement.gradient
      have he : (fun j => Statement.partial j (fun _ : SpaceTime => (0 : ℝ)) z) =
          (0 : Coords) := by
        funext j
        simp [Statement.partial,Statement.derivative]
      rw [he]
      exact map_zero _
    unfold Statement.residual
    rw [hL,hG]
    simp [Statement.timePartial,Statement.derivative]
  · intro z hz
    simp [Statement.divergence,Statement.partial,Statement.derivative]

end JustCheckin.BoundaryMap
#print axioms JustCheckin.BoundaryMap.printed_escape
#print axioms JustCheckin.BoundaryMap.periodic_escape_refuted
#print axioms JustCheckin.BoundaryMap.openai_periodic_breakdown_from_rest
#print axioms JustCheckin.BoundaryMap.periodic_smooth_existence_refuted
#print axioms JustCheckin.BoundaryMap.periodic_decay_existence_refuted
#print axioms JustCheckin.BoundaryMap.zero_force_periodic_solution
#print axioms JustCheckin.BoundaryMap.openai_D_universal_existence_refuted
