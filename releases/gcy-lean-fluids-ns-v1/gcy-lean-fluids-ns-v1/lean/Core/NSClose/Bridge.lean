import NSClose.Literal
import FinalTheorem

/- Bridge from the literal class to the book's concrete statements:
   ErratumScope.VelocityUnrestricted (definition copied verbatim from the 22 Oct packet)
   and OpenAI's forced periodic force (ForcedBreakdown.forced_periodic_from_rest). -/
set_option autoImplicit false
noncomputable section
open Set
open JustCheckin JustCheckin.StatementBridge
namespace NSCloseBridge

/-- Verbatim copy of `ErratumScope.VelocityUnrestricted` (22 Oct packet, ErratumScope.lean). -/
def VelocityUnrestricted (ν : ℝ) (f u : Velocity) (p : Pressure) : Prop :=
  NavierStokes.Comparator.NavierStokesExistenceAndSmoothness ν (fun _ => 0)
    (curryField f) (curryField u) (curryField p) ∧ Statement.Periodic p

theorem literal_of_unrestricted (ν : ℝ) (f u : Velocity) (p : Pressure)
    (h : VelocityUnrestricted ν f u p) : NSClose.LiteralSolution ν f u p := by
  obtain ⟨h, hp⟩ := h
  refine ⟨h.velocity_smooth, h.pressure_smooth, ?_, ?_, h.initial_condition, hp⟩
  · intro z hz
    exact (momentum_iff ν f u p h.velocity_smooth h.pressure_smooth z.1 z.2 hz.2).mpr
      (h.navier_stokes z.1 z.2 hz.2)
  · intro z hz
    rw [divergence_eq u h.velocity_smooth z.1 z.2 hz.2]
    exact h.div_free z.1 z.2 hz.2

theorem unrestricted_of_literal (ν : ℝ) (f u : Velocity) (p : Pressure)
    (h : NSClose.LiteralSolution ν f u p) : VelocityUnrestricted ν f u p := by
  refine ⟨⟨?_, ?_, h.initial_rest, h.velocity_smooth, h.pressure_smooth⟩, h.pressure_periodic⟩
  · intro x t ht
    exact (momentum_iff ν f u p h.velocity_smooth h.pressure_smooth x t ht).mp
      (h.momentum (x,t) ⟨mem_univ _,ht⟩)
  · intro x t ht
    rw [← divergence_eq u h.velocity_smooth x t ht]
    exact h.incompressible (x,t) ⟨mem_univ _,ht⟩

/-- The literal class is exactly `VelocityUnrestricted`. -/
theorem literal_iff_unrestricted (ν : ℝ) (f u : Velocity) (p : Pressure) :
    NSClose.LiteralSolution ν f u p ↔ VelocityUnrestricted ν f u p :=
  ⟨unrestricted_of_literal ν f u p, literal_of_unrestricted ν f u p⟩

/-- Concrete form for OpenAI's force: for every ν > 0 there is a force satisfying the printed
(8)-(9) conditions (OpenAI's forced periodic force) such that every velocity-unrestricted competitor from rest has
a nonzero period defect solving the pressure-free, zero-data, divergence-free defect system. -/
theorem openai_force_literal_competitors :
    ∀ ν : ℝ, 0 < ν → ∃ f : Velocity, ForcedBreakdown.PrintedForce f ∧
      ∀ (u : Velocity) (p : Pressure), VelocityUnrestricted ν f u p →
        ∃ j : Fin 3, (∃ z ∈ domain, NSClose.defect j u z ≠ 0) ∧
          (∀ z ∈ domain,
            Statement.timePartial (NSClose.defect j u) z +
              Statement.derivative (NSClose.defect j u) z (NSClose.shift j u z, 0) +
              Statement.derivative u z (NSClose.defect j u z, 0) -
              ν • Statement.laplacian (NSClose.defect j u) z = 0) ∧
          (∀ z ∈ domain, Statement.divergence (NSClose.defect j u) z = 0) ∧
          (∀ x : Space, NSClose.defect j u (x, 0) = 0) := by
  intro ν hν
  obtain ⟨f, hf, hno⟩ := ForcedBreakdown.forced_periodic_from_rest ν hν
  exact ⟨f, hf, fun u p h =>
    NSClose.competitor_carries_nonzero_defect ν f hf.periodic hno u p
      (literal_of_unrestricted ν f u p h)⟩

end NSCloseBridge

#print axioms NSCloseBridge.literal_iff_unrestricted
#print axioms NSCloseBridge.openai_force_literal_competitors
