import PressureSolution
import InheritedDefinitions

                                                                                     
noncomputable section
namespace JustExploringInherited
open JustExploringPressure JustExploringTime JustExploringFlow

theorem domain_same : JustExploringTime.domain = InheritedPressure.domain := rfl

theorem residual_same (nu : ℝ) (u : Velocity) (p : Pressure) (z : SpaceTime) :
    JustExploringFlow.residual nu u p z = InheritedPressure.residual nu u p (fun _ => 0) z := by
  unfold JustExploringFlow.residual InheritedPressure.residual
  simp only [sub_zero]
  rfl

theorem local_to_inherited (nu : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure)
    (h : PrintedUnforced nu u0 u p) :
    InheritedPressure.PrintedSolution nu u0 (fun _ => 0) u p := by
  refine ⟨h.velocity_smooth,h.pressure_smooth,?_,h.incompressible,h.initial,h.velocity_periodic⟩
  intro z hz
  rw [← residual_same]
  exact h.momentum z hz

theorem inherited_to_local (nu : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure)
    (h : InheritedPressure.PrintedSolution nu u0 (fun _ => 0) u p) :
    PrintedUnforced nu u0 u p := by
  refine ⟨h.velocity_smooth,h.pressure_smooth,?_,h.incompressible,h.initial,h.velocity_periodic⟩
  intro z hz
  rw [residual_same]
  exact h.momentum z hz

theorem corrected_to_inherited (nu : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure)
    (h : PeriodicPressureUnforced nu u0 u p) :
    InheritedPressure.CorrectedSolution nu u0 (fun _ => 0) u p :=
  ⟨local_to_inherited nu u0 u p h.toPrintedUnforced,h.pressure_periodic⟩

theorem inherited_corrected_to_local (nu : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure)
    (h : InheritedPressure.CorrectedSolution nu u0 (fun _ => 0) u p) :
    PeriodicPressureUnforced nu u0 u p :=
  ⟨inherited_to_local nu u0 u p h.toPrintedSolution,h.pressure_periodic⟩

theorem inherited_normalize (nu : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure)
    (h : InheritedPressure.PrintedSolution nu u0 (fun _ => 0) u p) :
    ∃ w q, InheritedPressure.CorrectedSolution nu u0 (fun _ => 0) w q := by
  obtain ⟨w,q,hq⟩ := normalize_unforced nu u0 u p (inherited_to_local nu u0 u p h)
  exact ⟨w,q,corrected_to_inherited nu u0 w q hq⟩

theorem inherited_existence_iff (nu : ℝ) (u0 : Space → Space) :
    (∃ u p, InheritedPressure.PrintedSolution nu u0 (fun _ => 0) u p) ↔
      (∃ u p, InheritedPressure.CorrectedSolution nu u0 (fun _ => 0) u p) := by
  constructor
  · rintro ⟨u,p,h⟩
    exact inherited_normalize nu u0 u p h
  · rintro ⟨u,p,h⟩
    exact ⟨u,p,h.toPrintedSolution⟩

end JustExploringInherited
#print axioms JustExploringInherited.domain_same
#print axioms JustExploringInherited.residual_same
#print axioms JustExploringInherited.local_to_inherited
#print axioms JustExploringInherited.inherited_to_local
#print axioms JustExploringInherited.corrected_to_inherited
#print axioms JustExploringInherited.inherited_corrected_to_local
#print axioms JustExploringInherited.inherited_normalize
#print axioms JustExploringInherited.inherited_existence_iff
