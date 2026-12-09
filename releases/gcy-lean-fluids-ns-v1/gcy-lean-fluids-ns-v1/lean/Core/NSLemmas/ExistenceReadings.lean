import InheritedBridge

/- GCY. Exact unforced existence part of M.
Energy equality and the Galilean change of initial mean are separate. -/
noncomputable section
namespace NSLemmas

theorem M_printed_periodic_pressure (ν : ℝ) (u0 : JustExploringPressure.Space → JustExploringPressure.Space) :
    (∃ u p, InheritedPressure.PrintedSolution ν u0 (fun _ => 0) u p) ↔
      (∃ u p, InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p) :=
  JustExploringInherited.inherited_existence_iff ν u0

theorem M_intermediate_existence (ν : ℝ) (u0 : JustExploringPressure.Space → JustExploringPressure.Space)
    (C : InheritedPressure.Velocity → InheritedPressure.Pressure → Prop)
    (hlo : ∀ u p, InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p → C u p)
    (hhi : ∀ u p, C u p → InheritedPressure.PrintedSolution ν u0 (fun _ => 0) u p) :
    (∃ u p, C u p) ↔
      (∃ u p, InheritedPressure.PrintedSolution ν u0 (fun _ => 0) u p) := by
  constructor
  · rintro ⟨u,p,h⟩
    exact ⟨u,p,hhi u p h⟩
  · intro h
    obtain ⟨u,p,hp⟩ := (M_printed_periodic_pressure ν u0).mp h
    exact ⟨u,p,hlo u p hp⟩

end NSLemmas
