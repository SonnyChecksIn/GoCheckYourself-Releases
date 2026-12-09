import PressureSolution

                                                                                 
noncomputable section
open Set
namespace JustExploringFlow
open JustExploringPressure JustExploringTime

@[simp] theorem partial_zero (j : Fin 3) : spacePartial (fun _ => (0 : Space)) j = fun _ => 0 := by
  funext z
  simp [spacePartial,D]

@[simp] theorem gradient_zero : gradient (fun _ => (0 : ℝ)) = fun _ => 0 := by
  funext z j
  simp [gradient,spacePartial,D]

theorem zero_printed (nu : ℝ) :
    PrintedUnforced nu (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨contDiffOn_const,contDiffOn_const,?_,?_,?_,?_⟩
  · intro z hz
    simp [residual,D,laplacian]
  · intro z hz
    simp [divergence,spacePartial,D]
  · intro x
    rfl
  · intro z hz j
    rfl

theorem zero_periodic (nu : ℝ) :
    PeriodicPressureUnforced nu (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨zero_printed nu,?_⟩
  intro z hz j
  rfl

theorem normalize_zero_datum (nu : ℝ) :
    ∃ w q, PeriodicPressureUnforced nu (fun _ => 0) w q :=
  normalize_unforced nu (fun _ => 0) (fun _ => 0) (fun _ => 0) (zero_printed nu)

end JustExploringFlow
#print axioms JustExploringFlow.zero_printed
#print axioms JustExploringFlow.partial_zero
#print axioms JustExploringFlow.gradient_zero
#print axioms JustExploringFlow.zero_periodic
#print axioms JustExploringFlow.normalize_zero_datum
