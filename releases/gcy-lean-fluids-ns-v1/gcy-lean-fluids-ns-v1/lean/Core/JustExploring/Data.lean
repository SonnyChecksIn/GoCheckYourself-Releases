                                         
import JustExploring.Examples
import JustExploring.Dictionary

open Set
open scoped ContDiff BigOperators

namespace ClayWording

structure PeriodicData (u0 : Vec → Vec) (f : Velocity) : Prop where
  initial_smooth : ContDiff ℝ ∞ u0
  initial_periodic : ∀ x j, u0 (x + unit j) = u0 x
  initial_incompressible : ∀ x, ∑ j, (fderiv ℝ u0 x (unit j)) j = 0
  force_smooth : Smooth f
  force_periodic : Periodic f
  force_decay : ∀ m K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z ∈ domain,
    ‖iteratedFDerivWithin ℝ m f domain z‖ ≤ C / (1 + z.2) ^ K

def PrintedProblem (ν : ℝ) (u0 : Vec → Vec) (f u : Velocity) (p : Pressure) : Prop :=
  0 < ν ∧ PeriodicData u0 f ∧ PrintedSolution ν u0 f u p

def CorrectedProblem (ν : ℝ) (u0 : Vec → Vec) (f w : Velocity) (π : Pressure) : Prop :=
  0 < ν ∧ PeriodicData u0 f ∧ CorrectedSolution ν u0 f w π

theorem zero_data : PeriodicData (fun _ => 0) (fun _ => 0) := by
  refine ⟨contDiff_const, ?_, ?_, contDiffOn_const, ?_, ?_⟩
  · intro x j
    rfl
  · intro x
    simp
  · intro z hz j
    rfl
  · intro m K
    refine ⟨1, by norm_num, ?_⟩
    intro z hz
    have ht : 0 ≤ z.2 := hz.2
    simp only [iteratedFDerivWithin_fun_zero, Pi.zero_apply, norm_zero]
    exact div_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
      (pow_nonneg (show (0 : ℝ) ≤ 1 + z.2 by linarith) K)

theorem printed_problem_slide_iff {w f : Velocity} {π : Pressure} {u0 : Vec → Vec}
    {Y c : ℝ → Vec} (ν : ℝ) (hν : 0 < ν)
    (hw : Smooth w) (hπ : Smooth π) (hperiod : Periodic π)
    (hY : SmoothPath Y) (hc : SmoothPath c) (hY0 : Y 0 = 0) (hv0 : speed Y 0 = 0)
    (hf : PeriodicData u0 f) (hh : PeriodicData u0 (slideForce Y c f)) :
    CorrectedProblem ν u0 (slideForce Y c f) w π ↔
      PrintedProblem ν u0 f (slideVelocity Y w) (slidePressure Y c π) := by
  have he := slide_solution_iff (f := f) (u0 := u0) ν hν hw hπ hperiod hY hc hY0 hv0
  constructor
  · intro h
    exact ⟨hν, hf, he.mp h.2.2⟩
  · intro h
    exact ⟨hν, hh, he.mpr h.2.2⟩

theorem zero_data_nonuniqueness_in_printed_problem (ν : ℝ) (hν : 0 < ν)
    {Y : ℝ → Vec} (hY : SmoothPath Y) (hY0 : Y 0 = 0) (hv0 : speed Y 0 = 0)
    (hnonzero : ∃ t ∈ times, Y t ≠ 0) :
    PrintedProblem ν (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
    PrintedProblem ν (fun _ => 0) (fun _ => 0) (driftVelocity Y) (driftPressure Y) ∧
    FiniteCellEnergy (fun _ => 0) ∧ FiniteCellEnergy (driftVelocity Y) ∧
    (∃ z ∈ domain, driftVelocity Y z ≠ (0 : Vec)) := by
  rcases zero_data_nonuniqueness ν hν hY hY0 hv0 hnonzero with ⟨h0, hd, he0, hed, hne⟩
  exact ⟨⟨hν, zero_data, h0⟩, ⟨hν, zero_data, hd⟩, he0, hed, hne⟩

end ClayWording
