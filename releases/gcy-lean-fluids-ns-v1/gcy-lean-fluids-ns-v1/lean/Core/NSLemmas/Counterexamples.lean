import NSLemmas.Pressure
import NSLemmas.Decay
import NSLemmas.FinitePeriod
import NSLemmas.CellTests

/- GCY. Proved counterexamples for the negative controls. -/
noncomputable section
open Set
namespace NSLemmas.Controls

theorem linear_not_periodic : ¬ Function.Periodic (fun x : ℝ => x) 1 := by
  intro h
  have h0 := h 0
  norm_num at h0

theorem linear_gradient_periodic :
    ∀ x : ℝ, fderiv ℝ (fun y : ℝ => y) (x+1) = fderiv ℝ (fun y : ℝ => y) x := by
  intro x
  simp

theorem linear_not_sublinear : ¬ SublinearGrowth (fun x : ℝ => x) := by
  intro hs
  exact linear_not_periodic
    (Q_sublinear_periodic _ 1 differentiable_id linear_gradient_periodic hs)

theorem AP_periodic_gradient_unbounded_pressure :
    (∀ x : ℝ, fderiv ℝ (fun y : ℝ => y) (x+1) = fderiv ℝ (fun y : ℝ => y) x) ∧
      ¬ BddAbove (range (fun y : ℝ => y)) := by
  exact ⟨linear_gradient_periodic, by simpa using (not_bddAbove_univ : ¬ BddAbove (univ : Set ℝ))⟩

theorem zero_period_does_not_imply_unit_period :
    Function.Periodic (fun x : ℝ => x) ((0 : ℝ) • (1 : ℝ)) ∧
      ¬ Function.Periodic (fun x : ℝ => x) 1 := by
  exact ⟨by intro x; simp, linear_not_periodic⟩

theorem periodic_constant_does_not_decay :
    Function.Periodic (fun _ : ℝ => (1 : ℝ)) 1 ∧
      ¬ DecaysAtInfinity (fun _ : ℝ => (1 : ℝ)) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro hdec
  have h := periodic_decays_zero (fun _ : ℝ => (1 : ℝ)) 1 (by norm_num)
    (fun _ => rfl) hdec 0
  norm_num at h

theorem Wprime_printed_wrong_sign :
    (-(1 : ℝ) - 0 = 0 + 0 + (-1)) ∧
    ((1 : ℝ) - 0 = 0 + 0 - (-1)) ∧ (1 : ℝ) - (-1) ≠ 0 := by norm_num

theorem Wprime_time_nonnegative_insufficient :
    (-(-1 : ℝ) - 0 = 0 + 0 + 1) ∧ (0 : ℝ) ≤ 1 ∧
      ¬ (-(-1 : ℝ) - 0 = 0 + 0 - 1) := by norm_num

theorem Wprime_pressure_nonnegative_insufficient :
    (-(1 : ℝ) - 0 = (-1) + 0 + 0) ∧ (0 : ℝ) ≤ 1 ∧
      ¬ ((1 : ℝ) - 0 = (-1) + 0 + 0) := by norm_num

theorem D3b_missing_pressure_jet :
    ((0 : ℝ) + 0 - 0 + 1 - 1 = 0) ∧ (1 : ℝ) ≠ 0 := by norm_num

theorem Helm_wrong_pressure_sign :
    (-(1 : ℝ) + (-1) ≠ 0) := by norm_num

theorem C4_incomplete_tests_miss_tilt :
    (∑ j : Fin 3, (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) j *
      (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) j) = 0 ∧
      (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := by
  constructor
  · norm_num [Fin.sum_univ_three, Pi.single_apply]
  · intro h
    have h2 := congrArg (fun v : Fin 3 → ℝ => v 2) h
    norm_num [Pi.single_apply] at h2

end NSLemmas.Controls
