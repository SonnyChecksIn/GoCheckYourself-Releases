import CloseReadings

/- GCY.
Two indices: n approaches initial time, m translates a fixed spatial test.
The analytic estimates producing the pairing limits are written separately.
-/
namespace CloseReadings.Trace
open Filter Topology

theorem periodic_initial_poisson_obstruction
    (P Q : ℕ → ℕ → ℝ) (p₀ q₀ : ℕ → ℝ)
    (hp : ∀ m, Tendsto (fun n => P n m) atTop (𝓝 (p₀ m)))
    (hq : ∀ m, Tendsto (fun n => Q n m) atTop (𝓝 (q₀ m)))
    (he : ∀ n m, P n m + Q n m = 0)
    (hperiod : ∀ m, p₀ (m+1) = p₀ m)
    (hdecay : Tendsto q₀ atTop (𝓝 0)) (hnonzero : q₀ 0 ≠ 0) : False := by
  have hbalance : ∀ m, p₀ m + q₀ m = 0 := by
    intro m
    exact CloseReadings.trace_constraint (fun n => P n m) (fun n => Q n m)
      (fun _ => 0) (p₀ m) (q₀ m) 0 (hp m) (hq m) tendsto_const_nhds
      (fun n => he n m)
  have hshift : ∀ m, q₀ (m+1) = q₀ m := by
    intro m
    have h1 := hbalance (m+1)
    have h0 := hbalance m
    rw [hperiod m] at h1
    linarith
  have hconst : ∀ m, q₀ m = q₀ 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact (hshift m).trans ih
  exact hnonzero (CloseReadings.periodic_pairing_vanishing (q₀ 0) q₀ hconst hdecay)

/-- Removing the pressure trace really loses a hypothesis, even for scalar pairings. -/
theorem omitted_pressure_trace_countermodel :
    ∃ P Q : ℕ → ℝ, (∀ n, P n + Q n = 0) ∧
      Tendsto Q atTop (𝓝 1) ∧ (∀ n, P n ≠ 0) := by
  refine ⟨fun _ => -1,fun _ => 1,?_,tendsto_const_nhds,?_⟩ <;>
    intro n <;> norm_num

#print axioms periodic_initial_poisson_obstruction
#print axioms omitted_pressure_trace_countermodel

end CloseReadings.Trace
