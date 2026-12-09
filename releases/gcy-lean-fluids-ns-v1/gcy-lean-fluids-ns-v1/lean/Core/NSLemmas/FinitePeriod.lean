import NSLemmas.Pressure

/- GCY. Pressure part of N.
Shift uniqueness for Navier-Stokes is a separate missing analytic step. -/
namespace NSLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem N_finite_period_kills_jump (p : E → ℝ) (v : E) (c : ℝ) (N : ℕ)
    (hN : 0 < N) (hjump : ∀ x, p (x + v) = p x + c)
    (hperiod : Function.Periodic p ((N : ℝ) • v)) : c = 0 := by
  have hn := hperiod 0
  simp only [zero_add] at hn
  rw [iterated_jump p v c hjump N] at hn
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hc : (N : ℝ) * c = 0 := by linarith
  exact (mul_eq_zero.mp hc).resolve_left hn0

theorem N_pressure_unit_period (p : E → ℝ) (v : E) (N : ℕ) (hN : 0 < N)
    (hp : Differentiable ℝ p)
    (hgrad : ∀ x, fderiv ℝ p (x + v) = fderiv ℝ p x)
    (hperiod : Function.Periodic p ((N : ℝ) • v)) : Function.Periodic p v := by
  have hjump : ∀ x, p (x + v) = p x + (p v - p 0) := by
    intro x
    have h := JustExploringPressure.increment_constant p v hp hgrad x 0
    simp only [zero_add] at h
    linarith
  have hc := N_finite_period_kills_jump p v (p v - p 0) N hN hjump hperiod
  intro x
  simpa [hc] using hjump x

end NSLemmas
