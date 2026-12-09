import NSLemmas.Pressure

/- GCY. Decay obstruction used by O1,D1,B1 and AP. -/
noncomputable section
open Set
open scoped BigOperators
namespace NSLemmas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F]

def DecaysAtInfinity (g : E → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → ‖g x‖ ≤ ε

theorem periodic_iterate (g : E → F) (v : E) (hp : Function.Periodic g v)
    (x : E) (n : ℕ) : g (x + (n : ℝ) • v) = g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, hp, ih]

theorem periodic_decays_zero (g : E → F) (v : E) (hv : v ≠ 0)
    (hp : Function.Periodic g v) (hdec : DecaysAtInfinity g) : ∀ x, g x = 0 := by
  intro x
  by_contra hx
  have hnorm : 0 < ‖g x‖ := norm_pos_iff.mpr hx
  obtain ⟨R,hR⟩ := hdec (‖g x‖ / 2) (by positivity)
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨n,hn⟩ := exists_nat_gt ((R + ‖x‖) / ‖v‖)
  have hnR : R + ‖x‖ < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hvnorm).mp hn
  have htri : (n : ℝ) * ‖v‖ ≤ ‖x + (n : ℝ) • v‖ + ‖x‖ := by
    calc
      (n : ℝ) * ‖v‖ = ‖(n : ℝ) • v‖ := by simp [norm_smul]
      _ = ‖(x + (n : ℝ) • v) - x‖ := by congr 1; abel
      _ ≤ ‖x + (n : ℝ) • v‖ + ‖x‖ := norm_sub_le _ _
  have hb := hR (x + (n : ℝ) • v) (by linarith)
  rw [periodic_iterate g v hp x n] at hb
  linarith

open JustCheckin JustCheckin.Statement

def pressureLaplacian (p : Pressure) (z : SpaceTime) : ℝ :=
  ∑ i : Fin 3, «partial» i («partial» i p) z

theorem periodic_pressure_laplacian (p : Pressure) (hp : Smooth p)
    (hg : Periodic (gradient p)) : Periodic (pressureLaplacian p) := by
  have hpart (i : Fin 3) : Periodic («partial» i p) := by
    intro z hz j
    have h := congrArg (fun v : Space => v i) (hg z hz j)
    simpa [gradient, coordinates] using h
  intro z hz j
  apply Finset.sum_congr rfl
  intro i _
  exact periodic_partial (smooth_partial hp i) (hpart i) i z hz j

/-- AP's replacement argument, with the Poisson identity and source decay explicit.
Those two analytic hypotheses are not established by this declaration. -/
theorem AP_periodic_poisson_source_zero (p : Pressure) (hp : Smooth p)
    (hg : Periodic (gradient p)) (source : Space → ℝ)
    (hpoisson : ∀ x, pressureLaplacian p (x,0) = source x)
    (hdec : DecaysAtInfinity source) : ∀ x, source x = 0 := by
  have hv : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
    intro he
    have h := congrArg (fun v : Space => v (0 : Fin 3)) he
    norm_num [Pi.single_apply] at h
  apply periodic_decays_zero source _ hv _ hdec
  intro x
  rw [← hpoisson, ← hpoisson]
  exact periodic_pressure_laplacian p hp hg (x,0) (by simp [domain]) 0

end NSLemmas
