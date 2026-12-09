import JustExploring.Slide
import InheritedDefinitions

/- GCY. Result 43 (ii): the Galilean change of mean for the unforced periodic
problem with periodic pressure. A solution from u0 gives one from u0 - c by
v(x,t) = u(x + t c, t) - c and q(x,t) = p(x + t c, t), and back. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace NSLemmas.Galilean

/-- The constant-velocity drift Y(t) = t a. -/
def drift (a : InheritedPressure.Vec) : ℝ → InheritedPressure.Vec := fun t => t • a

theorem smooth_drift (a : InheritedPressure.Vec) : ClayWording.SmoothPath (drift a) :=
  (contDiff_id.smul contDiff_const).contDiffOn

theorem speed_drift (a : InheritedPressure.Vec) {t : ℝ} (ht : t ∈ ClayWording.times) :
    ClayWording.speed (drift a) t = a := by
  have h : HasDerivAt (drift a) ((1 : ℝ) • a) t := (hasDerivAt_id t).smul_const a
  change derivWithin (drift a) (Ici 0) t = a
  rw [h.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht), one_smul]

theorem acceleration_drift (a : InheritedPressure.Vec) {t : ℝ} (ht : t ∈ ClayWording.times) :
    ClayWording.acceleration (drift a) t = 0 := by
  change derivWithin (ClayWording.speed (drift a)) (Ici 0) t = 0
  have e : derivWithin (ClayWording.speed (drift a)) (Ici 0) t =
      derivWithin (fun _ => a) (Ici 0) t :=
    derivWithin_congr (fun s hs => speed_drift a hs) (speed_drift a ht)
  rw [e]
  simp

theorem galilean_corrected {ν : ℝ} {u0 : InheritedPressure.Vec → InheritedPressure.Vec}
    {u : ClayWording.Velocity} {p : ClayWording.Pressure} (a : InheritedPressure.Vec)
    (h : ClayWording.CorrectedSolution ν u0 (fun _ => 0) u p) :
    ClayWording.CorrectedSolution ν (fun x => u0 x + a) (fun _ => 0)
      (ClayWording.slideVelocity (drift a) u)
      (ClayWording.slidePressure (drift a) (fun _ => 0) p) := by
  have hY := smooth_drift a
  have hc : ClayWording.SmoothPath (fun _ => (0 : InheritedPressure.Vec)) := contDiffOn_const
  have hf0 : ClayWording.slideForce (drift a) (fun _ => 0)
      (fun _ => (0 : InheritedPressure.Vec)) = fun _ => 0 := by
    funext z
    simp [ClayWording.slideForce]
  refine ⟨⟨ClayWording.smooth_slideVelocity h.velocity_smooth hY,
    ClayWording.smooth_slidePressure h.pressure_smooth hY hc, ?_, ?_, ?_,
    ClayWording.periodic_slideVelocity h.velocity_periodic _⟩, ?_⟩
  · intro z hz
    rw [ClayWording.slide_residual h.velocity_smooth h.pressure_smooth hY hc ν hz, hf0]
    exact h.momentum _ (ClayWording.shift_mem _ hz)
  · intro z hz
    rw [ClayWording.divergence_slideVelocity h.velocity_smooth hY hz]
    exact h.incompressible _ (ClayWording.shift_mem _ hz)
  · intro x
    change u (x - (0 : ℝ) • a, 0) + ClayWording.speed (drift a) 0 = u0 x + a
    rw [zero_smul, sub_zero, h.initial x, speed_drift a (Set.mem_Ici.mpr le_rfl)]
  · intro z hz j
    have hj := ClayWording.slide_pressure_jump h.pressure_periodic (drift a) (fun _ => 0) hz j
    rw [acceleration_drift a hz.2] at hj
    exact sub_eq_zero.mp (by simpa using hj)

theorem clay_of_inherited {ν : ℝ} {u0 : InheritedPressure.Vec → InheritedPressure.Vec}
    {f u : InheritedPressure.Velocity} {p : InheritedPressure.Pressure}
    (h : InheritedPressure.CorrectedSolution ν u0 f u p) :
    ClayWording.CorrectedSolution ν u0 f u p :=
  ⟨⟨h.velocity_smooth, h.pressure_smooth, h.momentum, h.incompressible, h.initial,
    h.velocity_periodic⟩, h.pressure_periodic⟩

theorem inherited_of_clay {ν : ℝ} {u0 : InheritedPressure.Vec → InheritedPressure.Vec}
    {f u : InheritedPressure.Velocity} {p : InheritedPressure.Pressure}
    (h : ClayWording.CorrectedSolution ν u0 f u p) :
    InheritedPressure.CorrectedSolution ν u0 f u p :=
  ⟨⟨h.velocity_smooth, h.pressure_smooth, h.momentum, h.incompressible, h.initial,
    h.velocity_periodic⟩, h.pressure_periodic⟩

/-- The Galilean pair for a change of mean by c, written out on t ≥ 0. -/
theorem galilean_velocity_formula (c : InheritedPressure.Vec) (u : InheritedPressure.Velocity)
    (x : InheritedPressure.Vec) {t : ℝ} (ht : 0 ≤ t) :
    ClayWording.slideVelocity (drift (-c)) u (x, t) = u (x + t • c, t) - c := by
  change u (x - t • -c, t) + ClayWording.speed (drift (-c)) t = _
  rw [speed_drift (-c) (Set.mem_Ici.mpr ht), smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]

theorem galilean_pressure_formula (c : InheritedPressure.Vec) (p : InheritedPressure.Pressure)
    (x : InheritedPressure.Vec) {t : ℝ} (ht : 0 ≤ t) :
    ClayWording.slidePressure (drift (-c)) (fun _ => 0) p (x, t) = p (x + t • c, t) := by
  change p (x - t • -c, t) +
    ClayWording.dot (0 - ClayWording.acceleration (drift (-c)) t) x = _
  rw [acceleration_drift (-c) (Set.mem_Ici.mpr ht), smul_neg, sub_neg_eq_add, sub_zero]
  simp [ClayWording.dot]

/-- Result 43 (ii). Explicit form: the solution for u0 - c is
v(x,t) = u(x + t c, t) - c with pressure q(x,t) = p(x + t c, t) on t ≥ 0. -/
theorem galilean_solution (ν : ℝ) (u0 : InheritedPressure.Vec → InheritedPressure.Vec)
    (c : InheritedPressure.Vec) {u : InheritedPressure.Velocity} {p : InheritedPressure.Pressure}
    (h : InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p) :
    ∃ v q, InheritedPressure.CorrectedSolution ν (fun x => u0 x - c) (fun _ => 0) v q ∧
      ∀ x, ∀ t, 0 ≤ t → v (x, t) = u (x + t • c, t) - c ∧ q (x, t) = p (x + t • c, t) := by
  have hs := galilean_corrected (-c) (clay_of_inherited h)
  have e : (fun x => u0 x + -c) = fun x => u0 x - c := by
    funext x
    rw [sub_eq_add_neg]
  rw [e] at hs
  exact ⟨_, _, inherited_of_clay hs, fun x t ht =>
    ⟨galilean_velocity_formula c u x ht, galilean_pressure_formula c p x ht⟩⟩

/-- Result 43 (ii): the unforced periodic problem from u0 has a solution with periodic
pressure exactly when the problem from u0 - c does, for every constant c. -/
theorem galilean_reduction (ν : ℝ) (u0 : InheritedPressure.Vec → InheritedPressure.Vec)
    (c : InheritedPressure.Vec) :
    (∃ u p, InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p) ↔
      (∃ v q, InheritedPressure.CorrectedSolution ν (fun x => u0 x - c) (fun _ => 0) v q) := by
  constructor
  · rintro ⟨u, p, h⟩
    obtain ⟨v, q, hv, -⟩ := galilean_solution ν u0 c h
    exact ⟨v, q, hv⟩
  · rintro ⟨v, q, h⟩
    have hs := galilean_corrected c (clay_of_inherited h)
    have e : (fun x => u0 x - c + c) = u0 := by
      funext x
      rw [sub_add_cancel]
    rw [e] at hs
    exact ⟨_, _, inherited_of_clay hs⟩

/-- The cell mean of a start. -/
def cellMean (u0 : InheritedPressure.Vec → InheritedPressure.Vec) : InheritedPressure.Vec :=
  ∫ x in InheritedPressure.cube, u0 x

theorem volume_cube : volume InheritedPressure.cube = 1 := by
  change volume (Icc (0 : Fin 3 → ℝ) 1) = 1
  rw [Real.volume_Icc_pi]
  simp

/-- Subtracting the cell mean leaves a start of cell mean zero. -/
theorem cellMean_sub_cellMean (u0 : InheritedPressure.Vec → InheritedPressure.Vec)
    (hu0 : IntegrableOn u0 InheritedPressure.cube) :
    cellMean (fun x => u0 x - cellMean u0) = 0 := by
  unfold cellMean
  rw [integral_sub hu0 (integrableOn_const (by rw [volume_cube]; simp)),
    setIntegral_const, measureReal_def, volume_cube]
  simp

/-- Result 43 (ii) with c the cell mean: existence from u0 is existence from a start of
cell mean zero. -/
theorem galilean_reduction_mean_zero (ν : ℝ) (u0 : InheritedPressure.Vec → InheritedPressure.Vec)
    (hu0 : IntegrableOn u0 InheritedPressure.cube) :
    cellMean (fun x => u0 x - cellMean u0) = 0 ∧
      ((∃ u p, InheritedPressure.CorrectedSolution ν u0 (fun _ => 0) u p) ↔
        (∃ v q, InheritedPressure.CorrectedSolution ν (fun x => u0 x - cellMean u0)
          (fun _ => 0) v q)) :=
  ⟨cellMean_sub_cellMean u0 hu0, galilean_reduction ν u0 (cellMean u0)⟩

end NSLemmas.Galilean

#print axioms NSLemmas.Galilean.galilean_solution
#print axioms NSLemmas.Galilean.galilean_reduction
#print axioms NSLemmas.Galilean.galilean_reduction_mean_zero
