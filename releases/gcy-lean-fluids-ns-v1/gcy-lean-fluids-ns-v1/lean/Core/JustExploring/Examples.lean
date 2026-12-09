                                         
import JustExploring.Slide

open Set MeasureTheory
open scoped ContDiff BigOperators

namespace ClayWording

theorem zero_corrected (ν : ℝ) :
    CorrectedSolution ν (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z _
    simp
  · intro z _
    simp
  · intro x
    rfl
  · intro z _ j
    rfl
  · intro z _ j
    rfl

noncomputable def driftVelocity (Y : ℝ → Vec) (z : SpaceTime) : Vec := speed Y z.2
noncomputable def driftPressure (Y : ℝ → Vec) (z : SpaceTime) : ℝ :=
  dot (-acceleration Y z.2) z.1

theorem drift_solution (ν : ℝ) (hν : 0 < ν) {Y : ℝ → Vec} (hY : SmoothPath Y)
    (hY0 : Y 0 = 0) (hv0 : speed Y 0 = 0) :
    PrintedSolution ν (fun _ => 0) (fun _ => 0) (driftVelocity Y) (driftPressure Y) := by
  have h := (slide_zero_push_iff (w := fun _ => 0) (π := fun _ => 0) (f := fun _ => 0)
    (u0 := fun _ => 0)
    ν hν contDiffOn_const contDiffOn_const (by intro z hz j; rfl) hY hY0 hv0).mp
    (by
      have he : slideForce Y (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
        funext z
        simp [slideForce]
      rw [he]
      exact zero_corrected ν)
  have hu : slideVelocity Y (fun _ => 0) = driftVelocity Y := by
    funext z
    simp [slideVelocity, driftVelocity]
  have hp : slidePressure Y (fun _ => 0) (fun _ => 0) = driftPressure Y := by
    funext z
    simp [slidePressure, driftPressure]
  rw [hu, hp] at h
  exact h

theorem nonzero_path_has_nonzero_speed {Y : ℝ → Vec} (hY : SmoothPath Y)
    (hY0 : Y 0 = 0) (hnonzero : ∃ t ∈ times, Y t ≠ 0) :
    ∃ t ∈ times, speed Y t ≠ 0 := by
  by_contra h
  push Not at h
  have hz : ∀ t ∈ times, fderivWithin ℝ Y times t = 0 := by
    intro t ht
    apply ContinuousLinearMap.ext
    intro r
    have hs := h t ht
    change fderivWithin ℝ Y times t 1 = 0 at hs
    calc
      fderivWithin ℝ Y times t r = r • fderivWithin ℝ Y times t 1 := by
        simpa using map_smul (fderivWithin ℝ Y times t) r (1 : ℝ)
      _ = 0 := by rw [hs]; simp
  rcases hnonzero with ⟨t, ht, hne⟩
  have he := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (x := t) (y := 0)
    (hY.differentiableOn (by simp)) hz ht (by change (0 : ℝ) ≤ 0; exact le_rfl)
  exact hne (he.trans hY0)

theorem volume_cube : volume cube = 1 := by
  simp [cube, Real.volume_Icc_pi]

theorem uniform_finite_energy (B : ℝ → Vec) : FiniteCellEnergy (fun z => B z.2) := by
  intro t ht
  exact integrableOn_const (C := squaredSpeed (B t)) (μ := volume) (s := cube)
    (by rw [volume_cube]; simp)

theorem drift_energy (Y : ℝ → Vec) (t : ℝ) :
    (∫ x in cube, squaredSpeed (driftVelocity Y (x, t))) = squaredSpeed (speed Y t) := by
  simp [driftVelocity, integral_const, Measure.real, volume_cube]

theorem zero_data_nonuniqueness (ν : ℝ) (hν : 0 < ν) {Y : ℝ → Vec}
    (hY : SmoothPath Y) (hY0 : Y 0 = 0) (hv0 : speed Y 0 = 0)
    (hnonzero : ∃ t ∈ times, Y t ≠ 0) :
    PrintedSolution ν (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
    PrintedSolution ν (fun _ => 0) (fun _ => 0) (driftVelocity Y) (driftPressure Y) ∧
    FiniteCellEnergy (fun _ => 0) ∧ FiniteCellEnergy (driftVelocity Y) ∧
    (∃ z ∈ domain, driftVelocity Y z ≠ (0 : Vec)) := by
  refine ⟨(zero_corrected ν).toPrintedSolution, drift_solution ν hν hY hY0 hv0,
    uniform_finite_energy (fun _ => 0), uniform_finite_energy (speed Y), ?_⟩
  rcases nonzero_path_has_nonzero_speed hY hY0 hnonzero with ⟨t, ht, hne⟩
  exact ⟨(0, t), ⟨mem_univ _, ht⟩, hne⟩

def quadraticPath (t : ℝ) : Vec := (t ^ 2) • unit 0

theorem quadratic_smooth : SmoothPath quadraticPath := by
  exact ((contDiff_id.pow 2).smul contDiff_const).contDiffOn

theorem quadratic_speed {t : ℝ} (ht : t ∈ times) :
    speed quadraticPath t = (2 * t) • unit 0 := by
  have hd : HasDerivAt quadraticPath ((2 * t) • unit 0) t := by
    convert ((hasDerivAt_id t).mul (hasDerivAt_id t)).smul_const (unit (0 : Fin 3)) using 1
    · funext y
      simp [quadraticPath, pow_two]
    · simp [two_mul]
  exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)

theorem quadratic_acceleration {t : ℝ} (ht : t ∈ times) :
    acceleration quadraticPath t = (2 : ℝ) • unit 0 := by
  have hd : HasDerivAt (fun s : ℝ => (2 * s) • unit (0 : Fin 3))
      ((2 : ℝ) • unit 0) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).smul_const (unit (0 : Fin 3))
  have he := hd.hasDerivWithinAt.congr_of_mem
    (fun s hs => quadratic_speed hs) ht
  exact he.derivWithin ((uniqueDiffOn_Ici 0) t ht)

noncomputable def wrongPressure (Y : ℝ → Vec) (z : SpaceTime) : ℝ :=
  dot (acceleration Y z.2) z.1

theorem wrong_sign_residual (ν : ℝ) {Y : ℝ → Vec} (hY : SmoothPath Y)
    {z : SpaceTime} (hz : z ∈ domain) :
    residual ν (driftVelocity Y) (wrongPressure Y) (fun _ => 0) z =
      (2 : ℝ) • acceleration Y z.2 := by
  let c : ℝ → Vec := fun t => (2 : ℝ) • acceleration Y t
  have hc : SmoothPath c := (smooth_acceleration hY).const_smul (2 : ℝ)
  have hp : slidePressure Y c (fun _ => 0) = wrongPressure Y := by
    funext q
    have he : (2 : ℝ) • acceleration Y q.2 - acceleration Y q.2 = acceleration Y q.2 := by
      rw [two_smul]
      abel
    simp [slidePressure, wrongPressure, c, he]
  have he := slide_residual (w := fun _ => 0) (π := fun _ => 0) (f := fun _ => 0)
    contDiffOn_const contDiffOn_const hY hc ν hz
  rw [hp] at he
  have hu : slideVelocity Y (fun _ => 0) = driftVelocity Y := by
    funext q
    simp [slideVelocity, driftVelocity]
  rw [hu, zero_residual] at he
  simpa [slideForce, shift, c] using he

theorem wrong_sign_refuted (ν : ℝ) :
    ¬ PrintedSolution ν (fun _ => 0) (fun _ => 0)
      (driftVelocity quadraticPath) (wrongPressure quadraticPath) := by
  intro h
  have hz : ((0 : Vec), (1 : ℝ)) ∈ domain := by simp [domain, times]
  have he := h.momentum (0, 1) hz
  rw [wrong_sign_residual ν quadratic_smooth hz, quadratic_acceleration (by simp [times])] at he
  have hcomponent := congrFun he (0 : Fin 3)
  norm_num [unit, Pi.single_apply] at hcomponent

end ClayWording
