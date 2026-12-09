                                                                                          
                                                                                   
                                                           
import JustExploring.Data
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set MeasureTheory
open scoped ContDiff BigOperators

namespace ClayWording

                                                                                       
noncomputable def boundedPath (t : ℝ) : Vec := (t ^ 2 / (1 + t)) • unit 0

theorem boundedPath_smooth : SmoothPath boundedPath := by
  have h : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ 2 / (1 + t)) times := by
    apply ContDiffOn.div (contDiff_id.pow 2).contDiffOn
      (contDiff_const.add contDiff_id).contDiffOn
    intro t ht
    have h0 : (0 : ℝ) ≤ t := ht
    simp only [id]
    linarith
  exact h.smul contDiffOn_const

theorem boundedPath_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt boundedPath ((1 - 1 / (1 + t) ^ 2) • unit 0) t := by
  have h1 : (1 + t) ≠ 0 := by linarith
  have hd : HasDerivAt (fun s : ℝ => s ^ 2 / (1 + s)) (1 - 1 / (1 + t) ^ 2) t := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      have h := HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
      have hf : (fun s : ℝ => s ^ 2) = fun s => s * s := by funext s; ring
      rw [hf]
      exact HasDerivAt.congr_deriv h (by ring)
    have hq : HasDerivAt (fun s : ℝ => 1 + s) 1 t := HasDerivAt.const_add (1 : ℝ) (hasDerivAt_id' t)
    exact HasDerivAt.congr_deriv (HasDerivAt.div hp hq h1) (by field_simp; ring)
  exact HasDerivAt.smul_const hd (unit (0 : Fin 3))

theorem boundedPath_speed {t : ℝ} (ht : t ∈ times) :
    speed boundedPath t = (1 - 1 / (1 + t) ^ 2) • unit 0 :=
  HasDerivWithinAt.derivWithin (HasDerivAt.hasDerivWithinAt (boundedPath_hasDerivAt ht))
    ((uniqueDiffOn_Ici 0) t ht)

theorem squaredSpeed_smul_unit0 (a : ℝ) : squaredSpeed (a • unit 0) = a ^ 2 := by
  simp [squaredSpeed, unit, Pi.single_apply, Fin.sum_univ_three]

theorem boundedPath_speed_sq_lt_one {t : ℝ} (ht : t ∈ times) :
    squaredSpeed (speed boundedPath t) < 1 := by
  rw [boundedPath_speed ht, squaredSpeed_smul_unit0]
  have h0 : (0 : ℝ) ≤ t := ht
  have hpos : 0 < (1 + t) ^ 2 := by positivity
  have hq : 0 < 1 / (1 + t) ^ 2 := by positivity
  have hle : 1 / (1 + t) ^ 2 ≤ 1 := by
    rw [div_le_one hpos]
    nlinarith
  nlinarith

                                                                                      
                                                                      
theorem bounded_energy_nonuniqueness_in_printed_problem (ν : ℝ) (hν : 0 < ν) :
    PrintedProblem ν (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
    PrintedProblem ν (fun _ => 0) (fun _ => 0)
      (driftVelocity boundedPath) (driftPressure boundedPath) ∧
    FiniteCellEnergy (driftVelocity boundedPath) ∧
    (∀ z ∈ domain, squaredSpeed (driftVelocity boundedPath z) < 1) ∧
    (∀ t ∈ times, (∫ x in cube, squaredSpeed (driftVelocity boundedPath (x, t))) < 1) ∧
    (∃ z ∈ domain, driftVelocity boundedPath z ≠ (0 : Vec)) := by
  have h0t : (0 : ℝ) ∈ times := by simp [times]
  have hY0 : boundedPath 0 = 0 := by simp [boundedPath]
  have hv0 : speed boundedPath 0 = 0 := by
    rw [boundedPath_speed h0t]
    simp
  have hnz : ∃ t ∈ times, boundedPath t ≠ 0 := by
    refine ⟨1, by simp [times], ?_⟩
    intro h
    have h' := congrFun h 0
    norm_num [boundedPath, unit, Pi.single_apply] at h'
  rcases zero_data_nonuniqueness_in_printed_problem ν hν boundedPath_smooth hY0 hv0 hnz with
    ⟨h0, hd, _, he, hne⟩
  refine ⟨h0, hd, he, ?_, ?_, hne⟩
  · intro z hz
    exact boundedPath_speed_sq_lt_one hz.2
  · intro t ht
    rw [drift_energy]
    exact boundedPath_speed_sq_lt_one ht

end ClayWording
