import JustCheckin.Statement
import Mathlib.Tactic.Abel

/- GCY. D3 initial-value obstructions. -/
noncomputable section
open Set MeasureTheory
namespace NSLemmas
open JustCheckin JustCheckin.Statement

theorem cubeIntegral_const (c : Space) : cubeIntegral (fun _ : Space => c) = c := by
  simp [cubeIntegral, cube, Real.volume_Icc_pi, Measure.real]

/-- D3(c): the exact initial-mean obstruction, for every nonzero constant start. -/
theorem D3c_nonzero_mean_start (u : Velocity) (c : Space) (hc : c ≠ 0)
    (hi : ∀ x : Space, u (x,0) = c)
    (hmean : ∀ t : ℝ, 0 ≤ t → cubeIntegral (fun x => u (x,t)) = 0) : False := by
  have he : (fun x : Space => u (x,0)) = fun _ => c := funext hi
  have h := hmean 0 le_rfl
  rw [he, cubeIntegral_const] at h
  exact hc h

theorem D3c_e1_start (u : Velocity)
    (hi : ∀ x : Space, u (x,0) = EuclideanSpace.single (0 : Fin 3) 1)
    (hmean : ∀ t : ℝ, 0 ≤ t → cubeIntegral (fun x => u (x,t)) = 0) : False := by
  apply D3c_nonzero_mean_start u (EuclideanSpace.single (0 : Fin 3) 1) _ hi hmean
  intro he
  have h := congrArg (fun v : Space => v (0 : Fin 3)) he
  norm_num [Pi.single_apply] at h

/-- D3(b)'s exact initial momentum obstruction once the flat jets are established.
The zero-extension-to-flat-jets bridge is not hidden in this statement. -/
theorem D3b_flat_jets_force_zero (ν : ℝ) (f u : Velocity) (p : Pressure) (x : Space)
    (hmom : JustCheckin.Statement.residual ν f u p (x,0) = 0)
    (ht : timePartial u (x,0) = 0)
    (hd : derivative u (x,0) = 0)
    (hl : laplacian u (x,0) = 0)
    (hp : gradient p (x,0) = 0) : f (x,0) = 0 := by
  simpa [JustCheckin.Statement.residual, ht, hd, hl, hp] using hmom

theorem D3b_nonzero_force_excluded (ν : ℝ) (f u : Velocity) (p : Pressure) (x : Space)
    (hf : f (x,0) ≠ 0)
    (hmom : JustCheckin.Statement.residual ν f u p (x,0) = 0)
    (ht : timePartial u (x,0) = 0)
    (hd : derivative u (x,0) = 0)
    (hl : laplacian u (x,0) = 0)
    (hp : gradient p (x,0) = 0) : False :=
  hf (D3b_flat_jets_force_zero ν f u p x hmom ht hd hl hp)

end NSLemmas
