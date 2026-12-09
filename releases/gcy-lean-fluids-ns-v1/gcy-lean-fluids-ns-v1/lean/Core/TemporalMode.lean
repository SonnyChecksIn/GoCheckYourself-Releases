import NavierStokes.R3.ProblemStatement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

noncomputable section
open Set
open scoped ContDiff
namespace ForcedBreakdownMode
open NavierStokes.ProblemStatement

def temporalMode (a : ℝ → ℝ) : VelocityField :=
  fun z => a z.1 • coordinateVector 0

theorem temporalMode_periodic (a : ℝ → ℝ) (S : Set ℝ) :
    UnitSpatialPeriodsOn S (temporalMode a) := by
  intro t ht x i
  rfl

theorem temporalMode_divergence (a : ℝ → ℝ) (t : ℝ) (x : Space) :
    spatialDivergence (temporalMode a) t x = 0 := by
  simp [spatialDivergence,spatialDerivative,temporalMode]

theorem temporalMode_residual (a : ℝ → ℝ) (t d ν : ℝ) (x : Space)
    (ha : HasDerivAt a d t) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν (temporalMode a) (fun _ => 0) t x =
      d • coordinateVector 0 := by
  have hd : temporalDerivative (temporalMode a) t x = d • coordinateVector 0 := by
    have h := (ha.smul_const (coordinateVector (0 : Fin 3))).hasFDerivAt
    change fderiv ℝ (fun s => a s • coordinateVector 0) t 1 = _
    rw [h.fderiv]
    simp
  simp [NavierStokesR3.ProblemStatement.navierStokesResidual,hd,
    advection,spatialLaplacian,spatialDerivative,pressureGradient,temporalMode]

theorem reciprocal_hasDerivAt {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (fun s : ℝ => (1-s)⁻¹) ((1-t)^2)⁻¹ t := by
  have hd : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
    simpa only [id_eq] using HasDerivAt.const_sub (1:ℝ) (hasDerivAt_id t)
  have hn : 1-t ≠ 0 := by intro h; apply ht; linarith
  have h := (hasDerivAt_inv hn).comp t hd
  simpa only [Function.comp_def,neg_mul_neg,mul_one] using h

theorem reciprocal_mode_residual (ν t : ℝ) (x : Space) (ht : t ≠ 1) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν
      (temporalMode (fun s => (1-s)⁻¹)) (fun _ => 0) t x =
      ((1-t)^2)⁻¹ • coordinateVector 0 :=
  temporalMode_residual _ _ _ _ _ (reciprocal_hasDerivAt ht)

theorem constant_mode_unforced (ν t : ℝ) (x : Space) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν
      (temporalMode (fun _ => (1:ℝ))) (fun _ => 0) t x = 0 := by
  simpa using temporalMode_residual (fun _ => (1:ℝ)) t 0 ν x (hasDerivAt_const t 1)

theorem same_initial_mode (x : Space) :
    temporalMode (fun s => (1-s)⁻¹) (0,x) = temporalMode (fun _ => (1:ℝ)) (0,x) := by
  simp [temporalMode]

theorem coordinate_norm : ‖coordinateVector (0 : Fin 3)‖ = 1 := by
  simp [coordinateVector]

theorem reciprocal_mode_speed (t : ℝ) (ht : t < 1) (x : Space) :
    ‖temporalMode (fun s => (1-s)⁻¹) (t,x)‖ = (1-t)⁻¹ := by
  simp only [temporalMode,norm_smul,Real.norm_eq_abs,coordinate_norm,mul_one]
  exact abs_of_pos (inv_pos.mpr (by linarith))

theorem reciprocal_mode_unbounded :
    SpeedUnboundedAtOne (temporalMode (fun s => (1-s)⁻¹)) := by
  intro M hM δ hδ
  let ε : ℝ := min (1/2) (min (δ/2) ((2*M)⁻¹))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hεhalf : ε ≤ 1/2 := min_le_left _ _
  have hεδ : ε ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεM : ε ≤ (2*M)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨1-ε,0,⟨by linarith,by linarith⟩,by linarith,?_⟩
  rw [reciprocal_mode_speed _ (by linarith),show 1-(1-ε)=ε by ring]
  have hmul : ε*(2*M) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2*M)).mp (show ε ≤ 1/(2*M) from by simpa only [one_div] using hεM)
  have hless : M*ε < 1 := by nlinarith
  simpa only [one_div] using (lt_div_iff₀ hε).mpr hless

theorem constant_mode_not_unbounded :
    ¬ SpeedUnboundedAtOne (temporalMode (fun _ => (1:ℝ))) := by
  intro h
  obtain ⟨t,x,ht,hnear,hbig⟩ := h 1 (by norm_num) 1 (by norm_num)
  simpa [temporalMode,coordinate_norm] using hbig

#print axioms temporalMode_periodic
#print axioms temporalMode_divergence
#print axioms temporalMode_residual
#print axioms reciprocal_hasDerivAt
#print axioms reciprocal_mode_residual
#print axioms constant_mode_unforced
#print axioms same_initial_mode
#print axioms coordinate_norm
#print axioms reciprocal_mode_speed
#print axioms reciprocal_mode_unbounded
#print axioms constant_mode_not_unbounded
end ForcedBreakdownMode
