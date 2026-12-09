import NSContinuation.InitialJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- GCY. Exact trigonometric spatial fields. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement

def kappa : ℝ := 2*Real.pi
def coordL (i : Fin 3) : SpaceTime →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ Space ℝ)
def sine (i : Fin 3) : Pressure := fun z => Real.sin (kappa * coordL i z)
def cosine (i : Fin 3) : Pressure := fun z => Real.cos (kappa * coordL i z)
def wave (i j : Fin 3) : Velocity := fun z => sine i z • EuclideanSpace.single j 1

theorem smooth_sine (i : Fin 3) : Smooth (sine i) := by
  have hc : ContDiff ℝ ∞ (coordL i) := (coordL i).contDiff
  exact (contDiff_const.mul hc).sin.contDiffOn
theorem smooth_cosine (i : Fin 3) : Smooth (cosine i) := by
  have hc : ContDiff ℝ ∞ (coordL i) := (coordL i).contDiff
  exact (contDiff_const.mul hc).cos.contDiffOn
theorem smooth_wave (i j : Fin 3) : Smooth (wave i j) :=
  (smooth_sine i).smul contDiffOn_const

theorem D_sine (i : Fin 3) {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v (sine i) z = kappa * cosine i z * coordL i v := by
  have hd := (((coordL i).hasFDerivAt (x := z)).const_mul kappa).sin
  have he := congrArg (fun L : SpaceTime →L[ℝ] ℝ => L v)
    (hd.hasFDerivWithinAt.fderivWithin (unique_domain z hz))
  change (fderivWithin ℝ (fun q => Real.sin (kappa * coordL i q)) domain z) v = _
  simpa [D,derivative,sine,cosine,mul_comm,mul_left_comm,mul_assoc] using he

theorem D_cosine (i : Fin 3) {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v (cosine i) z = -kappa * sine i z * coordL i v := by
  have hd := (((coordL i).hasFDerivAt (x := z)).const_mul kappa).cos
  have he := congrArg (fun L : SpaceTime →L[ℝ] ℝ => L v)
    (hd.hasFDerivWithinAt.fderivWithin (unique_domain z hz))
  change (fderivWithin ℝ (fun q => Real.cos (kappa * coordL i q)) domain z) v = _
  simpa [D,derivative,sine,cosine,mul_comm,mul_left_comm,mul_assoc] using he

theorem D_wave (i j : Fin 3) {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v (wave i j) z = (kappa * cosine i z * coordL i v) • EuclideanSpace.single j 1 := by
  have h := D_linear ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ)))
    (smooth_sine i) hz v
  change D v (wave i j) z = D v (sine i) z • EuclideanSpace.single j 1 at h
  rw [h,D_sine i hz]

theorem D_wave_twice (i j : Fin 3) {z : SpaceTime} (hz : z ∈ domain) (v w : SpaceTime) :
    D v (D w (wave i j)) z =
      (-kappa^2 * sine i z * coordL i v * coordL i w) • EuclideanSpace.single j 1 := by
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((kappa * coordL i w) • EuclideanSpace.single j 1)
  have he : EqOn (D w (wave i j)) (fun q => L (cosine i q)) domain := by
    intro q hq
    rw [D_wave i j hq]
    simp [L,smul_smul,mul_comm,mul_left_comm,mul_assoc]
  rw [D_congr he hz v,D_linear L (smooth_cosine i) hz,D_cosine i hz]
  simp only [L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,smul_smul]
  congr 1
  ring

theorem laplacian_wave (i j : Fin 3) {z : SpaceTime} (hz : z ∈ domain) :
    laplacian (wave i j) z = (-kappa^2) • wave i j z := by
  change (∑ a : Fin 3, D (spatialDirection a) (D (spatialDirection a) (wave i j)) z) = _
  simp_rw [D_wave_twice i j hz]
  fin_cases i <;> simp [coordL,spatialDirection,Pi.single_apply,Fin.sum_univ_three,wave,smul_smul]

theorem advection_wave (i j : Fin 3) (hij : i ≠ j) {z : SpaceTime} (hz : z ∈ domain) :
    advection (wave i j) z = 0 := by
  change D ((wave i j z,0) : SpaceTime) (wave i j) z = 0
  rw [D_wave i j hz]
  simp [coordL,wave,Pi.single_apply,hij]

theorem K_wave (i j : Fin 3) (hij : i ≠ j) (ν : ℝ) {z : SpaceTime} (hz : z ∈ domain) :
    K ν (wave i j) z = (ν*kappa^2) • wave i j z := by
  change advection (wave i j) z - ν • laplacian (wave i j) z = _
  rw [advection_wave i j hij hz,laplacian_wave i j hz]
  simp [smul_smul,neg_smul]

theorem shear_eq_wave (x : Space) (t : ℝ) :
    NSLemmas.Targets.shearStart x = wave 1 0 (x,t) := by
  ext i
  fin_cases i <;> simp [NSLemmas.Targets.shearStart,wave,sine,kappa,coordL,coordinates,Pi.single_apply]

end NSContinuation
