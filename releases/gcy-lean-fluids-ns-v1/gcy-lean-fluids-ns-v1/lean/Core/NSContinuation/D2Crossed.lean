import NSContinuation.Divergence

/- Sonny. Crossed-shear pressure-gradient obstruction. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

def crossed : Velocity := wave 1 0 + wave 0 1
def crossA : Pressure := fun z => kappa * (cosine 1 z * sine 0 z)
def crossB : Pressure := fun z => kappa * (cosine 0 z * sine 1 z)

theorem smooth_crossed : Smooth crossed := (smooth_wave 1 0).add (smooth_wave 0 1)
theorem smooth_crossA : Smooth crossA := contDiffOn_const.mul ((smooth_cosine 1).mul (smooth_sine 0))
theorem smooth_crossB : Smooth crossB := contDiffOn_const.mul ((smooth_cosine 0).mul (smooth_sine 1))

theorem crossed_eq_start (x : Space) (t : ℝ) : crossedShearStart x = crossed (x,t) := by
  ext i
  fin_cases i <;> simp [crossedShearStart,crossed,wave,sine,kappa,coordL,coordinates,Pi.single_apply]

theorem advection_crossed {z : SpaceTime} (hz : z ∈ domain) :
    advection crossed z = crossA z • EuclideanSpace.single 0 1 +
      crossB z • EuclideanSpace.single 1 1 := by
  change D (crossed z,0) (wave 1 0 + wave 0 1) z = _
  rw [D_add (smooth_wave 1 0) (smooth_wave 0 1) hz,D_wave 1 0 hz,D_wave 0 1 hz]
  simp [crossed,coordL,wave,crossA,crossB,mul_assoc]

theorem D_basis {a : Pressure} (ha : Smooth a) (i : Fin 3)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v (fun q => a q • EuclideanSpace.single i (1 : ℝ)) z =
      D v a z • EuclideanSpace.single i 1 :=
  D_linear ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) ha hz v

theorem D_crossA_origin (v : SpaceTime) :
    D v crossA (0,0) = kappa^2 * coordL 0 v := by
  have hz : ((0 : Space),(0 : ℝ)) ∈ domain := by simp [domain]
  have h := D_linear (kappa • ContinuousLinearMap.id ℝ ℝ)
    ((smooth_cosine 1).mul (smooth_sine 0)) hz v
  change D v crossA (0,0) = kappa * D v (fun q => cosine 1 q * sine 0 q) (0,0) at h
  rw [h,D_mul (smooth_cosine 1) (smooth_sine 0) hz,D_sine 0 hz,D_cosine 1 hz]
  simp [cosine,sine,coordL,pow_two,mul_assoc]

theorem D_crossB_origin (v : SpaceTime) :
    D v crossB (0,0) = kappa^2 * coordL 1 v := by
  have hz : ((0 : Space),(0 : ℝ)) ∈ domain := by simp [domain]
  have h := D_linear (kappa • ContinuousLinearMap.id ℝ ℝ)
    ((smooth_cosine 0).mul (smooth_sine 1)) hz v
  change D v crossB (0,0) = kappa * D v (fun q => cosine 0 q * sine 1 q) (0,0) at h
  rw [h,D_mul (smooth_cosine 0) (smooth_sine 1) hz,D_sine 1 hz,D_cosine 0 hz]
  simp [cosine,sine,coordL,pow_two,mul_assoc]

theorem divergence_advection_crossed_origin :
    divergence (advection crossed) (0,0) = 2*kappa^2 := by
  have hz : ((0 : Space),(0 : ℝ)) ∈ domain := by simp [domain]
  have he : EqOn (advection crossed)
      ((fun q => crossA q • EuclideanSpace.single 0 (1 : ℝ)) +
       (fun q => crossB q • EuclideanSpace.single 1 (1 : ℝ))) domain :=
    fun q hq => advection_crossed hq
  have hd (a : Fin 3) : D (spatialDirection a) (advection crossed) (0,0) =
      (kappa^2 * coordL 0 (spatialDirection a)) • EuclideanSpace.single 0 1 +
      (kappa^2 * coordL 1 (spatialDirection a)) • EuclideanSpace.single 1 1 := by
    rw [D_congr he hz,D_add (F := fun q : SpaceTime => crossA q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (G := fun q : SpaceTime => crossB q • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (smooth_crossA.smul contDiffOn_const) (smooth_crossB.smul contDiffOn_const) hz,
      D_basis smooth_crossA 0 hz,D_basis smooth_crossB 1 hz,D_crossA_origin,D_crossB_origin]
  change (∑ a : Fin 3, D (spatialDirection a) (advection crossed) (0,0) a) = _
  simp_rw [hd]
  simp [Fin.sum_univ_three,coordL,spatialDirection,Pi.single_apply,two_mul]

theorem D2_crossed_zero_pressure {ν : ℝ} {u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν (fun _ => 0) crossedShearStart u p)
    (hgrad : ∀ z ∈ domain, gradient p z = 0) : False := by
  have htrace : ∀ x, u (x,0) = crossed (x,0) :=
    fun x => hsol.2.2.2.2 x |>.trans (crossed_eq_start x 0)
  have hAtrace : ∀ x, advection u (x,0) = advection crossed (x,0) := by
    intro x
    unfold advection
    rw [htrace x,spatial_argument (crossed (x,0)),map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    exact congrArg (fun a => (crossed (x,0) i) • a)
      (spatial_trace_D hsol.1 smooth_crossed (by norm_num) htrace x i)
  have hd : divergence (advection u) (0,0) = divergence (advection crossed) (0,0) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun v : Space => v i) (spatial_trace_D (smooth_advection hsol.1)
      (smooth_advection smooth_crossed) (by norm_num) hAtrace 0 i)
  have hz : ((0 : Space),(0 : ℝ)) ∈ domain := by simp [domain]
  rw [unforced_zero_pressure_div_advection hsol hgrad (0,0) hz,
    divergence_advection_crossed_origin] at hd
  have hk : 0 < kappa := mul_pos (by norm_num) Real.pi_pos
  nlinarith [sq_pos_of_pos hk]

end NSContinuation
