import NSContinuation.Waves

/- Sonny. Unforced positive-viscosity shear exclusions. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

theorem rot_smul {u : Velocity} (hu : Smooth u) {z : SpaceTime} (hz : z ∈ domain)
    (c : ℝ) : rot (c • u) z = c • rot u z := by
  have hd := ((hu.differentiableOn (by simp) z hz).hasFDerivWithinAt.const_smul c).fderivWithin
    (unique_domain z hz)
  simp only [rot_eq_map,derivative]
  rw [hd,map_smul]

theorem partial_wave (i j a : Fin 3) {z : SpaceTime} (hz : z ∈ domain) :
    «partial» a (wave i j) z =
      (kappa * cosine i z * coordL i (spatialDirection a)) • EuclideanSpace.single j 1 :=
  D_wave i j hz (spatialDirection a)

theorem shear_rot_origin {t : ℝ} (ht : 0 ≤ t) :
    rot (wave 1 0) (0,t) = (-kappa) • EuclideanSpace.single 2 1 := by
  have hz : ((0 : Space),t) ∈ domain := ⟨mem_univ _,ht⟩
  ext i
  fin_cases i <;> simp [rot,coordinates,partial_wave 1 0 _ hz,
    cosine,coordL,spatialDirection,Pi.single_apply]

theorem shear_K_rot_nonzero {ν : ℝ} (hν : 0 < ν) : rot (K ν (wave 1 0)) (0,0) ≠ 0 := by
  have hz : ((0 : Space), (0 : ℝ)) ∈ domain := by simp [domain]
  have he : EqOn (K ν (wave 1 0)) ((ν*kappa^2) • wave 1 0) domain :=
    fun q hq => K_wave 1 0 (by decide) ν hq
  rw [rot_congr he hz,rot_smul (smooth_wave 1 0) hz,shear_rot_origin (by norm_num)]
  have hk : 0 < kappa := mul_pos (by norm_num) Real.pi_pos
  intro h
  have h2 := congrArg (fun v : Space => v 2) h
  simp [Pi.single_apply,smul_smul] at h2
  rcases h2 with h2 | h2 <;> linarith

theorem D2_shear_curl_time {ν : ℝ} (hν : 0 < ν) {u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν (fun _ => 0) shearStart u p)
    (hdt : ∀ z ∈ domain, curlField (timePartial u) z = 0) : False := by
  have hu := hsol.1
  have htrace : ∀ x, u (x,0) = wave 1 0 (x,0) :=
    fun x => hsol.2.2.2.2 x |>.trans (shear_eq_wave x 0)
  have hKtrace : ∀ x, K ν u (x,0) = K ν (wave 1 0) (x,0) :=
    spatial_trace_K hu (smooth_wave 1 0) (by norm_num) htrace ν
  have hr := spatial_trace_rot (smooth_K hu ν) (smooth_K (smooth_wave 1 0) ν)
    (by norm_num) hKtrace 0
  have hz : ((0 : Space),(0 : ℝ)) ∈ domain := by simp [domain]
  exact shear_K_rot_nonzero hν (hr.symm.trans (unforced_curl_K_zero hsol hdt (0,0) hz))

theorem D2_shear_stationary {ν : ℝ} (hν : 0 < ν) {u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν (fun _ => 0) shearStart u p)
    (hdt : ∀ z ∈ domain, timePartial u z = 0) : False := by
  apply D2_shear_curl_time hν hsol
  intro z hz
  have htu : Smooth (timePartial u) := smooth_D hsol.1 timeDirection
  rw [← rot_eq_curlField htu hz,rot_congr hdt hz,rot_zero]

theorem D2_shear_cancel {ν : ℝ} (hν : 0 < ν) {u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν (fun _ => 0) shearStart u p)
    (hcancel : ∀ z ∈ domain, timePartial u z + gradient p z = 0) : False := by
  let x : Space := EuclideanSpace.single 1 (1/4 : ℝ)
  have hz : (x,(0 : ℝ)) ∈ domain := by simp [domain]
  have htrace : ∀ y, u (y,0) = wave 1 0 (y,0) :=
    fun y => hsol.2.2.2.2 y |>.trans (shear_eq_wave y 0)
  have he : K ν u (x,0) = 0 := by
    have hm := hsol.2.2.1 (x,0) hz
    have hc := hcancel (x,0) hz
    unfold JustCheckin.Statement.residual at hm
    change derivative u (x,0) (u (x,0),0) - ν • laplacian u (x,0) = 0
    calc
      _ = (timePartial u (x,0) + derivative u (x,0) (u (x,0),0) -
          ν • laplacian u (x,0) + gradient p (x,0) - 0) -
          (timePartial u (x,0) + gradient p (x,0)) := by abel
      _ = 0 := by rw [hm,hc,sub_zero]
  rw [spatial_trace_K hsol.1 (smooth_wave 1 0) (by norm_num) htrace ν x,
    K_wave 1 0 (by decide) ν hz] at he
  have hs : sine 1 (x,0) = 1 := by
    have ha : kappa*(1/4 : ℝ) = Real.pi/2 := by unfold kappa; ring
    change Real.sin (kappa*(1/4 : ℝ)) = 1
    rw [ha,Real.sin_pi_div_two]
  have hc := congrArg (fun v : Space => v 0) he
  simp [wave,hs,Pi.single_apply] at hc
  have hk : 0 < kappa := mul_pos (by norm_num) Real.pi_pos
  rcases hc with hc | hc <;> linarith

end NSContinuation
