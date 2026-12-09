import NSContinuation.ForceProfiles
import NSContinuation.G
import NSLemmas.ZeroExtension

/- GCY. Exact witnesses and concrete countermodels. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

def shearForce : Velocity := forceProfile 1 0 1 0
def gradientForce : Velocity := forceProfile 0 0 (-kappa) 0
def shearSample : Space := EuclideanSpace.single 1 (1/4 : ℝ)

theorem partial_forceProfile (i j : Fin 3) (a b : ℝ) (k : Fin 3)
    {z : SpaceTime} (hz : z ∈ domain) : «partial» k (forceProfile i j a b) z =
      forceProfile i j (-kappa*coordL i (spatialDirection k)*b)
        (kappa*coordL i (spatialDirection k)*a) z := by
  change D (spatialDirection k) (forceProfile i j a b) z = _
  simpa [spatialDirection] using D_forceProfile i j a b hz (spatialDirection k)

theorem shearForce_admissible : ForceAdmissible shearForce := forceProfile_admissible 1 0 1 0
theorem gradientForce_admissible : ForceAdmissible gradientForce := forceProfile_admissible 0 0 (-kappa) 0

theorem shearForce_trace (x : Space) : shearForce (x,0) = wave 1 0 (x,0) := by
  simp [shearForce,forceProfile,expo,combo,wave]

theorem shearForce_nonzero_curl : ∃ z ∈ domain, curlField shearForce z ≠ 0 := by
  have hz : ((0 : Space),(0 : ℝ)) ∈ domain := by simp [domain]
  refine ⟨(0,0),hz,?_⟩
  rw [← rot_eq_curlField shearForce_admissible.force_smooth hz,
    spatial_trace_rot shearForce_admissible.force_smooth (smooth_wave 1 0)
      (by norm_num) shearForce_trace 0,shear_rot_origin (by norm_num)]
  intro h
  have h2 := congrArg (fun v : Space => v 2) h
  have hk : 0 < kappa := mul_pos (by norm_num) Real.pi_pos
  simp at h2
  linarith

theorem shearForce_divergence_zero : ∀ z ∈ domain, divergence shearForce z = 0 := by
  intro z hz
  simp [divergence,shearForce,partial_forceProfile 1 0 1 0 _ hz,
    Fin.sum_univ_three,forceProfile,combo,coordL,spatialDirection]

theorem gradientForce_divergence_origin : divergence gradientForce (0,0) = -kappa^2 := by
  have hz : ((0 : Space),(0 : ℝ)) ∈ domain := by simp [domain]
  simp [divergence,gradientForce,partial_forceProfile 0 0 (-kappa) 0 _ hz,
    Fin.sum_univ_three,forceProfile,combo,expo,sine,cosine,coordL,spatialDirection,pow_two]

theorem gradientForce_matches_source {z : SpaceTime} (hz : z ∈ domain) :
    gradientForce z = Real.exp (-z.2) • gradient (cosine 0) z := by
  ext i
  have hi := D_cosine 0 hz (spatialDirection i)
  change (D (spatialDirection i) (cosine 0) z) = _ at hi
  simp only [gradientForce,forceProfile,combo,Pi.add_apply,Pi.smul_apply,zero_mul,add_zero,
    expo,gradient,coordinates,PiLp.smul_apply,smul_eq_mul]
  change (Real.exp (-z.2)*(-kappa*sine 0 z))*EuclideanSpace.single 0 (1 : ℝ) i =
    Real.exp (-z.2)*D (spatialDirection i) (cosine 0) z
  rw [hi]
  simp [coordL,spatialDirection,mul_assoc,eq_comm]

theorem divergence_advection_at_rest {u : Velocity} (hu : Smooth u)
    (hinit : ∀ x, u (x,0) = 0) (x : Space) : divergence (advection u) (x,0) = 0 := by
  have he : ∀ y, advection u (y,0) = (0 : Space) := by
    intro y
    change derivative u (y,0) (u (y,0),0) = 0
    rw [hinit y]
    change derivative u (y,0) 0 = 0
    exact map_zero _
  apply Finset.sum_eq_zero
  intro i _
  have hd := spatial_trace_D (smooth_advection hu) (contDiffOn_const : Smooth (fun _ => (0 : Space)))
    (by norm_num) he x i
  have hh : «partial» i (advection u) (x,0) = 0 := hd.trans (D_const 0 _ _)
  rw [hh]
  rfl

theorem pressure_gradient_zero_force_divergence_at_rest {ν : ℝ} {f u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν f (fun _ => 0) u p)
    (hgrad : ∀ z ∈ domain, gradient p z = 0) (x : Space) : divergence f (x,0) = 0 := by
  obtain ⟨hu,hp,hmom,hdiv,hinit⟩ := hsol
  have htu : Smooth (timePartial u) := smooth_D hu timeDirection
  have he : EqOn f (timePartial u + advection u - ν • laplacian u) domain := by
    intro z hz
    have h := hmom z hz
    unfold JustCheckin.Statement.residual at h
    rw [hgrad z hz,add_zero] at h
    exact (sub_eq_zero.mp h).symm
  have hz : (x,(0 : ℝ)) ∈ domain := by simp [domain]
  have hdt : divergence (timePartial u) (x,0) = 0 := divergence_D_zero hu hdiv timeDirection (x,0) hz
  rw [divergence_congr he hz,
    divergence_sub (u := timePartial u + advection u) (v := ν • laplacian u)
      (htu.add (smooth_advection hu)) ((smooth_laplacian hu).const_smul ν) hz,
    divergence_add (u := timePartial u) (v := advection u) htu (smooth_advection hu) hz,
    divergence_smul (smooth_laplacian hu) hz,
    divergence_laplacian_zero hu hdiv (x,0) hz,hdt,divergence_advection_at_rest hu hinit x]
  ring

theorem D3a_shear_stationary_exclusion {ν : ℝ} (hν : 0 < ν) {u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν shearForce (fun _ => 0) u p)
    (hdt : ∀ z ∈ domain, timePartial u z = 0) : False :=
  D1_smooth ν shearForce u p hν shearForce_admissible.force_smooth
    shearForce_nonzero_curl hsol (Or.inl hdt)

theorem D3a_gradient_exclusion {ν : ℝ} {u : Velocity} {p : Pressure}
    (hsol : SmoothSolution ν gradientForce (fun _ => 0) u p)
    (hgrad : ∀ z ∈ domain, gradient p z = 0) : False := by
  have h := pressure_gradient_zero_force_divergence_at_rest hsol hgrad 0
  rw [gradientForce_divergence_origin] at h
  have hk : 0 < kappa := mul_pos (by norm_num) Real.pi_pos
  nlinarith [sq_pos_of_pos hk]

theorem shearForce_sample (t : ℝ) : shearForce (shearSample,t) =
    Real.exp (-t) • EuclideanSpace.single 0 1 := by
  have hs : sine 1 (shearSample,t) = 1 := by
    change Real.sin (kappa*(1/4 : ℝ)) = 1
    have he : kappa*(1/4 : ℝ) = Real.pi/2 := by unfold kappa; ring
    rw [he,Real.sin_pi_div_two]
  simp [shearForce,forceProfile,expo,combo,hs]

theorem shearForce_sample_nonzero (t : ℝ) : shearForce (shearSample,t) ≠ 0 := by
  rw [shearForce_sample]
  intro h
  have h0 := congrArg (fun v : Space => v 0) h
  simp only [PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply] at h0
  simpa using (Real.exp_ne_zero (-t)) (by simpa using h0)

theorem exponential_witness_not_compact_time :
    ¬ ∃ T : ℝ, ∀ z : SpaceTime, T ≤ z.2 → shearForce z = 0 := by
  rintro ⟨T,hT⟩
  exact shearForce_sample_nonzero (max T 0) (hT (shearSample,max T 0) (le_max_left _ _))

theorem D3b_admissible_witness_exclusion (ν : ℝ) (u : Velocity) (p : Pressure)
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p)
    (huzero : ∀ z : SpaceTime, z.2 < 0 → u z = 0)
    (hpzero : ∀ z : SpaceTime, z.2 < 0 → p z = 0)
    (hmom : ∀ z ∈ domain, JustCheckin.Statement.residual ν shearForce u p z = 0) : False := by
  exact shearForce_sample_nonzero 0
    (NSLemmas.D3b_zero_extension_force_zero ν shearForce u p hu hp huzero hpzero hmom shearSample)

theorem zero_smooth_solution (ν : ℝ) :
    SmoothSolution ν (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨contDiffOn_const,contDiffOn_const,?_,?_,?_⟩
  · intro z hz
    have hpart (i : Fin 3) : «partial» i (fun _ : SpaceTime => (0 : Space)) = (fun _ => (0 : Space)) := by
      funext q
      simp [«partial»,derivative]
    have hl : laplacian (fun _ : SpaceTime => (0 : Space)) z = 0 := by
      unfold laplacian
      simp_rw [hpart]
      simp
    have hg : gradient (fun _ : SpaceTime => (0 : ℝ)) z = 0 := by
      ext i
      simp [gradient,coordinates,«partial»,derivative]
    simp [JustCheckin.Statement.residual,timePartial,derivative,hl,hg]
  · intro z hz
    simp [divergence,«partial»,derivative]
  · intro x
    rfl

theorem zeroPast_constant_not_smooth : ¬ ContDiff ℝ ∞ (zeroPast (fun _ : SpaceTime => (1 : ℝ))) := by
  intro hc
  have h := NSLemmas.zero_on_past_boundary (zeroPast (fun _ : SpaceTime => (1 : ℝ))) hc.continuous
    (fun z hz => by simp [zeroPast,hz]) (0 : Space)
  norm_num [zeroPast] at h

end NSContinuation
