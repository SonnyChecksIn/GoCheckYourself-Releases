import NSContinuation.SmoothTarget

/- GCY. Spatial initial jets derived from the trace. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

theorem spatial_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {t : ℝ} (ht : 0 ≤ t) (x : Space) (i : Fin 3) :
    D (spatialDirection i) F (x,t) =
      fderiv ℝ (fun y => F (y,t)) x (EuclideanSpace.single i 1) := by
  have hd := (hF.differentiableOn (by simp) (x,t) ⟨mem_univ _,ht⟩).hasFDerivWithinAt
  have hs := hd.comp_hasFDerivAt x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
    (Filter.Eventually.of_forall (fun y => (show (y,t) ∈ domain from ⟨mem_univ _,ht⟩)))
  have he : fderiv ℝ (fun y => F (y,t)) x =
    (derivative F (x,t)).comp ((ContinuousLinearMap.id ℝ Space).prod 0) := hs.fderiv
  rw [he]
  rfl

theorem spatial_trace_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime → E} (hF : Smooth F) (hG : Smooth G)
    {t : ℝ} (ht : 0 ≤ t) (he : ∀ x, F (x,t) = G (x,t)) (x : Space) (i : Fin 3) :
    D (spatialDirection i) F (x,t) = D (spatialDirection i) G (x,t) := by
  rw [spatial_slice hF ht,spatial_slice hG ht]
  rw [show (fun y => F (y,t)) = (fun y => G (y,t)) from funext he]

theorem spatial_trace_laplacian {u v : Velocity} (hu : Smooth u) (hv : Smooth v)
    {t : ℝ} (ht : 0 ≤ t) (he : ∀ x, u (x,t) = v (x,t)) (x : Space) :
    laplacian u (x,t) = laplacian v (x,t) := by
  apply Finset.sum_congr rfl
  intro i _
  exact spatial_trace_D (smooth_D hu _) (smooth_D hv _) ht
    (fun y => spatial_trace_D hu hv ht he y i) x i

theorem spatial_trace_rot {u v : Velocity} (hu : Smooth u) (hv : Smooth v)
    {t : ℝ} (ht : 0 ≤ t) (he : ∀ x, u (x,t) = v (x,t)) (x : Space) :
    rot u (x,t) = rot v (x,t) := by
  have hxt : (x,t) ∈ domain := ⟨mem_univ _,ht⟩
  rw [rot_eq_curlField hu hxt,rot_eq_curlField hv hxt]
  change NavierStokes.SpatialCurl.curl (fun y => u (y,t)) x =
    NavierStokes.SpatialCurl.curl (fun y => v (y,t)) x
  rw [show (fun y => u (y,t)) = (fun y => v (y,t)) from funext he]

theorem spatial_argument (a : Space) : ((a,0) : SpaceTime) =
    ∑ i : Fin 3, a i • spatialDirection i := by
  apply Prod.ext
  · ext j
    simp [spatialDirection,Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
  · simp [spatialDirection,Prod.snd_sum]

def advection (u : Velocity) : Velocity := fun z => derivative u z (u z,0)
def K (ν : ℝ) (u : Velocity) : Velocity := advection u - ν • laplacian u

theorem smooth_advection {u : Velocity} (hu : Smooth u) : Smooth (advection u) :=
  (hu.fderivWithin unique_domain (by simp)).clm_apply (hu.prodMk contDiffOn_const)

theorem smooth_laplacian {u : Velocity} (hu : Smooth u) : Smooth (laplacian u) :=
  ContDiffOn.sum (fun i _ => smooth_D (smooth_D hu (spatialDirection i)) (spatialDirection i))

theorem smooth_K {u : Velocity} (hu : Smooth u) (ν : ℝ) : Smooth (K ν u) :=
  (smooth_advection hu).sub ((smooth_laplacian hu).const_smul ν)

theorem spatial_trace_K {u v : Velocity} (hu : Smooth u) (hv : Smooth v)
    {t : ℝ} (ht : 0 ≤ t) (he : ∀ x, u (x,t) = v (x,t)) (ν : ℝ) (x : Space) :
    K ν u (x,t) = K ν v (x,t) := by
  have ha : advection u (x,t) = advection v (x,t) := by
    unfold advection
    rw [he x,spatial_argument (v (x,t)),map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    exact congrArg (fun a => (v (x,t) i) • a) (spatial_trace_D hu hv ht he x i)
  change advection u (x,t) - ν • laplacian u (x,t) =
    advection v (x,t) - ν • laplacian v (x,t)
  rw [ha,spatial_trace_laplacian hu hv ht he]

theorem unforced_curl_K_zero {ν : ℝ} {u : Velocity} {p : Pressure}
    {u0 : Space → Space} (hsol : SmoothSolution ν (fun _ => 0) u0 u p)
    (hdt : ∀ z ∈ domain, curlField (timePartial u) z = 0) :
    ∀ z ∈ domain, rot (K ν u) z = 0 := by
  obtain ⟨hu,hp,hmom,hdiv,hinit⟩ := hsol
  have htu : Smooth (timePartial u) := smooth_D hu timeDirection
  have he : EqOn (K ν u + timePartial u + gradient p) (fun _ => (0 : Space)) domain := by
    intro z hz
    have h := hmom z hz
    unfold JustCheckin.Statement.residual at h
    change derivative u z (u z,0) - ν • laplacian u z + timePartial u z + gradient p z = 0
    simpa only [sub_zero] using (show derivative u z (u z,0) - ν • laplacian u z +
      timePartial u z + gradient p z = JustCheckin.Statement.residual ν (fun _ => 0) u p z by
      unfold JustCheckin.Statement.residual
      abel).trans h
  intro z hz
  have hr := rot_congr he hz
  rw [rot_add (u := K ν u + timePartial u) (v := gradient p)
      ((smooth_K hu ν).add htu) (smooth_gradient hp) hz,
    rot_add (u := K ν u) (v := timePartial u) (smooth_K hu ν) htu hz,
    rot_gradient hp hz,rot_zero,rot_eq_curlField htu hz,hdt z hz] at hr
  simpa only [add_zero] using hr

end NSContinuation
