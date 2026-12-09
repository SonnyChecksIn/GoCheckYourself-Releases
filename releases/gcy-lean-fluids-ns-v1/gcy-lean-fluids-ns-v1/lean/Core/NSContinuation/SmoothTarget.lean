import NSContinuation.SmoothTargetOperators

/- GCY. D1 in the exact smooth target from the predecessor. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

theorem rot_congr {u v : Velocity} (h : EqOn u v domain)
    {z : SpaceTime} (hz : z ∈ domain) : rot u z = rot v z := by
  rw [rot_eq_map,rot_eq_map]
  exact congrArg rotMap (fderivWithin_congr' h hz)

theorem rot_add {u v : Velocity} (hu : Smooth u) (hv : Smooth v)
    {z : SpaceTime} (hz : z ∈ domain) : rot (u+v) z = rot u z + rot v z := by
  simp only [rot_eq_map,derivative,fderivWithin_add (unique_domain z hz)
    (hu.differentiableOn (by simp) z hz) (hv.differentiableOn (by simp) z hz),map_add]

theorem rot_zero (z : SpaceTime) : rot (fun _ => (0 : Space)) z = 0 := by
  simp [rot_eq_map,derivative]

theorem vorticity_rest {u : Velocity} (hu : Smooth u) (hinit : ∀ x, u (x,0) = 0)
    (hdt : ∀ z ∈ domain, rot (timePartial u) z = 0)
    {z : SpaceTime} (hz : z ∈ domain) : rot u z = 0 := by
  have ht : ∀ q ∈ domain, timePartial (rot u) q = 0 := by
    intro q hq
    exact (D_rot hu hq timeDirection).trans (hdt q hq)
  rw [time_constant (smooth_rot hu) ht hz,rot_eq_curlField hu (show (z.1,0) ∈ domain by simp [domain])]
  change NavierStokes.SpatialCurl.curl (fun y => u (y,0)) z.1 = 0
  have he : (fun y => u (y,0)) = (fun _ : Space => (0 : Space)) := funext hinit
  rw [he,NavierStokes.SpatialCurl.curl_zero]

theorem D1_curl_time {ν : ℝ} {f u : Velocity} {p : Pressure}
    (hf : Smooth f)
    (hsol : SmoothSolution ν f (fun _ => 0) u p)
    (hdt : ∀ z ∈ domain, curlField (timePartial u) z = 0) :
    ∀ z ∈ domain, curlField f z = 0 := by
  obtain ⟨hu,hp,hmom,hdiv,hinit⟩ := hsol
  have htu : Smooth (timePartial u) := smooth_D hu timeDirection
  have hrot : ∀ z ∈ domain, rot u z = 0 := by
    intro z hz
    exact vorticity_rest hu hinit (fun q hq => (rot_eq_curlField htu hq).trans (hdt q hq)) hz
  have he : EqOn f (timePartial u + gradient (kinetic u) + gradient p) domain := by
    intro z hz
    have h := hmom z hz
    unfold JustCheckin.Statement.residual at h
    rw [advection_gradient hu hz (hrot z hz),laplacian_zero_of_rot_div hu hrot hdiv hz,smul_zero,sub_zero] at h
    exact (sub_eq_zero.mp h).symm
  intro z hz
  rw [← rot_eq_curlField hf hz]
  rw [rot_congr he hz,rot_add (u := timePartial u + gradient (kinetic u)) (v := gradient p)
      (htu.add (smooth_gradient (smooth_kinetic hu))) (smooth_gradient hp) hz,
    rot_add (u := timePartial u) (v := gradient (kinetic u)) htu (smooth_gradient (smooth_kinetic hu)) hz,
    rot_gradient (smooth_kinetic hu) hz,rot_gradient hp hz]
  simp only [add_zero]
  exact (rot_eq_curlField htu hz).trans (hdt z hz)

theorem D1_smooth : NSLemmas.Targets.D1Smooth := by
  intro ν f u p hν hf hcurl hsol hdeg
  obtain ⟨hu,hp,hmom,hdiv,hinit⟩ := hsol
  have htu : Smooth (timePartial u) := smooth_D hu timeDirection
  have hrotTime : ∀ z ∈ domain, curlField (timePartial u) z = 0 := by
    rcases hdeg with hstationary | hcancel | hcurltime
    · intro z hz
      rw [← rot_eq_curlField htu hz,rot_congr hstationary hz,rot_zero]
    · intro z hz
      have he : EqOn (timePartial u + gradient p) (fun _ => (0 : Space)) domain := hcancel
      have hr := rot_congr he hz
      rw [rot_add htu (smooth_gradient hp) hz,rot_gradient hp hz,rot_zero,add_zero] at hr
      exact (rot_eq_curlField htu hz).symm.trans hr
    · exact hcurltime
  obtain ⟨z,hz,hne⟩ := hcurl
  exact hne (D1_curl_time hf ⟨hu,hp,hmom,hdiv,hinit⟩ hrotTime z hz)

end NSContinuation
