import NSContinuation.UnforcedShear

/- GCY. Divergence commutation from genuine derivatives. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

def divMap : (SpaceTime →L[ℝ] Space) →L[ℝ] ℝ := ∑ i : Fin 3, curlEntry i i

theorem divergence_eq_map (u : Velocity) (z : SpaceTime) :
    divergence u z = divMap (derivative u z) := by
  simp [divergence,divMap,curlEntry,«partial»]

theorem smooth_divergence {u : Velocity} (hu : Smooth u) : Smooth (divergence u) :=
  (divMap.contDiff.fun_comp_contDiffOn (hu.fderivWithin unique_domain (by simp))).congr
    (fun z _ => (divergence_eq_map u z).symm)

theorem D_divergence {u : Velocity} (hu : Smooth u) {z : SpaceTime} (hz : z ∈ domain)
    (v : SpaceTime) : D v (divergence u) z = divergence (D v u) z := by
  have hs : Smooth (derivative u) := hu.fderivWithin unique_domain (by simp)
  have he : derivative (D v u) z = D v (derivative u) z := by
    apply ContinuousLinearMap.ext
    intro w
    exact (D_commute hu hz w v).trans (D_twice hu hz v w)
  calc
    D v (divergence u) z = D v (fun q => divMap (derivative u q)) z :=
      D_congr (fun q _ => divergence_eq_map u q) hz v
    _ = divMap (D v (derivative u) z) := D_linear divMap hs hz v
    _ = divergence (D v u) z := by rw [divergence_eq_map,he]

theorem divergence_congr {u v : Velocity} (he : EqOn u v domain)
    {z : SpaceTime} (hz : z ∈ domain) : divergence u z = divergence v z := by
  rw [divergence_eq_map,divergence_eq_map]
  exact congrArg divMap (fderivWithin_congr' he hz)

theorem divergence_add {u v : Velocity} (hu : Smooth u) (hv : Smooth v)
    {z : SpaceTime} (hz : z ∈ domain) : divergence (u+v) z = divergence u z + divergence v z := by
  simp only [divergence_eq_map,derivative,fderivWithin_add (unique_domain z hz)
    (hu.differentiableOn (by simp) z hz) (hv.differentiableOn (by simp) z hz),map_add]

theorem divergence_sub {u v : Velocity} (hu : Smooth u) (hv : Smooth v)
    {z : SpaceTime} (hz : z ∈ domain) : divergence (u-v) z = divergence u z - divergence v z := by
  simp only [divergence_eq_map,derivative,fderivWithin_sub (unique_domain z hz)
    (hu.differentiableOn (by simp) z hz) (hv.differentiableOn (by simp) z hz),map_sub]

theorem divergence_smul {u : Velocity} (hu : Smooth u) {z : SpaceTime} (hz : z ∈ domain)
    (c : ℝ) : divergence (c • u) z = c * divergence u z := by
  have hd := ((hu.differentiableOn (by simp) z hz).hasFDerivWithinAt.const_smul c).fderivWithin
    (unique_domain z hz)
  simp only [divergence_eq_map,derivative]
  rw [hd,map_smul,smul_eq_mul]

theorem divergence_zero (z : SpaceTime) : divergence (fun _ => (0 : Space)) z = 0 := by
  simp [divergence_eq_map,derivative]

theorem divergence_sum {ι : Type*} [Fintype ι] {u : ι → Velocity} (hu : ∀ i, Smooth (u i))
    {z : SpaceTime} (hz : z ∈ domain) :
    divergence (fun q => ∑ i, u i q) z = ∑ i, divergence (u i) z := by
  classical
  have hd := HasFDerivWithinAt.sum (u := Finset.univ)
    (fun i _ => (hu i |>.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  have he := hd.fderivWithin (unique_domain z hz)
  rw [show (∑ i, u i) = (fun q => ∑ i, u i q) from
    funext (fun q => Finset.sum_apply q Finset.univ u)] at he
  simp only [divergence_eq_map,derivative,he,map_sum]

theorem divergence_D_zero {u : Velocity} (hu : Smooth u)
    (hdiv : ∀ z ∈ domain, divergence u z = 0) (v : SpaceTime) :
    ∀ z ∈ domain, divergence (D v u) z = 0 := by
  intro z hz
  rw [← D_divergence hu hz v]
  exact (D_congr hdiv hz v).trans (D_const 0 v z)

theorem divergence_laplacian_zero {u : Velocity} (hu : Smooth u)
    (hdiv : ∀ z ∈ domain, divergence u z = 0) :
    ∀ z ∈ domain, divergence (laplacian u) z = 0 := by
  intro z hz
  change divergence (fun q => ∑ i : Fin 3, D (spatialDirection i) (D (spatialDirection i) u) q) z = 0
  rw [divergence_sum (fun i => smooth_D (smooth_D hu _) _) hz]
  apply Finset.sum_eq_zero
  intro i _
  exact divergence_D_zero (smooth_D hu _) (divergence_D_zero hu hdiv _) _ z hz

theorem unforced_zero_pressure_div_advection {ν : ℝ} {u : Velocity} {p : Pressure}
    {u0 : Space → Space} (hsol : SmoothSolution ν (fun _ => 0) u0 u p)
    (hgrad : ∀ z ∈ domain, gradient p z = 0) :
    ∀ z ∈ domain, divergence (advection u) z = 0 := by
  obtain ⟨hu,hp,hmom,hdiv,hinit⟩ := hsol
  have htu : Smooth (timePartial u) := smooth_D hu timeDirection
  have he : EqOn (advection u) (ν • laplacian u - timePartial u) domain := by
    intro z hz
    have h := hmom z hz
    unfold JustCheckin.Statement.residual at h
    rw [hgrad z hz] at h
    change derivative u z (u z,0) = ν • laplacian u z - timePartial u z
    apply sub_eq_zero.mp
    calc
      _ = timePartial u z + derivative u z (u z,0) - ν • laplacian u z + 0 - 0 := by abel
      _ = 0 := h
  intro z hz
  have hdt : divergence (timePartial u) z = 0 := divergence_D_zero hu hdiv timeDirection z hz
  rw [divergence_congr he hz,
    divergence_sub (u := ν • laplacian u) (v := timePartial u)
      ((smooth_laplacian hu).const_smul ν) htu hz,
    divergence_smul (smooth_laplacian hu) hz,
    divergence_laplacian_zero hu hdiv z hz,
    hdt,mul_zero,sub_zero]

end NSContinuation
