import NSContinuation.Calculus

/- Sonny. Differential identities used by D1. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement

def curlEntry (i j : Fin 3) : (SpaceTime →L[ℝ] Space) →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ Space (spatialDirection i))

def rotMap : (SpaceTime →L[ℝ] Space) →L[ℝ] Space :=
  (curlEntry 1 2 - curlEntry 2 1).smulRight (EuclideanSpace.single 0 1) +
  (curlEntry 2 0 - curlEntry 0 2).smulRight (EuclideanSpace.single 1 1) +
  (curlEntry 0 1 - curlEntry 1 0).smulRight (EuclideanSpace.single 2 1)

theorem rot_eq_map (u : Velocity) (z : SpaceTime) : rot u z = rotMap (derivative u z) := by
  ext i
  fin_cases i <;> simp [rot, rotMap, curlEntry, coordinates, «partial», EuclideanSpace.single_apply]

theorem D_rot {u : Velocity} (hu : Smooth u) {z : SpaceTime} (hz : z ∈ domain)
    (v : SpaceTime) : D v (rot u) z = rot (D v u) z := by
  have hs : Smooth (derivative u) := hu.fderivWithin unique_domain (by simp)
  have he : derivative (D v u) z = D v (derivative u) z := by
    apply ContinuousLinearMap.ext
    intro w
    exact (D_commute hu hz w v).trans (D_twice hu hz v w)
  calc
    D v (rot u) z = D v (fun q => rotMap (derivative u q)) z :=
      D_congr (fun q _ => rot_eq_map u q) hz v
    _ = rotMap (D v (derivative u) z) := D_linear rotMap hs hz v
    _ = rot (D v u) z := by rw [rot_eq_map,he]

theorem D_sum {ι : Type*} [Fintype ι] {g : ι → SpaceTime → ℝ}
    (hg : ∀ i, Smooth (g i)) {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v (fun q => ∑ i, g i q) z = ∑ i, D v (g i) z := by
  classical
  have hd := HasFDerivWithinAt.sum (u := Finset.univ)
    (fun i _ => (hg i |>.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  have he := congrArg (fun L : SpaceTime →L[ℝ] ℝ => L v) (hd.fderivWithin (unique_domain z hz))
  rw [show (∑ i, g i) = (fun q => ∑ i, g i q) from funext (fun q => Finset.sum_apply q Finset.univ g)] at he
  simpa [D,derivative,Finset.sum_apply] using he

theorem D_mul {f g : SpaceTime → ℝ} (hf : Smooth f) (hg : Smooth g)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v (fun q => f q * g q) z = f z * D v g z + g z * D v f z := by
  have hd := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt.mul
    (hg.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have he := congrArg (fun L : SpaceTime →L[ℝ] ℝ => L v) (hd.fderivWithin (unique_domain z hz))
  rw [show f*g = (fun q => f q*g q) from rfl] at he
  simpa [D,derivative] using he

theorem smooth_gradient {p : Pressure} (hp : Smooth p) : Smooth (gradient p) := by
  apply coordinates.symm.contDiff.fun_comp_contDiffOn
  exact contDiffOn_pi.mpr (fun i => smooth_D hp (spatialDirection i))

theorem rot_gradient {p : Pressure} (hp : Smooth p) {z : SpaceTime} (hz : z ∈ domain) :
    rot (gradient p) z = 0 := by
  have hc (i j : Fin 3) :
      «partial» i (gradient p) z j = D (spatialDirection i) (D (spatialDirection j) p) z := by
    change (D (spatialDirection i) (gradient p) z) j = _
    rw [← D_component (smooth_gradient hp) hz]
    have he : (fun q => gradient p q j) = «partial» j p := by
      funext q
      simp [gradient,coordinates]
    rw [he]
    rfl
  ext i
  fin_cases i <;> simp [rot,coordinates,hc,D_commute hp hz]

theorem rot_zero_iff_symmetric (u : Velocity) (z : SpaceTime) :
    rot u z = 0 ↔ ∀ i j : Fin 3, «partial» i u z j = «partial» j u z i := by
  constructor
  · intro h i j
    have h0 := congrArg (fun v : Space => v 0) h
    have h1 := congrArg (fun v : Space => v 1) h
    have h2 := congrArg (fun v : Space => v 2) h
    simp [rot,coordinates] at h0 h1 h2
    simp only [sub_eq_zero] at h0 h1 h2
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact h0 | exact h0.symm | exact h1 | exact h1.symm | exact h2 | exact h2.symm
  · intro h
    ext i
    fin_cases i <;> simp [rot,coordinates,h]

def kinetic (u : Velocity) : Pressure := fun z => ∑ i : Fin 3, (u z i)*(u z i)/2

theorem smooth_kinetic {u : Velocity} (hu : Smooth u) : Smooth (kinetic u) := by
  exact ContDiffOn.sum (fun i _ => ((smooth_component hu i).mul
    (smooth_component hu i)).div_const 2)

theorem D_kinetic {u : Velocity} (hu : Smooth u) {z : SpaceTime} (hz : z ∈ domain)
    (v : SpaceTime) : D v (kinetic u) z = ∑ i : Fin 3, u z i * D v u z i := by
  change D v (fun q => ∑ i : Fin 3, u q i * u q i / 2) z = _
  rw [D_sum (fun i => ((smooth_component hu i).mul (smooth_component hu i)).div_const 2) hz]
  apply Finset.sum_congr rfl
  intro i _
  have h := D_linear ((1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    ((smooth_component hu i).mul (smooth_component hu i)) hz v
  have hm := D_mul (smooth_component hu i) (smooth_component hu i) hz v
  have he : (fun q => u q i * u q i / 2) =
      (fun q => ((1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (u q i * u q i)) := by
    funext q
    simp [div_eq_mul_inv,mul_comm]
  rw [he,h]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,smul_eq_mul]
  rw [hm,D_component hu hz]
  ring

theorem advection_gradient {u : Velocity} (hu : Smooth u)
    {z : SpaceTime} (hz : z ∈ domain) (hrot : rot u z = 0) :
    derivative u z (u z,0) = gradient (kinetic u) z := by
  have hv : ((u z,0) : SpaceTime) = ∑ i : Fin 3, (u z i) • spatialDirection i := by
    apply Prod.ext
    · ext j
      simp [spatialDirection,Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    · simp [spatialDirection,Prod.snd_sum]
  have hs := (rot_zero_iff_symmetric u z).mp hrot
  rw [hv,map_sum]
  ext j
  simp only [map_smul,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  change (∑ i : Fin 3, u z i * «partial» i u z j) = D (spatialDirection j) (kinetic u) z
  rw [D_kinetic hu hz]
  exact Finset.sum_congr rfl (fun i _ => by rw [hs i j]; rfl)

theorem laplacian_zero_of_rot_div {u : Velocity} (hu : Smooth u)
    (hrot : ∀ z ∈ domain, rot u z = 0)
    (hdiv : ∀ z ∈ domain, divergence u z = 0)
    {z : SpaceTime} (hz : z ∈ domain) : laplacian u z = 0 := by
  have hs (q : SpaceTime) (hq : q ∈ domain) (i j : Fin 3) :=
    (rot_zero_iff_symmetric u q).mp (hrot q hq) i j
  have hd (i : Fin 3) : D (spatialDirection i) (divergence u) z = 0 :=
    (D_congr hdiv hz _).trans (D_const 0 _ _)
  ext i
  have he := hd i
  change D (spatialDirection i) (fun q => ∑ j : Fin 3, «partial» j u q j) z = 0 at he
  have hsum := D_sum (fun j => smooth_component (smooth_D hu (spatialDirection j)) j) hz (spatialDirection i)
  change D (spatialDirection i) (fun q => ∑ j : Fin 3, «partial» j u q j) z = _ at hsum
  rw [hsum] at he
  change (∑ j : Fin 3, «partial» j («partial» j u) z) i = (0 : Space) i
  rw [show (∑ j : Fin 3, «partial» j («partial» j u) z) i =
      ∑ j : Fin 3, «partial» j («partial» j u) z i from
      map_sum (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
        (fun j : Fin 3 => «partial» j («partial» j u) z) Finset.univ]
  simp only [PiLp.zero_apply]
  convert he using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [D_component (smooth_D hu _) hz]
  have hc := D_commute hu hz (spatialDirection i) (spatialDirection j)
  have hsym := D_congr (fun q hq => hs q hq i j) hz (spatialDirection j)
  change D (spatialDirection j) (fun q => D (spatialDirection i) u q j) z =
    D (spatialDirection j) (fun q => D (spatialDirection j) u q i) z at hsym
  rw [D_component (smooth_D hu _) hz,D_component (smooth_D hu _) hz] at hsym
  exact hsym.symm.trans (congrArg (fun v : Space => v j) hc.symm)

end NSContinuation
