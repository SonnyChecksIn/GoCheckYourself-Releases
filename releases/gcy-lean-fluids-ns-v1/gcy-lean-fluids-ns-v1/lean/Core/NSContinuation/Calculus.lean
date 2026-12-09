import NSLemmas.UnprovedTargets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/- GCY. Actual within derivatives on the closed half-space. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement

abbrev D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : SpaceTime) (F : SpaceTime → E) : SpaceTime → E := fun z => derivative F z v

theorem unique_domain : UniqueDiffOn ℝ domain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem closure_interior_domain : closure (interior domain) = domain := by
  simp [domain, interior_prod_eq, closure_prod_eq]

theorem smooth_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) (v : SpaceTime) : Smooth (D v F) :=
  (hF.fderivWithin unique_domain (by simp)).clm_apply contDiffOn_const

theorem D_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime → E} (h : EqOn F G domain) {z : SpaceTime} (hz : z ∈ domain)
    (v : SpaceTime) : D v F z = D v G z :=
  congrArg (fun L : SpaceTime →L[ℝ] E => L v) (fderivWithin_congr' h hz)

theorem D_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (v z : SpaceTime) : D v (fun _ : SpaceTime => a) z = 0 := by
  simp [D, derivative, fderivWithin_const]

theorem D_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime → E} (hF : Smooth F) (hG : Smooth G)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v (F + G) z = D v F z + D v G z := by
  simp only [D, derivative, fderivWithin_add (unique_domain z hz)
    (hF.differentiableOn (by simp) z hz) (hG.differentiableOn (by simp) z hz),
    ContinuousLinearMap.add_apply]

theorem D_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime → E} (hF : Smooth F) (hG : Smooth G)
    {z : SpaceTime} (hz : z ∈ domain) (v : SpaceTime) :
    D v (F - G) z = D v F z - D v G z := by
  simp only [D, derivative, fderivWithin_sub (unique_domain z hz)
    (hF.differentiableOn (by simp) z hz) (hG.differentiableOn (by simp) z hz),
    ContinuousLinearMap.sub_apply]

theorem D_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {g : SpaceTime → E} (hg : Smooth g) {z : SpaceTime} (hz : z ∈ domain)
    (v : SpaceTime) : D v (fun q => L (g q)) z = L (D v g z) := by
  have hd := L.hasFDerivAt.comp_hasFDerivWithinAt z
    (hg.differentiableOn (by simp) z hz).hasFDerivWithinAt
  exact congrArg (fun T => T v) (hd.fderivWithin (unique_domain z hz))

theorem D_component {u : Velocity} (hu : Smooth u) {z : SpaceTime} (hz : z ∈ domain)
    (v : SpaceTime) (i : Fin 3) :
    D v (fun q => u q i) z = D v u z i :=
  D_linear (EuclideanSpace.proj i) hu hz v

theorem smooth_component {u : Velocity} (hu : Smooth u) (i : Fin 3) :
    Smooth (fun z => u z i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.fun_comp_contDiffOn hu

theorem D_twice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {z : SpaceTime} (hz : z ∈ domain)
    (v w : SpaceTime) :
    D v (D w F) z = derivative (derivative F) z v w := by
  have hs : Smooth (derivative F) := hF.fderivWithin unique_domain (by simp)
  exact D_linear (ContinuousLinearMap.apply ℝ E w) hs hz v

theorem D_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {z : SpaceTime} (hz : z ∈ domain)
    (v w : SpaceTime) : D v (D w F) z = D w (D v F) z := by
  rw [D_twice hF hz, D_twice hF hz]
  exact (hF z hz).isSymmSndFDerivWithinAt (by simp) unique_domain
    (by rwa [closure_interior_domain]) hz v w

theorem time_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F)
    (hzero : ∀ z ∈ domain, timePartial F z = 0)
    {z : SpaceTime} (hz : z ∈ domain) : F z = F (z.1,0) := by
  let g : ℝ → E := fun t => F (z.1,t)
  have hg : ContDiffOn ℝ ∞ g (Ici 0) :=
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) (fun t ht => ⟨mem_univ _,ht⟩)
  apply (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (hg.differentiableOn (by simp)) ?_ hz.2 (by simp)
  intro t ht
  have hd := (hF.differentiableOn (by simp) (z.1,t) ⟨mem_univ _,ht⟩).hasFDerivWithinAt
  have hc := hd.comp t ((hasFDerivWithinAt_const z.1 t (Ici 0)).prodMk
    (hasFDerivWithinAt_id t (Ici 0))) (fun s hs => ⟨mem_univ _,hs⟩)
  have he := hc.fderivWithin (uniqueDiffOn_Ici 0 t ht)
  change fderivWithin ℝ (F ∘ Prod.mk z.1) (Ici 0) t = 0
  rw [he]
  apply ContinuousLinearMap.ext
  intro r
  have hr : ((0 : Space),r) = r • timeDirection := by ext <;> simp [timeDirection]
  change derivative F (z.1,t) (0,r) = 0
  rw [hr, map_smul]
  change r • timePartial F (z.1,t) = 0
  rw [hzero _ ⟨mem_univ _,ht⟩, smul_zero]

def rot (u : Velocity) : Velocity := fun z => coordinates.symm
  ![«partial» 1 u z 2 - «partial» 2 u z 1,
    «partial» 2 u z 0 - «partial» 0 u z 2,
    «partial» 0 u z 1 - «partial» 1 u z 0]

theorem smooth_rot {u : Velocity} (hu : Smooth u) : Smooth (rot u) := by
  apply coordinates.symm.contDiff.fun_comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i <;> simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · exact (smooth_component (smooth_D hu _) _).sub (smooth_component (smooth_D hu _) _)
  · exact (smooth_component (smooth_D hu _) _).sub (smooth_component (smooth_D hu _) _)
  · exact (smooth_component (smooth_D hu _) _).sub (smooth_component (smooth_D hu _) _)

theorem rot_eq_curlField {u : Velocity} (hu : Smooth u) {z : SpaceTime} (hz : z ∈ domain) :
    rot u z = NSLemmas.Targets.curlField u z := by
  have hd := (hu.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hs := hd.comp_hasFDerivAt z.1
    ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
    (Filter.Eventually.of_forall (fun y => (show (y,z.2) ∈ domain from ⟨mem_univ _,hz.2⟩)))
  have hslice : fderiv ℝ (fun y => u (y,z.2)) z.1 =
      (derivative u z).comp ((ContinuousLinearMap.id ℝ Space).prod 0) := hs.fderiv
  ext i
  fin_cases i <;> simp [rot, NSLemmas.Targets.curlField, NavierStokes.SpatialCurl.curl,
    hslice, NavierStokes.ProblemStatement.coordinateVector, «partial», spatialDirection,
    derivative, coordinates]

end NSContinuation
