import PressureTime
import Mathlib.Analysis.Calculus.TangentCone.Prod

                                                                                          
noncomputable section
open Set
open scoped ContDiff
namespace JustExploringFlow
open JustExploringPressure JustExploringTime

abbrev Velocity := SpaceTime → Space
abbrev Pressure := SpaceTime → ℝ

def Smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceTime → E) : Prop := ContDiffOn ℝ ∞ f domain

def Periodic {E : Type*} (f : SpaceTime → E) : Prop :=
  ∀ z ∈ domain, ∀ j, f (z.1 + basis j, z.2) = f z

def D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceTime → E) (z : SpaceTime) : SpaceTime →L[ℝ] E :=
  fderivWithin ℝ f domain z

def spacePartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceTime → E) (j : Fin 3) (z : SpaceTime) : E := D f z (basis j, 0)

def gradient (p : Pressure) (z : SpaceTime) : Space := fun j => spacePartial p j z
def laplacian (u : Velocity) (z : SpaceTime) : Space := ∑ j, spacePartial (spacePartial u j) j z

def residual (nu : ℝ) (u : Velocity) (p : Pressure) (z : SpaceTime) : Space :=
  D u z (0,1) + D u z (u z,0) - nu • laplacian u z + gradient p z

theorem unique_domain : UniqueDiffOn ℝ domain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem smooth_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) (j : Fin 3) : Smooth (spacePartial f j) :=
  (hf.fderivWithin unique_domain (by simp)).clm_apply contDiffOn_const

theorem periodic_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) (hperiod : Periodic f) : Periodic (D f) := by
  intro z hz j
  let v : SpaceTime := (basis j, 0)
  have hzv : z + v ∈ domain := ⟨mem_univ _, by simpa [v] using hz.2⟩
  have hdiff := (hf.differentiableOn (by simp) (z + v) hzv).hasFDerivWithinAt
  have hc := hdiff.comp z ((hasFDerivAt_id z).add_const v).hasFDerivWithinAt
    (fun (q : SpaceTime) (hq : q ∈ domain) =>
      (show q + v ∈ domain from ⟨mem_univ _, by simpa [v] using hq.2⟩))
  have he : EqOn (fun q => f (q + v)) f domain := by
    intro q hq
    change f (q.1 + basis j, q.2 + 0) = f q
    simpa only [add_zero] using hperiod q hq j
  have hfd := hc.fderivWithin (unique_domain z hz)
  have hfdeq : fderivWithin ℝ (fun q => f (q + v)) domain z = D f z :=
    fderivWithin_congr' he hz
  have heq : z + v = (z.1 + basis j, z.2) := by ext <;> simp [v]
  simpa [D, heq, ContinuousLinearMap.comp_id] using hfd.symm.trans hfdeq

theorem periodic_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) (hperiod : Periodic f) (i : Fin 3) :
    Periodic (spacePartial f i) := by
  intro z hz j
  exact congrArg (fun L => L (basis i,0)) (periodic_derivative hf hperiod z hz j)

theorem periodic_laplacian {u : Velocity} (hu : Smooth u) (hperiod : Periodic u) :
    Periodic (laplacian u) := by
  intro z hz j
  apply Finset.sum_congr rfl
  intro i _
  exact periodic_partial (smooth_partial hu i) (periodic_partial hu hperiod i) i z hz j

theorem periodic_pressure_gradient {u : Velocity} {p : Pressure} (nu : ℝ)
    (hu : Smooth u) (hperiod : Periodic u)
    (hmomentum : ∀ z ∈ domain, residual nu u p z = 0) : Periodic (gradient p) := by
  intro z hz j
  have hzt : (z.1 + basis j, z.2) ∈ domain := ⟨mem_univ _, hz.2⟩
  have hm1 := hmomentum (z.1 + basis j, z.2) hzt
  have hm0 := hmomentum z hz
  have hd := periodic_derivative hu hperiod z hz j
  have hl := periodic_laplacian hu hperiod z hz j
  have hv := hperiod z hz j
  have he : gradient p (z.1 + basis j,z.2) - gradient p z =
      residual nu u p (z.1 + basis j,z.2) - residual nu u p z := by
    unfold residual
    rw [hd, hl, hv]
    abel
  rw [hm1, hm0, sub_self] at he
  exact sub_eq_zero.mp he

theorem slice_derivative_basis {p : Pressure} (hp : Smooth p)
    {t : ℝ} (ht : t ∈ times) (x : Space) (j : Fin 3) :
    fderiv ℝ (fun y => p (y,t)) x (basis j) = gradient p (x,t) j := by
  have hz : (x,t) ∈ domain := ⟨mem_univ _,ht⟩
  have hd := (hp.differentiableOn (by simp) (x,t) hz).hasFDerivWithinAt
  have hc := hd.comp_hasFDerivAt x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)) (Filter.Eventually.of_forall
      (fun y => (show (y,t) ∈ domain from ⟨mem_univ _,ht⟩)))
  have he := congrArg (fun L => L (basis j)) hc.fderiv
  simpa [gradient, spacePartial, D, ContinuousLinearMap.comp_apply, Function.comp_def] using he

theorem slice_derivative_periodic {p : Pressure} (hp : Smooth p)
    (hg : Periodic (gradient p)) {t : ℝ} (ht : t ∈ times) (j : Fin 3) (x : Space) :
    fderiv ℝ (fun y => p (y,t)) (x + basis j) = fderiv ℝ (fun y => p (y,t)) x := by
  ext v
  have hv : v = ∑ i, v i • basis i := by
    ext k
    simp [basis, Pi.single_apply]
  rw [hv, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, slice_derivative_basis hp ht, slice_derivative_basis hp ht]
  exact congrArg (fun w => v i • w i) (hg (x,t) ⟨mem_univ _,ht⟩ j)

theorem unforced_pressure_decomposition {u : Velocity} {p : Pressure} (nu : ℝ)
    (hu : Smooth u) (hp : Smooth p) (hperiod : Periodic u)
    (hmomentum : ∀ z ∈ domain, residual nu u p z = 0) :
    (∀ t ∈ times, ∀ j, Function.Periodic (periodicPart (fun y => p (y,t))) (basis j)) ∧
    (∃ Y : ℝ → Space, ContDiffOn ℝ ∞ Y times ∧ Y 0 = 0 ∧ derivWithin Y times 0 = 0 ∧
      ∀ t ∈ times, derivWithin (derivWithin Y times) times t = -slope p t) := by
  have hg := periodic_pressure_gradient nu hu hperiod hmomentum
  have hs : ∀ t ∈ times, ∀ j x,
      fderiv ℝ (fun y => p (y,t)) (x + basis j) = fderiv ℝ (fun y => p (y,t)) x :=
    fun t ht j x => slice_derivative_periodic hp hg ht j x
  exact ⟨fun t ht => (canonical_spacetime_decomposition hp hs t ht).2, path_for_pressure hp⟩

end JustExploringFlow

#print axioms JustExploringFlow.unique_domain
#print axioms JustExploringFlow.smooth_partial
#print axioms JustExploringFlow.periodic_derivative
#print axioms JustExploringFlow.periodic_partial
#print axioms JustExploringFlow.periodic_laplacian
#print axioms JustExploringFlow.periodic_pressure_gradient
#print axioms JustExploringFlow.slice_derivative_basis
#print axioms JustExploringFlow.slice_derivative_periodic
#print axioms JustExploringFlow.unforced_pressure_decomposition
