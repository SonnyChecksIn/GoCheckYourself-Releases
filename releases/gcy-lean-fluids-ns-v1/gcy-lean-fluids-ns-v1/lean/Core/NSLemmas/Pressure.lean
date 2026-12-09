import JustCheckin.Statement
import PressureNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- GCY. Lemma Q in the book's actual residual class. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSLemmas
open JustCheckin JustCheckin.Statement

theorem periodic_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) (hp : Periodic f) : Periodic (derivative f) := by
  intro z hz j
  let v : SpaceTime := (EuclideanSpace.single j 1, 0)
  have hu : UniqueDiffOn ℝ domain := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have hmap : ∀ q ∈ domain, q + v ∈ domain := by
    intro q hq
    exact ⟨mem_univ _, by simpa [v] using hq.2⟩
  have hd := (hf.differentiableOn (by simp) (z + v) (hmap z hz)).hasFDerivWithinAt
  have hc := hd.comp z ((hasFDerivAt_id z).add_const v).hasFDerivWithinAt hmap
  have he : EqOn (fun q => f (q + v)) f domain := by
    intro q hq
    change f (q.1 + EuclideanSpace.single j 1, q.2 + 0) = f q
    simpa only [add_zero] using hp q hq j
  have hfd := hc.fderivWithin (hu z hz)
  have hcon : fderivWithin ℝ (fun q => f (q + v)) domain z = derivative f z :=
    fderivWithin_congr' he hz
  have heq : z + v = (z.1 + EuclideanSpace.single j 1, z.2) := by
    ext <;> simp [v]
  simpa [derivative, heq, ContinuousLinearMap.comp_id] using hfd.symm.trans hcon

theorem periodic_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) (hp : Periodic f) (i : Fin 3) :
    Periodic («partial» i f) := by
  intro z hz j
  exact congrArg (fun L => L (spatialDirection i)) (periodic_derivative hf hp z hz j)

theorem smooth_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : Smooth f) (i : Fin 3) : Smooth («partial» i f) := by
  have hu : UniqueDiffOn ℝ domain := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  exact (hf.fderivWithin hu (by simp)).clm_apply contDiffOn_const

theorem periodic_laplacian {u : Velocity} (hu : Smooth u) (hp : Periodic u) :
    Periodic (laplacian u) := by
  intro z hz j
  apply Finset.sum_congr rfl
  intro i _
  exact periodic_partial (smooth_partial hu i) (periodic_partial hu hp i) i z hz j

/-- Q(a): periodic u and f make the pressure gradient periodic. No pressure growth bound. -/
theorem Q_gradient_periodic (ν : ℝ) (f u : Velocity) (p : Pressure)
    (hu : Smooth u) (hup : Periodic u) (hfp : Periodic f)
    (hmom : ∀ z ∈ domain, JustCheckin.Statement.residual ν f u p z = 0) : Periodic (gradient p) := by
  intro z hz j
  have hzj : (z.1 + EuclideanSpace.single j 1, z.2) ∈ domain := ⟨mem_univ _, hz.2⟩
  have h1 := hmom _ hzj
  have h0 := hmom z hz
  have hd := periodic_derivative hu hup z hz j
  have hl := periodic_laplacian hu hup z hz j
  have hv := hup z hz j
  have hf := hfp z hz j
  have he : gradient p (z.1 + EuclideanSpace.single j 1, z.2) - gradient p z =
      JustCheckin.Statement.residual ν f u p (z.1 + EuclideanSpace.single j 1, z.2) -
        JustCheckin.Statement.residual ν f u p z := by
    unfold JustCheckin.Statement.residual timePartial
    rw [hd, hl, hv, hf]
    abel
  rw [h1, h0, sub_self] at he
  exact sub_eq_zero.mp he

section Sublinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous sublinear function has an arbitrarily small linear majorant,
with a constant allowed to depend on the slope. -/
def SublinearGrowth (p : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : E, |p x| ≤ C + ε * ‖x‖

theorem iterated_jump (p : E → ℝ) (v : E) (c : ℝ)
    (hjump : ∀ x, p (x + v) = p x + c) (n : ℕ) :
    p ((n : ℝ) • v) = p 0 + (n : ℝ) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, hjump, ih]
    ring

theorem sublinear_jump_zero (p : E → ℝ) (v : E) (c : ℝ)
    (hjump : ∀ x, p (x + v) = p x + c) (hsub : SublinearGrowth p) : c = 0 := by
  by_contra hc
  have hcabs : 0 < |c| := abs_pos.mpr hc
  let ε : ℝ := |c| / (2 * (‖v‖ + 1))
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  have heps : 0 < ε := div_pos hcabs hden
  have heq : ε * (2 * (‖v‖ + 1)) = |c| := div_mul_cancel₀ _ (ne_of_gt hden)
  obtain ⟨C,hC⟩ := hsub ε heps
  have hd : 0 < |c| - ε * ‖v‖ := by nlinarith [norm_nonneg v]
  obtain ⟨n,hn⟩ := exists_nat_gt ((C + |p 0|) / (|c| - ε * ‖v‖))
  have hgt : C + |p 0| < (n : ℝ) * (|c| - ε * ‖v‖) := (div_lt_iff₀ hd).mp hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hiter := iterated_jump p v c hjump n
  have hb := hC ((n : ℝ) • v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn0] at hb
  have htri : |(n : ℝ) * c| ≤ |p ((n : ℝ) • v)| + |p 0| := by
    calc
      |(n : ℝ) * c| = |p ((n : ℝ) • v) - p 0| := by rw [hiter]; congr 1; ring
      _ ≤ |p ((n : ℝ) • v)| + |p 0| := abs_sub _ _
  rw [abs_mul, abs_of_nonneg hn0] at htri
  nlinarith

theorem Q_sublinear_periodic (p : E → ℝ) (v : E) (hp : Differentiable ℝ p)
    (hgrad : ∀ x, fderiv ℝ p (x + v) = fderiv ℝ p x)
    (hsub : SublinearGrowth p) : Function.Periodic p v := by
  have hjump : ∀ x, p (x + v) = p x + (p v - p 0) := by
    intro x
    have h := JustExploringPressure.increment_constant p v hp hgrad x 0
    simp only [zero_add] at h
    linarith
  have hz := sublinear_jump_zero p v (p v - p 0) hjump hsub
  intro x
  simpa [hz] using hjump x

end Sublinear

theorem pressure_slice_derivative (p : Pressure) (hp : Smooth p) {t : ℝ} (ht : 0 ≤ t)
    (x : Space) :
    HasFDerivAt (fun y => p (y,t))
      ((derivative p (x,t)).comp ((ContinuousLinearMap.id ℝ Space).prod 0)) x := by
  have hd := (hp.differentiableOn (by simp) (x,t) ⟨mem_univ _,ht⟩).hasFDerivWithinAt
  exact hd.comp_hasFDerivAt x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
    (Filter.Eventually.of_forall (fun y => (show (y,t) ∈ domain from ⟨mem_univ _,ht⟩)))

theorem pressure_slice_gradient (p : Pressure) (hp : Smooth p) {t : ℝ} (ht : 0 ≤ t)
    (x : Space) (i : Fin 3) :
    fderiv ℝ (fun y => p (y,t)) x (EuclideanSpace.single i 1) = gradient p (x,t) i := by
  rw [(pressure_slice_derivative p hp ht x).fderiv]
  simp [gradient, «partial», spatialDirection, coordinates, ContinuousLinearMap.comp_apply]

theorem pressure_slice_periodic_derivative (p : Pressure) (hp : Smooth p)
    (hg : Periodic (gradient p)) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) (x : Space) :
    fderiv ℝ (fun y => p (y,t)) (x + EuclideanSpace.single j 1) =
      fderiv ℝ (fun y => p (y,t)) x := by
  ext v
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i 1 := by
    ext k
    simp [Pi.single_apply]
  rw [hv, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, pressure_slice_gradient p hp ht, pressure_slice_gradient p hp ht]
  exact congrArg (fun w : Space => v i • w i) (hg (x,t) ⟨mem_univ _,ht⟩ j)

/-- Q(b) for every spatial slice on the closed time half-space. -/
theorem Q_pressure_periodic (p : Pressure) (hp : Smooth p)
    (hg : Periodic (gradient p))
    (hsub : ∀ t : ℝ, 0 ≤ t → SublinearGrowth (fun x => p (x,t))) : Periodic p := by
  intro z hz j
  exact Q_sublinear_periodic (fun x => p (x,z.2)) (EuclideanSpace.single j 1)
    (fun x => (pressure_slice_derivative p hp hz.2 x).differentiableAt)
    (pressure_slice_periodic_derivative p hp hg hz.2 j) (hsub z.2 hz.2) z.1

/-- The usual absolute, spatial sublinear condition at infinity. -/
def EventuallySublinear (p : Space → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : Space, R ≤ ‖x‖ → |p x| ≤ ε * ‖x‖

theorem eventual_sublinear_majorant (p : Space → ℝ) (hp : Continuous p)
    (hs : EventuallySublinear p) : SublinearGrowth p := by
  intro ε heps
  obtain ⟨R,hR⟩ := hs ε heps
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space) (max R 0)).exists_bound_of_continuousOn hp.continuousOn
  refine ⟨max B 0,?_⟩
  intro x
  by_cases hx : ‖x‖ ≤ max R 0
  · have hb := hB x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (by nlinarith [le_max_left B 0, mul_nonneg heps.le (norm_nonneg x)])
  · have hr : R ≤ ‖x‖ := (le_max_left R 0).trans (le_of_lt (lt_of_not_ge hx))
    exact (hR x hr).trans (by linarith [le_max_right B 0])

/-- Q in the exact printed solution class, with sublinearity stated at infinity. -/
theorem Q_printed_sublinear_pressure_periodic (ν : ℝ) (f u : Velocity) (p : Pressure)
    (hsol : PrintedSolution ν f u p) (hf : Periodic f)
    (hs : ∀ t : ℝ, 0 ≤ t → EventuallySublinear (fun x => p (x,t))) : Periodic p := by
  apply Q_pressure_periodic p hsol.pressure_smooth
    (Q_gradient_periodic ν f u p hsol.velocity_smooth hsol.velocity_periodic hf hsol.momentum)
  intro t ht
  exact eventual_sublinear_majorant (fun x => p (x,t))
    (show Differentiable ℝ (fun x => p (x,t)) from
      fun x => (pressure_slice_derivative p hsol.pressure_smooth ht x).differentiableAt).continuous
    (hs t ht)

end NSLemmas
