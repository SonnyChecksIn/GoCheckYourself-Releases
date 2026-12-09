import TaoConjecture18
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Tao's Conjecture 1.8: a solution of any spatial period

Tao (arXiv:1108.1165v4, p. 3) calls a solution periodic with period `L` when its data have
period `L` and `u(t, x + L k) = u(t, x)` for every `k ∈ ℤ³`. Data of period 1 also have
other periods, so a solution in Tao's sense may have any period `L > 0`. The file
`TaoConjecture18.lean` refutes the conjecture for solutions of period 1. This file closes
the gap: for every `L > 0`, a smooth solution on `[0, T]` whose velocity and pressure have
period `L`, driven by a force of period 1 from a start of period 1, has velocity and
pressure of period 1. So OpenAI's force has no smooth solution of any period.

Route.
* Rescaling `x ↦ L x`, `t ↦ L² t` (velocity times `L`, pressure times `L²`) turns a solution
  of period `L` into one of period 1, so classical uniqueness on the unit torus gives
  uniqueness on the `L` torus.
* Shifting by `e_j` gives a second solution of period `L` with the same force and start;
  uniqueness makes the velocity 1-periodic.
* The equation then makes `∇(p(· + e_j) − p)` vanish, so `p(· + e_j) − p` is a constant
  `c_j(t)`; a continuous function of period `L` is bounded, so `c_j(t) = 0`.
* The end times `t = 0` and `t = T` follow by continuity.
-/

noncomputable section

open Set Filter NavierStokes.ProblemStatement
open scoped ContDiff Topology

namespace TaoConjecture18Period

/-- Period `L` in each coordinate direction, at the given times. -/
def PeriodsOn {V : Type*} (L : ℝ) (times : Set ℝ) (g : SpaceTime → V) : Prop :=
  ∀ t ∈ times, ∀ x : Space, ∀ i : Fin 3, g (t, x + L • coordinateVector i) = g (t, x)

theorem periodsOn_one {V : Type*} {times : Set ℝ} {g : SpaceTime → V} :
    PeriodsOn 1 times g ↔ UnitSpatialPeriodsOn times g := by
  simp [PeriodsOn, UnitSpatialPeriodsOn]

/-! ### Translation by a unit coordinate vector -/

/-- Translation of the spatial variable by `e_j`. -/
def shift {V : Type*} (j : Fin 3) (g : SpaceTime → V) : SpaceTime → V :=
  fun z => g (z.1, z.2 + coordinateVector j)

theorem fderiv_shift_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : Fin 3) (g : SpaceTime → V) (t : ℝ) (x : Space) :
    fderiv ℝ (fun y : Space => shift j g (t, y)) x =
      fderiv ℝ (fun y : Space => g (t, y)) (x + coordinateVector j) :=
  fderiv_comp_add_right (f := fun y : Space => g (t, y)) (coordinateVector j)

theorem shift_spatialDerivative (j : Fin 3) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDerivative (shift j u) t x = spatialDerivative u t (x + coordinateVector j) :=
  fderiv_shift_slice j u t x

theorem shift_temporalDerivative (j : Fin 3) (u : VelocityField) (t : ℝ) (x : Space) :
    temporalDerivative (shift j u) t x = temporalDerivative u t (x + coordinateVector j) :=
  rfl

theorem shift_advection (j : Fin 3) (u : VelocityField) (t : ℝ) (x : Space) :
    advection (shift j u) t x = advection u t (x + coordinateVector j) := by
  unfold advection
  rw [shift_spatialDerivative]
  rfl

theorem shift_laplacian (j : Fin 3) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialLaplacian (shift j u) t x = spatialLaplacian u t (x + coordinateVector j) := by
  unfold spatialLaplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun y : Space => spatialDerivative (shift j u) t y (coordinateVector i)) =
      fun y : Space => spatialDerivative u t (y + coordinateVector j) (coordinateVector i) := by
    funext y
    rw [shift_spatialDerivative]
  rw [h]
  exact congrArg (fun A : Space →L[ℝ] Space => A (coordinateVector i))
    (fderiv_comp_add_right (f := fun y : Space => spatialDerivative u t y (coordinateVector i))
      (coordinateVector j))

theorem shift_gradient (j : Fin 3) (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient (shift j p) t x = pressureGradient p t (x + coordinateVector j) := by
  unfold pressureGradient
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_shift_slice]

theorem shift_divergence (j : Fin 3) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDivergence (shift j u) t x = spatialDivergence u t (x + coordinateVector j) := by
  unfold spatialDivergence
  simp only [shift_spatialDerivative]

theorem shift_residual (j : Fin 3) (u : VelocityField) (p : PressureField) (t : ℝ) (x : Space) :
    NavierStokesR3.ProblemStatement.navierStokesResidual 1 (shift j u) (shift j p) t x =
      NavierStokesR3.ProblemStatement.navierStokesResidual 1 u p t (x + coordinateVector j) := by
  simp only [NavierStokesR3.ProblemStatement.navierStokesResidual, shift_temporalDerivative,
    shift_advection, shift_laplacian, shift_gradient]

theorem shift_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ} (j : Fin 3)
    {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (shift j g) (Icc 0 T ×ˢ univ) := by
  have hmap : ContDiff ℝ ∞ (fun z : SpaceTime => (z.1, z.2 + coordinateVector j)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  exact hg.comp hmap.contDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩)

theorem shift_periodsOn {V : Type*} {L : ℝ} {times : Set ℝ} (j : Fin 3)
    {g : SpaceTime → V} (hg : PeriodsOn L times g) : PeriodsOn L times (shift j g) := by
  intro t ht x i
  show g (t, x + L • coordinateVector i + coordinateVector j) = g (t, x + coordinateVector j)
  rw [add_right_comm]
  exact hg t ht _ i

/-! ### Rescaling space by `L` and time by `L²` -/

/-- Multiplication by a nonzero real number, as a linear isomorphism of space. -/
def smulEquiv (L : ℝ) (hL : L ≠ 0) : Space ≃L[ℝ] Space :=
  (LinearEquiv.smulOfNeZero ℝ Space L hL).toContinuousLinearEquiv

@[simp] theorem smulEquiv_apply (L : ℝ) (hL : L ≠ 0) (x : Space) :
    smulEquiv L hL x = L • x := rfl

/-- Multiplication by a nonzero real number, as a linear isomorphism of the time line. -/
def timeEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv

@[simp] theorem timeEquiv_apply (c : ℝ) (hc : c ≠ 0) (s : ℝ) :
    timeEquiv c hc s = c • s := rfl

/-- `a • g(L² t, L x)`. -/
def scale {V : Type*} [SMul ℝ V] (a L : ℝ) (g : SpaceTime → V) : SpaceTime → V :=
  fun z => a • g (L ^ 2 * z.1, L • z.2)

theorem scale_fderiv_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) {L : ℝ} (hL : L ≠ 0) (g : SpaceTime → V) (t : ℝ) (x w : Space) :
    fderiv ℝ (fun y : Space => scale a L g (t, y)) x w =
      (a * L) • fderiv ℝ (fun y : Space => g (L ^ 2 * t, y)) (L • x) w := by
  have h1 : (fun y : Space => scale a L g (t, y)) =
      a • ((fun y : Space => g (L ^ 2 * t, y)) ∘ smulEquiv L hL) := by
    funext y
    rfl
  rw [h1, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_apply,
    (smulEquiv L hL).comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smulEquiv_apply,
    map_smul, smul_smul]

theorem scale_spatialDerivative (a : ℝ) {L : ℝ} (hL : L ≠ 0) (u : VelocityField)
    (t : ℝ) (x : Space) :
    spatialDerivative (scale a L u) t x =
      (a * L) • spatialDerivative u (L ^ 2 * t) (L • x) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.smul_apply]
  exact scale_fderiv_slice a hL u t x w

theorem scale_advection (a : ℝ) {L : ℝ} (hL : L ≠ 0) (u : VelocityField) (t : ℝ) (x : Space) :
    advection (scale a L u) t x = (a ^ 2 * L) • advection u (L ^ 2 * t) (L • x) := by
  unfold advection
  rw [scale_spatialDerivative a hL, ContinuousLinearMap.smul_apply]
  show (a * L) • spatialDerivative u (L ^ 2 * t) (L • x) (a • u (L ^ 2 * t, L • x)) = _
  rw [map_smul, smul_smul, show a * L * a = a ^ 2 * L by ring]

theorem scale_laplacian (a : ℝ) {L : ℝ} (hL : L ≠ 0) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialLaplacian (scale a L u) t x = (a * L ^ 2) • spatialLaplacian u (L ^ 2 * t) (L • x) := by
  unfold spatialLaplacian
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun y : Space => spatialDerivative (scale a L u) t y (coordinateVector i)) =
      (a * L) • ((fun z : Space => spatialDerivative u (L ^ 2 * t) z (coordinateVector i)) ∘
        smulEquiv L hL) := by
    funext y
    rw [scale_spatialDerivative a hL, ContinuousLinearMap.smul_apply]
    rfl
  rw [h, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_apply,
    (smulEquiv L hL).comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smulEquiv_apply,
    map_smul, smul_smul]
  rw [show a * L * L = a * L ^ 2 by ring]

theorem scale_gradient (b : ℝ) {L : ℝ} (hL : L ≠ 0) (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient (scale b L p) t x = (b * L) • pressureGradient p (L ^ 2 * t) (L • x) := by
  unfold pressureGradient
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scale_fderiv_slice b hL p t x, smul_eq_mul, mul_smul]

theorem scale_divergence (a : ℝ) {L : ℝ} (hL : L ≠ 0) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDivergence (scale a L u) t x = (a * L) * spatialDivergence u (L ^ 2 * t) (L • x) := by
  unfold spatialDivergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scale_spatialDerivative a hL, ContinuousLinearMap.smul_apply]
  simp

theorem scale_temporalDerivative (a : ℝ) {L : ℝ} (hL : L ≠ 0) (u : VelocityField)
    (t : ℝ) (x : Space) :
    temporalDerivative (scale a L u) t x =
      (a * L ^ 2) • temporalDerivative u (L ^ 2 * t) (L • x) := by
  have hc : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have h1 : (fun s : ℝ => scale a L u (s, x)) =
      a • ((fun s : ℝ => u (s, L • x)) ∘ timeEquiv (L ^ 2) hc) := by
    funext s
    rfl
  unfold temporalDerivative
  rw [h1, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_apply,
    (timeEquiv (L ^ 2) hc).comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, timeEquiv_apply,
    map_smul, smul_smul]
  simp only [smul_eq_mul]

theorem scale_residual {L : ℝ} (hL : L ≠ 0) (u : VelocityField) (p : PressureField)
    (t : ℝ) (x : Space) :
    NavierStokesR3.ProblemStatement.navierStokesResidual 1 (scale L L u) (scale (L ^ 2) L p) t x =
      L ^ 3 • NavierStokesR3.ProblemStatement.navierStokesResidual 1 u p (L ^ 2 * t) (L • x) := by
  have e1 : L * L ^ 2 = L ^ 3 := by ring
  have e2 : L ^ 2 * L = L ^ 3 := by ring
  simp only [NavierStokesR3.ProblemStatement.navierStokesResidual, one_smul,
    scale_temporalDerivative L hL, scale_advection L hL, scale_laplacian L hL,
    scale_gradient (L ^ 2) hL, e1, e2, smul_add, smul_sub]

theorem time_mem {L T t : ℝ} (hL : 0 < L) (ht : t ∈ Icc 0 (T / L ^ 2)) :
    L ^ 2 * t ∈ Icc 0 T := by
  have hc : 0 < L ^ 2 := pow_pos hL 2
  refine ⟨mul_nonneg hc.le ht.1, ?_⟩
  calc L ^ 2 * t = t * L ^ 2 := mul_comm _ _
    _ ≤ T := (le_div_iff₀ hc).mp ht.2

theorem time_mem_Ioo {L T t : ℝ} (hL : 0 < L) (ht : t ∈ Ioo 0 (T / L ^ 2)) :
    L ^ 2 * t ∈ Ioo 0 T := by
  have hc : 0 < L ^ 2 := pow_pos hL 2
  refine ⟨mul_pos hc ht.1, ?_⟩
  calc L ^ 2 * t = t * L ^ 2 := mul_comm _ _
    _ < T := (lt_div_iff₀ hc).mp ht.2

theorem time_mem_inv {L T t : ℝ} (hL : 0 < L) (ht : t ∈ Icc 0 T) :
    t / L ^ 2 ∈ Icc 0 (T / L ^ 2) := by
  have hc : 0 < L ^ 2 := pow_pos hL 2
  exact ⟨div_nonneg ht.1 hc.le, div_le_div_of_nonneg_right ht.2 hc.le⟩

theorem scale_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : ℝ) {L T : ℝ}
    (hL : 0 < L) {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (scale a L g) (Icc 0 (T / L ^ 2) ×ˢ univ) := by
  have hmap : ContDiff ℝ ∞ (fun z : SpaceTime => (L ^ 2 * z.1, L • z.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.const_smul L)
  exact (hg.comp hmap.contDiffOn (fun z hz => ⟨time_mem hL hz.1, mem_univ _⟩)).const_smul a

theorem scale_unit_periodic {V : Type*} [SMul ℝ V] (a : ℝ) {L T : ℝ} (hL : 0 < L)
    {g : SpaceTime → V} (hg : PeriodsOn L (Icc 0 T) g) :
    UnitSpatialPeriodsOn (Icc 0 (T / L ^ 2)) (scale a L g) := by
  intro t ht x i
  show a • g (L ^ 2 * t, L • (x + coordinateVector i)) = a • g (L ^ 2 * t, L • x)
  rw [smul_add, hg _ (time_mem hL ht) _ i]

/-! ### Uniqueness on the `L` torus -/

/-- Two smooth solutions at viscosity 1 with velocity and pressure of period `L`, the same
force and the same start agree on `[0, T]`. -/
theorem uniqueness_period {L T : ℝ} (hL : 0 < L) {u v : VelocityField} {p q : PressureField}
    {f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ univ)) (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ p (Icc 0 T ×ˢ univ)) (hq : ContDiffOn ℝ ∞ q (Icc 0 T ×ˢ univ))
    (hpu : PeriodsOn L (Icc 0 T) u) (hpv : PeriodsOn L (Icc 0 T) v)
    (hpp : PeriodsOn L (Icc 0 T) p) (hpq : PeriodsOn L (Icc 0 T) q)
    (hdu : ∀ t ∈ Ioo 0 T, ∀ x : Space, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo 0 T, ∀ x : Space, spatialDivergence v t x = 0)
    (hNSu : ∀ t ∈ Ioo 0 T, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual 1 u p t x = f (t, x))
    (hNSv : ∀ t ∈ Ioo 0 T, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual 1 v q t x = f (t, x))
    (hinit : ∀ x : Space, u (0, x) = v (0, x)) :
    ∀ t ∈ Icc 0 T, ∀ x : Space, u (t, x) = v (t, x) := by
  have hL0 : L ≠ 0 := hL.ne'
  have key := NavierStokes.PeriodicUniqueness.classical_uniqueness_on_Icc
    (a := 0) (b := T / L ^ 2) (f := fun z => L ^ 3 • f (L ^ 2 * z.1, L • z.2))
    (scale_smooth L hL hu) (scale_smooth L hL hv)
    (scale_smooth (L ^ 2) hL hp) (scale_smooth (L ^ 2) hL hq)
    (scale_unit_periodic L hL hpu) (scale_unit_periodic L hL hpv)
    (scale_unit_periodic (L ^ 2) hL hpp) (scale_unit_periodic (L ^ 2) hL hpq)
    (fun t ht x => by rw [scale_divergence L hL0, hdu _ (time_mem_Ioo hL ht), mul_zero])
    (fun t ht x => by rw [scale_divergence L hL0, hdv _ (time_mem_Ioo hL ht), mul_zero])
    (fun t ht x => by
      show _ = L ^ 3 • f (L ^ 2 * t, L • x)
      rw [← NavierStokesR3.ProblemStatement.residual_at_viscosity_one, scale_residual hL0,
        hNSu _ (time_mem_Ioo hL ht)])
    (fun t ht x => by
      show _ = L ^ 3 • f (L ^ 2 * t, L • x)
      rw [← NavierStokesR3.ProblemStatement.residual_at_viscosity_one, scale_residual hL0,
        hNSv _ (time_mem_Ioo hL ht)])
    (fun x => by
      show L • u (L ^ 2 * 0, L • x) = L • v (L ^ 2 * 0, L • x)
      rw [mul_zero, hinit])
  intro t ht x
  have h := key (t / L ^ 2) (time_mem_inv hL ht) (L⁻¹ • x)
  change L • u (L ^ 2 * (t / L ^ 2), L • L⁻¹ • x) = L • v (L ^ 2 * (t / L ^ 2), L • L⁻¹ • x) at h
  have e1 : L ^ 2 * (t / L ^ 2) = t := by field_simp
  have e2 : L • L⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ hL0, one_smul]
  rw [e1, e2] at h
  exact smul_right_injective Space hL0 h

/-! ### A solution of period `L` has period 1 -/

/-- The shifted velocity equals the velocity: the velocity has period 1. -/
theorem velocity_unit_periodic {L T : ℝ} (hL : 0 < L) {u0 : Space → Space}
    {F v : VelocityField} {q : PressureField}
    (hu0 : ∀ x : Space, ∀ i : Fin 3, u0 (x + coordinateVector i) = u0 x)
    (hF : UnitSpatialPeriodsOn (Ioo 0 T) F)
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ univ)) (hq : ContDiffOn ℝ ∞ q (Icc 0 T ×ˢ univ))
    (hpv : PeriodsOn L (Icc 0 T) v) (hpq : PeriodsOn L (Icc 0 T) q)
    (hdv : ∀ t ∈ Ioo 0 T, ∀ x : Space, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo 0 T, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual 1 v q t x = F (t, x))
    (hinit : ∀ x : Space, v (0, x) = u0 x) (j : Fin 3) :
    ∀ t ∈ Icc 0 T, ∀ x : Space, v (t, x + coordinateVector j) = v (t, x) :=
  uniqueness_period hL (shift_smooth j hv) hv (shift_smooth j hq) hq
    (shift_periodsOn j hpv) hpv (shift_periodsOn j hpq) hpq
    (fun t ht x => by rw [shift_divergence]; exact hdv t ht _) hdv
    (fun t ht x => by rw [shift_residual, hNS t ht, hF t ht x j]) hNS
    (fun x => by
      show v (0, x + coordinateVector j) = v (0, x)
      rw [hinit, hinit, hu0])

/-- Fields that agree on the closed slab have the same time derivative (at interior times),
advection and Laplacian. -/
theorem terms_congr {T : ℝ} {u w : VelocityField}
    (h : ∀ t ∈ Icc 0 T, ∀ y : Space, w (t, y) = u (t, y)) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (x : Space) :
    temporalDerivative w t x = temporalDerivative u t x ∧ advection w t x = advection u t x ∧
      spatialLaplacian w t x = spatialLaplacian u t x := by
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have hslice : (fun y : Space => w (t, y)) = fun y : Space => u (t, y) := funext (h t ht')
  have hD : ∀ y : Space, spatialDerivative w t y = spatialDerivative u t y := fun y => by
    unfold spatialDerivative
    rw [hslice]
  refine ⟨?_, ?_, ?_⟩
  · have hev : (fun s : ℝ => w (s, x)) =ᶠ[𝓝 t] fun s : ℝ => u (s, x) :=
      Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun s hs => h s hs x
    unfold temporalDerivative
    rw [hev.fderiv_eq]
  · unfold advection
    rw [hD, h t ht' x]
  · unfold spatialLaplacian
    simp only [hD]

/-- A continuous function of period `L > 0` along a line, which grows by `c` over each unit
step, has `c = 0`. -/
theorem increment_zero {L c : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hper : Function.Periodic h L)
    (hcont : Continuous h) (hstep : ∀ s : ℝ, h (s + 1) = h s + c) : c = 0 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hper.isBounded_of_continuous hL.ne' hcont)
  have hn : ∀ n : ℕ, h n = h 0 + n * c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, hstep, ih]
      ring
  by_contra hc
  have hcpos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨n, hnlt⟩ := exists_nat_gt (2 * C / |c|)
  have h1 : ‖h n‖ ≤ C := hC _ ⟨n, rfl⟩
  have h2 : ‖h 0‖ ≤ C := hC _ ⟨0, rfl⟩
  rw [Real.norm_eq_abs] at h1 h2
  have h3 : |(n : ℝ) * c| ≤ 2 * C := by
    have : (n : ℝ) * c = h n - h 0 := by rw [hn n]; ring
    rw [this]
    calc |h n - h 0| ≤ |h n| + |h 0| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  rw [abs_mul, Nat.abs_cast] at h3
  have h4 : 2 * C < n * |c| := (div_lt_iff₀ hcpos).mp hnlt
  linarith

/-- The main reduction: velocity and pressure of a solution of period `L` have period 1. -/
theorem period_reduction {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {u0 : Space → Space}
    {F v : VelocityField} {q : PressureField}
    (hu0 : ∀ x : Space, ∀ i : Fin 3, u0 (x + coordinateVector i) = u0 x)
    (hF : UnitSpatialPeriodsOn (Ioo 0 T) F)
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ univ)) (hq : ContDiffOn ℝ ∞ q (Icc 0 T ×ˢ univ))
    (hpv : PeriodsOn L (Icc 0 T) v) (hpq : PeriodsOn L (Icc 0 T) q)
    (hdv : ∀ t ∈ Ioo 0 T, ∀ x : Space, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo 0 T, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual 1 v q t x = F (t, x))
    (hinit : ∀ x : Space, v (0, x) = u0 x) :
    UnitSpatialPeriodsOn (Icc 0 T) v ∧ UnitSpatialPeriodsOn (Icc 0 T) q := by
  have hvel := velocity_unit_periodic hL hu0 hF hv hq hpv hpq hdv hNS hinit
  refine ⟨fun t ht x j => hvel j t ht x, ?_⟩
  -- interior times
  have hint : ∀ t ∈ Ioo 0 T, ∀ x : Space, ∀ j : Fin 3,
      q (t, x + coordinateVector j) = q (t, x) := by
    intro t ht x0 j
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    -- equal pressure gradients
    have hgrad : ∀ x : Space,
        pressureGradient q t (x + coordinateVector j) = pressureGradient q t x := by
      intro x
      have h1 := hNS t ht (x + coordinateVector j)
      have h2 := hNS t ht x
      rw [hF t ht x j, ← shift_residual] at h1
      obtain ⟨e1, e2, e3⟩ := terms_congr (w := shift j v) (u := v)
        (fun s hs y => hvel j s hs y) ht x
      simp only [NavierStokesR3.ProblemStatement.navierStokesResidual, e1, e2, e3,
        shift_gradient] at h1 h2
      exact add_left_cancel (h1.trans h2.symm)
    have hsm : ContDiff ℝ ∞ (fun y : Space => q (t, y)) :=
      NavierStokes.PeriodicUniqueness.spatial_smooth (a := 0) (b := T) hq ht'
    have hdiff : Differentiable ℝ (fun y : Space => q (t, y)) :=
      hsm.differentiable (by simp)
    -- equal derivatives
    have hfd : ∀ x : Space, fderiv ℝ (fun y : Space => q (t, y)) (x + coordinateVector j) =
        fderiv ℝ (fun y : Space => q (t, y)) x := by
      intro x
      have hg := hgrad x
      rw [NavierStokes.ComparatorBridge.gradient_eq, NavierStokes.ComparatorBridge.gradient_eq]
        at hg
      unfold gradient at hg
      exact (InnerProductSpace.toDual ℝ Space).symm.injective hg
    -- the increment is constant in space
    set g : Space → ℝ := fun y => q (t, y + coordinateVector j) - q (t, y) with hgdef
    have hgd : Differentiable ℝ g :=
      (hdiff.comp (differentiable_id.add_const _)).sub hdiff
    have hg0 : ∀ y : Space, fderiv ℝ g y = 0 := by
      intro y
      have hA : DifferentiableAt ℝ (fun y : Space => q (t, y + coordinateVector j)) y :=
        (hdiff.comp (differentiable_id.add_const _)) y
      have hB : fderiv ℝ (fun y : Space => q (t, y + coordinateVector j)) y =
          fderiv ℝ (fun y : Space => q (t, y)) (y + coordinateVector j) :=
        fderiv_comp_add_right (f := fun y : Space => q (t, y)) (coordinateVector j)
      rw [hgdef]
      show fderiv ℝ ((fun y : Space => q (t, y + coordinateVector j)) -
        fun y : Space => q (t, y)) y = 0
      rw [fderiv_sub hA (hdiff y), hB, hfd, sub_self]
    have hconst : ∀ y : Space, g y = g 0 := fun y => is_const_of_fderiv_eq_zero hgd hg0 y 0
    -- along the line through x0 in direction e_j
    set hl : ℝ → ℝ := fun s => q (t, x0 + s • coordinateVector j) with hldef
    have hper : Function.Periodic hl L := by
      intro s
      show q (t, x0 + (s + L) • coordinateVector j) = q (t, x0 + s • coordinateVector j)
      rw [add_smul, ← add_assoc]
      exact hpq t ht' _ j
    have hcont : Continuous hl :=
      hsm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hstep : ∀ s : ℝ, hl (s + 1) = hl s + g 0 := by
      intro s
      have := hconst (x0 + s • coordinateVector j)
      show q (t, x0 + (s + 1) • coordinateVector j) = q (t, x0 + s • coordinateVector j) + g 0
      rw [add_smul, one_smul, ← add_assoc]
      simp only [hgdef] at this ⊢
      linarith
    have hc0 := increment_zero hL hper hcont hstep
    have := hconst x0
    rw [hc0] at this
    simp only [hgdef] at this
    linarith
  -- closed interval, by continuity
  intro t ht x j
  have hcl : Icc (0 : ℝ) T ⊆ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]
  have hc1 : ContinuousOn (fun s : ℝ => q (s, x + coordinateVector j)) (Icc 0 T) :=
    hq.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ _⟩)
  have hc2 : ContinuousOn (fun s : ℝ => q (s, x)) (Icc 0 T) :=
    hq.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ _⟩)
  exact Set.EqOn.of_subset_closure (fun s hs => hint s hs x j) hc1 hc2 Ioo_subset_Icc_self hcl ht

/-! ### Tao's Conjecture 1.8 with a solution of any period -/

/-- Tao, p. 3: a smooth solution on `[0, T]` at viscosity 1 whose velocity and pressure have
period `L` (the weakest pressure reading, with the solution's own period). -/
structure SmoothSolutionPeriod (L : ℝ) (u0 : Space → Space) (f : VelocityField) (T : ℝ)
    (u : VelocityField) (p : PressureField) : Prop where
  u_smooth : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ univ)
  p_smooth : ContDiffOn ℝ ∞ p (Icc 0 T ×ˢ univ)
  navier_stokes : ∀ t ∈ Ioo 0 T, ∀ x : Space,
    NavierStokesR3.ProblemStatement.navierStokesResidual 1 u p t x = f (t, x)
  divergence_free : ∀ t ∈ Icc 0 T, ∀ x : Space, spatialDivergence u t x = 0
  initial : ∀ x : Space, u (0, x) = u0 x
  u_periodic : PeriodsOn L (Icc 0 T) u
  p_periodic : PeriodsOn L (Icc 0 T) p

/-- Conjecture 1.8 where the solution may have any period `L > 0`. -/
def Conjecture18AnyPeriod : Prop :=
  ∀ (u0 : Space → Space) (f : VelocityField) (T : ℝ), TaoConjecture18.PeriodicData u0 f T →
    ∃ L : ℝ, 0 < L ∧ ∃ u p, SmoothSolutionPeriod L u0 f T u p

/-- One force `F`, smooth and of period 1: for every `T > 0` the data `(0, F, T)` are Tao
periodic data, and for every `T ≥ 1` and every period `L > 0` there is no smooth solution
whose velocity and pressure have period `L`. -/
theorem conjecture18_counterexample_any_period :
    ∃ F : VelocityField,
      (∀ T : ℝ, 0 < T → TaoConjecture18.PeriodicData (fun _ => 0) F T) ∧
      ∀ T : ℝ, 1 ≤ T → ∀ L : ℝ, 0 < L →
        ¬ ∃ u p, SmoothSolutionPeriod L (fun _ => 0) F T u p := by
  obtain ⟨F, hdata, hno⟩ := TaoConjecture18.conjecture18_counterexample
  refine ⟨F, hdata, ?_⟩
  rintro T hT L hL ⟨v, q, hs⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hFp : UnitSpatialPeriodsOn (Ioo 0 T) F := fun t ht x i =>
    (hdata T hT0).f_periodic t ⟨ht.1.le, ht.2.le⟩ x i
  obtain ⟨hpv, hpq⟩ := period_reduction (u0 := fun _ => 0) hL hT0 (fun _ _ => rfl) hFp
    hs.u_smooth hs.p_smooth hs.u_periodic hs.p_periodic
    (fun t ht x => hs.divergence_free t ⟨ht.1.le, ht.2.le⟩ x) hs.navier_stokes hs.initial
  exact hno T hT ⟨v, q,
    { u_smooth := hs.u_smooth
      p_smooth := hs.p_smooth
      navier_stokes := hs.navier_stokes
      divergence_free := hs.divergence_free
      initial := hs.initial
      u_periodic := hpv
      p_normalised := hpq }⟩

/-- Conjecture 1.8 is false even when the solution may take any period. -/
theorem not_conjecture18_any_period : ¬ Conjecture18AnyPeriod := by
  intro hconj
  obtain ⟨F, hdata, hno⟩ := conjecture18_counterexample_any_period
  obtain ⟨L, hL, v, q, hs⟩ := hconj _ F 2 (hdata 2 two_pos)
  exact hno 2 one_le_two L hL ⟨v, q, hs⟩

/-- Sanity check: period 1 in the new sense is the period used in `TaoConjecture18`. -/
theorem solution_period_one {u0 : Space → Space} {f : VelocityField} {T : ℝ}
    {u : VelocityField} {p : PressureField}
    (h : TaoConjecture18.SmoothPeriodicSolution (TaoConjecture18.PeriodicPressure T) u0 f T u p) :
    SmoothSolutionPeriod 1 u0 f T u p :=
  { u_smooth := h.u_smooth
    p_smooth := h.p_smooth
    navier_stokes := h.navier_stokes
    divergence_free := h.divergence_free
    initial := h.initial
    u_periodic := periodsOn_one.mpr h.u_periodic
    p_periodic := periodsOn_one.mpr h.p_normalised }

end TaoConjecture18Period

#print axioms TaoConjecture18Period.period_reduction
#print axioms TaoConjecture18Period.uniqueness_period
#print axioms TaoConjecture18Period.conjecture18_counterexample_any_period
#print axioms TaoConjecture18Period.not_conjecture18_any_period
