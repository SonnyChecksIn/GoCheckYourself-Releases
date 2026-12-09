/-
common-force, part A, 28 Oct 2026. GCY.
Time-only viscosity scaling against the comparator's whole-space solution structure.

If (w, q) solves the printed whole-space problem at viscosity one with start `ν⁻¹ • u₀` and force
`F x s = (ν ^ 2)⁻¹ • f x (ν⁻¹ * s)`, then `v x t = ν • w x (ν * t)`, `p x t = ν ^ 2 * q x (ν * t)`
solves it at viscosity `ν` with start `u₀` and force `f`. Space is not rescaled, so the spatial
integrals, divergence, Laplacian and spatial derivatives are untouched.
-/
import SettleCommonForce

noncomputable section
open NavierStokes.Comparator Set MeasureTheory
open scoped ContDiff Laplacian


namespace CommonForceLVE
open CClosures

/-- The time-only scaling map `(x, s) ↦ (x, c * s)` as a continuous linear map. -/
def timeScale (c : ℝ) : R3 × ℝ →L[ℝ] R3 × ℝ :=
  (ContinuousLinearMap.fst ℝ R3 ℝ).prod (c • ContinuousLinearMap.snd ℝ R3 ℝ)

@[simp] theorem timeScale_apply (c : ℝ) (z : R3 × ℝ) : timeScale c z = (z.1, c * z.2) := by
  simp [timeScale]

theorem timeScale_mapsTo {c : ℝ} (hc : 0 ≤ c) :
    MapsTo (timeScale c) (univ ×ˢ Ici (0 : ℝ)) (univ ×ˢ Ici (0 : ℝ)) := by
  intro z hz
  simp only [mem_prod, mem_univ, mem_Ici, true_and] at hz ⊢
  simpa using mul_nonneg hc hz

theorem timeScale_preimage {c : ℝ} (hc : 0 < c) :
    timeScale c ⁻¹' (univ ×ˢ Ici (0 : ℝ)) = univ ×ˢ Ici (0 : ℝ) := by
  ext z
  simp only [mem_preimage, timeScale_apply, mem_prod, mem_univ, mem_Ici, true_and]
  exact mul_nonneg_iff_of_pos_left hc

/-- A smooth field on `univ ×ˢ Ici 0` has smooth spatial slices at nonnegative times. -/
theorem slice_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : R3 → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ici (0 : ℝ))) {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (fun y => g y s) := by
  have h1 : ContDiffOn ℝ ∞ (fun y : R3 => (y, s)) univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have h2 := hg.comp h1 (fun y _ => by simp [hs])
  exact contDiffOn_univ.1 h2

/-- A smooth field on `univ ×ˢ Ici 0` has smooth time slices on `Ici 0`. -/
theorem slice_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : R3 → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ici (0 : ℝ))) (x : R3) :
    ContDiffOn ℝ ∞ (fun s => g x s) (Ici (0 : ℝ)) := by
  have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => (x, s)) (Ici (0 : ℝ)) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  exact hg.comp h1 (fun s hs => by simpa using hs)

/-- Smoothness is preserved by the time-only scaling and a constant factor. -/
theorem smooth_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : R3 → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ici (0 : ℝ))) {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    ContDiffOn ℝ ∞ (↿(fun x t => a • g x (c * t))) (univ ×ˢ Ici (0 : ℝ)) := by
  have h := (hg.comp (timeScale c).contDiff.contDiffOn (timeScale_mapsTo hc)).const_smul a
  refine h.congr ?_
  intro z _
  simp [Function.HasUncurry.uncurry, Function.comp]

/-- The scaled velocity. -/
def scaledVel (ν : ℝ) (w : R3 → ℝ → R3) : R3 → ℝ → R3 := fun x t => ν • w x (ν * t)

/-- The scaled pressure. -/
def scaledPres (ν : ℝ) (q : R3 → ℝ → ℝ) : R3 → ℝ → ℝ := fun x t => ν ^ 2 * q x (ν * t)

/-- The viscosity-one start attached to `u₀` at viscosity `ν`. -/
def startOne (ν : ℝ) (u₀ : R3 → R3) : R3 → R3 := fun x => ν⁻¹ • u₀ x

/-- The viscosity-one force attached to `f` at viscosity `ν`. -/
def forceOne (ν : ℝ) (f : R3 → ℝ → R3) : R3 → ℝ → R3 := fun x s => (ν ^ 2)⁻¹ • f x (ν⁻¹ * s)

theorem time_derivWithin_scaled {g : R3 → ℝ → R3}
    (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ici (0 : ℝ))) {ν : ℝ} (hν : 0 < ν) (x : R3) {t : ℝ}
    (ht : 0 ≤ t) :
    derivWithin (fun s => ν • g x (ν * s)) (Ici 0) t =
      (ν * ν) • derivWithin (g x ·) (Ici 0) (ν * t) := by
  have hνt : ν * t ∈ Ici (0 : ℝ) := mul_nonneg hν.le ht
  have hd : DifferentiableWithinAt ℝ (g x ·) (Ici 0) (ν * t) :=
    ((slice_time hg x).differentiableOn (by simp)) _ hνt
  have h1 : HasDerivWithinAt (g x ·) (derivWithin (g x ·) (Ici 0) (ν * t)) (Ici 0) (ν * t) :=
    hd.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => ν * s) ν (Ici 0) t := by
    simpa using (hasDerivWithinAt_id t (Ici (0 : ℝ))).const_mul ν
  have h3 := h1.scomp t h2 (fun s hs => mul_nonneg hν.le hs)
  have h4 := h3.const_smul ν
  have h5 := h4.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have e : (fun s => ν • g x (ν * s)) = ν • ((fun y => g x y) ∘ HMul.hMul ν) := by
    funext s; rfl
  rw [e, h5, smul_smul]

theorem gradient_const_mul_fun {q : R3 → ℝ} (c : ℝ) (x : R3) :
    gradient (fun y => c * q y) x = c • gradient q x := by
  by_cases hc : c = 0
  · subst hc; simp
  · have : Invertible c := invertibleOfNonzero hc
    have h : fderiv ℝ (fun y => c * q y) x = c • fderiv ℝ q x := by
      have e : (fun y => c * q y) = c • q := by funext y; rfl
      rw [e]
      exact fderiv_const_smul_of_invertible (𝕜 := ℝ) (f := q) (x := x) c
    simp only [gradient, h, map_smulₛₗ]
    rfl

/-- The scaling lemma: a viscosity-one solution for the attached data gives a solution at `ν`. -/
theorem sol_of_sol_one {ν : ℝ} (hν : 0 < ν) {u₀ : R3 → R3} {f : R3 → ℝ → R3}
    (h : Sol 1 (startOne ν u₀) (forceOne ν f)) : Sol ν u₀ f := by
  obtain ⟨w, q, hs⟩ := h
  have hν0 : ν ≠ 0 := hν.ne'
  refine ⟨scaledVel ν w, scaledPres ν q, ?_⟩
  have hw := hs.velocity_smooth
  have hq := hs.pressure_smooth
  refine
    { navier_stokes := ?_
      div_free := ?_
      initial_condition := ?_
      velocity_smooth := ?_
      pressure_smooth := ?_
      integrable := ?_
      globally_bounded_energy := ?_ }
  · intro x t ht
    have hνt : 0 ≤ ν * t := mul_nonneg hν.le ht
    have hns := hs.navier_stokes x (ν * t) hνt
    have hsl : ContDiff ℝ ∞ (fun y => w y (ν * t)) := slice_space hw hνt
    have hql : ContDiff ℝ ∞ (fun y => q y (ν * t)) := slice_space hq hνt
    have : Invertible ν := invertibleOfNonzero hν0
    have hfd : fderiv ℝ (fun y => ν • w y (ν * t)) x = ν • fderiv ℝ (fun y => w y (ν * t)) x :=
      fderiv_const_smul_of_invertible (f := fun y => w y (ν * t)) ν
    have hlap : Δ (fun y => ν • w y (ν * t)) x = ν • Δ (fun y => w y (ν * t)) x :=
      InnerProductSpace.laplacian_smul (f := fun y => w y (ν * t)) ν (hsl.contDiffAt.of_le (by simp))
    have hgr : gradient (fun y => ν ^ 2 * q y (ν * t)) x =
        ν ^ 2 • gradient (fun y => q y (ν * t)) x := gradient_const_mul_fun _ x
    have hf : f x t = ν ^ 2 • forceOne ν f x (ν * t) := by
      simp only [forceOne, smul_smul]
      rw [mul_inv_cancel₀ (pow_ne_zero 2 hν0), ← mul_assoc, inv_mul_cancel₀ hν0, one_mul,
        one_smul]
    simp only [scaledVel, scaledPres]
    rw [time_derivWithin_scaled hw hν x ht, hfd, hlap, hgr, hf]
    simp only [one_smul] at hns
    have hlin : (fderiv ℝ (fun y => w y (ν * t)) x) (ν • w x (ν * t)) =
        ν • (fderiv ℝ (fun y => w y (ν * t)) x) (w x (ν * t)) := map_smul _ _ _
    rw [ContinuousLinearMap.smul_apply, hlin]
    have key : derivWithin (w x ·) (Ici 0) (ν * t) +
        (fderiv ℝ (fun y => w y (ν * t)) x) (w x (ν * t)) =
        Δ (fun y => w y (ν * t)) x - gradient (fun y => q y (ν * t)) x +
          forceOne ν f x (ν * t) := hns
    calc (ν * ν) • derivWithin (w x ·) (Ici 0) (ν * t) +
          ν • ν • (fderiv ℝ (fun y => w y (ν * t)) x) (w x (ν * t))
        = ν ^ 2 • (derivWithin (w x ·) (Ici 0) (ν * t) +
          (fderiv ℝ (fun y => w y (ν * t)) x) (w x (ν * t))) := by
          rw [smul_add, smul_smul, sq]
      _ = ν ^ 2 • (Δ (fun y => w y (ν * t)) x - gradient (fun y => q y (ν * t)) x +
          forceOne ν f x (ν * t)) := by rw [key]
      _ = ν • ν • Δ (fun y => w y (ν * t)) x - ν ^ 2 • gradient (fun y => q y (ν * t)) x +
          ν ^ 2 • forceOne ν f x (ν * t) := by
          rw [smul_add, smul_sub, smul_smul, sq]
  · intro x t ht
    have hνt : 0 ≤ ν * t := mul_nonneg hν.le ht
    have hsl : ContDiff ℝ ∞ (fun y => w y (ν * t)) := slice_space hw hνt
    have hd := hs.div_free x (ν * t) hνt
    show divergence (fun y => ν • w y (ν * t)) x = 0
    rw [divergence_smul ν ((hsl.differentiable (by simp)) x)]
    simp [hd]
  · intro x
    simp only [scaledVel, mul_zero, hs.initial_condition x, startOne, smul_smul,
      mul_inv_cancel₀ hν0, one_smul]
  · exact smooth_scaled hw hν.le ν
  · have h := smooth_scaled hq hν.le (ν ^ 2)
    refine h.congr ?_
    intro z _
    simp [scaledPres, Function.HasUncurry.uncurry, smul_eq_mul]
  · intro t ht
    have hνt : 0 ≤ ν * t := mul_nonneg hν.le ht
    have hm := (hs.integrable (ν * t) hνt).const_mul |ν|
    have e : (fun x => ‖scaledVel ν w x t‖) = fun x => |ν| * ‖w x (ν * t)‖ := by
      funext x
      simp [scaledVel, norm_smul, Real.norm_eq_abs]
    rw [e]
    exact hm
  · obtain ⟨E, hE⟩ := hs.globally_bounded_energy
    refine ⟨ν ^ 2 * E, ?_⟩
    intro t ht
    have hνt : 0 ≤ ν * t := mul_nonneg hν.le ht
    have h1 : (∫ x : R3, ‖scaledVel ν w x t‖ ^ 2) = ν ^ 2 * ∫ x : R3, ‖w x (ν * t)‖ ^ 2 := by
      rw [← integral_const_mul]
      congr 1
      funext x
      simp [scaledVel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact mul_lt_mul_of_pos_left (hE (ν * t) hνt) (by positivity)

end CommonForceLVE

#print axioms CommonForceLVE.sol_of_sol_one
