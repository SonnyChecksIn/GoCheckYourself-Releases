import OWA
import OWShear

/- Original-wording part (27-28 Oct 2026). GCY.
   (A), all of space, no push, original wording: a decaying start with a DEGENERATE identity
   makes (A) NOT MET.  The identities are the book's pointwise forms
   (dt u = 0, dt u + grad p = 0, curl dt u = 0, grad p = 0).

   The decaying start is a compactly supported rotation field `rotField (chi * psi)`, where
   `chi` is the bump (equal to 1 on the unit ball) and `psi` is the stream potential of the
   book's periodic shear (resp. crossed shear).  On the unit ball the start IS the shear (resp.
   crossed shear), so the book's shear computations apply there (locality lemmas below). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace OriginalWording
open NavierStokes.Comparator
open JustCheckin JustCheckin.StatementBridge NSLemmas.Targets NSContinuation

/-! ### 1. The rotation field of a compactly supported potential -/

def rotField (φ : R3 → ℝ) (x : R3) : R3 :=
  (-(fderiv ℝ φ x (EuclideanSpace.single 1 1))) • (EuclideanSpace.single 0 1 : R3) +
    (fderiv ℝ φ x (EuclideanSpace.single 0 1)) • (EuclideanSpace.single 1 1 : R3)

theorem rotField_smooth {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (rotField φ) := by
  have h : ∀ w : R3, ContDiff ℝ ∞ (fun x => fderiv ℝ φ x w) := fun w =>
    (hφ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  unfold rotField
  exact ((h _).neg.smul contDiff_const).add ((h _).smul contDiff_const)

theorem rotField_compact {φ : R3 → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (rotField φ) := by
  have hc' : HasCompactSupport (fderiv ℝ φ) := hc.fderiv (𝕜 := ℝ)
  apply HasCompactSupport.intro hc'.isCompact
  intro x hx
  have h0 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [rotField, h0]

theorem rotField_hasFDerivAt {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : R3) :
    HasFDerivAt (rotField φ)
      (((-(fderiv ℝ (fderiv ℝ φ) x).flip (EuclideanSpace.single 1 1 : R3)).smulRight
          (EuclideanSpace.single 0 1 : R3)) +
        ((fderiv ℝ (fderiv ℝ φ) x).flip (EuclideanSpace.single 0 1 : R3)).smulRight
          (EuclideanSpace.single 1 1 : R3)) x := by
  have hc : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x
  have hA : ∀ w : R3, HasFDerivAt (fun y => fderiv ℝ φ y w)
      ((fderiv ℝ (fderiv ℝ φ) x).flip w) x := by
    intro w
    have h := hc.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    simpa using h
  exact ((hA _).neg.smul_const (EuclideanSpace.single 0 1 : R3)).add
    ((hA _).smul_const (EuclideanSpace.single 1 1 : R3))

theorem rotField_div_free {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : R3) :
    divergence (rotField φ) x = 0 := by
  have hsym := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have h01 := hsym.eq (EuclideanSpace.single 0 1 : R3) (EuclideanSpace.single 1 1 : R3)
  rw [divergence, (rotField_hasFDerivAt hφ x).fderiv,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [Fin.sum_univ_three, EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply, h01]

theorem rotField_decay {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x : R3, ‖iteratedFDeriv ℝ m (rotField φ) x‖ ≤ C / (1 + ‖x‖) ^ K := by
  have hcs : HasCompactSupport (iteratedFDeriv ℝ m (rotField φ)) :=
    (rotField_compact hc).iteratedFDeriv m
  have hcont : Continuous (iteratedFDeriv ℝ m (rotField φ)) :=
    (rotField_smooth hφ).continuous_iteratedFDeriv (m := m) (by simp)
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : R3)
  refine ⟨max B 0 * (1 + max R 0) ^ |K|, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ m (rotField φ))
  · have hxR : ‖x‖ ≤ max R 0 := by
      have := hR hx
      rw [mem_closedBall_zero_iff] at this
      exact this.trans (le_max_left _ _)
    have hpos : 0 < (1 + ‖x‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
    rw [le_div_iff₀ hpos]
    have hS : (1 + ‖x‖) ^ K ≤ (1 + max R 0) ^ |K| := by
      rcases le_or_gt 0 K with hK | hK
      · rw [abs_of_nonneg hK]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hK
      · calc (1 + ‖x‖) ^ K ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) hK.le
          _ ≤ (1 + max R 0) ^ |K| :=
            Real.one_le_rpow (by linarith [le_max_right R 0]) (abs_nonneg K)
    exact mul_le_mul ((hB x).trans (le_max_left _ _)) hS hpos.le (le_max_right _ _)
  · have h0 : iteratedFDeriv ℝ m (rotField φ) x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [h0, norm_zero]
    positivity

theorem rotField_condition {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    InitialVelocityConditionDecay (rotField φ) where
  div_free := rotField_div_free hφ
  smooth := rotField_smooth hφ
  decay := rotField_decay hφ hc

/-! ### 2. Stream potentials of the book's shear and crossed shear -/

def potShear (x : R3) : ℝ := Real.cos (2 * Real.pi * x 1) / (2 * Real.pi)

def potCross (x : R3) : ℝ :=
  Real.cos (2 * Real.pi * x 1) / (2 * Real.pi) - Real.cos (2 * Real.pi * x 0) / (2 * Real.pi)

theorem proj_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun x : R3 => x i) :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff

theorem potShear_smooth : ContDiff ℝ ∞ potShear :=
  (Real.contDiff_cos.comp (contDiff_const.mul (proj_smooth 1))).div_const _

theorem potCross_smooth : ContDiff ℝ ∞ potCross :=
  ((Real.contDiff_cos.comp (contDiff_const.mul (proj_smooth 1))).div_const _).sub
    ((Real.contDiff_cos.comp (contDiff_const.mul (proj_smooth 0))).div_const _)

theorem hasFDerivAt_cosCoord (i : Fin 3) (x : R3) :
    HasFDerivAt (fun y : R3 => Real.cos (2 * Real.pi * y i) / (2 * Real.pi))
      (-(Real.sin (2 * Real.pi * x i)) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)) x := by
  have h1 : HasFDerivAt (fun y : R3 => 2 * Real.pi * y i)
      ((2 * Real.pi) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.const_mul (2 * Real.pi)
  have h1' : HasFDerivAt (fun y : R3 => Real.cos (2 * Real.pi * y i))
      (-Real.sin (2 * Real.pi * x i) • ((2 * Real.pi) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ))) x :=
    h1.cos
  have h2 : HasFDerivAt (fun y : R3 => (2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * y i))
      ((2 * Real.pi)⁻¹ • (-Real.sin (2 * Real.pi * x i) •
        ((2 * Real.pi) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)))) x := h1'.const_mul _
  have h3 : (fun y : R3 => Real.cos (2 * Real.pi * y i) / (2 * Real.pi)) =
      fun y : R3 => (2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * y i) := by
    funext y; rw [div_eq_inv_mul]
  rw [h3]
  convert h2 using 1
  ext v
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  simp <;> field_simp <;> try ring

theorem fderiv_potShear (x v : R3) : fderiv ℝ potShear x v = -(Real.sin (2 * Real.pi * x 1)) * v 1 := by
  have h := (hasFDerivAt_cosCoord 1 x).fderiv
  change fderiv ℝ (fun y : R3 => Real.cos (2 * Real.pi * y 1) / (2 * Real.pi)) x v = _
  rw [h]
  simp

theorem fderiv_potCross (x v : R3) : fderiv ℝ potCross x v =
    -(Real.sin (2 * Real.pi * x 1)) * v 1 + Real.sin (2 * Real.pi * x 0) * v 0 := by
  have hd : HasFDerivAt (fun y : R3 => Real.cos (2 * Real.pi * y 1) / (2 * Real.pi) -
      Real.cos (2 * Real.pi * y 0) / (2 * Real.pi))
      (-(Real.sin (2 * Real.pi * x 1)) • (EuclideanSpace.proj 1 : R3 →L[ℝ] ℝ) -
        -(Real.sin (2 * Real.pi * x 0)) • (EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ)) x :=
    (hasFDerivAt_cosCoord 1 x).sub (hasFDerivAt_cosCoord 0 x)
  change fderiv ℝ (fun y : R3 => Real.cos (2 * Real.pi * y 1) / (2 * Real.pi) -
    Real.cos (2 * Real.pi * y 0) / (2 * Real.pi)) x v = _
  rw [hd.fderiv]
  simp <;> ring

theorem rotField_potShear (x : R3) : rotField potShear x = shearStart x := by
  ext k
  fin_cases k <;> simp [rotField, fderiv_potShear, shearStart, coordinates, Pi.single_apply]

theorem rotField_potCross (x : R3) : rotField potCross x = crossedShearStart x := by
  ext k
  fin_cases k <;> simp [rotField, fderiv_potCross, crossedShearStart, coordinates, Pi.single_apply]

/-! ### 3. Cutting the potential off: the start agrees with the shear on the unit ball -/

theorem phi_one_of_norm_le (y : R3) (hy : ‖y‖ ≤ 1) : phi y = 1 :=
  bump.one_of_mem_closedBall (by simpa [bump] using hy)

theorem rotField_cutoff_eq {ψ : R3 → ℝ} (x : R3) (hx : ‖x‖ < 1) :
    rotField (phi * ψ) x = rotField ψ x := by
  have hev : (phi * ψ) =ᶠ[nhds x] ψ := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    simp [Pi.mul_apply, phi_one_of_norm_le y (le_of_lt hy)]
  simp only [rotField, hev.fderiv_eq]

def startShear : R3 → R3 := rotField (phi * potShear)
def startCross : R3 → R3 := rotField (phi * potCross)

theorem startShear_smooth : ContDiff ℝ ∞ startShear :=
  rotField_smooth (show ContDiff ℝ ∞ (phi * potShear) from phi_smooth.mul potShear_smooth)

theorem startCross_smooth : ContDiff ℝ ∞ startCross :=
  rotField_smooth (show ContDiff ℝ ∞ (phi * potCross) from phi_smooth.mul potCross_smooth)

theorem startShear_condition : InitialVelocityConditionDecay startShear :=
  rotField_condition (show ContDiff ℝ ∞ (phi * potShear) from phi_smooth.mul potShear_smooth)
    phi_compact.mul_right

theorem startCross_condition : InitialVelocityConditionDecay startCross :=
  rotField_condition (show ContDiff ℝ ∞ (phi * potCross) from phi_smooth.mul potCross_smooth)
    phi_compact.mul_right

theorem startShear_local (x : R3) (hx : ‖x‖ < 1) : startShear x = shearStart x := by
  rw [startShear, rotField_cutoff_eq x hx, rotField_potShear]

theorem startCross_local (x : R3) (hx : ‖x‖ < 1) : startCross x = crossedShearStart x := by
  rw [startCross, rotField_cutoff_eq x hx, rotField_potCross]

/-! ### 4. Locality of the book's differential operators -/

/-- The part of the half space over the open unit ball. -/
def Bdom : Set SpaceTime := domain ∩ {z | ‖z.1‖ < 1}

theorem Bdom_mem {w : SpaceTime} (hw : w ∈ Bdom) : Bdom ∈ nhdsWithin w domain :=
  inter_mem_nhdsWithin domain
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hw.2)

theorem derivative_congr_local {u v : Velocity} (h : EqOn u v Bdom) {w : SpaceTime}
    (hw : w ∈ Bdom) : Statement.derivative u w = Statement.derivative v w :=
  (h.eventuallyEq_of_mem (Bdom_mem hw)).fderivWithin_eq (h hw)

theorem partial_congr_local {u v : Velocity} (h : EqOn u v Bdom) (j : Fin 3) :
    EqOn (Statement.«partial» j u) (Statement.«partial» j v) Bdom := by
  intro w hw
  simp only [Statement.«partial», derivative_congr_local h hw]

theorem advection_congr_local {u v : Velocity} (h : EqOn u v Bdom) {w : SpaceTime}
    (hw : w ∈ Bdom) : advection u w = advection v w := by
  simp only [advection, derivative_congr_local h hw, h hw]

theorem laplacian_congr_local {u v : Velocity} (h : EqOn u v Bdom) {w : SpaceTime}
    (hw : w ∈ Bdom) : Statement.laplacian u w = Statement.laplacian v w := by
  unfold Statement.laplacian
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun L => L (spatialDirection j))
    (derivative_congr_local (partial_congr_local h j) hw)

theorem K_congr_local {ν : ℝ} {u v : Velocity} (h : EqOn u v Bdom) {w : SpaceTime}
    (hw : w ∈ Bdom) : K ν u w = K ν v w := by
  change advection u w - ν • Statement.laplacian u w = advection v w - ν • Statement.laplacian v w
  rw [advection_congr_local h hw, laplacian_congr_local h hw]

theorem rot_K_congr_local {ν : ℝ} {u v : Velocity} (h : EqOn u v Bdom) {w : SpaceTime}
    (hw : w ∈ Bdom) : rot (K ν u) w = rot (K ν v) w := by
  rw [rot_eq_map, rot_eq_map,
    derivative_congr_local (fun w' hw' => K_congr_local (ν := ν) h hw') hw]

theorem div_advection_congr_local {u v : Velocity} (h : EqOn u v Bdom) {w : SpaceTime}
    (hw : w ∈ Bdom) :
    Statement.divergence (advection u) w = Statement.divergence (advection v) w := by
  rw [divergence_eq_map, divergence_eq_map,
    derivative_congr_local (fun w' hw' => advection_congr_local h hw') hw]

/-! ### 5. From a Clay-style solution to the book's `SmoothSolution` (any start) -/

theorem smoothSolution_of_ns {ν : ℝ} {u0 : R3 → R3} {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothness ν u0 (fun _ _ => 0) v p) :
    SmoothSolution ν (fun _ => 0) u0 (Function.uncurry v) (Function.uncurry p) := by
  have hu : Smooth (Function.uncurry v) := h.velocity_smooth
  have hp : Smooth (Function.uncurry p) := h.pressure_smooth
  refine ⟨hu, hp, ?_, ?_, h.initial_condition⟩
  · rintro ⟨x, t⟩ ⟨_, ht⟩
    exact (JustCheckin.StatementBridge.momentum_iff ν (fun _ => 0) (Function.uncurry v)
      (Function.uncurry p) hu hp x t ht).mpr (h.navier_stokes x t ht)
  · rintro ⟨x, t⟩ ⟨_, ht⟩
    rw [JustCheckin.StatementBridge.divergence_eq (Function.uncurry v) hu x t ht]
    exact h.div_free x t ht

/-! ### 6. The obstructions for a start that is the shear (or crossed shear) on the unit ball -/

/-- The time-independent extension of a start. -/
def stat (u0 : R3 → R3) : Velocity := fun z => u0 z.1

theorem stat_smooth {u0 : R3 → R3} (h : ContDiff ℝ ∞ u0) : Smooth (stat u0) :=
  (h.comp contDiff_fst).contDiffOn

theorem stat_trace (u0 : R3 → R3) (x : R3) : stat u0 (x, 0) = u0 x := rfl

theorem curlTime_obstruction_local {ν : ℝ} (hν : 0 < ν) {u0 : R3 → R3}
    (hu0 : ContDiff ℝ ∞ u0) (hloc : ∀ x, ‖x‖ < 1 → u0 x = shearStart x)
    {u : Velocity} {p : Pressure} (hsol : SmoothSolution ν (fun _ => 0) u0 u p)
    (hdt : ∀ z ∈ domain, curlField (Statement.timePartial u) z = 0) : False := by
  have hu := hsol.1
  have hW : Smooth (stat u0) := stat_smooth hu0
  have hKtrace : ∀ x, K ν u (x, 0) = K ν (stat u0) (x, 0) :=
    spatial_trace_K hu hW (le_refl (0 : ℝ)) (fun x => hsol.2.2.2.2 x) ν
  have hr := spatial_trace_rot (smooth_K hu ν) (smooth_K hW ν) (le_refl (0 : ℝ)) hKtrace 0
  have hz : ((0 : Space), (0 : ℝ)) ∈ domain := by simp [domain]
  have hEq : EqOn (stat u0) (wave 1 0) Bdom := by
    intro z hz'
    show u0 z.1 = wave 1 0 z
    rw [hloc z.1 hz'.2]
    exact shear_eq_wave z.1 z.2
  have hB : ((0 : Space), (0 : ℝ)) ∈ Bdom := ⟨hz, by simp⟩
  have hloc2 := rot_K_congr_local (ν := ν) hEq hB
  exact shear_K_rot_nonzero hν
    (hloc2.symm.trans (hr.symm.trans (unforced_curl_K_zero hsol hdt (0, 0) hz)))

theorem stationary_curl_time {u : Velocity} (hu : Smooth u)
    (hdt : ∀ z ∈ domain, Statement.timePartial u z = 0) :
    ∀ z ∈ domain, curlField (Statement.timePartial u) z = 0 := by
  intro z hz
  have htu : Smooth (Statement.timePartial u) := smooth_D hu timeDirection
  rw [← rot_eq_curlField htu hz, rot_congr hdt hz, rot_zero]

theorem cancel_obstruction_local {ν : ℝ} (hν : 0 < ν) {u0 : R3 → R3}
    (hu0 : ContDiff ℝ ∞ u0) (hloc : ∀ x, ‖x‖ < 1 → u0 x = shearStart x)
    {u : Velocity} {p : Pressure} (hsol : SmoothSolution ν (fun _ => 0) u0 u p)
    (hcancel : ∀ z ∈ domain, Statement.timePartial u z + Statement.gradient p z = 0) : False := by
  let x : Space := EuclideanSpace.single 1 (1 / 4 : ℝ)
  have hz : (x, (0 : ℝ)) ∈ domain := by simp [domain]
  have hu := hsol.1
  have hW : Smooth (stat u0) := stat_smooth hu0
  have hKtrace : ∀ y, K ν u (y, 0) = K ν (stat u0) (y, 0) :=
    spatial_trace_K hu hW (le_refl (0 : ℝ)) (fun y => hsol.2.2.2.2 y) ν
  have he : K ν u (x, 0) = 0 := by
    have hm := hsol.2.2.1 (x, 0) hz
    have hc := hcancel (x, 0) hz
    unfold JustCheckin.Statement.residual at hm
    change Statement.derivative u (x, 0) (u (x, 0), 0) - ν • Statement.laplacian u (x, 0) = 0
    calc
      _ = (Statement.timePartial u (x, 0) + Statement.derivative u (x, 0) (u (x, 0), 0) -
          ν • Statement.laplacian u (x, 0) + Statement.gradient p (x, 0) - 0) -
          (Statement.timePartial u (x, 0) + Statement.gradient p (x, 0)) := by abel
      _ = 0 := by rw [hm, hc, sub_zero]
  have hEq : EqOn (stat u0) (wave 1 0) Bdom := by
    intro z hz'
    show u0 z.1 = wave 1 0 z
    rw [hloc z.1 hz'.2]
    exact shear_eq_wave z.1 z.2
  have hnorm : ‖x‖ < 1 := by
    simp [x, PiLp.norm_single] <;> norm_num
  have hB : (x, (0 : ℝ)) ∈ Bdom := ⟨hz, hnorm⟩
  rw [hKtrace x, K_congr_local (ν := ν) hEq hB, K_wave 1 0 (by decide) ν hz] at he
  have hs : sine 1 (x, 0) = 1 := by
    have ha : kappa * (1 / 4 : ℝ) = Real.pi / 2 := by unfold kappa; ring
    change Real.sin (kappa * (1 / 4 : ℝ)) = 1
    rw [ha, Real.sin_pi_div_two]
  have hc := congrArg (fun v : Space => v 0) he
  simp [wave, hs, Pi.single_apply] at hc
  have hk : 0 < kappa := mul_pos (by norm_num) Real.pi_pos
  rcases hc with hc | hc <;> linarith

theorem pressureFree_obstruction_local {ν : ℝ} {u0 : R3 → R3}
    (hu0 : ContDiff ℝ ∞ u0) (hloc : ∀ x, ‖x‖ < 1 → u0 x = crossedShearStart x)
    {u : Velocity} {p : Pressure} (hsol : SmoothSolution ν (fun _ => 0) u0 u p)
    (hgrad : ∀ z ∈ domain, Statement.gradient p z = 0) : False := by
  have hu := hsol.1
  have hW : Smooth (stat u0) := stat_smooth hu0
  have htrace : ∀ x, u (x, 0) = stat u0 (x, 0) := fun x => hsol.2.2.2.2 x
  have hAtrace : ∀ x, advection u (x, 0) = advection (stat u0) (x, 0) := by
    intro x
    unfold advection
    rw [htrace x, spatial_argument (stat u0 (x, 0)), map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul]
    exact congrArg (fun a => (stat u0 (x, 0) i) • a)
      (spatial_trace_D hu hW (le_refl (0 : ℝ)) htrace x i)
  have hd : Statement.divergence (advection u) (0, 0) =
      Statement.divergence (advection (stat u0)) (0, 0) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun v : Space => v i) (spatial_trace_D (smooth_advection hu)
      (smooth_advection hW) (le_refl (0 : ℝ)) hAtrace 0 i)
  have hz : ((0 : Space), (0 : ℝ)) ∈ domain := by simp [domain]
  have hEq : EqOn (stat u0) crossed Bdom := by
    intro z hz'
    show u0 z.1 = crossed z
    rw [hloc z.1 hz'.2]
    exact crossed_eq_start z.1 z.2
  have hB : ((0 : Space), (0 : ℝ)) ∈ Bdom := ⟨hz, by simp⟩
  rw [unforced_zero_pressure_div_advection hsol hgrad (0, 0) hz,
    div_advection_congr_local hEq hB, divergence_advection_crossed_origin] at hd
  have hk : 0 < kappa := mul_pos (by norm_num) Real.pi_pos
  nlinarith [sq_pos_of_pos hk]

/-! ### 7. (A), original wording, a decaying start with a degenerate identity: NOT MET -/

/-- (A) with the extra identity `dt u = 0`: NOT MET. -/
theorem A_stationary_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWith ν (fun v _ => Stationary v) := by
  intro h
  obtain ⟨v, p, hs, hst⟩ := h startShear startShear_condition
  have hb := hs.toNavierStokesExistenceAndSmoothness
  exact curlTime_obstruction_local hν startShear_smooth startShear_local (smoothSolution_of_ns hb)
    (stationary_curl_time hb.velocity_smooth (hst.toUltra hb.velocity_smooth))

/-- (A) with the extra identity `dt u + grad p = 0`: NOT MET. -/
theorem A_pressure_cancels_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWith ν PressureCancels := by
  intro h
  obtain ⟨v, p, hs, hst⟩ := h startShear startShear_condition
  have hb := hs.toNavierStokesExistenceAndSmoothness
  exact cancel_obstruction_local hν startShear_smooth startShear_local (smoothSolution_of_ns hb)
    (hst.toUltra hb.velocity_smooth hb.pressure_smooth)

/-- (A) with the extra identity `curl dt u = 0`: NOT MET. -/
theorem A_curl_time_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWith ν (fun v _ => CurlTimeZero v) := by
  intro h
  obtain ⟨v, p, hs, hst⟩ := h startShear startShear_condition
  have hb := hs.toNavierStokesExistenceAndSmoothness
  exact curlTime_obstruction_local hν startShear_smooth startShear_local (smoothSolution_of_ns hb)
    (hst.toUltra hb.velocity_smooth)

/-- (A) with the extra identity `grad p = 0`: NOT MET. -/
theorem A_pressure_free_not_met (ν : ℝ) (_hν : 0 < ν) :
    ¬ ClayAWith ν (fun _ p => PressureFree p) := by
  intro h
  obtain ⟨v, p, hs, hst⟩ := h startCross startCross_condition
  have hb := hs.toNavierStokesExistenceAndSmoothness
  exact pressureFree_obstruction_local startCross_smooth startCross_local (smoothSolution_of_ns hb)
    (hst.toUltra hb.pressure_smooth)

/-! ### 8. The same, with the identity read as a BINDING integral identity (conditional on the
written reduction, named hypotheses `ReductionPrinted` etc. of OWShear) -/

theorem A_printed_identity_not_met (hred : ReductionPrinted) (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWith ν (fun v p =>
      PrintedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  intro h
  obtain ⟨v, p, hs, hid⟩ := h startShear startShear_condition
  have hb := hs.toNavierStokesExistenceAndSmoothness
  exact cancel_obstruction_local hν startShear_smooth startShear_local (smoothSolution_of_ns hb)
    (fun z hz => hred ν startShear _ _ (smoothSolution_of_ns hb) hid z hz)

theorem A_time_corrected_identity_not_met (hred : ReductionTimeCorrected) (ν : ℝ) (_hν : 0 < ν) :
    ¬ ClayAWith ν (fun v p =>
      TimeCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  intro h
  obtain ⟨v, p, hs, hid⟩ := h startCross startCross_condition
  have hb := hs.toNavierStokesExistenceAndSmoothness
  exact pressureFree_obstruction_local startCross_smooth startCross_local (smoothSolution_of_ns hb)
    (fun z hz => hred ν startCross _ _ (smoothSolution_of_ns hb) hid z hz)

theorem A_pressure_corrected_identity_not_met (hred : ReductionPressureCorrected) (ν : ℝ)
    (hν : 0 < ν) :
    ¬ ClayAWith ν (fun v p =>
      PressureCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  intro h
  obtain ⟨v, p, hs, hid⟩ := h startShear startShear_condition
  have hb := hs.toNavierStokesExistenceAndSmoothness
  exact curlTime_obstruction_local hν startShear_smooth startShear_local (smoothSolution_of_ns hb)
    (stationary_curl_time hb.velocity_smooth
      (fun z hz => hred ν startShear _ _ (smoothSolution_of_ns hb) hid z hz))

end OriginalWording


#print axioms OriginalWording.rotField_condition
#print axioms OriginalWording.startShear_condition
#print axioms OriginalWording.startCross_condition
#print axioms OriginalWording.A_stationary_not_met
#print axioms OriginalWording.A_pressure_cancels_not_met
#print axioms OriginalWording.A_curl_time_not_met
#print axioms OriginalWording.A_pressure_free_not_met
#print axioms OriginalWording.A_printed_identity_not_met
#print axioms OriginalWording.A_time_corrected_identity_not_met
#print axioms OriginalWording.A_pressure_corrected_identity_not_met
