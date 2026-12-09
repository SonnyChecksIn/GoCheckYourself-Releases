import StatementBridge
import NSLemmas.UnprovedTargets
import NavierStokes.PeriodicUniqueness

/- GCY. Result 31, form (4): the corrected identity on one cell. For a smooth
solution whose velocity and pressure repeat under the unit shifts, and a smooth
test that repeats in space and is supported in a time interval [a, b] with
a > 0, the identity -A - B = L + F + P holds with every integral taken over
the unit cell times (0, ∞). Proof: at each time the spatial terms integrate by
parts on the cell with no boundary term (periodic integration of the copied
OpenAI-based tree), and the time term is the derivative of the cell pairing
⟨u, θ⟩, whose integral over [a/2, b + 1] is zero. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace BigOperators
namespace NSLemmas.ReductionOneCell
open JustCheckin JustCheckin.Statement NSLemmas.Targets
open NavierStokes.PeriodicIntegration renaming cubeIntegral → cI, spatialPartial → sP,
  UnitPeriods → UP

/-- Tests on one cell: smooth, repeating in space, supported in a time interval [a, b], a > 0. -/
def OneCellTest (θ : Velocity) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∀ (x : Space) (t : ℝ) (j : Fin 3), θ (x + EuclideanSpace.single j 1, t) = θ (x, t)) ∧
    ∃ a b : ℝ, 0 < a ∧ ∀ z : SpaceTime, (z.2 ≤ a ∨ b ≤ z.2) → θ z = 0

/-- Integral over the unit cell times (0, ∞). -/
def cellTime (g : SpaceTime → ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), cI (fun x => g (x, t))

def Acell (u θ : Velocity) : ℝ := cellTime (fun z => ⟪u z, timePartial θ z⟫_ℝ)
def Bcell (u θ : Velocity) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, cellTime (fun z => u z i * u z j * «partial» j θ z i)
def Lcell (ν : ℝ) (u θ : Velocity) : ℝ := ν * cellTime (fun z => ⟪u z, laplacian θ z⟫_ℝ)
def Fcell (f θ : Velocity) : ℝ := cellTime (fun z => ⟪f z, θ z⟫_ℝ)
def Pcell (p : Pressure) (θ : Velocity) : ℝ := cellTime (fun z => p z * divergence θ z)

/-! ### Local and slice facts for the book's operators -/

theorem unique_domain : UniqueDiffOn ℝ domain := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem derivative_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime → E} {U : Set SpaceTime} (hU : IsOpen U) (h : EqOn F G U) :
    EqOn (derivative F) (derivative G) U := by
  intro q hq
  have he : F =ᶠ[𝓝 q] G := Filter.eventuallyEq_of_mem (hU.mem_nhds hq) h
  exact (he.filter_mono nhdsWithin_le_nhds).fderivWithin_eq (h hq)

theorem derivative_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} {U : Set SpaceTime} (hU : IsOpen U) (h : EqOn F (fun _ => 0) U) :
    ∀ q ∈ U, derivative F q = 0 := fun q hq => by
  rw [derivative_local hU h hq]
  exact fderivWithin_const_apply _

theorem partial_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} {U : Set SpaceTime} (hU : IsOpen U) (h : EqOn F (fun _ => 0) U)
    (j : Fin 3) : EqOn («partial» j F) (fun _ => 0) U := fun q hq => by
  simp only [«partial», derivative_zero hU h q hq]
  rfl

theorem smooth_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) (j : Fin 3) : Smooth («partial» j F) :=
  (hF.fderivWithin unique_domain (by simp)).clm_apply contDiffOn_const

theorem smooth_timePartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) : Smooth (timePartial F) :=
  (hF.fderivWithin unique_domain (by simp)).clm_apply contDiffOn_const

theorem smooth_laplacian {F : Velocity} (hF : Smooth F) : Smooth (laplacian F) :=
  ContDiffOn.sum fun j _ => smooth_partial (smooth_partial hF j) j

theorem smooth_divergence {F : Velocity} (hF : Smooth F) : Smooth (divergence F) :=
  ContDiffOn.sum fun j _ =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn (smooth_partial hF j)

theorem slice_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun y => F (y, t)) :=
  hF.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)

theorem partial_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) (x : Space) :
    «partial» j F (x, t) = sP j (fun y => F (y, t)) x :=
  (StatementBridge.spatial_slice F hF x (EuclideanSpace.single j 1) t ht).symm

theorem partial_slice_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
    (fun y => «partial» j F (y, t)) = sP j (fun y => F (y, t)) :=
  funext (partial_slice hF ht j)

theorem laplacian_slice {F : Velocity} (hF : Smooth F) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    laplacian F (x, t) = ∑ j : Fin 3, sP j (sP j (fun y => F (y, t))) x := by
  unfold laplacian
  apply Finset.sum_congr rfl
  intro j _
  rw [partial_slice (smooth_partial hF j) ht, partial_slice_fun hF ht]

theorem divergence_slice {F : Velocity} (hF : Smooth F) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    divergence F (x, t) = ∑ i : Fin 3, sP i (fun y => F (y, t)) x i := by
  unfold divergence
  apply Finset.sum_congr rfl
  intro i _
  rw [partial_slice hF ht]

theorem hasDerivAt_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {t : ℝ} (ht : 0 < t) (x : Space) :
    HasDerivAt (fun s => F (x, s)) (timePartial F (x, t)) t := by
  have hz : (x, t) ∈ domain := ⟨mem_univ _, ht.le⟩
  have h1 := ((hF _ hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun s : ℝ => (x, s))
      ((0 : ℝ →L[ℝ] Space).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  have h3 := (h1.comp t (h2.hasFDerivWithinAt (s := Ioi 0))
    (fun s hs => (⟨mem_univ _, le_of_lt hs⟩ : (x, s) ∈ domain))).hasFDerivAt (Ioi_mem_nhds ht)
  exact h3.hasDerivAt

/-! ### Slice integrations by parts on the cell -/

theorem inner_fderiv_expand {w ϑ : Space → Space} (x : Space) :
    ⟪w x, fderiv ℝ ϑ x (w x)⟫_ℝ =
      ∑ i : Fin 3, ∑ j : Fin 3, w x i * w x j * sP j ϑ x i := by
  conv_lhs => rw [← NavierStokes.PeriodicUniqueness.sum_coordinates (w x)]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum, sP]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [NavierStokes.PeriodicUniqueness.sum_coordinates]
  ring

theorem cell_transport {w ϑ : Space → Space} (hw : ContDiff ℝ ∞ w) (hϑ : ContDiff ℝ ∞ ϑ)
    (hpw : UP w) (hpϑ : UP ϑ) (hdiv : ∀ x, ∑ i : Fin 3, sP i w x i = 0) :
    cI (fun x => ⟪fderiv ℝ w x (w x), ϑ x⟫_ℝ) =
      -∑ i : Fin 3, ∑ j : Fin 3, cI (fun x => w x i * w x j * sP j ϑ x i) := by
  have hpi : UP (fun x => ⟪w x, ϑ x⟫_ℝ) := fun x i => by
    change ⟪w (x + _), ϑ (x + _)⟫_ℝ = _
    rw [hpw x i, hpϑ x i]
  have h := NavierStokes.PeriodicUniqueness.cubeIntegral_fderiv_apply (hw.inner ℝ hϑ) hw hpi hpw
  simp only [hdiv, mul_zero, NavierStokes.PeriodicIntegration.cubeIntegral_zero, neg_zero] at h
  have hfun : (fun x => fderiv ℝ (fun y => ⟪w y, ϑ y⟫_ℝ) x (w x)) =
      fun x => ⟪w x, fderiv ℝ ϑ x (w x)⟫_ℝ + ⟪fderiv ℝ w x (w x), ϑ x⟫_ℝ :=
    funext fun x => NavierStokes.PeriodicUniqueness.fderiv_inner hw hϑ x (w x)
  have hc1 : Continuous (fun x => ⟪w x, fderiv ℝ ϑ x (w x)⟫_ℝ) :=
    hw.continuous.inner ((hϑ.continuous_fderiv (by simp)).clm_apply hw.continuous)
  have hc2 : Continuous (fun x => ⟪fderiv ℝ w x (w x), ϑ x⟫_ℝ) :=
    ((hw.continuous_fderiv (by simp)).clm_apply hw.continuous).inner hϑ.continuous
  rw [hfun, NavierStokes.PeriodicIntegration.cubeIntegral_add hc1 hc2] at h
  have hexp : cI (fun x => ⟪w x, fderiv ℝ ϑ x (w x)⟫_ℝ) =
      ∑ i : Fin 3, ∑ j : Fin 3, cI (fun x => w x i * w x j * sP j ϑ x i) := by
    simp_rw [inner_fderiv_expand]
    have hcij : ∀ i j : Fin 3, Continuous (fun x => w x i * w x j * sP j ϑ x i) := fun i j =>
      ((NavierStokes.PeriodicUniqueness.component_contDiff hw i).continuous.mul
        (NavierStokes.PeriodicUniqueness.component_contDiff hw j).continuous).mul
        (NavierStokes.PeriodicUniqueness.component_contDiff
          (NavierStokes.PeriodicUniqueness.spatial_partial_contDiff hϑ j) i).continuous
    rw [NavierStokes.PeriodicIntegration.cubeIntegral_sum _ _ (fun i _ =>
      continuous_finsetSum _ (fun j _ => hcij i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact NavierStokes.PeriodicIntegration.cubeIntegral_sum _ _ (fun j _ => hcij i j)
  linarith

theorem cell_laplacian {w ϑ : Space → Space} (hw : ContDiff ℝ ∞ w) (hϑ : ContDiff ℝ ∞ ϑ)
    (hpw : UP w) (hpϑ : UP ϑ) :
    cI (fun x => ⟪∑ j : Fin 3, sP j (sP j w) x, ϑ x⟫_ℝ) =
      cI (fun x => ⟪w x, ∑ j : Fin 3, sP j (sP j ϑ) x⟫_ℝ) := by
  have hsw : ∀ j, ContDiff ℝ ∞ (sP j w) := fun j =>
    NavierStokes.PeriodicUniqueness.spatial_partial_contDiff hw j
  have hsϑ : ∀ j, ContDiff ℝ ∞ (sP j ϑ) := fun j =>
    NavierStokes.PeriodicUniqueness.spatial_partial_contDiff hϑ j
  simp only [sum_inner, inner_sum]
  rw [NavierStokes.PeriodicIntegration.cubeIntegral_sum Finset.univ
      (fun j x => ⟪sP j (sP j w) x, ϑ x⟫_ℝ) (fun j _ =>
      ((NavierStokes.PeriodicUniqueness.spatial_partial_contDiff (hsw j) j).inner ℝ hϑ).continuous),
    NavierStokes.PeriodicIntegration.cubeIntegral_sum Finset.univ
      (fun j x => ⟪w x, sP j (sP j ϑ) x⟫_ℝ) (fun j _ =>
      (hw.inner ℝ (NavierStokes.PeriodicUniqueness.spatial_partial_contDiff (hsϑ j) j)).continuous)]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := NavierStokes.PeriodicUniqueness.cubeIntegral_inner_partial hϑ (hsw j) hpϑ
    (NavierStokes.PeriodicUniqueness.spatial_partial_periodic hpw j) j
  have h2 := NavierStokes.PeriodicUniqueness.cubeIntegral_inner_partial (hsϑ j) hw
    (NavierStokes.PeriodicUniqueness.spatial_partial_periodic hpϑ j) hpw j
  have e1 : cI (fun x => ⟪sP j (sP j w) x, ϑ x⟫_ℝ) = cI (fun x => ⟪ϑ x, sP j (sP j w) x⟫_ℝ) := by
    congr 1; funext x; exact real_inner_comm _ _
  have e2 : cI (fun x => ⟪sP j ϑ x, sP j w x⟫_ℝ) = cI (fun x => ⟪sP j w x, sP j ϑ x⟫_ℝ) := by
    congr 1; funext x; exact real_inner_comm _ _
  have e3 : cI (fun x => ⟪w x, sP j (sP j ϑ) x⟫_ℝ) = cI (fun x => ⟪sP j (sP j ϑ) x, w x⟫_ℝ) := by
    congr 1; funext x; exact real_inner_comm _ _
  rw [e1, e3]
  have h1' : cI (fun x => ⟪ϑ x, sP j (sP j w) x⟫_ℝ) = -cI (fun x => ⟪sP j ϑ x, sP j w x⟫_ℝ) := h1
  have h2' : cI (fun x => ⟪sP j ϑ x, sP j w x⟫_ℝ) = -cI (fun x => ⟪sP j (sP j ϑ) x, w x⟫_ℝ) := h2
  linarith

theorem inner_coordinates_symm (g : Fin 3 → ℝ) (v : Space) :
    ⟪coordinates.symm g, v⟫_ℝ = ∑ j : Fin 3, g j * v j := by
  simp [coordinates, PiLp.inner_apply, mul_comm]

theorem cell_pressure {q : Space → ℝ} {ϑ : Space → Space} (hq : ContDiff ℝ ∞ q)
    (hϑ : ContDiff ℝ ∞ ϑ) (hpq : UP q) (hpϑ : UP ϑ) :
    cI (fun x => ⟪coordinates.symm (fun j => sP j q x), ϑ x⟫_ℝ) =
      -cI (fun x => q x * ∑ i : Fin 3, sP i ϑ x i) := by
  have hfun : (fun x => ⟪coordinates.symm (fun j => sP j q x), ϑ x⟫_ℝ) =
      fun x => fderiv ℝ q x (ϑ x) := by
    funext x
    rw [inner_coordinates_symm, NavierStokes.PeriodicUniqueness.fderiv_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sP]
    ring
  rw [hfun]
  exact NavierStokes.PeriodicUniqueness.cubeIntegral_fderiv_apply hq hϑ hpq hpϑ

/-! ### The slice identity at a positive time -/

theorem slice_identity {ν : ℝ} {f : Velocity} (hf : ContinuousOn f domain) {u0 : Space → Space}
    {u : Velocity} {p : Pressure} (hs : SmoothSolution ν f u0 u p) (hpu : Periodic u)
    (hpp : Periodic p) {θ : Velocity} (hθs : ContDiff ℝ ∞ θ)
    (hθp : ∀ (x : Space) (t : ℝ) (j : Fin 3), θ (x + EuclideanSpace.single j 1, t) = θ (x, t))
    {t : ℝ} (ht : 0 < t) :
    cI (fun x => ⟪timePartial u (x, t), θ (x, t)⟫_ℝ) =
      cI (fun x => ⟪f (x, t), θ (x, t)⟫_ℝ) +
        ∑ i : Fin 3, ∑ j : Fin 3, cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i) +
        ν * cI (fun x => ⟪u (x, t), laplacian θ (x, t)⟫_ℝ) +
        cI (fun x => p (x, t) * divergence θ (x, t)) := by
  obtain ⟨hu, hp, hmom, hdivu, -⟩ := hs
  have hθ : Smooth θ := hθs.contDiffOn
  set w : Space → Space := fun y => u (y, t) with hwdef
  set ϑ : Space → Space := fun y => θ (y, t) with hϑdef
  set q : Space → ℝ := fun y => p (y, t) with hqdef
  have hw : ContDiff ℝ ∞ w := slice_smooth hu ht.le
  have hϑ : ContDiff ℝ ∞ ϑ := slice_smooth hθ ht.le
  have hq : ContDiff ℝ ∞ q := slice_smooth hp ht.le
  have hpw : UP w := fun x i => hpu (x, t) ⟨mem_univ _, ht.le⟩ i
  have hpϑ : UP ϑ := fun x i => hθp x t i
  have hpq : UP q := fun x i => hpp (x, t) ⟨mem_univ _, ht.le⟩ i
  have hdw : ∀ x, ∑ i : Fin 3, sP i w x i = 0 := fun x => by
    rw [← divergence_slice hu ht.le x]
    exact hdivu (x, t) ⟨mem_univ _, ht.le⟩
  have hcf : Continuous (fun x => f (x, t)) := by
    rw [← continuousOn_univ]
    exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ => ⟨mem_univ _, ht.le⟩)
  -- the momentum equation, rearranged for the time derivative, on the slice
  have hpt : ∀ x, ⟪timePartial u (x, t), θ (x, t)⟫_ℝ =
      ⟪f (x, t), ϑ x⟫_ℝ - ⟪fderiv ℝ w x (w x), ϑ x⟫_ℝ +
        ν * ⟪∑ j : Fin 3, sP j (sP j w) x, ϑ x⟫_ℝ -
        ⟪coordinates.symm (fun j => sP j q x), ϑ x⟫_ℝ := by
    intro x
    have hr := hmom (x, t) ⟨mem_univ _, ht.le⟩
    unfold Statement.residual at hr
    have hT : timePartial u (x, t) = f (x, t) - derivative u (x, t) (u (x, t), 0) +
        ν • laplacian u (x, t) - Statement.gradient p (x, t) := by
      rw [← sub_eq_zero, ← hr]; abel
    have hA : derivative u (x, t) (u (x, t), 0) = fderiv ℝ w x (w x) :=
      (StatementBridge.spatial_slice u hu x (u (x, t)) t ht.le).symm
    have hG : Statement.gradient p (x, t) = coordinates.symm (fun j => sP j q x) := by
      unfold Statement.gradient
      congr 1
      funext j
      exact partial_slice hp ht.le j x
    rw [hT, hA, hG, laplacian_slice hu ht.le x]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    rfl
  simp_rw [hpt]
  have c1 : Continuous (fun x => ⟪f (x, t), ϑ x⟫_ℝ) := hcf.inner hϑ.continuous
  have c2 : Continuous (fun x => ⟪fderiv ℝ w x (w x), ϑ x⟫_ℝ) :=
    ((hw.continuous_fderiv (by simp)).clm_apply hw.continuous).inner hϑ.continuous
  have c3 : Continuous (fun x => ⟪∑ j : Fin 3, sP j (sP j w) x, ϑ x⟫_ℝ) :=
    (continuous_finsetSum _ (fun j _ => (NavierStokes.PeriodicUniqueness.spatial_partial_contDiff
      (NavierStokes.PeriodicUniqueness.spatial_partial_contDiff hw j) j).continuous)).inner
      hϑ.continuous
  have c4 : Continuous (fun x => ⟪coordinates.symm (fun j => sP j q x), ϑ x⟫_ℝ) := by
    simp_rw [inner_coordinates_symm]
    exact continuous_finsetSum _ (fun j _ => (NavierStokes.PeriodicIntegration.continuous_partial
      (hq.of_le (by simp)) j).mul
      (NavierStokes.PeriodicUniqueness.component_contDiff hϑ j).continuous)
  rw [NavierStokes.PeriodicIntegration.cubeIntegral_sub
      (f := fun x => ⟪f (x, t), ϑ x⟫_ℝ - ⟪fderiv ℝ w x (w x), ϑ x⟫_ℝ +
        ν * ⟪∑ j : Fin 3, sP j (sP j w) x, ϑ x⟫_ℝ)
      (g := fun x => ⟪coordinates.symm (fun j => sP j q x), ϑ x⟫_ℝ)
      ((c1.sub c2).add (continuous_const.mul c3)) c4,
    NavierStokes.PeriodicIntegration.cubeIntegral_add
      (f := fun x => ⟪f (x, t), ϑ x⟫_ℝ - ⟪fderiv ℝ w x (w x), ϑ x⟫_ℝ)
      (g := fun x => ν * ⟪∑ j : Fin 3, sP j (sP j w) x, ϑ x⟫_ℝ)
      (c1.sub c2) (continuous_const.mul c3),
    NavierStokes.PeriodicIntegration.cubeIntegral_sub
      (f := fun x => ⟪f (x, t), ϑ x⟫_ℝ) (g := fun x => ⟪fderiv ℝ w x (w x), ϑ x⟫_ℝ) c1 c2,
    NavierStokes.PeriodicIntegration.cubeIntegral_const_mul ν
      (fun x => ⟪∑ j : Fin 3, sP j (sP j w) x, ϑ x⟫_ℝ),
    cell_transport hw hϑ hpw hpϑ hdw, cell_laplacian hw hϑ hpw hpϑ, cell_pressure hq hϑ hpq hpϑ]
  have eB : ∀ i j : Fin 3, cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i) =
      cI (fun x => w x i * w x j * sP j ϑ x i) := fun i j => by
    congr 1; funext x; rw [partial_slice hθ ht.le]
  have eL : cI (fun x => ⟪u (x, t), laplacian θ (x, t)⟫_ℝ) =
      cI (fun x => ⟪w x, ∑ j : Fin 3, sP j (sP j ϑ) x⟫_ℝ) := by
    congr 1; funext x; rw [laplacian_slice hθ ht.le]
  have eP : cI (fun x => p (x, t) * divergence θ (x, t)) =
      cI (fun x => q x * ∑ i : Fin 3, sP i ϑ x i) := by
    congr 1; funext x; rw [divergence_slice hθ ht.le]
  simp_rw [eB]
  rw [eL, eP]
  ring

/-! ### The time step -/

theorem swapOn {E : Type*} [TopologicalSpace E] {g : SpaceTime → E} (hg : ContinuousOn g domain)
    {I : Set ℝ} (hI : I ⊆ Ici 0) :
    ContinuousOn (fun z : ℝ × Space => g (z.2, z.1)) (I ×ˢ (univ : Set Space)) :=
  hg.comp (continuous_snd.prodMk continuous_fst).continuousOn
    (fun z hz => (⟨mem_univ _, hI hz.1⟩ : (z.2, z.1) ∈ domain))

theorem cont_slice {g : SpaceTime → ℝ} (hg : ContinuousOn g domain) {lo hi : ℝ} (hlo : 0 ≤ lo) :
    ContinuousOn (fun t => cI (fun x => g (x, t))) (Icc lo hi) :=
  NavierStokes.PeriodicIntegration.cubeIntegral_continuousOn_Icc
    (F := fun z : ℝ × Space => g (z.2, z.1)) (swapOn hg (fun t ht => le_trans hlo ht.1))

theorem cI_zero_of {g : Space → ℝ} (h : ∀ x, g x = 0) : cI g = 0 := by
  rw [show g = fun _ => 0 from funext h]
  exact NavierStokes.PeriodicIntegration.cubeIntegral_zero

/-- A cell integrand that vanishes outside the times (lo, hi] is integrable over (0, ∞), and
its cell-time integral is the interval integral over [lo, hi]. -/
theorem cell_window {g : SpaceTime → ℝ} (hg : ContinuousOn g domain) {lo hi : ℝ} (hlo : 0 < lo)
    (hlh : lo ≤ hi) (hz : ∀ t, 0 < t → (t ≤ lo ∨ hi < t) → ∀ x, g (x, t) = 0) :
    IntegrableOn (fun t => cI (fun x => g (x, t))) (Ioi 0) ∧
      cellTime g = ∫ t in lo..hi, cI (fun x => g (x, t)) := by
  have hint : IntegrableOn (fun t => cI (fun x => g (x, t))) (Ioc lo hi) :=
    ((cont_slice hg hlo.le).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hdiff : ∀ t ∈ Ioi (0 : ℝ) \ Ioc lo hi, cI (fun x => g (x, t)) = 0 := fun t ht => by
    have h1 : t ≤ lo ∨ hi < t := by
      by_contra hc
      push_neg at hc
      exact ht.2 ⟨hc.1, hc.2⟩
    exact cI_zero_of (hz t ht.1 h1)
  refine ⟨hint.of_forall_sdiff_eq_zero measurableSet_Ioi hdiff, ?_⟩
  unfold cellTime
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t ht => hlo.trans ht.1) hdiff, intervalIntegral.integral_of_le hlh]

/-- Integrability of the five cell terms over (0, ∞). -/
def CellIntegrable (f u : Velocity) (p : Pressure) (θ : Velocity) : Prop :=
  IntegrableOn (fun t => cI (fun x => ⟪u (x, t), timePartial θ (x, t)⟫_ℝ)) (Ioi 0) ∧
  (∀ i j : Fin 3, IntegrableOn
    (fun t => cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i)) (Ioi 0)) ∧
  IntegrableOn (fun t => cI (fun x => ⟪u (x, t), laplacian θ (x, t)⟫_ℝ)) (Ioi 0) ∧
  IntegrableOn (fun t => cI (fun x => ⟪f (x, t), θ (x, t)⟫_ℝ)) (Ioi 0) ∧
  IntegrableOn (fun t => cI (fun x => p (x, t) * divergence θ (x, t))) (Ioi 0)

/-- Result 31, form (4): the corrected identity on one cell, for solutions whose velocity
and pressure repeat under the unit shifts, against smooth tests that repeat in space and
are supported in a time interval [a, b] with a > 0. -/
theorem reduction_oneCell {ν : ℝ} {f : Velocity} (hf : ContinuousOn f domain)
    {u0 : Space → Space} {u : Velocity} {p : Pressure} (hs : SmoothSolution ν f u0 u p)
    (hpu : Periodic u) (hpp : Periodic p) (θ : Velocity) (hθ : OneCellTest θ) :
    CellIntegrable f u p θ ∧
      -Acell u θ - Bcell u θ = Lcell ν u θ + Fcell f θ + Pcell p θ := by
  obtain ⟨hθs, hθp, a, b, ha, hab⟩ := hθ
  have hu : Smooth u := hs.1
  have hp : Smooth p := hs.2.1
  have hθ' : Smooth θ := hθs.contDiffOn
  have hlo : 0 < a / 2 := half_pos ha
  have hlh : a / 2 ≤ max a b + 1 := by linarith [le_max_left a b]
  -- where the test vanishes on an open set, so do its derivatives
  let U : Set SpaceTime := {z | z.2 < a} ∪ {z | b < z.2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
  have h0 : EqOn θ (fun _ => 0) U := fun z hz =>
    hab z (hz.elim (fun h => Or.inl (le_of_lt h)) (fun h => Or.inr (le_of_lt h)))
  have hout : ∀ t, 0 < t → (t ≤ a / 2 ∨ max a b + 1 < t) → ∀ x : Space, ((x, t) : SpaceTime) ∈ U := by
    intro t _ h x
    rcases h with h | h
    · left; show t < a; linarith
    · right; show b < t; linarith [le_max_right a b]
  have hT0 : EqOn (timePartial θ) (fun _ => 0) U := fun q hq => by
    simp only [timePartial, derivative_zero hU h0 q hq]
    rfl
  have hP0 : ∀ j, EqOn («partial» j θ) (fun _ => 0) U := fun j => partial_zero hU h0 j
  have hL0 : EqOn (laplacian θ) (fun _ => 0) U := fun q hq => by
    unfold laplacian
    exact Finset.sum_eq_zero (fun j _ => partial_zero hU (partial_zero hU h0 j) j hq)
  have hD0 : EqOn (divergence θ) (fun _ => 0) U := fun q hq => by
    unfold divergence
    exact Finset.sum_eq_zero (fun j _ => by simp [hP0 j hq])
  -- continuity of the integrands
  have comp : ∀ {F : SpaceTime → Space} (i : Fin 3), Smooth F →
      ContinuousOn (fun z => F z i) domain := fun i hF =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn hF.continuousOn
  have cA : ContinuousOn (fun z => ⟪u z, timePartial θ z⟫_ℝ) domain :=
    hu.continuousOn.inner (smooth_timePartial hθ').continuousOn
  have cPt : ContinuousOn (fun z => ⟪timePartial u z, θ z⟫_ℝ) domain :=
    (smooth_timePartial hu).continuousOn.inner hθ'.continuousOn
  have cF : ContinuousOn (fun z => ⟪f z, θ z⟫_ℝ) domain := hf.inner hθ'.continuousOn
  have cL : ContinuousOn (fun z => ⟪u z, laplacian θ z⟫_ℝ) domain :=
    hu.continuousOn.inner (smooth_laplacian hθ').continuousOn
  have cP : ContinuousOn (fun z => p z * divergence θ z) domain :=
    hp.continuousOn.mul (smooth_divergence hθ').continuousOn
  have cB : ∀ i j : Fin 3, ContinuousOn (fun z => u z i * u z j * «partial» j θ z i) domain :=
    fun i j => ((comp i hu).mul (comp j hu)).mul (comp i (smooth_partial hθ' j))
  -- the five terms live on [a/2, max a b + 1]
  have wA := cell_window cA hlo hlh (fun t ht h x => by simp [hT0 (hout t ht h x)])
  have wB := fun i j : Fin 3 =>
    cell_window (cB i j) hlo hlh (fun t ht h x => by simp [hP0 j (hout t ht h x)])
  have wL := cell_window cL hlo hlh (fun t ht h x => by simp [hL0 (hout t ht h x)])
  have wF := cell_window cF hlo hlh (fun t ht h x => by simp [h0 (hout t ht h x)])
  have wP := cell_window cP hlo hlh (fun t ht h x => by simp [hD0 (hout t ht h x)])
  refine ⟨⟨wA.1, fun i j => (wB i j).1, wL.1, wF.1, wP.1⟩, ?_⟩
  have iA := (cont_slice cA hlo.le).intervalIntegrable_of_Icc (μ := volume) hlh
  have iPt := (cont_slice cPt hlo.le).intervalIntegrable_of_Icc (μ := volume) hlh
  have iF := (cont_slice cF hlo.le).intervalIntegrable_of_Icc (μ := volume) hlh
  have iL := (cont_slice cL hlo.le).intervalIntegrable_of_Icc (μ := volume) hlh
  have iP := (cont_slice cP hlo.le).intervalIntegrable_of_Icc (μ := volume) hlh
  have iB := fun i j : Fin 3 => (cont_slice (cB i j) hlo.le).intervalIntegrable_of_Icc (μ := volume) hlh
  -- the cell pairing ⟨u, θ⟩ and its time derivative
  have hpos : ∀ t ∈ uIcc (a / 2) (max a b + 1), 0 < t := fun t ht => by
    rw [uIcc_of_le hlh] at ht
    linarith [ht.1]
  have hderiv : ∀ t ∈ uIcc (a / 2) (max a b + 1),
      HasDerivAt (fun s => cI (fun x => ⟪u (x, s), θ (x, s)⟫_ℝ))
        (cI (fun x => ⟪u (x, t), timePartial θ (x, t)⟫_ℝ) +
          cI (fun x => ⟪timePartial u (x, t), θ (x, t)⟫_ℝ)) t := by
    intro t ht
    have ht0 := hpos t ht
    have h := NavierStokes.PeriodicIntegration.hasDerivAt_cubeIntegral_of_hasDerivAt
      (I := Ioi 0) (F := fun z : ℝ × Space => ⟪u (z.2, z.1), θ (z.2, z.1)⟫_ℝ)
      (G := fun z : ℝ × Space => ⟪u (z.2, z.1), timePartial θ (z.2, z.1)⟫_ℝ +
        ⟪timePartial u (z.2, z.1), θ (z.2, z.1)⟫_ℝ) isOpen_Ioi
      (swapOn (hu.continuousOn.inner hθ'.continuousOn) Ioi_subset_Ici_self)
      (swapOn (cA.add cPt) Ioi_subset_Ici_self)
      (fun s hs x => HasDerivAt.inner ℝ (hasDerivAt_time hu hs x) (hasDerivAt_time hθ' hs x))
      (show t ∈ Ioi (0 : ℝ) from ht0)
    rw [← NavierStokes.PeriodicIntegration.cubeIntegral_add
      (f := fun x => ⟪u (x, t), timePartial θ (x, t)⟫_ℝ)
      (g := fun x => ⟪timePartial u (x, t), θ (x, t)⟫_ℝ)
      ((slice_smooth hu ht0.le).continuous.inner
        (slice_smooth (smooth_timePartial hθ') ht0.le).continuous)
      ((slice_smooth (smooth_timePartial hu) ht0.le).continuous.inner
        (slice_smooth hθ' ht0.le).continuous)]
    exact h
  have hS1 : cI (fun x => ⟪u (x, max a b + 1), θ (x, max a b + 1)⟫_ℝ) = 0 :=
    cI_zero_of (fun x => by
      simp [h0 (show ((x, max a b + 1) : SpaceTime) ∈ U from
        Or.inr (show b < max a b + 1 by linarith [le_max_right a b]))])
  have hS0 : cI (fun x => ⟪u (x, a / 2), θ (x, a / 2)⟫_ℝ) = 0 :=
    cI_zero_of (fun x => by
      simp [h0 (show ((x, a / 2) : SpaceTime) ∈ U from Or.inl (show a / 2 < a by linarith))])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (iA.add iPt)
  rw [hS1, hS0, sub_zero, intervalIntegral.integral_add iA iPt] at hFTC
  -- the momentum equation at each time of the window
  have hcong : (∫ t in (a / 2)..(max a b + 1), cI (fun x => ⟪timePartial u (x, t), θ (x, t)⟫_ℝ)) =
      ∫ t in (a / 2)..(max a b + 1),
        (cI (fun x => ⟪f (x, t), θ (x, t)⟫_ℝ) +
          ∑ i : Fin 3, ∑ j : Fin 3, cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i) +
          ν * cI (fun x => ⟪u (x, t), laplacian θ (x, t)⟫_ℝ) +
          cI (fun x => p (x, t) * divergence θ (x, t))) :=
    intervalIntegral.integral_congr (fun t ht => slice_identity hf hs hpu hpp hθs hθp (hpos t ht))
  have cBi : ∀ i : Fin 3, ContinuousOn (fun t => ∑ j : Fin 3,
      cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i)) (Icc (a / 2) (max a b + 1)) :=
    fun i => continuousOn_finsetSum _ (fun j _ => cont_slice (cB i j) hlo.le)
  have cBs : ContinuousOn (fun t => ∑ i : Fin 3, ∑ j : Fin 3,
      cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i)) (Icc (a / 2) (max a b + 1)) :=
    continuousOn_finsetSum _ (fun i _ => cBi i)
  have hsplit : (∫ t in (a / 2)..(max a b + 1),
        (cI (fun x => ⟪f (x, t), θ (x, t)⟫_ℝ) +
          ∑ i : Fin 3, ∑ j : Fin 3, cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i) +
          ν * cI (fun x => ⟪u (x, t), laplacian θ (x, t)⟫_ℝ) +
          cI (fun x => p (x, t) * divergence θ (x, t)))) =
      (∫ t in (a / 2)..(max a b + 1), cI (fun x => ⟪f (x, t), θ (x, t)⟫_ℝ)) +
        ∑ i : Fin 3, ∑ j : Fin 3, (∫ t in (a / 2)..(max a b + 1),
          cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i)) +
        ν * (∫ t in (a / 2)..(max a b + 1), cI (fun x => ⟪u (x, t), laplacian θ (x, t)⟫_ℝ)) +
        ∫ t in (a / 2)..(max a b + 1), cI (fun x => p (x, t) * divergence θ (x, t)) := by
    have iBs : IntervalIntegrable (fun t => ∑ i : Fin 3, ∑ j : Fin 3,
        cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i)) volume
        (a / 2) (max a b + 1) := cBs.intervalIntegrable_of_Icc (μ := volume) hlh
    have iFB : IntervalIntegrable (fun t => cI (fun x => ⟪f (x, t), θ (x, t)⟫_ℝ) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i)) volume
        (a / 2) (max a b + 1) := iF.add iBs
    have iLn : IntervalIntegrable (fun t => ν * cI (fun x => ⟪u (x, t), laplacian θ (x, t)⟫_ℝ))
        volume (a / 2) (max a b + 1) := iL.const_mul ν
    have iFBL : IntervalIntegrable (fun t => cI (fun x => ⟪f (x, t), θ (x, t)⟫_ℝ) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i) +
        ν * cI (fun x => ⟪u (x, t), laplacian θ (x, t)⟫_ℝ)) volume
        (a / 2) (max a b + 1) := iFB.add iLn
    rw [intervalIntegral.integral_add iFBL iP, intervalIntegral.integral_add iFB iLn,
      intervalIntegral.integral_add iF iBs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ => (cBi i).intervalIntegrable_of_Icc (μ := volume) hlh)]
    congr 3
    exact Finset.sum_congr rfl (fun i _ => intervalIntegral.integral_finsetSum (fun j _ => iB i j))
  have eB : Bcell u θ = ∑ i : Fin 3, ∑ j : Fin 3, (∫ t in (a / 2)..(max a b + 1),
      cI (fun x => u (x, t) i * u (x, t) j * «partial» j θ (x, t) i)) := by
    unfold Bcell
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => (wB i j).2))
  have eA : Acell u θ = _ := wA.2
  have eL : Lcell ν u θ = ν * ∫ t in (a / 2)..(max a b + 1),
      cI (fun x => ⟪u (x, t), laplacian θ (x, t)⟫_ℝ) := by
    unfold Lcell
    rw [wL.2]
  have eF : Fcell f θ = _ := wF.2
  have eP : Pcell p θ = _ := wP.2
  rw [eA, eB, eL, eF, eP]
  linarith

end NSLemmas.ReductionOneCell

#print axioms NSLemmas.ReductionOneCell.slice_identity
#print axioms NSLemmas.ReductionOneCell.reduction_oneCell
