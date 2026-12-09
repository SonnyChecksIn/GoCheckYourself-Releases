import WRBridge
import WCPressure

/- Written-rows part (28 Oct 2026). GCY.
   The smoothness reading "C^∞ for t > 0, continuous at t = 0", stated with the book's operators: the
   equations (1), (2) hold for t > 0 only. The integrations by parts of the original-wording part use
   smoothness only on t > 0 (the test fields vanish near t = 0), so they are restated here with that
   hypothesis; continuity up to t = 0 gives the strong initial trace. Such a solution is therefore a
   solution of the trace weak class, and the weak-class theorems apply. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace
namespace WrittenRows
open NavierStokes.Comparator
open JustCheckin NSLemmas.Targets NSContinuation OriginalWording WeakClass
open CClosures (LocallySquareIntegrable HasInitialTrace)

/-- The positive-time class in the book's terms. -/
structure PositiveSolution (ν : ℝ) (f : Velocity) (u0 : Space → Space) (u : Velocity) (p : Pressure) :
    Prop where
  velocity_continuous : ContinuousOn u domain
  velocity_smooth : ContDiffOn ℝ ∞ u positiveDomain
  pressure_smooth : ContDiffOn ℝ ∞ p positiveDomain
  momentum : ∀ z ∈ positiveDomain, Statement.residual ν f u p z = 0
  incompressible : ∀ z ∈ positiveDomain, Statement.divergence u z = 0
  initial : ∀ x, u (x, 0) = u0 x

theorem SmoothSolution.toPositive {ν : ℝ} {f : Velocity} {u0 : Space → Space} {u : Velocity}
    {p : Pressure} (h : SmoothSolution ν f u0 u p) : PositiveSolution ν f u0 u p :=
  ⟨h.1.continuousOn, h.1.mono positiveDomain_subset, h.2.1.mono positiveDomain_subset,
    fun z hz => h.2.2.1 z (positiveDomain_subset hz), fun z hz => h.2.2.2.1 z (positiveDomain_subset hz),
    h.2.2.2.2⟩

/-! ### 1. The four integrations by parts with smoothness on t > 0 only -/

theorem diffAt_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : SpaceTime → E}
    (hF : ContDiffOn ℝ ∞ F positiveDomain) {z : SpaceTime} (hz : z ∈ positiveDomain) :
    DifferentiableAt ℝ F z :=
  (hF.contDiffAt (isOpen_positiveDomain.mem_nhds hz)).differentiableAt (by simp)

theorem A_eq' {u θ : Velocity} (hu' : ContDiffOn ℝ ∞ u positiveDomain) (hθ : TextTest θ) :
    A u θ = -∫ z in positiveDomain, ⟪Statement.timePartial u z, θ z⟫_ℝ := by
  unfold A
  have e1 : ∫ z in positiveDomain, ⟪u z, Statement.timePartial θ z⟫_ℝ =
      ∫ z in positiveDomain, ⟪u z, fderiv ℝ θ z timeDirection⟫_ℝ :=
    setIntegral_congr_fun isOpen_positiveDomain.measurableSet
      (fun z hz => by simp only [Statement.timePartial, derivative_eq_fderiv θ hz])
  have e2 : ∫ z in positiveDomain, ⟪Statement.timePartial u z, θ z⟫_ℝ =
      ∫ z in positiveDomain, ⟪fderiv ℝ u z timeDirection, θ z⟫_ℝ :=
    setIntegral_congr_fun isOpen_positiveDomain.measurableSet
      (fun z hz => by simp only [Statement.timePartial, derivative_eq_fderiv u hz])
  rw [e1, e2, ibp_inner timeDirection hu' hθ.1 hθ.2.1 hθ.2.2]

theorem P_eq' {p : Pressure} {θ : Velocity} (hp' : ContDiffOn ℝ ∞ p positiveDomain) (hθ : TextTest θ) :
    P p θ = -∫ z in positiveDomain, ⟪Statement.gradient p z, θ z⟫_ℝ := by
  have hterm : ∀ j : Fin 3,
      ∫ z in positiveDomain, ⟪p z • (EuclideanSpace.single j (1 : ℝ) : Space),
        fderiv ℝ θ z (spatialDirection j)⟫_ℝ =
        -∫ z in positiveDomain, fderiv ℝ p z (spatialDirection j) * θ z j := by
    intro j
    have hf : ContDiffOn ℝ ∞ (fun z => p z • (EuclideanSpace.single j (1 : ℝ) : Space))
        positiveDomain := hp'.smul contDiffOn_const
    rw [ibp_inner (spatialDirection j) hf hθ.1 hθ.2.1 hθ.2.2]
    congr 1
    refine setIntegral_congr_fun isOpen_positiveDomain.measurableSet (fun z hz => ?_)
    simp only [fderiv_smul_const (diffAt_pos hp' hz)]
    simp [ContinuousLinearMap.smulRight_apply, inner_smul_left, EuclideanSpace.inner_single_left]
  have hint : ∀ j : Fin 3, Integrable (fun z => ⟪p z • (EuclideanSpace.single j (1 : ℝ) : Space),
        fderiv ℝ θ z (spatialDirection j)⟫_ℝ) :=
    fun j => integrable_inner_test
      (hp'.continuousOn.smul continuousOn_const) (textTest_deriv hθ _)
  have e1 : ∫ z in positiveDomain, p z * Statement.divergence θ z =
      ∑ j : Fin 3, ∫ z in positiveDomain, ⟪p z • (EuclideanSpace.single j (1 : ℝ) : Space),
        fderiv ℝ θ z (spatialDirection j)⟫_ℝ := by
    rw [← integral_finsetSum _ (fun j _ => (hint j).integrableOn)]
    refine setIntegral_congr_fun isOpen_positiveDomain.measurableSet (fun z hz => ?_)
    simp only [inner_smul_single, Statement.divergence, Statement.«partial»,
      derivative_eq_fderiv θ hz, Finset.mul_sum]
  have hgrad : ∀ z ∈ positiveDomain, ⟪Statement.gradient p z, θ z⟫_ℝ =
      ∑ j : Fin 3, fderiv ℝ p z (spatialDirection j) * θ z j := by
    intro z hz
    rw [inner_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Statement.gradient, Statement.«partial», derivative_eq_fderiv p hz, coordinates]
  have hint2 : ∀ j : Fin 3, IntegrableOn (fun z => fderiv ℝ p z (spatialDirection j) * θ z j)
      positiveDomain := by
    intro j
    have : (fun z => fderiv ℝ p z (spatialDirection j) * θ z j) =
        fun z => ⟪(fderiv ℝ p z (spatialDirection j)) • (EuclideanSpace.single j (1 : ℝ) : Space),
          θ z⟫_ℝ := by
      funext z; rw [inner_smul_single]
    rw [this]
    have hdp : ContDiffOn ℝ ∞ (fderiv ℝ p) positiveDomain :=
      hp'.fderiv_of_isOpen isOpen_positiveDomain (by simp)
    have hc : ContinuousOn (fun z => (fderiv ℝ p z (spatialDirection j)) •
        (EuclideanSpace.single j (1 : ℝ) : Space)) positiveDomain :=
      (hdp.clm_apply contDiffOn_const).continuousOn.smul continuousOn_const
    exact (integrable_inner_test hc hθ).integrableOn
  unfold P
  rw [e1]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, setIntegral_congr_fun isOpen_positiveDomain.measurableSet hgrad,
    integral_finsetSum _ (fun j _ => hint2 j)]

theorem L_eq' {ν : ℝ} {u θ : Velocity} (hu' : ContDiffOn ℝ ∞ u positiveDomain) (hθ : TextTest θ) :
    L ν u θ = ν * ∫ z in positiveDomain, ⟪Statement.laplacian u z, θ z⟫_ℝ := by
  have hf2 : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z (spatialDirection j))
      positiveDomain := fun j => contDiffOn_dir hu' _
  have hkey : ∀ j : Fin 3,
      ∫ z in positiveDomain, ⟪u z, fderiv ℝ (fun w => fderiv ℝ θ w (spatialDirection j)) z
        (spatialDirection j)⟫_ℝ =
      ∫ z in positiveDomain, ⟪fderiv ℝ (fun w => fderiv ℝ u w (spatialDirection j)) z
        (spatialDirection j), θ z⟫_ℝ := by
    intro j
    have hg := textTest_deriv hθ (spatialDirection j)
    rw [ibp_inner (spatialDirection j) hu' hg.1 hg.2.1 hg.2.2,
      ibp_inner (spatialDirection j) (hf2 j) hθ.1 hθ.2.1 hθ.2.2, neg_neg]
  have hintθ : ∀ j : Fin 3, Integrable (fun z => ⟪u z, fderiv ℝ
      (fun w => fderiv ℝ θ w (spatialDirection j)) z (spatialDirection j)⟫_ℝ) :=
    fun j => integrable_inner_test hu'.continuousOn
      (textTest_deriv (textTest_deriv hθ _) _)
  have hintu : ∀ j : Fin 3, Integrable (fun z => ⟪fderiv ℝ
      (fun w => fderiv ℝ u w (spatialDirection j)) z (spatialDirection j), θ z⟫_ℝ) :=
    fun j => integrable_inner_test (contDiffOn_dir (hf2 j) _).continuousOn hθ
  unfold L
  congr 1
  have e1 : ∫ z in positiveDomain, ⟪u z, Statement.laplacian θ z⟫_ℝ =
      ∑ j : Fin 3, ∫ z in positiveDomain, ⟪u z, fderiv ℝ
        (fun w => fderiv ℝ θ w (spatialDirection j)) z (spatialDirection j)⟫_ℝ := by
    rw [← integral_finsetSum _ (fun j _ => (hintθ j).integrableOn)]
    refine setIntegral_congr_fun isOpen_positiveDomain.measurableSet (fun z hz => ?_)
    rw [laplacian_eq_fderiv θ hz, inner_sum]
  have e2 : ∫ z in positiveDomain, ⟪Statement.laplacian u z, θ z⟫_ℝ =
      ∑ j : Fin 3, ∫ z in positiveDomain, ⟪fderiv ℝ
        (fun w => fderiv ℝ u w (spatialDirection j)) z (spatialDirection j), θ z⟫_ℝ := by
    rw [← integral_finsetSum _ (fun j _ => (hintu j).integrableOn)]
    refine setIntegral_congr_fun isOpen_positiveDomain.measurableSet (fun z hz => ?_)
    rw [laplacian_eq_fderiv u hz, sum_inner]
  rw [e1, e2]
  exact Finset.sum_congr rfl (fun j _ => hkey j)

theorem comp_pos {u : Velocity} (hu' : ContDiffOn ℝ ∞ u positiveDomain) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => u z j) positiveDomain :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hu'

theorem B_eq' {u θ : Velocity} (hu' : ContDiffOn ℝ ∞ u positiveDomain)
    (hdiv : ∀ z ∈ positiveDomain, Statement.divergence u z = 0) (hθ : TextTest θ) :
    B u θ = -∫ z in positiveDomain, ⟪NSContinuation.advection u z, θ z⟫_ℝ := by
  set f : Fin 3 → SpaceTime → Space := fun j z => u z j • u z with hfdef
  have hf : ∀ j, ContDiffOn ℝ ∞ (f j) positiveDomain := fun j => (comp_pos hu' j).smul hu'
  have hterm : ∀ j : Fin 3, ∫ z in positiveDomain, ⟪f j z, fderiv ℝ θ z (spatialDirection j)⟫_ℝ =
      -∫ z in positiveDomain, ⟪fderiv ℝ (f j) z (spatialDirection j), θ z⟫_ℝ :=
    fun j => ibp_inner (spatialDirection j) (hf j) hθ.1 hθ.2.1 hθ.2.2
  have hT : ∀ i j : Fin 3, IntegrableOn
      (fun z => u z i * u z j * Statement.«partial» j θ z i) positiveDomain := by
    intro i j
    have hc : ContinuousOn (fun z => (u z i * u z j) • (EuclideanSpace.single i (1 : ℝ) : Space))
        positiveDomain :=
      (((comp_pos hu' i).continuousOn).mul ((comp_pos hu' j).continuousOn)).smul continuousOn_const
    have h1 := (integrable_inner_test hc (textTest_deriv hθ (spatialDirection j))).integrableOn
      (s := positiveDomain)
    refine h1.congr_fun (fun z hz => ?_) isOpen_positiveDomain.measurableSet
    simp [inner_smul_single, Statement.«partial», derivative_eq_fderiv θ hz]
  have eB : B u θ = ∑ j : Fin 3, ∫ z in positiveDomain,
      ⟪f j z, fderiv ℝ θ z (spatialDirection j)⟫_ℝ := by
    unfold B
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← integral_finsetSum _ (fun i _ => hT i j)]
    refine setIntegral_congr_fun isOpen_positiveDomain.measurableSet (fun z hz => ?_)
    simp only [hfdef, Statement.«partial», derivative_eq_fderiv θ hz, inner_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hadv : ∀ z ∈ positiveDomain, ∑ j : Fin 3, fderiv ℝ (f j) z (spatialDirection j) =
      NSContinuation.advection u z := by
    intro z hz
    have hd := diffAt_pos hu' hz
    have hcomp : ∀ j : Fin 3, DifferentiableAt ℝ (fun w => u w j) z := fun j =>
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt.comp z hd
    have hcd : ∀ (j : Fin 3) (v : SpaceTime), fderiv ℝ (fun w => u w j) z v = fderiv ℝ u z v j := by
      intro j v
      have h : HasFDerivAt (fun w => u w j)
          ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp (fderiv ℝ u z)) z :=
        (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp z hd.hasFDerivAt
      rw [h.fderiv]
      rfl
    have hfj : ∀ (j : Fin 3) (v : SpaceTime), fderiv ℝ (f j) z v =
        u z j • fderiv ℝ u z v + (fderiv ℝ u z v j) • u z := by
      intro j v
      simp only [hfdef]
      rw [fderiv_fun_smul (hcomp j) hd]
      simp [hcd]
    have hdz : Statement.divergence u z = ∑ j : Fin 3, fderiv ℝ u z (spatialDirection j) j := by
      simp [Statement.divergence, Statement.«partial», derivative_eq_fderiv u hz]
    have hdz0 : ∑ j : Fin 3, fderiv ℝ u z (spatialDirection j) j = 0 := by
      rw [← hdz]; exact hdiv z hz
    simp only [hfj]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hdz0, zero_smul, add_zero]
    unfold NSContinuation.advection
    rw [derivative_eq_fderiv u hz, spatial_argument (u z), map_sum]
    simp [map_smul]
  have hint : ∀ j : Fin 3, IntegrableOn
      (fun z => ⟪fderiv ℝ (f j) z (spatialDirection j), θ z⟫_ℝ) positiveDomain :=
    fun j => (integrable_inner_test (contDiffOn_dir (hf j) _).continuousOn hθ).integrableOn
  rw [eB]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  refine setIntegral_congr_fun isOpen_positiveDomain.measurableSet (fun z hz => ?_)
  rw [← hadv z hz, sum_inner]

/-! ### 2. Continuity of the four terms on t > 0 -/

theorem cont_timePartial {u : Velocity} (hu' : ContDiffOn ℝ ∞ u positiveDomain) :
    ContinuousOn (Statement.timePartial u) positiveDomain :=
  (contDiffOn_dir hu' timeDirection).continuousOn.congr
    (fun z hz => by simp only [Statement.timePartial, derivative_eq_fderiv u hz])

theorem cont_advection {u : Velocity} (hu' : ContDiffOn ℝ ∞ u positiveDomain) :
    ContinuousOn (NSContinuation.advection u) positiveDomain := by
  have hd0 : ContDiffOn ℝ ∞ (fderiv ℝ u) positiveDomain :=
    hu'.fderiv_of_isOpen isOpen_positiveDomain (by simp)
  have hd : ContinuousOn (fderiv ℝ u) positiveDomain := hd0.continuousOn
  have hpair : ContinuousOn (fun z : SpaceTime => ((u z, (0 : ℝ)) : SpaceTime)) positiveDomain :=
    hu'.continuousOn.prodMk continuousOn_const
  have h2 : ContinuousOn (fun z => fderiv ℝ u z (u z, (0 : ℝ))) positiveDomain := hd.clm_apply hpair
  refine h2.congr (fun z hz => ?_)
  simp only [NSContinuation.advection, derivative_eq_fderiv u hz]

theorem cont_laplacian {u : Velocity} (hu' : ContDiffOn ℝ ∞ u positiveDomain) :
    ContinuousOn (Statement.laplacian u) positiveDomain := by
  have h : ContinuousOn (fun z => ∑ j : Fin 3,
      fderiv ℝ (fun w => fderiv ℝ u w (spatialDirection j)) z (spatialDirection j)) positiveDomain :=
    continuousOn_finset_sum _ (fun j _ => (contDiffOn_dir (contDiffOn_dir hu' _) _).continuousOn)
  exact h.congr (fun z hz => laplacian_eq_fderiv u hz)

theorem cont_gradient {p : Pressure} (hp' : ContDiffOn ℝ ∞ p positiveDomain) :
    ContinuousOn (Statement.gradient p) positiveDomain := by
  have hdp : ContDiffOn ℝ ∞ (fderiv ℝ p) positiveDomain :=
    hp'.fderiv_of_isOpen isOpen_positiveDomain (by simp)
  have h : ContinuousOn (fun z => coordinates.symm (fun j => fderiv ℝ p z (spatialDirection j)))
      positiveDomain :=
    coordinates.symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j => (hdp.clm_apply contDiffOn_const).continuousOn)
  refine h.congr (fun z hz => ?_)
  simp only [Statement.gradient, Statement.«partial», derivative_eq_fderiv p hz]

/-! ### 3. The identity, and the passage to the trace weak class -/

theorem positive_identity {ν : ℝ} {f : Velocity} (hf : ContinuousOn f positiveDomain)
    {u0 : Space → Space} {u : Velocity} {p : Pressure} (hsol : PositiveSolution ν f u0 u p) :
    CorrectedIdentity ν f u p := by
  intro θ hθ
  have hu' := hsol.velocity_smooth
  have hp' := hsol.pressure_smooth
  have hm := isOpen_positiveDomain.measurableSet
  have i1 := (integrable_inner_test (cont_timePartial hu') hθ).integrableOn (s := positiveDomain)
  have i2 := (integrable_inner_test (cont_advection hu') hθ).integrableOn (s := positiveDomain)
  have i3 := (integrable_inner_test (cont_laplacian hu') hθ).integrableOn (s := positiveDomain)
  have i4 := (integrable_inner_test (cont_gradient hp') hθ).integrableOn (s := positiveDomain)
  have i5 := (integrable_inner_test hf hθ).integrableOn (s := positiveDomain)
  refine ⟨⟨?_, ?_, ?_, i5, ?_⟩, ?_⟩
  · refine (integrable_inner_test hu'.continuousOn (textTest_deriv hθ timeDirection)).integrableOn.congr_fun
      (fun z hz => ?_) hm
    simp only [Statement.timePartial, derivative_eq_fderiv θ hz]
  · intro i j
    have hc : ContinuousOn (fun z => (u z i * u z j) • (EuclideanSpace.single i (1 : ℝ) : Space))
        positiveDomain := ((comp_pos hu' i).continuousOn.mul (comp_pos hu' j).continuousOn).smul
          continuousOn_const
    refine (integrable_inner_test hc (textTest_deriv hθ (spatialDirection j))).integrableOn.congr_fun
      (fun z hz => ?_) hm
    simp only [inner_smul_single, Statement.«partial», derivative_eq_fderiv θ hz]
  · have hint : ∀ j : Fin 3, Integrable (fun z => ⟪u z, fderiv ℝ
        (fun w => fderiv ℝ θ w (spatialDirection j)) z (spatialDirection j)⟫_ℝ) :=
      fun j => integrable_inner_test hu'.continuousOn (textTest_deriv (textTest_deriv hθ _) _)
    refine (integrable_finsetSum Finset.univ (fun j _ => hint j)).integrableOn.congr_fun
      (fun z hz => ?_) hm
    dsimp only
    rw [laplacian_eq_fderiv θ hz, inner_sum]
  · have hint : ∀ j : Fin 3, Integrable (fun z => ⟪p z • (EuclideanSpace.single j (1 : ℝ) : Space),
        fderiv ℝ θ z (spatialDirection j)⟫_ℝ) :=
      fun j => integrable_inner_test (hp'.continuousOn.smul continuousOn_const) (textTest_deriv hθ _)
    refine (integrable_finsetSum Finset.univ (fun j _ => hint j)).integrableOn.congr_fun
      (fun z hz => ?_) hm
    dsimp only
    simp only [inner_smul_single, Statement.divergence, Statement.«partial»,
      derivative_eq_fderiv θ hz, Finset.mul_sum]
  · have h0 : ∫ z in positiveDomain, ⟪Statement.timePartial u z + NSContinuation.advection u z -
        ν • Statement.laplacian u z + (Statement.gradient p z - f z), θ z⟫_ℝ = 0 := by
      have hz : ∀ z ∈ positiveDomain, ⟪Statement.timePartial u z + NSContinuation.advection u z -
          ν • Statement.laplacian u z + (Statement.gradient p z - f z), θ z⟫_ℝ = 0 := by
        intro z hz
        have hr := hsol.momentum z hz
        unfold JustCheckin.Statement.residual at hr
        have hr' : Statement.timePartial u z + NSContinuation.advection u z -
            ν • Statement.laplacian u z + (Statement.gradient p z - f z) = 0 := by
          rw [← hr]
          simp only [NSContinuation.advection]
          abel
        rw [hr']; simp
      rw [setIntegral_congr_fun hm hz]
      simp
    have hgf : IntegrableOn (fun z => ⟪Statement.gradient p z - f z, θ z⟫_ℝ) positiveDomain := by
      simp only [inner_sub_left]
      exact i4.sub i5
    have hsplit : ∫ z in positiveDomain, ⟪Statement.gradient p z - f z, θ z⟫_ℝ =
        (∫ z in positiveDomain, ⟪Statement.gradient p z, θ z⟫_ℝ) - F f θ := by
      unfold F
      simp only [inner_sub_left]
      exact integral_sub i4 i5
    have hcomb := integral_comb4 (a := Statement.timePartial u) (b := NSContinuation.advection u)
      (c := Statement.laplacian u) (d := fun z => Statement.gradient p z - f z) (θ := θ) ν
      i1 i2 i3 hgf
    rw [h0, hsplit] at hcomb
    rw [A_eq' hu' hθ, B_eq' hu' hsol.incompressible hθ, L_eq' hu' hθ, P_eq' hp' hθ]
    linarith

theorem weakDivFree_pos {u : Velocity} (hu' : ContDiffOn ℝ ∞ u positiveDomain)
    (hdiv : ∀ z ∈ positiveDomain, Statement.divergence u z = 0) : WeakDivFree u := by
  intro Θ hΘ
  obtain ⟨hs, hc, hsupp⟩ := hΘ
  have hm := isOpen_positiveDomain.measurableSet
  set g : Fin 3 → Velocity := fun j z => Θ z • (EuclideanSpace.single j (1 : ℝ) : Space) with hgdef
  have hg : ∀ j, ContDiff ℝ ∞ (g j) := fun j => hs.smul contDiff_const
  have hgc : ∀ j, HasCompactSupport (g j) := fun j => hc.smul_right
  have hgs : ∀ j, tsupport (g j) ⊆ positiveDomain := fun j =>
    (tsupport_smul_subset_left _ _).trans hsupp
  have hgt : ∀ j, TextTest (g j) := fun j => ⟨hg j, hgc j, hgs j⟩
  have hpt : ∀ z ∈ positiveDomain, ⟪u z, Statement.gradient Θ z⟫_ℝ =
      ∑ j : Fin 3, ⟪u z, fderiv ℝ (g j) z (spatialDirection j)⟫_ℝ := by
    intro z hz
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hd : fderiv ℝ (g j) z = (fderiv ℝ Θ z).smulRight (EuclideanSpace.single j (1 : ℝ) : Space) :=
      fderiv_smul_const (hs.differentiable (by simp) z) _
    rw [hd, ContinuousLinearMap.smulRight_apply, inner_smul_right, EuclideanSpace.inner_single_right]
    have hgr : (Statement.gradient Θ z) j = fderiv ℝ Θ z (spatialDirection j) := by
      simp [Statement.gradient, Statement.«partial», derivative_eq_fderiv Θ hz, coordinates]
    rw [hgr]
    simp
    ring
  have hint : ∀ j, Integrable (fun z => ⟪u z, fderiv ℝ (g j) z (spatialDirection j)⟫_ℝ) :=
    fun j => integrable_inner_test hu'.continuousOn (textTest_deriv (hgt j) _)
  have hint2 : ∀ j, Integrable (fun z => ⟪fderiv ℝ u z (spatialDirection j), g j z⟫_ℝ) :=
    fun j => integrable_inner_test (contDiffOn_dir hu' _).continuousOn (hgt j)
  refine ⟨(integrable_finsetSum Finset.univ (fun j _ => hint j)).integrableOn.congr_fun
    (fun z hz => (hpt z hz).symm) hm, ?_⟩
  rw [setIntegral_congr_fun hm hpt, integral_finsetSum _ (fun j _ => (hint j).integrableOn)]
  have hJ : ∀ j : Fin 3, ∫ z in positiveDomain, ⟪u z, fderiv ℝ (g j) z (spatialDirection j)⟫_ℝ =
      -∫ z in positiveDomain, ⟪fderiv ℝ u z (spatialDirection j), g j z⟫_ℝ :=
    fun j => ibp_inner (spatialDirection j) hu' (hg j) (hgc j) (hgs j)
  rw [Finset.sum_congr rfl (fun j _ => hJ j), Finset.sum_neg_distrib,
    ← integral_finsetSum _ (fun j _ => (hint2 j).integrableOn), neg_eq_zero]
  have hz0 : ∀ z ∈ positiveDomain,
      ∑ j : Fin 3, ⟪fderiv ℝ u z (spatialDirection j), g j z⟫_ℝ = 0 := by
    intro z hz
    have hdz := hdiv z hz
    simp only [Statement.divergence, Statement.«partial», derivative_eq_fderiv u hz] at hdz
    simp only [hgdef, inner_smul_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [← Finset.mul_sum, hdz, mul_zero]
  rw [setIntegral_congr_fun hm hz0]
  simp

/-- A solution smooth for t > 0 and continuous up to t = 0 is a solution of the trace weak class. -/
theorem traceWeak_of_positive {ν : ℝ} {f : Velocity} (hf : ContinuousOn f positiveDomain)
    {u0 : Space → Space} {u : Velocity} {p : Pressure} (hsol : PositiveSolution ν f u0 u p) :
    TraceWeakSolution ν f u0 u p :=
  ⟨lsi_of_continuous hsol.velocity_continuous, positive_identity hf hsol,
    weakDivFree_pos hsol.velocity_smooth hsol.incompressible,
    strongTrace_of_continuous hsol.velocity_continuous hsol.initial⟩

/-! ### 4. Clay's statements for the positive-time class -/

/-- (B) and (D) for the positive-time class (book terms; flow free; start of least period one). -/
def ClayBPosMinWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ u0 : Space → Space, InitialVelocityConditionPeriodic u0 → MinimalPeriodOne u0 →
    ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun _ => 0) u0 u p ∧ X u p

def ClayDPosMinWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∃ (u0 : Space → Space) (f : Space → ℝ → Space), InitialVelocityConditionPeriodic u0 ∧
    MinimalPeriodOne u0 ∧ ForceConditionPeriodic f ∧
    ¬ ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun z => f z.1 z.2) u0 u p ∧ X u p

/-- (A) and (C) for the positive-time class with energy bounded uniformly at positive times. -/
def ClayAPosWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ u0 : Space → Space, InitialVelocityConditionDecay u0 →
    ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun _ => 0) u0 u p ∧ WeakEnergy u ∧ X u p

def ClayCPosWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∃ (u0 : Space → Space) (f : Space → ℝ → Space), InitialVelocityConditionDecay u0 ∧
    ForceConditionDecay f ∧
    ¬ ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun z => f z.1 z.2) u0 u p ∧
      WeakEnergy u ∧ X u p

theorem zero_cont : ContinuousOn (fun _ : SpaceTime => (0 : Space)) positiveDomain := continuousOn_const

theorem B_pos_degenerate_not_met_min (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ¬ ClayBPosMinWith ν X := by
  intro h
  apply B_weak_free_degenerate_not_met_min ν hν X hX
  intro u0 h0 hmin
  obtain ⟨u, p, hs, hx⟩ := h u0 h0 hmin
  exact ⟨u, p, traceWeak_of_positive zero_cont hs, hx⟩

theorem D_pos_degenerate_met_min (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ClayDPosMinWith ν X := by
  obtain ⟨u0, f, h0, hmin, hf, hno⟩ := D_weak_free_degenerate_met_min ν hν X hX
  exact ⟨u0, f, h0, hmin, hf, fun ⟨u, p, hs, hx⟩ =>
    hno ⟨u, p, traceWeak_of_positive (hf.smooth.continuousOn.mono positiveDomain_subset) hs, hx⟩⟩

theorem A_pos_degenerate_not_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ¬ ClayAPosWith ν X := by
  intro h
  apply A_weak_degenerate_not_met ν hν X hX
  intro u0 h0
  obtain ⟨u, p, hs, hE, hx⟩ := h u0 h0
  exact ⟨u, p, traceWeak_of_positive zero_cont hs, hE, hx⟩

theorem C_pos_degenerate_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ClayCPosWith ν X := by
  obtain ⟨u0, f, h0, hf, hno⟩ := C_weak_degenerate_met ν hν X hX
  exact ⟨u0, f, h0, hf, fun ⟨u, p, hs, hE, hx⟩ =>
    hno ⟨u, p, traceWeak_of_positive (hf.smooth.continuousOn.mono positiveDomain_subset) hs, hE, hx⟩⟩

/-- The pressure-on-all-of-space reading for the positive-time class: the pressure repeats at every
positive time (the weak-class translation argument). -/
theorem A_pos_periodic_pressure_not_met (ν : ℝ) :
    ¬ ClayAPosWith ν (fun _ p => WeakPressurePeriodic p) := by
  intro h
  apply A_weak_periodic_pressure_not_met ν
  intro u0 h0
  obtain ⟨u, p, hs, hE, hx⟩ := h u0 h0
  exact ⟨u, p, traceWeak_of_positive zero_cont hs, hE, hx⟩

theorem C_pos_periodic_pressure_met (ν : ℝ) : ClayCPosWith ν (fun _ p => WeakPressurePeriodic p) := by
  obtain ⟨u0, f, h0, hf, hno⟩ := C_weak_periodic_pressure_met ν
  exact ⟨u0, f, h0, hf, fun ⟨u, p, hs, hE, hx⟩ =>
    hno ⟨u, p, traceWeak_of_positive (hf.smooth.continuousOn.mono positiveDomain_subset) hs, hE, hx⟩⟩

/-- Named degenerate readings for the positive-time class (text tests and divergence-free tests). -/
theorem pos_named (ν : ℝ) (hν : 0 < ν) :
    (¬ ClayBPosMinWith ν (fun u _ => WeakStationary u)) ∧
    (¬ ClayBPosMinWith ν WeakPressureCancels) ∧
    (¬ ClayBPosMinWith ν (fun _ p => WeakPressureFree p)) ∧
    (¬ ClayBPosMinWith ν (PrintedIdentity ν (fun _ => 0))) ∧
    (¬ ClayBPosMinWith ν (NSContinuation.TimeCorrectedIdentity ν (fun _ => 0))) ∧
    (¬ ClayBPosMinWith ν (NSContinuation.PressureCorrectedIdentity ν (fun _ => 0))) ∧
    (¬ ClayBPosMinWith ν (PrintedIdentityDiv ν (fun _ => 0))) ∧
    (¬ ClayBPosMinWith ν (PressureCorrectedIdentityDiv ν (fun _ => 0))) ∧
    (¬ ClayAPosWith ν (PrintedIdentity ν (fun _ => 0))) ∧
    (¬ ClayAPosWith ν (NSContinuation.TimeCorrectedIdentity ν (fun _ => 0))) ∧
    (¬ ClayAPosWith ν (NSContinuation.PressureCorrectedIdentity ν (fun _ => 0))) ∧
    (¬ ClayAPosWith ν (PrintedIdentityDiv ν (fun _ => 0))) ∧
    (¬ ClayAPosWith ν (PressureCorrectedIdentityDiv ν (fun _ => 0))) :=
  ⟨B_pos_degenerate_not_met_min ν hν _ (deg_stationary ν),
   B_pos_degenerate_not_met_min ν hν _ (deg_pressure_cancels ν),
   B_pos_degenerate_not_met_min ν hν _ (deg_pressure_free ν),
   B_pos_degenerate_not_met_min ν hν _ (deg_printed ν),
   B_pos_degenerate_not_met_min ν hν _ (deg_time_corrected ν),
   B_pos_degenerate_not_met_min ν hν _ (deg_pressure_corrected ν),
   B_pos_degenerate_not_met_min ν hν _ (deg_printed_div ν),
   B_pos_degenerate_not_met_min ν hν _ (deg_pressure_corrected_div ν),
   A_pos_degenerate_not_met ν hν _ (deg_printed ν),
   A_pos_degenerate_not_met ν hν _ (deg_time_corrected ν),
   A_pos_degenerate_not_met ν hν _ (deg_pressure_corrected ν),
   A_pos_degenerate_not_met ν hν _ (deg_printed_div ν),
   A_pos_degenerate_not_met ν hν _ (deg_pressure_corrected_div ν)⟩

end WrittenRows

#print axioms WrittenRows.positive_identity
#print axioms WrittenRows.traceWeak_of_positive
#print axioms WrittenRows.B_pos_degenerate_not_met_min
#print axioms WrittenRows.D_pos_degenerate_met_min
#print axioms WrittenRows.A_pos_degenerate_not_met
#print axioms WrittenRows.C_pos_degenerate_met
#print axioms WrittenRows.A_pos_periodic_pressure_not_met
#print axioms WrittenRows.C_pos_periodic_pressure_met
#print axioms WrittenRows.pos_named
