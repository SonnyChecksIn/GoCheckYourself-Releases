import OWShear
import OWA2
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/- Original-wording part (28 Oct 2026). GCY.
   The book's "extra-identity reduction" in Lean (smooth case): for a smooth solution of the
   Navier-Stokes equations, the integral identities tested against all text test fields hold
   exactly when the pointwise conditions do.  Only the direction needed to make (A), (B) NOT MET
   is proved: binding printed (12), binding with only the time sign corrected, binding with only
   the pressure sign corrected, each gives the pointwise degenerate identity. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
namespace OriginalWording
open JustCheckin NSLemmas.Targets NSContinuation

theorem isOpen_positiveDomain : IsOpen positiveDomain := isOpen_univ.prod isOpen_Ioi

theorem positiveDomain_subset : positiveDomain ⊆ domain := fun z hz => ⟨hz.1, Set.mem_Ici.mpr (le_of_lt hz.2)⟩

theorem domain_mem_nhds {z : SpaceTime} (hz : z ∈ positiveDomain) : domain ∈ nhds z :=
  Filter.mem_of_superset (isOpen_positiveDomain.mem_nhds hz) positiveDomain_subset

/-- On the open set `t > 0` the book's derivative within the half space is the ordinary one. -/
theorem derivative_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) {z : SpaceTime} (hz : z ∈ positiveDomain) :
    Statement.derivative F z = fderiv ℝ F z :=
  fderivWithin_of_mem_nhds (domain_mem_nhds hz)

theorem laplacian_eq_fderiv (F : Velocity) {z : SpaceTime} (hz : z ∈ positiveDomain) :
    Statement.laplacian F z =
      ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ F w (spatialDirection j)) z (spatialDirection j) := by
  unfold Statement.laplacian
  apply Finset.sum_congr rfl
  intro j _
  change Statement.derivative (Statement.«partial» j F) z (spatialDirection j) = _
  rw [derivative_eq_fderiv _ hz]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_positiveDomain.mem_nhds hz] with w hw
  change Statement.derivative F w (spatialDirection j) = _
  rw [derivative_eq_fderiv _ hw]

theorem integrable_of_compact {F : SpaceTime → ℝ} {K : Set SpaceTime} (hK : IsCompact K)
    (hF : ContinuousOn F K) (hz : ∀ z ∉ K, F z = 0) : Integrable F := by
  have h1 : IntegrableOn F K := hF.integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp h1
  intro z hz'
  by_contra h
  exact hz' (hz z h)

/-- Integration by parts against a text test field, for fields smooth on `t > 0`. -/
theorem ibp_inner {f g : SpaceTime → Space} (d : SpaceTime)
    (hf : ContDiffOn ℝ ∞ f positiveDomain) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ positiveDomain) :
    ∫ z in positiveDomain, ⟪f z, fderiv ℝ g z d⟫_ℝ =
      -∫ z in positiveDomain, ⟪fderiv ℝ f z d, g z⟫_ℝ := by
  have hK : IsCompact (tsupport g) := hgc
  have hfd : ∀ z ∈ tsupport g, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (isOpen_positiveDomain.mem_nhds (hgs hz))).differentiableAt (by simp)
  have hgd : ∀ z ∈ tsupport f, DifferentiableAt ℝ g z := fun z _ =>
    hg.differentiable (by simp) z
  have hfc : ContinuousOn f (tsupport g) := hf.continuousOn.mono hgs
  have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) positiveDomain :=
    hf.fderiv_of_isOpen isOpen_positiveDomain (by simp)
  have hfdc : ContinuousOn (fun z => fderiv ℝ f z d) (tsupport g) :=
    ((hf'.continuousOn.mono hgs).clm_apply continuousOn_const)
  have hgc' : Continuous g := hg.continuous
  have hgdc : Continuous (fun z => fderiv ℝ g z d) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hvan1 : ∀ z ∉ tsupport g, fderiv ℝ g z d = 0 := by
    intro z hz
    have : fderiv ℝ g z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hz (tsupport_fderiv_subset ℝ h))
    simp [this]
  have hvan2 : ∀ z ∉ tsupport g, g z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := positiveDomain)
        (f := fun z => ⟪f z, fderiv ℝ g z d⟫_ℝ)
        (fun z hz => by rw [hvan1 z (fun h => hz (hgs h))]; simp),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := positiveDomain)
        (f := fun z => ⟪fderiv ℝ f z d, g z⟫_ℝ)
        (fun z hz => by rw [hvan2 z (fun h => hz (hgs h))]; simp)]
  have h1 : Integrable (fun z => ⟪fderiv ℝ f z d, g z⟫_ℝ) :=
    integrable_of_compact hK (hfdc.inner hgc'.continuousOn)
      (fun z hz => by rw [hvan2 z hz]; simp)
  have h2 : Integrable (fun z => ⟪f z, fderiv ℝ g z d⟫_ℝ) :=
    integrable_of_compact hK (hfc.inner hgdc.continuousOn)
      (fun z hz => by rw [hvan1 z hz]; simp)
  have h3 : Integrable (fun z => ⟪f z, g z⟫_ℝ) :=
    integrable_of_compact hK (hfc.inner hgc'.continuousOn)
      (fun z hz => by rw [hvan2 z hz]; simp)
  haveI : (volume : Measure SpaceTime).IsAddHaarMeasure := by
    show ((volume : Measure Space).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (B := innerSL ℝ) (f := f) (g := g) (v := d) h1 h2 h3 hfd hgd
  simp only [innerSL_apply_apply (𝕜 := ℝ)] at this
  exact this

/-! ### Test fields and integrability -/

theorem textTest_deriv {θ : Velocity} (hθ : TextTest θ) (d : SpaceTime) :
    TextTest (fun z => fderiv ℝ θ z d) := by
  obtain ⟨hs, hc, hp⟩ := hθ
  exact ⟨(hs.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const,
    hc.fderiv_apply (𝕜 := ℝ) d, (tsupport_fderiv_apply_subset ℝ d).trans hp⟩

theorem integrable_inner_test {f θ : SpaceTime → Space} (hf : ContinuousOn f positiveDomain)
    (hθ : TextTest θ) : Integrable (fun z => ⟪f z, θ z⟫_ℝ) :=
  integrable_of_compact hθ.2.1 ((hf.mono hθ.2.2).inner hθ.1.continuous.continuousOn)
    (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz]; simp)

theorem inner_smul_single (c : ℝ) (j : Fin 3) (v : Space) :
    ⟪c • (EuclideanSpace.single j (1 : ℝ) : Space), v⟫_ℝ = c * v j := by
  simp [inner_smul_left, EuclideanSpace.inner_single_left]

theorem inner_eq_sum (a v : Space) : ⟪a, v⟫_ℝ = ∑ j : Fin 3, a j * v j := by
  simp [PiLp.inner_apply, mul_comm]

theorem differentiableAt_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {z : SpaceTime} (hz : z ∈ positiveDomain) :
    DifferentiableAt ℝ F z :=
  ((hF.mono positiveDomain_subset).contDiffAt (isOpen_positiveDomain.mem_nhds hz)).differentiableAt
    (by simp)

/-! ### The four integrals, integrated by parts -/

theorem A_eq {u θ : Velocity} (hu : Smooth u) (hθ : TextTest θ) :
    A u θ = -∫ z in positiveDomain, ⟪Statement.timePartial u z, θ z⟫_ℝ := by
  have hu' : ContDiffOn ℝ ∞ u positiveDomain := hu.mono positiveDomain_subset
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

theorem P_eq {p : Pressure} {θ : Velocity} (hp : Smooth p) (hθ : TextTest θ) :
    P p θ = -∫ z in positiveDomain, ⟪Statement.gradient p z, θ z⟫_ℝ := by
  have hp' : ContDiffOn ℝ ∞ p positiveDomain := hp.mono positiveDomain_subset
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
    simp only [fderiv_smul_const (differentiableAt_of_smooth hp hz)]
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

theorem contDiffOn_dir {u : Velocity} (hu : ContDiffOn ℝ ∞ u positiveDomain) (d : SpaceTime) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z d) positiveDomain :=
  (hu.fderiv_of_isOpen isOpen_positiveDomain (by simp)).clm_apply contDiffOn_const

theorem L_eq {ν : ℝ} {u θ : Velocity} (hu : Smooth u) (hθ : TextTest θ) :
    L ν u θ = ν * ∫ z in positiveDomain, ⟪Statement.laplacian u z, θ z⟫_ℝ := by
  have hu' : ContDiffOn ℝ ∞ u positiveDomain := hu.mono positiveDomain_subset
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

theorem B_eq {u θ : Velocity} (hu : Smooth u) (hdiv : ∀ z ∈ domain, Statement.divergence u z = 0)
    (hθ : TextTest θ) :
    B u θ = -∫ z in positiveDomain, ⟪NSContinuation.advection u z, θ z⟫_ℝ := by
  have hu' : ContDiffOn ℝ ∞ u positiveDomain := hu.mono positiveDomain_subset
  set f : Fin 3 → SpaceTime → Space := fun j z => u z j • u z with hfdef
  have hf : ∀ j, ContDiffOn ℝ ∞ (f j) positiveDomain := fun j =>
    ((smooth_component hu j).mono positiveDomain_subset).smul hu'
  have hterm : ∀ j : Fin 3, ∫ z in positiveDomain, ⟪f j z, fderiv ℝ θ z (spatialDirection j)⟫_ℝ =
      -∫ z in positiveDomain, ⟪fderiv ℝ (f j) z (spatialDirection j), θ z⟫_ℝ :=
    fun j => ibp_inner (spatialDirection j) (hf j) hθ.1 hθ.2.1 hθ.2.2
  have hT : ∀ i j : Fin 3, IntegrableOn
      (fun z => u z i * u z j * Statement.«partial» j θ z i) positiveDomain := by
    intro i j
    have hc : ContinuousOn (fun z => (u z i * u z j) • (EuclideanSpace.single i (1 : ℝ) : Space))
        positiveDomain :=
      ((((smooth_component hu i).mono positiveDomain_subset).continuousOn).mul
        (((smooth_component hu j).mono positiveDomain_subset).continuousOn)).smul continuousOn_const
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
    have hd := differentiableAt_of_smooth hu hz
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
      rw [← hdz]; exact hdiv z (positiveDomain_subset hz)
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

/-! ### The fundamental lemma for text test fields -/

theorem eq_zero_of_integral_test {w : SpaceTime → Space} (hw : ContinuousOn w positiveDomain)
    (h : ∀ θ : Velocity, TextTest θ → ∫ z in positiveDomain, ⟪w z, θ z⟫_ℝ = 0) :
    ∀ z ∈ positiveDomain, w z = 0 := by
  haveI : (volume : Measure SpaceTime).IsAddHaarMeasure := by
    show ((volume : Measure Space).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  intro z hz
  ext i
  have hwi : ContinuousOn (fun y => w y i) positiveDomain :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn hw
  have hae : ∀ᵐ y ∂(volume : Measure SpaceTime), y ∈ positiveDomain → w y i = 0 := by
    apply isOpen_positiveDomain.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact hwi.locallyIntegrableOn isOpen_positiveDomain.measurableSet
    · intro g hg hgc hgs
      have hsub : tsupport (fun y => g y • (EuclideanSpace.single i (1 : ℝ) : Space)) ⊆
          tsupport g :=
        closure_minimal (fun y hy => subset_closure (fun hg0 => hy (by simp [hg0])))
          (isClosed_tsupport g)
      have hθ : TextTest (fun y => g y • (EuclideanSpace.single i (1 : ℝ) : Space)) :=
        ⟨hg.smul contDiff_const,
          HasCompactSupport.intro hgc.isCompact
            (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]),
          hsub.trans hgs⟩
      have h1 := h _ hθ
      have h2 : ∫ y in positiveDomain, ⟪w y, g y • (EuclideanSpace.single i (1 : ℝ) : Space)⟫_ℝ =
          ∫ y, g y • w y i := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · congr 1
          funext y
          simp [inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
        · intro y hy
          rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hgs h'))]
          simp
      rw [← h2]
      exact h1
  have heq : EqOn (fun y => w y i) (fun _ => (0 : ℝ)) positiveDomain :=
    Measure.eqOn_open_of_ae_eq (μ := (volume : Measure SpaceTime))
      (by
        rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_positiveDomain.measurableSet]
        exact hae)
      isOpen_positiveDomain hwi continuousOn_const
  simpa using heq hz

/-! ### The Navier-Stokes equation, integrated against a test field -/

theorem integral_comb4 {a b c d : SpaceTime → Space} {θ : Velocity} (ν : ℝ)
    (ha : IntegrableOn (fun z => ⟪a z, θ z⟫_ℝ) positiveDomain)
    (hb : IntegrableOn (fun z => ⟪b z, θ z⟫_ℝ) positiveDomain)
    (hc : IntegrableOn (fun z => ⟪c z, θ z⟫_ℝ) positiveDomain)
    (hd : IntegrableOn (fun z => ⟪d z, θ z⟫_ℝ) positiveDomain) :
    ∫ z in positiveDomain, ⟪a z + b z - ν • c z + d z, θ z⟫_ℝ =
      (∫ z in positiveDomain, ⟪a z, θ z⟫_ℝ) + (∫ z in positiveDomain, ⟪b z, θ z⟫_ℝ) -
        ν * (∫ z in positiveDomain, ⟪c z, θ z⟫_ℝ) + (∫ z in positiveDomain, ⟪d z, θ z⟫_ℝ) := by
  simp only [inner_add_left, inner_sub_left, inner_smul_left]
  simp only [conj_trivial]
  have h1 : IntegrableOn (fun z => ⟪a z, θ z⟫_ℝ + ⟪b z, θ z⟫_ℝ) positiveDomain := ha.add hb
  have h3 : IntegrableOn (fun z => ν * ⟪c z, θ z⟫_ℝ) positiveDomain := hc.const_mul ν
  have h2 : IntegrableOn (fun z => ⟪a z, θ z⟫_ℝ + ⟪b z, θ z⟫_ℝ - ν * ⟪c z, θ z⟫_ℝ)
      positiveDomain := h1.sub h3
  rw [integral_add h2 hd, integral_sub h1 h3, integral_add ha hb, integral_const_mul]

structure FourIntegrals (ν : ℝ) (f u : Velocity) (p : Pressure) (θ : Velocity) : Prop where
  a_eq : A u θ = -∫ z in positiveDomain, ⟪Statement.timePartial u z, θ z⟫_ℝ
  b_eq : B u θ = -∫ z in positiveDomain, ⟪NSContinuation.advection u z, θ z⟫_ℝ
  l_eq : L ν u θ = ν * ∫ z in positiveDomain, ⟪Statement.laplacian u z, θ z⟫_ℝ
  p_eq : P p θ = -∫ z in positiveDomain, ⟪Statement.gradient p z, θ z⟫_ℝ
  ns : (∫ z in positiveDomain, ⟪Statement.timePartial u z, θ z⟫_ℝ) +
      (∫ z in positiveDomain, ⟪NSContinuation.advection u z, θ z⟫_ℝ) -
      ν * (∫ z in positiveDomain, ⟪Statement.laplacian u z, θ z⟫_ℝ) +
      (∫ z in positiveDomain, ⟪Statement.gradient p z, θ z⟫_ℝ) - F f θ = 0

theorem fourIntegrals {ν : ℝ} {f : Velocity} {u0 : Space → Space} {u : Velocity} {p : Pressure}
    (hf : Smooth f) (hsol : SmoothSolution ν f u0 u p) {θ : Velocity} (hθ : TextTest θ) :
    FourIntegrals ν f u p θ := by
  obtain ⟨hu, hp, hmom, hdiv, hinit⟩ := hsol
  have ht : Smooth (Statement.timePartial u) := smooth_D hu timeDirection
  have hc1 := (ht.continuousOn.mono positiveDomain_subset)
  have hc2 := ((smooth_advection hu).continuousOn.mono positiveDomain_subset)
  have hc3 := ((smooth_laplacian hu).continuousOn.mono positiveDomain_subset)
  have hc4 := ((smooth_gradient hp).continuousOn.mono positiveDomain_subset)
  have hc5 := (hf.continuousOn.mono positiveDomain_subset)
  refine ⟨A_eq hu hθ, B_eq hu hdiv hθ, L_eq hu hθ, P_eq hp hθ, ?_⟩
  have i1 := (integrable_inner_test hc1 hθ).integrableOn (s := positiveDomain)
  have i2 := (integrable_inner_test hc2 hθ).integrableOn (s := positiveDomain)
  have i3 := (integrable_inner_test hc3 hθ).integrableOn (s := positiveDomain)
  have i4 := (integrable_inner_test hc4 hθ).integrableOn (s := positiveDomain)
  have i5 := (integrable_inner_test hc5 hθ).integrableOn (s := positiveDomain)
  have h0 : ∫ z in positiveDomain, ⟪Statement.timePartial u z + NSContinuation.advection u z -
      ν • Statement.laplacian u z + (Statement.gradient p z - f z), θ z⟫_ℝ = 0 := by
    have hz : ∀ z ∈ positiveDomain, ⟪Statement.timePartial u z + NSContinuation.advection u z -
        ν • Statement.laplacian u z + (Statement.gradient p z - f z), θ z⟫_ℝ = 0 := by
      intro z hz
      have hr := hmom z (positiveDomain_subset hz)
      unfold JustCheckin.Statement.residual at hr
      have hr' : Statement.timePartial u z + NSContinuation.advection u z -
          ν • Statement.laplacian u z + (Statement.gradient p z - f z) = 0 := by
        rw [← hr]
        simp only [NSContinuation.advection]
        abel
      rw [hr']; simp
    rw [setIntegral_congr_fun isOpen_positiveDomain.measurableSet hz]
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
  linarith

/-! ### Closing under continuity up to `t = 0` -/

theorem eq_zero_on_domain {w : SpaceTime → Space} (hw : Smooth w)
    (h : ∀ z ∈ positiveDomain, w z = 0) : ∀ z ∈ domain, w z = 0 := by
  intro z hz
  have hcl : domain ⊆ closure positiveDomain := by
    rw [positiveDomain, closure_prod_eq, closure_univ, closure_Ioi]
    exact fun y hy => hy
  have heq : EqOn w (fun _ => (0 : Space)) positiveDomain := fun y hy => h y hy
  exact heq.of_subset_closure hw.continuousOn continuousOn_const positiveDomain_subset hcl hz

/-! ### The extra-identity reduction, for any smooth force -/

theorem reduction_printed_force {ν : ℝ} {f : Velocity} (hf : Smooth f) {u0 : Space → Space}
    {u : Velocity} {p : Pressure} (hsol : SmoothSolution ν f u0 u p)
    (hid : PrintedIdentity ν f u p) :
    ∀ z ∈ domain, Statement.timePartial u z + Statement.gradient p z = 0 := by
  have hu := hsol.1
  have hp := hsol.2.1
  have hw : Smooth (fun z => Statement.timePartial u z + Statement.gradient p z) :=
    (smooth_D hu timeDirection).add (smooth_gradient hp)
  apply eq_zero_on_domain hw
  apply eq_zero_of_integral_test (hw.continuousOn.mono positiveDomain_subset)
  intro θ hθ
  have hF := fourIntegrals hf hsol hθ
  have hi := (hid θ hθ).2
  rw [hF.a_eq, hF.b_eq, hF.l_eq, hF.p_eq] at hi
  have hlin : ∫ z in positiveDomain, ⟪Statement.timePartial u z + Statement.gradient p z, θ z⟫_ℝ =
      (∫ z in positiveDomain, ⟪Statement.timePartial u z, θ z⟫_ℝ) +
        (∫ z in positiveDomain, ⟪Statement.gradient p z, θ z⟫_ℝ) := by
    simp only [inner_add_left]
    exact integral_add
      (integrable_inner_test ((smooth_D hu timeDirection).continuousOn.mono positiveDomain_subset)
        hθ).integrableOn
      (integrable_inner_test ((smooth_gradient hp).continuousOn.mono positiveDomain_subset)
        hθ).integrableOn
  rw [hlin]
  have hns := hF.ns
  linarith

theorem reduction_time_corrected_force {ν : ℝ} {f : Velocity} (hf : Smooth f)
    {u0 : Space → Space} {u : Velocity} {p : Pressure} (hsol : SmoothSolution ν f u0 u p)
    (hid : TimeCorrectedIdentity ν f u p) :
    ∀ z ∈ domain, Statement.gradient p z = 0 := by
  have hp := hsol.2.1
  apply eq_zero_on_domain (smooth_gradient hp)
  apply eq_zero_of_integral_test ((smooth_gradient hp).continuousOn.mono positiveDomain_subset)
  intro θ hθ
  have hF := fourIntegrals hf hsol hθ
  have hi := (hid θ hθ).2
  rw [hF.a_eq, hF.b_eq, hF.l_eq, hF.p_eq] at hi
  have hns := hF.ns
  linarith

theorem reduction_pressure_corrected_force {ν : ℝ} {f : Velocity} (hf : Smooth f)
    {u0 : Space → Space} {u : Velocity} {p : Pressure} (hsol : SmoothSolution ν f u0 u p)
    (hid : PressureCorrectedIdentity ν f u p) :
    ∀ z ∈ domain, Statement.timePartial u z = 0 := by
  have hu := hsol.1
  have ht : Smooth (Statement.timePartial u) := smooth_D hu timeDirection
  apply eq_zero_on_domain ht
  apply eq_zero_of_integral_test (ht.continuousOn.mono positiveDomain_subset)
  intro θ hθ
  have hF := fourIntegrals hf hsol hθ
  have hi := (hid θ hθ).2
  rw [hF.a_eq, hF.b_eq, hF.l_eq, hF.p_eq] at hi
  have hns := hF.ns
  linarith

theorem smooth_zero_force : Smooth (fun _ : SpaceTime => (0 : Space)) := contDiffOn_const

theorem reduction_printed : ReductionPrinted :=
  fun _ _ _ _ hsol hid => reduction_printed_force smooth_zero_force hsol hid

theorem reduction_time_corrected : ReductionTimeCorrected :=
  fun _ _ _ _ hsol hid => reduction_time_corrected_force smooth_zero_force hsol hid

theorem reduction_pressure_corrected : ReductionPressureCorrected :=
  fun _ _ _ _ hsol hid => reduction_pressure_corrected_force smooth_zero_force hsol hid

/-! ### The binding-identity rows, now unconditional -/

theorem B_printed_identity_not_met_lean (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWith ν (fun v p =>
      PrintedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) :=
  B_printed_identity_not_met reduction_printed ν hν

theorem B_time_corrected_identity_not_met_lean (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWith ν (fun v p =>
      TimeCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) :=
  B_time_corrected_identity_not_met reduction_time_corrected ν hν

theorem B_pressure_corrected_identity_not_met_lean (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWith ν (fun v p =>
      PressureCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) :=
  B_pressure_corrected_identity_not_met reduction_pressure_corrected ν hν

theorem A_printed_identity_not_met_lean (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWith ν (fun v p =>
      PrintedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) :=
  A_printed_identity_not_met reduction_printed ν hν

theorem A_time_corrected_identity_not_met_lean (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWith ν (fun v p =>
      TimeCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) :=
  A_time_corrected_identity_not_met reduction_time_corrected ν hν

theorem A_pressure_corrected_identity_not_met_lean (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWith ν (fun v p =>
      PressureCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) :=
  A_pressure_corrected_identity_not_met reduction_pressure_corrected ν hν

/-! ### (D), the same three binding readings: MET (witness forces) -/

theorem D_printed_identity_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWith ν (fun v p => PrintedIdentity ν (Function.uncurry (Function.curry shearForce))
      (Function.uncurry v) (Function.uncurry p)) := by
  refine ⟨fun _ => 0, Function.curry shearForce, const_start_periodic 0, shearForce_comparator, ?_⟩
  rintro ⟨v, p, hs, hid⟩
  have hsol := smoothSolution_of_clay_force hs
  exact D1_smooth ν shearForce _ _ hν shearForce_admissible.force_smooth shearForce_nonzero_curl
    hsol (Or.inr (Or.inl (reduction_printed_force shearForce_admissible.force_smooth hsol hid)))

theorem D_pressure_corrected_identity_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWith ν (fun v p => PressureCorrectedIdentity ν (Function.uncurry (Function.curry shearForce))
      (Function.uncurry v) (Function.uncurry p)) := by
  refine ⟨fun _ => 0, Function.curry shearForce, const_start_periodic 0, shearForce_comparator, ?_⟩
  rintro ⟨v, p, hs, hid⟩
  have hsol := smoothSolution_of_clay_force hs
  exact D3a_shear_stationary_exclusion hν hsol
    (reduction_pressure_corrected_force shearForce_admissible.force_smooth hsol hid)

theorem D_time_corrected_identity_met (ν : ℝ) (_hν : 0 < ν) :
    ClayDWith ν (fun v p => TimeCorrectedIdentity ν (Function.uncurry (Function.curry gradientForce))
      (Function.uncurry v) (Function.uncurry p)) := by
  refine ⟨fun _ => 0, Function.curry gradientForce, const_start_periodic 0,
    gradientForce_comparator, ?_⟩
  rintro ⟨v, p, hs, hid⟩
  have hsol := smoothSolution_of_clay_force hs
  exact D3a_gradient_exclusion hsol
    (reduction_time_corrected_force gradientForce_admissible.force_smooth hsol hid)

end OriginalWording

#print axioms OriginalWording.fourIntegrals
#print axioms OriginalWording.reduction_printed
#print axioms OriginalWording.reduction_time_corrected
#print axioms OriginalWording.reduction_pressure_corrected
#print axioms OriginalWording.B_printed_identity_not_met_lean
#print axioms OriginalWording.B_time_corrected_identity_not_met_lean
#print axioms OriginalWording.B_pressure_corrected_identity_not_met_lean
#print axioms OriginalWording.A_printed_identity_not_met_lean
#print axioms OriginalWording.A_time_corrected_identity_not_met_lean
#print axioms OriginalWording.A_pressure_corrected_identity_not_met_lean
#print axioms OriginalWording.D_printed_identity_met
#print axioms OriginalWording.D_pressure_corrected_identity_met
#print axioms OriginalWording.D_time_corrected_identity_met
