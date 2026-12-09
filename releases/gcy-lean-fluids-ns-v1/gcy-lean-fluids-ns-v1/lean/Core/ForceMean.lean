import NavierStokes.R3.CompactEnergy
import NavierStokes.CandidateFromLimits

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology
namespace ForceMean
open NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness
open NavierStokesR3.CompactEnergy

/-- Only the presingular spatial support, regularity and equation are used. -/
structure CompactFlow (ν : ℝ) (u : VelocityField) (p : PressureField)
    (f : VelocityField) (K : Set Space) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  support_compact : IsCompact K
  velocity_support : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x => u (t,x)) ⊆ K
  pressure_support : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x => p (t,x)) ⊆ K
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
    NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t,x)

def CompactFlow.of_candidate {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set Space} (h : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K) :
    CompactFlow ν u p f K :=
  ⟨h.velocity_smooth,h.pressure_smooth,h.support_compact,h.velocity_support,
    h.pressure_support,h.divergence_free,h.navier_stokes⟩

/-- Every smooth compact solenoidal field has zero total momentum. -/
theorem compact_solenoidal_mean_zero {v : Space → Space}
    (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v)
    (hdiv : ∀ x, ∑ i : Fin 3, spatialPartial i v x i = 0) (j : Fin 3) :
    (∫ x : Space, v x j) = 0 := by
  have h := integral_fderiv_apply_zero
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff hv hcv hdiv
  have he : (fun x : Space =>
      fderiv ℝ (EuclideanSpace.proj j : Space →L[ℝ] ℝ) x (v x)) =
      (fun x : Space => v x j) := by
    funext x
    rw [(EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.fderiv]
    rfl
  rw [he] at h
  exact h

theorem compact_advection_mean_zero {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hcu : HasCompactSupport (fun x => u (t,x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0) (j : Fin 3) :
    (∫ x : Space, advection u t x j) = 0 := by
  have h := integral_fderiv_apply_zero (component_contDiff hu j) hu hcu hdiv
  simpa only [fderiv_component hu,advection,spatialDerivative] using h

theorem gradient_component (p : PressureField) (t : ℝ) (x : Space) (j : Fin 3) :
    pressureGradient p t x j = spatialPartial j (fun y => p (t,y)) x := by
  have h := inner_pressureGradient p t x (coordinateVector j)
  simpa [coordinateVector,EuclideanSpace.inner_single_left,spatialPartial] using h

theorem compact_pressure_mean_zero {p : PressureField} {t : ℝ}
    (hp : ContDiff ℝ ∞ (fun x => p (t,x)))
    (hcp : HasCompactSupport (fun x => p (t,x))) (j : Fin 3) :
    (∫ x : Space, pressureGradient p t x j) = 0 := by
  simpa only [gradient_component] using integral_partial_eq_zero hp hcp j

theorem laplacian_component {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x))) (x : Space) (j : Fin 3) :
    spatialLaplacian u t x j = ∑ i : Fin 3,
      spatialPartial i (fun y => spatialPartial i (fun z => u (t,z)) y j) x := by
  change (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
    (∑ i : Fin 3, fderiv ℝ (fun y => spatialDerivative u t y (coordinateVector i)) x
      (coordinateVector i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (fderiv_component (spatial_partial_contDiff hu i) j x (coordinateVector i)).symm

theorem compact_laplacian_mean_zero {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hcu : HasCompactSupport (fun x => u (t,x))) (j : Fin 3) :
    (∫ x : Space, spatialLaplacian u t x j) = 0 := by
  simp_rw [laplacian_component hu]
  have hI (i : Fin 3) : Integrable
      (fun x => spatialPartial i (fun y => spatialPartial i (fun z => u (t,z)) y j) x) :=
    (spatial_partial_contDiff (component_contDiff (spatial_partial_contDiff hu i) j) i).continuous.integrable_of_hasCompactSupport
      (compact_partial (compact_component (compact_partial hcu i) j) i)
  rw [integral_finsetSum _ (fun i _ => hI i)]
  apply Finset.sum_eq_zero
  intro i _
  exact integral_partial_eq_zero (component_contDiff (spatial_partial_contDiff hu i) j)
    (compact_component (compact_partial hcu i) j) i

theorem candidate_velocity_mean_zero {ν : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set Space}
    (h : CompactFlow ν u p f K)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (j : Fin 3) :
    (∫ x : Space, u (t,x) j) = 0 := by
  have hu : ContDiff ℝ ∞ (fun x : Space => u (t,x)) :=
    h.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x => ⟨ht,mem_univ x⟩)
  have hcu : HasCompactSupport (fun x : Space => u (t,x)) :=
    h.support_compact.of_isClosed_subset (isClosed_tsupport _) (h.velocity_support t ht)
  exact compact_solenoidal_mean_zero hu hcu (h.divergence_free t ht) j

theorem candidate_temporal_mean_zero {ν : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set Space}
    (h : CompactFlow ν u p f K)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (j : Fin 3) :
    (∫ x : Space, temporalDerivative u t x j) = 0 := by
  let b := (t+1)/2
  have hb : b < 1 := by dsimp [b]; linarith [ht.2]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hsub : Icc (0 : ℝ) b ⊆ Ico (0 : ℝ) 1 :=
    fun r hr => ⟨hr.1,hr.2.trans_lt hb⟩
  have hu : ContDiffOn ℝ 1 (fun z : SpaceTime => u z j)
      (Icc (0 : ℝ) b ×ˢ univ) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((h.velocity_smooth.mono (prod_mono hsub (Subset.refl _))).of_le (by simp))
  have hsupp : ∀ r ∈ Icc (0 : ℝ) b, ∀ x ∉ K, u (r,x) j = 0 := by
    intro r hr x hx
    have hz : u (r,x) = 0 := by
      by_contra hn
      exact hx (h.velocity_support r (hsub hr) (subset_tsupport _ hn))
    simp only [hz,PiLp.zero_apply]
  have hd := NavierStokesR3.CompactTimeIntegral.hasDerivAt_integral_of_contDiffOn
    h.support_compact hu hsupp (show t ∈ Ioo (0 : ℝ) b from ⟨ht.1,htb⟩)
  have heq : (fun x => deriv (fun r => u (r,x) j) t) =
      (fun x => temporalDerivative u t x j) := by
    funext x
    have hc : ContDiffAt ℝ ∞ (fun r => u (r,x)) t :=
      (h.velocity_smooth.contDiffAt
        (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) Filter.univ_mem)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have htder := hc.differentiableAt (by simp)
    exact ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      htder.hasDerivAt).deriv
  rw [heq] at hd
  have hzero : HasDerivAt (fun r => ∫ x : Space, u (r,x) j) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 htb] with r hr
    exact candidate_velocity_mean_zero h (hsub (Ioo_subset_Icc_self hr)) j
  exact hd.unique hzero

#print axioms compact_solenoidal_mean_zero
#print axioms compact_advection_mean_zero
#print axioms compact_pressure_mean_zero
#print axioms compact_laplacian_mean_zero
#print axioms candidate_velocity_mean_zero
#print axioms candidate_temporal_mean_zero

/-- The force in every compact candidate has zero spatial mean before time one. -/
theorem candidate_force_mean_zero_before_one {ν : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set Space}
    (h : CompactFlow ν u p f K)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (j : Fin 3) :
    (∫ x : Space, f (t,x) j) = 0 := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hu : ContDiff ℝ ∞ (fun x : Space => u (t,x)) :=
    h.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x => ⟨ht',mem_univ x⟩)
  have hp : ContDiff ℝ ∞ (fun x : Space => p (t,x)) :=
    h.pressure_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x => ⟨ht',mem_univ x⟩)
  have hcu : HasCompactSupport (fun x : Space => u (t,x)) :=
    h.support_compact.of_isClosed_subset (isClosed_tsupport _) (h.velocity_support t ht')
  have hcp : HasCompactSupport (fun x : Space => p (t,x)) :=
    h.support_compact.of_isClosed_subset (isClosed_tsupport _) (h.pressure_support t ht')
  have hD : Continuous (fun x : Space => temporalDerivative u t x j) := by
    have hd := NavierStokes.ResidualRegularity.contDiffOn_temporalDerivative
      (isOpen_Ioo.prod isOpen_univ)
      (h.velocity_smooth.mono (prod_mono Ioo_subset_Ico_self (Subset.refl _)))
    exact (component_contDiff
      (hd.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun x => ⟨ht,mem_univ x⟩)) j).continuous
  have hcD : HasCompactSupport (fun x : Space => temporalDerivative u t x j) := by
    apply h.support_compact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ h.support_compact.isClosed
    intro x hx
    by_contra hnK
    have he : (fun r : ℝ => u (r,x)) =ᶠ[𝓝 t] (fun _ => (0 : Space)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      by_contra hn
      exact hnK (h.velocity_support r ⟨hr.1.le,hr.2⟩ (subset_tsupport _ hn))
    have hz : temporalDerivative u t x = 0 := by
      unfold temporalDerivative
      rw [he.fderiv_eq]
      simp
    exact hx (by simp only [hz,PiLp.zero_apply])
  have I_D : Integrable (fun x : Space => temporalDerivative u t x j) volume := hD.integrable_of_hasCompactSupport hcD
  have hA : Continuous (fun x => advection u t x j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
      ((hu.continuous_fderiv (by simp)).clm_apply hu.continuous)
  have hcA : HasCompactSupport (fun x => advection u t x j) := by
    apply hcu.mono
    intro x hx
    contrapose! hx
    simp only [Function.mem_support,not_not] at hx ⊢
    simp [advection,hx]
  have I_A : Integrable (fun x : Space => advection u t x j) volume := hA.integrable_of_hasCompactSupport hcA
  have I_L : Integrable (fun x => spatialLaplacian u t x j) := by
    simp_rw [laplacian_component hu]
    apply integrable_finsetSum
    intro i _
    exact (spatial_partial_contDiff (component_contDiff (spatial_partial_contDiff hu i) j) i).continuous.integrable_of_hasCompactSupport
      (compact_partial (compact_component (compact_partial hcu i) j) i)
  have I_G : Integrable (fun x => pressureGradient p t x j) := by
    simp_rw [gradient_component]
    exact (spatial_partial_contDiff hp j).continuous.integrable_of_hasCompactSupport
      (compact_partial hcp j)
  have heq : (fun x => f (t,x) j) = (fun x => temporalDerivative u t x j +
      advection u t x j - ν * spatialLaplacian u t x j + pressureGradient p t x j) := by
    funext x
    rw [← h.navier_stokes t ht x]
    simp only [NavierStokesR3.ProblemStatement.navierStokesResidual,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  rw [heq,integral_add (f := fun x => temporalDerivative u t x j + advection u t x j - ν * spatialLaplacian u t x j) (g := fun x => pressureGradient p t x j) ((I_D.add I_A).sub (I_L.const_mul ν)) I_G,
    integral_sub (f := fun x => temporalDerivative u t x j + advection u t x j) (g := fun x => ν * spatialLaplacian u t x j) (I_D.add I_A) (I_L.const_mul ν), integral_add (f := fun x => temporalDerivative u t x j) (g := fun x => advection u t x j) I_D I_A,
    integral_const_mul, candidate_temporal_mean_zero h ht j,
    compact_advection_mean_zero hu hcu (h.divergence_free t ht') j,
    compact_laplacian_mean_zero hu hcu j,compact_pressure_mean_zero hp hcp j]
  ring

#print axioms candidate_force_mean_zero_before_one
end ForceMean
