import NavierStokes.PeriodicUniqueness
import NavierStokes.R3.ProblemStatement

noncomputable section
open Set
open scoped ContDiff BigOperators
namespace MeanBalanceAttempt
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness

theorem advection_mean_zero {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hp : UnitPeriods (fun x => u (t,x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0) (j : Fin 3) :
    cubeIntegral (fun x => advection u t x j) = 0 := by
  have h := cubeIntegral_fderiv_apply_zero (component_contDiff hu j) hu
    (component_periodic hp j) hp hdiv
  simpa only [fderiv_component hu,advection,spatialDerivative] using h

theorem gradient_component (p : PressureField) (t : ℝ) (x : Space) (j : Fin 3) :
    pressureGradient p t x j = spatialPartial j (fun y => p (t,y)) x := by
  have h := inner_pressureGradient p t x (coordinateVector j)
  simpa [coordinateVector,EuclideanSpace.inner_single_left,spatialPartial] using h

theorem pressure_mean_zero {p : PressureField} {t : ℝ}
    (hp : ContDiff ℝ ∞ (fun x => p (t,x)))
    (hpp : UnitPeriods (fun x => p (t,x))) (j : Fin 3) :
    cubeIntegral (fun x => pressureGradient p t x j) = 0 := by
  simpa only [gradient_component] using
    cubeIntegral_partial_eq_zero (hp.of_le (by simp)) hpp j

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

theorem laplacian_mean_zero {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hp : UnitPeriods (fun x => u (t,x))) (j : Fin 3) :
    cubeIntegral (fun x => spatialLaplacian u t x j) = 0 := by
  simp_rw [laplacian_component hu]
  have hsum := cubeIntegral_sum Finset.univ
    (fun i x => spatialPartial i (fun y => spatialPartial i (fun z => u (t,z)) y j) x)
    (fun i _ => continuous_partial
      ((component_contDiff (spatial_partial_contDiff hu i) j).of_le (by simp)) i)
  rw [hsum]
  apply Finset.sum_eq_zero
  intro i _
  exact cubeIntegral_partial_eq_zero
    ((component_contDiff (spatial_partial_contDiff hu i) j).of_le (by simp))
    (component_periodic (spatial_partial_periodic hp i) j) i

                                                                       
                                                                        
theorem unforced_temporal_mean_zero {ν t : ℝ} {u : VelocityField} {p : PressureField}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hp : ContDiff ℝ ∞ (fun x => p (t,x)))
    (hup : UnitPeriods (fun x => u (t,x)))
    (hpp : UnitPeriods (fun x => p (t,x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ x, NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = 0)
    (j : Fin 3) : cubeIntegral (fun x => temporalDerivative u t x j) = 0 := by
  have hA : Continuous (fun x => advection u t x j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
      ((hu.continuous_fderiv (by simp)).clm_apply hu.continuous)
  have hG : Continuous (fun x => pressureGradient p t x j) := by
    simpa only [gradient_component] using continuous_partial (hp.of_le (by simp)) j
  have hL : Continuous (fun x => spatialLaplacian u t x j) := by
    simp_rw [laplacian_component hu]
    exact continuous_finsetSum _ (fun i _ =>
      continuous_partial ((component_contDiff (spatial_partial_contDiff hu i) j).of_le (by simp)) i)
  have heq : (fun x => temporalDerivative u t x j) =
      (fun x => ν*spatialLaplacian u t x j - advection u t x j - pressureGradient p t x j) := by
    funext x
    have h := congrArg (fun v : Space => v j) (hNS x)
    simp only [NavierStokesR3.ProblemStatement.navierStokesResidual,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply] at h
    linarith
  rw [heq,cubeIntegral_sub
    (f := fun x => ν*spatialLaplacian u t x j - advection u t x j)
    (g := fun x => pressureGradient p t x j) ((continuous_const.mul hL).sub hA) hG,
    cubeIntegral_sub (f := fun x => ν*spatialLaplacian u t x j)
      (g := fun x => advection u t x j) (continuous_const.mul hL) hA,cubeIntegral_const_mul,
    laplacian_mean_zero hu hup j,advection_mean_zero hu hup hdiv j,pressure_mean_zero hp hpp j]
  simp

#print axioms advection_mean_zero
#print axioms pressure_mean_zero
#print axioms laplacian_mean_zero
#print axioms unforced_temporal_mean_zero

def componentMean (u : VelocityField) (j : Fin 3) (t : ℝ) : ℝ :=
  cubeIntegral (fun x => u (t,x) j)

theorem componentMean_hasDerivAt_zero {ν τ t : ℝ} {u : VelocityField} {p : PressureField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ p (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u)
    (hpp : UnitSpatialPeriodsOn (Ioo τ 1) p)
    (hdiv : ∀ r ∈ Ioo τ 1, ∀ x, spatialDivergence u r x = 0)
    (hNS : ∀ r ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p r x = 0)
    (ht : t ∈ Ioo τ 1) (j : Fin 3) : HasDerivAt (componentMean u j) 0 t := by
  have hcomp : ContDiffOn ℝ 1 (fun z => u z j) (Ioo τ 1 ×ˢ univ) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn (hu.of_le (by simp))
  have hd := hasDerivAt_cubeIntegral_of_contDiffOn isOpen_Ioo hcomp ht
  have heq : (fun x => deriv (fun r => u (r,x) j) t) =
      (fun x => temporalDerivative u t x j) := by
    funext x
    have hc : ContDiffAt ℝ ∞ (fun r => u (r,x)) t :=
      (hu.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have htd := hc.differentiableAt (by simp)
    have hproj := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t htd.hasDerivAt
    exact hproj.deriv
  have hus : ContDiff ℝ ∞ (fun x => u (t,x)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)
  have hps : ContDiff ℝ ∞ (fun x => p (t,x)) :=
    hp.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)
  rw [heq,unforced_temporal_mean_zero hus hps (hup t ht) (hpp t ht) (hdiv t ht) (hNS t ht) j] at hd
  exact hd

theorem componentMean_constant {ν τ s t : ℝ} {u : VelocityField} {p : PressureField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ p (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u)
    (hpp : UnitSpatialPeriodsOn (Ioo τ 1) p)
    (hdiv : ∀ r ∈ Ioo τ 1, ∀ x, spatialDivergence u r x = 0)
    (hNS : ∀ r ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p r x = 0)
    (hs : s ∈ Ioo τ 1) (ht : t ∈ Ioo τ 1) (j : Fin 3) :
    componentMean u j s = componentMean u j t := by
  have hd : ∀ r ∈ Ioo τ 1, HasDerivAt (componentMean u j) 0 r :=
    fun r hr => componentMean_hasDerivAt_zero (t := r) hu hp hup hpp hdiv hNS hr j
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht

#print axioms componentMean_hasDerivAt_zero
#print axioms componentMean_constant
end MeanBalanceAttempt
