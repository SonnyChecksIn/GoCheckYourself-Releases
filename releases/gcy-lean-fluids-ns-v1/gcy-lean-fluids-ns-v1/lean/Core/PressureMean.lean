import CellMean
import MeanBalance
import PressureNormalization

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology
set_option maxHeartbeats 1000000
namespace PressureMean
open NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness

/-- Periodic gradient and zero integral of every derivative remove all jumps. -/
theorem periodic_of_fderiv_periodic_of_mean_zero (p : Space → ℝ)
    (hp : ContDiff ℝ ∞ p)
    (hper : ∀ i : Fin 3, ∀ x, fderiv ℝ p (x+coordinateVector i) = fderiv ℝ p x)
    (hmean : ∀ i : Fin 3, cubeIntegral (spatialPartial i p) = 0) : UnitPeriods p := by
  classical
  let a : Fin 3 → ℝ := fun i => p (coordinateVector i)-p 0
  let L : Space →L[ℝ] ℝ := ∑ i : Fin 3, (a i) • (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  have hLe (i : Fin 3) : L (coordinateVector i) = a i := by
    simp [L,coordinateVector,Pi.single_apply]
  have hjump (i : Fin 3) (x : Space) : p (x+coordinateVector i)-p x = a i := by
    simpa only [zero_add] using JustExploringPressure.increment_constant p (coordinateVector i)
      (hp.differentiable (by simp)) (hper i) x 0
  let q : Space → ℝ := fun x => p x-L x
  have hq : ContDiff ℝ ∞ q := hp.sub L.contDiff
  have hqp : UnitPeriods q := by
    intro x i
    exact JustExploringPressure.affine_removed_periodic p L (coordinateVector i)
      (fun y => by rw [hLe]; exact hjump i y) x
  have hpart (i : Fin 3) (x : Space) :
      spatialPartial i q x = spatialPartial i p x-a i := by
    unfold spatialPartial
    change fderiv ℝ (fun y => p y-L y) x (coordinateVector i) = _
    rw [fderiv_fun_sub (hp.differentiable (by simp) x) L.differentiableAt]
    simp only [_root_.sub_apply,L.hasFDerivAt.fderiv,hLe]
  intro x i
  have hz := cubeIntegral_partial_eq_zero (hq.of_le (by simp)) hqp i
  have he : spatialPartial i q = (fun y => spatialPartial i p y-a i) := funext (hpart i)
  rw [he,cubeIntegral_sub (f := spatialPartial i p) (g := fun _ => a i)
    (continuous_partial (hp.of_le (by simp)) i) continuous_const,
    hmean i,CellMean.cubeIntegral_const] at hz
  have ha : a i = 0 := by linarith
  exact sub_eq_zero.mp ((hjump i x).trans ha)

theorem cubeIntegral_component {g : Space → Space} (hg : Continuous g) (j : Fin 3) :
    cubeIntegral (fun x => g x j) = (cubeIntegral g) j := by
  exact (EuclideanSpace.proj j : Space →L[ℝ] ℝ).integral_comp_comm (integrable_cube hg)

theorem temporal_mean_zero {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u futureDomain)
    (hM : ∀ t > (0 : ℝ), cubeIntegral (fun x => u (t,x)) = 0)
    {t : ℝ} (ht : 0 < t) (j : Fin 3) :
    cubeIntegral (fun x => temporalDerivative u t x j) = 0 := by
  have hsub : Ioi (0 : ℝ) ×ˢ (univ : Set Space) ⊆ futureDomain :=
    fun z hz => ⟨(show 0 < z.1 from hz.1).le,hz.2⟩
  have hcomp : ContDiffOn ℝ 1 (fun z : SpaceTime => u z j)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((hu.mono hsub).of_le (by simp))
  have hd := hasDerivAt_cubeIntegral_of_contDiffOn isOpen_Ioi hcomp ht
  have heq : (fun x => deriv (fun r => u (r,x) j) t) =
      (fun x => temporalDerivative u t x j) := by
    funext x
    have hc : ContDiffAt ℝ ∞ (fun r => u (r,x)) t :=
      ((hu.mono hsub).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds
          (show (t,x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space) from ⟨ht,mem_univ x⟩))).comp t
          (contDiffAt_id.prodMk contDiffAt_const)
    exact ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiableAt (by simp)).hasDerivAt).deriv
  rw [heq] at hd
  have hzero : HasDerivAt (fun r => cubeIntegral (fun x => u (r,x) j)) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with r hr
    have hs : ContDiff ℝ ∞ (fun x => u (r,x)) :=
      hu.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun x => (show (r,x) ∈ futureDomain from ⟨le_of_lt (show 0 < r from hr),mem_univ x⟩))
    rw [cubeIntegral_component hs.continuous j,hM r hr]
    rfl
  exact hd.unique hzero

#print axioms periodic_of_fderiv_periodic_of_mean_zero
#print axioms cubeIntegral_component
#print axioms temporal_mean_zero

/-- In a smooth periodic-velocity solution, zero velocity and force means
make the pressure periodic. This theorem is at positive times. -/
theorem pressure_periodic_positive {ν : ℝ} {u f : VelocityField} {p : PressureField}
    (hu : ContDiffOn ℝ ∞ u futureDomain)
    (hp : ContDiffOn ℝ ∞ p futureDomain)
    (hf : ContDiffOn ℝ ∞ f futureDomain)
    (hup : UnitSpatialPeriodsOn (Ioi (0 : ℝ)) u)
    (hfp : UnitSpatialPeriodsOn (Ioi (0 : ℝ)) f)
    (hMu : ∀ t > (0 : ℝ), cubeIntegral (fun x => u (t,x)) = 0)
    (hMf : ∀ t > (0 : ℝ), cubeIntegral (fun x => f (t,x)) = 0)
    (hdiv : ∀ t > (0 : ℝ), ∀ x : Space, spatialDivergence u t x = 0)
    (hNS : ∀ t > (0 : ℝ), ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t,x)) :
    UnitSpatialPeriodsOn (Ioi (0 : ℝ)) p := by
  intro t htime x i
  have ht : (0 : ℝ) < t := htime
  have huS : ContDiff ℝ ∞ (fun y : Space => u (t,y)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun y => (show (t,y) ∈ futureDomain from ⟨le_of_lt ht,mem_univ y⟩))
  have hpS : ContDiff ℝ ∞ (fun y : Space => p (t,y)) :=
    hp.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun y => (show (t,y) ∈ futureDomain from ⟨le_of_lt ht,mem_univ y⟩))
  have hfS : ContDiff ℝ ∞ (fun y : Space => f (t,y)) :=
    hf.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun y => (show (t,y) ∈ futureDomain from ⟨le_of_lt ht,mem_univ y⟩))
  have hsub : Ioi (0 : ℝ) ×ˢ (univ : Set Space) ⊆ futureDomain := by
    intro z hz
    exact ⟨(show 0 < z.1 from hz.1).le,hz.2⟩
  have hG (y : Space) : pressureGradient p t y =
      f (t,y)-temporalDerivative u t y-advection u t y+ν • spatialLaplacian u t y := by
    have hn := hNS t ht y
    unfold NavierStokesR3.ProblemStatement.navierStokesResidual at hn
    calc
      pressureGradient p t y =
          (temporalDerivative u t y+advection u t y-ν • spatialLaplacian u t y+
            pressureGradient p t y)-temporalDerivative u t y-advection u t y+
            ν • spatialLaplacian u t y := by abel
      _ = _ := by rw [hn]
  have hGp (y : Space) (j : Fin 3) :
      pressureGradient p t (y+coordinateVector j) = pressureGradient p t y := by
    have hD : temporalDerivative u t (y+coordinateVector j) = temporalDerivative u t y :=
      NavierStokes.ResidualRegularity.temporalDerivative_periods isOpen_Ioi hup t ht y j
    have hA : advection u t (y+coordinateVector j) = advection u t y :=
      NavierStokes.ResidualRegularity.advection_periods hup t ht y j
    have hL : spatialLaplacian u t (y+coordinateVector j) = spatialLaplacian u t y :=
      NavierStokes.ResidualRegularity.spatialLaplacian_periods hup t ht y j
    rw [hG,hG,hfp t ht y j,hD,hA,hL]
  have hdper (j : Fin 3) (y : Space) :
      fderiv ℝ (fun z => p (t,z)) (y+coordinateVector j) =
        fderiv ℝ (fun z => p (t,z)) y := by
    ext v
    rw [← inner_pressureGradient p t (y+coordinateVector j) v,
      ← inner_pressureGradient p t y v,hGp y j]
  have hMG (j : Fin 3) : cubeIntegral (fun y => pressureGradient p t y j) = 0 := by
    have hFc := (component_contDiff hfS j).continuous
    have hDc : Continuous (fun y : Space => temporalDerivative u t y j) :=
      (component_contDiff ((NavierStokes.ResidualRegularity.contDiffOn_temporalDerivative
        (isOpen_Ioi.prod isOpen_univ) (hu.mono hsub)).comp_contDiff
          (contDiff_const.prodMk contDiff_id) (fun y => (show (t,y) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space) from ⟨ht,mem_univ y⟩))) j).continuous
    have hAc : Continuous (fun y => advection u t y j) :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
        ((huS.continuous_fderiv (by simp)).clm_apply huS.continuous)
    have hLc : Continuous (fun y : Space => spatialLaplacian u t y j) :=
      (component_contDiff ((NavierStokes.ResidualRegularity.contDiffOn_spatialLaplacian
        (isOpen_Ioi.prod isOpen_univ) (hu.mono hsub)).comp_contDiff
          (contDiff_const.prodMk contDiff_id) (fun y => (show (t,y) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space) from ⟨ht,mem_univ y⟩))) j).continuous
    have hFM : cubeIntegral (fun y => f (t,y) j) = 0 := by
      rw [cubeIntegral_component hfS.continuous j,hMf t ht]
      rfl
    have he : (fun y => pressureGradient p t y j) =
        (fun y => f (t,y) j-temporalDerivative u t y j-advection u t y j+
          ν * spatialLaplacian u t y j) := by
      funext y
      simpa only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] using
        congrArg (fun v : Space => v j) (hG y)
    rw [he,cubeIntegral_add
      (f := fun y => f (t,y) j-temporalDerivative u t y j-advection u t y j)
      (g := fun y => ν * spatialLaplacian u t y j)
      ((hFc.sub hDc).sub hAc) (continuous_const.mul hLc),
      cubeIntegral_sub (f := fun y => f (t,y) j-temporalDerivative u t y j)
        (g := fun y => advection u t y j) (hFc.sub hDc) hAc,
      cubeIntegral_sub (f := fun y => f (t,y) j)
        (g := fun y => temporalDerivative u t y j) hFc hDc,
      cubeIntegral_const_mul,hFM,temporal_mean_zero hu hMu ht j,
      MeanBalanceAttempt.advection_mean_zero huS (hup t ht) (hdiv t ht) j,
      MeanBalanceAttempt.laplacian_mean_zero huS (hup t ht) j]
    ring
  have hpp := periodic_of_fderiv_periodic_of_mean_zero (fun y => p (t,y)) hpS hdper
    (fun j => by simpa only [MeanBalanceAttempt.gradient_component] using hMG j)
  exact hpp x i

#print axioms pressure_periodic_positive

/-- Continuity at the start extends a positive-time pressure period to time zero. -/
theorem periodic_closed_of_positive {p : PressureField}
    (hp : ContDiffOn ℝ ∞ p futureDomain)
    (hper : UnitSpatialPeriodsOn (Ioi (0 : ℝ)) p) :
    UnitSpatialPeriodsOn (Ici (0 : ℝ)) p := by
  intro t ht x i
  have ht0 : (0 : ℝ) ≤ t := ht
  rcases lt_or_eq_of_le ht0 with hpos | heq
  · exact hper t hpos x i
  · have ht0 : t = 0 := heq.symm
    subst t
    have hL : ContDiffOn ℝ ∞ (fun r : ℝ => p (r,x+coordinateVector i)) (Ici 0) :=
      hp.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun r hr => (show (r,x+coordinateVector i) ∈ futureDomain from ⟨hr,mem_univ _⟩))
    have hR : ContDiffOn ℝ ∞ (fun r : ℝ => p (r,x)) (Ici 0) :=
      hp.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun r hr => (show (r,x) ∈ futureDomain from ⟨hr,mem_univ _⟩))
    let ψ : ℝ → ℝ := fun r => p (r,x+coordinateVector i)-p (r,x)
    have hc : ContinuousWithinAt ψ (Ici 0) 0 :=
      (hL.sub hR).continuousOn (0 : ℝ)
        (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_refl (0 : ℝ))
    have he : ψ =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_eq_zero.mpr (hper r hr x i)
    have hz : ψ 0 = 0 :=
      tendsto_nhds_unique (hc.mono Ioi_subset_Ici_self).tendsto
        ((tendsto_congr' he).mpr tendsto_const_nhds)
    exact sub_eq_zero.mp hz

#print axioms periodic_closed_of_positive
end PressureMean
