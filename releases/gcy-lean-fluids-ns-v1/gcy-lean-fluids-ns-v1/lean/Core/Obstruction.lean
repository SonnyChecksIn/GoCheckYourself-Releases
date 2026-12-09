import NavierStokes.PeriodicPaperSupport
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Add

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace AnalyticityAttempt
open NavierStokes.ProblemStatement NavierStokes.PeriodicPaper

                                                                            
                                                                              
def PeriodicUnforcedSpatialAnalyticity : Prop :=
  ∀ (ν τ : ℝ) (u : VelocityField) (q : PressureField), 0 < ν →
    ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ) →
    ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ) →
    UnitSpatialPeriodsOn (Ioo τ 1) u →
    UnitSpatialPeriodsOn (Ioo τ 1) q →
    (∀ t ∈ Ioo τ 1, ∀ x, spatialDivergence u t x = 0) →
    (∀ t ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q t x = 0) →
    ∀ t ∈ Ioo τ 1, AnalyticOnNhd ℝ (fun x => u (t, x)) univ

                                                                           
                                                                             
theorem support_gap {v : Space → Space} {K : Set Space}
    (hK : K ⊆ fundamentalInterior)
    (hs : tsupport v ∩ fundamentalCube ⊆ K) :
    ∃ x : Space, v =ᶠ[𝓝 x] 0 := by
  let b : Space := EuclideanSpace.single (0 : Fin 3) (1/2 : ℝ)
  have hb : b ∈ fundamentalCube := by
    intro i
    by_cases hi : i = 0
    · subst i; norm_num [b, PiLp.single_apply]
    · simp [b, hi]
  have hbK : b ∉ K := by
    intro h
    have hh := hK h (0 : Fin 3)
    norm_num [b, PiLp.single_apply] at hh
  have hbS : b ∉ tsupport v := fun h => hbK (hs ⟨h, hb⟩)
  exact ⟨b, notMem_tsupport_iff_eventuallyEq.mp hbS⟩

theorem analytic_supported_slice_zero {v : Space → Space} {K : Set Space}
    (hA : AnalyticOnNhd ℝ v univ) (hK : K ⊆ fundamentalInterior)
    (hs : tsupport v ∩ fundamentalCube ⊆ K) : ∀ x, v x = 0 := by
  obtain ⟨b, hb⟩ := support_gap hK hs
  exact fun x => hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ b) hb (mem_univ x)

theorem zero_final_interval_not_unbounded {u : VelocityField} {τ : ℝ}
    (hτ : τ < 1) (hz : ∀ t ∈ Ioo τ 1, ∀ x, u (t, x) = 0) :
    ¬ SpeedUnboundedAtOne u := by
  intro h
  obtain ⟨t, x, ht, hnear, hlarge⟩ := h 1 zero_lt_one (1-τ) (by linarith)
  have hlate : t ∈ Ioo τ 1 := ⟨by linarith, ht.2⟩
  rw [hz t hlate x, norm_zero] at hlarge
  linarith

theorem spatial_differentiable {q : PressureField} {τ t : ℝ}
    (hq : ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ)) (ht : t ∈ Ioo τ 1)
    (x : Space) : DifferentiableAt ℝ (fun y => q (t, y)) x := by
  have hc : ContDiffOn ℝ ∞ (fun y : Space => q (t,y)) univ :=
    hq.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht, mem_univ _⟩)
  exact (hc.contDiffAt (by simp)).differentiableAt (by simp)

theorem pressureGradient_sub {p φ : PressureField} {τ t : ℝ}
    (hp : ContDiffOn ℝ ∞ p (Ioo τ 1 ×ˢ univ))
    (hφ : ContDiffOn ℝ ∞ φ (Ioo τ 1 ×ˢ univ)) (ht : t ∈ Ioo τ 1)
    (x : Space) :
    pressureGradient (fun z => p z - φ z) t x =
      pressureGradient p t x - pressureGradient φ t x := by
  have hd : fderiv ℝ (fun y => p (t,y) - φ (t,y)) x =
      fderiv ℝ (fun y => p (t,y)) x - fderiv ℝ (fun y => φ (t,y)) x :=
    fderiv_sub (spatial_differentiable hp ht x) (spatial_differentiable hφ ht x)
  simp only [pressureGradient]
  rw [hd]
  simp only [ContinuousLinearMap.sub_apply, sub_smul, Finset.sum_sub_distrib]

                                                                          
                                                                        
                                                          
theorem essential_force_obstruction
    (hreg : PeriodicUnforcedSpatialAnalyticity)
    {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}
    (hν : 0 < ν)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain)
    (hup : UnitSpatialPeriodsOn (Ico 0 1) u)
    (hpp : UnitSpatialPeriodsOn (Ico 0 1) p)
    (hdiv : ∀ t ∈ Ico (0:ℝ) 1, ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t,x))
    (hK : K ⊆ fundamentalInterior)
    (hs : ∀ t ∈ Ico (0:ℝ) 1,
      tsupport (fun x => u (t,x)) ∩ fundamentalCube ⊆ K)
    (hblow : SpeedUnboundedAtOne u) :
    ¬ ∃ (τ : ℝ) (φ : PressureField), 0 ≤ τ ∧ τ < 1 ∧
      ContDiffOn ℝ ∞ φ (Ioo τ 1 ×ˢ univ) ∧
      UnitSpatialPeriodsOn (Ioo τ 1) φ ∧
      ∀ t ∈ Ioo τ 1, ∀ x, f (t,x) = pressureGradient φ t x := by
  rintro ⟨τ, φ, hτ0, hτ1, hφ, hφp, hf⟩
  have htime : ∀ t ∈ Ioo τ 1, t ∈ Ico (0:ℝ) 1 :=
    fun t ht => ⟨le_trans hτ0 ht.1.le, ht.2⟩
  have hsub : Ioo τ 1 ×ˢ (univ : Set Space) ⊆ preSingularDomain :=
    fun z hz => ⟨htime z.1 hz.1, hz.2⟩
  have hup' : UnitSpatialPeriodsOn (Ioo τ 1) u := fun t ht => hup t (htime t ht)
  have hpp' : UnitSpatialPeriodsOn (Ioo τ 1) p := fun t ht => hpp t (htime t ht)
  have hqp : UnitSpatialPeriodsOn (Ioo τ 1) (fun z => p z - φ z) := by
    intro t ht x i
    change p (t, x + coordinateVector i) - φ (t, x + coordinateVector i) = p (t,x) - φ (t,x)
    rw [hpp' t ht x i, hφp t ht x i]
  have hqNS : ∀ t ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u
        (fun z => p z - φ z) t x = 0 := by
    intro t ht x
    have hN := hNS t ⟨lt_of_le_of_lt hτ0 ht.1, ht.2⟩ x
    rw [hf t ht x] at hN
    rw [NavierStokesR3.ProblemStatement.navierStokesResidual,
      pressureGradient_sub (hp.mono hsub) hφ ht x]
    dsimp only [NavierStokesR3.ProblemStatement.navierStokesResidual] at hN
    rw [← add_sub_assoc, hN, sub_self]
  have hA := hreg ν τ u (fun z => p z - φ z) hν (hu.mono hsub)
    ((hp.mono hsub).sub hφ) hup' hqp (fun t ht => hdiv t (htime t ht)) hqNS
  apply zero_final_interval_not_unbounded hτ1 _ hblow
  intro t ht x
  exact analytic_supported_slice_zero (hA t ht) hK (hs t (htime t ht)) x

#print PeriodicUnforcedSpatialAnalyticity
#check essential_force_obstruction
#print axioms support_gap
#print axioms analytic_supported_slice_zero
#print axioms zero_final_interval_not_unbounded
#print axioms pressureGradient_sub
#print axioms essential_force_obstruction
end AnalyticityAttempt
