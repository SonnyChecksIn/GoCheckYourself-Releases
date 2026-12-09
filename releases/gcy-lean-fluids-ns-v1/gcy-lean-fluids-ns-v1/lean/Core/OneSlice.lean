import Obstruction
import NavierStokes.PeriodicViscosityUniqueness

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace OneSliceAttempt
open NavierStokes.ProblemStatement NavierStokes.PeriodicPaper AnalyticityAttempt

                                                                            
                                                                      
def PeriodicOneAnalyticSlice : Prop :=
  ∀ (ν τ : ℝ) (u : VelocityField) (q : PressureField), 0 < ν → τ < 1 →
    ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ) →
    ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ) →
    UnitSpatialPeriodsOn (Ioo τ 1) u →
    UnitSpatialPeriodsOn (Ioo τ 1) q →
    (∀ t ∈ Ioo τ 1, ∀ x, spatialDivergence u t x = 0) →
    (∀ t ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q t x = 0) →
    ∃ s ∈ Ioo τ 1, AnalyticOnNhd ℝ (fun x => u (s, x)) univ

theorem every_time_implies_one_slice
    (hreg : PeriodicUnforcedSpatialAnalyticity) : PeriodicOneAnalyticSlice := by
  intro ν τ u q hν hτ hu hq hup hqp hdiv hNS
  have hs : (τ+1)/2 ∈ Ioo τ 1 := by constructor <;> linarith
  exact ⟨_, hs, hreg ν τ u q hν hu hq hup hqp hdiv hNS _ hs⟩

                                                                      
                                                                    
theorem zero_slice_propagates {ν τ s : ℝ} {u : VelocityField} {q : PressureField}
    (hν : 0 < ν) (hs : s ∈ Ioo τ 1)
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hq : ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u)
    (hqp : UnitSpatialPeriodsOn (Ioo τ 1) q)
    (hdiv : ∀ t ∈ Ioo τ 1, ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ t ∈ Ioo τ 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q t x = 0)
    (hz : ∀ x, u (s,x) = 0) :
    ∀ t ∈ Ico s 1, ∀ x, u (t,x) = 0 := by
  intro t ht x
  have htime : ∀ r ∈ Icc s t, r ∈ Ioo τ 1 :=
    fun r hr => ⟨lt_of_lt_of_le hs.1 hr.1, lt_of_le_of_lt hr.2 ht.2⟩
  have hsub : NavierStokes.PeriodicUniqueness.slab s t ⊆ Ioo τ 1 ×ˢ (univ : Set Space) :=
    fun z hz => ⟨htime z.1 hz.1, hz.2⟩
  have heq := NavierStokes.PeriodicViscosityUniqueness.classical_uniqueness_on_Icc
    (u := u) (v := fun _ => 0) (p := q) (q := fun _ => 0) (f := fun _ => 0)
    hν (hu.mono hsub) contDiff_const.contDiffOn (hq.mono hsub) contDiff_const.contDiffOn
    (fun r hr => hup r (htime r hr)) (fun _ _ _ _ => rfl)
    (fun r hr => hqp r (htime r hr)) (fun _ _ _ _ => rfl)
    (fun r hr => hdiv r (htime r ⟨hr.1.le,hr.2.le⟩))
    (by intro r hr y; simp [spatialDivergence,spatialDerivative])
    (fun r hr => hNS r (htime r ⟨hr.1.le,hr.2.le⟩))
    (by intro r hr y; simp [NavierStokesR3.ProblemStatement.navierStokesResidual,
      temporalDerivative,advection,spatialDerivative,spatialLaplacian,pressureGradient])
    hz
  exact heq t ⟨ht.1,le_rfl⟩ x

                                                                             
theorem essential_force_obstruction
    (hreg : PeriodicOneAnalyticSlice)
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
    (hsupport : ∀ t ∈ Ico (0:ℝ) 1,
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
      AnalyticityAttempt.pressureGradient_sub (hp.mono hsub) hφ ht x]
    dsimp only [NavierStokesR3.ProblemStatement.navierStokesResidual] at hN
    rw [← add_sub_assoc, hN, sub_self]
  have hdiv' := fun t ht => hdiv t (htime t ht)
  obtain ⟨s, hs, hA⟩ := hreg ν τ u (fun z => p z - φ z) hν hτ1
    (hu.mono hsub) ((hp.mono hsub).sub hφ) hup' hqp hdiv' hqNS
  have hz := analytic_supported_slice_zero hA hK (hsupport s (htime s hs))
  have htail := zero_slice_propagates hν hs (hu.mono hsub)
    ((hp.mono hsub).sub hφ) hup' hqp hdiv' hqNS hz
  exact zero_final_interval_not_unbounded hs.2
    (fun t ht => htail t ⟨ht.1.le,ht.2⟩) hblow

#print PeriodicOneAnalyticSlice
#check essential_force_obstruction
#print axioms every_time_implies_one_slice
#print axioms zero_slice_propagates
#print axioms essential_force_obstruction
end OneSliceAttempt
