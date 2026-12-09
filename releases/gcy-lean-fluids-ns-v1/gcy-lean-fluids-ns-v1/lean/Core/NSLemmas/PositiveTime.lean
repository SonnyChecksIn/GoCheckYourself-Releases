import NSLemmas.ViscousEnergy
import NavierStokes.MaximalLifespan

/- GCY. The positive-time uniqueness step in S.
The competitor's smoothness is used only at strictly positive times. -/
noncomputable section
open Set
open scoped ContDiff
namespace NSLemmas.PositiveTime
open NavierStokes NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration NavierStokes.PeriodicUniqueness

theorem local_slab {T t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    ∃ a b : ℝ, t ∈ Ioo a b ∧ slab a b ⊆ (Ioo (0 : ℝ) T ×ˢ (univ : Set Space)) := by
  refine ⟨t/2,(t+T)/2,⟨by linarith [ht.1], by linarith [ht.2]⟩,?_⟩
  intro z hz
  exact ⟨⟨by linarith [hz.1.1,ht.1],by linarith [hz.1.2,ht.2]⟩,hz.2⟩

theorem continuous_slice {V : Type*} [TopologicalSpace V] {T : ℝ}
    {v : SpaceTime → V} (hv : ContinuousOn v (slab 0 T))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Continuous (fun x : Space => v (t,x)) := by
  rw [← continuousOn_univ]
  exact hv.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨ht,mem_univ _⟩)

theorem time_differentiable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T t : ℝ} {v : SpaceTime → V}
    (hv : ContDiffOn ℝ ∞ v (Ioo (0 : ℝ) T ×ˢ (univ : Set Space)))
    (ht : t ∈ Ioo (0 : ℝ) T) (x : Space) :
    DifferentiableAt ℝ (fun s => v (s,x)) t := by
  obtain ⟨a,b,htab,hsub⟩ := local_slab ht
  exact time_differentiable_at_interior (hv.mono hsub) htab x

/-- S's uniqueness step for every positive viscosity and continuous initial trace. -/
theorem uniqueness {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {u v : VelocityField} {p q : PressureField} {f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (slab 0 T))
    (hvcont : ContinuousOn v (slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (Ioo (0 : ℝ) T ×ˢ (univ : Set Space)))
    (hq : ContDiffOn ℝ ∞ q (Ioo (0 : ℝ) T ×ˢ (univ : Set Space)))
    (hpu : UnitSpatialPeriodsOn (Icc (0 : ℝ) T) u)
    (hpv : UnitSpatialPeriodsOn (Icc (0 : ℝ) T) v)
    (hpp : UnitSpatialPeriodsOn (Icc (0 : ℝ) T) p)
    (hpq : UnitSpatialPeriodsOn (Icc (0 : ℝ) T) q)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence v t x = 0)
    (hNSu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t,x))
    (hNSv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x = f (t,x))
    (hinitial : ∀ x, u (0,x) = v (0,x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t,x) = v (t,x) := by
  have hcompact : IsCompact (toSpace '' cube) :=
    (show IsCompact cube from isCompact_Icc).image toSpace.continuous
  obtain ⟨B,_,hB⟩ := exists_gradient_bound hT hu hcompact
  have henergy : ContinuousOn (energy u v) (Icc (0 : ℝ) T) := by
    exact cubeIntegral_continuousOn_Icc ((hu.continuousOn.sub hvcont).norm.pow 2)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (energy u v) (energyRate u v t) t := by
    intro t ht
    obtain ⟨a,b,htab,hsub⟩ := local_slab ht
    have hsub0 : slab a b ⊆ slab 0 T := fun z hz =>
      ⟨⟨(hsub hz).1.1.le,(hsub hz).1.2.le⟩,hz.2⟩
    exact energy_hasDerivAt (hu.mono hsub0) (hv.mono hsub) htab
  have hbound : ∀ t ∈ Ioo (0 : ℝ) T, energyRate u v t ≤ (2*B)*energy u v t := by
    intro t ht
    obtain ⟨a,b,htab,hsub⟩ := local_slab ht
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le,ht.2.le⟩
    exact viscous_energy_rate_le hν.le (spatial_smooth hu ht')
      (spatial_smooth (hv.mono hsub) ⟨htab.1.le,htab.2.le⟩)
      (spatial_smooth hp ht')
      (spatial_smooth (hq.mono hsub) ⟨htab.1.le,htab.2.le⟩)
      (hpu t ht') (hpv t ht') (hpp t ht') (hpq t ht')
      (hdu t ht) (hdv t ht)
      (time_differentiable_at_interior hu ht) (time_differentiable hv ht)
      (fun x => (hNSu t ht x).trans (hNSv t ht x).symm)
      (fun y hy => hB t ht' (toSpace y) ⟨y,hy,rfl⟩)
  have hzero := gronwall_zero hT.le henergy (energy_initial_zero hinitial)
    (fun t _ => energy_nonneg u v t) hderiv hbound
  intro t ht x
  exact eq_of_energy_zero (spatial_smooth hu ht).continuous
    (continuous_slice hvcont ht) (hpu t ht) (hpv t ht) (hzero t ht) x

/-- S: a smooth pre-singular periodic solution with unbounded speed excludes
even a global competitor smooth only for positive time and continuous at zero.
The listed inputs are the fields used from the existing candidate result. -/
theorem S_exclusion {ν : ℝ} (hν : 0 < ν)
    {u v : VelocityField} {p q : PressureField} {f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain)
    (hpu : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpp : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p)
    (huzero : ∀ x, u (0,x) = 0)
    (hdu : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, spatialDivergence u t x = 0)
    (hNSu : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t,x))
    (hblow : SpeedUnboundedAtOne u)
    (hvcont : ContinuousOn v futureDomain)
    (hv : ContDiffOn ℝ ∞ v (Ioi (0 : ℝ) ×ˢ (univ : Set Space)))
    (hq : ContDiffOn ℝ ∞ q (Ioi (0 : ℝ) ×ˢ (univ : Set Space)))
    (hpv : UnitSpatialPeriodsOn (Ici (0 : ℝ)) v)
    (hpq : UnitSpatialPeriodsOn (Ici (0 : ℝ)) q)
    (hvzero : ∀ x, v (0,x) = 0)
    (hdv : ∀ t : ℝ, 0 < t → ∀ x, spatialDivergence v t x = 0)
    (hNSv : ∀ t : ℝ, 0 < t → ∀ x,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x = f (t,x)) : False := by
  apply NavierStokes.MaximalLifespan.unbounded_excludes_continuous_extension hblow
    (hvcont.mono (fun z hz => ⟨hz.1.1,hz.2⟩))
  · intro t ht x i
    exact hpv t ht.1 x i
  · intro t ht x
    by_cases ht0 : t = 0
    · simpa only [ht0, huzero x, hvzero x]
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hsub : slab 0 t ⊆ preSingularDomain := by
      intro z hz
      exact ⟨⟨hz.1.1,hz.1.2.trans_lt ht.2⟩,hz.2⟩
    have hsubv : slab 0 t ⊆ futureDomain := fun z hz => ⟨hz.1.1,hz.2⟩
    have hsubpos : (Ioo (0 : ℝ) t ×ˢ (univ : Set Space)) ⊆
        (Ioi (0 : ℝ) ×ˢ (univ : Set Space)) := fun z hz => ⟨hz.1.1,hz.2⟩
    have heq := uniqueness hν htpos (hu.mono hsub) (hp.mono hsub)
      (hvcont.mono hsubv) (hv.mono hsubpos) (hq.mono hsubpos)
      (fun r hr => hpu r ⟨hr.1,hr.2.trans_lt ht.2⟩)
      (fun r hr => hpv r hr.1)
      (fun r hr => hpp r ⟨hr.1,hr.2.trans_lt ht.2⟩)
      (fun r hr => hpq r hr.1)
      (fun r hr => hdu r ⟨hr.1.le,hr.2.trans ht.2⟩)
      (fun r hr => hdv r hr.1)
      (fun r hr => hNSu r ⟨hr.1,hr.2.trans ht.2⟩)
      (fun r hr => hNSv r hr.1)
      (fun y => (huzero y).trans (hvzero y).symm)
    exact heq t ⟨ht.1,le_rfl⟩ x

end NSLemmas.PositiveTime
