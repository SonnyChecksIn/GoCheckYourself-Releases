import FinalTheorem
import NavierStokes.PeriodicViscosity
import NSClose.Bridge

/- Original-wording part (27-28 Oct 2026). GCY.
   (D), the repeating box with a push, erratum read word for word with repeating pressure:
   the superlinear-growth theorem of chapter 6.

   Corollary 10.6 is NOT an hypothesis here: it is the Lean theorem
   `NavierStokes.PeriodicPaper.periodic_corollary` of the book (OpenAI's construction).
   The only named hypothesis is `LinearGrowthRepetition`, the linear-growth repetition
   theorem of chapter 6. It is proved in OWLinear.lean (`linear_growth_repetition`), which
   also states the superlinear-growth theorem with no hypothesis (`superlinear_growth`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Laplacian
namespace OriginalWording
open NavierStokes NavierStokes.ProblemStatement NavierStokes.ComparatorBridge

/-! ### Chapter 6, class (iii-a), in the book's own definitions

`NSClose.LiteralSolution ν f u p` is the book's class (iii-a): conditions (1), (2), (3) from
rest, (11), and a repeating pressure, with NO periodicity of the velocity. -/

/-- A linear growth bound `|u(x,t)| <= M (1 + |x|)` on the slab `0 <= t <= T`. -/
def LinearGrowthBound (M T : ℝ) (u : JustCheckin.Velocity) : Prop :=
  ∀ z : JustCheckin.SpaceTime, 0 ≤ z.2 → z.2 ≤ T → ‖u z‖ ≤ M * (1 + ‖z.1‖)

/-- THE LINEAR-GROWTH REPETITION THEOREM of chapter 6 (proved in OWLinear.lean):
a class (iii-a) competitor of at most linear growth on `[0,T]` repeats on `[0,T]`. -/
def LinearGrowthRepetition : Prop :=
  ∀ (ν : ℝ) (f u : JustCheckin.Velocity) (p : JustCheckin.Pressure), 0 < ν →
    JustCheckin.Smooth f → JustCheckin.Statement.Periodic f →
    NSClose.LiteralSolution ν f u p →
    ∀ (M T : ℝ), 0 ≤ T → LinearGrowthBound M T u →
      ∀ z : JustCheckin.SpaceTime, 0 ≤ z.2 → z.2 ≤ T → ∀ j : Fin 3,
        u (z.1 + EuclideanSpace.single j 1, z.2) = u z

/-- Copy of `comparator_equation`, needing only the equation and smoothness, not periodicity. -/
theorem comparator_equation_weak {ν : ℝ} {u₀ : Space → Space} {f v : Space → ℝ → Space}
    {p : Space → ℝ → ℝ}
    (h : Comparator.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    {t : ℝ} (ht : 0 < t) (x : Space) :
    temporalDerivative (fromComparator v) t x + advection (fromComparator v) t x -
      ν • spatialLaplacian (fromComparator v) t x +
      pressureGradient (fromComparator p) t x = f x t := by
  have hv := smooth_space_slice (fromComparator_smooth h.velocity_smooth) ht.le
  rw [temporalDerivative_eq _ ht, laplacian_eq _ _ _ (hv.of_le (by
    exact (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le)), gradient_eq]
  change derivWithin (v x) (Ici 0) t + fderiv ℝ (v · t) x (v x t) -
    ν • Δ (v · t) x + gradient (p · t) x = f x t
  rw [h.navier_stokes x t ht.le]
  abel

/-- The exclusion of `PeriodicViscosity.excludes_global_solution`, with the competitor
periodic in velocity only on the closed slab `0 <= t <= 1`. -/
theorem excludes_slab_periodic {ν : ℝ} (hν : 0 < ν)
    {u v : VelocityField} {p q : PressureField} {f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain)
    (hpu : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpp : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p)
    (huzero : ∀ x : Space, u (0, x) = 0)
    (hdu : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence u t x = 0)
    (hNSu : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x))
    (hblow : SpeedUnboundedAtOne u)
    (hv : ContDiffOn ℝ ∞ v futureDomain)
    (hq : ContDiffOn ℝ ∞ q futureDomain)
    (hpv : UnitSpatialPeriodsOn (Icc (0 : ℝ) 1) v)
    (hpq : UnitSpatialPeriodsOn (Ici (0 : ℝ)) q)
    (hvzero : ∀ x : Space, v (0, x) = 0)
    (hdv : ∀ t : ℝ, 0 ≤ t → ∀ x : Space, spatialDivergence v t x = 0)
    (hNSv : ∀ t : ℝ, 0 < t → ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x = f (t, x)) :
    False := by
  apply MaximalLifespan.unbounded_excludes_continuous_extension hblow
    (hv.continuousOn.mono (fun z hz => ⟨hz.1.1, hz.2⟩))
  · intro t ht x i
    exact hpv t ht x i
  · intro t ht x
    have hsubu : PeriodicUniqueness.slab 0 t ⊆ preSingularDomain := by
      intro z hz
      exact ⟨⟨hz.1.1, hz.1.2.trans_lt ht.2⟩, hz.2⟩
    have hsubv : PeriodicUniqueness.slab 0 t ⊆ futureDomain := by
      intro z hz
      exact ⟨hz.1.1, hz.2⟩
    have hagree : ∀ r ∈ Icc (0 : ℝ) t, ∀ y : Space, u (r, y) = v (r, y) := by
      apply PeriodicViscosityUniqueness.classical_uniqueness_on_Icc hν
        (hu.mono hsubu) (hv.mono hsubv) (hp.mono hsubu) (hq.mono hsubv)
      · intro r hr y i
        exact hpu r ⟨hr.1, hr.2.trans_lt ht.2⟩ y i
      · intro r hr y i
        exact hpv r ⟨hr.1, hr.2.trans ht.2.le⟩ y i
      · intro r hr y i
        exact hpp r ⟨hr.1, hr.2.trans_lt ht.2⟩ y i
      · intro r hr y i
        exact hpq r hr.1 y i
      · intro r hr y
        exact hdu r ⟨hr.1.le, hr.2.trans ht.2⟩ y
      · intro r hr y
        exact hdv r hr.1.le y
      · intro r hr y
        exact hNSu r ⟨hr.1, hr.2.trans ht.2⟩ y
      · intro r hr y
        exact hNSv r hr.1 y
      · intro y
        exact (huzero y).trans (hvzero y).symm
    exact hagree t ⟨ht.1, le_rfl⟩ x

/-- THE SUPERLINEAR-GROWTH THEOREM of chapter 6, conditional on the linear-growth
repetition theorem. For every `ν > 0`, OpenAI's force `f` (the force of Corollary 10.6,
which meets the book's `PrintedForce`, i.e. conditions (8), (9)) has the property that every
class (iii-a) competitor from rest has `sup |u|/(1+|x|) = infinity` on some slab `[0,T]`, `T < 1`. -/
theorem superlinear_growth_of_linear_repetition (hLG : LinearGrowthRepetition) :
    ∀ ν : ℝ, 0 < ν → ∃ f : JustCheckin.Velocity, ForcedBreakdown.PrintedForce f ∧
      ∀ (u : JustCheckin.Velocity) (p : JustCheckin.Pressure), NSClose.LiteralSolution ν f u p →
        ∃ T : ℝ, 0 ≤ T ∧ T < 1 ∧ ∀ M : ℝ, ∃ z : JustCheckin.SpaceTime,
          0 ≤ z.2 ∧ z.2 ≤ T ∧ M * (1 + ‖z.1‖) < ‖u z‖ := by
  intro ν hν
  obtain ⟨u', p', f', K, h, hno⟩ := NavierStokes.PeriodicPaper.periodic_corollary ν hν
  have he := NavierStokes.ComparatorBridge.option_D_same_force_of_paper_candidate h hno
  have hF : ForcedBreakdown.PrintedForce (Function.uncurry (toComparator f')) :=
    (ForcedBreakdown.printed_force_iff_comparator _).mpr he.2.1
  refine ⟨Function.uncurry (toComparator f'), hF, ?_⟩
  intro u p hlit
  by_contra hcon
  push_neg at hcon
  -- periodicity on every slab before time one
  have hper : ∀ x : Space, ∀ j : Fin 3, ∀ t : ℝ, 0 ≤ t → t < 1 →
      u (x + EuclideanSpace.single j 1, t) = u (x, t) := by
    intro x j t ht0 ht1
    obtain ⟨M, hM⟩ := hcon t ht0 ht1
    exact hLG ν _ u p hν hF.smooth hF.periodic hlit M t ht0 hM (x, t) ht0 le_rfl j
  have hcont : ∀ x : Space, ContinuousOn (fun t : ℝ => u (x, t)) (Ici 0) := by
    intro x
    have hu := hlit.velocity_smooth.continuousOn
    exact hu.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨mem_univ _, ht⟩)
  have hper1 : ∀ x : Space, ∀ j : Fin 3, u (x + EuclideanSpace.single j 1, 1) = u (x, 1) := by
    intro x j
    have hc1 := (hcont (x + EuclideanSpace.single j 1)).mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)
    have hc2 := (hcont x).mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)
    have heq : EqOn (fun t : ℝ => u (x + EuclideanSpace.single j 1, t)) (fun t : ℝ => u (x, t))
        (Ico (0 : ℝ) 1) := fun t ht => hper x j t ht.1 ht.2
    have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ico (0 : ℝ) 1) := by
      rw [closure_Ico (by norm_num)]
    exact heq.of_subset_closure hc1 hc2 Ico_subset_Icc_self hcl (right_mem_Icc.2 (by norm_num))
  -- the competitor in the paper's coordinates
  have hun := NSCloseBridge.unrestricted_of_literal ν _ u p hlit
  let V : VelocityField := fromComparator (JustCheckin.StatementBridge.curryField u)
  let Q : PressureField := fromComparator (JustCheckin.StatementBridge.curryField p)
  refine excludes_slab_periodic hν (u := u') (v := V) (p := p') (q := Q) (f := f')
    h.velocity_smooth h.pressure_smooth h.velocity_periodic h.pressure_periodic
    h.zero_initial_velocity h.divergence_free h.navier_stokes h.speed_unbounded
    (fromComparator_smooth hun.1.velocity_smooth) (fromComparator_smooth hun.1.pressure_smooth)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht x i
    by_cases h1 : t < 1
    · exact hper x i t ht.1 h1
    · have : t = 1 := le_antisymm ht.2 (not_lt.mp h1)
      subst this
      exact hper1 x i
  · intro t ht x i
    exact hlit.pressure_periodic (x, t) ⟨mem_univ _, ht⟩ i
  · intro x
    exact hlit.initial_rest x
  · intro t ht x
    have hd := hlit.incompressible (x, t) ⟨mem_univ _, ht⟩
    rw [JustCheckin.StatementBridge.divergence_eq u hlit.velocity_smooth x t ht] at hd
    rw [divergence_eq]
    exact hd
  · intro t ht x
    exact comparator_equation_weak hun.1 ht x

end OriginalWording

#print axioms OriginalWording.superlinear_growth_of_linear_repetition
