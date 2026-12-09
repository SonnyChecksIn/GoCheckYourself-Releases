import OWSuper
import NSLemmas.UnprovedTargets
import NSLemmas.FinitePeriod
import NavierStokes.PeriodicViscosityUniqueness
import NavierStokes.R3.ViscosityScaling
import NavierStokes.R3.ParabolicCalculus

/- GCY. Shift uniqueness on the N torus: target `N`.
Dilating space by n turns period n into period one at viscosity ν / n², where the
periodic uniqueness theorem applies. -/
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace
namespace NSLemmas.FinitePeriodUnique
open NavierStokes NavierStokes.ProblemStatement
open NavierStokes.ComparatorBridge (fromComparator fromComparator_smooth divergence_eq)
open NavierStokes.PeriodicUniqueness
open NavierStokesR3.ViscosityScaling

/-- Period `n` in each coordinate direction. -/
def PeriodsOn {V : Type*} (n : ℝ) (times : Set ℝ) (g : SpaceTime → V) : Prop :=
  ∀ t ∈ times, ∀ x : Space, ∀ i : Fin 3, g (t, x + n • coordinateVector i) = g (t, x)

theorem rescale_periodic {V : Type*} [SMul ℝ V] {n : ℝ} {times : Set ℝ} {g : SpaceTime → V}
    (hg : PeriodsOn n times g) (a : ℝ) : UnitSpatialPeriodsOn times (rescale a n g) := by
  intro t ht x i
  simp only [rescale, smul_add]
  rw [hg t ht]

/-- Uniqueness for two period-`n` smooth solutions with one force. -/
theorem uniqueness_on_Icc {ν a b n : ℝ} (hν : 0 < ν) (hn : 0 < n)
    {u v : VelocityField} {p q : PressureField} {f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Icc a b ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ v (Icc a b ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ p (Icc a b ×ˢ univ))
    (hq : ContDiffOn ℝ ∞ q (Icc a b ×ˢ univ))
    (hpu : PeriodsOn n (Icc a b) u) (hpv : PeriodsOn n (Icc a b) v)
    (hpp : PeriodsOn n (Icc a b) p) (hpq : PeriodsOn n (Icc a b) q)
    (hdu : ∀ t ∈ Ioo a b, ∀ x : Space, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo a b, ∀ x : Space, spatialDivergence v t x = 0)
    (hNSu : ∀ t ∈ Ioo a b, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x))
    (hNSv : ∀ t ∈ Ioo a b, ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x = f (t, x))
    (hinitial : ∀ x : Space, u (a, x) = v (a, x)) :
    ∀ t ∈ Icc a b, ∀ x : Space, u (t, x) = v (t, x) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hin0 : n⁻¹ ≠ 0 := inv_ne_zero hn0
  have hres : ∀ (w : VelocityField) (r : PressureField) (t : ℝ) (x : Space),
      NavierStokesR3.ProblemStatement.navierStokesResidual (n⁻¹ ^ 2 * ν)
        (rescale n⁻¹ n w) (rescale (n⁻¹ ^ 2) n r) t x =
      n⁻¹ • NavierStokesR3.ProblemStatement.navierStokesResidual ν w r t (n • x) := by
    intro w r t x
    have := rescale_residual ν n⁻¹ hin0 w r t x
    simpa only [inv_inv] using this
  have heq := PeriodicViscosityUniqueness.classical_uniqueness_on_Icc
    (ν := n⁻¹ ^ 2 * ν) (a := a) (b := b) (by positivity)
    (u := rescale n⁻¹ n u) (v := rescale n⁻¹ n v)
    (p := rescale (n⁻¹ ^ 2) n p) (q := rescale (n⁻¹ ^ 2) n q)
    (f := rescale n⁻¹ n f)
    (rescale_smooth_on hu _ _) (rescale_smooth_on hv _ _)
    (rescale_smooth_on hp _ _) (rescale_smooth_on hq _ _)
    (rescale_periodic hpu _) (rescale_periodic hpv _)
    (rescale_periodic hpp _) (rescale_periodic hpq _)
    (fun t ht x => by rw [rescale_divergence, hdu t ht, mul_zero])
    (fun t ht x => by rw [rescale_divergence, hdv t ht, mul_zero])
    (fun t ht x => by rw [hres, hNSu t ht]; rfl)
    (fun t ht x => by rw [hres, hNSv t ht]; rfl)
    (fun x => by simp only [rescale, hinitial])
  intro t ht y
  have h := heq t ht (n⁻¹ • y)
  simp only [rescale, smul_smul, mul_inv_cancel₀ hn0, one_smul] at h
  exact smul_right_injective _ hin0 h

/-- A spatial translate of a field. -/
def shift {V : Type*} (e : Space) (g : SpaceTime → V) : SpaceTime → V :=
  fun z => g (z.1, z.2 + e)

theorem shift_spatialDerivative (e : Space) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDerivative (shift e u) t x = spatialDerivative u t (x + e) := by
  unfold spatialDerivative shift
  exact fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : Space => u (t, y)) e

theorem shift_residual (ν : ℝ) (e : Space) (u : VelocityField) (p : PressureField)
    (t : ℝ) (x : Space) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν (shift e u) (shift e p) t x =
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t (x + e) := by
  have hL : spatialLaplacian (shift e u) t x = spatialLaplacian u t (x + e) := by
    unfold spatialLaplacian
    apply Finset.sum_congr rfl
    intro i _
    have : (fun y : Space => spatialDerivative (shift e u) t y (coordinateVector i)) =
        fun y => (fun w : Space => spatialDerivative u t w (coordinateVector i)) (y + e) := by
      funext y
      rw [shift_spatialDerivative]
    rw [this]
    exact congrArg (fun L => L (coordinateVector i))
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun w : Space =>
        spatialDerivative u t w (coordinateVector i)) e (x := x))
  have hG : pressureGradient (shift e p) t x = pressureGradient p t (x + e) := by
    unfold pressureGradient shift
    apply Finset.sum_congr rfl
    intro i _
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : Space => p (t, y)) e (x := x)
    simp only [this]
  have hA : advection (shift e u) t x = advection u t (x + e) := by
    unfold advection
    rw [shift_spatialDerivative]
    rfl
  have hT : temporalDerivative (shift e u) t x = temporalDerivative u t (x + e) := rfl
  simp only [NavierStokesR3.ProblemStatement.navierStokesResidual, hL, hG, hA, hT]

/-- Target `N`: a smooth solution from rest with velocity and pressure of period
`n` is a 1-periodic solution. -/
theorem shift_uniqueness_of_start (ν : ℝ) (f u : JustCheckin.Velocity)
    (p : JustCheckin.Pressure) (u0 : Space → Space) (n : ℕ)
    (hν : 0 < ν) (hn : 0 < n) (hf : JustCheckin.Statement.ForceAdmissible f)
    (hu0 : ∀ (x : Space) (j : Fin 3), u0 (x + EuclideanSpace.single j 1) = u0 x)
    (hs : NSLemmas.Targets.SmoothSolution ν f u0 u p)
    (hun : NSLemmas.Targets.PeriodN n u) (hpn : NSLemmas.Targets.PeriodN n p) :
    JustCheckin.Statement.Periodic u ∧ JustCheckin.Statement.Periodic p := by
  obtain ⟨hus, hps, hres, hdiv, hinit⟩ := hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hC : Comparator.NavierStokesExistenceAndSmoothness ν u0
      (JustCheckin.StatementBridge.curryField f) (JustCheckin.StatementBridge.curryField u)
      (JustCheckin.StatementBridge.curryField p) := by
    refine ⟨?_, ?_, hinit, hus, hps⟩
    · intro x t ht
      exact (JustCheckin.StatementBridge.momentum_iff ν f u p hus hps x t ht).mp
        (hres (x, t) ⟨mem_univ _, ht⟩)
    · intro x t ht
      rw [← JustCheckin.StatementBridge.divergence_eq u hus x t ht]
      exact hdiv (x, t) ⟨mem_univ _, ht⟩
  let V : VelocityField := fromComparator (JustCheckin.StatementBridge.curryField u)
  let Q : PressureField := fromComparator (JustCheckin.StatementBridge.curryField p)
  let F : VelocityField := fromComparator (JustCheckin.StatementBridge.curryField f)
  have hVs : ContDiffOn ℝ ∞ V futureDomain := fromComparator_smooth hC.velocity_smooth
  have hQs : ContDiffOn ℝ ∞ Q futureDomain := fromComparator_smooth hC.pressure_smooth
  have hNS : ∀ {t : ℝ}, 0 < t → ∀ x : Space,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν V Q t x = F (t, x) :=
    fun ht x => OriginalWording.comparator_equation_weak hC ht x
  have hdV : ∀ {t : ℝ}, 0 ≤ t → ∀ x : Space, spatialDivergence V t x = 0 := by
    intro t ht x
    have hd := hdiv (x, t) ⟨mem_univ _, ht⟩
    rw [JustCheckin.StatementBridge.divergence_eq u hus x t ht] at hd
    rw [divergence_eq]
    exact hd
  have hsmooth_shift : ∀ {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : SpaceTime → W), ContDiffOn ℝ ∞ g futureDomain → ∀ e : Space,
      ContDiffOn ℝ ∞ (shift e g) futureDomain := by
    intro W _ _ g hg e
    exact hg.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hVper : ∀ {t : ℝ}, 0 ≤ t → ∀ (x : Space) (i : Fin 3),
      V (t, x + (n : ℝ) • coordinateVector i) = V (t, x) :=
    fun {t} ht x i => hun (x, t) ⟨mem_univ _, ht⟩ i
  have hQper : ∀ {t : ℝ}, 0 ≤ t → ∀ (x : Space) (i : Fin 3),
      Q (t, x + (n : ℝ) • coordinateVector i) = Q (t, x) :=
    fun {t} ht x i => hpn (x, t) ⟨mem_univ _, ht⟩ i
  have hsub : ∀ T : ℝ, Icc 0 T ×ˢ (univ : Set Space) ⊆ futureDomain :=
    fun T z hz => ⟨hz.1.1, mem_univ _⟩
  -- velocity repeats at every unit shift
  have hshift : ∀ (j : Fin 3) (t : ℝ), 0 ≤ t → ∀ x : Space,
      V (t, x + coordinateVector j) = V (t, x) := by
    intro j t ht x
    set e : Space := coordinateVector j with he
    have hfe : ∀ {s : ℝ}, 0 ≤ s → ∀ y : Space, F (s, y + e) = F (s, y) :=
      fun {s} hs' y => hf.force_periodic (y, s) ⟨mem_univ _, hs'⟩ j
    have := uniqueness_on_Icc (a := 0) (b := t + 1) (n := n) hν hn'
      (u := shift e V) (v := V) (p := shift e Q) (q := Q) (f := F)
      ((hsmooth_shift V hVs e).mono (hsub _)) (hVs.mono (hsub _))
      ((hsmooth_shift Q hQs e).mono (hsub _)) (hQs.mono (hsub _))
      (fun s hs' y i => by
        change V (s, y + (n : ℝ) • coordinateVector i + e) = V (s, y + e)
        rw [add_right_comm]
        exact hVper hs'.1 _ i)
      (fun s hs' y i => hVper hs'.1 y i)
      (fun s hs' y i => by
        change Q (s, y + (n : ℝ) • coordinateVector i + e) = Q (s, y + e)
        rw [add_right_comm]
        exact hQper hs'.1 _ i)
      (fun s hs' y i => hQper hs'.1 y i)
      (fun s hs' y => by
        have : spatialDivergence (shift e V) s y = spatialDivergence V s (y + e) := by
          simp only [spatialDivergence, shift_spatialDerivative]
        rw [this]
        exact hdV hs'.1.le _)
      (fun s hs' y => hdV hs'.1.le y)
      (fun s hs' y => by
        rw [shift_residual, hNS hs'.1, hfe hs'.1.le])
      (fun s hs' y => hNS hs'.1 y)
      (fun y => by
        change u (y + e, 0) = u (y, 0)
        rw [hinit, hinit]
        exact hu0 y j)
    exact this t ⟨ht, by linarith⟩ x
  -- pressure: equal gradients, then the finite-period jump vanishes
  have hPgrad : ∀ (j : Fin 3) {t : ℝ}, 0 < t → ∀ x : Space,
      pressureGradient Q t (x + coordinateVector j) = pressureGradient Q t x := by
    intro j t ht x
    set e : Space := coordinateVector j with he
    have hevent : shift e V =ᶠ[nhds ((t, x))] V := by
      have hopen : Ioi (0 : ℝ) ×ˢ (univ : Set Space) ∈ nhds ((t, x)) :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩
      filter_upwards [hopen] with z hz
      exact hshift j z.1 (le_of_lt hz.1) z.2
    have h1 := NavierStokesR3.ParabolicScaling.residual_congr ν
      (u := shift e V) (v := V) (p := shift e Q) (q := shift e Q) (z := (t, x))
      hevent Filter.EventuallyEq.rfl
    have h2 : NavierStokesR3.ProblemStatement.navierStokesResidual ν V (shift e Q) t x =
        NavierStokesR3.ProblemStatement.navierStokesResidual ν V Q t x := by
      have hl : NavierStokesR3.ProblemStatement.navierStokesResidual ν (shift e V) (shift e Q) t x
          = F (t, x) := by
        rw [shift_residual, hNS ht]
        exact hf.force_periodic (x, t) ⟨mem_univ _, ht.le⟩ j
      rw [← h1, hl, hNS ht]
    have hG : pressureGradient (shift e Q) t x = pressureGradient Q t x := by
      simp only [NavierStokesR3.ProblemStatement.navierStokesResidual] at h2
      exact add_left_cancel h2
    have hG' : pressureGradient (shift e Q) t x = pressureGradient Q t (x + e) := by
      unfold pressureGradient shift
      apply Finset.sum_congr rfl
      intro i _
      have := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : Space => Q (t, y)) e (x := x)
      simp only [this]
    rw [← hG', hG]
  have hSlice : ∀ {t : ℝ}, 0 < t → Differentiable ℝ (fun x : Space => Q (t, x)) := by
    intro t ht
    have hcd : ContDiffOn ℝ ∞ (fun x : Space => Q (t, x)) univ :=
      hQs.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x _ => ⟨le_of_lt ht, mem_univ _⟩)
    exact (contDiffOn_univ.mp hcd).differentiable (by simp)
  have hQ1 : ∀ (j : Fin 3) {t : ℝ}, 0 < t → ∀ x : Space,
      Q (t, x + coordinateVector j) = Q (t, x) := by
    intro j t ht x
    have hgrad : ∀ y : Space,
        fderiv ℝ (fun w : Space => Q (t, w)) (y + coordinateVector j) =
          fderiv ℝ (fun w : Space => Q (t, w)) y := by
      intro y
      ext w
      rw [← inner_pressureGradient, ← inner_pressureGradient, hPgrad j ht y]
    have hP : Function.Periodic (fun w : Space => Q (t, w)) ((n : ℝ) • coordinateVector j) :=
      fun y => hQper ht.le y j
    exact NSLemmas.N_pressure_unit_period (fun w : Space => Q (t, w)) (coordinateVector j) n hn
      (hSlice ht) hgrad hP x
  constructor
  · intro z hz j
    exact hshift j z.2 hz.2 z.1
  · intro z hz j
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ z.2 from hz.2) with h0 | hpos
    · have hcl : ContinuousOn (fun t : ℝ => Q (t, z.1 + coordinateVector j)) (Ici (0 : ℝ)) :=
        hQs.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht => ⟨ht, mem_univ _⟩)
      have hc2 : ContinuousOn (fun t : ℝ => Q (t, z.1)) (Ici (0 : ℝ)) :=
        hQs.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht => ⟨ht, mem_univ _⟩)
      have hEq : EqOn (fun t : ℝ => Q (t, z.1 + coordinateVector j)) (fun t : ℝ => Q (t, z.1))
          (Ioi (0 : ℝ)) := fun t ht => hQ1 j ht z.1
      have hclose : Ici (0 : ℝ) ⊆ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]
      have hval := hEq.of_subset_closure hcl hc2 Ioi_subset_Ici_self hclose
        (show z.2 ∈ Ici (0 : ℝ) from hz.2)
      exact hval
    · exact hQ1 j hpos z.1

/-- Target `N`: the from-rest case. -/
theorem shift_uniqueness : NSLemmas.Targets.N := by
  intro ν f u p n hν hn hf hs hun hpn
  exact shift_uniqueness_of_start ν f u p (fun _ => 0) n hν hn hf (fun _ _ => rfl) hs hun hpn

end NSLemmas.FinitePeriodUnique

#print axioms NSLemmas.FinitePeriodUnique.shift_uniqueness_of_start
#print axioms NSLemmas.FinitePeriodUnique.shift_uniqueness
