/-
weak-class part, 28 Oct 2026. GCY.
(A) and (C), weak solutions on all of space with finite energy, the pressure repeating under the unit shifts
at every positive time (closure proofs, section 4, third paragraph): the pressure-free compatibility equation
still holds at the start. Proof: the pressure pairing with a gradient test is unchanged when the test is
translated by n unit steps (the pressure repeats), while the velocity terms of the momentum identity for the
translated test tend to zero (finite energy: the square of the velocity is integrable on every time slab, and
the translated test leaves every fixed ball). So the pressure pairing vanishes, and the pressure-free
argument applies. Also: the (D) witness for the degenerate readings works with one force for every viscosity.
-/
import WCMain

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace WeakClass
open CClosures JustCheckin JustCheckin.Statement NSLemmas.Targets NavierStokes.Comparator

/-- The reading: the pressure repeats under the unit shifts at every positive time. -/
def WeakPressurePeriodic (p : Pressure) : Prop :=
  ∀ z ∈ positiveDomain, ∀ j : Fin 3, p (z.1 + EuclideanSpace.single j 1, z.2) = p z

def e0 : R3 := EuclideanSpace.single 0 1

def cshift (n : ℕ) : R3 := (n : ℝ) • e0

theorem norm_cshift (n : ℕ) : ‖cshift n‖ = n := by
  simp [cshift, e0, norm_smul]

theorem p_shift {p : Pressure} (hper : WeakPressurePeriodic p) (n : ℕ) :
    ∀ z ∈ positiveDomain, p (z.1 + cshift n, z.2) = p z := by
  induction n with
  | zero => intro z _; simp [cshift]
  | succ n ih =>
    intro z hz
    have h1 : z.1 + cshift (n + 1) = (z.1 + cshift n) + e0 := by
      simp only [cshift, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
    have h2 := hper (z.1 + cshift n, z.2) ⟨mem_univ _, hz.2⟩ 0
    simp only at h2
    rw [h1, show e0 = EuclideanSpace.single 0 1 from rfl, h2]
    exact ih z hz

/-! ### Translates of a test -/

theorem gradField_shift (g : R3 → ℝ) (c : R3) :
    gradField (fun y => g (y - c)) = fun x => gradField g (x - c) := by
  funext x; simp only [gradField, fderiv_comp_sub]

theorem Dφ_shift (φ : R3 → R3) (c x : R3) (i j : Fin 3) :
    Dφ (fun y => φ (y - c)) x i j = Dφ φ (x - c) i j := by
  simp only [Dφ, fderiv_comp_sub]

theorem Lφ_shift (φ : R3 → R3) (c x : R3) : Lφ (fun y => φ (y - c)) x = Lφ φ (x - c) := by
  unfold Lφ
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (fun y => fderiv ℝ (fun y => φ (y - c)) y (EuclideanSpace.single j 1))
      = fun y => (fun w => fderiv ℝ φ w (EuclideanSpace.single j 1)) (y - c) := by
    funext y; rw [fderiv_comp_sub]
  have h := fderiv_comp_sub (𝕜 := ℝ) (f := fun w => fderiv ℝ φ w (EuclideanSpace.single j 1)) (x := x) c
  rw [e]
  exact congrArg (fun L => L (EuclideanSpace.single j 1)) h

theorem shift_zero_off (g : R3 → ℝ) (R : ℝ) (hgS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → g x = 0)
    (n : ℕ) : ∀ x, x ∉ Metric.closedBall (0 : R3) (R + n) → g (x - cshift n) = 0 := by
  intro x hx
  apply hgS
  intro h
  apply hx
  rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
  have := norm_sub_norm_le x (cshift n)
  rw [norm_cshift] at this
  linarith

/-- The time term of a gradient test vanishes for a weakly divergence-free velocity. -/
theorem A_grad_zero (u : Velocity) (hdivu : WeakDivFree u) (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) (R : ℝ)
    (hgS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → g x = 0) (ε : ℝ) (hε : 0 < ε) :
    A u (testField ε (gradField g)) = 0 := by
  have hφ := gradField_smooth g hg
  set Θ : SpaceTime → ℝ := fun w => deriv (psi ε) w.2 * g w.1 with hΘ
  have hz : ∀ w, w ∉ Metric.closedBall (0 : R3) R ×ˢ Icc ε (3 * ε) → Θ w = 0 := by
    intro w hw
    by_cases h1 : w.1 ∈ Metric.closedBall (0 : R3) R
    · have h2 : w.2 ∉ Icc ε (3 * ε) := fun h2 => hw ⟨h1, h2⟩
      simp [hΘ, deriv_psi_zero ε hε w.2 h2]
    · simp [hΘ, hgS w.1 h1]
  have hΘt : ScalarTextTest Θ :=
    ⟨((dpsi_smooth ε).comp contDiff_snd).mul (hg.comp contDiff_fst),
      HasCompactSupport.intro (slab_compact R ε) hz,
      (tsupport_sub _ _ (slab_compact R ε).isClosed hz).trans (slab_sub R ε hε)⟩
  have eA : EqOn (fun z => inner ℝ (u z) (timePartial (testField ε (gradField g)) z))
      (fun z => inner ℝ (u z) (gradient Θ z)) positiveDomain := by
    intro z hz
    simp only
    rw [testField_eq, timePartial_prod_field (psi ε) (gradField g) (psi_contDiff ε) hφ z
      (positiveDomain_sub_domain hz), hΘ,
      gradient_prod_scalar (deriv (psi ε)) g (dpsi_smooth ε) hg z (positiveDomain_sub_domain hz)]
  unfold A
  rw [setIntegral_congr_fun measurableSet_positiveDomain eA]
  exact (hdivu Θ hΘt).2

/-- The convection and viscous terms of a test field, as one averaged pairing. -/
theorem BL_eq (ν : ℝ) (f u : Velocity) (p : Pressure) (φ : R3 → R3) (hφ : ContDiff ℝ ∞ φ) (ε : ℝ)
    (hint : TestTermsIntegrable f u p (testField ε φ)) :
    B u (testField ε φ) + L ν u (testField ε φ)
      = ∫ z in positiveDomain, psi ε z.2 * pairing (Dφ φ) (Lφ φ) ν z.1 (u z) := by
  set θ := testField ε φ with hθdef
  have hdom : ∀ z ∈ positiveDomain, z ∈ domain := fun z hz => positiveDomain_sub_domain hz
  have eB : ∀ i j, EqOn (fun z => u z i * u z j * «partial» j θ z i)
      (fun z => psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j)) positiveDomain := by
    intro i j z hz
    simp only [hθdef]
    rw [testField_eq, partial_prod_field (psi ε) φ (psi_contDiff ε) hφ j z (hdom z hz)]
    simp only [Dφ, PiLp.smul_apply, smul_eq_mul]
    ring
  have eL : EqOn (fun z => inner ℝ (u z) (laplacian θ z))
      (fun z => psi ε z.2 * inner ℝ (u z) (Lφ φ z.1)) positiveDomain := by
    intro z hz
    simp only [hθdef]
    rw [testField_eq, laplacian_prod_field (psi ε) φ (psi_contDiff ε) hφ z (hdom z hz),
      inner_smul_right]
    rfl
  have hBi : ∀ i j, IntegrableOn (fun z => psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j))
      positiveDomain := fun i j => (hint.2.1 i j).congr_fun (eB i j) measurableSet_positiveDomain
  have hLi : IntegrableOn (fun z => psi ε z.2 * inner ℝ (u z) (Lφ φ z.1)) positiveDomain :=
    hint.2.2.1.congr_fun eL measurableSet_positiveDomain
  have hB : B u θ = ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ z in positiveDomain, psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j) := by
    unfold B
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact setIntegral_congr_fun measurableSet_positiveDomain (eB i j)
  have hL : L ν u θ = ν * ∫ z in positiveDomain, psi ε z.2 * inner ℝ (u z) (Lφ φ z.1) := by
    unfold L
    rw [setIntegral_congr_fun measurableSet_positiveDomain eL]
  have hpt : ∀ z : R3 × ℝ, psi ε z.2 * pairing (Dφ φ) (Lφ φ) ν z.1 (u z)
      = (∑ i : Fin 3, ∑ j : Fin 3, psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j))
        + ν * (psi ε z.2 * inner ℝ (u z) (Lφ φ z.1)) := by
    intro z
    simp only [pairing, mul_add, Finset.mul_sum]
    ring
  have hsumi : IntegrableOn (fun z : R3 × ℝ =>
      ∑ i : Fin 3, ∑ j : Fin 3, psi ε z.2 * (u z i * u z j * Dφ φ z.1 i j)) positiveDomain :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hBi i j
  simp_rw [hpt]
  rw [integral_add hsumi (hLi.const_mul ν), integral_const_mul, integral_finset_sum _
    (fun i _ => integrable_finset_sum _ fun j _ => hBi i j)]
  simp_rw [integral_finset_sum _ (fun j _ => hBi _ j)]
  rw [← hB, ← hL]

/-! ### Translation of the pressure pairing -/

theorem P_shift {p : Pressure} (hper : WeakPressurePeriodic p) (h : R3 → ℝ) (ψ : ℝ → ℝ) (n : ℕ) :
    ∫ z in positiveDomain, p z * (ψ z.2 * h (z.1 - cshift n))
      = ∫ z in positiveDomain, p z * (ψ z.2 * h z.1) := by
  have key : ∀ (F : R3 × ℝ → ℝ) (g : R3 × ℝ), ∫ x, F (x + g) = ∫ x, F x := by
    intro F g; rw [Measure.volume_eq_prod]; exact integral_add_right_eq_self F g
  rw [← integral_indicator measurableSet_positiveDomain,
    ← integral_indicator measurableSet_positiveDomain,
    ← key _ ((cshift n, (0 : ℝ)) : R3 × ℝ)]
  congr 1
  funext z
  by_cases hz : z ∈ positiveDomain
  · have hz' : z + (cshift n, (0 : ℝ)) ∈ positiveDomain := by
      refine ⟨mem_univ _, ?_⟩
      simpa using hz.2
    rw [indicator_of_mem hz', indicator_of_mem hz]
    have ez : z + (cshift n, (0 : ℝ)) = (z.1 + cshift n, z.2) := by
      ext <;> simp
    rw [ez]
    simp only [add_sub_cancel_right]
    rw [p_shift hper n z hz]
  · have hz' : z + (cshift n, (0 : ℝ)) ∉ positiveDomain := by
      intro h
      apply hz
      refine ⟨mem_univ _, ?_⟩
      simpa using h.2
    rw [indicator_of_notMem hz', indicator_of_notMem hz]

/-! ### Energy on a time slab, and the escaping tail -/

theorem energy_slab (u : Velocity) (hu2 : LocallySquareIntegrable u) (hE : WeakEnergy u) (ε : ℝ)
    (hε : 0 < ε) : IntegrableOn (fun z => ‖u z‖ ^ 2) ((univ : Set R3) ×ˢ Icc ε (3 * ε)) := by
  obtain ⟨E, hE⟩ := hE
  have hmeas : AEStronglyMeasurable (fun z => ‖u z‖ ^ 2)
      (volume.restrict ((univ : Set R3) ×ˢ Icc ε (3 * ε))) := by
    have e : (univ : Set R3) ×ˢ Icc ε (3 * ε)
        = ⋃ n : ℕ, Metric.closedBall (0 : R3) n ×ˢ Icc ε (3 * ε) := by
      ext z
      simp only [mem_prod, mem_univ, true_and, mem_iUnion, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_ge ‖z.1‖
        exact ⟨n, hn, h⟩
      · rintro ⟨n, -, h⟩; exact h
    rw [e, aestronglyMeasurable_iUnion_iff]
    intro n
    refine ((hu2 (max n (3 * ε))).mono_set ?_).aestronglyMeasurable
    exact prod_mono (Metric.closedBall_subset_closedBall (le_max_left _ _))
      (Icc_subset_Icc hε.le (le_max_right _ _))
  refine ⟨hmeas, ?_⟩
  have hprod : (volume : Measure (R3 × ℝ)).restrict ((univ : Set R3) ×ˢ Icc ε (3 * ε))
      = (volume.restrict (univ : Set R3)).prod (volume.restrict (Icc ε (3 * ε))) := by
    rw [Measure.prod_restrict]; rfl
  unfold HasFiniteIntegral
  rw [hprod] at hmeas ⊢
  rw [lintegral_prod_symm _ hmeas.enorm]
  have hin : ∀ t ∈ Icc ε (3 * ε),
      ∫⁻ x, ‖‖u (x, t)‖ ^ 2‖ₑ ∂(volume.restrict (univ : Set R3)) ≤ ENNReal.ofReal E := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le hε ht.1
    obtain ⟨hi, hlt⟩ := hE t htp
    rw [Measure.restrict_univ]
    have e1 : ∀ x, ‖‖u (x, t)‖ ^ 2‖ₑ = ENNReal.ofReal (‖u (x, t)‖ ^ 2) := fun x =>
      Real.enorm_of_nonneg (by positivity)
    simp_rw [e1]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)]
    exact ENNReal.ofReal_le_ofReal hlt.le
  calc ∫⁻ t, ∫⁻ x, ‖‖u (x, t)‖ ^ 2‖ₑ ∂(volume.restrict (univ : Set R3))
        ∂(volume.restrict (Icc ε (3 * ε)))
      ≤ ∫⁻ _t, ENNReal.ofReal E ∂(volume.restrict (Icc ε (3 * ε))) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hin))
    _ = ENNReal.ofReal E * volume (Icc ε (3 * ε)) := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

theorem tail_zero (u : Velocity) (ε R : ℝ)
    (hint : IntegrableOn (fun z => ‖u z‖ ^ 2) ((univ : Set R3) ×ˢ Icc ε (3 * ε))) :
    Tendsto (fun n : ℕ => ∫ z in Metric.closedBall (cshift n) R ×ˢ Icc ε (3 * ε), ‖u z‖ ^ 2)
      atTop (𝓝 0) := by
  set S : Set (R3 × ℝ) := (univ : Set R3) ×ˢ Icc ε (3 * ε) with hS
  set K : ℕ → Set (R3 × ℝ) := fun n => Metric.closedBall (cshift n) R ×ˢ Icc ε (3 * ε) with hK
  have hKm : ∀ n, MeasurableSet (K n) := fun n => measurableSet_closedBall.prod measurableSet_Icc
  have hKS : ∀ n, K n ⊆ S := fun n => prod_mono (subset_univ _) subset_rfl
  have e : ∀ n, ∫ z in K n, ‖u z‖ ^ 2 = ∫ z, (K n).indicator (fun z => ‖u z‖ ^ 2) z :=
    fun n => (integral_indicator (hKm n)).symm
  show Tendsto (fun n : ℕ => ∫ z in K n, ‖u z‖ ^ 2) atTop (𝓝 0)
  simp_rw [e]
  have hlim := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (R3 × ℝ)))
    (F := fun n => (K n).indicator (fun z => ‖u z‖ ^ 2)) (f := fun _ => (0 : ℝ))
    (S.indicator (fun z => ‖u z‖ ^ 2))
    (fun n => ((hint.mono_set (hKS n)).integrable_indicator (hKm n)).aestronglyMeasurable)
    (hint.integrable_indicator (MeasurableSet.univ.prod measurableSet_Icc))
    (fun n => ae_of_all _ fun z => by
      by_cases hz : z ∈ K n
      · rw [indicator_of_mem hz, indicator_of_mem (hKS n hz), Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      · rw [indicator_of_notMem hz, norm_zero]
        exact indicator_nonneg (fun z _ => by positivity) z)
    (ae_of_all _ fun z => by
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_gt (R + ‖z.1‖)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : z ∉ K n := by
        intro hz
        have h1 := hz.1
        rw [Metric.mem_closedBall, dist_eq_norm] at h1
        have h2 := norm_sub_norm_le (cshift n) z.1
        rw [norm_cshift, norm_sub_rev] at h2
        have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [indicator_of_notMem hnot])
  simpa using hlim

/-! ### The pressure pairing with a gradient test vanishes -/

theorem periodic_P_zero (ν : ℝ) (u0 : Space → Space) (u : Velocity) (p : Pressure)
    (hs : TraceWeakSolution ν (fun _ => 0) u0 u p) (hE : WeakEnergy u)
    (hper : WeakPressurePeriodic p) (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) (R : ℝ)
    (hgS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → g x = 0) (ε : ℝ) (hε : 0 < ε) :
    P p (testField ε (gradField g)) = 0 := by
  set φ := gradField g with hφdef
  have hφ : ContDiff ℝ ∞ φ := gradField_smooth g hg
  have hφS := gradField_zero g R hgS
  -- bounds for the derivatives of the test
  have hDm : Continuous (fun x => fun i j => Dφ φ x i j) :=
    continuous_pi fun i => continuous_pi fun j => Dφ_cont φ hφ i j
  obtain ⟨CD0, hCD0⟩ := bound_of_ball (fun x => fun i j => Dφ φ x i j) hDm R
    (fun x hx => by funext i j; exact Dφ_zero φ R hφS x hx i j)
  have hD : ∀ x i j, |Dφ φ x i j| ≤ max CD0 0 := by
    intro x i j
    have h1 : ‖Dφ φ x i j‖ ≤ ‖fun j => Dφ φ x i j‖ := norm_le_pi_norm (fun j => Dφ φ x i j) j
    have h2 : ‖fun j => Dφ φ x i j‖ ≤ ‖fun i j => Dφ φ x i j‖ :=
      norm_le_pi_norm (fun i j => Dφ φ x i j) i
    rw [← Real.norm_eq_abs]; linarith [hCD0 x, le_max_left CD0 0]
  obtain ⟨CL0, hCL0⟩ := bound_of_ball (Lφ φ) (Lφ_cont φ hφ) R (Lφ_zero φ R hφS)
  set CD := max CD0 0
  set CL := max CL0 0
  have hCD : 0 ≤ CD := le_max_right _ _
  have hCL : 0 ≤ CL := le_max_right _ _
  have hL : ∀ x, ‖Lφ φ x‖ ≤ CL := fun x => (hCL0 x).trans (le_max_left _ _)
  -- the velocity terms for the translated test
  have hint := energy_slab u hs.locally_square_integrable hE ε hε
  have htail := tail_zero u ε R hint
  set V : ℝ := (volume (Metric.closedBall (0 : R3) R)).toReal * (2 * ε) with hV
  have hV0 : 0 ≤ V := by positivity
  have hstep : ∀ (n : ℕ) (τ : ℝ), 0 < τ →
      |P p (testField ε (gradField g))|
        ≤ (9 * CD * (1 + 1 / τ) + |ν| * CL / τ) *
            (∫ z in Metric.closedBall (cshift n) R ×ˢ Icc ε (3 * ε), ‖u z‖ ^ 2)
          + |ν| * CL * τ * V := by
    intro n τ hτ
    set gn : R3 → ℝ := fun y => g (y - cshift n) with hgn
    have hgn_s : ContDiff ℝ ∞ gn := hg.comp (contDiff_id.sub contDiff_const)
    have hgnS := shift_zero_off g R hgS n
    have hφn : gradField gn = fun x => φ (x - cshift n) := gradField_shift g (cshift n)
    set θn := testField ε (gradField gn) with hθn
    -- the pressure pairing is unchanged by the translation
    have hPeq : P p θn = P p (testField ε φ) := by
      have hdiv : ∀ (ψ : R3 → R3), ContDiff ℝ ∞ ψ → ∀ z ∈ positiveDomain,
          divergence (testField ε ψ) z = psi ε z.2 * ∑ j : Fin 3, Dφ ψ z.1 j j := by
        intro ψ hψ z hz
        rw [testField_eq, divergence_prod_field (psi ε) ψ (psi_contDiff ε) hψ z
          (positiveDomain_sub_domain hz)]
        rfl
      have h1 : P p θn = ∫ z in positiveDomain,
          p z * (psi ε z.2 * (fun x => ∑ j : Fin 3, Dφ φ x j j) (z.1 - cshift n)) := by
        unfold P
        refine setIntegral_congr_fun measurableSet_positiveDomain (fun z hz => ?_)
        simp only
        rw [hθn, hdiv _ (gradField_smooth gn hgn_s) z hz, hφn]
        simp only [Dφ_shift]
      have h2 : P p (testField ε φ) = ∫ z in positiveDomain,
          p z * (psi ε z.2 * (fun x => ∑ j : Fin 3, Dφ φ x j j) z.1) := by
        unfold P
        refine setIntegral_congr_fun measurableSet_positiveDomain (fun z hz => ?_)
        simp only
        rw [hdiv φ hφ z hz]
      rw [h1, h2]
      exact P_shift hper (fun x => ∑ j : Fin 3, Dφ φ x j j) (psi ε) n
    -- the identity for the translated test
    obtain ⟨htt, hident⟩ := hs.momentum θn
      (testField_textTest ε hε (gradField gn) (gradField_smooth gn hgn_s) (R + n)
        (gradField_zero gn (R + n) hgnS))
    have hA := A_grad_zero u hs.divergence_free gn hgn_s (R + n) hgnS ε hε
    have hF : F (fun _ => 0) θn = 0 := by unfold F; simp
    have hBL := BL_eq ν (fun _ => 0) u p (gradField gn) (gradField_smooth gn hgn_s) ε htt
    have hPn : P p θn = -(∫ z in positiveDomain,
        psi ε z.2 * pairing (Dφ (gradField gn)) (Lφ (gradField gn)) ν z.1 (u z)) := by
      rw [← hBL]; linarith
    -- the pairing for the translated test is the original pairing at the translated point
    have hpair : ∀ z : R3 × ℝ,
        pairing (Dφ (gradField gn)) (Lφ (gradField gn)) ν z.1 (u z)
          = pairing (Dφ φ) (Lφ φ) ν (z.1 - cshift n) (u z) := by
      intro z
      simp only [pairing, hφn, Dφ_shift, Lφ_shift]
    -- the bound
    set Kn := Metric.closedBall (cshift n) R ×ˢ Icc ε (3 * ε) with hKn
    have hKnm : MeasurableSet Kn := measurableSet_closedBall.prod measurableSet_Icc
    have hKnpos : Kn ⊆ positiveDomain := fun z hz => ⟨mem_univ _, lt_of_lt_of_le hε hz.2.1⟩
    have hKnS : Kn ⊆ (univ : Set R3) ×ˢ Icc ε (3 * ε) := prod_mono (subset_univ _) subset_rfl
    set a := 9 * CD * (1 + 1 / τ) + |ν| * CL / τ with ha
    set b := |ν| * CL * τ with hb
    have hKf : volume Kn ≠ ⊤ :=
      ((isCompact_closedBall _ _).prod isCompact_Icc).measure_lt_top.ne
    have hGint : IntegrableOn (fun z => a * ‖u z‖ ^ 2 + b) Kn :=
      ((hint.mono_set hKnS).const_mul a).add (integrableOn_const hKf)
    have hbound : ∀ z ∈ positiveDomain,
        ‖psi ε z.2 * pairing (Dφ φ) (Lφ φ) ν (z.1 - cshift n) (u z)‖
          ≤ Kn.indicator (fun z => a * ‖u z‖ ^ 2 + b) z := by
      intro z hz
      by_cases hzK : z ∈ Kn
      · rw [indicator_of_mem hzK, Real.norm_eq_abs, abs_mul]
        have hpsi : |psi ε z.2| ≤ 1 := by
          rw [abs_of_nonneg (psi_nonneg ε z.2)]; exact tbump.le_one
        have hpd := pairing_diff (Dφ φ) (Lφ φ) ν (z.1 - cshift n) (u z) 0 CD CL 0 τ
          (hD _) (hL _) (by simp) hτ
        have hp0 : pairing (Dφ φ) (Lφ φ) ν (z.1 - cshift n) 0 = 0 := by simp [pairing]
        rw [hp0, sub_zero, sub_zero] at hpd
        have hpd' : |pairing (Dφ φ) (Lφ φ) ν (z.1 - cshift n) (u z)| ≤ a * ‖u z‖ ^ 2 + b := by
          have e : (9 * CD * 0 ^ 2 + |ν| * CL) * τ = b := by rw [hb]; ring
          rw [e] at hpd; linarith
        calc |psi ε z.2| * |pairing (Dφ φ) (Lφ φ) ν (z.1 - cshift n) (u z)|
            ≤ 1 * (a * ‖u z‖ ^ 2 + b) :=
              mul_le_mul hpsi hpd' (abs_nonneg _) zero_le_one
          _ = a * ‖u z‖ ^ 2 + b := one_mul _
      · rw [indicator_of_notMem hzK]
        have h0 : psi ε z.2 * pairing (Dφ φ) (Lφ φ) ν (z.1 - cshift n) (u z) = 0 := by
          by_cases h1 : z.1 ∈ Metric.closedBall (cshift n) R
          · have h2 : z.2 ∉ Icc ε (3 * ε) := fun h2 => hzK ⟨h1, h2⟩
            have : psi ε z.2 = 0 := by
              apply psi_zero ε z.2 hε
              by_contra hc
              push Not at hc
              exact h2 ⟨hc.1.le, hc.2.le⟩
            rw [this, zero_mul]
          · have h3 : z.1 - cshift n ∉ Metric.closedBall (0 : R3) R := by
              intro h
              apply h1
              rw [Metric.mem_closedBall, dist_eq_norm]
              rwa [Metric.mem_closedBall, dist_zero_right] at h
            rw [pairing_zero_off _ _ _ _ _ (fun i j => Dφ_zero φ R hφS _ h3 i j)
              (Lφ_zero φ R hφS _ h3), mul_zero]
        rw [h0, norm_zero]
    have hIle : ‖∫ z in positiveDomain,
        psi ε z.2 * pairing (Dφ φ) (Lφ φ) ν (z.1 - cshift n) (u z)‖
          ≤ ∫ z in positiveDomain, Kn.indicator (fun z => a * ‖u z‖ ^ 2 + b) z :=
      norm_integral_le_of_norm_le ((hGint.integrable_indicator hKnm).integrableOn)
        ((ae_restrict_iff' measurableSet_positiveDomain).2 (ae_of_all _ hbound))
    have hval : ∫ z in positiveDomain, Kn.indicator (fun z => a * ‖u z‖ ^ 2 + b) z
        = a * (∫ z in Kn, ‖u z‖ ^ 2) + b * V := by
      rw [setIntegral_indicator hKnm, inter_eq_right.2 hKnpos,
        integral_add ((hint.mono_set hKnS).const_mul a) (integrableOn_const hKf),
        integral_const_mul, setIntegral_const]
      have hvol : (volume Kn).toReal = V := by
        rw [hKn, Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_closedBall_center,
          Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), hV]
        ring
      simp only [smul_eq_mul, Measure.real]
      rw [hvol]; ring
    rw [← hPeq, hPn, abs_neg]
    simp_rw [hpair]
    rw [← Real.norm_eq_abs]
    calc _ ≤ _ := hIle
      _ = _ := hval
  -- conclusion
  by_contra hne
  set η := |P p (testField ε (gradField g))|
  have hη : 0 < η := abs_pos.2 hne
  set τ := η / (4 * (|ν| * CL * V + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  have hbV : |ν| * CL * τ * V < η / 2 := by
    have e : |ν| * CL * τ * V = η / 4 * (|ν| * CL * V / (|ν| * CL * V + 1)) := by
      rw [hτdef]; field_simp
    rw [e]
    have : |ν| * CL * V / (|ν| * CL * V + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  set a := 9 * CD * (1 + 1 / τ) + |ν| * CL / τ
  have hlim : Tendsto (fun n : ℕ => a * ∫ z in Metric.closedBall (cshift n) R ×ˢ Icc ε (3 * ε),
      ‖u z‖ ^ 2) atTop (𝓝 0) := by
    simpa using htail.const_mul a
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))).exists
  have := hstep n τ hτ
  linarith

/-! ### The obstruction and the statements -/

theorem periodic_pressure_obstruction (ν : ℝ) (u0 : R3 → R3) (hu0 : Continuous u0) (u : Velocity)
    (p : Pressure) (hs : TraceWeakSolution ν (fun _ => 0) u0 u p) (hE : WeakEnergy u)
    (hper : WeakPressurePeriodic p) (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) (R : ℝ)
    (hgS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → g x = 0) :
    ∫ x, pairing (Dφ (gradField g)) (Lφ (gradField g)) ν x (u0 x) = 0 :=
  limit_of_degenerate ν u0 hu0 u p hs.momentum hs.initial_trace (gradField g)
    (gradField_smooth g hg) R (gradField_zero g R hgS) fun ε hε _ =>
      ⟨A_grad_zero u hs.divergence_free g hg R hgS ε hε,
        periodic_P_zero ν u0 u p hs hE hper g hg R hgS ε hε⟩

/-- (A), weak solutions with finite energy, the pressure repeating at every positive time: NOT MET
(every viscosity). -/
theorem A_weak_periodic_pressure_not_met (ν : ℝ) :
    ¬ ClayAWeakWith ν (fun _ p => WeakPressurePeriodic p) := by
  intro h
  obtain ⟨u, p, hs, hE, hx⟩ := h primDecay primDecay_condition
  have h1 := periodic_pressure_obstruction ν primDecay primDecay_continuous u p hs hE hx gpf gpf_smooth
    (1 / 2) gpf_zero
  rw [pairing_local (gradField gpf) (gradField_zero gpf (1 / 2) gpf_zero) ν primDecay
    primDecay_local] at h1
  exact integral_pf_ne ν h1

/-- (C), the same reading: MET (zero force, every viscosity). -/
theorem C_weak_periodic_pressure_met (ν : ℝ) : ClayCWeakWith ν (fun _ p => WeakPressurePeriodic p) :=
  ⟨primDecay, fun _ _ => 0, primDecay_condition, zero_force_decay, fun ⟨u, p, hs, hE, hx⟩ => by
    have h1 := periodic_pressure_obstruction ν primDecay primDecay_continuous u p hs hE hx gpf
      gpf_smooth (1 / 2) gpf_zero
    rw [pairing_local (gradField gpf) (gradField_zero gpf (1 / 2) gpf_zero) ν primDecay
      primDecay_local] at h1
    exact integral_pf_ne ν h1⟩

/-- (D), weak solutions, a degenerate reading: one start and one force (zero) serve every viscosity. -/
theorem D_weak_degenerate_met_uniform :
    ∃ (u0 : Space → Space) (f : Space → ℝ → Space), InitialVelocityConditionPeriodic u0 ∧
      MinimalPeriodOne u0 ∧ ForceConditionPeriodic f ∧
      ∀ ν : ℝ, 0 < ν → ∀ X : Velocity → Pressure → Prop, DegenerateReading ν X →
        ¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧
          WeakVelocityPeriodic u ∧ X u p :=
  ⟨prim, fun _ _ => 0, prim_periodic_start, prim_minimal, OriginalWording.zero_force_periodic,
    fun ν hν X hX => exclude ν hν X hX WeakVelocityPeriodic prim prim_continuous (fun _ _ => rfl)⟩

end WeakClass

#print axioms WeakClass.periodic_P_zero
#print axioms WeakClass.periodic_pressure_obstruction
#print axioms WeakClass.A_weak_periodic_pressure_not_met
#print axioms WeakClass.C_weak_periodic_pressure_met
#print axioms WeakClass.D_weak_degenerate_met_uniform
