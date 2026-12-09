/-
c-closures, 27 Oct 2026. GCY.
The ordinary printed (C), two variants of condition (7), against the book's Lean definitions of
Clay's whole-space clauses (NavierStokes.Comparator) and the Lean whole-space breakdown.

 * `printed_C_with_extra_condition`: keep the printed energy bound (7) and add ANY further condition
   on (v, p) (a pressure norm, for example): there is still no solution.
 * `printed_C_energy_inequality`: replace (7) by the usual energy inequality (imposed for almost every
   t >= 0, the energy read as a nonnegative integral): there is still no solution.
-/
import NavierStokes.ComparatorR3Theorem
import EnergyAE

noncomputable section
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal

namespace CClosures
open NavierStokes NavierStokes.ComparatorBridge

/-- Keep the printed energy bound (7) and add any further condition `Q` on the solution. -/
theorem printed_C_with_extra_condition (ν : ℝ) (hν : 0 < ν)
    (Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ∃ (u₀ : R3 → R3) (f : R3 → ℝ → R3),
      Comparator.InitialVelocityConditionDecay u₀ ∧ Comparator.ForceConditionDecay f ∧
      ¬ ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ),
          Comparator.NavierStokesExistenceAndSmoothnessRn ν u₀ f v p ∧ Q v p := by
  obtain ⟨u₀, f, h0, hf, hno⟩ := ComparatorBridge.navier_stokes_breakdown_R3 ν hν
  exact ⟨u₀, f, h0, hf, fun ⟨v, p, hs, _⟩ => hno ⟨v, p, hs⟩⟩

/-- The squared Frobenius norm of the Jacobian of `w` at `x`. -/
def frobGrad (w : R3 → R3) (x : R3) : ℝ :=
  ∑ j : Fin 3, ‖fderiv ℝ w x (EuclideanSpace.single j (1 : ℝ))‖ ^ 2

/-- The usual energy inequality, imposed for almost every `t ≥ 0`, with the energy read as a
nonnegative integral (no totalised real integral):
`E(t) + 2ν ∫₀ᵗ∫|∇v|² ≤ E(0) + 2 ∫₀ᵗ∫ f·v`, `E(t) = ∫|v(x,t)|² dx`. -/
def UsualEnergyInequality (ν : ℝ) (u₀ : R3 → R3) (f : R3 → ℝ → R3) (v : R3 → ℝ → R3) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
    (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) +
        ENNReal.ofReal (2 * ν) *
          ∫⁻ z in Ioc (0 : ℝ) t ×ˢ (univ : Set R3),
            ENNReal.ofReal (frobGrad (fun y => v y z.1) z.2)
      ≤ (∫⁻ x, ENNReal.ofReal (‖u₀ x‖ ^ 2)) +
        ENNReal.ofReal (2 * ∫ z in Ioc (0 : ℝ) t ×ˢ (univ : Set R3), inner ℝ (f z.2 z.1) (v z.2 z.1))

/-- Alternative (C), condition (7) replaced by the usual energy inequality. The solution class is
Clay's, without (7): smooth on all of space and `t ≥ 0`, equations (1)-(3). -/
theorem printed_C_energy_inequality (ν : ℝ) (hν : 0 < ν) :
    ∃ (u₀ : R3 → R3) (f : R3 → ℝ → R3),
      Comparator.InitialVelocityConditionDecay u₀ ∧ Comparator.ForceConditionDecay f ∧
      ¬ ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ),
          Comparator.NavierStokesExistenceAndSmoothness ν u₀ f v p ∧
          UsualEnergyInequality ν u₀ f v := by
  obtain ⟨u, p, f, h⟩ := R3CompactCandidate.selected_compact_candidate
  obtain ⟨K, hK, hs⟩ := h.force_support
  obtain ⟨T, hT0, hTz⟩ := h.force_time_support
  have hFd := CompactSpatialForceDecay.forceConditionDecay hK
    (rescale_smooth h.force_smooth (ν ^ 2) hν.le)
    (CompactSpatialForceDecay.rescale_supported hs (ν ^ 2) hν.le)
    (rescale_support h.force_time_support (ν ^ 2) hν)
  refine ⟨fun _ => 0, toComparator (rescaledForce ν f), zero_initial_condition_decay, hFd, ?_⟩
  rintro ⟨v, q, hbase, hineq⟩
  set F : R3 → ℝ → R3 := toComparator (rescaledForce ν f) with hF
  have hFsupp : ∀ t : ℝ, 0 ≤ t → ∀ x : R3, x ∉ K → F x t = 0 := by
    intro t ht x hx
    show ν ^ 2 • f (ν * t, x) = 0
    rw [hs (ν * t) (mul_nonneg hν.le ht) x hx, smul_zero]
  have hFtime : ∀ t : ℝ, T / ν ≤ t → ∀ x : R3, F x t = 0 := by
    intro t ht x
    show ν ^ 2 • f (ν * t, x) = 0
    rw [hTz (ν * t) (by rw [mul_comm]; exact (div_le_iff₀ hν).1 ht) x, smul_zero]
  have hvc : ContinuousOn (↿v) (univ ×ˢ Ici (0 : ℝ)) := hbase.velocity_smooth.continuousOn
  have hFc : ContinuousOn (↿F) (univ ×ˢ Ici (0 : ℝ)) := hFd.smooth.continuousOn
  -- the work integrand and its compact carrier
  set g : ℝ × R3 → ℝ := fun z => inner ℝ (F z.2 z.1) (v z.2 z.1) with hg
  set S0 : Set (ℝ × R3) := Icc 0 (T / ν) ×ˢ K with hS0
  have hS0c : IsCompact S0 := isCompact_Icc.prod hK
  have hmaps : MapsTo (fun z : ℝ × R3 => (z.2, z.1)) {z : ℝ × R3 | 0 ≤ z.1} (univ ×ˢ Ici (0 : ℝ)) :=
    fun z hz => ⟨mem_univ _, hz⟩
  have hswap : Continuous (fun z : ℝ × R3 => (z.2, z.1)) := continuous_snd.prodMk continuous_fst
  have hgc : ContinuousOn g {z : ℝ × R3 | 0 ≤ z.1} := by
    have h1 := hFc.comp hswap.continuousOn hmaps
    have h2 := hvc.comp hswap.continuousOn hmaps
    exact h1.inner h2
  have hS0sub : S0 ⊆ {z : ℝ × R3 | 0 ≤ z.1} := fun z hz => hz.1.1
  obtain ⟨M, hM⟩ := hS0c.exists_bound_of_continuousOn (hgc.mono hS0sub)
  have hz0 : ∀ z : ℝ × R3, 0 ≤ z.1 → z ∉ S0 → g z = 0 := by
    intro z hz hzS
    by_cases hzK : z.2 ∈ K
    · have hlt : T / ν < z.1 := by
        by_contra hle
        exact hzS ⟨⟨hz, not_lt.mp hle⟩, hzK⟩
      simp [hg, hFtime z.1 hlt.le z.2]
    · simp [hg, hFsupp z.1 hz z.2 hzK]
  have hfin : volume S0 < ⊤ := hS0c.measure_lt_top
  set W : ℝ := max M 0 * (volume S0).toReal with hW
  have hW0 : 0 ≤ W := by positivity
  have hwork : ∀ t : ℝ, 0 ≤ t →
      2 * ∫ z in Ioc (0 : ℝ) t ×ˢ (univ : Set R3), inner ℝ (F z.2 z.1) (v z.2 z.1) ≤ 2 * W := by
    intro t ht
    have := work_bound g S0 hfin M hM hz0 t ht
    have h2 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  -- slices are continuous
  have hcts : ∀ t : ℝ, 0 ≤ t → Continuous (fun x : R3 => v x t) := by
    intro t ht
    have h1 := hvc.comp (f := fun x : R3 => (x, t)) (s := univ)
      (continuous_id.prodMk continuous_const).continuousOn (fun x _ => ⟨mem_univ _, ht⟩)
    exact continuousOn_univ.mp h1
  have hcontt : ∀ a : R3, ContinuousOn (fun t : ℝ => v a t) (Ici (0 : ℝ)) := by
    intro a
    exact hvc.comp (f := fun t : ℝ => (a, t)) (s := Ici (0 : ℝ))
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ _, ht⟩)
  -- the energy bound for almost every t
  have hae : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      ∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2) ≤ ENNReal.ofReal (2 * W) := by
    filter_upwards [hineq, ae_restrict_mem measurableSet_Ici] with t hi ht
    have ht' : (0 : ℝ) ≤ t := ht
    calc ∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2) ≤ _ := le_self_add
      _ ≤ _ := hi
      _ ≤ ENNReal.ofReal (2 * W) := by
        have h0 : (∫⁻ x : R3, ENNReal.ofReal (‖(fun _ : R3 => (0 : R3)) x‖ ^ 2)) = 0 := by simp
        rw [h0, zero_add]
        exact ENNReal.ofReal_le_ofReal (hwork t ht')
  have hall : ∀ t : ℝ, 0 ≤ t → ∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2) ≤ ENNReal.ofReal (2 * W) := by
    refine bound_all_of_ae (μ := volume) (fun t x => ENNReal.ofReal (‖v x t‖ ^ 2)) ?_ ?_ _ hae
    · intro t ht
      exact ENNReal.measurable_ofReal.comp (((hcts t ht).norm.pow 2).measurable)
    · intro a
      exact ENNReal.continuous_ofReal.comp_continuousOn (((hcontt a).norm).pow 2)
  -- assemble Clay's condition (7)
  have hRn : Comparator.NavierStokesExistenceAndSmoothnessRn ν (fun _ => 0) F v q := by
    refine { toNavierStokesExistenceAndSmoothness := hbase, integrable := ?_,
             globally_bounded_energy := ?_ }
    · intro t ht
      have hn : Continuous (fun x : R3 => ‖v x t‖) := (hcts t ht).norm
      rw [memLp_two_iff_integrable_sq_norm hn.aestronglyMeasurable]
      refine ⟨(hn.norm.pow 2).aestronglyMeasurable, ?_⟩
      have heq : ∀ x : R3, ‖(‖‖v x t‖‖ ^ 2 : ℝ)‖ₑ = ENNReal.ofReal (‖v x t‖ ^ 2) := by
        intro x; rw [norm_norm, Real.enorm_eq_ofReal (sq_nonneg _)]
      change ∫⁻ x, ‖(‖‖v x t‖‖ ^ 2 : ℝ)‖ₑ < ⊤
      simp_rw [heq]
      exact lt_of_le_of_lt (hall t ht) ENNReal.ofReal_lt_top
    · refine ⟨2 * W + 1, fun t ht => ?_⟩
      have hn : Continuous (fun x : R3 => ‖v x t‖ ^ 2) := ((hcts t ht).norm).pow 2
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
        hn.aestronglyMeasurable]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hall t ht)
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      linarith
  exact compact_candidate_excludes_global_solution h (normalized_solution_Rn hν hRn)

end CClosures
