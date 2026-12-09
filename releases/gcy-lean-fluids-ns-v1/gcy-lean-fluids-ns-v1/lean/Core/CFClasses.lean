/-
common-force, part A, 28 Oct 2026. GCY.
The printed start class (4) and force class (5) are preserved by the time-only viscosity scaling
(for viscosity at least one).
-/
import CFScaling

noncomputable section
open NavierStokes.Comparator Set MeasureTheory
open scoped ContDiff

namespace CommonForceLVE
open CClosures

theorem startOne_class {ν : ℝ} {u₀ : R3 → R3} (h : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (startOne ν u₀) := by
  have hs : ContDiff ℝ ∞ u₀ := h.smooth
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    show divergence (fun y => ν⁻¹ • u₀ y) x = 0
    rw [divergence_smul ν⁻¹ ((hs.differentiable (by simp)) x), h.div_free x, mul_zero]
  · exact hs.const_smul ν⁻¹
  · intro m K
    obtain ⟨C, hC⟩ := h.decay m K
    refine ⟨|ν⁻¹| * C, fun x => ?_⟩
    have he : iteratedFDeriv ℝ m (startOne ν u₀) x = ν⁻¹ • iteratedFDeriv ℝ m u₀ x :=
      iteratedFDeriv_const_smul_apply (a := ν⁻¹) (f := u₀) (hs.contDiffAt.of_le (by simp))
    rw [he, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

theorem norm_timeScale_le {c : ℝ} (hc : |c| ≤ 1) : ‖timeScale c‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
  rw [timeScale_apply, one_mul, Prod.norm_def, Prod.norm_def]
  refine max_le_max le_rfl ?_
  rw [norm_mul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc)

/-- The weight comparison used for the force class. -/
theorem weight_compare {ν b b' K : ℝ} (hν : 1 ≤ ν) (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (hbb : b ≤ ν * b') (hK : 0 ≤ K) : 1 / b' ^ K ≤ ν ^ K / b ^ K := by
  have hb'0 : 0 < b' := by linarith
  have hb0 : 0 < b := by linarith
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hb'0 K) (Real.rpow_pos_of_pos hb0 K), one_mul,
    ← Real.mul_rpow (by linarith) hb'0.le]
  exact Real.rpow_le_rpow hb0.le hbb hK

theorem uniqueDiffOn_half : UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ) : Set (R3 × ℝ)) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem forceOne_class {ν : ℝ} (hν : 1 ≤ ν) {f : R3 → ℝ → R3} (h : ForceConditionDecay f) :
    ForceConditionDecay (forceOne ν f) := by
  have hν0 : 0 < ν := by linarith
  have hsm : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ici (0 : ℝ)) := h.smooth
  refine ⟨⟨smooth_scaled hsm (inv_nonneg.2 hν0.le) ((ν ^ 2)⁻¹)⟩, ?_⟩
  intro m K
  set S : Set (R3 × ℝ) := univ ×ˢ Ici (0 : ℝ) with hS
  set K' : ℝ := max K 0 with hK'
  obtain ⟨C, hC⟩ := h.decay m K'
  have hC0 : 0 ≤ C := by
    have := hC 0 0 le_rfl
    simp only [norm_zero, add_zero, Real.one_rpow, div_one] at this
    exact (norm_nonneg _).trans this
  refine ⟨(ν ^ 2)⁻¹ * C * ν ^ K', fun x t ht => ?_⟩
  set g : R3 × ℝ →L[ℝ] R3 × ℝ := timeScale ν⁻¹ with hg
  have hpre : g ⁻¹' S = S := timeScale_preimage (inv_pos.2 hν0)
  have hxt : (x, t) ∈ S := by simp [hS, ht]
  have hgx : g (x, t) ∈ S := timeScale_mapsTo (inv_nonneg.2 hν0.le) hxt
  have hfun : (↿(forceOne ν f)) = (ν ^ 2)⁻¹ • ((↿f) ∘ g) := by
    funext z
    simp [forceOne, hg, Function.HasUncurry.uncurry]
  have hcomp : ContDiffOn ℝ ∞ ((↿f) ∘ g) S :=
    hsm.comp g.contDiff.contDiffOn (timeScale_mapsTo (inv_nonneg.2 hν0.le))
  have e1 : iteratedFDerivWithin ℝ m (↿(forceOne ν f)) S (x, t) =
      (ν ^ 2)⁻¹ • iteratedFDerivWithin ℝ m ((↿f) ∘ g) S (x, t) := by
    rw [hfun]
    exact iteratedFDerivWithin_const_smul_apply
      ((hcomp (x, t) hxt).of_le (by exact_mod_cast le_top)) uniqueDiffOn_half hxt
  have e2 : iteratedFDerivWithin ℝ m ((↿f) ∘ g) S (x, t) =
      (iteratedFDerivWithin ℝ m (↿f) S (g (x, t))).compContinuousLinearMap (fun _ => g) := by
    have := g.iteratedFDerivWithin_comp_right hsm uniqueDiffOn_half
      (by rw [hpre]; exact uniqueDiffOn_half) hgx (i := m) (by exact_mod_cast le_top)
    rwa [hpre] at this
  have hgn : ‖g‖ ≤ 1 := by
    apply norm_timeScale_le
    rw [abs_of_pos (inv_pos.2 hν0)]
    exact inv_le_one_of_one_le₀ hν
  have hgx' : g (x, t) = (x, ν⁻¹ * t) := timeScale_apply _ _
  have hb : 1 ≤ 1 + ‖x‖ + t := by linarith [norm_nonneg x]
  have hb' : 1 ≤ 1 + ‖x‖ + ν⁻¹ * t := by
    have := mul_nonneg (inv_nonneg.2 hν0.le) ht
    linarith [norm_nonneg x]
  have hbb : 1 + ‖x‖ + t ≤ ν * (1 + ‖x‖ + ν⁻¹ * t) := by
    rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hν0.ne', one_mul, mul_one]
    nlinarith [norm_nonneg x]
  have hbound := hC x (ν⁻¹ * t) (mul_nonneg (inv_nonneg.2 hν0.le) ht)
  rw [e1, e2, norm_smul, hgx']
  have hprod : ∏ _i : Fin m, ‖g‖ ≤ 1 := by
    rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hgn
  have hn1 : ‖(iteratedFDerivWithin ℝ m (↿f) S (x, ν⁻¹ * t)).compContinuousLinearMap
      (fun _ => g)‖ ≤ ‖iteratedFDerivWithin ℝ m (↿f) S (x, ν⁻¹ * t)‖ := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  have hw := weight_compare hν hb hb' hbb (le_max_right K 0)
  have hKK : (1 + ‖x‖ + t) ^ K ≤ (1 + ‖x‖ + t) ^ K' :=
    Real.rpow_le_rpow_of_exponent_le hb (le_max_left K 0)
  have hpos : 0 < (1 + ‖x‖ + t) ^ K := Real.rpow_pos_of_pos (by linarith) K
  have hinv : 1 / (1 + ‖x‖ + t) ^ K' ≤ 1 / (1 + ‖x‖ + t) ^ K :=
    one_div_le_one_div_of_le hpos hKK
  have hν2 : 0 ≤ (ν ^ 2)⁻¹ := by positivity
  have hνK : 0 ≤ ν ^ K' := Real.rpow_nonneg hν0.le _
  calc ‖(ν ^ 2)⁻¹‖ * ‖(iteratedFDerivWithin ℝ m (↿f) S (x, ν⁻¹ * t)).compContinuousLinearMap
        (fun _ => g)‖
      ≤ (ν ^ 2)⁻¹ * (C / (1 + ‖x‖ + ν⁻¹ * t) ^ K') := by
        rw [Real.norm_eq_abs, abs_of_nonneg hν2]
        exact mul_le_mul_of_nonneg_left (hn1.trans hbound) hν2
    _ = (ν ^ 2)⁻¹ * C * (1 / (1 + ‖x‖ + ν⁻¹ * t) ^ K') := by ring
    _ ≤ (ν ^ 2)⁻¹ * C * (ν ^ K' / (1 + ‖x‖ + t) ^ K') :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg hν2 hC0)
    _ = (ν ^ 2)⁻¹ * C * ν ^ K' * (1 / (1 + ‖x‖ + t) ^ K') := by ring
    _ ≤ (ν ^ 2)⁻¹ * C * ν ^ K' * (1 / (1 + ‖x‖ + t) ^ K) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg (mul_nonneg hν2 hC0) hνK)
    _ = (ν ^ 2)⁻¹ * C * ν ^ K' / (1 + ‖x‖ + t) ^ K := by ring

end CommonForceLVE

#print axioms CommonForceLVE.startOne_class
#print axioms CommonForceLVE.forceOne_class
