/-
common-force, part A, 28 Oct 2026. GCY.
Spatial slices of a force of the printed class (5): at each time `t ≥ 0` the slice `x ↦ f x t` has
spatial derivatives bounded by the space-time derivatives in (5), so every Schwartz seminorm of the
slice decays like `(1 + t)⁻²`.
-/
import CFStartFinite

noncomputable section
open NavierStokes.Comparator Set MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap Pointwise

namespace CommonForceLVE
open CClosures

/-- The spatial derivatives of a time slice are bounded by the space-time derivatives within the
closed half-space. -/
theorem norm_iteratedFDeriv_slice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : R3 → ℝ → E} (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ici (0 : ℝ))) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ n (fun y => g y t) x‖ ≤
      ‖iteratedFDerivWithin ℝ n (↿g) (univ ×ˢ Ici (0 : ℝ)) (x, t)‖ := by
  set S : Set (R3 × ℝ) := univ ×ˢ Ici (0 : ℝ) with hS
  set a : R3 × ℝ := ((0 : R3), t) with ha
  set S' : Set (R3 × ℝ) := univ ×ˢ Ici (-t) with hS'
  set fsh : R3 × ℝ → E := fun z => (↿g) (z + a) with hfsh
  have hvadd : a +ᵥ S' = S := by
    ext z
    rw [mem_vadd_set]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : -t ≤ w.2 := hw.2
      have h2 : (a + w).2 = t + w.2 := rfl
      refine ⟨mem_univ _, ?_⟩
      show (0 : ℝ) ≤ (a + w).2
      rw [h2]; linarith
    · intro hz
      have h1 : (0 : ℝ) ≤ z.2 := hz.2
      have h2 : (z - a).2 = z.2 - t := rfl
      refine ⟨z - a, ⟨mem_univ _, ?_⟩, ?_⟩
      · show -t ≤ (z - a).2
        rw [h2]; linarith
      · show a + (z - a) = z
        abel
  have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
  have hfshC : ContDiffOn ℝ ∞ fsh S' := by
    have h1 : ContDiffOn ℝ ∞ (fun z : R3 × ℝ => z + a) S' := (contDiff_id.add contDiff_const).contDiffOn
    refine hg.comp h1 (fun z hz => ?_)
    rw [← hvadd]
    exact ⟨z, hz, by simp [vadd_eq_add, add_comm]⟩
  set L : R3 →L[ℝ] R3 × ℝ := ContinuousLinearMap.inl ℝ R3 ℝ with hL
  have hpre : L ⁻¹' S' = univ := by
    ext y
    simp [hL, hS', ht]
  have hslice : (fun y => g y t) = fsh ∘ L := by
    funext y
    simp [hfsh, hL, ha, Function.HasUncurry.uncurry]
  have hLx : L x ∈ S' := by simp [hL, hS', ht]
  have e1 := L.iteratedFDerivWithin_comp_right hfshC hU' (by rw [hpre]; exact uniqueDiffOn_univ)
    hLx (i := n) (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_univ, ← hslice] at e1
  have e2 : iteratedFDerivWithin ℝ n fsh S' (L x) =
      iteratedFDerivWithin ℝ n (↿g) S (x, t) := by
    rw [hfsh, iteratedFDerivWithin_comp_add_right, hvadd]
    simp [hL, ha]
  rw [e1, e2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
    simp [hL, Prod.norm_def]
  have hprod : ∏ _i : Fin n, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hLn
  exact mul_le_of_le_one_right (norm_nonneg _) hprod

/-- Time-decaying Schwartz bounds for the slices of a force of class (5). -/
theorem force_slice_bound {f : R3 → ℝ → R3} (h : ForceConditionDecay f) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : R3,
      (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n (fun y => f y t) x‖ ≤ C / (1 + t) ^ 2 := by
  obtain ⟨C, hC⟩ := h.decay n ((k : ℝ) + 2)
  have hC0 : 0 ≤ C := by
    have := hC 0 0 le_rfl
    simp only [norm_zero, add_zero, Real.one_rpow, div_one] at this
    exact (norm_nonneg _).trans this
  refine ⟨C, hC0, fun t ht x => ?_⟩
  have h1 := (norm_iteratedFDeriv_slice_le h.smooth ht n x).trans (hC x t ht)
  have hx : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have ht1 : 1 ≤ 1 + t := by linarith
  have hb : (1 + ‖x‖) ^ k * (1 + t) ^ 2 ≤ (1 + ‖x‖ + t) ^ ((k : ℝ) + 2) := by
    rw [Real.rpow_add (by linarith), Real.rpow_natCast, Real.rpow_two]
    apply mul_le_mul
    · exact pow_le_pow_left₀ (by linarith) (by linarith) k
    · exact pow_le_pow_left₀ (by linarith) (by linarith [norm_nonneg x]) 2
    · positivity
    · positivity
  have hpos : 0 < (1 + ‖x‖) ^ k * (1 + t) ^ 2 := by positivity
  calc (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n (fun y => f y t) x‖
      ≤ (1 + ‖x‖) ^ k * (C / (1 + ‖x‖ + t) ^ ((k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (1 + ‖x‖) ^ k * (C / ((1 + ‖x‖) ^ k * (1 + t) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_left hC0 hpos hb
    _ = C / (1 + t) ^ 2 := by
        field_simp

end CommonForceLVE

#print axioms CommonForceLVE.norm_iteratedFDeriv_slice_le
#print axioms CommonForceLVE.force_slice_bound
