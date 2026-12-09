/-
common-force, part A, 28 Oct 2026. GCY.
For a force of the printed class (5): each component of each time slice `x ↦ f x t` (t ≥ 0) is a
Schwartz function whose Schwartz seminorms decay like `(1 + t)⁻²`; hence its Fourier transform is
integrable and square integrable (so the slice size is genuine, not a junk value), and the slice
size obeys `fsize (f · t) ≤ M / (1 + t)²`.
-/
import CFForceSlice

noncomputable section
open NavierStokes.Comparator Set MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap NNReal

namespace CommonForceLVE
open CClosures

theorem decay_of_weighted {D C b : ℝ} (hb : 1 ≤ b) (k : ℕ) {K : ℝ} (hK : K ≤ k) (hC : 0 ≤ C)
    (h : b ^ k * D ≤ C) : D ≤ C / b ^ K := by
  have hb0 : 0 < b := by linarith
  have h1 : D ≤ C / b ^ k := by
    rw [le_div_iff₀ (pow_pos hb0 k), mul_comm]; exact h
  have h2 : b ^ K ≤ b ^ k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hb hK
  exact h1.trans (div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hb0 K) h2)

/-- Each spatial slice of a force of class (5) has derivatives of every polynomial decay. -/
theorem slice_decay {f : R3 → ℝ → R3} (h : ForceConditionDecay f) {t : ℝ} (ht : 0 ≤ t) :
    ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m (fun y => f y t) x‖ ≤ C / (1 + ‖x‖) ^ K := by
  intro m K
  obtain ⟨C, hC0, hC⟩ := force_slice_bound h (Nat.ceil K) m
  refine ⟨C, fun x => ?_⟩
  have hx : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have ht1 : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith)
  have h1 := hC t ht x
  have h2 : C / (1 + t) ^ 2 ≤ C := div_le_self hC0 ht1
  exact decay_of_weighted hx (Nat.ceil K) (Nat.le_ceil K) hC0 (h1.trans h2)

/-- The `i`-th complex component of the slice at time `t ≥ 0`, as a Schwartz function. -/
def sliceCpt {f : R3 → ℝ → R3} (h : ForceConditionDecay f) {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    𝓢(R3, ℂ) :=
  schwartzCpt (fun y => f y t) (slice_space h.smooth ht) (slice_decay h ht) i

/-- Every Schwartz seminorm of the slice components decays like `(1 + t)⁻²`. -/
theorem sliceCpt_seminorm {f : R3 → ℝ → R3} (h : ForceConditionDecay f) (i : Fin 3) (k n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t,
      SchwartzMap.seminorm ℂ k n (sliceCpt h ht i) ≤ B / (1 + t) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := force_slice_bound h k n
  refine ⟨‖cptL i‖ * C, mul_nonneg (norm_nonneg _) hC0, fun t ht => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) (fun x => ?_)
  have e : (⇑(sliceCpt h ht i)) = cptL i ∘ (fun y => f y t) := by
    rw [← cpt_eq_comp]; rfl
  rw [e]
  have h1 : ‖iteratedFDeriv ℝ n (cptL i ∘ fun y => f y t) x‖ ≤
      ‖cptL i‖ * ‖iteratedFDeriv ℝ n (fun y => f y t) x‖ :=
    (cptL i).norm_iteratedFDeriv_comp_left (slice_space h.smooth ht).contDiffAt
      (by exact_mod_cast le_top)
  have hxk : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (cptL i ∘ fun y => f y t) x‖
      ≤ (1 + ‖x‖) ^ k * (‖cptL i‖ * ‖iteratedFDeriv ℝ n (fun y => f y t) x‖) :=
        mul_le_mul hxk h1 (norm_nonneg _) (by positivity)
    _ = ‖cptL i‖ * ((1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n (fun y => f y t) x‖) := by ring
    _ ≤ ‖cptL i‖ * (C / (1 + t) ^ 2) := mul_le_mul_of_nonneg_left (hC t ht x) (norm_nonneg _)
    _ = ‖cptL i‖ * C / (1 + t) ^ 2 := by ring

/-- The Schwartz seminorms as a plain family. -/
def sw (m : ℕ × ℕ) : Seminorm ℂ 𝓢(R3, ℂ) := SchwartzMap.seminorm ℂ m.1 m.2

/-- One continuous seminorm composed with the Fourier transform is controlled by finitely many
Schwartz seminorms. -/
theorem fourier_seminorm_bound (k : ℕ) :
    ∃ s : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓢(R3, ℂ),
      SchwartzMap.seminorm ℂ k 0 (SchwartzMap.fourierTransformCLM ℂ φ) ≤ C * (s.sup sw) φ := by
  set T : 𝓢(R3, ℂ) →L[ℂ] 𝓢(R3, ℂ) := SchwartzMap.fourierTransformCLM ℂ with hT
  set q : Seminorm ℂ 𝓢(R3, ℂ) := (SchwartzMap.seminorm ℂ k 0).comp T.toLinearMap with hq
  have hcont : Continuous q :=
    ((schwartz_withSeminorms ℂ R3 ℂ).continuous_seminorm (k, 0)).comp T.continuous
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ R3 ℂ) q hcont
  refine ⟨s, (C : ℝ), C.2, fun φ => ?_⟩
  have h1 : q φ ≤ (C • s.sup (schwartzSeminormFamily ℂ R3 ℂ)) φ := hC φ
  rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at h1
  exact h1

/-- The Fourier transform on Schwartz space is controlled by finitely many seminorms: a uniform
decay bound `(1 + ‖ξ‖)⁴ |𝓕 φ ξ| ≤ C · (finite sup of seminorms of φ)`. -/
theorem fourier_weighted_bound :
    ∃ s : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(R3, ℂ)) (ξ : R3),
      (1 + ‖ξ‖) ^ 4 * ‖𝓕 (⇑φ) ξ‖ ≤ C * (s.sup sw) φ := by
  obtain ⟨s0, C0, hC00, hC0⟩ := fourier_seminorm_bound 0
  obtain ⟨s4, C4, hC40, hC4⟩ := fourier_seminorm_bound 4
  refine ⟨s0 ∪ s4, 8 * (C0 + C4), by positivity, fun φ ξ => ?_⟩
  set T := SchwartzMap.fourierTransformCLM ℂ φ with hT
  have e : 𝓕 (⇑φ) = ⇑T := fourier_eq_clm φ
  rw [e]
  have a0 : ‖T ξ‖ ≤ SchwartzMap.seminorm ℂ 0 0 T := by
    have := SchwartzMap.norm_pow_mul_le_seminorm ℂ T 0 ξ
    simpa using this
  have a4 : ‖ξ‖ ^ 4 * ‖T ξ‖ ≤ SchwartzMap.seminorm ℂ 4 0 T :=
    SchwartzMap.norm_pow_mul_le_seminorm ℂ T 4 ξ
  have m0 : (s0.sup sw) φ ≤ ((s0 ∪ s4).sup sw) φ :=
    Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_left) φ
  have m4 : (s4.sup sw) φ ≤ ((s0 ∪ s4).sup sw) φ :=
    Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_right) φ
  have hconv : (1 + ‖ξ‖) ^ 4 ≤ 8 * (1 + ‖ξ‖ ^ 4) := by
    have hx := norm_nonneg ξ
    nlinarith [sq_nonneg (‖ξ‖ - 1), sq_nonneg (‖ξ‖ ^ 2 - 1), sq_nonneg (‖ξ‖ ^ 2 - ‖ξ‖),
      mul_nonneg hx (sq_nonneg (‖ξ‖ - 1)), mul_nonneg (mul_nonneg hx hx) (sq_nonneg (‖ξ‖ - 1))]
  have hsup0 : 0 ≤ ((s0 ∪ s4).sup sw) φ := apply_nonneg _ _
  calc (1 + ‖ξ‖) ^ 4 * ‖T ξ‖ ≤ 8 * (1 + ‖ξ‖ ^ 4) * ‖T ξ‖ :=
        mul_le_mul_of_nonneg_right hconv (norm_nonneg _)
    _ = 8 * (‖T ξ‖ + ‖ξ‖ ^ 4 * ‖T ξ‖) := by ring
    _ ≤ 8 * (C0 * (s0.sup sw) φ + C4 * (s4.sup sw) φ) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (a0.trans (hC0 φ)) (a4.trans (hC4 φ)))
          (by norm_num)
    _ ≤ 8 * (C0 * ((s0 ∪ s4).sup sw) φ + C4 * ((s0 ∪ s4).sup sw) φ) := by
        gcongr
    _ = 8 * (C0 + C4) * ((s0 ∪ s4).sup sw) φ := by ring

/-- Uniform Fourier decay of the slice components. -/
theorem slice_fourier_bound {f : R3 → ℝ → R3} (h : ForceConditionDecay f) (i : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ∀ ξ : R3,
      ‖𝓕 (cpt (fun y => f y t) i) ξ‖ ≤ B / (1 + t) ^ 2 * (1 + ‖ξ‖) ^ (-(4 : ℝ)) := by
  obtain ⟨s, C, hC0, hC⟩ := fourier_weighted_bound
  have hb := fun j : ℕ × ℕ => sliceCpt_seminorm h i j.1 j.2
  choose Bf hBf0 hBf using hb
  set B0 : ℝ := ∑ j ∈ s, Bf j with hB0
  have hB00 : 0 ≤ B0 := Finset.sum_nonneg (fun j _ => hBf0 j)
  refine ⟨C * B0, mul_nonneg hC0 hB00, fun t ht ξ => ?_⟩
  set φ := sliceCpt h ht i
  have hsup : (s.sup sw) φ ≤ B0 / (1 + t) ^ 2 := by
    apply Seminorm.finset_sup_apply_le (by positivity)
    intro j hj
    refine (hBf j t ht).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.single_le_sum (fun j _ => hBf0 j) hj
  have e : (⇑φ : R3 → ℂ) = cpt (fun y => f y t) i := rfl
  have h1 := hC φ ξ
  rw [e] at h1
  have hpos : 0 < (1 + ‖ξ‖) ^ 4 := by positivity
  have hw : (1 + ‖ξ‖) ^ (-(4 : ℝ)) = 1 / (1 + ‖ξ‖) ^ 4 := by
    rw [Real.rpow_neg (by positivity), one_div]
    norm_cast
  rw [hw]
  have h1' : ‖𝓕 (cpt (fun y => f y t) i) ξ‖ ≤ C * (s.sup sw) φ / (1 + ‖ξ‖) ^ 4 := by
    rw [le_div_iff₀ hpos, mul_comm]; exact h1
  refine h1'.trans ?_
  rw [mul_one_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  calc C * (s.sup sw) φ ≤ C * (B0 / (1 + t) ^ 2) := mul_le_mul_of_nonneg_left hsup hC0
    _ = C * B0 / (1 + t) ^ 2 := by ring

theorem integrable_weight4 : Integrable (fun ξ : R3 => (1 + ‖ξ‖) ^ (-(4 : ℝ))) :=
  integrable_one_add_norm (by norm_num)

/-- Honesty of the size, force side: the slice components have integrable Fourier transforms. -/
theorem slice_fourier_integrable {f : R3 → ℝ → R3} (h : ForceConditionDecay f) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin 3) : Integrable (fun ξ => ‖𝓕 (cpt (fun y => f y t) i) ξ‖) := by
  have e : 𝓕 (cpt (fun y => f y t) i) =
      ⇑(SchwartzMap.fourierTransformCLM ℂ (sliceCpt h ht i)) := fourier_eq_clm (sliceCpt h ht i)
  rw [e]
  exact (SchwartzMap.integrable _).norm

/-- Honesty of the size, force side: square integrability and Plancherel for the slices. -/
theorem slice_fourier_sq {f : R3 → ℝ → R3} (h : ForceConditionDecay f) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 3) : Integrable (fun ξ => ‖𝓕 (cpt (fun y => f y t) i) ξ‖ ^ 2) ∧
      ∫ ξ, ‖𝓕 (cpt (fun y => f y t) i) ξ‖ ^ 2 = ∫ x, ‖cpt (fun y => f y t) i x‖ ^ 2 := by
  set φ := sliceCpt h ht i
  have e : 𝓕 (cpt (fun y => f y t) i) = ⇑(SchwartzMap.fourierTransformCLM ℂ φ) :=
    fourier_eq_clm φ
  rw [e]
  exact ⟨(SchwartzMap.memLp (SchwartzMap.fourierTransformCLM ℂ φ) 2).integrable_norm_pow
    (by norm_num), plancherel_clm φ⟩

/-- The slice size of a force of class (5) decays like `(1 + t)⁻²`. -/
theorem force_fsize_bound {f : R3 → ℝ → R3} (h : ForceConditionDecay f) :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → fsize (fun x => f x t) ≤ M / (1 + t) ^ 2 := by
  have hF := fun i : Fin 3 => slice_fourier_bound h i
  choose B hB0 hB using hF
  obtain ⟨C2, hC20, hC2⟩ := force_slice_bound h 2 0
  set I4 : ℝ := ∫ ξ : R3, (1 + ‖ξ‖) ^ (-(4 : ℝ)) with hI4
  have hI40 : 0 ≤ I4 := integral_nonneg (fun ξ => by positivity)
  refine ⟨∑ i : Fin 3, (B i * I4 + ‖cptL i‖ * C2 * Real.sqrt I4), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := ht.le
  have hT : 0 < (1 + t) ^ 2 := by positivity
  unfold fsize
  rw [Finset.sum_div]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [add_div]
  refine add_le_add ?_ ?_
  · -- the L¹ part
    have hle : ∀ ξ, ‖𝓕 (cpt (fun y => f y t) i) ξ‖ ≤ B i / (1 + t) ^ 2 * (1 + ‖ξ‖) ^ (-(4 : ℝ)) :=
      hB i t ht0
    calc (∫ ξ, ‖𝓕 (cpt (fun y => f y t) i) ξ‖)
        ≤ ∫ ξ, B i / (1 + t) ^ 2 * (1 + ‖ξ‖) ^ (-(4 : ℝ)) :=
          integral_mono (slice_fourier_integrable h ht0 i)
            (integrable_weight4.const_mul _) hle
      _ = B i * I4 / (1 + t) ^ 2 := by
          rw [integral_const_mul, ← hI4]; ring
  · -- the L² part, by Plancherel
    rw [(slice_fourier_sq h ht0 i).2]
    have hpt : ∀ x, ‖cpt (fun y => f y t) i x‖ ^ 2 ≤
        (‖cptL i‖ * C2 / (1 + t) ^ 2) ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
      intro x
      have hx : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      have h1 : ‖cpt (fun y => f y t) i x‖ ≤ ‖cptL i‖ * ‖f x t‖ := by
        rw [cpt_eq_comp]
        exact (cptL i).le_opNorm _
      have h2 := hC2 t ht0 x
      rw [norm_iteratedFDeriv_zero] at h2
      have h3 : ‖f x t‖ ≤ C2 / (1 + t) ^ 2 / (1 + ‖x‖) ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm]; exact h2
      have h4 : ‖cpt (fun y => f y t) i x‖ ≤ ‖cptL i‖ * C2 / (1 + t) ^ 2 / (1 + ‖x‖) ^ 2 := by
        refine h1.trans ?_
        calc ‖cptL i‖ * ‖f x t‖ ≤ ‖cptL i‖ * (C2 / (1 + t) ^ 2 / (1 + ‖x‖) ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = ‖cptL i‖ * C2 / (1 + t) ^ 2 / (1 + ‖x‖) ^ 2 := by ring
      have hw : (1 + ‖x‖) ^ (-(4 : ℝ)) = 1 / ((1 + ‖x‖) ^ 2) ^ 2 := by
        rw [Real.rpow_neg hx.le, one_div, ← pow_mul]
        norm_cast
      rw [hw]
      calc ‖cpt (fun y => f y t) i x‖ ^ 2
          ≤ (‖cptL i‖ * C2 / (1 + t) ^ 2 / (1 + ‖x‖) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h4 2
        _ = (‖cptL i‖ * C2 / (1 + t) ^ 2) ^ 2 * (1 / ((1 + ‖x‖) ^ 2) ^ 2) := by
            field_simp
    have hint : Integrable (fun x => ‖cpt (fun y => f y t) i x‖ ^ 2) := by
      have := (slice_fourier_sq h ht0 i)
      exact ((SchwartzMap.memLp (sliceCpt h ht0 i) 2).integrable_norm_pow (by norm_num))
    calc Real.sqrt (∫ x, ‖cpt (fun y => f y t) i x‖ ^ 2)
        ≤ Real.sqrt (∫ x, (‖cptL i‖ * C2 / (1 + t) ^ 2) ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))) :=
          Real.sqrt_le_sqrt (integral_mono hint (integrable_weight4.const_mul _) hpt)
      _ = ‖cptL i‖ * C2 / (1 + t) ^ 2 * Real.sqrt I4 := by
          rw [integral_const_mul, ← hI4, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (by positivity)]
      _ = ‖cptL i‖ * C2 * Real.sqrt I4 / (1 + t) ^ 2 := by ring

end CommonForceLVE

#print axioms CommonForceLVE.slice_fourier_integrable
#print axioms CommonForceLVE.slice_fourier_sq
#print axioms CommonForceLVE.force_fsize_bound
