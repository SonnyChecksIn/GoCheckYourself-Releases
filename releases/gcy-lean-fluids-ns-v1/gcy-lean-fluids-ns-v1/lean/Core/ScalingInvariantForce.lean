/-
common-force research part, 28 Oct 2026. GCY.

No nonzero force in Clay's whole-space force class (5) (the comparator's `ForceConditionDecay`)
is invariant under a nontrivial scaling `f x t = c • f (β • x) (γ * t)`, `(β, γ) ≠ (1, 1)`.
Only the order-0 part of the decay condition is used, plus continuity.

For the Navier–Stokes scalings (`c = α² β`, `γ = α β`), invariance would carry solutions at
viscosity `ν` to solutions at viscosity `ν α / β` with the SAME force; the theorem rules this out.
-/
import NavierStokes.ComparatorDefinitions

noncomputable section
open NavierStokes.Comparator Set Filter Topology
open scoped ContDiff

namespace CommonForceScaling

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The order-0 decay bound of class (5), with natural-number powers. -/
theorem size_bound {f : E3 → ℝ → E3} (hf : ForceConditionDecay f) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, ∀ t : ℝ, 0 ≤ t → ‖f x t‖ ≤ C / (1 + ‖x‖ + t) ^ K := by
  obtain ⟨C, hC⟩ := hf.decay 0 (K : ℝ)
  have hC' : ∀ x : E3, ∀ t : ℝ, 0 ≤ t → ‖f x t‖ ≤ C / (1 + ‖x‖ + t) ^ K := by
    intro x t ht
    have h := hC x t ht
    rw [norm_iteratedFDerivWithin_zero, Real.rpow_natCast] at h
    exact h
  refine ⟨C, ?_, hC'⟩
  have h0 := hC' 0 0 le_rfl
  simp at h0
  linarith [norm_nonneg (f 0 0)]

/-- Iterating the scaling relation. -/
theorem iterate_rel {f : E3 → ℝ → E3} {c β γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ x t, 0 ≤ t → f x t = c • f (β • x) (γ * t)) :
    ∀ n : ℕ, ∀ x t, 0 ≤ t → f x t = c ^ n • f ((β ^ n) • x) (γ ^ n * t) := by
  intro n
  induction n with
  | zero => intro x t _; simp
  | succ n ih =>
    intro x t ht
    rw [ih x t ht, h _ _ (mul_nonneg (pow_nonneg hγ n) ht)]
    simp only [smul_smul]
    have e1 : c ^ (n + 1) = c ^ n * c := pow_succ c n
    have e2 : β ^ (n + 1) = β * β ^ n := pow_succ' β n
    have e3 : γ ^ (n + 1) * t = γ * (γ ^ n * t) := by ring
    rw [e1, e2, e3]

/-- The scaling relation for the inverse scaling. -/
theorem inv_rel {f : E3 → ℝ → E3} {c β γ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hγ : 0 < γ)
    (h : ∀ x t, 0 ≤ t → f x t = c • f (β • x) (γ * t)) :
    ∀ x t, 0 ≤ t → f x t = c⁻¹ • f (β⁻¹ • x) (γ⁻¹ * t) := by
  intro x t ht
  have hh := h (β⁻¹ • x) (γ⁻¹ * t) (mul_nonneg (inv_nonneg.2 hγ.le) ht)
  rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ hγ.ne',
    one_mul] at hh
  rw [hh, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- A geometric sequence beats any fixed power. -/
theorem kill {v c r d : ℝ} (hc : 0 < c) (hr : 1 < r) (hd : 0 < d)
    (hv : ∀ K : ℕ, ∃ C : ℝ, ∀ n : ℕ, v ≤ c ^ n * (C / (r ^ n * d) ^ K)) : v ≤ 0 := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt c hr
  obtain ⟨C, hC⟩ := hv K
  have hr0 : 0 < r := by linarith
  have hrK : 0 < r ^ K := pow_pos hr0 K
  have hq0 : 0 ≤ c / r ^ K := by positivity
  have hq1 : c / r ^ K < 1 := (div_lt_one hrK).2 hK
  have hlim : Tendsto (fun n : ℕ => C / d ^ K * (c / r ^ K) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (C / d ^ K)
  refine ge_of_tendsto' hlim (fun n => ?_)
  have hrn : 0 < r ^ n := pow_pos hr0 n
  have heq : c ^ n * (C / (r ^ n * d) ^ K) = C / d ^ K * (c / r ^ K) ^ n := by
    rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm n K]
    field_simp
  linarith [hC n, heq]

/-- Expanding in space (`β > 1`) forces `f x t = 0` at every `x ≠ 0`. -/
theorem zero_of_space_expand {f : E3 → ℝ → E3} (hf : ForceConditionDecay f) {c β γ : ℝ}
    (hc : 0 < c) (hβ : 1 < β) (hγ : 0 < γ)
    (h : ∀ x t, 0 ≤ t → f x t = c • f (β • x) (γ * t))
    (x : E3) (hx : x ≠ 0) (t : ℝ) (ht : 0 ≤ t) : f x t = 0 := by
  have key : ‖f x t‖ ≤ 0 := by
    apply kill hc hβ (norm_pos_iff.2 hx)
    intro K
    obtain ⟨C, hC0, hC⟩ := size_bound hf K
    refine ⟨C, fun n => ?_⟩
    have hn := iterate_rel hγ.le h n x t ht
    have htn : 0 ≤ γ ^ n * t := mul_nonneg (pow_nonneg hγ.le n) ht
    have hb := hC (β ^ n • x) (γ ^ n * t) htn
    have hβn : 0 < β ^ n := pow_pos (by linarith) n
    rw [hn, norm_smul, Real.norm_of_nonneg (pow_nonneg hc.le n)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le n)
    refine hb.trans ?_
    rw [norm_smul, Real.norm_of_nonneg hβn.le]
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hle : β ^ n * ‖x‖ ≤ 1 + β ^ n * ‖x‖ + γ ^ n * t := by linarith
    have hpos : 0 < (β ^ n * ‖x‖) ^ K := by positivity
    exact div_le_div_of_nonneg_left hC0 hpos (pow_le_pow_left₀ (by positivity) hle K)
  exact norm_le_zero_iff.1 key

/-- Expanding in time (`γ > 1`) forces `f x t = 0` at every `t > 0`. -/
theorem zero_of_time_expand {f : E3 → ℝ → E3} (hf : ForceConditionDecay f) {c β γ : ℝ}
    (hc : 0 < c) (hγ : 1 < γ)
    (h : ∀ x t, 0 ≤ t → f x t = c • f (β • x) (γ * t))
    (x : E3) (t : ℝ) (ht : 0 < t) : f x t = 0 := by
  have hγ0 : 0 < γ := by linarith
  have key : ‖f x t‖ ≤ 0 := by
    apply kill hc hγ ht
    intro K
    obtain ⟨C, hC0, hC⟩ := size_bound hf K
    refine ⟨C, fun n => ?_⟩
    have hn := iterate_rel hγ0.le h n x t ht.le
    have hγn : 0 < γ ^ n := pow_pos hγ0 n
    have htn : 0 ≤ γ ^ n * t := mul_nonneg hγn.le ht.le
    have hb := hC (β ^ n • x) (γ ^ n * t) htn
    rw [hn, norm_smul, Real.norm_of_nonneg (pow_nonneg hc.le n)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le n)
    refine hb.trans ?_
    have hle : γ ^ n * t ≤ 1 + ‖β ^ n • x‖ + γ ^ n * t := by
      linarith [norm_nonneg (β ^ n • x)]
    have hpos : 0 < (γ ^ n * t) ^ K := by positivity
    exact div_le_div_of_nonneg_left hC0 hpos (pow_le_pow_left₀ (by positivity) hle K)
  exact norm_le_zero_iff.1 key

/-- Passing to the limit along a sequence inside `R³ × [0, ∞)`, by continuity of `f`. -/
theorem zero_by_limit {f : E3 → ℝ → E3} (hf : ForceConditionDecay f) (p : ℕ → E3 × ℝ)
    (a : E3 × ℝ) (ha : 0 ≤ a.2) (hp : Tendsto p atTop (𝓝 a)) (hpS : ∀ n, 0 ≤ (p n).2)
    (hz : ∀ n, f (p n).1 (p n).2 = 0) : f a.1 a.2 = 0 := by
  have hcont := hf.smooth.continuousOn a ⟨mem_univ _, ha⟩
  have h2 : Tendsto p atTop (𝓝[univ ×ˢ Ici (0 : ℝ)] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hp, Filter.Eventually.of_forall (fun n => ⟨mem_univ _, hpS n⟩)⟩
  have h3 := hcont.tendsto.comp h2
  have h4 : (↿f ∘ p) = fun _ => (0 : E3) := by
    funext n
    exact hz n
  rw [h4] at h3
  exact tendsto_nhds_unique h3 tendsto_const_nhds

/-- **Main theorem.** A class-(5) force invariant under a nontrivial scaling is zero. -/
theorem scaling_invariant_force_eq_zero {f : E3 → ℝ → E3} (hf : ForceConditionDecay f)
    {c β γ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hγ : 0 < γ) (hne : β ≠ 1 ∨ γ ≠ 1)
    (h : ∀ x t, 0 ≤ t → f x t = c • f (β • x) (γ * t)) :
    ∀ x t, 0 ≤ t → f x t = 0 := by
  have hinv := inv_rel hc hβ hγ h
  have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hseqpos : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
  by_cases hb : β = 1
  · have hg : γ ≠ 1 := hne.resolve_left (not_not.2 hb)
    have hpos : ∀ x t, 0 < t → f x t = 0 := by
      intro x t ht
      rcases lt_or_gt_of_ne hg with hlt | hgt
      · exact zero_of_time_expand hf (inv_pos.2 hc) ((one_lt_inv₀ hγ).2 hlt) hinv x t ht
      · exact zero_of_time_expand hf hc hgt h x t ht
    intro x t ht
    rcases ht.lt_or_eq with htp | ht0
    · exact hpos x t htp
    · subst ht0
      have := zero_by_limit hf (fun n => (x, (1 : ℝ) / ((n : ℝ) + 1))) (x, 0) le_rfl
        (tendsto_const_nhds.prodMk_nhds hseq) (fun n => (hseqpos n).le)
        (fun n => hpos _ _ (hseqpos n))
      exact this
  · have hspace : ∀ x : E3, x ≠ 0 → ∀ t, 0 ≤ t → f x t = 0 := by
      intro x hx t ht
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · exact zero_of_space_expand hf (inv_pos.2 hc) ((one_lt_inv₀ hβ).2 hlt) (inv_pos.2 hγ)
          hinv x hx t ht
      · exact zero_of_space_expand hf hc hgt hγ h x hx t ht
    intro x t ht
    by_cases hx : x = 0
    · subst hx
      obtain ⟨v, hv⟩ := exists_ne (0 : E3)
      have hmem : ∀ n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1)) • v ≠ 0 :=
        fun n => smul_ne_zero (hseqpos n).ne' hv
      have hlimx : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) • v) atTop (𝓝 0) := by
        simpa using hseq.smul_const v
      have := zero_by_limit hf (fun n => (((1 : ℝ) / ((n : ℝ) + 1)) • v, t)) (0, t) ht
        (hlimx.prodMk_nhds tendsto_const_nhds) (fun _ => ht)
        (fun n => hspace _ (hmem n) _ ht)
      exact this
    · exact hspace x hx t ht

/-- **Navier–Stokes form.** The rescaling `u ↦ α u(β x, α β t)` carries viscosity `ν` to `ν α / β`
and the force `f` to `α² β f(β x, α β t)`. If a class-(5) force is unchanged by one such rescaling
with `(α, β) ≠ (1, 1)`, the force is zero. -/
theorem ns_scaling_invariant_force_eq_zero {f : E3 → ℝ → E3} (hf : ForceConditionDecay f)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hne : α ≠ 1 ∨ β ≠ 1)
    (h : ∀ x t, 0 ≤ t → f x t = (α ^ 2 * β) • f (β • x) ((α * β) * t)) :
    ∀ x t, 0 ≤ t → f x t = 0 := by
  refine scaling_invariant_force_eq_zero hf (by positivity) hβ (by positivity) ?_ h
  rcases hne with h1 | h1
  · by_cases hb1 : β = 1
    · right
      intro h2
      rw [hb1, mul_one] at h2
      exact h1 h2
    · exact Or.inl hb1
  · exact Or.inl h1

end CommonForceScaling

#print axioms CommonForceScaling.scaling_invariant_force_eq_zero
#print axioms CommonForceScaling.ns_scaling_invariant_force_eq_zero
