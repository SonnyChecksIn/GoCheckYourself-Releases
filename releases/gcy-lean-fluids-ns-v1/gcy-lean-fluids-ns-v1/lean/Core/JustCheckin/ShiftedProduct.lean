import JustCheckin.RestartArithmetic
import JustCheckin.WeightKernel
noncomputable section
open Set
open scoped BigOperators
namespace JustCheckin.ShiftedProduct
abbrev R2 := lp (fun _ : Frequency => ℝ) 2

def shiftEquiv (p : Frequency) : Frequency ≃ Frequency where
  toFun k := k - p
  invFun k := k + p
  left_inv k := by simp
  right_inv k := by simp

def shifted (u : R2) (p : Frequency) : R2 :=
  ⟨fun k => u (k - p), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    exact (shiftEquiv p).summable_iff.mpr ((lp.memℓp u).summable (by norm_num))⟩

theorem shifted_norm (u : R2) (p : Frequency) : ‖shifted u p‖ = ‖u‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hu := lp.hasSum_norm hp u
  have hs := (shiftEquiv p).hasSum_iff.mpr hu
  have ht := lp.hasSum_norm hp (shifted u p)
  have he : ‖shifted u p‖ ^ 2 = ‖u‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ht.unique hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem young_summable (a : Frequency → ℝ) (ha : Summable a) (ha0 : ∀ p, 0 ≤ a p) (u : R2) :
    Summable (fun p => a p • shifted u p) := by
  apply (ha.mul_right ‖u‖).of_norm_bounded
  intro p
  rw [norm_smul, shifted_norm, Real.norm_eq_abs, abs_of_nonneg (ha0 p)]

def young (a : Frequency → ℝ) (u : R2) : R2 := ∑' p, a p • shifted u p

theorem young_apply (a : Frequency → ℝ) (ha : Summable a) (ha0 : ∀ p, 0 ≤ a p) (u : R2)
    (k : Frequency) : young a u k = ∑' p, a p * u (k - p) := by
  have h := (lp.evalCLM ℝ (fun _ : Frequency => ℝ) 2 k).map_tsum (young_summable a ha ha0 u)
  change (∑' p, a p • shifted u p) k = ∑' p, (a p • shifted u p) k at h
  simpa only [young, shifted, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using h

theorem young_norm (a : Frequency → ℝ) (ha : Summable a) (ha0 : ∀ p, 0 ≤ a p) (u : R2) :
    ‖young a u‖ ≤ (∑' p, a p) * ‖u‖ := by
  have hn : Summable (fun p => ‖a p • shifted u p‖) := by
    simpa only [norm_smul, shifted_norm, Real.norm_eq_abs, abs_of_nonneg (ha0 _)] using ha.mul_right ‖u‖
  calc
    ‖young a u‖ ≤ ∑' p, ‖a p • shifted u p‖ := norm_tsum_le_tsum_norm hn
    _ = (∑' p, a p) * ‖u‖ := by
      simp_rw [norm_smul, shifted_norm, Real.norm_eq_abs, abs_of_nonneg (ha0 _)]
      exact ha.tsum_mul_right _

theorem young_nonneg (a : Frequency → ℝ) (ha : Summable a) (ha0 : ∀ p, 0 ≤ a p)
    (u : R2) (hu : ∀ k, 0 ≤ u k) (k : Frequency) : 0 ≤ young a u k := by
  rw [young_apply a ha ha0 u k]
  exact tsum_nonneg (fun p => mul_nonneg (ha0 p) (hu _))

theorem all_coefficients_summable (u : H3Vec) : Summable (fun k => ‖physicalCoefficient u k‖) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hw : Summable (fun k : Frequency => (1 / lambda k ^ 3)^2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ WeightKernel.B_hasSum.summable
    intro k
    convert WeightKernel.kernel_majorant k using 1 <;> ring
  have hm : Memℓp (fun k : Frequency => 1 / lambda k ^ 3) 2 := by
    apply (memℓp_gen_iff hp).2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hw
  let a : R2 := ⟨fun k => 1 / lambda k ^ 3, hm⟩
  let b : R2 := ⟨fun k => ‖u k‖, (lp.memℓp u).norm⟩
  have he (k : Frequency) : ‖physicalCoefficient u k‖ = ‖a k‖ * ‖b k‖ := by
    have hl := lambda_pos k
    simp [physicalCoefficient, a, b, norm_smul, Complex.norm_real,
      abs_of_pos (pow_pos hl 3), one_div]
  simp_rw [he]
  exact lp.summable_mul (by simpa using Real.HolderConjugate.two_two) a b

end JustCheckin.ShiftedProduct

noncomputable section

open scoped BigOperators
namespace JustCheckin.A1Symbol
def lifted (k : Frequency) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, 2 * Real.pi * (k 0 : ℝ),
    2 * Real.pi * (k 1 : ℝ), 2 * Real.pi * (k 2 : ℝ)]

theorem lifted_norm (k : Frequency) : ‖lifted k‖ = lambda k := by
  have hl : lambda k ^ 2 = 1 + 4 * Real.pi ^ 2 * kSq k :=
    Real.sq_sqrt (by have := kSq_nonneg k; positivity)
  have hs : ‖lifted k‖ ^ 2 = lambda k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hl]
    simp [lifted, kSq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    <;> ring
  exact (sq_eq_sq₀ (norm_nonneg _) (lambda_pos k).le).mp hs

theorem lambda_add_le (p q : Frequency) : lambda (p + q) ≤ lambda p + lambda q := by
  have hs : ‖lifted (p + q)‖ ^ 2 + 3 = ‖lifted p + lifted q‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, lifted]
    simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_sq]
    <;> ring
  calc
    lambda (p + q) = ‖lifted (p + q)‖ := (lifted_norm _).symm
    _ ≤ ‖lifted p + lifted q‖ := by nlinarith [norm_nonneg (lifted (p + q)), norm_nonneg (lifted p + lifted q)]
    _ ≤ ‖lifted p‖ + ‖lifted q‖ := norm_add_le _ _
    _ = lambda p + lambda q := by rw [lifted_norm, lifted_norm]

theorem lambda_cube_add (p q : Frequency) : lambda (p + q)^3 ≤ 4 * (lambda p^3 + lambda q^3) := by
  have hp := (lambda_pos p).le
  have hq := (lambda_pos q).le
  have hpow := pow_le_pow_left₀ (lambda_pos (p + q)).le (lambda_add_le p q) 3
  have hs := mul_nonneg (sq_nonneg (lambda p - lambda q)) (add_nonneg hp hq)
  nlinarith
end JustCheckin.A1Symbol


namespace JustCheckin.ShiftedProduct
open JustCheckin.A1

def coeffNorm (u : H3Vec) (k : Frequency) : ℝ := ‖physicalCoefficient u k‖
def normSeq (u : H3Vec) : R2 := ⟨fun k => ‖u k‖, (lp.memℓp u).norm⟩

theorem normSeq_norm (u : H3Vec) : ‖normSeq u‖ = ‖u‖ := by
  apply le_antisymm
  · exact lp.norm_mono (by norm_num) (by intro k; simp [normSeq])
  · exact lp.norm_mono (by norm_num) (by intro k; simp [normSeq])

def flipEquiv (k : Frequency) : Frequency ≃ Frequency where
  toFun p := k - p
  invFun p := k - p
  left_inv p := by dsimp; abel
  right_inv p := by dsimp; abel

theorem young_reverse (a : Frequency → ℝ) (ha : Summable a) (ha0 : ∀ p, 0 ≤ a p)
    (u : R2) (k : Frequency) :
    Summable (fun p => u p * a (k - p)) ∧
    young a u k = ∑' p, u p * a (k - p) := by
  have hs := (lp.evalCLM ℝ (fun _ : Frequency => ℝ) 2 k).summable (young_summable a ha ha0 u)
  change Summable (fun p => a p * u (k - p)) at hs
  have hh := (flipEquiv k).summable_iff.mpr hs
  have hf (p : Frequency) : k - (k - p) = p := by abel
  have hh' : Summable (fun p => u p * a (k - p)) := by
    simpa only [Function.comp_def, flipEquiv, Equiv.coe_fn_mk, hf, mul_comm] using hh
  refine ⟨hh', ?_⟩
  rw [young_apply a ha ha0 u k]
  have he := (flipEquiv k).tsum_eq (fun p => a p * u (k - p))
  simpa only [flipEquiv, Equiv.coe_fn_mk, hf, mul_comm] using he.symm

def majorant (u v : H3Vec) : R2 :=
  (4 : ℝ) • (young (coeffNorm u) (normSeq v) + young (coeffNorm v) (normSeq u))

theorem majorant_apply (u v : H3Vec) (k : Frequency) :
    Summable (fun p => 4 * (‖u p‖ * coeffNorm v (k-p) + coeffNorm u p * ‖v (k-p)‖)) ∧
    majorant u v k = ∑' p, 4 * (‖u p‖ * coeffNorm v (k-p) + coeffNorm u p * ‖v (k-p)‖) := by
  have hu := all_coefficients_summable u
  have hv := all_coefficients_summable v
  have hleft := young_reverse (coeffNorm v) hv (fun _ => norm_nonneg _) (normSeq u) k
  have hright := (lp.evalCLM ℝ (fun _ : Frequency => ℝ) 2 k).summable
    (young_summable (coeffNorm u) hu (fun _ => norm_nonneg _) (normSeq v))
  change Summable (fun p => coeffNorm u p * ‖v (k-p)‖) at hright
  change Summable (fun p => ‖u p‖ * coeffNorm v (k-p)) ∧ _ at hleft
  refine ⟨(hleft.1.add hright).mul_left 4, ?_⟩
  change 4 * (young (coeffNorm u) (normSeq v) k + young (coeffNorm v) (normSeq u) k) = _
  rw [(hleft.1.add hright).tsum_mul_left 4, hleft.1.tsum_add hright]
  erw [young_apply (coeffNorm u) hu (fun _ => norm_nonneg _) (normSeq v) k, hleft.2]
  simp only [normSeq]
  ring

theorem phys_norm_cancel (u : H3Vec) (k : Frequency) :
    lambda k ^ 3 * coeffNorm u k = ‖u k‖ := by
  have hl := ne_of_gt (lambda_pos k)
  simp only [coeffNorm, physicalCoefficient, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (pow_pos (lambda_pos k) 3)]
  field_simp

def raw (u v : H3Vec) (k : Frequency) : CTensor :=
  ((lambda k ^ 3 : ℝ) : ℂ) •
    ∑' p : Frequency, outer (physicalCoefficient u p) (physicalCoefficient v (k-p))

theorem raw_dominated (u v : H3Vec) (k : Frequency) : ‖raw u v k‖ ≤ majorant u v k := by
  have hm := majorant_apply u v k
  have hbound (p : Frequency) :
      lambda k ^ 3 * ‖outer (physicalCoefficient u p) (physicalCoefficient v (k-p))‖ ≤
        4 * (‖u p‖ * coeffNorm v (k-p) + coeffNorm u p * ‖v (k-p)‖) := by
    rw [outer_norm]
    have hs := A1Symbol.lambda_cube_add p (k - p)
    have he : p + (k-p) = k := by abel
    rw [he] at hs
    calc
      _ ≤ (4 * (lambda p^3 + lambda (k-p)^3)) *
          (coeffNorm u p * coeffNorm v (k-p)) :=
        mul_le_mul_of_nonneg_right hs (mul_nonneg
          (norm_nonneg (physicalCoefficient u p)) (norm_nonneg (physicalCoefficient v (k-p))))
      _ = _ := by
        have hu := phys_norm_cancel u p
        have hv := phys_norm_cancel v (k-p)
        calc
          _ = 4 * ((lambda p^3 * coeffNorm u p) * coeffNorm v (k-p) +
              coeffNorm u p * (lambda (k-p)^3 * coeffNorm v (k-p))) := by ring
          _ = _ := by rw [hu, hv]
  have hn : Summable (fun p => lambda k^3 *
      ‖outer (physicalCoefficient u p) (physicalCoefficient v (k-p))‖) :=
    Summable.of_nonneg_of_le (fun _ => by have := lambda_pos k; positivity) hbound hm.1
  have hn' : Summable (fun p => ‖outer (physicalCoefficient u p) (physicalCoefficient v (k-p))‖) := by
    exact (summable_mul_left_iff (ne_of_gt (pow_pos (lambda_pos k) 3))).mp hn
  calc
    ‖raw u v k‖ = lambda k^3 * ‖∑' p : Frequency,
        outer (physicalCoefficient u p) (physicalCoefficient v (k-p))‖ := by
      rw [raw, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos (lambda_pos k) 3)]
    _ ≤ lambda k^3 * ∑' p, ‖outer (physicalCoefficient u p) (physicalCoefficient v (k-p))‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn') (by have := lambda_pos k; positivity)
    _ = ∑' p, lambda k^3 * ‖outer (physicalCoefficient u p) (physicalCoefficient v (k-p))‖ :=
      hn'.tsum_mul_left _ |>.symm
    _ ≤ ∑' p, 4 * (‖u p‖ * coeffNorm v (k-p) + coeffNorm u p * ‖v (k-p)‖) :=
      hn.tsum_le_tsum hbound hm.1
    _ = majorant u v k := hm.2.symm

theorem raw_mem (u v : H3Vec) : Memℓp (raw u v) 2 :=
  (lp.memℓp (majorant u v)).mono (raw_dominated u v)

end JustCheckin.ShiftedProduct


namespace JustCheckin.ShiftedProduct
theorem majorant_norm (u v : H3Vec) :
    ‖majorant u v‖ ≤ 4 * ((∑' p, coeffNorm u p) * ‖v‖ + (∑' p, coeffNorm v p) * ‖u‖) := by
  have hu := all_coefficients_summable u
  have hv := all_coefficients_summable v
  calc
    ‖majorant u v‖ = 4 * ‖young (coeffNorm u) (normSeq v) + young (coeffNorm v) (normSeq u)‖ := by
      rw [majorant, norm_smul]
      norm_num
    _ ≤ 4 * (‖young (coeffNorm u) (normSeq v)‖ + ‖young (coeffNorm v) (normSeq u)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 4 * ((∑' p, coeffNorm u p) * ‖normSeq v‖ + (∑' p, coeffNorm v p) * ‖normSeq u‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (young_norm _ hu (fun _ => norm_nonneg _) _) (young_norm _ hv (fun _ => norm_nonneg _) _)) (by norm_num)
    _ = _ := by rw [normSeq_norm, normSeq_norm]

theorem raw_norm (u v : H3Vec) :
    ‖(⟨raw u v, raw_mem u v⟩ : H3Tensor)‖ ≤
      4 * ((∑' p, coeffNorm u p) * ‖v‖ + (∑' p, coeffNorm v p) * ‖u‖) := by
  calc
    _ ≤ ‖majorant u v‖ := lp.norm_mono (by norm_num)
      (fun k => (raw_dominated u v k).trans (Real.le_norm_self _))
    _ ≤ _ := majorant_norm u v
end JustCheckin.ShiftedProduct


namespace JustCheckin.ShiftedProduct
open JustCheckin.A1
theorem physical_add (u v : H3Vec) (k : Frequency) :
    physicalCoefficient (u + v) k = physicalCoefficient u k + physicalCoefficient v k := by
  change (((lambda k^3 : ℝ) : ℂ)⁻¹) • (u k + v k) = _
  exact smul_add _ _ _

theorem physical_smul (c : ℂ) (u : H3Vec) (k : Frequency) :
    physicalCoefficient (c • u) k = c • physicalCoefficient u k := by
  change (((lambda k^3 : ℝ) : ℂ)⁻¹) • (c • u k) = c • ((((lambda k^3 : ℝ) : ℂ)⁻¹) • u k)
  exact smul_comm _ _ _

theorem outer_add_left (u v w : CSpace) : outer (u + v) w = outer u w + outer v w := by
  apply (EuclideanSpace.equiv (Fin 3 × Fin 3) ℂ).injective
  funext ij
  change (u ij.1 + v ij.1) * w ij.2 = u ij.1 * w ij.2 + v ij.1 * w ij.2
  ring

theorem outer_add_right (u v w : CSpace) : outer u (v + w) = outer u v + outer u w := by
  apply (EuclideanSpace.equiv (Fin 3 × Fin 3) ℂ).injective
  funext ij
  change u ij.1 * (v ij.2 + w ij.2) = u ij.1 * v ij.2 + u ij.1 * w ij.2
  ring

theorem outer_smul_left (c : ℂ) (u v : CSpace) : outer (c • u) v = c • outer u v := by
  apply (EuclideanSpace.equiv (Fin 3 × Fin 3) ℂ).injective
  funext ij
  change (c * u ij.1) * v ij.2 = c * (u ij.1 * v ij.2)
  ring

theorem outer_smul_right (c : ℂ) (u v : CSpace) : outer u (c • v) = c • outer u v := by
  apply (EuclideanSpace.equiv (Fin 3 × Fin 3) ℂ).injective
  funext ij
  change u ij.1 * (c * v ij.2) = c * (u ij.1 * v ij.2)
  ring

theorem phys_norm_le (u : H3Vec) (k : Frequency) : coeffNorm u k ≤ ‖u‖ := by
  have hl : 1 ≤ lambda k := by
    have h := PiLp.norm_apply_le (A1Symbol.lifted k) (0 : Fin 4)
    rw [A1Symbol.lifted_norm] at h
    simpa [A1Symbol.lifted] using h
  have hl3 : 1 ≤ lambda k ^ 3 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hl 3
  calc
    coeffNorm u k ≤ lambda k^3 * coeffNorm u k := by
      have h := mul_nonneg (sub_nonneg.mpr hl3) (norm_nonneg (physicalCoefficient u k))
      change coeffNorm u k ≤ _
      dsimp only [coeffNorm] at *
      nlinarith
    _ = ‖u k‖ := phys_norm_cancel u k
    _ ≤ ‖u‖ := lp.norm_apply_le_norm (by norm_num) u k

theorem outer_series_summable (u v : H3Vec) (k : Frequency) :
    Summable (fun p : Frequency => outer (physicalCoefficient u p) (physicalCoefficient v (k-p))) := by
  apply ((all_coefficients_summable u).mul_right ‖v‖).of_norm_bounded
  intro p
  rw [outer_norm]
  exact mul_le_mul_of_nonneg_left (phys_norm_le v _) (norm_nonneg _)
end JustCheckin.ShiftedProduct
