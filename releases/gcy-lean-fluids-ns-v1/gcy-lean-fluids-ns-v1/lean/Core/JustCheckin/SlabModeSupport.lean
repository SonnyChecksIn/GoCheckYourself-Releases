                                              
                                                                      
                                                                    
import JustCheckin.SlabDefinitions

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace JustCheckin.A3.ModeSupport
open JustCheckin Statement

def clamp (T : ℝ) (hT : 0 ≤ T) (s : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min T s), le_max_left _ _, max_le hT (min_le_left _ _)⟩

theorem clamp_continuous (T : ℝ) (hT : 0 ≤ T) : Continuous (clamp T hT) := by
  unfold clamp
  fun_prop

def extend {T : ℝ} (hT : 0 ≤ T) (w : A1.Path T) : ℝ → H3Vec :=
  fun s => w (clamp T hT s)

theorem extend_continuous {T : ℝ} (hT : 0 ≤ T) (w : A1.Path T) : Continuous (extend hT w) :=
  w.continuous.comp (clamp_continuous T hT)

theorem eval_extend {T : ℝ} (hT : 0 ≤ T) (w : A1.Path T) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    A1.evalPath w s = extend hT w s := by
  simp only [A1.evalPath, dif_pos hs, extend]
  apply congrArg w
  apply Subtype.ext
  simp only [clamp, min_eq_right hs.2, max_eq_right hs.1]

def physicalMap (k : Frequency) : H3Vec →L[ℂ] CSpace :=
  (((lambda k^3 : ℝ) : ℂ)⁻¹) • lp.evalCLM ℂ (fun _ : Frequency => CSpace) 2 k

def physicalTensorMap (k : Frequency) : H3Tensor →L[ℂ] CTensor :=
  (((lambda k^3 : ℝ) : ℂ)⁻¹) • lp.evalCLM ℂ (fun _ : Frequency => CTensor) 2 k

theorem physicalMap_apply (k : Frequency) (u : H3Vec) : physicalMap k u = physicalCoefficient u k := rfl

theorem physicalTensorMap_apply (k : Frequency) (u : H3Tensor) :
    physicalTensorMap k u = physicalTensorCoefficient u k := rfl

def integratingFactor (a : ℝ) (v0 : CSpace) (G : ℝ → CSpace) (t : ℝ) : CSpace :=
  Real.exp (-a*t) • (v0 + ∫ s in 0..t, Real.exp (a*s) • G s)

theorem integratingFactor_derivative (a : ℝ) (v0 : CSpace) (G : ℝ → CSpace)
    (hG : Continuous G) (t : ℝ) :
    HasDerivAt (integratingFactor a v0 G)
      ((-a) • integratingFactor a v0 G t + G t) t := by
  have hF : Continuous (fun s : ℝ => Real.exp (a*s) • G s) := by fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have he : HasDerivAt (fun s : ℝ => Real.exp (-a*s)) ((-a) * Real.exp (-a*t)) t := by
    convert ((hasDerivAt_id t).const_mul (-a)).exp using 1
    · ext s; simp only [id_eq]
    · simp only [id_eq, mul_one]; ring
  have hd := he.smul ((hasDerivAt_const t v0).add hI)
  convert hd using 1
  · ext s; rfl
  · have hmul : Real.exp (-a*t) * Real.exp (a*t) = 1 := by
      rw [← Real.exp_add, show -a*t+a*t=0 by ring, Real.exp_zero]
    simp only [integratingFactor, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul,
      smul_zero, zero_add, hmul, one_smul]
    module


open A1

                                                                      
theorem tensor_joint_continuous :
    Continuous (fun z : H3Vec × H3Vec => A1.tensorProduct z.1 z.2) := by
  have all_coefficient_l1_bound (u : H3Vec) : (∑' k, ‖physicalCoefficient u k‖) ≤ 2 * ‖u‖ := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have hw : Summable (fun k : Frequency => (1 / lambda k ^ 3)^2) := by
      apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ WeightKernel.B_hasSum.summable
      intro k
      convert WeightKernel.kernel_majorant k using 1 <;> ring
    have hwb : (∑' k : Frequency, (1 / lambda k ^ 3)^2) ≤ (2 : ℝ)^2 := by
      apply (hw.tsum_le_tsum (fun k => by convert WeightKernel.kernel_majorant k using 1 <;> ring)
        WeightKernel.B_hasSum.summable).trans
      rw [WeightKernel.B_hasSum.tsum_eq]
      norm_num
    have hm : Memℓp (fun k : Frequency => 1 / lambda k ^ 3) 2 := by
      apply (memℓp_gen_iff hp).2
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hw
    let a : ShiftedProduct.R2 := ⟨fun k => 1 / lambda k ^ 3, hm⟩
    let b : ShiftedProduct.R2 := ⟨fun k => ‖u k‖, (lp.memℓp u).norm⟩
    have ha : ‖a‖ ≤ 2 := by
      apply lp.norm_le_of_tsum_le hp (by norm_num)
      simpa only [a, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hwb
    have hb : ‖b‖ ≤ ‖u‖ := lp.norm_mono (by norm_num) (by intro k; simp [b])
    have he (k : Frequency) : ‖physicalCoefficient u k‖ = ‖a k‖ * ‖b k‖ := by
      have hl := lambda_pos k
      simp [physicalCoefficient, a, b, norm_smul, Complex.norm_real, one_div]
    simp_rw [he]
    exact (lp.tsum_mul_le_mul_norm' (by simpa using Real.HolderConjugate.two_two) a b).trans
      (mul_le_mul ha hb (norm_nonneg _) (by norm_num))
  have tensor_bound16 (u v : H3Vec) : ‖tensorProduct u v‖ ≤ 16 * ‖u‖ * ‖v‖ := by
    have he : tensorProduct u v = (⟨ShiftedProduct.raw u v, ShiftedProduct.raw_mem u v⟩ : H3Tensor) := by
      unfold tensorProduct
      rw [dif_pos (tensorSeries_mem u v)]
      rfl
    rw [he]
    have hsu := all_coefficient_l1_bound u
    have hsv := all_coefficient_l1_bound v
    calc
      _ ≤ 4 * ((∑' p, ShiftedProduct.coeffNorm u p) * ‖v‖ +
          (∑' p, ShiftedProduct.coeffNorm v p) * ‖u‖) := ShiftedProduct.raw_norm u v
      _ ≤ 4 * ((2*‖u‖) * ‖v‖ + (2*‖v‖) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hsu (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hsv (norm_nonneg _))) (by norm_num)
      _ = 16 * ‖u‖ * ‖v‖ := by ring
  let L : H3Vec →ₗ[ℂ] H3Vec →ₗ[ℂ] H3Tensor :=
    { toFun := fun u =>
        { toFun := tensorProduct u
          map_add' := fun v w => tensorProduct_bilinear.2.1 u v w
          map_smul' := fun c v => tensorProduct_bilinear.2.2.2 c u v }
      map_add' := by intro u v; apply LinearMap.ext; intro w; exact tensorProduct_bilinear.1 u v w
      map_smul' := by intro c u; apply LinearMap.ext; intro v; exact tensorProduct_bilinear.2.2.1 c u v }
  let B := L.mkContinuous₂ 16 tensor_bound16
  exact (B.continuous.comp continuous_fst).clm_apply continuous_snd

theorem heat_physical (ν r : ℝ) (hν : 0 < ν) (hr : 0 ≤ r) (u : H3Vec) (k : Frequency) :
    physicalCoefficient (A1.heat ν r u) k = (heatFactor ν r k : ℂ) • physicalCoefficient u k := by
  simp only [A1.heat, dif_pos hν, dif_pos hr]
  change (((lambda k^3 : ℝ) : ℂ)⁻¹) • ((heatFactor ν r k : ℂ) • u k) = _
  exact smul_comm _ _ _

theorem heatDiv_physical (ν r : ℝ) (hν : 0 < ν) (hr : 0 < r) (u : H3Tensor) (k : Frequency) :
    physicalCoefficient (A1.heatDiv ν r u) k = (heatFactor ν r k : ℂ) •
      lerayMode k (divergenceLinear k (physicalTensorCoefficient u k)) := by
  simp only [A1.heatDiv, dif_pos hν, dif_pos hr]
  change (((lambda k^3 : ℝ) : ℂ)⁻¹) •
      ((heatFactor ν r k : ℂ) • lerayMode k (divergenceLinear k (u k))) = _
  simp only [physicalTensorCoefficient, map_smul]
  exact smul_comm _ _ _

theorem projection_physical (u : H3Vec) (k : Frequency) :
    physicalCoefficient (lerayH3 u) k = lerayMode k (physicalCoefficient u k) := by
  change (((lambda k^3 : ℝ) : ℂ)⁻¹) • lerayMode k (u k) = _
  rw [physicalCoefficient, map_smul]

theorem projection_good (u : H3Vec) (hu : GoodCoefficients u) (k : Frequency) :
    lerayMode k (physicalCoefficient u k) = physicalCoefficient u k := by
  have hdot : frequencyDot k (physicalCoefficient u k) = 0 := by
    rw [physicalCoefficient, map_smul]
    have he : frequencyDot k (u k) = 0 := by simpa [frequencyDot] using hu.2.2 k
    rw [he, smul_zero]
  change lerayLinear k (physicalCoefficient u k) = _
  simp [lerayLinear, hdot]


end JustCheckin.A3.ModeSupport
