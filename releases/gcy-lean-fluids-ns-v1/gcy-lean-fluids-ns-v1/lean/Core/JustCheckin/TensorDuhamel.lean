import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.Bilinear
                                                                                       
                                                                           
                                                                                   
                                                              
                                                                             
import JustCheckin.RestartArithmetic
import JustCheckin.WeightKernel
import JustCheckin.ShiftedProduct
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology
set_option maxHeartbeats 2000000
namespace JustCheckin.A1
attribute [local instance] Classical.propDecidable

def tensorSeries (u v : H3Vec) (k : Frequency) : CTensor :=
  ((lambda k ^ 3 : ℝ) : ℂ) •
    ∑' p : Frequency, outer (physicalCoefficient u p) (physicalCoefficient v (k - p))

                                                                                                
def tensorProduct (u v : H3Vec) : H3Tensor :=
  if h : Memℓp (tensorSeries u v) 2 then ⟨tensorSeries u v, h⟩ else 0

                                                                       
theorem coefficient_l1 (u : H3Vec) (h0 : u 0 = 0) :
    Summable (fun k => ‖physicalCoefficient u k‖) ∧
    (∑' k, ‖physicalCoefficient u k‖) ≤ ‖u‖ := by
  classical
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hm : Memℓp WeightKernel.weight 2 := by
    apply (memℓp_gen_iff hp).2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      WeightKernel.weight_sq_sum.1
  let a : lp (fun _ : Frequency => ℝ) 2 := ⟨WeightKernel.weight, hm⟩
  let b : lp (fun _ : Frequency => ℝ) 2 := ⟨fun k => ‖u k‖, (lp.memℓp u).norm⟩
  have ha : ‖a‖ ≤ 1 := by
    apply lp.norm_le_of_tsum_le hp zero_le_one
    simpa only [a, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      one_pow] using WeightKernel.weight_sq_sum.2
  have hb : ‖b‖ ≤ ‖u‖ := lp.norm_mono (by norm_num) (by intro k; simp [b])
  have he (k : Frequency) : ‖physicalCoefficient u k‖ = ‖a k‖ * ‖b k‖ := by
    by_cases hk : k = 0
    · subst k
      simp [physicalCoefficient, h0, a, b, WeightKernel.weight]
    · have hw : 0 ≤ WeightKernel.weight k := by have hl := lambda_pos k; simp only [WeightKernel.weight, hk, ite_false]; positivity
      simp only [a, b, Real.norm_eq_abs, abs_of_nonneg hw, norm_norm,
        physicalCoefficient, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (pow_pos (lambda_pos k) 3),
        WeightKernel.weight, hk, ite_false, one_div, abs_norm]
  have hh := lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two) a b
  simp_rw [he]
  refine ⟨hh.1, hh.2.trans ?_⟩
  calc
    ‖a‖ * ‖b‖ ≤ 1 * ‖u‖ := mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = ‖u‖ := one_mul _


                                                                                                
theorem tensorSeries_mem (u v : H3Vec) : Memℓp (tensorSeries u v) 2 := by
  change Memℓp (ShiftedProduct.raw u v) 2
  exact ShiftedProduct.raw_mem u v


                                                                         
theorem tensorProduct_norm (u v : H3Vec) (hu : u 0 = 0) (hv : v 0 = 0) :
    ‖tensorProduct u v‖ ≤ 8 * ‖u‖ * ‖v‖ := by
  have he : tensorProduct u v = (⟨ShiftedProduct.raw u v, ShiftedProduct.raw_mem u v⟩ : H3Tensor) := by
    unfold tensorProduct
    rw [dif_pos (tensorSeries_mem u v)]
    rfl
  rw [he]
  have hsu := (coefficient_l1 u hu).2
  have hsv := (coefficient_l1 v hv).2
  calc
    _ ≤ 4 * ((∑' p, ShiftedProduct.coeffNorm u p) * ‖v‖ +
        (∑' p, ShiftedProduct.coeffNorm v p) * ‖u‖) := ShiftedProduct.raw_norm u v
    _ ≤ 4 * (‖u‖ * ‖v‖ + ‖v‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hsu (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hsv (norm_nonneg _))) (by norm_num)
    _ = 8 * ‖u‖ * ‖v‖ := by ring


                                                                                    
theorem tensorProduct_bilinear :
    (∀ u v w, tensorProduct (u + v) w = tensorProduct u w + tensorProduct v w) ∧
    (∀ u v w, tensorProduct u (v + w) = tensorProduct u v + tensorProduct u w) ∧
    (∀ (c : ℂ) u v, tensorProduct (c • u) v = c • tensorProduct u v) ∧
    (∀ (c : ℂ) u v, tensorProduct u (c • v) = c • tensorProduct u v) := by
  have hp (u v : H3Vec) (k : Frequency) : tensorProduct u v k =
      ((lambda k^3 : ℝ) : ℂ) • ∑' p : Frequency,
        outer (physicalCoefficient u p) (physicalCoefficient v (k-p)) := by
    unfold tensorProduct
    rw [dif_pos (tensorSeries_mem u v)]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    apply lp.ext
    funext k
    change tensorProduct (u + v) w k = tensorProduct u w k + tensorProduct v w k
    rw [hp, hp, hp]
    simp_rw [ShiftedProduct.physical_add, ShiftedProduct.outer_add_left]
    rw [(ShiftedProduct.outer_series_summable u w k).tsum_add (ShiftedProduct.outer_series_summable v w k), smul_add]
  · intro u v w
    apply lp.ext
    funext k
    change tensorProduct u (v + w) k = tensorProduct u v k + tensorProduct u w k
    rw [hp, hp, hp]
    simp_rw [ShiftedProduct.physical_add, ShiftedProduct.outer_add_right]
    rw [(ShiftedProduct.outer_series_summable u v k).tsum_add (ShiftedProduct.outer_series_summable u w k), smul_add]
  · intro c u v
    apply lp.ext
    funext k
    change tensorProduct (c • u) v k = c • tensorProduct u v k
    rw [hp, hp]
    simp_rw [ShiftedProduct.physical_smul, ShiftedProduct.outer_smul_left]
    rw [(ShiftedProduct.outer_series_summable u v k).tsum_const_smul]
    exact smul_comm _ _ _
  · intro c u v
    apply lp.ext
    funext k
    change tensorProduct u (c • v) k = c • tensorProduct u v k
    rw [hp, hp]
    simp_rw [ShiftedProduct.physical_smul, ShiftedProduct.outer_smul_right]
    rw [(ShiftedProduct.outer_series_summable u v k).tsum_const_smul]
    exact smul_comm _ _ _


def heatMode (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (k : Frequency) : CSpace →L[ℂ] CSpace :=
  (heatFactor ν t k : ℂ) • ContinuousLinearMap.id ℂ CSpace

theorem heatMode_bound (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (k : Frequency) (v : CSpace) :
    ‖heatMode ν t hν ht k v‖ ≤ 1 * ‖v‖ := by
  change ‖(heatFactor ν t k : ℂ) • v‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (heatFactor_le_one ν t hν ht k) (norm_nonneg _)

def heatH3 (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) : H3Vec →L[ℂ] H3Vec :=
  mapL2CLM (heatMode ν t hν ht) 1 zero_le_one (heatMode_bound ν t hν ht)

def heat (ν t : ℝ) : H3Vec →L[ℂ] H3Vec :=
  if hν : 0 < ν then if ht : 0 ≤ t then heatH3 ν t hν ht else 0 else 0

def heatDiv (ν t : ℝ) : H3Tensor →L[ℂ] H3Vec :=
  if hν : 0 < ν then if ht : 0 < t then heatDivH3 ν t hν ht else 0 else 0

abbrev Path (τ : ℝ) := C(Icc (0 : ℝ) τ, H3Vec)

def evalPath {τ : ℝ} (u : Path τ) (s : ℝ) : H3Vec :=
  if hs : s ∈ Icc (0 : ℝ) τ then u ⟨s, hs⟩ else 0

def nonlinear {τ : ℝ} (ν : ℝ) (u v : Path τ) (t : ℝ) : H3Vec :=
  ∫ s in Icc (0 : ℝ) t,
    heatDiv ν (t - s) (tensorProduct (evalPath u s) (evalPath v s))

def linear {τ : ℝ} (ν : ℝ) (u0 : H3Vec) (h : Path τ) (t : ℝ) : H3Vec :=
  heat ν t u0 + ∫ s in Icc (0 : ℝ) t, heat ν (t - s) (lerayH3 (evalPath h s))

def GoodPath {τ : ℝ} (u : Path τ) : Prop := ∀ t, GoodCoefficients (u t)

                                                                                               
theorem heat_properties (ν : ℝ) (hν : 0 < ν) :
    (∀ u, ContinuousOn (fun t => heat ν t u) (Ici 0)) ∧
    (∀ t, 0 ≤ t → ∀ u, ‖heat ν t u‖ ≤ ‖u‖) ∧
    (∀ t, 0 ≤ t → ∀ u, GoodCoefficients u → GoodCoefficients (heat ν t u)) ∧
    (∀ u, heat ν 0 u = u) := by
  have he (t : ℝ) (ht : 0 ≤ t) (u : H3Vec) (k : Frequency) :
      heat ν t u k = (heatFactor ν t k : ℂ) • u k := by
    simp [heat, hν, ht, heatH3, mapL2CLM, mapL2Linear, mapL2, heatMode]
  have hpoint (t : ℝ) (ht : 0 ≤ t) (u : H3Vec) (k : Frequency) :
      ‖heat ν t u k‖ ≤ ‖u k‖ := by
    rw [he t ht u k, norm_smul]
    simpa using mul_le_mul_of_nonneg_right (heatFactor_le_one ν t hν ht k) (norm_nonneg (u k))
  have hn (t : ℝ) (ht : 0 ≤ t) (u : H3Vec) : ‖heat ν t u‖ ≤ ‖u‖ :=
    lp.norm_mono (by norm_num) (hpoint t ht u)
  have hcont (u : H3Vec) : ContinuousOn (fun t => heat ν t u) (Ici 0) := by
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_iff_continuousAt.mpr
    intro s
    change Filter.Tendsto (fun t : Ici (0 : ℝ) => heat ν t u) (nhds s) (nhds (heat ν s u))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let diff (t : Ici (0 : ℝ)) : H3Vec := heat ν t u - heat ν s u
    have hEq (t : Ici (0 : ℝ)) : ‖diff t‖^2 = ∑' k, ‖diff t k‖^2 := by
      simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (diff t)
    have hsum : Summable (fun k => 4 * ‖u k‖^2) := by
      simpa using ((lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)).mul_left 4
    have hbound (t : Ici (0 : ℝ)) (k : Frequency) : ‖‖diff t k‖^2‖ ≤ 4 * ‖u k‖^2 := by
      have hb : ‖diff t k‖ ≤ 2 * ‖u k‖ := by
        change ‖heat ν t u k - heat ν s u k‖ ≤ _
        calc
          _ ≤ ‖heat ν t u k‖ + ‖heat ν s u k‖ := norm_sub_le _ _
          _ ≤ ‖u k‖ + ‖u k‖ := add_le_add (hpoint t t.property u k) (hpoint s s.property u k)
          _ = _ := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (diff t k), norm_nonneg (u k)]
    have hlim (k : Frequency) :
        Filter.Tendsto (fun t : Ici (0 : ℝ) => ‖diff t k‖^2) (nhds s) (nhds 0) := by
      have hc : Continuous (fun t : Ici (0 : ℝ) => (heatFactor ν t k : ℂ) • u k) := by
        unfold heatFactor
        fun_prop
      have hh := ((hc.sub (continuous_const : Continuous (fun _ : Ici (0 : ℝ) => (heatFactor ν s k : ℂ) • u k))).norm.pow 2).continuousAt.tendsto (x := s)
      have hediff (t : Ici (0 : ℝ)) : diff t k =
          (heatFactor ν t k : ℂ) • u k - (heatFactor ν s k : ℂ) • u k := by
        change heat ν t u k - heat ν s u k = _
        rw [he t t.property u k, he s s.property u k]
      simp_rw [hediff]
      convert hh using 1 <;> simp
    have hl := tendsto_tsum_of_dominated_convergence hsum hlim (Filter.Eventually.of_forall hbound)
    have hsq : Filter.Tendsto (fun t : Ici (0 : ℝ) => ‖diff t‖^2) (nhds s) (nhds 0) := by
      simpa only [← hEq, tsum_zero] using hl
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, diff] using hh
  refine ⟨hcont, hn, ?_, ?_⟩
  · intro t ht u hu
    refine ⟨?_, ?_, ?_⟩
    · rw [he t ht u 0, hu.1, smul_zero]
    · intro k j
      rw [he t ht u (-k), he t ht u k]
      change (heatFactor ν t (-k) : ℂ) * u (-k) j = star ((heatFactor ν t k : ℂ) * u k j)
      have hf : heatFactor ν t (-k) = heatFactor ν t k := by simp [heatFactor, kSq_neg]
      rw [hf, hu.2.1 k j]
      simp
    · intro k
      rw [he t ht u k]
      change (∑ j : Fin 3, (k j : ℂ) * ((heatFactor ν t k : ℂ) * u k j)) = 0
      calc
        _ = (heatFactor ν t k : ℂ) * (∑ j : Fin 3, (k j : ℂ) * u k j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hu.2.2 k, mul_zero]
  · intro u
    apply lp.ext
    funext k
    rw [he 0 le_rfl u k]
    simp [heatFactor]


                                                                                                 
theorem kernel_integral (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) :
    IntegrableOn (fun s => 1 / Real.sqrt (ν * (t - s))) (Icc 0 t) ∧
    (∫ s in Icc (0 : ℝ) t, 1 / Real.sqrt (ν * (t - s))) = 2 * Real.sqrt (t / ν) := by
  have hr : (-1 : ℝ) < -(1/2 : ℝ) := by norm_num
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (-(1/2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hisub : IntervalIntegrable (fun s : ℝ => (t-s) ^ (-(1/2 : ℝ))) volume 0 t := by
    simpa only [sub_zero, sub_self] using (hi.comp_sub_left t).symm
  have hiR := hisub.const_mul (1 / Real.sqrt ν)
  have hR : IntegrableOn (fun s : ℝ => (1 / Real.sqrt ν) * (t-s) ^ (-(1/2 : ℝ))) (Icc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 hiR
  have he (s : ℝ) (hs : s ∈ Icc 0 t) :
      1 / Real.sqrt (ν * (t-s)) = (1 / Real.sqrt ν) * (t-s) ^ (-(1/2 : ℝ)) := by
    rw [Real.sqrt_mul hν.le, Real.rpow_neg (sub_nonneg.mpr hs.2), ← Real.sqrt_eq_rpow]
    simp only [one_div, mul_inv_rev]
    ring
  have heae : (fun s : ℝ => 1 / Real.sqrt (ν * (t-s))) =ᵐ[volume.restrict (Icc 0 t)]
      (fun s => (1 / Real.sqrt ν) * (t-s) ^ (-(1/2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact he s hs
  refine ⟨hR.congr heae.symm, ?_⟩
  rw [integral_congr_ae heae, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1/2 : ℝ))) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl hr)]
  have hexp : -(1/2 : ℝ) + 1 = 1/2 := by ring
  rw [hexp, Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), sub_zero,
    ← Real.sqrt_eq_rpow, Real.sqrt_div ht]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hν)]
  <;> ring


                                                                                           
theorem nonlinear_properties (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
    (u v : Path τ) (hu : GoodPath u) (hv : GoodPath v) :
    (∀ t ∈ Icc (0 : ℝ) τ, IntegrableOn
      (fun s => heatDiv ν (t - s) (tensorProduct (evalPath u s) (evalPath v s))) (Icc 0 t)) ∧
    ContinuousOn (nonlinear ν u v) (Icc 0 τ) ∧
    (∀ t ∈ Icc (0 : ℝ) τ, GoodCoefficients (nonlinear ν u v t)) ∧
    (∀ t ∈ Icc (0 : ℝ) τ, ‖nonlinear ν u v t‖ ≤
      16 * Real.sqrt (τ / ν) * ‖u‖ * ‖v‖) := by
  have lp_tendsto_of_dominated {α : Type} {l : Filter α}
      (F : α → H3Vec) (v : H3Vec) (bound : Frequency → ℝ)
      (hsum : Summable bound) (hc : ∀ k, Tendsto (fun t => F t k) l (𝓝 (v k)))
      (hb : ∀ᶠ t in l, ∀ k, ‖F t k - v k‖^2 ≤ bound k) : Tendsto F l (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let D (t : α) : H3Vec := F t - v
    have he (t : α) : ‖D t‖^2 = ∑' k, ‖D t k‖^2 := by
      simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (D t)
    have hc' (k : Frequency) : Tendsto (fun t => ‖D t k‖^2) l (𝓝 0) := by
      have hh := ((hc k).sub (tendsto_const_nhds : Tendsto (fun _ : α => v k) l (𝓝 (v k)))).norm.pow 2
      simpa [D] using hh
    have hb' : ∀ᶠ t in l, ∀ k, ‖‖D t k‖^2‖ ≤ bound k := by
      filter_upwards [hb] with t ht
      intro k
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖D t k‖)]
      exact ht k
    have hh := tendsto_tsum_of_dominated_convergence hsum hc' hb'
    have hs : Tendsto (fun t => ‖D t‖^2) l (𝓝 0) := by
      simpa only [← he, tsum_zero] using hh
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, D] using h
  have heatDiv_bound (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (T : H3Tensor) :
      ‖heatDiv ν t T‖ ≤ (1 / Real.sqrt (ν*t)) * ‖T‖ := by
    simpa only [heatDiv, dif_pos hν, dif_pos ht] using heatDivH3_norm_le ν t hν ht T
  have heatDiv_apply (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (T : H3Tensor) (k : Frequency) :
      heatDiv ν t T k = heatDivLinear ν t k (T k) := by
    simp [heatDiv, hν, ht, heatDivH3, mapL2CLM, mapL2Linear, mapL2, heatDivMode]
  have heatDiv_strong_continuous (ν : ℝ) (hν : 0 < ν) (T : H3Tensor) :
      ContinuousOn (fun t => heatDiv ν t T) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_iff_continuousAt.mpr
    intro s
    have hs : 0 < (s : ℝ) := s.property
    change Tendsto (fun t : Ioi (0 : ℝ) => heatDiv ν t T) (𝓝 s) (𝓝 (heatDiv ν s T))
    let C : ℝ := 1 / Real.sqrt (ν * ((s : ℝ)/2))
    have hC : 0 < C := by have hs0 : 0 < (s : ℝ) := s.property; dsimp [C]; positivity
    have hnear : ∀ᶠ t : Ioi (0 : ℝ) in 𝓝 s, (s : ℝ)/2 ≤ t := by
      have hc := (continuous_subtype_val : Continuous (fun t : Ioi (0 : ℝ) => (t : ℝ))).continuousAt.tendsto (x := s)
      exact (hc.eventually (eventually_gt_nhds (by linarith [hs] : (s : ℝ)/2 < s))).mono (fun _ ht => ht.le)
    have hcoef (k : Frequency) :
        Tendsto (fun t : Ioi (0 : ℝ) => heatDiv ν t T k) (𝓝 s) (𝓝 (heatDiv ν s T k)) := by
      have hc : Continuous (fun t : Ioi (0 : ℝ) => heatDivLinear ν t k (T k)) := by
        change Continuous (fun t : Ioi (0 : ℝ) =>
          (heatFactor ν t k : ℂ) • (lerayLinear k (divergenceLinear k (T k))))
        unfold heatFactor
        fun_prop
      have heF : (fun t : Ioi (0 : ℝ) => heatDiv ν t T k) =
          (fun t : Ioi (0 : ℝ) => heatDivLinear ν t k (T k)) := by
        funext t
        exact heatDiv_apply ν t hν t.property T k
      rw [heF, heatDiv_apply ν s hν s.property T k]
      exact hc.continuousAt.tendsto
    have hsum : Summable (fun k => (4*C^2)*‖T k‖^2) := by
      simpa using ((lp.memℓp T).summable (by norm_num : 0 < (2 : ENNReal).toReal)).mul_left (4*C^2)
    apply lp_tendsto_of_dominated _ _ _ hsum hcoef
    filter_upwards [hnear] with t ht
    intro k
    have hfac (r : ℝ) (hr : (s : ℝ)/2 ≤ r) : 1 / Real.sqrt (ν*r) ≤ C := by
      dsimp [C]
      apply one_div_le_one_div_of_le (by have := s.property; positivity)
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hr hν.le
    have hp (r : ℝ) (hr : (s : ℝ)/2 ≤ r) :
        ‖heatDiv ν r T k‖ ≤ C * ‖T k‖ := by
      have hr' : 0 < r := by linarith [hs]
      rw [heatDiv_apply ν r hν hr' T k]
      exact (heatDivLinear_norm_le ν r hν hr' k (T k)).trans
        (mul_le_mul_of_nonneg_right (hfac r hr) (norm_nonneg _))
    have hd : ‖heatDiv ν t T k - heatDiv ν s T k‖ ≤ 2*C*‖T k‖ := by
      calc
        _ ≤ ‖heatDiv ν t T k‖ + ‖heatDiv ν s T k‖ := norm_sub_le _ _
        _ ≤ C*‖T k‖ + C*‖T k‖ := add_le_add (hp t ht) (hp s (by linarith [hs]))
        _ = _ := by ring
    have he := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*C*‖T k‖)).2 hd
    nlinarith
  have heatDiv_joint_continuous (ν : ℝ) (hν : 0 < ν) :
      Continuous (fun z : Ioi (0 : ℝ) × H3Tensor => heatDiv ν z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hs : 0 < (s.1 : ℝ) := s.1.property
    let C : ℝ := 1 / Real.sqrt (ν * ((s.1 : ℝ)/2))
    have hC : 0 < C := by dsimp [C]; positivity
    have hnear : ∀ᶠ z : Ioi (0 : ℝ) × H3Tensor in 𝓝 s, (s.1 : ℝ)/2 ≤ z.1 := by
      have hc := ((continuous_subtype_val.comp continuous_fst) :
        Continuous (fun z : Ioi (0 : ℝ) × H3Tensor => (z.1 : ℝ))).continuousAt.tendsto (x := s)
      exact (hc.eventually (eventually_gt_nhds (by linarith : (s.1 : ℝ)/2 < s.1))).mono (fun _ ht => ht.le)
    have hfac (r : ℝ) (hr : (s.1 : ℝ)/2 ≤ r) : 1 / Real.sqrt (ν*r) ≤ C := by
      dsimp [C]
      apply one_div_le_one_div_of_le (by positivity)
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr hν.le)
    have hsmall : Tendsto (fun z : Ioi (0 : ℝ) × H3Tensor => heatDiv ν z.1 (z.2-s.2)) (𝓝 s) (𝓝 0) := by
      have hc : Continuous (fun z : Ioi (0 : ℝ) × H3Tensor => C * ‖z.2-s.2‖) := by fun_prop
      have hc0 : Tendsto (fun z : Ioi (0 : ℝ) × H3Tensor => C * ‖z.2-s.2‖) (𝓝 s) (𝓝 0) := by
        simpa using hc.continuousAt.tendsto (x := s)
      apply squeeze_zero_norm' ?_ hc0
      filter_upwards [hnear] with z hz
      exact (heatDiv_bound ν z.1 hν z.1.property (z.2-s.2)).trans
        (mul_le_mul_of_nonneg_right (hfac z.1 hz) (norm_nonneg _))
    have hsc : Continuous (fun t : Ioi (0 : ℝ) => heatDiv ν t s.2) :=
      (continuousOn_iff_continuous_domRestrict).1 (heatDiv_strong_continuous ν hν s.2)
    have hother : Tendsto (fun z : Ioi (0 : ℝ) × H3Tensor => heatDiv ν z.1 s.2 - heatDiv ν s.1 s.2)
        (𝓝 s) (𝓝 0) := by
      have hh := ((hsc.comp continuous_fst).continuousAt.tendsto (x := s)).sub
        (tendsto_const_nhds : Tendsto (fun _ : Ioi (0 : ℝ) × H3Tensor => heatDiv ν s.1 s.2) (𝓝 s) (𝓝 (heatDiv ν s.1 s.2)))
      simpa using hh
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := (hsmall.add hother).norm
    simpa only [map_sub, sub_add_sub_cancel, add_zero, norm_zero] using hh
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
  have tensor_joint_continuous :
      Continuous (fun z : H3Vec × H3Vec => tensorProduct z.1 z.2) := by
    let L : H3Vec →ₗ[ℂ] H3Vec →ₗ[ℂ] H3Tensor :=
      { toFun := fun u =>
          { toFun := tensorProduct u
            map_add' := fun v w => tensorProduct_bilinear.2.1 u v w
            map_smul' := fun c v => tensorProduct_bilinear.2.2.2 c u v }
        map_add' := by intro u v; apply LinearMap.ext; intro w; exact tensorProduct_bilinear.1 u v w
        map_smul' := by intro c u; apply LinearMap.ext; intro v; exact tensorProduct_bilinear.2.2.1 c u v }
    let B := L.mkContinuous₂ 16 tensor_bound16
    exact (B.continuous.comp continuous_fst).clm_apply continuous_snd
  let timeClamp (τ : ℝ) (hτ : 0 ≤ τ) (s : ℝ) : Icc (0 : ℝ) τ :=
    ⟨max 0 (min τ s), le_max_left _ _, max_le hτ (min_le_left _ _)⟩
  have timeClamp_continuous (τ : ℝ) (hτ : 0 ≤ τ) : Continuous (timeClamp τ hτ) := by
    unfold timeClamp
    fun_prop
  let extended {τ : ℝ} (hτ : 0 ≤ τ) (u : Path τ) (s : ℝ) : H3Vec := u (timeClamp τ hτ s)
  let Q {τ : ℝ} (hτ : 0 ≤ τ) (u v : Path τ) (s : ℝ) : H3Tensor :=
    tensorProduct (extended hτ u s) (extended hτ v s)
  have extended_continuous {τ : ℝ} (hτ : 0 ≤ τ) (u : Path τ) : Continuous (extended hτ u) :=
    u.continuous.comp (timeClamp_continuous τ hτ)
  have evalPath_eq_extended {τ : ℝ} (hτ : 0 ≤ τ) (u : Path τ) (s : ℝ) (hs : s ∈ Icc 0 τ) :
      evalPath u s = extended hτ u s := by
    simp only [evalPath, dif_pos hs, extended]
    apply congrArg u
    apply Subtype.ext
    simp only [timeClamp, min_eq_right hs.2, max_eq_right hs.1]
  have Q_continuous {τ : ℝ} (hτ : 0 ≤ τ) (u v : Path τ) : Continuous (Q hτ u v) := by
    have h : Continuous (fun s : ℝ => (extended hτ u s, extended hτ v s)) :=
      (extended_continuous hτ u).prodMk (extended_continuous hτ v)
    change Continuous ((fun z : H3Vec × H3Vec => tensorProduct z.1 z.2) ∘
      (fun s : ℝ => (extended hτ u s, extended hτ v s)))
    exact tensor_joint_continuous.comp h
  have Q_bound {τ : ℝ} (hτ : 0 ≤ τ) (u v : Path τ) (hu : GoodPath u) (hv : GoodPath v) (s : ℝ) :
      ‖Q hτ u v s‖ ≤ 8 * ‖u‖ * ‖v‖ := by
    have hus : (extended hτ u s) 0 = 0 := (hu (timeClamp τ hτ s)).1
    have hvs : (extended hτ v s) 0 = 0 := (hv (timeClamp τ hτ s)).1
    calc
      _ ≤ 8 * ‖extended hτ u s‖ * ‖extended hτ v s‖ := tensorProduct_norm _ _ hus hvs
      _ ≤ 8 * ‖u‖ * ‖v‖ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm (timeClamp τ hτ s)) (by norm_num))
          (v.norm_coe_le_norm (timeClamp τ hτ s)) (norm_nonneg _) (by positivity)
  have kernel_global_measurable (ν t : ℝ) (hν : 0 < ν) (q : ℝ → H3Tensor) (hq : Continuous q) :
      AEStronglyMeasurable (fun s => heatDiv ν (t-s) (q s)) volume := by
    let F (s : ℝ) : H3Vec := heatDiv ν (t-s) (q s)
    have hc : ContinuousOn F (Iio t) := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun s : Iio t => heatDiv ν (t-s) (q s))
      let g (s : Iio t) : Ioi (0 : ℝ) × H3Tensor :=
        (⟨t-s, by change 0 < t-(s:ℝ); have hs : (s:ℝ) < t := s.property; linarith⟩, q s)
      have hg : Continuous g := by
        apply Continuous.prodMk
        · exact (continuous_const.sub continuous_subtype_val).subtype_mk (fun s => sub_pos.mpr s.property)
        · exact hq.comp continuous_subtype_val
      change Continuous ((fun z : Ioi (0 : ℝ) × H3Tensor => heatDiv ν z.1 z.2) ∘ g)
      exact (heatDiv_joint_continuous ν hν).comp hg
    have hi : AEStronglyMeasurable ((Iio t).indicator F) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 (hc.aestronglyMeasurable measurableSet_Iio)
    have he : (Iio t).indicator F = F := by
      funext s
      by_cases hs : s < t
      · simp [hs]
      · have ht : ¬0 < t-s := by linarith
        simp [hs, F, heatDiv, hν, ht]
    rw [he] at hi
    exact hi
  have nonlinear_integrable_and_bound (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
      (u v : Path τ) (hu : GoodPath u) (hv : GoodPath v) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      IntegrableOn (fun s => heatDiv ν (t-s) (tensorProduct (evalPath u s) (evalPath v s))) (Icc 0 t) ∧
      ‖nonlinear ν u v t‖ ≤ 16 * Real.sqrt (τ / ν) * ‖u‖ * ‖v‖ := by
    let q := Q hτ.le u v
    let F (s : ℝ) : H3Vec := heatDiv ν (t-s) (q s)
    let M : ℝ := 8 * ‖u‖ * ‖v‖
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hq : Continuous q := Q_continuous hτ.le u v
    have hqB (s : ℝ) : ‖q s‖ ≤ M := Q_bound hτ.le u v hu hv s
    have hB (s : ℝ) (hs : s ∈ Icc 0 t) : ‖F s‖ ≤ (1 / Real.sqrt (ν*(t-s))) * M := by
      by_cases hst : s < t
      · exact (heatDiv_bound ν (t-s) hν (sub_pos.mpr hst) (q s)).trans
          (mul_le_mul_of_nonneg_left (hqB s) (by positivity))
      · have hst' : ¬0 < t-s := by linarith
        simp only [F, heatDiv, dif_pos hν, dif_neg hst', ContinuousLinearMap.zero_apply, norm_zero]
        positivity
    have hk := kernel_integral ν t hν ht.1
    have hAe : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖F s‖ ≤ (1 / Real.sqrt (ν*(t-s))) * M := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hB s hs
    have hFI : IntegrableOn F (Icc 0 t) :=
      (hk.1.mul_const M).mono' (kernel_global_measurable ν t hν q hq).restrict hAe
    have he : (fun s => heatDiv ν (t-s) (tensorProduct (evalPath u s) (evalPath v s)))
        =ᵐ[volume.restrict (Icc 0 t)] F := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hsτ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      simp only [evalPath_eq_extended hτ.le u s hsτ, evalPath_eq_extended hτ.le v s hsτ, F, q, Q]
    refine ⟨hFI.congr he.symm, ?_⟩
    unfold nonlinear
    rw [integral_congr_ae he]
    calc
      _ ≤ ∫ s in Icc (0 : ℝ) t, (1 / Real.sqrt (ν*(t-s))) * M :=
        norm_integral_le_of_norm_le (hk.1.mul_const M) hAe
      _ = (2 * Real.sqrt (t/ν)) * M := by rw [integral_mul_const, hk.2]
      _ ≤ (2 * Real.sqrt (τ/ν)) * M := by
        apply mul_le_mul_of_nonneg_right ?_ hM
        apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht.2 hν.le)
      _ = 16 * Real.sqrt (τ/ν) * ‖u‖ * ‖v‖ := by dsimp [M]; ring
  have forward_kernel_integrable (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 ≤ τ) :
      IntegrableOn (fun r => 1 / Real.sqrt (ν*r)) (Icc 0 τ) := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).2 (kernel_integral ν τ hν hτ).1
    have hf (r : ℝ) : τ - (τ-r) = r := by ring
    have hh : IntervalIntegrable (fun r => 1 / Real.sqrt (ν*r)) volume 0 τ := by
      simpa only [sub_zero, sub_self, hf] using (hi.comp_sub_left τ).symm
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).1 hh
  have positive_kernel_measurable (ν : ℝ) (hν : 0 < ν) (q : ℝ → H3Tensor) (hq : Continuous q) :
      AEStronglyMeasurable (fun r => heatDiv ν r (q r)) volume := by
    let F (r : ℝ) : H3Vec := heatDiv ν r (q r)
    have hc : ContinuousOn F (Ioi 0) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hg : Continuous (fun r : Ioi (0 : ℝ) => (r, q r)) :=
        continuous_id.prodMk (hq.comp continuous_subtype_val)
      exact (heatDiv_joint_continuous ν hν).comp hg
    have hi : AEStronglyMeasurable ((Ioi 0).indicator F) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 (hc.aestronglyMeasurable measurableSet_Ioi)
    have he : (Ioi 0).indicator F = F := by
      funext r
      by_cases hr : 0 < r
      · simp [hr]
      · simp [hr, F, heatDiv, hν]
    rw [he] at hi
    exact hi
  let V (ν : ℝ) (q : ℝ → H3Tensor) (t r : ℝ) : H3Vec :=
    (Iic t).indicator (fun r => heatDiv ν r (q (t-r))) r
  have V_measurable (ν : ℝ) (hν : 0 < ν) (q : ℝ → H3Tensor) (hq : Continuous q) (t : ℝ) :
      AEStronglyMeasurable (V ν q t) volume := by
    exact (positive_kernel_measurable ν hν (fun r => q (t-r))
      (hq.comp (continuous_const.sub continuous_id))).indicator measurableSet_Iic
  have V_bound (ν M : ℝ) (hν : 0 < ν) (hM : 0 ≤ M) (q : ℝ → H3Tensor)
      (hqB : ∀ r, ‖q r‖ ≤ M) (t r : ℝ) : ‖V ν q t r‖ ≤ (1 / Real.sqrt (ν*r)) * M := by
    by_cases hr : r ≤ t
    · simp only [V, Set.indicator_of_mem (show r ∈ Iic t from hr)]
      by_cases hpos : 0 < r
      · exact (heatDiv_bound ν r hν hpos _).trans
          (mul_le_mul_of_nonneg_left (hqB _) (by positivity))
      · simp only [heatDiv, dif_pos hν, dif_neg hpos, ContinuousLinearMap.zero_apply, norm_zero]
        positivity
    · simp only [V, Set.indicator_of_notMem (show r ∉ Iic t from hr), norm_zero]
      positivity
  have V_point_limit (ν : ℝ) (q : ℝ → H3Tensor) (hq : Continuous q)
      (t0 r : ℝ) (hr : r ≠ t0) : Tendsto (fun t => V ν q t r) (𝓝 t0) (𝓝 (V ν q t0 r)) := by
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hev : ∀ᶠ t in 𝓝 t0, r ≤ t := (eventually_gt_nhds hlt).mono (fun _ h => h.le)
      have he : (fun t => V ν q t r) =ᶠ[𝓝 t0] (fun t => heatDiv ν r (q (t-r))) := by
        filter_upwards [hev] with t ht
        simp only [V, Set.indicator_of_mem (show r ∈ Iic t from ht)]
      have hc : Continuous (fun t => heatDiv ν r (q (t-r))) :=
        (heatDiv ν r).continuous.comp (hq.comp (continuous_id.sub continuous_const))
      rw [show V ν q t0 r = heatDiv ν r (q (t0-r)) by simp [V, hlt.le]]
      exact hc.continuousAt.tendsto.congr' he.symm
    · have hev : ∀ᶠ t in 𝓝 t0, t < r := eventually_lt_nhds hgt
      have he : (fun t => V ν q t r) =ᶠ[𝓝 t0] (fun _ => 0) := by
        filter_upwards [hev] with t ht
        simp only [V, Set.indicator_of_notMem (show r ∉ Iic t from not_le_of_gt ht)]
      rw [show V ν q t0 r = 0 by simp [V, not_le_of_gt hgt]]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : H3Vec)) (𝓝 t0) (𝓝 0)).congr' he.symm
  have volterra_continuous (ν τ M : ℝ) (hν : 0 < ν) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
      (q : ℝ → H3Tensor) (hq : Continuous q) (hqB : ∀ r, ‖q r‖ ≤ M) :
      Continuous (fun t => ∫ r in Icc (0 : ℝ) τ, V ν q t r) := by
    apply continuous_iff_continuousAt.mpr
    intro t0
    have hn : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ t0 := by
      change volume {r : ℝ | ¬r ≠ t0} = 0
      simp
    have hlim : ∀ᵐ r ∂volume.restrict (Icc 0 τ),
        Tendsto (fun t => V ν q t r) (𝓝 t0) (𝓝 (V ν q t0 r)) := by
      filter_upwards [ae_restrict_of_ae hn] with r hr
      exact V_point_limit ν q hq t0 r hr
    exact tendsto_integral_filter_of_dominated_convergence
      (fun r => (1 / Real.sqrt (ν*r)) * M)
      (Eventually.of_forall (fun t => (V_measurable ν hν q hq t).restrict))
      (Eventually.of_forall (fun t => Eventually.of_forall (fun r => V_bound ν M hν hM q hqB t r)))
      ((forward_kernel_integrable ν τ hν hτ).mul_const M) hlim
  have nonlinear_eq_volterra (ν τ : ℝ) (hτ : 0 ≤ τ) (u v : Path τ) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      nonlinear ν u v t = ∫ r in Icc (0 : ℝ) τ, V ν (Q hτ u v) t r := by
    let q := Q hτ u v
    let F (s : ℝ) := heatDiv ν (t-s) (q s)
    have hraw : nonlinear ν u v t = ∫ s in Icc (0 : ℝ) t, F s := by
      unfold nonlinear
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      have hsτ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      simp only [evalPath_eq_extended hτ u s hsτ, evalPath_eq_extended hτ v s hsτ, F, q, Q]
    have hflip : (∫ s in Icc (0 : ℝ) t, F s) = ∫ r in Icc (0 : ℝ) t, heatDiv ν r (q (t-r)) := by
      simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      have hf (r : ℝ) : t - (t-r) = r := by ring
      have hh := intervalIntegral.integral_comp_sub_left (fun r => heatDiv ν r (q (t-r))) t (a := 0) (b := t)
      simpa only [sub_zero, sub_self, hf, F] using hh
    have hset : Icc (0 : ℝ) τ ∩ Iic t = Icc (0 : ℝ) t := by
      ext r
      simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · rintro ⟨⟨hr0, _⟩, hrt⟩
        exact ⟨hr0, hrt⟩
      · intro hr
        exact ⟨⟨hr.1, hr.2.trans ht.2⟩, hr.2⟩
    have hext : (∫ r in Icc (0 : ℝ) τ, V ν q t r) =
        ∫ r in Icc (0 : ℝ) t, heatDiv ν r (q (t-r)) := by
      unfold V
      rw [setIntegral_indicator measurableSet_Iic, hset]
    exact hraw.trans (hflip.trans hext.symm)
  have nonlinear_continuousOn (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
      (u v : Path τ) (hu : GoodPath u) (hv : GoodPath v) :
      ContinuousOn (nonlinear ν u v) (Icc 0 τ) := by
    have hc := volterra_continuous ν τ (8*‖u‖*‖v‖) hν hτ.le (by positivity)
      (Q hτ.le u v) (Q_continuous hτ.le u v) (Q_bound hτ.le u v hu hv)
    apply hc.continuousOn.congr
    intro t ht
    exact nonlinear_eq_volterra ν τ hτ.le u v t ht
  have physical_real (u : H3Vec) (hu : GoodCoefficients u) (k : Frequency) (j : Fin 3) :
      physicalCoefficient u (-k) j = star (physicalCoefficient u k j) := by
    change (((lambda (-k)^3 : ℝ) : ℂ)⁻¹) * u (-k) j =
      star ((((lambda k^3 : ℝ) : ℂ)⁻¹) * u k j)
    rw [lambda_neg, hu.2.1 k j]
    simp [star_mul, mul_comm]
  have tensor_component (u v : H3Vec) (k : Frequency) (ij : Fin 3 × Fin 3) :
      tensorProduct u v k ij = ((lambda k^3 : ℝ) : ℂ) *
        ∑' p : Frequency, physicalCoefficient u p ij.1 * physicalCoefficient v (k-p) ij.2 := by
    unfold tensorProduct
    rw [dif_pos (tensorSeries_mem u v)]
    change ((lambda k^3 : ℝ) : ℂ) *
      (∑' p : Frequency, outer (physicalCoefficient u p) (physicalCoefficient v (k-p))) ij = _
    apply congrArg (fun z : ℂ => ((lambda k^3 : ℝ) : ℂ) * z)
    have h := (EuclideanSpace.proj ij).map_tsum (ShiftedProduct.outer_series_summable u v k)
    change (∑' p : Frequency, outer (physicalCoefficient u p) (physicalCoefficient v (k-p))) ij =
      ∑' p : Frequency, outer (physicalCoefficient u p) (physicalCoefficient v (k-p)) ij at h
    exact h
  have tensor_real (u v : H3Vec) (hu : GoodCoefficients u) (hv : GoodCoefficients v) :
      ∀ k ij, tensorProduct u v (-k) ij = star (tensorProduct u v k ij) := by
    intro k ij
    let e : Frequency ≃ Frequency :=
      { toFun := fun p => -p
        invFun := fun p => -p
        left_inv := by intro p; simp
        right_inv := by intro p; simp }
    have hsub (p : Frequency) : (-k)-(-p) = -(k-p) := by abel
    have hs : (∑' p : Frequency, physicalCoefficient u p ij.1 * physicalCoefficient v ((-k)-p) ij.2) =
        star (∑' p : Frequency, physicalCoefficient u p ij.1 * physicalCoefficient v (k-p) ij.2) := by
      calc
        _ = ∑' p : Frequency, physicalCoefficient u (-p) ij.1 * physicalCoefficient v ((-k)-(-p)) ij.2 := by
          exact (e.tsum_eq (fun p => physicalCoefficient u p ij.1 * physicalCoefficient v ((-k)-p) ij.2)).symm
        _ = ∑' p : Frequency, star (physicalCoefficient u p ij.1 * physicalCoefficient v (k-p) ij.2) := by
          apply tsum_congr
          intro p
          rw [hsub, physical_real u hu, physical_real v hv]
          simp [star_mul, mul_comm]
        _ = _ := tsum_star.symm
    rw [tensor_component, tensor_component, lambda_neg, hs]
    simp [star_mul, mul_comm]
  have heatDivLinear_real (ν t : ℝ) (k : Frequency) (Tminus Tplus : CTensor)
      (hT : ∀ ij, Tminus ij = star (Tplus ij)) (j : Fin 3) :
      heatDivLinear ν t (-k) Tminus j = star (heatDivLinear ν t k Tplus j) := by
    have hf : heatFactor ν t (-k) = heatFactor ν t k := by simp [heatFactor, kSq_neg]
    fin_cases j <;>
      simp [heatDivLinear, hf, kSq_neg, lerayLinear, divergenceLinear,
        frequencyDot, frequencyComplex, Fin.sum_univ_succ, hT, star_mul, mul_comm] <;> ring
  have projection_dot_zero (k : Frequency) (v : CSpace) : frequencyDot k (lerayLinear k v) = 0 := by
    by_cases hk : kSq k = 0
    · have hzero : k = 0 := by
        funext j
        have hj : (k j : ℝ)^2 ≤ kSq k :=
          Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j)
        have hjR : (k j : ℝ) = 0 := by
          apply sq_eq_zero_iff.mp
          exact le_antisymm (by simpa only [hk] using hj) (sq_nonneg _)
        exact_mod_cast hjR
      subst k
      simp [frequencyDot]
    · have hkC : (kSq k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hq : frequencyDot k (frequencyComplex k) = (kSq k : ℂ) := by
        simp [frequencyDot, frequencyComplex, kSq, Fin.sum_univ_succ, pow_two]
      change frequencyDot k (v - (kSq k : ℂ)⁻¹ • (frequencyDot k v • frequencyComplex k)) = 0
      rw [map_sub, map_smul, map_smul, hq]
      simp only [smul_eq_mul]
      field_simp
      <;> ring
  have heatDiv_good (ν t : ℝ) (hν : 0 < ν) (T : H3Tensor)
      (hT : ∀ k ij, T (-k) ij = star (T k ij)) : GoodCoefficients (heatDiv ν t T) := by
    by_cases ht : 0 < t
    · refine ⟨?_, ?_, ?_⟩
      · rw [heatDiv_apply ν t hν ht T 0]
        simp [heatDivLinear, divergenceLinear]
      · intro k j
        rw [heatDiv_apply ν t hν ht T (-k), heatDiv_apply ν t hν ht T k]
        exact heatDivLinear_real ν t k (T (-k)) (T k) (hT k) j
      · intro k
        rw [heatDiv_apply ν t hν ht T k]
        have hd (w : CSpace) : frequencyDot k w = ∑ j, (k j : ℂ) * w j := by simp [frequencyDot]
        rw [← hd]
        change frequencyDot k ((heatFactor ν t k : ℂ) • lerayLinear k (divergenceLinear k (T k))) = 0
        rw [map_smul, projection_dot_zero, smul_zero]
    · simp [heatDiv, hν, ht, GoodCoefficients]
  have integral_good {α : Type} [MeasurableSpace α] (μ : Measure α) (F : α → H3Vec)
      (hF : Integrable F μ) (hgood : ∀ᵐ s ∂μ, GoodCoefficients (F s)) :
      GoodCoefficients (∫ s, F s ∂μ) := by
    let E (k : Frequency) (j : Fin 3) : H3Vec →L[ℂ] ℂ :=
      (EuclideanSpace.proj j).comp (lp.evalCLM ℂ (fun _ : Frequency => CSpace) 2 k)
    have heval (k : Frequency) (j : Fin 3) : (∫ s, F s ∂μ) k j = ∫ s, F s k j ∂μ := by
      exact ((E k j).integral_comp_comm hF).symm
    refine ⟨?_, ?_, ?_⟩
    · have hh := (lp.evalCLM ℂ (fun _ : Frequency => CSpace) 2 0).integral_comp_comm hF
      change (∫ s, F s ∂μ) 0 = 0
      change (∫ s, F s 0 ∂μ) = (∫ s, F s ∂μ) 0 at hh
      rw [← hh]
      apply integral_eq_zero_of_ae
      filter_upwards [hgood] with s hs
      exact hs.1
    · intro k j
      rw [heval, heval]
      change (∫ s, F s (-k) j ∂μ) = (starRingEnd ℂ) (∫ s, F s k j ∂μ)
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards [hgood] with s hs
      exact hs.2.1 k j
    · intro k
      let L : H3Vec →L[ℂ] ℂ := ∑ j : Fin 3, (k j : ℂ) • E k j
      have hh := L.integral_comp_comm hF
      have hh' : (∑ j, (k j : ℂ) * (∫ s, F s ∂μ) k j) = ∫ s, (∑ j, (k j : ℂ) * F s k j) ∂μ := by
        change (∫ s, (∑ j, (k j : ℂ) * F s k j) ∂μ) = (∑ j, (k j : ℂ) * (∫ s, F s ∂μ) k j) at hh
        exact hh.symm
      rw [hh']
      apply integral_eq_zero_of_ae
      filter_upwards [hgood] with s hs
      exact hs.2.2 k
  have evalPath_good {τ : ℝ} (u : Path τ) (hu : GoodPath u) (s : ℝ) : GoodCoefficients (evalPath u s) := by
    by_cases hs : s ∈ Icc (0 : ℝ) τ
    · simpa only [evalPath, dif_pos hs] using hu ⟨s, hs⟩
    · simp [evalPath, hs, GoodCoefficients]
  have nonlinear_good (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
      (u v : Path τ) (hu : GoodPath u) (hv : GoodPath v) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      GoodCoefficients (nonlinear ν u v t) := by
    apply integral_good (volume.restrict (Icc 0 t)) _
      (nonlinear_integrable_and_bound ν τ hν hτ u v hu hv t ht).1
    exact Eventually.of_forall (fun s => heatDiv_good ν (t-s) hν _
      (tensor_real _ _ (evalPath_good u hu s) (evalPath_good v hv s)))
  refine ⟨?_, nonlinear_continuousOn ν τ hν hτ u v hu hv, ?_, ?_⟩
  · intro t ht
    exact (nonlinear_integrable_and_bound ν τ hν hτ u v hu hv t ht).1
  · intro t ht
    exact nonlinear_good ν τ hν hτ u v hu hv t ht
  · intro t ht
    exact (nonlinear_integrable_and_bound ν τ hν hτ u v hu hv t ht).2


                                                                              
theorem nonlinear_difference (ν τ A : ℝ) (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A)
    (u v : Path τ) (hu : GoodPath u) (hv : GoodPath v)
    (hbu : ‖u‖ ≤ 2 * A) (hbv : ‖v‖ ≤ 2 * A) :
    ∀ t ∈ Icc (0 : ℝ) τ,
      ‖nonlinear ν u u t - nonlinear ν v v t‖ ≤
      (64 * A * Real.sqrt (τ / ν)) * ‖u - v‖ := by
  have hgsub (a b : H3Vec) (ha : GoodCoefficients a) (hb : GoodCoefficients b) : GoodCoefficients (a-b) := by
    refine ⟨?_, ?_, ?_⟩
    · change a 0-b 0 = 0
      rw [ha.1, hb.1, sub_self]
    · intro k j
      change a (-k) j-b (-k) j = star (a k j-b k j)
      rw [ha.2.1 k j, hb.2.1 k j]
      simp
    · intro k
      change (∑ j, (k j : ℂ) * (a k j-b k j)) = 0
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [ha.2.2 k, hb.2.2 k, sub_self]
  have hd : GoodPath (u-v) := by
    intro s
    change GoodCoefficients (u s-v s)
    exact hgsub _ _ (hu s) (hv s)
  have hsubleft (a b c : H3Vec) : tensorProduct (a-b) c = tensorProduct a c-tensorProduct b c := by
    have h := tensorProduct_bilinear.1 (a-b) b c
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hsubright (a b c : H3Vec) : tensorProduct a (b-c) = tensorProduct a b-tensorProduct a c := by
    have h := tensorProduct_bilinear.2.1 a (b-c) c
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have heval (a b : Path τ) (s : ℝ) : evalPath (a-b) s = evalPath a s-evalPath b s := by
    by_cases hs : s ∈ Icc (0 : ℝ) τ <;> simp [evalPath, hs]
  intro t ht
  have huu := (nonlinear_properties ν τ hν hτ u u hu hu).1 t ht
  have hvv := (nonlinear_properties ν τ hν hτ v v hv hv).1 t ht
  have hdu := (nonlinear_properties ν τ hν hτ (u-v) u hd hu).1 t ht
  have hvd := (nonlinear_properties ν τ hν hτ v (u-v) hv hd).1 t ht
  have hid : nonlinear ν u u t-nonlinear ν v v t = nonlinear ν (u-v) u t+nonlinear ν v (u-v) t := by
    unfold nonlinear
    rw [← integral_sub huu hvv, ← integral_add hdu hvd]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun s => by
      simp_rw [heval]
      rw [← map_sub]
      have hp : tensorProduct (evalPath u s) (evalPath u s)-tensorProduct (evalPath v s) (evalPath v s) =
          tensorProduct (evalPath u s-evalPath v s) (evalPath u s)+
          tensorProduct (evalPath v s) (evalPath u s-evalPath v s) := by
        rw [hsubleft, hsubright]
        abel
      rw [hp, map_add])
  calc
    _ = ‖nonlinear ν (u-v) u t+nonlinear ν v (u-v) t‖ := by rw [hid]
    _ ≤ ‖nonlinear ν (u-v) u t‖+‖nonlinear ν v (u-v) t‖ := norm_add_le _ _
    _ ≤ 16 * Real.sqrt (τ/ν) * ‖u-v‖ * ‖u‖ + 16 * Real.sqrt (τ/ν) * ‖v‖ * ‖u-v‖ :=
      add_le_add ((nonlinear_properties ν τ hν hτ (u-v) u hd hu).2.2.2 t ht)
        ((nonlinear_properties ν τ hν hτ v (u-v) hv hd).2.2.2 t ht)
    _ = (16 * Real.sqrt (τ/ν) * ‖u-v‖) * (‖u‖+‖v‖) := by ring
    _ ≤ (16 * Real.sqrt (τ/ν) * ‖u-v‖) * (4*A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (64*A*Real.sqrt (τ/ν)) * ‖u-v‖ := by ring


                                                                                           
theorem linear_properties (ν τ M K : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (u0 : H3Vec) (h0 : GoodCoefficients u0)
    (hu0 : ‖u0‖ ≤ M) (h : Path τ) (hh : GoodPath h) (hsize : ‖h‖ ≤ K) :
    (∀ t ∈ Icc (0 : ℝ) τ,
      IntegrableOn (fun s => heat ν (t - s) (lerayH3 (evalPath h s))) (Icc 0 t)) ∧
    ContinuousOn (linear ν u0 h) (Icc 0 τ) ∧
    (∀ t ∈ Icc (0 : ℝ) τ, GoodCoefficients (linear ν u0 h t)) ∧
    (∀ t ∈ Icc (0 : ℝ) τ, ‖linear ν u0 h t‖ ≤ M + τ * K) ∧
    linear ν u0 h 0 = u0 := by
  let timeClamp (τ : ℝ) (hτ : 0 ≤ τ) (s : ℝ) : Icc (0 : ℝ) τ :=
    ⟨max 0 (min τ s), le_max_left _ _, max_le hτ (min_le_left _ _)⟩
  have timeClamp_continuous (τ : ℝ) (hτ : 0 ≤ τ) : Continuous (timeClamp τ hτ) := by
    unfold timeClamp
    fun_prop
  let extended {τ : ℝ} (hτ : 0 ≤ τ) (u : Path τ) (s : ℝ) : H3Vec := u (timeClamp τ hτ s)
  have extended_continuous {τ : ℝ} (hτ : 0 ≤ τ) (u : Path τ) : Continuous (extended hτ u) :=
    u.continuous.comp (timeClamp_continuous τ hτ)
  have evalPath_eq_extended {τ : ℝ} (hτ : 0 ≤ τ) (u : Path τ) (s : ℝ) (hs : s ∈ Icc 0 τ) :
      evalPath u s = extended hτ u s := by
    simp only [evalPath, dif_pos hs, extended]
    apply congrArg u
    apply Subtype.ext
    simp only [timeClamp, min_eq_right hs.2, max_eq_right hs.1]
  have integral_good {α : Type} [MeasurableSpace α] (μ : Measure α) (F : α → H3Vec)
      (hF : Integrable F μ) (hgood : ∀ᵐ s ∂μ, GoodCoefficients (F s)) :
      GoodCoefficients (∫ s, F s ∂μ) := by
    let E (k : Frequency) (j : Fin 3) : H3Vec →L[ℂ] ℂ :=
      (EuclideanSpace.proj j).comp (lp.evalCLM ℂ (fun _ : Frequency => CSpace) 2 k)
    have heval (k : Frequency) (j : Fin 3) : (∫ s, F s ∂μ) k j = ∫ s, F s k j ∂μ := by
      exact ((E k j).integral_comp_comm hF).symm
    refine ⟨?_, ?_, ?_⟩
    · have hh := (lp.evalCLM ℂ (fun _ : Frequency => CSpace) 2 0).integral_comp_comm hF
      change (∫ s, F s ∂μ) 0 = 0
      change (∫ s, F s 0 ∂μ) = (∫ s, F s ∂μ) 0 at hh
      rw [← hh]
      apply integral_eq_zero_of_ae
      filter_upwards [hgood] with s hs
      exact hs.1
    · intro k j
      rw [heval, heval]
      change (∫ s, F s (-k) j ∂μ) = (starRingEnd ℂ) (∫ s, F s k j ∂μ)
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards [hgood] with s hs
      exact hs.2.1 k j
    · intro k
      let L : H3Vec →L[ℂ] ℂ := ∑ j : Fin 3, (k j : ℂ) • E k j
      have hh := L.integral_comp_comm hF
      have hh' : (∑ j, (k j : ℂ) * (∫ s, F s ∂μ) k j) = ∫ s, (∑ j, (k j : ℂ) * F s k j) ∂μ := by
        change (∫ s, (∑ j, (k j : ℂ) * F s k j) ∂μ) = (∑ j, (k j : ℂ) * (∫ s, F s ∂μ) k j) at hh
        exact hh.symm
      rw [hh']
      apply integral_eq_zero_of_ae
      filter_upwards [hgood] with s hs
      exact hs.2.2 k
  have evalPath_good {τ : ℝ} (u : Path τ) (hu : GoodPath u) (s : ℝ) : GoodCoefficients (evalPath u s) := by
    by_cases hs : s ∈ Icc (0 : ℝ) τ
    · simpa only [evalPath, dif_pos hs] using hu ⟨s, hs⟩
    · simp [evalPath, hs, GoodCoefficients]
  have heat_joint (ν : ℝ) (hν : 0 < ν) :
      Continuous (fun z : Ici (0 : ℝ) × H3Vec => heat ν z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hsmall : Tendsto (fun z : Ici (0 : ℝ) × H3Vec => heat ν z.1 (z.2-s.2)) (𝓝 s) (𝓝 0) := by
      have hc : Tendsto (fun z : Ici (0 : ℝ) × H3Vec => ‖z.2-s.2‖) (𝓝 s) (𝓝 0) := by
        simpa using ((continuous_snd.sub (continuous_const : Continuous (fun _ : Ici (0 : ℝ) × H3Vec => s.2))).norm.continuousAt.tendsto (x := s))
      have hb : ∀ z : Ici (0 : ℝ) × H3Vec, ‖heat ν z.1 (z.2-s.2)‖ ≤ ‖z.2-s.2‖ := by
        intro z
        exact (heat_properties ν hν).2.1 (z.1:ℝ) (show 0 ≤ (z.1:ℝ) from z.1.property) (z.2-s.2)
      exact squeeze_zero_norm' (Eventually.of_forall hb) hc
    have hsc : Continuous (fun t : Ici (0 : ℝ) => heat ν t s.2) :=
      (continuousOn_iff_continuous_domRestrict).1 ((heat_properties ν hν).1 s.2)
    have hother : Tendsto (fun z : Ici (0 : ℝ) × H3Vec => heat ν z.1 s.2 - heat ν s.1 s.2)
        (𝓝 s) (𝓝 0) := by
      simpa using ((hsc.comp continuous_fst).continuousAt.tendsto (x := s)).sub
        (tendsto_const_nhds : Tendsto (fun _ : Ici (0 : ℝ) × H3Vec => heat ν s.1 s.2) (𝓝 s) (𝓝 (heat ν s.1 s.2)))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := (hsmall.add hother).norm
    convert hh using 1
    · funext z
      congr 1
      rw [map_sub]
      abel
    · simp
  let F (ν τ : ℝ) (hτ : 0 ≤ τ) (h : Path τ) (t s : ℝ) : H3Vec :=
    heat ν (max 0 (t-s)) (lerayH3 (extended hτ h s))
  have F_continuous (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 ≤ τ) (h : Path τ) :
      Continuous (Function.uncurry (F ν τ hτ h)) := by
    let g (z : ℝ × ℝ) : Ici (0 : ℝ) × H3Vec :=
      (⟨max 0 (z.1-z.2), by change 0 ≤ max 0 (z.1-z.2); exact le_max_left _ _⟩, lerayH3 (extended hτ h z.2))
    have hg : Continuous g := by
      apply Continuous.prodMk
      · exact (continuous_const.max (continuous_fst.sub continuous_snd)).subtype_mk _
      · exact lerayH3.continuous.comp ((extended_continuous hτ h).comp continuous_snd)
    exact (heat_joint ν hν).comp hg
  let f := F ν τ hτ.le h
  have hf : Continuous (Function.uncurry f) := F_continuous ν τ hν hτ.le h
  have hfc (t : ℝ) : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
  have he (t : ℝ) (ht : t ∈ Icc 0 τ) (s : ℝ) (hs : s ∈ Icc 0 t) :
      heat ν (t-s) (lerayH3 (evalPath h s)) = f t s := by
    have hsτ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
    rw [evalPath_eq_extended hτ.le h s hsτ]
    simp only [f, F, max_eq_right (sub_nonneg.mpr hs.2)]
  have hI (t : ℝ) (ht : t ∈ Icc 0 τ) : IntegrableOn
      (fun s => heat ν (t-s) (lerayH3 (evalPath h s))) (Icc 0 t) := by
    apply ((hfc t).integrableOn_Icc).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (he t ht s hs).symm
  have hJ (t : ℝ) (ht : t ∈ Icc 0 τ) :
      (∫ s in Icc (0 : ℝ) t, heat ν (t-s) (lerayH3 (evalPath h s))) = ∫ s in 0..t, f t s := by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (he t ht)
  have hpath : Continuous (fun t : ℝ => heat ν (max 0 t) u0 + ∫ s in 0..t, f t s) := by
    have hc : Continuous (fun t : ℝ => heat ν (max 0 t) u0) := by
      have hg : Continuous (fun t : ℝ => (⟨max 0 t, by change 0 ≤ max 0 t; exact le_max_left _ _⟩ : Ici (0 : ℝ))) :=
        (continuous_const.max continuous_id).subtype_mk _
      exact ((heat_joint ν hν).comp (hg.prodMk continuous_const))
    exact hc.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_id)
  have hcont : ContinuousOn (linear ν u0 h) (Icc 0 τ) := by
    apply hpath.continuousOn.congr
    intro t ht
    simp only [linear, max_eq_right ht.1, hJ t ht]
  have hgadd (a b : H3Vec) (ha : GoodCoefficients a) (hb : GoodCoefficients b) : GoodCoefficients (a+b) := by
    refine ⟨?_, ?_, ?_⟩
    · change a 0+b 0=0
      rw [ha.1, hb.1, add_zero]
    · intro k j
      change a (-k) j+b (-k) j = star (a k j+b k j)
      rw [ha.2.1 k j, hb.2.1 k j]
      simp
    · intro k
      change (∑ j, (k j : ℂ) * (a k j+b k j))=0
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [ha.2.2 k, hb.2.2 k, add_zero]
  refine ⟨hI, hcont, ?_, ?_, ?_⟩
  · intro t ht
    apply hgadd _ _ ((heat_properties ν hν).2.2.1 t ht.1 u0 h0)
    apply integral_good (volume.restrict (Icc 0 t)) _ (hI t ht)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply (heat_properties ν hν).2.2.1 (t-s) (sub_nonneg.mpr hs.2)
    exact lerayH3_preserves _ (evalPath_good h hh s)
  · intro t ht
    have hB : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        ‖heat ν (t-s) (lerayH3 (evalPath h s))‖ ≤ K := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hsτ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      calc
        _ ≤ ‖lerayH3 (evalPath h s)‖ := (heat_properties ν hν).2.1 _ (sub_nonneg.mpr hs.2) _
        _ ≤ ‖evalPath h s‖ := lerayH3_norm_le _
        _ = ‖h ⟨s, hsτ⟩‖ := by simp [evalPath, hsτ]
        _ ≤ ‖h‖ := h.norm_coe_le_norm _
        _ ≤ K := hsize
    calc
      _ ≤ ‖heat ν t u0‖ + ‖∫ s in Icc (0 : ℝ) t, heat ν (t-s) (lerayH3 (evalPath h s))‖ := norm_add_le _ _
      _ ≤ M + ∫ s in Icc (0 : ℝ) t, K := add_le_add ((heat_properties ν hν).2.1 t ht.1 u0 |>.trans hu0)
        (norm_integral_le_of_norm_le continuous_const.integrableOn_Icc hB)
      _ = M + t*K := by simp [integral_const, Real.volume_real_Icc_of_le ht.1]
      _ ≤ M + τ*K := by nlinarith [ht.2]
  · have hz : (∫ s in Icc (0 : ℝ) 0, heat ν (0-s) (lerayH3 (evalPath h s))) = 0 := by simp
    rw [linear, hz, add_zero]
    exact (heat_properties ν hν).2.2.2 u0


                                                                                               
theorem local_mild_solution (ν M K : ℝ) (hν : 0 < ν) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (u0 : H3Vec) (h0 : GoodCoefficients u0) (hu0 : ‖u0‖ ≤ M)
    (h : Path (restartTau ν M K)) (hh : GoodPath h) (hsize : ‖h‖ ≤ K) :
    ∃ w : Path (restartTau ν M K), GoodPath w ∧ ‖w‖ ≤ 2 * (M + 1) ∧
      (∀ t, w t = linear ν u0 h t - nonlinear ν w w t) ∧
      w ⟨0, ⟨le_rfl, (restartTau_pos ν M K hν hM hK).le⟩⟩ = u0 ∧
      ∀ v : Path (restartTau ν M K), GoodPath v → ‖v‖ ≤ 2 * (M + 1) →
        (∀ t, v t = linear ν u0 h t - nonlinear ν v v t) → v = w := by
  classical
  let τ := restartTau ν M K
  let A := M+1
  have hτ : 0 < τ := restartTau_pos ν M K hν hM hK
  have hA : 0 < A := by dsimp [A]; linarith
  have hc := restart_constants ν M K hν hM hK
  have hlin := linear_properties ν τ M K hν hτ hM hK u0 h0 hu0 h hh hsize
  have hclosed : IsClosed {w : Path τ | GoodPath w} := by
    have he : {w : Path τ | GoodPath w} = ⋂ t : Icc (0 : ℝ) τ, {w : Path τ | GoodCoefficients (w t)} := by
      ext w
      simp [GoodPath]
    rw [he]
    exact isClosed_iInter (fun t => goodCoefficients_closed.preimage (continuous_eval_const t))
  let S : Set (Path τ) := {w | GoodPath w ∧ ‖w‖ ≤ 2*A}
  have hS : IsClosed S := hclosed.inter (isClosed_le continuous_norm continuous_const)
  let B := {w : Path τ // w ∈ S}
  letI : CompleteSpace B := hS.isComplete.completeSpace_coe
  letI : Nonempty B := ⟨⟨0, by
    constructor
    · intro t
      simp [GoodCoefficients]
    · simpa using (show 0 ≤ 2*A by positivity)⟩⟩
  have hgsub (a b : H3Vec) (ha : GoodCoefficients a) (hb : GoodCoefficients b) : GoodCoefficients (a-b) := by
    refine ⟨?_, ?_, ?_⟩
    · change a 0-b 0=0
      rw [ha.1, hb.1, sub_self]
    · intro k j
      change a (-k) j-b (-k) j=star (a k j-b k j)
      rw [ha.2.1 k j, hb.2.1 k j]
      simp
    · intro k
      change (∑ j, (k j : ℂ)*(a k j-b k j))=0
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [ha.2.2 k, hb.2.2 k, sub_self]
  let make (w : B) : Path τ :=
    ⟨fun t => linear ν u0 h t - nonlinear ν w.val w.val t,
      (continuousOn_iff_continuous_domRestrict).1
        (hlin.2.1.sub ((nonlinear_properties ν τ hν hτ w.val w.val w.property.1 w.property.1).2.1))⟩
  have hmake (w : B) : make w ∈ S := by
    constructor
    · intro t
      exact hgsub _ _ (hlin.2.2.1 t t.property)
        ((nonlinear_properties ν τ hν hτ w.val w.val w.property.1 w.property.1).2.2.1 t t.property)
    · apply ((make w).norm_le (by positivity : 0 ≤ 2*A)).2
      intro t
      have hn := (nonlinear_properties ν τ hν hτ w.val w.val w.property.1 w.property.1).2.2.2 t t.property
      have hsq : ‖w.val‖^2 ≤ (2*A)^2 := pow_le_pow_left₀ (norm_nonneg _) w.property.2 2
      have hbudget : ‖nonlinear ν w.val w.val t‖ ≤ A/2 := by
        calc
          _ ≤ (16 * Real.sqrt (τ/ν)) * ‖w.val‖^2 := by nlinarith [hn]
          _ ≤ (16 * Real.sqrt (τ/ν)) * (2*A)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 64*A^2*Real.sqrt (τ/ν) := by ring
          _ ≤ A/2 := hc.2.2.1
      have hl : ‖linear ν u0 h t‖ ≤ A := (hlin.2.2.2.1 t t.property).trans (by dsimp [A]; linarith [hc.1])
      exact (norm_sub_le _ _).trans (by linarith)
  let T : B → B := fun w => ⟨make w, hmake w⟩
  have hT : ContractingWith (1/2 : NNReal) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    change dist (make a) (make b) ≤ ((1/2 : NNReal):ℝ)*dist a.val b.val
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    apply ((make a-make b).norm_le (by positivity : 0 ≤ ((1/2 : NNReal):ℝ)*‖a.val-b.val‖)).2
    intro t
    change ‖linear ν u0 h t-nonlinear ν a.val a.val t-(linear ν u0 h t-nonlinear ν b.val b.val t)‖ ≤ _
    have he : linear ν u0 h t-nonlinear ν a.val a.val t-(linear ν u0 h t-nonlinear ν b.val b.val t) =
        -(nonlinear ν a.val a.val t-nonlinear ν b.val b.val t) := by abel
    rw [he, norm_neg]
    calc
      _ ≤ (64*A*Real.sqrt (τ/ν))*‖a.val-b.val‖ :=
        nonlinear_difference ν τ A hν hτ hA.le a.val b.val a.property.1 b.property.1 a.property.2 b.property.2 t t.property
      _ ≤ (1/2)*‖a.val-b.val‖ := mul_le_mul_of_nonneg_right hc.2.2.2 (norm_nonneg _)
      _ = _ := by norm_num
  let w : B := hT.fixedPoint T
  have hw : T w=w := hT.fixedPoint_isFixedPt
  have hweq : ∀ t, w.val t=linear ν u0 h t-nonlinear ν w.val w.val t := by
    intro t
    exact (congrArg (fun z : B => z.val t) hw).symm
  refine ⟨w.val, w.property.1, w.property.2, hweq, ?_, ?_⟩
  · rw [hweq]
    have hz : nonlinear ν w.val w.val 0=0 := by simp [nonlinear]
    rw [hz, sub_zero]
    exact hlin.2.2.2.2
  · intro v hv hsizev hveq
    let b : B := ⟨v, hv, hsizev⟩
    have hb : T b=b := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      exact (hveq t).symm
    exact congrArg Subtype.val (hT.fixedPoint_unique hb)


end JustCheckin.A1
