import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

                                                
                                                                        
                                                                             

namespace ClayWording.NonlinearSource.Payment

open Set MeasureTheory

theorem integrating_factor_comparison
    (mu C dm c : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hmu : ∀ t ∈ Icc 0 T, HasDerivAt mu (dm t) t)
    (hC : ∀ t ∈ Icc 0 T, HasDerivAt C (c t) t)
    (hrate : ∀ t ∈ Icc 0 T, dm t ≤ c t * mu t) :
    ∀ t ∈ Icc 0 T, mu t ≤ mu 0 * Real.exp (C t - C 0) := by
  let g := fun t => mu t * Real.exp (-C t)
  let dg := fun t => dm t * Real.exp (-C t) + mu t *
    (Real.exp (-C t) * (-c t))
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt g (dg t) t := by
    intro t ht
    exact (hmu t ht).mul ((hC t ht).neg.exp)
  have hc : ContinuousOn g (Icc 0 T) := by
    intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  have hn : ∀ t ∈ Icc 0 T, dg t ≤ 0 := by
    intro t ht
    calc
      dg t = (dm t - c t * mu t) * Real.exp (-C t) := by dsimp [dg]; ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hrate t ht))
        (le_of_lt (Real.exp_pos _))
  have hg : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hn t (interior_subset ht))
  intro t ht
  have hle : mu t / Real.exp (C t) ≤ mu 0 / Real.exp (C 0) := by
    simpa only [g, Real.exp_neg, div_eq_mul_inv] using hg ⟨le_rfl, hT⟩ ht ht.1
  calc
    mu t ≤ (mu 0 / Real.exp (C 0)) * Real.exp (C t) :=
      (div_le_iff₀ (Real.exp_pos _)).mp hle
    _ = mu 0 * Real.exp (C t - C 0) := by rw [Real.exp_sub]; ring

theorem integral_source_payment
    (mu C dm c r : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hmu : ∀ t ∈ Icc 0 T, HasDerivAt mu (dm t) t)
    (hC : ∀ t ∈ Icc 0 T, HasDerivAt C (c t) t)
    (hrate : ∀ t ∈ Icc 0 T, dm t ≤ c t * mu t)
    (hc_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ c t)
    (hr : ∀ t ∈ Icc 0 T, r t ≤ c t * mu t)
    (hc : ContinuousOn c (Icc 0 T))
    (hir : IntervalIntegrable r volume 0 T) :
    (∫ t in 0..T, r t) ≤ mu 0 * (Real.exp (C T - C 0) - 1) := by
  let w := fun t => mu 0 * Real.exp (C t - C 0)
  let dw := fun t => mu 0 * Real.exp (C t - C 0) * c t
  have hcomp := integrating_factor_comparison mu C dm c T hT hmu hC hrate
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt w (dw t) t := by
    intro t ht
    convert (((hC t ht).sub_const (C 0)).exp).const_mul (mu 0) using 1 <;> dsimp [w,dw] <;> ring
  have hcontC : ContinuousOn C (Icc 0 T) := by
    intro t ht
    exact (hC t ht).continuousAt.continuousWithinAt
  have hcdw : ContinuousOn dw (Icc 0 T) := by
    exact ((continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (hcontC.sub continuousOn_const))).mul hc)
  have hiw : IntervalIntegrable dw volume 0 T := hcdw.intervalIntegrable_of_Icc hT
  have heq : (∫ t in 0..T, dw t) = w T - w 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      exact hd t (by simpa only [uIcc_of_le hT] using ht)
    · exact hiw
  have hle : (∫ t in 0..T, r t) ≤ ∫ t in 0..T, dw t := by
    apply intervalIntegral.integral_mono_on hT hir hiw
    intro t ht
    calc
      r t ≤ c t * mu t := hr t ht
      _ ≤ c t * (mu 0 * Real.exp (C t - C 0)) :=
        mul_le_mul_of_nonneg_left (hcomp t ht) (hc_nonneg t ht)
      _ = dw t := by dsimp [dw]; ring
  calc
    (∫ t in 0..T, r t) ≤ ∫ t in 0..T, dw t := hle
    _ = mu 0 * (Real.exp (C T - C 0) - 1) := by rw [heq]; dsimp [w]; simp; ring

theorem source_payment_with_cap (source mu0 Cdiff M : ℝ)
    (hsource : source ≤ mu0 * (Real.exp Cdiff - 1))
    (hmu0 : 0 ≤ mu0) (hcap : Cdiff ≤ M) :
    source ≤ mu0 * (Real.exp M - 1) := by
  exact hsource.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr hcap) 1) hmu0)

end ClayWording.NonlinearSource.Payment

#print axioms ClayWording.NonlinearSource.Payment.integrating_factor_comparison
#print axioms ClayWording.NonlinearSource.Payment.integral_source_payment
#print axioms ClayWording.NonlinearSource.Payment.source_payment_with_cap
