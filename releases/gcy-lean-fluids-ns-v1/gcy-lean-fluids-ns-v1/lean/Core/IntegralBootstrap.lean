import SingularKernel

noncomputable section
open Set MeasureTheory
namespace ForcedBreakdown

theorem singular_integral_bound (W : ℝ → ℝ) (t R : ℝ) (ht : 0 ≤ t)
    (hW : ContinuousOn W (Icc 0 t)) (hW0 : ∀ s ∈ Icc 0 t, 0 ≤ W s)
    (hWR : ∀ s ∈ Icc 0 t, W s ≤ R) :
    (∫ s in (0:ℝ)..t, (t-s)^(-(1:ℝ)/2)*(W s)^2) ≤ 2*Real.sqrt t*R^2 := by
  have hc : ContinuousOn (fun s => (W s)^2) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    convert hW.mul hW using 1
    funext s
    exact pow_two (W s)
  have hfi := (integrable_shifted_half_power t).mul_continuousOn hc
  have hgi := (integrable_shifted_half_power t).mul_const (R^2)
  have hle : ∀ s ∈ Icc (0:ℝ) t,
      (t-s)^(-(1:ℝ)/2)*(W s)^2 ≤ (t-s)^(-(1:ℝ)/2)*R^2 := by
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    nlinarith [hW0 s hs,hWR s hs]
  calc
    _ ≤ ∫ s in (0:ℝ)..t, (t-s)^(-(1:ℝ)/2)*R^2 :=
      intervalIntegral.integral_mono_on ht hfi hgi hle
    _ = _ := by rw [intervalIntegral.integral_mul_const,integral_shifted_half_power]

theorem integral_quadratic_bootstrap (W : ℝ → ℝ) (T A C : ℝ)
    (hT : 0 ≤ T) (hA : 0 < A) (hC : 0 ≤ C)
    (hsmall : (2*C*Real.sqrt T)*(2*A) ≤ 1/4)
    (hW : ContinuousOn W (Icc 0 T)) (hW0 : ∀ s ∈ Icc 0 T, 0 ≤ W s)
    (hzero : W 0 ≤ A)
    (hQ : ∀ t ∈ Icc 0 T,
      W t ≤ A+C*(∫ s in (0:ℝ)..t, (t-s)^(-(1:ℝ)/2)*(W s)^2)) :
    ∀ t ∈ Icc 0 T, W t < 2*A := by
  apply quadratic_bootstrap W T A (2*C*Real.sqrt T) hT hA (by positivity) hsmall hW hzero
  intro t ht hprev
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hi := singular_integral_bound W t (2*A) ht.1 (hW.mono hsub)
    (fun s hs => hW0 s (hsub hs)) hprev
  have hsq : Real.sqrt t ≤ Real.sqrt T := Real.sqrt_le_sqrt ht.2
  have h1 := mul_le_mul_of_nonneg_left hi hC
  have h2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity : 0 ≤ 2*C) (sq_nonneg (2*A)))
  have h := hQ t ht
  nlinarith

#print axioms singular_integral_bound
#print axioms integral_quadratic_bootstrap
end ForcedBreakdown
