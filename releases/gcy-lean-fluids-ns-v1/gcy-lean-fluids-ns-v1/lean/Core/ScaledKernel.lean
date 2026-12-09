import ScaledConvection
import FiniteComponents
import HeatTimeKernel

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown
open ZeroModeAttempt

theorem finite_heat_source_sum_bound (c : Frequency → Fin 3 → ℂ)
    (hc : Summable (fun p => componentNorm (c p)))
    (ν s t N : ℝ) (hν : 0 < ν) (hs : 0 ≤ s) (hst : s < t) (hN : 0 ≤ N)
    (hfs : Summable (fun p => Real.exp (Real.sqrt (ν*s)*min (physicalRadius p) N)*componentNorm (c p)))
    (Q : Finset (Frequency × Fin 3)) :
    (∑ p ∈ Q, Real.exp (Real.sqrt (ν*t)*min (physicalRadius p.1) N)*
      ‖(Real.exp (-ν*(physicalRadius p.1)^2*(t-s)) : ℂ)*scaledConvection c p.1 p.2‖) ≤
      (4*Real.exp (1/2)/Real.sqrt ν)*(t-s)^(-(1:ℝ)/2)*
        (∑' p, Real.exp (Real.sqrt (ν*s)*min (physicalRadius p) N)*componentNorm (c p))^2 := by
  have hh := scaledConvection_heat_bound c hc 1 ν s t N (by norm_num) hν hs hst hN
    (by simpa only [one_mul] using hfs)
  dsimp only at hh
  simp only [one_mul,one_pow] at hh
  let F : Frequency → Fin 3 → ℝ := fun k j =>
    Real.exp (Real.sqrt (ν*t)*min (physicalRadius k) N)*
      ‖(Real.exp (-ν*(physicalRadius k)^2*(t-s)) : ℂ)*scaledConvection c k j‖
  let H : Frequency → ℝ := fun k =>
    Real.exp (Real.sqrt (ν*t)*min (physicalRadius k) N-ν*(t-s)*(physicalRadius k)^2)*
      componentNorm (scaledConvection c k)
  have hrow (k : Frequency) : (∑ j : Fin 3, F k j) = H k := by
    dsimp only [F,H]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum,← Real.exp_add]
    have he : Real.sqrt (ν*t)*min (physicalRadius k) N+(-ν*(physicalRadius k)^2*(t-s)) =
        Real.sqrt (ν*t)*min (physicalRadius k) N-ν*(t-s)*(physicalRadius k)^2 := by ring
    rw [he]
    rfl
  have hFs : Summable (fun k => ∑ j : Fin 3, F k j) := hh.1.congr (fun k => (hrow k).symm)
  have h0 (k : Frequency) (j : Fin 3) : 0 ≤ F k j := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hfin := finite_component_sum_le F h0 hFs Q
  simp_rw [hrow] at hfin
  calc
    _ ≤ ∑' k, H k := hfin
    _ ≤ 4*(Real.exp (1/2)/Real.sqrt (ν*(t-s)))*
        (∑' p, Real.exp (Real.sqrt (ν*s)*min (physicalRadius p) N)*componentNorm (c p))^2 := hh.2
    _ = _ := by rw [sqrt_kernel_factor ν (t-s) hν.le (sub_pos.mpr hst).le]

#print axioms finite_heat_source_sum_bound
end ForcedBreakdown
