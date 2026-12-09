import FrequencyGeometry
import FourierConvolutionNorm
import ScalarConvolution

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown
open ZeroModeAttempt
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

def sequenceFlux (c : Frequency → Fin 3 → ℂ) (k : Frequency) (j : Fin 3) : ℂ :=
  ∑' p, fourierDot (fun i => (k i : ℝ)) (c p)*c (k-p) j

theorem convolution_products_summable (c : Frequency → Fin 3 → ℂ)
    (hc : Summable (fun p => componentNorm (c p))) (k : Frequency) :
    Summable (fun p => componentNorm (c p)*componentNorm (c (k-p))) := by
  have hcn (p : Frequency) : 0 ≤ componentNorm (c p) := Finset.sum_nonneg (fun j _ => norm_nonneg (c p j))
  exact scalar_convolution_summable (fun p => componentNorm (c p)) hc hcn k

#print axioms convolution_products_summable

theorem sequenceFlux_norm_bound (c : Frequency → Fin 3 → ℂ)
    (hc : Summable (fun p => componentNorm (c p))) (k : Frequency) :
    componentNorm (sequenceFlux c k) ≤
      modeRadius k*(∑' p, componentNorm (c p)*componentNorm (c (k-p))) := by
  have hh := convolution_products_summable c hc k
  let F : Frequency → Fin 3 → ℂ := fun p j => fourierDot (fun i => (k i : ℝ)) (c p)*c (k-p) j
  have hFbound (p : Frequency) : componentNorm (F p) ≤
      modeRadius k*componentNorm (c p)*componentNorm (c (k-p)) :=
    tensor_componentNorm_bound (fun i => (k i : ℝ)) (c p) (c (k-p)) (modeRadius k)
      (frequency_coordinate_abs_le k)
  have hFn (p : Frequency) : 0 ≤ componentNorm (F p) :=
    Finset.sum_nonneg (fun j _ => norm_nonneg (F p j))
  have hFle (p : Frequency) : componentNorm (F p) ≤
      modeRadius k*(componentNorm (c p)*componentNorm (c (k-p))) := by
    simpa only [mul_assoc] using hFbound p
  have hFs : Summable (fun p => componentNorm (F p)) :=
    Summable.of_nonneg_of_le hFn hFle (hh.mul_left (modeRadius k))
  calc
    _ ≤ ∑' p, componentNorm (F p) := componentNorm_tsum_le F hFs
    _ ≤ ∑' p, modeRadius k*(componentNorm (c p)*componentNorm (c (k-p))) :=
      hFs.tsum_le_tsum (fun p => by simpa only [mul_assoc] using hFbound p) (hh.mul_left _)
    _ = _ := by rw [tsum_mul_left]

theorem projected_sequenceFlux_bound (c : Frequency → Fin 3 → ℂ)
    (hc : Summable (fun p => componentNorm (c p))) (k : Frequency) :
    componentNorm (fourierProject (fun i => (k i : ℝ)) (sequenceFlux c k)) ≤
      4*modeRadius k*(∑' p, componentNorm (c p)*componentNorm (c (k-p))) := by
  by_cases hk : k=0
  · subst k
    simp [sequenceFlux,fourierDot,fourierProject,modeRadius_zero,componentNorm]
  · calc
      _ ≤ 4*componentNorm (sequenceFlux c k) := physical_projector_l1_bound k hk _
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (sequenceFlux_norm_bound c hc k) (by norm_num : 0 ≤ (4:ℝ))
        simpa only [mul_assoc] using h

#print axioms sequenceFlux_norm_bound
#print axioms projected_sequenceFlux_bound
end ForcedBreakdown
