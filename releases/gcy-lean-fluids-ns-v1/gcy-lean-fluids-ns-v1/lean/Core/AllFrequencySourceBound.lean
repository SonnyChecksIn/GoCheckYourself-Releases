import BoundedPairSum
import FrequencyGeometry

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown
open ZeroModeAttempt

theorem full_heat_source_sum_bound
    (f S : Frequency → ℝ) (hf : ∀ k, 0 ≤ f k) (hS : ∀ k, 0 ≤ S k)
    (α ν s t N : ℝ) (hα : 0 ≤ α) (hν : 0 < ν) (hs : 0 ≤ s) (hst : s < t) (hN : 0 ≤ N)
    (hfs : Summable (fun p => Real.exp (α*Real.sqrt (ν*s)*min (physicalRadius p) N)*f p))
    (hsource : ∀ k, S k ≤ 4*physicalRadius k*(∑' p, f p*f (k-p))) :
    let W := ∑' p, Real.exp (α*Real.sqrt (ν*s)*min (physicalRadius p) N)*f p
    let H := fun k => Real.exp (α*Real.sqrt (ν*t)*min (physicalRadius k) N-ν*(t-s)*(physicalRadius k)^2)*S k
    Summable H ∧ (∑' k, H k) ≤
      4*(Real.exp (α^2/2)/Real.sqrt (ν*(t-s)))*W^2 := by
  dsimp only
  let V : Frequency × Frequency → ℝ := fun pq => physicalRadius (pq.1+pq.2)*
    Real.exp (α*Real.sqrt (ν*t)*min (physicalRadius (pq.1+pq.2)) N-ν*(t-s)*(physicalRadius (pq.1+pq.2))^2)*
      f pq.1*f pq.2
  have hv := all_frequency_bounded_heat_majorant physicalRadius physicalRadius_nonneg physicalRadius_triangle
    f f hf hf α ν s t N hα hν hs hst hN hfs hfs
  change Summable V ∧ (∑' pq, V pq) ≤ _ at hv
  have hrow := convolution_sum_summable V hv.1
  have htotal := convolution_sum_total V hv.1
  have hbound (k : Frequency) :
      Real.exp (α*Real.sqrt (ν*t)*min (physicalRadius k) N-ν*(t-s)*(physicalRadius k)^2)*S k ≤
      4*(∑' p, V (p,k-p)) := by
    have heq : (∑' p, V (p,k-p)) =
        physicalRadius k*Real.exp (α*Real.sqrt (ν*t)*min (physicalRadius k) N-ν*(t-s)*(physicalRadius k)^2)*
          (∑' p, f p*f (k-p)) := by
      have he (p : Frequency) : p+(k-p)=k := by abel
      simp only [V,he]
      simp_rw [mul_assoc]
      rw [tsum_mul_left,tsum_mul_left]
    rw [heq]
    have h := mul_le_mul_of_nonneg_left (hsource k)
      (Real.exp_pos (α*Real.sqrt (ν*t)*min (physicalRadius k) N-ν*(t-s)*(physicalRadius k)^2)).le
    nlinarith only [h]
  have hsum : Summable (fun k =>
      Real.exp (α*Real.sqrt (ν*t)*min (physicalRadius k) N-ν*(t-s)*(physicalRadius k)^2)*S k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (hS k)) hbound (hrow.mul_left 4)
  refine ⟨hsum,?_⟩
  calc
    _ ≤ ∑' k, 4*(∑' p, V (p,k-p)) := hsum.tsum_le_tsum hbound (hrow.mul_left 4)
    _ = 4*(∑' pq, V pq) := by rw [tsum_mul_left,htotal]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hv.2 (by norm_num : 0 ≤ (4:ℝ))
      nlinarith only [h]

#print axioms full_heat_source_sum_bound
end ForcedBreakdown
