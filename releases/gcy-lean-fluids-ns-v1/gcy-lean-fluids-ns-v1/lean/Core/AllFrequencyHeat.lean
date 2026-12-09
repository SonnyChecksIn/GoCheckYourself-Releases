import WeightedConvolution

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

theorem all_frequency_heat_majorant {G : Type*} [Add G]
    (ell : G → ℝ) (hell : ∀ p, 0 ≤ ell p)
    (htri : ∀ p q, ell (p+q) ≤ ell p+ell q)
    (A B : G → ℝ) (hA : ∀ p, 0 ≤ A p) (hB : ∀ q, 0 ≤ B q)
    (α κ s t : ℝ) (hα : 0 ≤ α) (hκ : 0 < κ) (hs : 0 ≤ s) (hst : s < t)
    (hAs : Summable (fun p => Real.exp (α*Real.sqrt (κ*s)*ell p)*A p))
    (hBs : Summable (fun q => Real.exp (α*Real.sqrt (κ*s)*ell q)*B q)) :
    let V := fun pq : G × G => ell (pq.1+pq.2) *
      Real.exp (α*Real.sqrt (κ*t)*ell (pq.1+pq.2)-κ*(t-s)*(ell (pq.1+pq.2))^2) *
      A pq.1 * B pq.2
    Summable V ∧ (∑' pq, V pq) ≤
      (Real.exp (α^2/2)/Real.sqrt (κ*(t-s))) *
      (∑' p, Real.exp (α*Real.sqrt (κ*s)*ell p)*A p) *
      (∑' q, Real.exp (α*Real.sqrt (κ*s)*ell q)*B q) := by
  dsimp only
  apply dominated_pair_sum _ _ hAs hBs
    (fun p => mul_nonneg (Real.exp_pos _).le (hA p))
    (fun q => mul_nonneg (Real.exp_pos _).le (hB q))
    (Real.exp (α^2/2)/Real.sqrt (κ*(t-s))) (by positivity)
  · intro pq
    exact mul_nonneg (mul_nonneg (mul_nonneg (hell _) (Real.exp_pos _).le) (hA _)) (hB _)
  · intro pq
    have h := weighted_pair_heat_bound α κ s t (ell pq.1) (ell pq.2)
      (ell (pq.1+pq.2)) (A pq.1) (B pq.2)
      hα hκ hs hst (hell _) (htri _ _) (hA _) (hB _)
    simpa only [mul_assoc] using h

def sumReindex {G : Type*} [AddCommGroup G] : G × G ≃ G × G where
  toFun pq := (pq.1+pq.2,pq.1)
  invFun kp := (kp.2,kp.1-kp.2)
  left_inv := by intro pq; ext <;> simp
  right_inv := by intro kp; ext <;> simp

theorem convolution_sum_summable {G : Type*} [AddCommGroup G]
    (V : G × G → ℝ) (hV : Summable V) :
    Summable (fun k => ∑' p, V (p,k-p)) := by
  have h := hV.comp_injective (sumReindex (G := G)).symm.injective
  exact h.prod

theorem convolution_sum_total {G : Type*} [AddCommGroup G]
    (V : G × G → ℝ) (hV : Summable V) :
    (∑' k, ∑' p, V (p,k-p)) = ∑' pq, V pq := by
  have h := hV.comp_injective (sumReindex (G := G)).symm.injective
  change (∑' k, ∑' p, (V ∘ (sumReindex (G := G)).symm) (k,p)) = _
  rw [← h.tsum_prod]
  exact (sumReindex (G := G)).symm.tsum_eq V

#print axioms all_frequency_heat_majorant
#print axioms sumReindex
#print axioms convolution_sum_summable
#print axioms convolution_sum_total
end ForcedBreakdown
