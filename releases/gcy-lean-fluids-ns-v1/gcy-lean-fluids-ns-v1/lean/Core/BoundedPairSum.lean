import BoundedWeights
import AllFrequencyHeat

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

theorem all_frequency_bounded_heat_majorant {G : Type*} [Add G]
    (ell : G → ℝ) (hell : ∀ p, 0 ≤ ell p)
    (htri : ∀ p q, ell (p+q) ≤ ell p+ell q)
    (A B : G → ℝ) (hA : ∀ p, 0 ≤ A p) (hB : ∀ q, 0 ≤ B q)
    (α κ s t N : ℝ) (hα : 0 ≤ α) (hκ : 0 < κ) (hs : 0 ≤ s) (hst : s < t)
    (hN : 0 ≤ N)
    (hAs : Summable (fun p => Real.exp (α*Real.sqrt (κ*s)*min (ell p) N)*A p))
    (hBs : Summable (fun q => Real.exp (α*Real.sqrt (κ*s)*min (ell q) N)*B q)) :
    let V := fun pq : G × G => ell (pq.1+pq.2) *
      Real.exp (α*Real.sqrt (κ*t)*min (ell (pq.1+pq.2)) N-κ*(t-s)*(ell (pq.1+pq.2))^2) *
      A pq.1 * B pq.2
    Summable V ∧ (∑' pq, V pq) ≤
      (Real.exp (α^2/2)/Real.sqrt (κ*(t-s))) *
      (∑' p, Real.exp (α*Real.sqrt (κ*s)*min (ell p) N)*A p) *
      (∑' q, Real.exp (α*Real.sqrt (κ*s)*min (ell q) N)*B q) := by
  dsimp only
  apply dominated_pair_sum _ _ hAs hBs
    (fun p => mul_nonneg (Real.exp_pos _).le (hA p))
    (fun q => mul_nonneg (Real.exp_pos _).le (hB q))
    (Real.exp (α^2/2)/Real.sqrt (κ*(t-s))) (by positivity)
  · intro pq
    exact mul_nonneg (mul_nonneg (mul_nonneg (hell _) (Real.exp_pos _).le) (hA _)) (hB _)
  · intro pq
    have h := bounded_weight_pair_heat_bound α κ s t (ell pq.1) (ell pq.2)
      (ell (pq.1+pq.2)) N (A pq.1) (B pq.2)
      hα hκ hs hst (hell _) (hell _) (hell _) (htri _ _) hN (hA _) (hB _)
    simpa only [mul_assoc] using h

#print axioms all_frequency_bounded_heat_majorant
end ForcedBreakdown
