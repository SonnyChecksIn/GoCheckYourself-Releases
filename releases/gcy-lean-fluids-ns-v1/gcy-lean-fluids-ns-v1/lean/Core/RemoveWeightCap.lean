import BoundedWeights
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

theorem remove_weight_cap {G : Type*} (ell f : G → ℝ)
    (hell : ∀ k, 0 ≤ ell k) (hf : ∀ k, 0 ≤ f k) (ρ R : ℝ)
    (hcap : ∀ N : ℕ,
      Summable (fun k => Real.exp (ρ*min (ell k) (N : ℝ))*f k) ∧
      (∑' k, Real.exp (ρ*min (ell k) (N : ℝ))*f k) ≤ R) :
    Summable (fun k => Real.exp (ρ*ell k)*f k) ∧
      (∑' k, Real.exp (ρ*ell k)*f k) ≤ R := by
  classical
  have hpartial (S : Finset G) : (∑ k ∈ S, Real.exp (ρ*ell k)*f k) ≤ R := by
    obtain ⟨N,hN⟩ := exists_nat_ge (∑ k ∈ S, ell k)
    have hkn (k : G) (hk : k ∈ S) : ell k ≤ (N : ℝ) :=
      (Finset.single_le_sum (fun j _ => hell j) hk).trans hN
    calc
      (∑ k ∈ S, Real.exp (ρ*ell k)*f k) =
        ∑ k ∈ S, Real.exp (ρ*min (ell k) (N : ℝ))*f k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [min_eq_left (hkn k hk)]
      _ ≤ ∑' k, Real.exp (ρ*min (ell k) (N : ℝ))*f k :=
        Summable.sum_le_tsum S (fun k _ => mul_nonneg (Real.exp_pos _).le (hf k)) (hcap N).1
      _ ≤ R := (hcap N).2
  have hnonneg : 0 ≤ (fun k => Real.exp (ρ*ell k)*f k) :=
    fun k => mul_nonneg (Real.exp_pos _).le (hf k)
  exact ⟨summable_of_sum_le hnonneg hpartial, Real.tsum_le_of_sum_le hnonneg hpartial⟩

theorem bounded_weight_summable {G : Type*} (ell f : G → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hs : Summable f) (ρ N : ℝ) (hρ : 0 ≤ ρ) :
    Summable (fun k => Real.exp (ρ*min (ell k) N)*f k) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (hf k))
    (fun k => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right (ell k) N) hρ)) (hf k))
    (hs.mul_left (Real.exp (ρ*N)))

#print axioms remove_weight_cap
#print axioms bounded_weight_summable
end ForcedBreakdown
