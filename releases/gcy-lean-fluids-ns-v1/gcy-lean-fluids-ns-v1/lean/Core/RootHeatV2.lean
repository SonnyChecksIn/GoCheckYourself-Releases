import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

                                                                              
set_option autoImplicit false
open scoped BigOperators
namespace RootHeatV2
open Finset

def sqNorm {d : Nat} (v : Fin d → Real) : Real := ∑ j, (v j)^2

theorem scalar_subset_bound (n : Nat) (s : Finset (Fin n)) (x : Fin n → Real) :
    (∑ i ∈ s, x i)^2≤(n:Real)*(∑ i, (x i)^2) := by
  have hcs := sum_mul_sq_le_sq_mul_sq s x (fun _ => (1:Real))
  have hcs' : (∑ i ∈ s, x i)^2≤(s.card:Real)*(∑ i ∈ s, (x i)^2) := by
    simpa [mul_comm] using hcs
  have hcard : (s.card:Real)≤(n:Real) := by
    have hc : s.card≤n := by simpa using card_le_univ s
    exact_mod_cast hc
  have hsum : (∑ i ∈ s, (x i)^2)≤∑ i, (x i)^2 := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ s)
    intro i hi hnot
    exact sq_nonneg _
  exact hcs'.trans (mul_le_mul hcard hsum
    (sum_nonneg (fun i hi => sq_nonneg _)) (by positivity))

theorem root_subset_heat (n d : Nat) (s : Finset (Fin n))
    (m : Fin n → Fin d → Real) :
    sqNorm (fun j => ∑ i ∈ s, m i j)≤(n:Real)*(∑ i, sqNorm (m i)) := by
  unfold sqNorm
  calc
    _ ≤ ∑ j : Fin d, (n:Real)*(∑ i : Fin n, (m i j)^2) := by
      apply sum_le_sum
      intro j hj
      exact scalar_subset_bound n s (fun i => m i j)
    _ = _ := by rw [← mul_sum,sum_comm]

theorem shell_heat_lower (n d : Nat) (s : Finset (Fin n))
    (m : Fin n → Fin d → Real) (hn : 0<n)
    (hshell : (9:Real)/4≤sqNorm (fun j => ∑ i ∈ s, m i j)) :
    9/(4*(n:Real))≤∑ i, sqNorm (m i) := by
  have h := root_subset_heat n d s m
  have hnp : (0:Real)<(n:Real) := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : (0:Real)<4*(n:Real))).mpr
  nlinarith

theorem shell_heat_positive (n d : Nat) (s : Finset (Fin n))
    (m : Fin n → Fin d → Real) (hn : 0<n)
    (hshell : (9:Real)/4≤sqNorm (fun j => ∑ i ∈ s, m i j)) :
    0<∑ i, sqNorm (m i) := by
  have hl := shell_heat_lower n d s m hn hshell
  have hnp : (0:Real)<(n:Real) := by exact_mod_cast hn
  have hp : (0:Real)<9/(4*(n:Real)) := by positivity
  exact hp.trans_le hl

#print axioms scalar_subset_bound
#print axioms root_subset_heat
#print axioms shell_heat_lower
#print axioms shell_heat_positive
end RootHeatV2
