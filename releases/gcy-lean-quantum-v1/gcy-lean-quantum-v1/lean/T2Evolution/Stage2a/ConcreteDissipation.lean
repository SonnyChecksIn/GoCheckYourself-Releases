import RepresentationFeasibility
import EvolutionCore
-- Sonny. Named graph rules and exact receiver loss in the accepted real representation.
set_option maxHeartbeats 300000
noncomputable section
open scoped BigOperators
open T2Stage1Representation NormedSpace
namespace T2Concrete
def edges (deleted : Bool) : List (Nat × Nat) :=
  (List.range 16).map (fun i => (i, (i+1)%16)) ++
  ((List.range 8).filter (fun i => !(deleted && decide (i = 1)))).map (fun i => (i,i+8))
def adjacencyInt (deleted : Bool) (i j : N) : Int :=
  if (i.val,j.val) ∈ edges deleted ∨ (j.val,i.val) ∈ edges deleted then 1 else 0
def adjacency (deleted : Bool) : Matrix N N ℝ := fun i j => (adjacencyInt deleted i j : ℝ)
theorem adjacency_symmetric (deleted : Bool) (i j : N) : adjacency deleted i j = adjacency deleted j i := by
  simp only [adjacency, adjacencyInt, or_comm]
theorem bilinear_symmetric (A : Matrix N N ℝ) (hA : ∀ i j, A i j = A j i) (u v : N → ℝ) :
    (∑ i, u i * (∑ j, A i j * v j)) = ∑ i, v i * (∑ j, A i j * u j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hA j i]
  ring
theorem block_inl (A : Matrix N N ℝ) (w : N) (x : E) (i : N) :
    blockOperator A w x (Sum.inl i) =
      (∑ j, A i j * x (Sum.inr j)) - (if i = w then x (Sum.inl w) / 2 else 0) := by
  rw [blockOperator_apply]
  by_cases h : i = w
  · subst i
    simp [blockMatrix, lossMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;> ring
  · simp [blockMatrix, lossMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h] <;> ring
theorem block_inr (A : Matrix N N ℝ) (w : N) (x : E) (i : N) :
    blockOperator A w x (Sum.inr i) =
      -(∑ j, A i j * x (Sum.inl j)) - (if i = w then x (Sum.inr w) / 2 else 0) := by
  rw [blockOperator_apply]
  by_cases h : i = w
  · subst i
    simp [blockMatrix, lossMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;> ring
  · simp [blockMatrix, lossMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h] <;> ring
theorem receiver_dissipation (A : Matrix N N ℝ) (hA : ∀ i j, A i j = A j i) (w : N) (x : E) :
    inner ℝ x (blockOperator A w x) = -(1/2 : ℝ) * ((x (Sum.inl w))^2 + (x (Sum.inr w))^2) := by
  have hs := bilinear_symmetric A hA (fun i => x (Sum.inl i)) (fun i => x (Sum.inr i))
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, Real.inner_apply, block_inl, block_inr]
  simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hs]
  ring
theorem concrete_dissipation (deleted : Bool) (x : E) :
    inner ℝ x (blockOperator (adjacency deleted) 12 x) =
      -(1/2 : ℝ) * ((x (Sum.inl 12))^2 + (x (Sum.inr 12))^2) :=
  receiver_dissipation _ (adjacency_symmetric deleted) _ _
theorem concrete_contractive (deleted : Bool) (t : ℝ) (ht : 0 ≤ t) :
    ‖exp (t • blockOperator (adjacency deleted) 12)‖ ≤ 1 := by
  apply T2Evolution.contractive_of_dissipative _ _ t ht
  intro x
  rw [concrete_dissipation]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg zero_le_one zero_le_two)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
theorem concrete_norm_sq_derivative (deleted : Bool) (x : E) (t : ℝ) :
    HasDerivAt (fun s => ‖T2Evolution.evolution (blockOperator (adjacency deleted) 12) x s‖^2)
      (-((T2Evolution.evolution (blockOperator (adjacency deleted) 12) x t (Sum.inl 12))^2 +
         (T2Evolution.evolution (blockOperator (adjacency deleted) 12) x t (Sum.inr 12))^2)) t := by
  have h := T2Evolution.evolution_norm_sq_deriv (blockOperator (adjacency deleted) 12) x t
  rw [concrete_dissipation] at h
  convert h using 1 <;> ring
#check @adjacency_symmetric
#print axioms adjacency_symmetric
#check @bilinear_symmetric
#print axioms bilinear_symmetric
#check @block_inl
#print axioms block_inl
#check @block_inr
#print axioms block_inr
#check @receiver_dissipation
#print axioms receiver_dissipation
#check @concrete_dissipation
#print axioms concrete_dissipation
#check @concrete_contractive
#print axioms concrete_contractive
#check @concrete_norm_sq_derivative
#print axioms concrete_norm_sq_derivative
end T2Concrete
