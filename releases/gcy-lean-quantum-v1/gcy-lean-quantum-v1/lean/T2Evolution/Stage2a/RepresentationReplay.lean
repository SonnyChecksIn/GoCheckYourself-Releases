import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring

-- Sonny. Reduced representation check after the larger analytic attempt timed out.
#eval do
  IO.println "Representation imports complete"
  (← IO.getStdout).flush
#check EuclideanSpace
set_option maxHeartbeats 40000
noncomputable section
open scoped BigOperators
namespace T2Stage1Representation
abbrev N := Fin 16
abbrev E := EuclideanSpace ℝ (N ⊕ N)
abbrev C := EuclideanSpace ℂ N

def realify (v : C) : E :=
  WithLp.toLp 2 (Sum.elim (fun i => (v i).re) (fun i => (v i).im))

theorem realify_norm_sq (v : C) : ‖realify v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [realify, Fintype.sum_sum_type,
    Finset.sum_add_distrib, pow_two]
#check realify_norm_sq
#print axioms realify_norm_sq

def lossMatrix (w : N) : Matrix N N ℝ :=
  fun i j => if i = w ∧ j = w then -(1 / 2 : ℝ) else 0
def blockMatrix (A : Matrix N N ℝ) (w : N) : Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  Matrix.fromBlocks (lossMatrix w) A (-A) (lossMatrix w)
def blockOperator (A : Matrix N N ℝ) (w : N) : E →L[ℝ] E :=
  (Matrix.toEuclideanLin (blockMatrix A w)).toContinuousLinearMap
theorem blockOperator_apply (A : Matrix N N ℝ) (w : N) (x : E) :
    blockOperator A w x = WithLp.toLp 2 (Matrix.mulVec (blockMatrix A w) (WithLp.ofLp x)) := by
  rfl
#check blockOperator_apply
#print axioms blockOperator_apply

def complexGenerator (A : Matrix N N ℝ) (w : N) (v : C) : C :=
  WithLp.toLp 2 (fun i => -Complex.I * (∑ j, (A i j : ℂ) * v j) -
    if i = w then v i / 2 else 0)
theorem realify_generator (A : Matrix N N ℝ) (w : N) (v : C) :
    realify (complexGenerator A w v) = blockOperator A w (realify v) := by
  rw [blockOperator_apply]
  ext i
  cases i with
  | inl i =>
      by_cases hi : i = w
      · subst i
        simp [realify, complexGenerator, blockMatrix, lossMatrix,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        ring
      · simp [realify, complexGenerator, blockMatrix, lossMatrix,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hi]
  | inr i =>
      by_cases hi : i = w
      · subst i
        simp [realify, complexGenerator, blockMatrix, lossMatrix,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        ring
      · simp [realify, complexGenerator, blockMatrix, lossMatrix,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hi]
#check realify_generator
#print axioms realify_generator
end T2Stage1Representation
