import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Sonny. Stage 1 supporting statements; the concrete endpoint theorem is not claimed.
noncomputable section
open scoped BigOperators
open NormedSpace
namespace T2Stage1

abbrev N := Fin 16
abbrev E := EuclideanSpace ℝ (N ⊕ N)
abbrev C := EuclideanSpace ℂ N

def realify (v : C) : E :=
  WithLp.toLp 2 (Sum.elim (fun i => (v i).re) (fun i => (v i).im))

theorem realify_norm_sq (v : C) : ‖realify v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq,
    realify, Fintype.sum_sum_type, Complex.sq_norm, Complex.normSq_apply,
    Finset.sum_add_distrib, pow_two]

def lossMatrix (w : N) : Matrix N N ℝ :=
  fun i j => if i = w ∧ j = w then -(1 / 2 : ℝ) else 0

def blockMatrix (A : Matrix N N ℝ) (w : N) : Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  Matrix.fromBlocks (lossMatrix w) A (-A) (lossMatrix w)

def blockOperator (A : Matrix N N ℝ) (w : N) : E →L[ℝ] E :=
  (Matrix.toEuclideanLin (blockMatrix A w)).toContinuousLinearMap

theorem blockOperator_apply (A : Matrix N N ℝ) (w : N) (x : E) :
    blockOperator A w x = WithLp.toLp 2 ((blockMatrix A w) *ᵥ WithLp.ofLp x) := by
  rfl

def complexGenerator (A : Matrix N N ℝ) (w : N) (v : C) : C :=
  WithLp.toLp 2 (fun i => -Complex.I * (∑ j, (A i j : ℂ) * v j) -
    if i = w then v i / 2 else 0)

theorem realify_generator (A : Matrix N N ℝ) (w : N) (v : C) :
    realify (complexGenerator A w v) = blockOperator A w (realify v) := by
  rw [blockOperator_apply]
  ext i
  cases i with
  | inl i =>
      simp [realify, complexGenerator, blockMatrix, lossMatrix,
        Matrix.mulVec, Matrix.dotProduct, Fintype.sum_sum_type]
      split_ifs <;> ring
  | inr i =>
      simp [realify, complexGenerator, blockMatrix, lossMatrix,
        Matrix.mulVec, Matrix.dotProduct, Fintype.sum_sum_type]
      split_ifs <;> ring

def evolution (B : E →L[ℝ] E) (x : E) (t : ℝ) : E := exp (t • B) x

theorem evolution_deriv (B : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (evolution B x) (B (evolution B x t)) t := by
  simpa [evolution, ContinuousLinearMap.mul_apply] using
    (hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t x)

theorem evolution_zero (B : E →L[ℝ] E) (x : E) : evolution B x 0 = x := by
  simp [evolution]

theorem evolution_norm_sq_deriv (B : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => ‖evolution B x s‖ ^ 2)
      (2 * inner ℝ (evolution B x t) (B (evolution B x t))) t := by
  have h := (evolution_deriv B x t).inner ℝ (evolution_deriv B x t)
  simpa only [real_inner_self_eq_norm_sq, real_inner_comm (B (evolution B x t)),
    two_mul] using h

theorem contractive_of_dissipative (B : E →L[ℝ] E)
    (hB : ∀ x : E, inner ℝ x (B x) ≤ 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖exp (t • B)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hanti : Antitone (fun s => ‖evolution B x s‖ ^ 2) := by
    apply antitone_of_deriv_nonpos
    · intro s
      exact (evolution_norm_sq_deriv B x s).differentiableAt
    · intro s
      rw [(evolution_norm_sq_deriv B x s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hB _)
  have hs := hanti ht
  rw [evolution_zero] at hs
  have hn : ‖evolution B x t‖ ≤ ‖x‖ := by
    nlinarith [norm_nonneg (evolution B x t), norm_nonneg x]
  simpa [evolution] using hn

#check realify_norm_sq
#print axioms realify_norm_sq
#check blockOperator_apply
#print axioms blockOperator_apply
#check realify_generator
#print axioms realify_generator
#check evolution_deriv
#print axioms evolution_deriv
#check evolution_zero
#print axioms evolution_zero
#check evolution_norm_sq_deriv
#print axioms evolution_norm_sq_deriv
#check contractive_of_dissipative
#print axioms contractive_of_dissipative
end T2Stage1
