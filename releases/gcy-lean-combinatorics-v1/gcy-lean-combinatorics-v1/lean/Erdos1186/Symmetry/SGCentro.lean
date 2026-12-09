import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Real.Basic

/-! Sonny. Generic reversal (centrosymmetric) reduction for PSD certificates.
If N on `Fin m ⊕ Fin m` is invariant under the reversal `flip`, then
  N = (1/2) • (U₊ X U₊ᵀ + U₋ Y U₋ᵀ),  X = P + QJ, Y = P - QJ (the plus and minus blocks),
so X and Y PSD imply N PSD. Standard symmetry reduction (Gatermann and Parrilo 2004);
the plus/minus split for this matrix is already in the estate's 20 Oct plans. -/

open Matrix

namespace SGCentro

variable {m : ℕ}

/-- The reversal of `Fin m ⊕ Fin m`; under `finSumFinEquiv` it is `Fin.rev` on `Fin (m + m)`. -/
def flip : Fin m ⊕ Fin m → Fin m ⊕ Fin m
  | Sum.inl i => Sum.inr i.rev
  | Sum.inr i => Sum.inl i.rev

/-- `J i j = 1` iff `j = rev i`. -/
def J : Matrix (Fin m) (Fin m) ℝ := fun i j => if i.rev = j then 1 else 0

def plusBlock (N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => N (Sum.inl i) (Sum.inl j) + N (Sum.inl i) (Sum.inr j.rev)

def minusBlock (N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => N (Sum.inl i) (Sum.inl j) - N (Sum.inl i) (Sum.inr j.rev)

def Up : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ := fromRows 1 J
def Um : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ := fromRows 1 (-J)

theorem decomp (N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hc : ∀ a b, N (flip a) (flip b) = N a b) :
    N = (1 / 2 : ℝ) • (Up * plusBlock N * Upᵀ + Um * minusBlock N * Umᵀ) := by
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · simp [Up, Um, fromRows_apply_inl, fromRows_apply_inr, J, plusBlock, minusBlock, Matrix.mul_apply, Matrix.one_apply, Matrix.neg_apply, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    ring
  · simp [Up, Um, fromRows_apply_inl, fromRows_apply_inr, J, plusBlock, minusBlock, Matrix.mul_apply, Matrix.one_apply, Matrix.neg_apply, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    ring
  · have h := hc (Sum.inr i) (Sum.inl j)
    simp only [flip] at h
    simp [Up, Um, fromRows_apply_inl, fromRows_apply_inr, J, plusBlock, minusBlock, Matrix.mul_apply, Matrix.one_apply, Matrix.neg_apply, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [← h]
    ring
  · have h := hc (Sum.inr i) (Sum.inr j)
    simp only [flip] at h
    simp [Up, Um, fromRows_apply_inl, fromRows_apply_inr, J, plusBlock, minusBlock, Matrix.mul_apply, Matrix.one_apply, Matrix.neg_apply, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [← h]
    ring

theorem psd_of_blocks (N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hc : ∀ a b, N (flip a) (flip b) = N a b)
    (hX : (plusBlock N).PosSemidef) (hY : (minusBlock N).PosSemidef) : N.PosSemidef := by
  rw [decomp N hc]
  have h1 := hX.mul_mul_conjTranspose_same (Up (m := m))
  have h2 := hY.mul_mul_conjTranspose_same (Um (m := m))
  rw [conjTranspose_eq_transpose_of_trivial] at h1 h2
  exact (h1.add h2).smul (by norm_num)

/-- `finSumFinEquiv` turns `flip` into `Fin.rev`. -/
theorem e_flip (a : Fin m ⊕ Fin m) : finSumFinEquiv (flip a) = (finSumFinEquiv a).rev := by
  rcases a with i | i <;> ext <;> simp [flip, Fin.rev] <;> omega

/-- Transport to `Fin (m + m)`: a `Fin.rev`-invariant matrix whose two blocks are PSD is PSD. -/
theorem psd_of_blocks_fin (T : Matrix (Fin (m + m)) (Fin (m + m)) ℝ)
    (hc : ∀ x y, T x.rev y.rev = T x y)
    (hX : (plusBlock (T.submatrix finSumFinEquiv finSumFinEquiv)).PosSemidef)
    (hY : (minusBlock (T.submatrix finSumFinEquiv finSumFinEquiv)).PosSemidef) :
    T.PosSemidef := by
  have hN : (T.submatrix finSumFinEquiv finSumFinEquiv).PosSemidef := by
    refine psd_of_blocks _ (fun a b => ?_) hX hY
    simp only [submatrix_apply, e_flip, hc]
  have := hN.submatrix finSumFinEquiv.symm
  simpa [submatrix_submatrix] using this

#print axioms psd_of_blocks
#print axioms psd_of_blocks_fin

end SGCentro
