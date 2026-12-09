import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import SGCentro

/- Sonny. Supplied-factor soundness bridge, copied from the estate's gate-64
   CompactBridge002.lean (20 Oct) into this namespace; no elimination is evaluated here. -/
open Matrix BigOperators
namespace SGBridge

def gram {n : Nat} {R : Type} [CommRing R]
    (F : Matrix (Fin n) (Fin n) R) (d : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => ∑ k, F i k * d k * F j k

theorem gram_as_congruence {n : Nat} {R : Type} [CommRing R]
    (F : Matrix (Fin n) (Fin n) R) (d : Fin n → R) :
    gram F d = F * Matrix.diagonal d * F.transpose := by
  ext i j
  simp [gram, Matrix.mul_apply, Matrix.diagonal, mul_assoc]

theorem gram_psd {n : Nat}
    (F : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) : (gram F d).PosSemidef := by
  rw [gram_as_congruence]
  have hdiag : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal (fun i => hd i)
  have ht : F.conjTranspose = F.transpose := by ext i j; simp
  simpa only [ht] using hdiag.mul_mul_conjTranspose_same F

noncomputable def toRealMatrix {m : Type} {n : Type} (M : Matrix m n ℚ) :
    Matrix m n ℝ := fun i j => (Rat.castHom ℝ) (M i j)

theorem cast_gram {n : Nat} (F : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) :
    toRealMatrix (gram F d) =
      gram (toRealMatrix F) (fun i => (Rat.castHom ℝ) (d i)) := by
  ext i j
  simp only [toRealMatrix, gram, map_sum, map_mul]

theorem compact_sound {n : Nat}
    (M F : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (hentry : M = gram F d) (hd : ∀ i, 0 ≤ d i) :
    (toRealMatrix M).PosSemidef := by
  rw [hentry, cast_gram]
  apply gram_psd
  intro i
  change (0 : ℝ) ≤ (d i : ℝ)
  exact_mod_cast hd i

#print axioms compact_sound
end SGBridge
