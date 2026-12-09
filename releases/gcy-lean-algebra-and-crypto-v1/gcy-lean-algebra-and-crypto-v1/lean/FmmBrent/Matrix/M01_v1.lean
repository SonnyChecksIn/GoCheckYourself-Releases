import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

/-!
Sonny
Task M01: dims 2 x 3 times 3 x 3 over the rationals, 17 products.
Candidate file sha256: 5f61fe989ae986940ab906d6e286e1613c0d79af12f860ff18f9d91e9fe4ba98
tasks.json sha256: dbde2cd0ed2cbd9119f2084e78bf9ae8fb96f47f2623fd4c50c8f5d6c42a566d
Coefficients are copied from the candidate's row-major u, v, w vectors:
u index a = i*3+l, v index b = l*3+j, w index c = i*3+j.
-/

namespace GCY.MatrixM01

open Matrix BigOperators

/-- Left coefficients: `U r i l` is u[r][i*3+l]. -/
def U : Fin 17 → Fin 2 → Fin 3 → ℚ := ![
    ![![1, 0, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![1, 1, 0]],
    ![![1, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 1, 0]],
    ![![1, 1, 0], ![0, 0, 0]],
    ![![(-1), 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![0, (-1), 0]],
    ![![1, 0, 0], ![0, 0, 0]],
    ![![0, 1, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![1, 0, 0]],
    ![![0, 0, 0], ![0, 1, 0]],
    ![![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 1]]]

/-- Right coefficients: `V r l j` is v[r][l*3+j]. -/
def V : Fin 17 → Fin 3 → Fin 3 → ℚ := ![
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]],
    ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 1, 0], ![0, (-1), 0], ![0, 0, 0]],
    ![![(-1), 0, 0], ![1, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]],
    ![![1, 1, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![1, 1, 0], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]]

/-- Output coefficients: `W r i j` is w[r][i*3+j]. -/
def W : Fin 17 → Fin 2 → Fin 3 → ℚ := ![
    ![![1, 0, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![1, (-1), 0]],
    ![![0, 1, 0], ![0, 1, 0]],
    ![![1, 0, 0], ![1, 0, 0]],
    ![![(-1), 1, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 1, 0]],
    ![![1, 0, 0], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 1]],
    ![![0, 0, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, 0, 0]],
    ![![0, 1, 0], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 0], ![1, 0, 0]],
    ![![0, 0, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 1]]]

/-- The proposed rule: 17 products of one linear form in A and one linear form in B,
recombined linearly into each output entry. -/
def scheme (A : Matrix (Fin 2) (Fin 3) ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ) :
    Matrix (Fin 2) (Fin 3) ℚ :=
  fun i j => ∑ r : Fin 17, W r i j *
    ((∑ a : Fin 2, ∑ l : Fin 3, U r a l * A a l) *
     (∑ l : Fin 3, ∑ b : Fin 3, V r l b * B l b))

/-- For every pair of rational matrices of these sizes, the rule equals the matrix product. -/
theorem scheme_eq_mul (A : Matrix (Fin 2) (Fin 3) ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ) :
    scheme A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scheme, U, V, W, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end GCY.MatrixM01

#print axioms GCY.MatrixM01.scheme_eq_mul
