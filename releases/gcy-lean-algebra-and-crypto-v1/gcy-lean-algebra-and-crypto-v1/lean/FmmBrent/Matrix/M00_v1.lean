import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

/-!
Sonny
Task M00: dims 2 x 2 times 2 x 2 over the rationals, 7 products.
Candidate file sha256: 0e701e5f9bedd4912a5fed08f317b3e253122e9f314ced838327741d031b416b
tasks.json sha256: dbde2cd0ed2cbd9119f2084e78bf9ae8fb96f47f2623fd4c50c8f5d6c42a566d
Coefficients are copied from the candidate's row-major u, v, w vectors:
u index a = i*2+l, v index b = l*2+j, w index c = i*2+j.
-/

namespace GCY.MatrixM00

open Matrix BigOperators

/-- Left coefficients: `U r i l` is u[r][i*2+l]. -/
def U : Fin 7 → Fin 2 → Fin 2 → ℚ := ![
    ![![1, 0], ![0, 1]],
    ![![0, 0], ![1, 1]],
    ![![1, 0], ![0, 0]],
    ![![0, 0], ![0, 1]],
    ![![1, 1], ![0, 0]],
    ![![(-1), 0], ![1, 0]],
    ![![0, 1], ![0, (-1)]]]

/-- Right coefficients: `V r l j` is v[r][l*2+j]. -/
def V : Fin 7 → Fin 2 → Fin 2 → ℚ := ![
    ![![1, 0], ![0, 1]],
    ![![1, 0], ![0, 0]],
    ![![0, 1], ![0, (-1)]],
    ![![(-1), 0], ![1, 0]],
    ![![0, 0], ![0, 1]],
    ![![1, 1], ![0, 0]],
    ![![0, 0], ![1, 1]]]

/-- Output coefficients: `W r i j` is w[r][i*2+j]. -/
def W : Fin 7 → Fin 2 → Fin 2 → ℚ := ![
    ![![1, 0], ![0, 1]],
    ![![0, 0], ![1, (-1)]],
    ![![0, 1], ![0, 1]],
    ![![1, 0], ![1, 0]],
    ![![(-1), 1], ![0, 0]],
    ![![0, 0], ![0, 1]],
    ![![1, 0], ![0, 0]]]

/-- The proposed rule: 7 products of one linear form in A and one linear form in B,
recombined linearly into each output entry. -/
def scheme (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => ∑ r : Fin 7, W r i j *
    ((∑ a : Fin 2, ∑ l : Fin 2, U r a l * A a l) *
     (∑ l : Fin 2, ∑ b : Fin 2, V r l b * B l b))

/-- For every pair of rational matrices of these sizes, the rule equals the matrix product. -/
theorem scheme_eq_mul (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ) :
    scheme A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scheme, U, V, W, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end GCY.MatrixM00

#print axioms GCY.MatrixM00.scheme_eq_mul
