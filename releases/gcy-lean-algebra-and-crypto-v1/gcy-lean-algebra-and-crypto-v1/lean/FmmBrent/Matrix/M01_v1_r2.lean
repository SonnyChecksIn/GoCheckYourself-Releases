import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

/-!
Sonny
Task M01: 2 x 3 times 3 x 3 over the rationals, 17 products.
Candidate file sha256: 5f61fe989ae986940ab906d6e286e1613c0d79af12f860ff18f9d91e9fe4ba98
tasks.json sha256: dbde2cd0ed2cbd9119f2084e78bf9ae8fb96f47f2623fd4c50c8f5d6c42a566d
Generated from the candidate's row-major u, v, w vectors:
u index a = i*3+l gives A i l; v index b = l*3+j gives B l j; w index c = i*3+j gives output (i, j).
The addition count is not formalized here.
-/

namespace GCY.MatrixM01R2

open Matrix

variable (A : Matrix (Fin 2) (Fin 3) ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ)

/-- Product 1. -/
def p1 : ℚ := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
/-- Product 2. -/
def p2 : ℚ := (A 1 0 + A 1 1) * (B 0 0)
/-- Product 3. -/
def p3 : ℚ := (A 0 0) * (B 0 1 - B 1 1)
/-- Product 4. -/
def p4 : ℚ := (A 1 1) * (-B 0 0 + B 1 0)
/-- Product 5. -/
def p5 : ℚ := (A 0 0 + A 0 1) * (B 1 1)
/-- Product 6. -/
def p6 : ℚ := (-A 0 0 + A 1 0) * (B 0 0 + B 0 1)
/-- Product 7. -/
def p7 : ℚ := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
/-- Product 8. -/
def p8 : ℚ := (A 0 0) * (B 0 2)
/-- Product 9. -/
def p9 : ℚ := (A 0 1) * (B 1 2)
/-- Product 10. -/
def p10 : ℚ := (A 1 0) * (B 0 2)
/-- Product 11. -/
def p11 : ℚ := (A 1 1) * (B 1 2)
/-- Product 12. -/
def p12 : ℚ := (A 0 2) * (B 2 0)
/-- Product 13. -/
def p13 : ℚ := (A 0 2) * (B 2 1)
/-- Product 14. -/
def p14 : ℚ := (A 0 2) * (B 2 2)
/-- Product 15. -/
def p15 : ℚ := (A 1 2) * (B 2 0)
/-- Product 16. -/
def p16 : ℚ := (A 1 2) * (B 2 1)
/-- Product 17. -/
def p17 : ℚ := (A 1 2) * (B 2 2)

/-- The proposed rule: output (i, j) is the signed sum of the products used there. -/
def scheme : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 => p1 A B + p4 A B - p5 A B + p7 A B + p12 A B
  | 0, 1 => p3 A B + p5 A B + p13 A B
  | 0, 2 => p8 A B + p9 A B + p14 A B
  | 1, 0 => p2 A B + p4 A B + p15 A B
  | 1, 1 => p1 A B - p2 A B + p3 A B + p6 A B + p16 A B
  | 1, 2 => p10 A B + p11 A B + p17 A B

/-- For every pair of rational matrices of these sizes, the rule equals the matrix product. -/
theorem scheme_eq_mul : scheme A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scheme, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end GCY.MatrixM01R2

#print axioms GCY.MatrixM01R2.scheme_eq_mul
