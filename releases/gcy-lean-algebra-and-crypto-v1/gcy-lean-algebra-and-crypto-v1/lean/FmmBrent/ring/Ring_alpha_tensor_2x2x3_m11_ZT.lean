import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

/-!
Sonny
Task Ring_alpha_tensor_2x2x3_m11_ZT: 2 x 2 times 2 x 3 over the rationals, 11 products.
Candidate file sha256: c1de45edb2b033f2ebe2a91e16e5fc367f767069b4324bc19c397bb782861d76
Generated from the candidate's row-major u, v, w vectors:
u index a = i*2+l gives A i l; v index b = l*3+j gives B l j; w index c = i*3+j gives output (i, j).
The addition count is not formalized here.
-/

namespace GCY.Ring.Ring_alpha_tensor_2x2x3_m11_ZT

open Matrix

variable (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 3) ℚ)

/-- Product 1. -/
def p1 : ℚ := (A 1 0) * (B 0 1 - B 1 1)
/-- Product 2. -/
def p2 : ℚ := (A 1 0 + A 1 1) * (B 1 1)
/-- Product 3. -/
def p3 : ℚ := (A 0 1 + A 1 0) * (B 0 2 + B 1 1)
/-- Product 4. -/
def p4 : ℚ := (A 0 1) * (B 0 2 - B 1 2)
/-- Product 5. -/
def p5 : ℚ := (A 0 0 + A 0 1) * (B 0 2)
/-- Product 6. -/
def p6 : ℚ := (A 0 0 - A 1 0) * (B 0 1 + B 0 2)
/-- Product 7. -/
def p7 : ℚ := (A 0 0) * (B 0 0 - B 0 2)
/-- Product 8. -/
def p8 : ℚ := (A 0 1 - A 1 1) * (B 1 1 + B 1 2)
/-- Product 9. -/
def p9 : ℚ := (A 1 0 - A 1 1) * (B 0 0)
/-- Product 10. -/
def p10 : ℚ := (A 0 1) * (B 0 2 - B 1 0)
/-- Product 11. -/
def p11 : ℚ := (A 1 1) * (B 0 0 + B 1 0)

/-- The proposed rule: output (i, j) is the signed sum of the products used there. -/
def scheme : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 => p5 A B + p7 A B - p10 A B
  | 0, 1 => p1 A B + p3 A B - p5 A B + p6 A B
  | 0, 2 => -p4 A B + p5 A B
  | 1, 0 => p9 A B + p11 A B
  | 1, 1 => p1 A B + p2 A B
  | 1, 2 => -p2 A B + p3 A B - p4 A B - p8 A B

/-- For every pair of rational matrices of these sizes, the rule equals the matrix product. -/
theorem scheme_eq_mul : scheme A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scheme, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end GCY.Ring.Ring_alpha_tensor_2x2x3_m11_ZT

#print axioms GCY.Ring.Ring_alpha_tensor_2x2x3_m11_ZT.scheme_eq_mul
