import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

/-!
Sonny
Task Ring_alpha_tensor_2x2x2_m7_ZT: 2 x 2 times 2 x 2 over the rationals, 7 products.
Candidate file sha256: 2aaea925d80f5996ab61183310c95e31f57d559e069c7dbce325abfd4db0eb07
Generated from the candidate's row-major u, v, w vectors:
u index a = i*2+l gives A i l; v index b = l*2+j gives B l j; w index c = i*2+j gives output (i, j).
The addition count is not formalized here.
-/

namespace GCY.Ring.Ring_alpha_tensor_2x2x2_m7_ZT

open Matrix

variable (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ)

/-- Product 1. -/
def p1 : ℚ := (A 1 0 - A 1 1) * (B 0 1)
/-- Product 2. -/
def p2 : ℚ := (A 0 0 + A 1 0 - A 1 1) * (B 0 1 + B 1 0 + B 1 1)
/-- Product 3. -/
def p3 : ℚ := (A 0 0 - A 0 1 + A 1 0 - A 1 1) * (B 1 0 + B 1 1)
/-- Product 4. -/
def p4 : ℚ := (A 0 1) * (B 1 0)
/-- Product 5. -/
def p5 : ℚ := (A 0 0 + A 1 0) * (B 0 0 + B 0 1 + B 1 0 + B 1 1)
/-- Product 6. -/
def p6 : ℚ := (A 0 0) * (B 0 0)
/-- Product 7. -/
def p7 : ℚ := (A 1 1) * (B 0 1 + B 1 1)

/-- The proposed rule: output (i, j) is the signed sum of the products used there. -/
def scheme : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 => p4 A B + p6 A B
  | 0, 1 => -p1 A B + p2 A B - p3 A B - p4 A B
  | 1, 0 => -p2 A B + p5 A B - p6 A B - p7 A B
  | 1, 1 => p1 A B + p7 A B

/-- For every pair of rational matrices of these sizes, the rule equals the matrix product. -/
theorem scheme_eq_mul : scheme A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scheme, p1, p2, p3, p4, p5, p6, p7, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end GCY.Ring.Ring_alpha_tensor_2x2x2_m7_ZT

#print axioms GCY.Ring.Ring_alpha_tensor_2x2x2_m7_ZT.scheme_eq_mul
