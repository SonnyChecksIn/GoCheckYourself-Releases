import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

/-!
Sonny
Task Ring_results_ZT_2x4x4_m26_ZT: 2 x 4 times 4 x 4 over the rationals, 26 products.
Candidate file sha256: b7bcde1072ead3efbc72df9627027dbe34645b6d7f8b0a0e233504656c4ad1e9
Generated from the candidate's row-major u, v, w vectors:
u index a = i*4+l gives A i l; v index b = l*4+j gives B l j; w index c = i*4+j gives output (i, j).
The addition count is not formalized here.
-/

namespace GCY.Ring.Ring_results_ZT_2x4x4_m26_ZT

open Matrix

variable (A : Matrix (Fin 2) (Fin 4) ℚ) (B : Matrix (Fin 4) (Fin 4) ℚ)

/-- Product 1. -/
def p1 : ℚ := (A 1 0 + A 1 2) * (B 0 3 - B 1 3)
/-- Product 2. -/
def p2 : ℚ := (A 0 3) * (B 2 0 - B 3 0)
/-- Product 3. -/
def p3 : ℚ := (A 0 1 - A 0 2 - A 0 3 - A 1 1 + A 1 2 + A 1 3) * (B 2 0 - B 2 1)
/-- Product 4. -/
def p4 : ℚ := (A 0 1 - A 1 1) * (B 0 1 + B 1 0 - B 1 1 + B 1 2 - B 1 3 + B 2 0 - B 2 1)
/-- Product 5. -/
def p5 : ℚ := (A 0 0 + A 1 1) * (B 0 0 + B 1 2 - B 1 3)
/-- Product 6. -/
def p6 : ℚ := (A 0 1 - A 0 2 - A 0 3 - A 1 1) * (B 0 1 - B 1 1 + B 2 0 - B 2 1)
/-- Product 7. -/
def p7 : ℚ := (A 0 1 - A 0 2 - A 0 3) * (B 1 1 - B 1 3)
/-- Product 8. -/
def p8 : ℚ := (A 0 3 - A 1 3) * (B 0 1 - B 1 3 + B 2 0 - B 2 1 - B 3 0 + B 3 1 - B 3 2)
/-- Product 9. -/
def p9 : ℚ := (A 0 2 + A 0 3) * (B 0 1 - B 1 1 - B 2 1)
/-- Product 10. -/
def p10 : ℚ := (A 0 0 + A 1 2) * (B 0 3 - B 1 3 - B 2 2)
/-- Product 11. -/
def p11 : ℚ := (A 1 0 + A 1 1) * (B 0 0 - B 1 3 - B 3 2)
/-- Product 12. -/
def p12 : ℚ := (A 1 1) * (B 0 0 - B 1 0)
/-- Product 13. -/
def p13 : ℚ := (A 0 0 + A 0 1 - A 0 3 - A 1 0 - A 1 1 + A 1 3) * (B 0 1)
/-- Product 14. -/
def p14 : ℚ := (A 1 0 + A 1 1 - A 1 3) * (-B 3 2)
/-- Product 15. -/
def p15 : ℚ := (A 0 0 - A 1 0) * (B 0 0 + B 0 2 - B 0 3)
/-- Product 16. -/
def p16 : ℚ := (A 0 0 + A 0 1) * (-B 1 2 + B 1 3)
/-- Product 17. -/
def p17 : ℚ := (A 0 3 - A 1 3) * (B 1 3 + B 3 3)
/-- Product 18. -/
def p18 : ℚ := (A 0 0 + A 0 2) * (B 0 1 - B 1 3 - B 2 2)
/-- Product 19. -/
def p19 : ℚ := (A 1 2 + A 1 3) * (B 3 0 + B 3 2 - B 3 3)
/-- Product 20. -/
def p20 : ℚ := (A 0 0) * (-B 0 2 + B 1 2 + B 2 2)
/-- Product 21. -/
def p21 : ℚ := (A 0 3 + A 1 0 + A 1 1 - A 1 3) * (B 1 3 + B 3 2)
/-- Product 22. -/
def p22 : ℚ := (A 1 2) * (B 0 3 - B 1 3 + B 2 0 - B 2 3 - B 3 0 - B 3 2 + B 3 3)
/-- Product 23. -/
def p23 : ℚ := (A 0 3) * (B 0 1 - B 1 3 + B 2 0 - B 2 1 - B 3 0 + B 3 1 - B 3 2)
/-- Product 24. -/
def p24 : ℚ := (A 0 1 - A 0 2 - A 0 3 - A 1 0 - A 1 1 + A 1 3) * (B 0 1 - B 1 3)
/-- Product 25. -/
def p25 : ℚ := (A 0 3 + A 1 2) * (B 2 0 - B 3 0 - B 3 2 + B 3 3)
/-- Product 26. -/
def p26 : ℚ := (A 0 2 - A 1 2) * (-B 2 2 + B 2 3)

/-- The proposed rule: output (i, j) is the signed sum of the products used there. -/
def scheme : Matrix (Fin 2) (Fin 4) ℚ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 => -p2 A B + p4 A B + p5 A B - p6 A B - p9 A B - p12 A B + p16 A B
  | 0, 1 => -p2 A B + p7 A B - p9 A B + p13 A B + p14 A B + p21 A B + p23 A B - p24 A B
  | 0, 2 => p13 A B + p14 A B - p16 A B - p18 A B - p20 A B + p21 A B - p24 A B
  | 0, 3 => -p2 A B + p10 A B + p13 A B + p14 A B - p18 A B + p21 A B - p22 A B - p24 A B + p25 A B + p26 A B
  | 1, 0 => -p2 A B + p11 A B - p12 A B - p17 A B + p19 A B + p21 A B + p25 A B
  | 1, 1 => -p2 A B - p3 A B + p6 A B + p7 A B - p8 A B + p14 A B - p17 A B + p19 A B + p21 A B + p23 A B - p24 A B + p25 A B
  | 1, 2 => p1 A B + p5 A B - p10 A B - p11 A B + p14 A B - p15 A B - p20 A B
  | 1, 3 => p1 A B - p2 A B + p14 A B - p17 A B + p21 A B - p22 A B + p25 A B

/-- For every pair of rational matrices of these sizes, the rule equals the matrix product. -/
theorem scheme_eq_mul : scheme A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scheme, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end GCY.Ring.Ring_results_ZT_2x4x4_m26_ZT

#print axioms GCY.Ring.Ring_results_ZT_2x4x4_m26_ZT.scheme_eq_mul
