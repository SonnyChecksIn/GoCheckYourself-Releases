import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

/-!
Sonny
Task Ring_alpha_evolve_4x4x5_m61_mod0: 4 x 4 times 4 x 5 over the rationals, 61 products.
Candidate file sha256: d8887688c3d1ee20617e2fcc5e5b1d61650ae9480794880164a9e117b56341fc
Generated from the candidate's row-major u, v, w vectors:
u index a = i*4+l gives A i l; v index b = l*5+j gives B l j; w index c = i*5+j gives output (i, j).
The addition count is not formalized here.
-/

namespace GCY.Ring.Ring_alpha_evolve_4x4x5_m61_mod0

open Matrix

variable (A : Matrix (Fin 4) (Fin 4) ℚ) (B : Matrix (Fin 4) (Fin 5) ℚ)

/-- Product 1. -/
def p1 : ℚ := (-A 3 2 + A 3 3) * (B 0 2 + B 0 4 - B 3 2 - B 3 4)
/-- Product 2. -/
def p2 : ℚ := (A 0 1 + A 2 0 + A 2 1 + A 2 2 + A 3 1 + A 3 2) * (-B 1 2)
/-- Product 3. -/
def p3 : ℚ := (-A 3 1 - A 3 2) * (-B 1 4 + B 2 0)
/-- Product 4. -/
def p4 : ℚ := (-A 2 1 - A 2 3 - A 3 0 - A 3 3) * (B 1 0 + B 1 1 + B 1 2 - B 3 1)
/-- Product 5. -/
def p5 : ℚ := (-A 1 0 + A 1 1) * (B 0 1 - B 3 1)
/-- Product 6. -/
def p6 : ℚ := (-A 0 0 + A 0 1) * (B 0 0 - B 2 0)
/-- Product 7. -/
def p7 : ℚ := (-A 0 1 - A 0 3 + A 1 1 + A 1 2) * (-B 1 3 + B 1 4)
/-- Product 8. -/
def p8 : ℚ := (A 0 0 + A 0 2) * (B 0 4 - B 2 0)
/-- Product 9. -/
def p9 : ℚ := (-A 1 1 + A 2 0) * (B 0 1 + B 1 1 - B 2 1 - B 3 1)
/-- Product 10. -/
def p10 : ℚ := (-A 1 1 - A 2 1 - A 2 3 - A 3 0 - A 3 1 - A 3 3) * (-B 1 0 - B 1 1 - B 1 2)
/-- Product 11. -/
def p11 : ℚ := (-A 0 1 - A 0 3 - A 1 3 + A 3 0) * (-B 0 0 - B 0 1 + B 0 3 + B 3 0 + B 3 1)
/-- Product 12. -/
def p12 : ℚ := (-A 0 2 - A 1 1 - A 1 2) * (-B 0 3 + B 2 3)
/-- Product 13. -/
def p13 : ℚ := (A 0 2 - A 2 0) * (-B 0 2 + B 2 2)
/-- Product 14. -/
def p14 : ℚ := (A 1 1) * (-B 0 1 - B 1 1 + B 2 1 + B 3 1)
/-- Product 15. -/
def p15 : ℚ := (A 0 1 + A 2 0) * (B 0 0 - B 1 1 - B 2 0 + B 3 1)
/-- Product 16. -/
def p16 : ℚ := (A 2 0 + A 2 2 + A 3 1 + A 3 2) * (B 1 2 + B 2 0)
/-- Product 17. -/
def p17 : ℚ := (-A 0 0 - A 0 2 - A 0 3 - A 2 3 - A 3 0 - A 3 3) * (-B 3 2)
/-- Product 18. -/
def p18 : ℚ := (A 0 2 + A 1 1 + A 1 2 + A 2 1 + A 2 2 + A 2 3) * (B 2 0 + B 2 1 - B 2 3)
/-- Product 19. -/
def p19 : ℚ := (-A 0 1 + A 2 3 + A 3 0 + A 3 3) * (B 1 0 + B 1 1 + B 1 2 - B 3 0 - B 3 1)
/-- Product 20. -/
def p20 : ℚ := (-A 0 1 - A 0 3 - A 3 1 - A 3 2) * (-B 1 3 + B 1 4 + B 3 3)
/-- Product 21. -/
def p21 : ℚ := (A 1 1 - A 3 2) * (-B 1 3 + B 2 3)
/-- Product 22. -/
def p22 : ℚ := (-A 0 1 + A 3 0) * (B 0 0 + B 1 0 - B 2 0 - B 3 0)
/-- Product 23. -/
def p23 : ℚ := (-A 0 1 + A 2 3 - A 3 1 - A 3 2) * (B 1 2 + B 1 3 - B 3 3)
/-- Product 24. -/
def p24 : ℚ := (-A 0 2) * (-B 0 4 + B 1 3 - B 1 4 + B 2 4 - B 3 3 + B 3 4)
/-- Product 25. -/
def p25 : ℚ := (-A 1 1 - A 2 1 - A 2 3 + A 3 2) * (-B 1 2 - B 1 3 - B 2 0 - B 2 1 + B 2 3)
/-- Product 26. -/
def p26 : ℚ := (A 0 2 + A 2 3) * (-B 0 2 - B 0 4 + B 1 3 - B 1 4 + B 2 2 + B 2 4 - B 3 3 + B 3 4)
/-- Product 27. -/
def p27 : ℚ := (A 1 2 - A 1 3) * (B 1 3 - B 1 4 - B 2 3 + B 2 4)
/-- Product 28. -/
def p28 : ℚ := (A 2 0 - A 2 1) * (B 1 1 - B 3 1)
/-- Product 29. -/
def p29 : ℚ := (A 0 1 + A 0 3 + A 1 0 + A 1 3) * (B 0 0 + B 0 1 - B 0 3 - B 3 1)
/-- Product 30. -/
def p30 : ℚ := (A 1 1 + A 1 2) * (B 1 3 - B 1 4 + B 2 0 - B 2 3)
/-- Product 31. -/
def p31 : ℚ := (A 2 1 + A 2 3) * (-B 1 3 + B 1 4 - B 2 0 - B 2 1 + B 2 3 + B 3 1)
/-- Product 32. -/
def p32 : ℚ := (A 1 1 + A 3 0) * (-B 0 1 + B 1 0 - B 2 0 + B 3 1)
/-- Product 33. -/
def p33 : ℚ := (A 2 1 + A 2 3 - A 3 1 - A 3 2) * (B 1 2 + B 1 4)
/-- Product 34. -/
def p34 : ℚ := (-A 2 0 - A 2 2 + A 3 0 + A 3 3) * (B 0 2 + B 0 4)
/-- Product 35. -/
def p35 : ℚ := (A 1 3 + A 3 2) * (B 0 2 + B 0 4 - B 1 3 + B 1 4 + B 2 3 - B 2 4 - B 3 2 - B 3 4)
/-- Product 36. -/
def p36 : ℚ := (A 2 0 + A 2 2) * (B 0 2 + B 0 4 - B 2 0 - B 2 2)
/-- Product 37. -/
def p37 : ℚ := (A 0 0 + A 0 2 + A 1 1 + A 1 2) * (B 0 3 - B 2 0)
/-- Product 38. -/
def p38 : ℚ := (A 3 3) * (-B 0 2 - B 0 4 + B 3 0 + B 3 2)
/-- Product 39. -/
def p39 : ℚ := (-A 0 0 - A 0 2 + A 1 0 + A 1 3) * (-B 0 3 + B 0 4)
/-- Product 40. -/
def p40 : ℚ := (A 0 0 + A 0 2 + A 3 0) * (B 0 2 - B 3 2)
/-- Product 41. -/
def p41 : ℚ := (A 0 1 + A 0 3 - A 3 0 - A 3 3) * (-B 3 0)
/-- Product 42. -/
def p42 : ℚ := (-A 0 0 - A 0 1 - A 0 3 - A 1 0 - A 1 3 - A 2 0) * (B 0 0 + B 0 1 - B 0 3)
/-- Product 43. -/
def p43 : ℚ := (-A 3 2) * (-B 0 2 - B 0 4 - B 1 4 + B 2 4 + B 3 2 + B 3 4)
/-- Product 44. -/
def p44 : ℚ := (A 1 1 - A 2 0 - A 2 2 - A 3 2) * (-B 1 2 - B 2 0 - B 2 1)
/-- Product 45. -/
def p45 : ℚ := (-A 0 2 - A 1 1 - A 1 2 + A 2 0) * (B 0 3 - B 2 0 - B 2 1)
/-- Product 46. -/
def p46 : ℚ := (A 0 2 - A 0 3) * (B 1 3 - B 1 4 - B 3 3 + B 3 4)
/-- Product 47. -/
def p47 : ℚ := (-A 0 1 - A 0 3 - A 1 3 - A 3 1 - A 3 2 - A 3 3) * (-B 3 3)
/-- Product 48. -/
def p48 : ℚ := (-A 2 3 + A 3 2) * (-B 0 2 - B 0 4 - B 1 2 - B 1 4 + B 2 2 + B 2 4 + B 3 2 + B 3 4)
/-- Product 49. -/
def p49 : ℚ := (-A 1 0 - A 1 2 - A 1 3 - A 2 0 - A 2 2 - A 3 2) * (B 2 0 + B 2 1 + B 2 2)
/-- Product 50. -/
def p50 : ℚ := (-A 3 0) * (B 0 0 - B 0 4 + B 1 0 - B 2 0)
/-- Product 51. -/
def p51 : ℚ := (-A 0 2 + A 1 0 + A 1 3 + A 2 0) * (-B 0 2 - B 0 3 + B 2 0 + B 2 1 + B 2 2)
/-- Product 52. -/
def p52 : ℚ := (A 0 2 - A 1 3) * (-B 0 3 + B 0 4 - B 1 3 + B 1 4 + B 2 3 - B 2 4 + B 3 3 - B 3 4)
/-- Product 53. -/
def p53 : ℚ := (-A 1 0 - A 1 3) * (B 0 2 + B 0 4 - B 2 0 - B 2 1 - B 2 2 + B 3 1)
/-- Product 54. -/
def p54 : ℚ := (A 3 0 - A 3 1) * (-B 1 0 + B 2 0)
/-- Product 55. -/
def p55 : ℚ := (A 0 0 + A 0 2 - A 1 3 + A 3 0) * (B 0 2 + B 0 3 - B 3 2)
/-- Product 56. -/
def p56 : ℚ := (A 2 2 - A 2 3) * (-B 0 2 - B 0 4 + B 2 2 + B 2 4)
/-- Product 57. -/
def p57 : ℚ := (-A 0 0 - A 0 2 - A 1 0 - A 1 1 - A 1 2 - A 3 0) * (B 0 3)
/-- Product 58. -/
def p58 : ℚ := (-A 0 0 - A 0 2 - A 3 0 - A 3 3) * (-B 0 2 - B 0 4 + B 3 2)
/-- Product 59. -/
def p59 : ℚ := (-A 0 1 - A 3 1 - A 3 2) * (B 1 3 - B 3 3)
/-- Product 60. -/
def p60 : ℚ := (-A 2 0 - A 2 2 - A 3 2) * (B 1 2 - B 2 2)
/-- Product 61. -/
def p61 : ℚ := (-A 0 0 - A 0 2 + A 3 1 + A 3 2) * (-B 2 0)

/-- The proposed rule: output (i, j) is the signed sum of the products used there. -/
def scheme : Matrix (Fin 4) (Fin 5) ℚ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 => -p6 A B - p8 A B - p22 A B + p38 A B - p40 A B - p41 A B - p50 A B + p58 A B
  | 0, 1 => p6 A B + p8 A B - p9 A B - p13 A B + p14 A B - p15 A B - p29 A B + p39 A B - p42 A B - p51 A B + p53 A B
  | 0, 2 => -p8 A B - p16 A B + p17 A B - p23 A B + p24 A B + p26 A B - p34 A B - p36 A B + p43 A B + p48 A B + p58 A B + p59 A B - p60 A B - p61 A B
  | 0, 3 => -p3 A B + p7 A B - p12 A B - p20 A B + p30 A B + p37 A B - p59 A B + p61 A B
  | 0, 4 => -p3 A B + p8 A B - p20 A B - p24 A B - p46 A B - p59 A B + p61 A B
  | 1, 0 => p5 A B + p8 A B - p11 A B + p29 A B + p32 A B - p37 A B - p38 A B + p40 A B + p41 A B + p50 A B - p57 A B - p58 A B
  | 1, 1 => -p5 A B - p8 A B + p13 A B - p14 A B + p37 A B - p39 A B + p45 A B + p51 A B - p53 A B
  | 1, 2 => -p13 A B - p40 A B - p44 A B - p45 A B - p49 A B - p51 A B + p55 A B + p57 A B - p60 A B
  | 1, 3 => -p12 A B - p21 A B + p24 A B - p35 A B + p40 A B + p43 A B - p52 A B - p55 A B - p57 A B
  | 1, 4 => p8 A B - p21 A B + p27 A B - p30 A B - p35 A B - p37 A B + p39 A B + p40 A B + p43 A B - p55 A B - p57 A B
  | 2, 0 => p2 A B - p4 A B + p8 A B + p15 A B + p16 A B - p19 A B + p22 A B + p28 A B - p38 A B + p40 A B + p50 A B - p58 A B + p61 A B
  | 2, 1 => -p3 A B + p9 A B - p14 A B - p16 A B + p21 A B + p25 A B - p28 A B + p31 A B - p33 A B + p44 A B
  | 2, 2 => -p2 A B + p13 A B + p23 A B - p24 A B - p26 A B - p43 A B - p48 A B - p59 A B + p60 A B
  | 2, 3 => p2 A B + p12 A B - p18 A B + p21 A B - p23 A B + p25 A B + p44 A B + p45 A B + p59 A B
  | 2, 4 => p2 A B + p3 A B - p13 A B + p16 A B - p23 A B + p24 A B + p26 A B + p33 A B + p36 A B + p56 A B + p59 A B
  | 3, 0 => -p8 A B + p38 A B - p40 A B - p50 A B + p54 A B + p58 A B - p61 A B
  | 3, 1 => p3 A B + p4 A B + p10 A B + p14 A B - p21 A B - p25 A B - p31 A B - p32 A B + p33 A B - p54 A B
  | 3, 2 => p8 A B + p16 A B + p34 A B + p36 A B + p40 A B - p58 A B + p60 A B + p61 A B
  | 3, 3 => p3 A B - p7 A B + p12 A B + p20 A B - p24 A B - p30 A B + p35 A B - p37 A B - p40 A B - p43 A B + p47 A B + p52 A B + p55 A B - p61 A B
  | 3, 4 => -p1 A B + p3 A B - p8 A B - p40 A B - p43 A B + p58 A B - p61 A B

/-- For every pair of rational matrices of these sizes, the rule equals the matrix product. -/
theorem scheme_eq_mul : scheme A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scheme, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end GCY.Ring.Ring_alpha_evolve_4x4x5_m61_mod0

#print axioms GCY.Ring.Ring_alpha_evolve_4x4x5_m61_mod0.scheme_eq_mul
