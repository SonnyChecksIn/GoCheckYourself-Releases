import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

/-!
Sonny
Task Ring_alpha_evolve_5x5x5_m93_mod0: 5 x 5 times 5 x 5 over the rationals, 93 products.
Candidate file sha256: d92ebf577ba304dc6dd0fad0c465e71ae97458fd9e51b5dbdf253d630e78b350
Generated from the candidate's row-major u, v, w vectors:
u index a = i*5+l gives A i l; v index b = l*5+j gives B l j; w index c = i*5+j gives output (i, j).
The addition count is not formalized here.
-/

namespace GCY.Ring.Ring_alpha_evolve_5x5x5_m93_mod0

open Matrix

variable (A : Matrix (Fin 5) (Fin 5) ℚ) (B : Matrix (Fin 5) (Fin 5) ℚ)

/-- Product 1. -/
def p1 : ℚ := (-A 2 4) * (-B 1 2 - B 1 3 - B 1 4 + B 2 2 + B 2 3 + B 2 4 + B 4 2 + B 4 3 + B 4 4)
/-- Product 2. -/
def p2 : ℚ := (A 1 3 - A 4 1) * (B 0 0 + B 1 0 - B 3 0 - B 3 2)
/-- Product 3. -/
def p3 : ℚ := (A 0 3 - A 1 3 + A 3 1 + A 3 2 + A 3 3) * (B 0 1 - B 3 1)
/-- Product 4. -/
def p4 : ℚ := (-A 0 0 - A 0 3 + A 2 0 + A 2 3 - A 4 0 - A 4 3) * (B 0 1 - B 0 4 + B 2 1 - B 2 4)
/-- Product 5. -/
def p5 : ℚ := (A 0 2 - A 0 4 - A 1 2 + A 1 4) * (B 2 3)
/-- Product 6. -/
def p6 : ℚ := (A 1 1 + A 1 4 + A 4 1) * (B 1 1 - B 1 4 - B 2 1 + B 2 4 + B 4 2 + B 4 3 + B 4 4)
/-- Product 7. -/
def p7 : ℚ := (-A 4 4) * (B 4 1 + B 4 2 + B 4 3)
/-- Product 8. -/
def p8 : ℚ := (A 1 4 + A 3 4) * (-B 4 0 + B 4 1 + B 4 3)
/-- Product 9. -/
def p9 : ℚ := (A 1 3 - A 3 1 - A 3 3 - A 3 4 + A 4 3) * (-B 0 1 + B 0 4 - B 2 1 + B 2 4 + B 3 1 - B 3 4 + B 4 2 + B 4 3 + B 4 4)
/-- Product 10. -/
def p10 : ℚ := (A 0 2 - A 0 4 + A 1 4 + A 3 4) * (B 2 0 - B 2 3 + B 4 1)
/-- Product 11. -/
def p11 : ℚ := (-A 0 2) * (-B 2 1 - B 4 1)
/-- Product 12. -/
def p12 : ℚ := (A 0 0 + A 0 3 - A 1 1 - A 1 2 - A 1 3 - A 2 0 - A 2 3 + A 3 1 + A 3 2 + A 3 3 + A 4 0 - A 4 1 - A 4 2) * (B 0 1 + B 2 1 - B 2 4)
/-- Product 13. -/
def p13 : ℚ := (-A 1 3) * (B 0 0 + B 1 0 - B 3 0)
/-- Product 14. -/
def p14 : ℚ := (A 0 2 - A 0 4 + A 2 0 - A 2 1 - A 2 2 + A 4 2 - A 4 4) * (B 0 2 - B 2 3)
/-- Product 15. -/
def p15 : ℚ := (A 1 0 - A 1 1) * (B 1 3)
/-- Product 16. -/
def p16 : ℚ := (-A 0 2 + A 0 4 - A 1 4) * (-B 2 3 + B 4 1)
/-- Product 17. -/
def p17 : ℚ := (A 1 4) * (-B 1 1 + B 1 4 + B 2 1 - B 2 4 + B 4 1 - B 4 4)
/-- Product 18. -/
def p18 : ℚ := (-A 3 0 - A 3 3) * (-B 3 3)
/-- Product 19. -/
def p19 : ℚ := (A 0 0 - A 0 1 - A 2 4) * (-B 0 3 - B 0 4 - B 2 3 - B 4 3)
/-- Product 20. -/
def p20 : ℚ := (-A 1 3) * (-B 3 3)
/-- Product 21. -/
def p21 : ℚ := (-A 0 1) * (B 0 0 - B 0 1 - B 0 3 + B 1 0 - B 1 1 - B 1 3 - B 3 0 + B 3 1 + B 3 3)
/-- Product 22. -/
def p22 : ℚ := (-A 0 0 + A 0 1 + A 0 4 - A 1 4 - A 3 4) * (-B 0 0 - B 2 3 - B 4 3)
/-- Product 23. -/
def p23 : ℚ := (A 1 1 + A 4 1) * (-B 1 2 - B 1 3 - B 1 4 + B 2 2 + B 2 3 + B 2 4 + B 4 2 + B 4 3 + B 4 4)
/-- Product 24. -/
def p24 : ℚ := (-A 1 0 + A 1 1 + A 1 2 + A 3 0 - A 3 1 - A 3 2 - A 4 0 + A 4 1 + A 4 2) * (B 0 1)
/-- Product 25. -/
def p25 : ℚ := (-A 0 1 + A 1 1 + A 1 2 + A 2 1) * (-B 1 1 + B 2 1 - B 2 4)
/-- Product 26. -/
def p26 : ℚ := (-A 0 1 - A 0 2 - A 0 3 + A 2 1 + A 2 2 + A 2 3 - A 4 1 - A 4 2 - A 4 3) * (-B 3 0 - B 3 2)
/-- Product 27. -/
def p27 : ℚ := (-A 0 1 - A 0 3 - A 2 4) * (B 0 0 + B 2 0 - B 3 0 + B 3 3 + B 3 4 + B 4 0)
/-- Product 28. -/
def p28 : ℚ := (A 0 3 - A 1 3) * (B 3 1 + B 3 3)
/-- Product 29. -/
def p29 : ℚ := (A 0 1 - A 1 1 - A 1 4 - A 2 1) * (-B 1 1 + B 1 4 + B 2 1 - B 2 4)
/-- Product 30. -/
def p30 : ℚ := (-A 0 0 + A 0 1 + A 0 4 + A 4 4) * (B 0 2 - B 2 3 - B 4 3)
/-- Product 31. -/
def p31 : ℚ := (-A 0 0 + A 0 1 + A 0 4 - A 1 4) * (-B 2 3 - B 4 3)
/-- Product 32. -/
def p32 : ℚ := (A 0 0 - A 0 1 - A 0 2 - A 2 0 + A 2 1 + A 2 2 + A 4 0 - A 4 1 - A 4 2) * (-B 0 2)
/-- Product 33. -/
def p33 : ℚ := (-A 0 0 + A 0 1 + A 0 2 + A 2 0 - A 2 1 - A 2 2 - A 4 0 + A 4 1 + A 4 2) * (B 2 1 - B 2 4)
/-- Product 34. -/
def p34 : ℚ := (-A 0 2 + A 0 4 + A 4 4) * (B 2 2 + B 2 3 - B 4 1)
/-- Product 35. -/
def p35 : ℚ := (-A 1 1 - A 1 3 - A 1 4 + A 3 1 + A 3 3 + A 3 4 - A 4 1 - A 4 3 - A 4 4) * (-B 4 2 - B 4 3 - B 4 4)
/-- Product 36. -/
def p36 : ℚ := (-A 0 2 + A 0 4 + A 2 2 - A 2 4 - A 4 2 + A 4 4) * (-B 0 0 - B 0 2 - B 2 0 - B 2 2 + B 3 0 + B 3 2)
/-- Product 37. -/
def p37 : ℚ := (A 2 1 + A 2 3 + A 2 4) * (-B 0 0 - B 2 0 + B 3 0 - B 3 3 - B 3 4)
/-- Product 38. -/
def p38 : ℚ := (-A 0 2 + A 0 4 + A 1 2 - A 1 4 - A 2 0 + A 2 1 + A 2 2 + A 3 2 - A 3 4) * (B 0 0 + B 2 3)
/-- Product 39. -/
def p39 : ℚ := (A 1 1 + A 1 3 + A 3 1) * (-B 0 0 - B 1 0)
/-- Product 40. -/
def p40 : ℚ := (-A 2 0 + A 2 1 + A 2 4) * (B 0 3 + B 0 4 + B 2 3)
/-- Product 41. -/
def p41 : ℚ := (-A 0 2 + A 0 4 + A 1 2 - A 1 4 + A 3 2 - A 3 4) * (B 2 0 - B 2 3)
/-- Product 42. -/
def p42 : ℚ := (A 1 3 + A 4 3) * (B 3 2)
/-- Product 43. -/
def p43 : ℚ := (-A 2 1 - A 2 4) * (-B 0 2 - B 0 3 - B 0 4 - B 1 2 - B 1 3 - B 1 4 + B 3 2 + B 3 3 + B 3 4)
/-- Product 44. -/
def p44 : ℚ := (A 3 3) * (B 3 0)
/-- Product 45. -/
def p45 : ℚ := (A 3 1 + A 3 2) * (B 0 1 - B 2 0 + B 2 1 + B 2 3 - B 3 1)
/-- Product 46. -/
def p46 : ℚ := (-A 0 3 + A 1 3 + A 2 3 - A 3 1 - A 3 2 - A 3 3) * (-B 0 1 - B 2 1 + B 2 4 + B 3 1)
/-- Product 47. -/
def p47 : ℚ := (A 0 1 - A 2 1) * (B 0 0 - B 0 3 - B 0 4 + B 1 0 - B 1 3 - B 1 4 - B 3 0 + B 3 3 + B 3 4)
/-- Product 48. -/
def p48 : ℚ := (A 0 3 - A 1 3 + A 3 0 + A 3 3) * (B 0 1 + B 3 3)
/-- Product 49. -/
def p49 : ℚ := (-A 1 1 - A 1 2 - A 4 1) * (B 1 1 - B 2 1 - B 2 2 - B 2 3)
/-- Product 50. -/
def p50 : ℚ := (-A 0 1 - A 0 4 - A 4 4) * (B 0 0 + B 0 2 + B 2 0 + B 2 2 - B 3 0 - B 3 2 + B 4 0 + B 4 2)
/-- Product 51. -/
def p51 : ℚ := (A 0 1 + A 0 3 + A 0 4 - A 1 4 - A 3 4) * (-B 0 0 - B 2 0 - B 4 0)
/-- Product 52. -/
def p52 : ℚ := (A 1 2 - A 3 1) * (-B 1 1 - B 2 0 + B 2 1 + B 2 3)
/-- Product 53. -/
def p53 : ℚ := (-A 0 0 + A 0 1 + A 0 2 + A 2 0 - A 2 1 - A 2 2 - A 4 0 + A 4 1 + A 4 2) * (-B 0 0)
/-- Product 54. -/
def p54 : ℚ := (-A 3 0) * (-B 0 0 + B 0 3 - B 3 3)
/-- Product 55. -/
def p55 : ℚ := (A 1 1 + A 1 2 + A 1 3 - A 3 1 - A 3 2 - A 3 3 + A 4 1 + A 4 2 + A 4 3) * (-B 0 1 - B 2 1 - B 2 2 - B 2 3)
/-- Product 56. -/
def p56 : ℚ := (-A 1 4) * (B 4 1 + B 4 3)
/-- Product 57. -/
def p57 : ℚ := (-A 0 2 + A 0 4 + A 1 2 - A 1 4 + A 2 1 + A 2 2 + A 2 3 + A 3 2 - A 3 4) * (B 0 0 + B 2 0)
/-- Product 58. -/
def p58 : ℚ := (A 0 1 + A 0 3 + A 0 4 + A 4 4) * (-B 0 0 - B 2 0 + B 3 0 + B 3 2 - B 4 0)
/-- Product 59. -/
def p59 : ℚ := (A 3 1 + A 3 4) * (B 0 1 - B 0 4 + B 2 1 - B 2 4 - B 3 1 + B 3 4 + B 4 0 - B 4 3 - B 4 4)
/-- Product 60. -/
def p60 : ℚ := (-A 3 1) * (B 1 0 - B 1 3 - B 1 4 - B 2 0 + B 2 3 + B 2 4 - B 4 0 + B 4 3 + B 4 4)
/-- Product 61. -/
def p61 : ℚ := (A 1 0 - A 1 1 - A 3 1) * (B 0 0 + B 1 3)
/-- Product 62. -/
def p62 : ℚ := (A 3 1) * (B 1 0 + B 1 2 - B 2 0 - B 2 2 - B 4 0 - B 4 2)
/-- Product 63. -/
def p63 : ℚ := (A 1 3 - A 3 3 + A 4 3) * (B 0 2 + B 0 3 + B 0 4 + B 2 2 + B 2 3 + B 2 4 - B 3 2 - B 3 3 - B 3 4 + B 4 2 + B 4 3 + B 4 4)
/-- Product 64. -/
def p64 : ℚ := (-A 0 2 + A 0 4 + A 2 1 + A 2 2 + A 2 3 - A 4 2 + A 4 4) * (-B 0 0 - B 2 0 + B 3 0 + B 3 2)
/-- Product 65. -/
def p65 : ℚ := (A 0 0 - A 0 1) * (B 0 1 + B 0 3 + B 2 3 + B 4 3)
/-- Product 66. -/
def p66 : ℚ := (A 0 1 - A 1 0 - A 2 1) * (B 0 3 + B 0 4 + B 1 3)
/-- Product 67. -/
def p67 : ℚ := (-A 0 3 + A 1 3 + A 2 3) * (-B 3 3 - B 3 4)
/-- Product 68. -/
def p68 : ℚ := (-A 1 0 - A 1 3 + A 3 0 + A 3 3 - A 4 0 - A 4 3) * (-B 0 2 - B 0 3)
/-- Product 69. -/
def p69 : ℚ := (A 2 2 - A 2 4) * (-B 2 4)
/-- Product 70. -/
def p70 : ℚ := (A 0 1 - A 1 0) * (-B 0 1 - B 0 3 - B 1 3)
/-- Product 71. -/
def p71 : ℚ := (A 0 4 - A 2 4) * (-B 4 1 + B 4 4)
/-- Product 72. -/
def p72 : ℚ := (-A 1 3 + A 3 1 + A 3 2 + A 3 3 - A 4 3) * (-B 0 1 - B 2 1 - B 2 2 - B 2 3 + B 3 1)
/-- Product 73. -/
def p73 : ℚ := (-A 0 0 + A 0 1 + A 0 2 + A 1 0 - A 1 1 - A 1 2 + A 2 0 - A 2 1 - A 2 2 + A 3 0 - A 3 1 - A 3 2) * (-B 0 0)
/-- Product 74. -/
def p74 : ℚ := (A 4 1) * (-B 0 0 - B 0 2 - B 1 0 - B 1 2 + B 3 0 + B 3 2)
/-- Product 75. -/
def p75 : ℚ := (A 0 1) * (-B 1 0 - B 1 2 + B 2 0 + B 2 2 + B 4 0 + B 4 2)
/-- Product 76. -/
def p76 : ℚ := (A 1 0 + A 4 1) * (B 0 2 - B 1 3)
/-- Product 77. -/
def p77 : ℚ := (-A 2 0 + A 2 1 + A 2 2) * (B 2 3)
/-- Product 78. -/
def p78 : ℚ := (A 0 1 - A 1 1 - A 1 2) * (-B 1 1)
/-- Product 79. -/
def p79 : ℚ := (-A 0 1 - A 1 3 + A 2 1) * (B 0 0 + B 1 0 - B 3 0 + B 3 3 + B 3 4)
/-- Product 80. -/
def p80 : ℚ := (-A 0 0 - A 0 3 + A 1 0 + A 1 3 + A 2 0 + A 2 3 - A 3 0 - A 3 3) * (-B 0 4)
/-- Product 81. -/
def p81 : ℚ := (-A 0 1 - A 2 4) * (-B 0 0 + B 0 3 + B 0 4 + B 1 2 + B 1 3 + B 1 4 - B 2 0 - B 2 2 + B 3 0 - B 3 3 - B 3 4 - B 4 0 - B 4 2)
/-- Product 82. -/
def p82 : ℚ := (-A 1 0) * (-B 0 3 - B 1 3)
/-- Product 83. -/
def p83 : ℚ := (A 0 2 - A 2 4) * (-B 2 4 - B 4 1)
/-- Product 84. -/
def p84 : ℚ := (A 0 3 - A 1 3 - A 2 3 + A 3 0 + A 3 3) * (B 0 4 + B 3 3)
/-- Product 85. -/
def p85 : ℚ := (A 0 3 - A 1 3 - A 2 3 + A 3 1 + A 3 3 + A 3 4) * (B 0 1 - B 0 4 + B 2 1 - B 2 4 - B 3 1 + B 3 4)
/-- Product 86. -/
def p86 : ℚ := (-A 1 3 + A 3 0 + A 3 3 - A 4 3) * (B 0 2 + B 0 3 - B 3 3)
/-- Product 87. -/
def p87 : ℚ := (-A 1 4 + A 3 1) * (B 1 1 - B 1 4 - B 2 1 + B 2 4 - B 4 0 + B 4 3 + B 4 4)
/-- Product 88. -/
def p88 : ℚ := (-A 0 2 + A 0 4) * (-B 4 1)
/-- Product 89. -/
def p89 : ℚ := (-A 0 1 - A 1 3) * (B 0 0 + B 1 0 - B 3 0 + B 3 1 + B 3 3)
/-- Product 90. -/
def p90 : ℚ := (-A 1 2) * (B 1 1 - B 2 1 - B 2 3)
/-- Product 91. -/
def p91 : ℚ := (-A 0 1 - A 0 3) * (-B 0 0 - B 2 0 + B 3 0 - B 3 1 - B 3 3 - B 4 0)
/-- Product 92. -/
def p92 : ℚ := (A 0 2 - A 0 4 + A 4 2 - A 4 4) * (-B 2 2 - B 2 3)
/-- Product 93. -/
def p93 : ℚ := (-A 0 0 - A 0 3 + A 1 0 + A 1 3 - A 3 0 - A 3 3) * (-B 0 1)

/-- The proposed rule: output (i, j) is the signed sum of the products used there. -/
def scheme : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 => -p8 A B + p10 A B + p13 A B + p16 A B + p22 A B + p28 A B - p31 A B - p51 A B - p56 A B - p89 A B - p91 A B
  | 0, 1 => p11 A B + p13 A B + p18 A B - p20 A B + p21 A B + p28 A B - p48 A B + p70 A B - p82 A B - p88 A B - p89 A B + p93 A B
  | 0, 2 => p7 A B - p13 A B - p16 A B - p28 A B - p30 A B + p31 A B - p34 A B - p50 A B + p56 A B + p58 A B - p75 A B + p89 A B + p91 A B
  | 0, 3 => p16 A B - p18 A B + p20 A B - p31 A B + p48 A B - p56 A B + p65 A B - p70 A B + p82 A B + p88 A B - p93 A B
  | 0, 4 => -p1 A B + p13 A B + p18 A B - p19 A B - p20 A B - p27 A B + p28 A B - p48 A B - p65 A B + p70 A B + p71 A B + p75 A B - p81 A B - p82 A B - p83 A B - p88 A B - p89 A B - p91 A B + p93 A B
  | 1, 0 => p13 A B - p15 A B - p17 A B - p39 A B - p52 A B - p56 A B + p60 A B + p61 A B + p87 A B + p90 A B
  | 1, 1 => p5 A B + p13 A B - p16 A B - p20 A B + p21 A B + p70 A B + p78 A B - p82 A B - p88 A B - p89 A B + p90 A B
  | 1, 2 => -p2 A B + p6 A B - p13 A B + p15 A B + p17 A B - p23 A B + p49 A B + p56 A B + p74 A B + p76 A B - p90 A B
  | 1, 3 => -p5 A B - p15 A B + p16 A B + p20 A B - p56 A B + p82 A B + p88 A B
  | 1, 4 => p5 A B + p13 A B - p16 A B - p17 A B - p20 A B - p25 A B - p29 A B - p47 A B - p66 A B - p79 A B - p82 A B - p88 A B + p90 A B
  | 2, 0 => -p27 A B + p28 A B + p37 A B - p38 A B - p41 A B + p57 A B - p67 A B + p77 A B + p79 A B - p89 A B - p91 A B
  | 2, 1 => -p3 A B + p11 A B - p12 A B - p24 A B - p25 A B - p33 A B + p46 A B - p69 A B - p78 A B + p83 A B + p93 A B
  | 2, 2 => p14 A B + p27 A B - p28 A B - p36 A B - p37 A B + p43 A B - p47 A B + p64 A B + p67 A B - p75 A B - p77 A B - p79 A B + p81 A B + p89 A B + p91 A B - p92 A B
  | 2, 3 => p19 A B - p40 A B + p48 A B + p65 A B - p66 A B - p70 A B + p77 A B + p80 A B - p84 A B - p93 A B
  | 2, 4 => -p1 A B - p19 A B - p27 A B + p28 A B + p47 A B - p48 A B - p65 A B + p66 A B - p67 A B - p69 A B + p70 A B + p75 A B + p79 A B - p80 A B - p81 A B + p84 A B - p89 A B - p91 A B + p93 A B
  | 3, 0 => -p8 A B + p10 A B + p15 A B + p16 A B + p17 A B + p22 A B - p31 A B + p38 A B + p41 A B + p44 A B + p52 A B - p60 A B - p61 A B - p73 A B - p77 A B - p87 A B - p90 A B
  | 3, 1 => -p3 A B - p5 A B + p10 A B + p16 A B - p18 A B - p28 A B + p41 A B + p45 A B + p48 A B + p52 A B - p90 A B
  | 3, 2 => p8 A B - p9 A B - p10 A B - p15 A B - p16 A B - p17 A B - p22 A B + p31 A B - p38 A B - p41 A B + p42 A B - p45 A B - p52 A B + p54 A B + p59 A B + p60 A B + p61 A B + p62 A B + p63 A B - p72 A B + p73 A B + p77 A B + p86 A B + p87 A B + p90 A B
  | 3, 3 => p5 A B + p15 A B + p18 A B + p22 A B - p31 A B + p38 A B - p54 A B - p61 A B - p73 A B - p77 A B
  | 3, 4 => -p5 A B - p8 A B + p10 A B + p16 A B + p17 A B - p18 A B + p41 A B + p45 A B - p46 A B + p52 A B - p59 A B - p67 A B + p84 A B + p85 A B - p87 A B - p90 A B
  | 4, 0 => -p2 A B + p8 A B - p10 A B - p13 A B - p16 A B - p22 A B + p26 A B + p31 A B - p38 A B - p41 A B - p42 A B + p51 A B + p53 A B + p56 A B + p57 A B - p58 A B + p64 A B + p77 A B
  | 4, 1 => -p3 A B - p13 A B - p18 A B + p20 A B - p21 A B - p24 A B - p28 A B - p34 A B + p48 A B - p49 A B - p55 A B - p70 A B - p72 A B - p78 A B + p82 A B + p88 A B + p89 A B + p92 A B
  | 4, 2 => p2 A B - p7 A B + p13 A B + p14 A B + p16 A B + p30 A B - p31 A B - p32 A B + p34 A B + p42 A B - p56 A B - p74 A B - p77 A B - p92 A B
  | 4, 3 => -p14 A B - p16 A B + p18 A B - p20 A B - p30 A B + p31 A B + p32 A B + p56 A B + p68 A B - p76 A B + p77 A B - p82 A B + p86 A B - p88 A B
  | 4, 4 => p4 A B - p6 A B + p7 A B - p9 A B + p12 A B - p13 A B - p18 A B + p20 A B + p25 A B + p29 A B - p34 A B + p35 A B - p46 A B + p47 A B - p49 A B - p55 A B + p66 A B - p67 A B - p72 A B + p79 A B - p80 A B + p82 A B + p84 A B + p85 A B + p88 A B + p92 A B

/-- For every pair of rational matrices of these sizes, the rule equals the matrix product. -/
theorem scheme_eq_mul : scheme A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scheme, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end GCY.Ring.Ring_alpha_evolve_5x5x5_m93_mod0

#print axioms GCY.Ring.Ring_alpha_evolve_5x5x5_m93_mod0.scheme_eq_mul
