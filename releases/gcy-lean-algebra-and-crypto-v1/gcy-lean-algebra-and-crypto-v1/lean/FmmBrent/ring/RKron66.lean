import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

/-!
Sonny
Task RKron66: 6 x 6 times 6 x 6 over the rationals, 161 products.
Candidate file sha256: 1a6cfb0f08f5ec30b579e66fba96e5b44eedc8d778c376f482cd293aa8e545c2
Generated from the candidate's row-major u, v, w vectors:
u index a = i*6+l gives A i l; v index b = l*6+j gives B l j; w index c = i*6+j gives output (i, j).
The addition count is not formalized here.
-/

namespace GCY.Ring.RKron66

open Matrix

variable (A : Matrix (Fin 6) (Fin 6) ℚ) (B : Matrix (Fin 6) (Fin 6) ℚ)

/-- Product 1. -/
def p1 : ℚ := (A 0 0 - A 0 1 - A 0 2 + A 1 0 - A 1 1 - A 2 1 - A 2 2 + A 3 3 - A 3 4 - A 3 5 + A 4 3 - A 4 4 - A 5 4 - A 5 5) * (-B 1 1 - B 4 4)
/-- Product 2. -/
def p2 : ℚ := (A 0 0 + A 1 0 + A 3 3 + A 4 3) * (B 0 1 + B 1 1 + B 3 4 + B 4 4)
/-- Product 3. -/
def p3 : ℚ := (A 1 1 + A 4 4) * (B 0 0 - B 0 1 + B 1 0 - B 1 1 - B 1 2 + B 2 0 - B 2 2 + B 3 3 - B 3 4 + B 4 3 - B 4 4 - B 4 5 + B 5 3 - B 5 5)
/-- Product 4. -/
def p4 : ℚ := (-A 0 0 - A 1 0 + A 1 1 - A 3 3 - A 4 3 + A 4 4) * (-B 0 0 + B 0 1 + B 1 1 - B 3 3 + B 3 4 + B 4 4)
/-- Product 5. -/
def p5 : ℚ := (-A 1 0 + A 1 1 - A 4 3 + A 4 4) * (-B 0 0 + B 0 1 - B 3 3 + B 3 4)
/-- Product 6. -/
def p6 : ℚ := (A 0 0 + A 3 3) * (-B 0 0 - B 3 3)
/-- Product 7. -/
def p7 : ℚ := (A 0 0 + A 2 0 + A 2 1 + A 3 3 + A 5 3 + A 5 4) * (B 0 0 - B 0 2 + B 1 2 + B 3 3 - B 3 5 + B 4 5)
/-- Product 8. -/
def p8 : ℚ := (A 0 0 + A 2 0 + A 3 3 + A 5 3) * (-B 0 2 + B 1 2 - B 3 5 + B 4 5)
/-- Product 9. -/
def p9 : ℚ := (A 2 0 + A 2 1 + A 5 3 + A 5 4) * (B 0 0 - B 0 2 + B 3 3 - B 3 5)
/-- Product 10. -/
def p10 : ℚ := (A 0 0 + A 0 1 - A 0 2 - A 1 1 + A 1 2 + A 2 0 + A 2 1 + A 3 3 + A 3 4 - A 3 5 - A 4 4 + A 4 5 + A 5 3 + A 5 4) * (B 1 2 + B 4 5)
/-- Product 11. -/
def p11 : ℚ := (A 2 1 + A 5 4) * (-B 0 0 + B 0 2 + B 1 0 - B 1 1 - B 1 2 - B 2 0 + B 2 1 - B 3 3 + B 3 5 + B 4 3 - B 4 4 - B 4 5 - B 5 3 + B 5 4)
/-- Product 12. -/
def p12 : ℚ := (A 0 2 + A 2 1 + A 2 2 + A 3 5 + A 5 4 + A 5 5) * (B 1 1 + B 2 0 - B 2 1 + B 4 4 + B 5 3 - B 5 4)
/-- Product 13. -/
def p13 : ℚ := (A 0 2 + A 2 2 + A 3 5 + A 5 5) * (-B 1 1 + B 2 1 - B 4 4 + B 5 4)
/-- Product 14. -/
def p14 : ℚ := (A 0 2 + A 3 5) * (B 2 0 + B 5 3)
/-- Product 15. -/
def p15 : ℚ := (-A 2 1 - A 2 2 - A 5 4 - A 5 5) * (-B 2 0 + B 2 1 - B 5 3 + B 5 4)
/-- Product 16. -/
def p16 : ℚ := (A 0 2 + A 1 1 - A 1 2 + A 3 5 + A 4 4 - A 4 5) * (B 1 2 - B 2 0 + B 2 2 + B 4 5 - B 5 3 + B 5 5)
/-- Product 17. -/
def p17 : ℚ := (-A 0 2 + A 1 2 - A 3 5 + A 4 5) * (B 1 2 + B 2 2 + B 4 5 + B 5 5)
/-- Product 18. -/
def p18 : ℚ := (A 1 1 - A 1 2 + A 4 4 - A 4 5) * (B 2 0 - B 2 2 + B 5 3 - B 5 5)
/-- Product 19. -/
def p19 : ℚ := (A 0 1 + A 3 4) * (B 1 0 + B 4 3)
/-- Product 20. -/
def p20 : ℚ := (A 1 2 + A 4 5) * (B 2 1 + B 5 4)
/-- Product 21. -/
def p21 : ℚ := (A 1 0 + A 4 3) * (B 0 2 + B 3 5)
/-- Product 22. -/
def p22 : ℚ := (A 2 0 + A 5 3) * (B 0 1 + B 3 4)
/-- Product 23. -/
def p23 : ℚ := (A 2 2 + A 5 5) * (B 2 2 + B 5 5)
/-- Product 24. -/
def p24 : ℚ := (A 3 0 - A 3 1 - A 3 2 + A 3 3 - A 3 4 - A 3 5 + A 4 0 - A 4 1 + A 4 3 - A 4 4 - A 5 1 - A 5 2 - A 5 4 - A 5 5) * (-B 1 1)
/-- Product 25. -/
def p25 : ℚ := (A 3 0 + A 3 3 + A 4 0 + A 4 3) * (B 0 1 + B 1 1)
/-- Product 26. -/
def p26 : ℚ := (A 4 1 + A 4 4) * (B 0 0 - B 0 1 + B 1 0 - B 1 1 - B 1 2 + B 2 0 - B 2 2)
/-- Product 27. -/
def p27 : ℚ := (-A 3 0 - A 3 3 - A 4 0 + A 4 1 - A 4 3 + A 4 4) * (-B 0 0 + B 0 1 + B 1 1)
/-- Product 28. -/
def p28 : ℚ := (-A 4 0 + A 4 1 - A 4 3 + A 4 4) * (-B 0 0 + B 0 1)
/-- Product 29. -/
def p29 : ℚ := (A 3 0 + A 3 3) * (-B 0 0)
/-- Product 30. -/
def p30 : ℚ := (A 3 0 + A 3 3 + A 5 0 + A 5 1 + A 5 3 + A 5 4) * (B 0 0 - B 0 2 + B 1 2)
/-- Product 31. -/
def p31 : ℚ := (A 3 0 + A 3 3 + A 5 0 + A 5 3) * (-B 0 2 + B 1 2)
/-- Product 32. -/
def p32 : ℚ := (A 5 0 + A 5 1 + A 5 3 + A 5 4) * (B 0 0 - B 0 2)
/-- Product 33. -/
def p33 : ℚ := (A 3 0 + A 3 1 - A 3 2 + A 3 3 + A 3 4 - A 3 5 - A 4 1 + A 4 2 - A 4 4 + A 4 5 + A 5 0 + A 5 1 + A 5 3 + A 5 4) * (B 1 2)
/-- Product 34. -/
def p34 : ℚ := (A 5 1 + A 5 4) * (-B 0 0 + B 0 2 + B 1 0 - B 1 1 - B 1 2 - B 2 0 + B 2 1)
/-- Product 35. -/
def p35 : ℚ := (A 3 2 + A 3 5 + A 5 1 + A 5 2 + A 5 4 + A 5 5) * (B 1 1 + B 2 0 - B 2 1)
/-- Product 36. -/
def p36 : ℚ := (A 3 2 + A 3 5 + A 5 2 + A 5 5) * (-B 1 1 + B 2 1)
/-- Product 37. -/
def p37 : ℚ := (A 3 2 + A 3 5) * (B 2 0)
/-- Product 38. -/
def p38 : ℚ := (-A 5 1 - A 5 2 - A 5 4 - A 5 5) * (-B 2 0 + B 2 1)
/-- Product 39. -/
def p39 : ℚ := (A 3 2 + A 3 5 + A 4 1 - A 4 2 + A 4 4 - A 4 5) * (B 1 2 - B 2 0 + B 2 2)
/-- Product 40. -/
def p40 : ℚ := (-A 3 2 - A 3 5 + A 4 2 + A 4 5) * (B 1 2 + B 2 2)
/-- Product 41. -/
def p41 : ℚ := (A 4 1 - A 4 2 + A 4 4 - A 4 5) * (B 2 0 - B 2 2)
/-- Product 42. -/
def p42 : ℚ := (A 3 1 + A 3 4) * (B 1 0)
/-- Product 43. -/
def p43 : ℚ := (A 4 2 + A 4 5) * (B 2 1)
/-- Product 44. -/
def p44 : ℚ := (A 4 0 + A 4 3) * (B 0 2)
/-- Product 45. -/
def p45 : ℚ := (A 5 0 + A 5 3) * (B 0 1)
/-- Product 46. -/
def p46 : ℚ := (A 5 2 + A 5 5) * (B 2 2)
/-- Product 47. -/
def p47 : ℚ := (A 0 0 - A 0 1 - A 0 2 + A 1 0 - A 1 1 - A 2 1 - A 2 2) * (-B 1 4 + B 4 4)
/-- Product 48. -/
def p48 : ℚ := (A 0 0 + A 1 0) * (B 0 4 + B 1 4 - B 3 4 - B 4 4)
/-- Product 49. -/
def p49 : ℚ := (A 1 1) * (B 0 3 - B 0 4 + B 1 3 - B 1 4 - B 1 5 + B 2 3 - B 2 5 - B 3 3 + B 3 4 - B 4 3 + B 4 4 + B 4 5 - B 5 3 + B 5 5)
/-- Product 50. -/
def p50 : ℚ := (-A 0 0 - A 1 0 + A 1 1) * (-B 0 3 + B 0 4 + B 1 4 + B 3 3 - B 3 4 - B 4 4)
/-- Product 51. -/
def p51 : ℚ := (-A 1 0 + A 1 1) * (-B 0 3 + B 0 4 + B 3 3 - B 3 4)
/-- Product 52. -/
def p52 : ℚ := (A 0 0) * (-B 0 3 + B 3 3)
/-- Product 53. -/
def p53 : ℚ := (A 0 0 + A 2 0 + A 2 1) * (B 0 3 - B 0 5 + B 1 5 - B 3 3 + B 3 5 - B 4 5)
/-- Product 54. -/
def p54 : ℚ := (A 0 0 + A 2 0) * (-B 0 5 + B 1 5 + B 3 5 - B 4 5)
/-- Product 55. -/
def p55 : ℚ := (A 2 0 + A 2 1) * (B 0 3 - B 0 5 - B 3 3 + B 3 5)
/-- Product 56. -/
def p56 : ℚ := (A 0 0 + A 0 1 - A 0 2 - A 1 1 + A 1 2 + A 2 0 + A 2 1) * (B 1 5 - B 4 5)
/-- Product 57. -/
def p57 : ℚ := (A 2 1) * (-B 0 3 + B 0 5 + B 1 3 - B 1 4 - B 1 5 - B 2 3 + B 2 4 + B 3 3 - B 3 5 - B 4 3 + B 4 4 + B 4 5 + B 5 3 - B 5 4)
/-- Product 58. -/
def p58 : ℚ := (A 0 2 + A 2 1 + A 2 2) * (B 1 4 + B 2 3 - B 2 4 - B 4 4 - B 5 3 + B 5 4)
/-- Product 59. -/
def p59 : ℚ := (A 0 2 + A 2 2) * (-B 1 4 + B 2 4 + B 4 4 - B 5 4)
/-- Product 60. -/
def p60 : ℚ := (A 0 2) * (B 2 3 - B 5 3)
/-- Product 61. -/
def p61 : ℚ := (-A 2 1 - A 2 2) * (-B 2 3 + B 2 4 + B 5 3 - B 5 4)
/-- Product 62. -/
def p62 : ℚ := (A 0 2 + A 1 1 - A 1 2) * (B 1 5 - B 2 3 + B 2 5 - B 4 5 + B 5 3 - B 5 5)
/-- Product 63. -/
def p63 : ℚ := (-A 0 2 + A 1 2) * (B 1 5 + B 2 5 - B 4 5 - B 5 5)
/-- Product 64. -/
def p64 : ℚ := (A 1 1 - A 1 2) * (B 2 3 - B 2 5 - B 5 3 + B 5 5)
/-- Product 65. -/
def p65 : ℚ := (A 0 1) * (B 1 3 - B 4 3)
/-- Product 66. -/
def p66 : ℚ := (A 1 2) * (B 2 4 - B 5 4)
/-- Product 67. -/
def p67 : ℚ := (A 1 0) * (B 0 5 - B 3 5)
/-- Product 68. -/
def p68 : ℚ := (A 2 0) * (B 0 4 - B 3 4)
/-- Product 69. -/
def p69 : ℚ := (A 2 2) * (B 2 5 - B 5 5)
/-- Product 70. -/
def p70 : ℚ := (A 3 3 - A 3 4 - A 3 5 + A 4 3 - A 4 4 - A 5 4 - A 5 5) * (B 1 1 - B 4 1)
/-- Product 71. -/
def p71 : ℚ := (A 3 3 + A 4 3) * (-B 0 1 - B 1 1 + B 3 1 + B 4 1)
/-- Product 72. -/
def p72 : ℚ := (A 4 4) * (-B 0 0 + B 0 1 - B 1 0 + B 1 1 + B 1 2 - B 2 0 + B 2 2 + B 3 0 - B 3 1 + B 4 0 - B 4 1 - B 4 2 + B 5 0 - B 5 2)
/-- Product 73. -/
def p73 : ℚ := (-A 3 3 - A 4 3 + A 4 4) * (B 0 0 - B 0 1 - B 1 1 - B 3 0 + B 3 1 + B 4 1)
/-- Product 74. -/
def p74 : ℚ := (-A 4 3 + A 4 4) * (B 0 0 - B 0 1 - B 3 0 + B 3 1)
/-- Product 75. -/
def p75 : ℚ := (A 3 3) * (B 0 0 - B 3 0)
/-- Product 76. -/
def p76 : ℚ := (A 3 3 + A 5 3 + A 5 4) * (-B 0 0 + B 0 2 - B 1 2 + B 3 0 - B 3 2 + B 4 2)
/-- Product 77. -/
def p77 : ℚ := (A 3 3 + A 5 3) * (B 0 2 - B 1 2 - B 3 2 + B 4 2)
/-- Product 78. -/
def p78 : ℚ := (A 5 3 + A 5 4) * (-B 0 0 + B 0 2 + B 3 0 - B 3 2)
/-- Product 79. -/
def p79 : ℚ := (A 3 3 + A 3 4 - A 3 5 - A 4 4 + A 4 5 + A 5 3 + A 5 4) * (-B 1 2 + B 4 2)
/-- Product 80. -/
def p80 : ℚ := (A 5 4) * (B 0 0 - B 0 2 - B 1 0 + B 1 1 + B 1 2 + B 2 0 - B 2 1 - B 3 0 + B 3 2 + B 4 0 - B 4 1 - B 4 2 - B 5 0 + B 5 1)
/-- Product 81. -/
def p81 : ℚ := (A 3 5 + A 5 4 + A 5 5) * (-B 1 1 - B 2 0 + B 2 1 + B 4 1 + B 5 0 - B 5 1)
/-- Product 82. -/
def p82 : ℚ := (A 3 5 + A 5 5) * (B 1 1 - B 2 1 - B 4 1 + B 5 1)
/-- Product 83. -/
def p83 : ℚ := (A 3 5) * (-B 2 0 + B 5 0)
/-- Product 84. -/
def p84 : ℚ := (-A 5 4 - A 5 5) * (B 2 0 - B 2 1 - B 5 0 + B 5 1)
/-- Product 85. -/
def p85 : ℚ := (A 3 5 + A 4 4 - A 4 5) * (-B 1 2 + B 2 0 - B 2 2 + B 4 2 - B 5 0 + B 5 2)
/-- Product 86. -/
def p86 : ℚ := (-A 3 5 + A 4 5) * (-B 1 2 - B 2 2 + B 4 2 + B 5 2)
/-- Product 87. -/
def p87 : ℚ := (A 4 4 - A 4 5) * (-B 2 0 + B 2 2 + B 5 0 - B 5 2)
/-- Product 88. -/
def p88 : ℚ := (A 3 4) * (-B 1 0 + B 4 0)
/-- Product 89. -/
def p89 : ℚ := (A 4 5) * (-B 2 1 + B 5 1)
/-- Product 90. -/
def p90 : ℚ := (A 4 3) * (-B 0 2 + B 3 2)
/-- Product 91. -/
def p91 : ℚ := (A 5 3) * (-B 0 1 + B 3 1)
/-- Product 92. -/
def p92 : ℚ := (A 5 5) * (-B 2 2 + B 5 2)
/-- Product 93. -/
def p93 : ℚ := (A 0 0 - A 0 1 - A 0 2 + A 0 3 - A 0 4 - A 0 5 + A 1 0 - A 1 1 + A 1 3 - A 1 4 - A 2 1 - A 2 2 - A 2 4 - A 2 5) * (-B 4 4)
/-- Product 94. -/
def p94 : ℚ := (A 0 0 + A 0 3 + A 1 0 + A 1 3) * (B 3 4 + B 4 4)
/-- Product 95. -/
def p95 : ℚ := (A 1 1 + A 1 4) * (B 3 3 - B 3 4 + B 4 3 - B 4 4 - B 4 5 + B 5 3 - B 5 5)
/-- Product 96. -/
def p96 : ℚ := (-A 0 0 - A 0 3 - A 1 0 + A 1 1 - A 1 3 + A 1 4) * (-B 3 3 + B 3 4 + B 4 4)
/-- Product 97. -/
def p97 : ℚ := (-A 1 0 + A 1 1 - A 1 3 + A 1 4) * (-B 3 3 + B 3 4)
/-- Product 98. -/
def p98 : ℚ := (A 0 0 + A 0 3) * (-B 3 3)
/-- Product 99. -/
def p99 : ℚ := (A 0 0 + A 0 3 + A 2 0 + A 2 1 + A 2 3 + A 2 4) * (B 3 3 - B 3 5 + B 4 5)
/-- Product 100. -/
def p100 : ℚ := (A 0 0 + A 0 3 + A 2 0 + A 2 3) * (-B 3 5 + B 4 5)
/-- Product 101. -/
def p101 : ℚ := (A 2 0 + A 2 1 + A 2 3 + A 2 4) * (B 3 3 - B 3 5)
/-- Product 102. -/
def p102 : ℚ := (A 0 0 + A 0 1 - A 0 2 + A 0 3 + A 0 4 - A 0 5 - A 1 1 + A 1 2 - A 1 4 + A 1 5 + A 2 0 + A 2 1 + A 2 3 + A 2 4) * (B 4 5)
/-- Product 103. -/
def p103 : ℚ := (A 2 1 + A 2 4) * (-B 3 3 + B 3 5 + B 4 3 - B 4 4 - B 4 5 - B 5 3 + B 5 4)
/-- Product 104. -/
def p104 : ℚ := (A 0 2 + A 0 5 + A 2 1 + A 2 2 + A 2 4 + A 2 5) * (B 4 4 + B 5 3 - B 5 4)
/-- Product 105. -/
def p105 : ℚ := (A 0 2 + A 0 5 + A 2 2 + A 2 5) * (-B 4 4 + B 5 4)
/-- Product 106. -/
def p106 : ℚ := (A 0 2 + A 0 5) * (B 5 3)
/-- Product 107. -/
def p107 : ℚ := (-A 2 1 - A 2 2 - A 2 4 - A 2 5) * (-B 5 3 + B 5 4)
/-- Product 108. -/
def p108 : ℚ := (A 0 2 + A 0 5 + A 1 1 - A 1 2 + A 1 4 - A 1 5) * (B 4 5 - B 5 3 + B 5 5)
/-- Product 109. -/
def p109 : ℚ := (-A 0 2 - A 0 5 + A 1 2 + A 1 5) * (B 4 5 + B 5 5)
/-- Product 110. -/
def p110 : ℚ := (A 1 1 - A 1 2 + A 1 4 - A 1 5) * (B 5 3 - B 5 5)
/-- Product 111. -/
def p111 : ℚ := (A 0 1 + A 0 4) * (B 4 3)
/-- Product 112. -/
def p112 : ℚ := (A 1 2 + A 1 5) * (B 5 4)
/-- Product 113. -/
def p113 : ℚ := (A 1 0 + A 1 3) * (B 3 5)
/-- Product 114. -/
def p114 : ℚ := (A 2 0 + A 2 3) * (B 3 4)
/-- Product 115. -/
def p115 : ℚ := (A 2 2 + A 2 5) * (B 5 5)
/-- Product 116. -/
def p116 : ℚ := (-A 0 0 + A 0 1 + A 0 2 - A 1 0 + A 1 1 + A 2 1 + A 2 2 + A 3 0 - A 3 1 - A 3 2 + A 4 0 - A 4 1 - A 5 1 - A 5 2) * (-B 1 1 - B 1 4)
/-- Product 117. -/
def p117 : ℚ := (-A 0 0 - A 1 0 + A 3 0 + A 4 0) * (B 0 1 + B 0 4 + B 1 1 + B 1 4)
/-- Product 118. -/
def p118 : ℚ := (-A 1 1 + A 4 1) * (B 0 0 - B 0 1 + B 0 3 - B 0 4 + B 1 0 - B 1 1 - B 1 2 + B 1 3 - B 1 4 - B 1 5 + B 2 0 - B 2 2 + B 2 3 - B 2 5)
/-- Product 119. -/
def p119 : ℚ := (A 0 0 + A 1 0 - A 1 1 - A 3 0 - A 4 0 + A 4 1) * (-B 0 0 + B 0 1 - B 0 3 + B 0 4 + B 1 1 + B 1 4)
/-- Product 120. -/
def p120 : ℚ := (A 1 0 - A 1 1 - A 4 0 + A 4 1) * (-B 0 0 + B 0 1 - B 0 3 + B 0 4)
/-- Product 121. -/
def p121 : ℚ := (-A 0 0 + A 3 0) * (-B 0 0 - B 0 3)
/-- Product 122. -/
def p122 : ℚ := (-A 0 0 - A 2 0 - A 2 1 + A 3 0 + A 5 0 + A 5 1) * (B 0 0 - B 0 2 + B 0 3 - B 0 5 + B 1 2 + B 1 5)
/-- Product 123. -/
def p123 : ℚ := (-A 0 0 - A 2 0 + A 3 0 + A 5 0) * (-B 0 2 - B 0 5 + B 1 2 + B 1 5)
/-- Product 124. -/
def p124 : ℚ := (-A 2 0 - A 2 1 + A 5 0 + A 5 1) * (B 0 0 - B 0 2 + B 0 3 - B 0 5)
/-- Product 125. -/
def p125 : ℚ := (-A 0 0 - A 0 1 + A 0 2 + A 1 1 - A 1 2 - A 2 0 - A 2 1 + A 3 0 + A 3 1 - A 3 2 - A 4 1 + A 4 2 + A 5 0 + A 5 1) * (B 1 2 + B 1 5)
/-- Product 126. -/
def p126 : ℚ := (-A 2 1 + A 5 1) * (-B 0 0 + B 0 2 - B 0 3 + B 0 5 + B 1 0 - B 1 1 - B 1 2 + B 1 3 - B 1 4 - B 1 5 - B 2 0 + B 2 1 - B 2 3 + B 2 4)
/-- Product 127. -/
def p127 : ℚ := (-A 0 2 - A 2 1 - A 2 2 + A 3 2 + A 5 1 + A 5 2) * (B 1 1 + B 1 4 + B 2 0 - B 2 1 + B 2 3 - B 2 4)
/-- Product 128. -/
def p128 : ℚ := (-A 0 2 - A 2 2 + A 3 2 + A 5 2) * (-B 1 1 - B 1 4 + B 2 1 + B 2 4)
/-- Product 129. -/
def p129 : ℚ := (-A 0 2 + A 3 2) * (B 2 0 + B 2 3)
/-- Product 130. -/
def p130 : ℚ := (A 2 1 + A 2 2 - A 5 1 - A 5 2) * (-B 2 0 + B 2 1 - B 2 3 + B 2 4)
/-- Product 131. -/
def p131 : ℚ := (-A 0 2 - A 1 1 + A 1 2 + A 3 2 + A 4 1 - A 4 2) * (B 1 2 + B 1 5 - B 2 0 + B 2 2 - B 2 3 + B 2 5)
/-- Product 132. -/
def p132 : ℚ := (A 0 2 - A 1 2 - A 3 2 + A 4 2) * (B 1 2 + B 1 5 + B 2 2 + B 2 5)
/-- Product 133. -/
def p133 : ℚ := (-A 1 1 + A 1 2 + A 4 1 - A 4 2) * (B 2 0 - B 2 2 + B 2 3 - B 2 5)
/-- Product 134. -/
def p134 : ℚ := (-A 0 1 + A 3 1) * (B 1 0 + B 1 3)
/-- Product 135. -/
def p135 : ℚ := (-A 1 2 + A 4 2) * (B 2 1 + B 2 4)
/-- Product 136. -/
def p136 : ℚ := (-A 1 0 + A 4 0) * (B 0 2 + B 0 5)
/-- Product 137. -/
def p137 : ℚ := (-A 2 0 + A 5 0) * (B 0 1 + B 0 4)
/-- Product 138. -/
def p138 : ℚ := (-A 2 2 + A 5 2) * (B 2 2 + B 2 5)
/-- Product 139. -/
def p139 : ℚ := (A 0 3 - A 0 4 - A 0 5 + A 1 3 - A 1 4 - A 2 4 - A 2 5 - A 3 3 + A 3 4 + A 3 5 - A 4 3 + A 4 4 + A 5 4 + A 5 5) * (-B 4 1 - B 4 4)
/-- Product 140. -/
def p140 : ℚ := (A 0 3 + A 1 3 - A 3 3 - A 4 3) * (B 3 1 + B 3 4 + B 4 1 + B 4 4)
/-- Product 141. -/
def p141 : ℚ := (A 1 4 - A 4 4) * (B 3 0 - B 3 1 + B 3 3 - B 3 4 + B 4 0 - B 4 1 - B 4 2 + B 4 3 - B 4 4 - B 4 5 + B 5 0 - B 5 2 + B 5 3 - B 5 5)
/-- Product 142. -/
def p142 : ℚ := (-A 0 3 - A 1 3 + A 1 4 + A 3 3 + A 4 3 - A 4 4) * (-B 3 0 + B 3 1 - B 3 3 + B 3 4 + B 4 1 + B 4 4)
/-- Product 143. -/
def p143 : ℚ := (-A 1 3 + A 1 4 + A 4 3 - A 4 4) * (-B 3 0 + B 3 1 - B 3 3 + B 3 4)
/-- Product 144. -/
def p144 : ℚ := (A 0 3 - A 3 3) * (-B 3 0 - B 3 3)
/-- Product 145. -/
def p145 : ℚ := (A 0 3 + A 2 3 + A 2 4 - A 3 3 - A 5 3 - A 5 4) * (B 3 0 - B 3 2 + B 3 3 - B 3 5 + B 4 2 + B 4 5)
/-- Product 146. -/
def p146 : ℚ := (A 0 3 + A 2 3 - A 3 3 - A 5 3) * (-B 3 2 - B 3 5 + B 4 2 + B 4 5)
/-- Product 147. -/
def p147 : ℚ := (A 2 3 + A 2 4 - A 5 3 - A 5 4) * (B 3 0 - B 3 2 + B 3 3 - B 3 5)
/-- Product 148. -/
def p148 : ℚ := (A 0 3 + A 0 4 - A 0 5 - A 1 4 + A 1 5 + A 2 3 + A 2 4 - A 3 3 - A 3 4 + A 3 5 + A 4 4 - A 4 5 - A 5 3 - A 5 4) * (B 4 2 + B 4 5)
/-- Product 149. -/
def p149 : ℚ := (A 2 4 - A 5 4) * (-B 3 0 + B 3 2 - B 3 3 + B 3 5 + B 4 0 - B 4 1 - B 4 2 + B 4 3 - B 4 4 - B 4 5 - B 5 0 + B 5 1 - B 5 3 + B 5 4)
/-- Product 150. -/
def p150 : ℚ := (A 0 5 + A 2 4 + A 2 5 - A 3 5 - A 5 4 - A 5 5) * (B 4 1 + B 4 4 + B 5 0 - B 5 1 + B 5 3 - B 5 4)
/-- Product 151. -/
def p151 : ℚ := (A 0 5 + A 2 5 - A 3 5 - A 5 5) * (-B 4 1 - B 4 4 + B 5 1 + B 5 4)
/-- Product 152. -/
def p152 : ℚ := (A 0 5 - A 3 5) * (B 5 0 + B 5 3)
/-- Product 153. -/
def p153 : ℚ := (-A 2 4 - A 2 5 + A 5 4 + A 5 5) * (-B 5 0 + B 5 1 - B 5 3 + B 5 4)
/-- Product 154. -/
def p154 : ℚ := (A 0 5 + A 1 4 - A 1 5 - A 3 5 - A 4 4 + A 4 5) * (B 4 2 + B 4 5 - B 5 0 + B 5 2 - B 5 3 + B 5 5)
/-- Product 155. -/
def p155 : ℚ := (-A 0 5 + A 1 5 + A 3 5 - A 4 5) * (B 4 2 + B 4 5 + B 5 2 + B 5 5)
/-- Product 156. -/
def p156 : ℚ := (A 1 4 - A 1 5 - A 4 4 + A 4 5) * (B 5 0 - B 5 2 + B 5 3 - B 5 5)
/-- Product 157. -/
def p157 : ℚ := (A 0 4 - A 3 4) * (B 4 0 + B 4 3)
/-- Product 158. -/
def p158 : ℚ := (A 1 5 - A 4 5) * (B 5 1 + B 5 4)
/-- Product 159. -/
def p159 : ℚ := (A 1 3 - A 4 3) * (B 3 2 + B 3 5)
/-- Product 160. -/
def p160 : ℚ := (A 2 3 - A 5 3) * (B 3 1 + B 3 4)
/-- Product 161. -/
def p161 : ℚ := (A 2 5 - A 5 5) * (B 5 2 + B 5 5)

/-- The proposed rule: output (i, j) is the signed sum of the products used there. -/
def scheme : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  match i, j with
  | 0, 0 => -p6 A B + p14 A B + p19 A B - p75 A B + p83 A B + p88 A B + p98 A B - p106 A B - p111 A B - p144 A B + p152 A B + p157 A B
  | 0, 1 => p1 A B - p4 A B + p5 A B - p6 A B - p12 A B + p14 A B + p15 A B + p70 A B - p73 A B + p74 A B - p75 A B - p81 A B + p83 A B + p84 A B - p93 A B + p96 A B - p97 A B + p98 A B + p104 A B - p106 A B - p107 A B + p139 A B - p142 A B + p143 A B - p144 A B - p150 A B + p152 A B + p153 A B
  | 0, 2 => -p6 A B - p7 A B + p9 A B + p10 A B + p14 A B + p16 A B + p18 A B - p75 A B - p76 A B + p78 A B + p79 A B + p83 A B + p85 A B + p87 A B + p98 A B + p99 A B - p101 A B - p102 A B - p106 A B - p108 A B - p110 A B - p144 A B - p145 A B + p147 A B + p148 A B + p152 A B + p154 A B + p156 A B
  | 0, 3 => -p52 A B + p60 A B + p65 A B - p98 A B + p106 A B + p111 A B
  | 0, 4 => p47 A B - p50 A B + p51 A B - p52 A B - p58 A B + p60 A B + p61 A B + p93 A B - p96 A B + p97 A B - p98 A B - p104 A B + p106 A B + p107 A B
  | 0, 5 => -p52 A B - p53 A B + p55 A B + p56 A B + p60 A B + p62 A B + p64 A B - p98 A B - p99 A B + p101 A B + p102 A B + p106 A B + p108 A B + p110 A B
  | 1, 0 => p2 A B + p3 A B + p4 A B + p6 A B + p14 A B + p16 A B + p17 A B + p71 A B + p72 A B + p73 A B + p75 A B + p83 A B + p85 A B + p86 A B - p94 A B - p95 A B - p96 A B - p98 A B - p106 A B - p108 A B - p109 A B + p140 A B + p141 A B + p142 A B + p144 A B + p152 A B + p154 A B + p155 A B
  | 1, 1 => p2 A B + p4 A B - p5 A B + p6 A B + p20 A B + p71 A B + p73 A B - p74 A B + p75 A B + p89 A B - p94 A B - p96 A B + p97 A B - p98 A B - p112 A B + p140 A B + p142 A B - p143 A B + p144 A B + p158 A B
  | 1, 2 => p14 A B + p16 A B + p17 A B + p18 A B + p21 A B + p83 A B + p85 A B + p86 A B + p87 A B + p90 A B - p106 A B - p108 A B - p109 A B - p110 A B - p113 A B + p152 A B + p154 A B + p155 A B + p156 A B + p159 A B
  | 1, 3 => p48 A B + p49 A B + p50 A B + p52 A B + p60 A B + p62 A B + p63 A B + p94 A B + p95 A B + p96 A B + p98 A B + p106 A B + p108 A B + p109 A B
  | 1, 4 => p48 A B + p50 A B - p51 A B + p52 A B + p66 A B + p94 A B + p96 A B - p97 A B + p98 A B + p112 A B
  | 1, 5 => p60 A B + p62 A B + p63 A B + p64 A B + p67 A B + p106 A B + p108 A B + p109 A B + p110 A B + p113 A B
  | 2, 0 => p6 A B + p7 A B - p8 A B + p11 A B + p12 A B + p13 A B - p14 A B + p75 A B + p76 A B - p77 A B + p80 A B + p81 A B + p82 A B - p83 A B - p98 A B - p99 A B + p100 A B - p103 A B - p104 A B - p105 A B + p106 A B + p144 A B + p145 A B - p146 A B + p149 A B + p150 A B + p151 A B - p152 A B
  | 2, 1 => p12 A B + p13 A B - p14 A B - p15 A B + p22 A B + p81 A B + p82 A B - p83 A B - p84 A B + p91 A B - p104 A B - p105 A B + p106 A B + p107 A B - p114 A B + p150 A B + p151 A B - p152 A B - p153 A B + p160 A B
  | 2, 2 => p6 A B + p7 A B - p8 A B - p9 A B + p23 A B + p75 A B + p76 A B - p77 A B - p78 A B + p92 A B - p98 A B - p99 A B + p100 A B + p101 A B - p115 A B + p144 A B + p145 A B - p146 A B - p147 A B + p161 A B
  | 2, 3 => p52 A B + p53 A B - p54 A B + p57 A B + p58 A B + p59 A B - p60 A B + p98 A B + p99 A B - p100 A B + p103 A B + p104 A B + p105 A B - p106 A B
  | 2, 4 => p58 A B + p59 A B - p60 A B - p61 A B + p68 A B + p104 A B + p105 A B - p106 A B - p107 A B + p114 A B
  | 2, 5 => p52 A B + p53 A B - p54 A B - p55 A B + p69 A B + p98 A B + p99 A B - p100 A B - p101 A B + p115 A B
  | 3, 0 => -p29 A B + p37 A B + p42 A B - p75 A B + p83 A B + p88 A B
  | 3, 1 => p24 A B - p27 A B + p28 A B - p29 A B - p35 A B + p37 A B + p38 A B + p70 A B - p73 A B + p74 A B - p75 A B - p81 A B + p83 A B + p84 A B
  | 3, 2 => -p29 A B - p30 A B + p32 A B + p33 A B + p37 A B + p39 A B + p41 A B - p75 A B - p76 A B + p78 A B + p79 A B + p83 A B + p85 A B + p87 A B
  | 3, 3 => -p6 A B + p14 A B + p19 A B + p29 A B - p37 A B - p42 A B - p52 A B + p60 A B + p65 A B - p121 A B + p129 A B + p134 A B
  | 3, 4 => p1 A B - p4 A B + p5 A B - p6 A B - p12 A B + p14 A B + p15 A B - p24 A B + p27 A B - p28 A B + p29 A B + p35 A B - p37 A B - p38 A B + p47 A B - p50 A B + p51 A B - p52 A B - p58 A B + p60 A B + p61 A B + p116 A B - p119 A B + p120 A B - p121 A B - p127 A B + p129 A B + p130 A B
  | 3, 5 => -p6 A B - p7 A B + p9 A B + p10 A B + p14 A B + p16 A B + p18 A B + p29 A B + p30 A B - p32 A B - p33 A B - p37 A B - p39 A B - p41 A B - p52 A B - p53 A B + p55 A B + p56 A B + p60 A B + p62 A B + p64 A B - p121 A B - p122 A B + p124 A B + p125 A B + p129 A B + p131 A B + p133 A B
  | 4, 0 => p25 A B + p26 A B + p27 A B + p29 A B + p37 A B + p39 A B + p40 A B + p71 A B + p72 A B + p73 A B + p75 A B + p83 A B + p85 A B + p86 A B
  | 4, 1 => p25 A B + p27 A B - p28 A B + p29 A B + p43 A B + p71 A B + p73 A B - p74 A B + p75 A B + p89 A B
  | 4, 2 => p37 A B + p39 A B + p40 A B + p41 A B + p44 A B + p83 A B + p85 A B + p86 A B + p87 A B + p90 A B
  | 4, 3 => p2 A B + p3 A B + p4 A B + p6 A B + p14 A B + p16 A B + p17 A B - p25 A B - p26 A B - p27 A B - p29 A B - p37 A B - p39 A B - p40 A B + p48 A B + p49 A B + p50 A B + p52 A B + p60 A B + p62 A B + p63 A B + p117 A B + p118 A B + p119 A B + p121 A B + p129 A B + p131 A B + p132 A B
  | 4, 4 => p2 A B + p4 A B - p5 A B + p6 A B + p20 A B - p25 A B - p27 A B + p28 A B - p29 A B - p43 A B + p48 A B + p50 A B - p51 A B + p52 A B + p66 A B + p117 A B + p119 A B - p120 A B + p121 A B + p135 A B
  | 4, 5 => p14 A B + p16 A B + p17 A B + p18 A B + p21 A B - p37 A B - p39 A B - p40 A B - p41 A B - p44 A B + p60 A B + p62 A B + p63 A B + p64 A B + p67 A B + p129 A B + p131 A B + p132 A B + p133 A B + p136 A B
  | 5, 0 => p29 A B + p30 A B - p31 A B + p34 A B + p35 A B + p36 A B - p37 A B + p75 A B + p76 A B - p77 A B + p80 A B + p81 A B + p82 A B - p83 A B
  | 5, 1 => p35 A B + p36 A B - p37 A B - p38 A B + p45 A B + p81 A B + p82 A B - p83 A B - p84 A B + p91 A B
  | 5, 2 => p29 A B + p30 A B - p31 A B - p32 A B + p46 A B + p75 A B + p76 A B - p77 A B - p78 A B + p92 A B
  | 5, 3 => p6 A B + p7 A B - p8 A B + p11 A B + p12 A B + p13 A B - p14 A B - p29 A B - p30 A B + p31 A B - p34 A B - p35 A B - p36 A B + p37 A B + p52 A B + p53 A B - p54 A B + p57 A B + p58 A B + p59 A B - p60 A B + p121 A B + p122 A B - p123 A B + p126 A B + p127 A B + p128 A B - p129 A B
  | 5, 4 => p12 A B + p13 A B - p14 A B - p15 A B + p22 A B - p35 A B - p36 A B + p37 A B + p38 A B - p45 A B + p58 A B + p59 A B - p60 A B - p61 A B + p68 A B + p127 A B + p128 A B - p129 A B - p130 A B + p137 A B
  | 5, 5 => p6 A B + p7 A B - p8 A B - p9 A B + p23 A B - p29 A B - p30 A B + p31 A B + p32 A B - p46 A B + p52 A B + p53 A B - p54 A B - p55 A B + p69 A B + p121 A B + p122 A B - p123 A B - p124 A B + p138 A B

/-- For every pair of rational matrices of these sizes, the rule equals the matrix product. -/
theorem scheme_eq_mul : scheme A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scheme, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132, p133, p134, p135, p136, p137, p138, p139, p140, p141, p142, p143, p144, p145, p146, p147, p148, p149, p150, p151, p152, p153, p154, p155, p156, p157, p158, p159, p160, p161, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end GCY.Ring.RKron66

#print axioms GCY.Ring.RKron66.scheme_eq_mul
