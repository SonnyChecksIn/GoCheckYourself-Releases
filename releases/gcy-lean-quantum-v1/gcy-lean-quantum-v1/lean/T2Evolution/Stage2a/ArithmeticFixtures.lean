import CompactChecker
-- Sonny. Boundary fixtures checked by ordinary kernel reduction.
open T2Compact
namespace ArithmeticFixtures
theorem C01 : residual 7 (0) = true := by decide
#check @C01
#print axioms C01
theorem C02 : residual 7 (6) = true := by decide
#check @C02
#print axioms C02
theorem C03 : residual 7 (-1) = false := by decide
#check @C03
#print axioms C03
theorem C04 : residual 7 (7) = false := by decide
#check @C04
#print axioms C04
theorem C05 : residual 2 (1) = true := by decide
#check @C05
#print axioms C05
theorem C06 : residual 2 (-1) = false := by decide
#check @C06
#print axioms C06
end ArithmeticFixtures
