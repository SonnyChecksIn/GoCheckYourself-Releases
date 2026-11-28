import HorizonAlgebra

open HorizonEntropy

/-
  Planted negative control 3: claiming that a restored-state cycle moving heat `Q = 1`
  from `T_cold = 1` to `T_hot = 2` has nonnegative entropy change `Delta S_gen = 1/2 - 1/1 >= 0`
  must fail kernel verification (`decide` evaluates to false).
-/
def cycleDeltaSNum (Qheat Tcold Thot : Int) : Int :=
  Qheat * Tcold - Qheat * Thot

theorem planted_fail_reversed_cycle_sign :
    (0 < cycleDeltaSNum 1 1 2) := by
  decide
