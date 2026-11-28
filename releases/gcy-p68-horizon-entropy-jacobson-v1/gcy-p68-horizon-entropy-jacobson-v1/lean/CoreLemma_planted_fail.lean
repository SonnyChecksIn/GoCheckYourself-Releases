import HorizonAlgebra

open HorizonEntropy

/-
  Planted negative control 1: corrupting one weight in the 52-point sphere certificate
  for `b1` must fail kernel verification (`decide` evaluates to false).
-/
def corruptedWeights_b1 : List (Nat × Int) :=
  match certWeights_b1 with
  | (k, w) :: rest => (k, w + 1) :: rest
  | [] => []

theorem planted_fail_corrupted_core_cert :
    (combineSparse rows52 corruptedWeights_b1 == targetUnit 1 certDen_b1) = true := by
  decide
