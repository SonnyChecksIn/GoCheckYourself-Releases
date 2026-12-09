import QuantumNpaSpec

open QuantumNpaSpec

-- Deliberate false claim: CHSH quantum bound <= 2.828427 (violates 2*sqrt(2) ~ 2.8284271247)
theorem planted_fault_chsh_below_tsirelson :
    tsirelsonSandwich chshNum chshDen 2828427 1000000 = true := by
  decide
