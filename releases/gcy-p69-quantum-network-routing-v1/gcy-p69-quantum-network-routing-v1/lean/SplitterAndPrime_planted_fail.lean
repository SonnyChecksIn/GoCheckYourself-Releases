import QuantumRoutingCertified

open QuantumRoutingCertified

/- Planted false control 4: invalid root of -1 modulo 1000033 (350505 instead of 350504). -/
theorem planted_bad_prime_imag_root :
    ((350505 : Int) * 350505 + 1) % 1000033 = 0 := by
  decide
