import QuantumRoutingCertified

open QuantumRoutingCertified

/- Planted false control 2: wrong cubic coefficient (-1 instead of -2) in n = 3 exceptional polynomial closure. -/
theorem planted_n3_wrong_poly_coeff :
    ∀ i j : Fin 6,
      5 * HC_n3_cut123 i j =
        -5 * matEyeInt 6 i j +
        14 * H0_n3_untwisted i j +
        3 * matMulInt H0_n3_untwisted H0_n3_untwisted i j -
        1 * matMulInt H0_n3_untwisted (matMulInt H0_n3_untwisted H0_n3_untwisted) i j := by
  decide
