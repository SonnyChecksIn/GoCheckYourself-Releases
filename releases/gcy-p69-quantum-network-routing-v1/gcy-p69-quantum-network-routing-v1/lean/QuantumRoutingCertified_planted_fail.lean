import QuantumRoutingCertified

open QuantumRoutingCertified

/- Planted false control 1: brightness-only shortcut on halfSplit must be refuted by kernel decide. -/
theorem planted_halfSplit_routes :
    ∀ j l : Fin 2, halfSplitScaledQ j 1 = if j = l then 2 else 0 := by
  decide
