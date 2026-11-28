import QuantumRoutingCertified

open QuantumRoutingCertified

/- Planted false control 3: wrong-port leakage overclaim on disconnected two-dimer positive control. -/
theorem planted_dimer_wrong_port_leak :
    matPowVecInt H_two_dimer 2 (fun i => if i.val = 0 then 1 else 0) ⟨2, by decide⟩ = 1 := by
  decide
