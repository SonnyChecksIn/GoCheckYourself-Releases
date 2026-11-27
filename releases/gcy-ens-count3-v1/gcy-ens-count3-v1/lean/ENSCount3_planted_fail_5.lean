import ENSCount3

-- Planted Lean Negative Control 5 (must fail compilation via `decide`):
-- False violation of the Reed-Muller minimum-weight floor 2^{6 - 2} = 16 at s = 6, d = 2.
theorem planted_fail_rm_weight :
    ENSCount3.polyWt (ENSCount3.minWeightWitnessPoly 6 2) < ENSCount3.pow2 4 := by
  decide
