import ENSCount3

-- Planted Lean Negative Control 1 (must fail compilation via `decide`):
-- False step-3 no-go threshold at D = 50 > exact ceiling 48 for s = 1000, R_3 = 2000, q = 4.
theorem planted_fail_step3_ceiling :
    4 * 2000 * ENSCount3.fallFact 50 3 ≤ ENSCount3.fallFact (1000 - 50 + 3) 3 := by
  decide
