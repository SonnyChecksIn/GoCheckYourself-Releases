import ENSCount3

-- Planted Lean Negative Control 4 (must fail compilation via `rfl`):
-- False dummy-variable annihilator difference (omitting monDim(2, 1) = 3 factor at t = 3, m = 2, d = 4).
theorem planted_fail_dummy_diff :
    ENSCount3.dummyLift (ENSCount3.annEvenDim 3) 2 4 =
      ENSCount3.dummyLift (ENSCount3.annOddDim 3) 2 4 + 8 := by
  rfl
