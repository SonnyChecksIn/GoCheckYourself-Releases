import ENSCount3

-- Planted Lean Negative Control 3 (must fail compilation via `rfl`):
-- False Arf-1 extra annihilator claim at rank t = 4, degree d = 4 (true dim is 36, zero extra).
theorem planted_fail_arf1_extra_ann :
    ENSCount3.annOddDim 4 4 = 37 := by
  rfl
