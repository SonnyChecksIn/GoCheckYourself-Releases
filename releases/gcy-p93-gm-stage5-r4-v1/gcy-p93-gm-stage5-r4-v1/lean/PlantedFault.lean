import GmStage5R4V2Checker

open GmStage5R4V2Checker

-- Planted negative control: falsely asserts k=4 / k=3 HM overlap below 42/55 at sigma = 3/4 (96 <= 90 is false)
theorem planted_fault_k4_k3_overlap_3_4 :
    32 * (5 * 3 - 3 * 4) ≤ 45 * (6 * 3 - 4 * 4) := by
  decide
