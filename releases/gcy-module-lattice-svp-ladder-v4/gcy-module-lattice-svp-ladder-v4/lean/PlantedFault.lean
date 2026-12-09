import LadderCerts

open LadderCerts

-- Planted fault: mislabel a T5_GAP Rung 4 instance as exact T3 (tag=3), must fail kernel decide
theorem planted_mislabeled_t3_should_fail :
    rowValid { instId := 64, dim := 72, rank := 36, q := 12289, tag := 3, rLow := 28980, rUpper := 61134, gammaMilli := 1453 } = true := by decide
