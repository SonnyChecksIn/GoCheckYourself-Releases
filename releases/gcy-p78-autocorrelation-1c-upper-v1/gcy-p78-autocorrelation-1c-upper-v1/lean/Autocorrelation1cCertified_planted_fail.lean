/-
  Autocorrelation1cCertified_planted_fail.lean
  Seven planted negative controls for `Autocorrelation1cCertified.lean`.
  Every theorem MUST fail compilation via genuine kernel refutation:
    `Tactic `decide` proved that the proposition ... is false`
-/

import Autocorrelation1cCertified

open Autocorrelation1cCertified

-- Control 1: Leaf-cover gap (shifts leaf 1 start from 4064 to 4065)
theorem planted_fail_1_leaf_cover_gap :
    coversRange 4059 4489 [
      { lo := 4059, hi := 4064 },
      { lo := 4065, hi := 4071 },
      { lo := 4071, hi := 4084 },
      { lo := 4084, hi := 4109 },
      { lo := 4109, hi := 4159 },
      { lo := 4159, hi := 4259 },
      { lo := 4259, hi := 4489 }
    ] = true := by
  decide

-- Control 2: Perturbed PD normalization w_0 + 2 sum w_n != 10^10
theorem planted_fail_2_broken_w_normalization :
    checkLeafCert {
      iv := { lo := 4059, hi := 4064 }, u0Scaled := -2594656, u1Num := 9, u1Den := 20,
      wScaled := [101, 77, 3084455974, 1381992438, 438199310, 73, 72,
                 43094759, 28206300, 73, 72, 8730398, 6337358, 73,
                 72, 2949734, 2267705, 74, 72, 1480589, 1609317,
                 632538, 71, 262, 42539],
      qScaled := [47, -32, 207219827, 106563289, -8191771, -2, -1,
                 1095054, -76601, 1, -2, 84268, 98012, 1,
                 -4, 29501, 65627, 1, -5, 27179, 55020,
                 16072, -7, 7, 1352]
    } = true := by
  decide

-- Control 3: Zero mode in PD kernel (w_1 = 0, violates strict positivity)
theorem planted_fail_3_zero_pd_mode :
    checkLeafCert {
      iv := { lo := 4059, hi := 4064 }, u0Scaled := -2594656, u1Num := 9, u1Den := 20,
      wScaled := [254, 0, 3084455974, 1381992438, 438199310, 73, 72,
                 43094759, 28206300, 73, 72, 8730398, 6337358, 73,
                 72, 2949734, 2267705, 74, 72, 1480589, 1609317,
                 632538, 71, 262, 42539],
      qScaled := [47, -32, 207219827, 106563289, -8191771, -2, -1,
                 1095054, -76601, 1, -2, 84268, 98012, 1,
                 -4, 29501, 65627, 1, -5, 27179, 55020,
                 16072, -7, 7, 1352]
    } = true := by
  decide

-- Control 4: False claim that 41076749/10^8 < D_0_lb (above BS2020)
theorem planted_fail_4_false_bs2020_beat :
    41076749 * bs2020D0LbDen < bs2020D0LbNum * 100000000 := by
  decide

-- Control 5: Violated concentration geometry (S = 90 <= 3 * r1 + rho = 94)
theorem planted_fail_5_violated_concentration_geometry :
    checkConcGeom 40 3 10 26 14 90 16 = true := by
  decide

-- Control 6: Short leaf-cover endpoint (stops at 4488 instead of 4489)
theorem planted_fail_6_short_leaf_cover_endpoint :
    coversRange 4059 4489 [
      { lo := 4059, hi := 4064 },
      { lo := 4064, hi := 4071 },
      { lo := 4071, hi := 4084 },
      { lo := 4084, hi := 4109 },
      { lo := 4109, hi := 4159 },
      { lo := 4159, hi := 4259 },
      { lo := 4259, hi := 4488 }
    ] = true := by
  decide

-- Control 7: False margin overclaim (D_0_lb - U > 239 / 10^9; actual is ~238.189 / 10^9)
theorem planted_fail_7_false_margin_overclaim :
    239 * (c1cUpperDen * bs2020D0LbDen) <
      1000000000 * (bs2020D0LbNum * c1cUpperDen - c1cUpperNum * bs2020D0LbDen) := by
  decide
