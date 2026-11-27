import ENSCount3

-- Planted Lean Negative Control 2 (must fail compilation via `decide`):
-- False degree-3 loose-triangle Euler characteristic at n = 28, c = 3, T_3 = 826:
-- true chi_3 is 855 (so 6 * chi_3 = 6 * 855), whereas claiming chi_3 = 856 is false.
theorem planted_fail_euler_triangle :
    (((3 - 1) * (3 - 1) * (3 - 1)) * (28 * 28 * 28 : Int) +
      (-27 * (3 * 3 * 3) + 54 * (3 * 3) - 33 * 3 + 6) * (28 * 28) +
      (216 * (3 * 3 * 3) - 297 * (3 * 3) + 116 * 3 - 11) * 28 + 6) - 6 * 826 = 6 * 856 := by
  decide
