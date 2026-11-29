import Erdos36LowerAndWallsCertified

namespace Erdos36LowerAndWallsPlanted

-- Control 1: broken 17-leaf cover with gap between 15 and 16
theorem fail_01_broken_cover_gap :
    Erdos36LowerAndWallsCertified.isGapFreeCover 0 10000 [(0, 15), (16, 10000)] = true := by
  decide

-- Control 2: negative epigraph weight p_0 = -1 reverses weighted upper bound
theorem fail_02_negative_epigraph_weight :
    ((-1 : Int) * (-3) + 2 * 0) ≤ (0 : Int) * ((-1 : Int) + 2) := by
  decide

-- Control 3: invalid cut-polytope triangle signs (1, 1, -1) violate cube inequality
theorem fail_03_wrapped_triangle_wrong_sign :
    (0 : Int) ≤ 1 * 1 + (1 : Int) * 1 * (-1) + (1 : Int) * 1 * (-1) + (-1 : Int) * (-1) * (-1) := by
  decide

-- Control 4: convex counterexample (alpha = -1) fails two-endpoint minimum principle at interior point
theorem fail_04_concave_quadratic_reversed :
    (0 : Int) ≤ 0 - (-1) * (1 * 1) + (-2) * 1 := by
  decide

-- Control 5: non-even vector fails odd-kernel orthogonality
theorem fail_05_non_even_odd_moment :
    ((1 : Int) * 1 + 0 * 0 + (-1 : Int) * (-1)) = 0 := by
  decide

-- Control 6: invalid grid interpolation above grid ceiling
theorem fail_06_odd_partition_wrong_midpoint :
    ((2 - 1 : Int) * 2 + 1 * 2) ≤ (2 : Int) * 1 := by
  decide

-- Control 7: reversed Cauchy-Schwarz variance inequality
theorem fail_07_reversed_cs_variance :
    (4 * 4 : Int) > 2 * (1 * 1 + 3 * 3) := by
  decide

-- Control 8: cubic B-spline outside support u = 3*D fails positivity
theorem fail_08_wrong_bspline_outside_support :
    (0 : Int) ≤ Erdos36LowerAndWallsCertified.bsplineScaled 1 3 := by
  decide

-- Control 9: perturbed mean claim violates Frequency-Escape affine mean preservation
theorem fail_09_wrong_affine_tail_escape_mean :
    ((1 : Int) * Erdos36LowerAndWallsCertified.tailEscapeScaled 2 10 4 3 +
     (1 : Int) * Erdos36LowerAndWallsCertified.tailEscapeScaled 2 10 4 7) = (2 : Int) * 5 := by
  decide

-- Control 10: false claim that M = 16, delta = 0.32 fits below global gap
theorem fail_10_m16_truncation_barrier_false :
    3 * 4096 * (10 ^ 30 : Int) < 4 * 224 * (31415 * 17 * 32) ^ 4 := by
  decide

-- Control 11: negative Bernstein coefficient produces negative polynomial value at (1, 1)
theorem fail_11_negative_bernstein_coeff :
    (0 : Int) ≤ Erdos36LowerAndWallsCertified.bern3 1 1 (-10) 1 1 1 := by
  decide

-- Control 12: corrupted de Casteljau midpoint breaks child Bernstein identity
theorem fail_12_bad_de_casteljau_midpoint :
    Erdos36LowerAndWallsCertified.bern3 8 8 8 10 1 1 =
    Erdos36LowerAndWallsCertified.bern3 1 1 1 1 3 1 := by
  decide

-- Control 13: false claim that 91-atom purely-even ceiling sits below L_cert
theorem fail_13_overtight_91atom_ceiling :
    Erdos36LowerAndWallsCertified.deepEvenNum * (10 ^ 20 : Int) <
    Erdos36LowerAndWallsCertified.sandwichLb20 * Erdos36LowerAndWallsCertified.deepEvenDen := by
  decide

-- Control 14: false claim that DG-1(18,816) crosses external PR #429 N = 75,264
theorem fail_14_false_pr429_cross :
    Erdos36LowerAndWallsCertified.ubDg118816Num * (10 ^ 16 : Int) <
    Erdos36LowerAndWallsCertified.pr429N75264Ub16 * Erdos36LowerAndWallsCertified.ubDg118816Den := by
  decide

-- Control 15: false claim that L_cert does not exceed prior E36-JF2B
theorem fail_15_false_lcert_below_jf2b :
    Erdos36LowerAndWallsCertified.sandwichLb20 ≤ Erdos36LowerAndWallsCertified.e36Jf2bLb20 := by
  decide

end Erdos36LowerAndWallsPlanted
