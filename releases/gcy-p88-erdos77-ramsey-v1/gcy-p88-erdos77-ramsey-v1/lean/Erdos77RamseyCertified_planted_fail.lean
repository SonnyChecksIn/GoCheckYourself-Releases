/-
  Erdos77RamseyCertified_planted_fail.lean
  Planted negative controls for Lean 4.34.1 B3+ anti-spoofing audit of Track E77-SMOOTH-PUSH.
  Every `CONTROL_i` block below contains a deliberately FALSE mathematical claim
  that MUST be individually rejected by Lean 4.34.1 (`lean -DwarningAsError=true`).
  Tested one-by-one inside isolated temporary files by the B3+ audit runner.
-/

import Erdos77RamseyCertified
open Erdos77RamseyCertified

-- CONTROL_1: Non-concave quadratic F(x) = x^2 on [0, 2] with c0 = -2 gives phi(0)=phi(2)=0 and interior dip phi(1)=-1, violating endpoint min
theorem control1_nonconcave_endpoint_min_false :
    (2 : Int) * (1 + (-2) * 1) ≥ 2 * (if (0 + (-2) * 0 : Int) ≤ 4 + (-2) * 2 then 0 + (-2) * 0 else 4 + (-2) * 2) := by
  decide

-- CONTROL_2: Convex tangent lower bound missing |D| * max(m, S-m) penalty (S=100, m=50, mu=0, Gm=10, D=1, Gmu=0: 0 >= 10 is FALSE!)
theorem control2_tangent_lb_missing_width :
    (0 : Int) ≥ (10 : Int) + 1 * (0 - 50) + 50 := by
  decide

-- CONTROL_3: Right-endpoint witness m = S ignoring positive derivative D = 1 > 0 (mu=0, S=100, GS=10, Gmu=-90: -90 >= 10 is FALSE!)
theorem control3_endpoint_witness_ignores_pos_slope :
    (-90 : Int) ≥ (10 : Int) - (0 : Int) * 100 := by
  decide

-- CONTROL_4: One-sided region disjunction (a >= 0 \/ b >= 0) falsely claimed to imply two-sided (a >= 0 /\ b >= 0) at (1, -1)
theorem control4_onesided_disjunction_insufficient :
    ((1 : Int) ≥ 0 ∧ (-1 : Int) ≥ 0) := by
  decide

-- CONTROL_5: Bare Erdős-Szekeres (x + y <= S) without positivity guard falsely claimed to imply y > 0 at (500, -500)
theorem control5_es_without_positivity_guard :
    (500 : Int) + (-500) ≤ 1000 ∧ (0 : Int) < (-500) := by
  decide

-- CONTROL_6: Hostile spoof_tail denominator 1 - l0*E1 > 0 falsely claimed at l0=5/100, E1=2014/100
theorem control6_spoof_tail_denominator_sign_flip :
    (10000 : Int) - 5 * 2014 > 0 := by
  decide

-- CONTROL_7: Analytic (0, l0] tail concavity break when p[1] receives +6000 spike
theorem control7_tail_concavity_with_pos_spike :
    (-10000 : Int) * scale10 * 100000000 +
      (2 * (s5_p2 + 6000 * scale10) - (s5_c1 + 4 * s5_c2 + 16 * s5_c3 + 64 * s5_c4 + 256 * s5_c5 + 1024 * s5_c6 + 4096 * s5_c7)) * 100000000 +
      (6 * absInt s5_p3 * 100000000 + 12 * absInt s5_p4 * 10000 + 20 * absInt s5_p5 +
       (absInt s5_c1 + 8 * absInt s5_c2 + 64 * absInt s5_c3 + 512 * absInt s5_c4 +
        4096 * absInt s5_c5 + 32768 * absInt s5_c6 + 262144 * absInt s5_c7) * 100000000) / 10000 < 0 := by
  decide

-- CONTROL_8: HorizonMath 3.696 pair (1/4, 9988/10000) falsely claimed inside random-coloring outer bound
theorem control8_horizon3696_false_inside_outer_bound :
    (1 : Int) * (2 * 69315) * 1000 + 12 * 1000000 + 7209 ≥ (33 * 10000000 + 33 * 33 * 5000) / 2 := by
  decide

-- CONTROL_9: GNNW v1 Lemma 14 Claim 1 (x = 1/4 < 1/2) falsely claimed to have non-negative k < l gap
theorem control9_v1_lemma14_claim1_nonneg_gap :
    (5039 : Int) * (1000 - 2 * 250) ≤ 0 := by
  decide

-- CONTROL_10: GNNW v1 Lemma 14 Claim 2 (x = 1 - 10^{-5}) falsely claimed to satisfy random-coloring bound
theorem control10_v1_lemma14_claim2_false_inside_bound :
    (10001 : Int) * 100 + 2291 * 3015 ≥ 195 * 50000 := by
  decide

-- CONTROL_11: Over-tight Stage 5 bound falsely claiming exp(F_stage5(1)) < 3.770
theorem control11_overtight_stage5_below_3770 :
    stage5_expF1_ub12 < 3770000000000 := by
  decide

-- CONTROL_12: Reversed record chain falsely claiming prior Stage 3 beats smooth Stage 5, or gapped mesh cover passes
theorem control12_reversed_record_or_gapped_mesh :
    priorStage3Ub12 ≤ smoothStage5Ub12 ∨ isGapFreeCells 1 100 [(1, 40), (50, 100)] = true := by
  decide
