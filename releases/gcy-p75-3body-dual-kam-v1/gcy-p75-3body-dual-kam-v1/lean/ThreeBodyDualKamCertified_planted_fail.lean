/-
  ThreeBodyDualKamCertified_planted_fail.lean
  10 Planted Negative Controls for ThreeBodyDualKamCertified (gcy-p75-3body-dual-kam-v1).
  EVERY control MUST fail to typecheck under `decide` (rc != 0, 10/10 refuted).
-/

import ThreeBodyDualKamCertified

namespace ThreeBodyDualKamPlantedFail

open ThreeBodyDualKamCertified

-- PF01: False claim that butterfly-IV (1 - c1) lower bound is negative
theorem pf01_bf4_negative_gap :
    qLt bf4_omc1_iv.lo qZero := by
  decide

-- PF02: False claim that butterfly-IV Morse sum equals 120 instead of 121
theorem pf02_bf4_wrong_morse_sum :
    (60 : Nat) + 61 = 120 := by
  decide

-- PF03: False claim that figure-eight twist determinant has positive sign
theorem pf03_fig8_positive_twist :
    checkTripleOverlapPos iv_figure_eight_whit iv_figure_eight_chk2 iv_figure_eight_darb = true := by
  decide

-- PF04: False claim that butterfly-III twist determinant has negative sign
theorem pf04_butterfly3_negative_twist :
    checkTripleOverlapNeg iv_butterfly_III_whit iv_butterfly_III_chk2 iv_butterfly_III_darb = true := by
  decide

-- PF05: False claim that bumblebee twist determinant has negative sign
theorem pf05_bumblebee_negative_twist :
    checkTripleOverlapNeg iv_bumblebee_whit iv_bumblebee_chk2 iv_bumblebee_darb = true := by
  decide

-- PF06: Planted disjoint dual intervals falsely claimed to have positive triple overlap
theorem pf06_disjoint_intervals_overlap :
    checkTripleOverlapPos
      { lo := Q.mk 1 1, hi := Q.mk 2 1 }
      { lo := Q.mk 3 1, hi := Q.mk 4 1 }
      { lo := Q.mk 1 1, hi := Q.mk 4 1 } = true := by
  decide

-- PF07: Planted zero-straddling interval falsely claimed strictly positive
theorem pf07_zero_straddling_interval :
    checkTripleOverlapPos
      { lo := Q.mk (-1) 1, hi := Q.mk 2 1 }
      { lo := Q.mk (-1) 2, hi := Q.mk 3 2 }
      { lo := Q.mk (-1) 4, hi := Q.mk 1 1 } = true := by
  decide

-- PF08: False order-4 lattice count (38 instead of 40)
theorem pf08_wrong_order4_count :
    countOrder4Lattice = 38 := by
  decide

-- PF09: False homological divisor split (120, 6, 114 instead of 120, 8, 112)
theorem pf09_wrong_divisor_split :
    countHomologicalDivisors = (120, 6, 114) := by
  decide

-- PF10: Planted non-inverse degree-3 jet claiming wrong cubic term cancels to 0
theorem pf10_wrong_jet3_cubic_inverse :
    (comp3 (Jet3.mk (1 : Int) (-2) 5) (Jet3.mk (1 : Int) 2 1)).c3 = 0 := by
  decide

end ThreeBodyDualKamPlantedFail
