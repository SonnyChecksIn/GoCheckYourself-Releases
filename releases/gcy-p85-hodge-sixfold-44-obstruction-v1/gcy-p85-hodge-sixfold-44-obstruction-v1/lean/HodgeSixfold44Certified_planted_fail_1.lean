import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control 1: falsely claims cutoff = 7 (i.e. l1 >= 8) at q=44, d=44
theorem planted_false_q44_d44_cutoff7 :
    checkSpTree 21 H_q44_d44 xi_q44_d44 7 tree_q44_d44 = true := by decide
