import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control 3: falsely claims cutoff = 10 (i.e. l1 >= 11) at q=51, d=51
theorem planted_false_q51_d51_cutoff10 :
    checkSpTree 25 H_q51_d51 xi_q51_d51 10 tree_q51_d51 = true := by decide
