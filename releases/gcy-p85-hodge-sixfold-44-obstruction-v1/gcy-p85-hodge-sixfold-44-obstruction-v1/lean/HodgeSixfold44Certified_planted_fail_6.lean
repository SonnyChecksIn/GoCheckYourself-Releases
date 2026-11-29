import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control 6: falsely claims D = 0 Farkas leaf passes checkSpTree at q=44, d=88
theorem planted_false_farkas_D0 :
    checkSpTree 43 H_q44_d88 xi_q44_d88 6 (SpFarkasTree.leaf 0 [] [] []) = true := by decide
