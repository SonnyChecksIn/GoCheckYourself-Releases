import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control 2: falsely claims dropped remainder of length <= 6 gives witness at q=44, d=220
theorem planted_false_q44_d220_len6 :
    checkSplitWitnessT GT_q44_d220 [] [[(0, 0)]] [] (rem_q44_d220.take 6) xi_q44_d220 = true := by decide
