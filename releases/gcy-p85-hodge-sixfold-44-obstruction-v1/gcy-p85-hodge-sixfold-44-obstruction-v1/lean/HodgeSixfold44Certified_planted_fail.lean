import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control (Primary): falsely claims xi_q44_d44 is trivial (in L_44, remainder [])
theorem planted_false_xi44_trivial :
    checkSplitWitness G_q44_d44 [] [[(0, 0)]] [] [] xi_q44_d44 = true := by decide
