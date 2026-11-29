import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control 5: falsely claims single generator (0, 1) equals 2*xi at q=68, d=68
theorem planted_false_q68_two_xi_tampered :
    checkSplitTwoXi G_q68_d68 [] [[(0, 1)]] [] xi_q68_d68 = true := by decide
