import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control 10: falsely claims length-1 unit vector [(0, 1)] is in span_Z(H_q44_d44)
theorem planted_false_unit_vec_in_L44 :
    checkSparseGensChunk H_q44_d44 [[(0, 0)]] [[(0, 1)]] = true := by decide
