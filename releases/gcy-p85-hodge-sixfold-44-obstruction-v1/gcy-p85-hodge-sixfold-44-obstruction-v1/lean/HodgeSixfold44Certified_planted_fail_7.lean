import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control 7: falsely claims perturbed xi_44 (+1 on coord 0) lies in B_44/D_44
theorem planted_false_perturbed_xi44_in_B :
    checkInBHalfSp 44 [1, 3, 5, 7, 9, 13, 15, 17, 19, 21] ((0, 2) :: xi_q44_d44.tail) = true := by decide
