import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control 9: falsely claims base chi3+parity bound holds at q=51, d=102 (fails because s_{2,i} drops opt from 10 to 7)
theorem planted_false_q51_d102_chi3par :
    checkBaseChi3Par 50 xi_q51_d102 G_q51_d102 = true := by decide
