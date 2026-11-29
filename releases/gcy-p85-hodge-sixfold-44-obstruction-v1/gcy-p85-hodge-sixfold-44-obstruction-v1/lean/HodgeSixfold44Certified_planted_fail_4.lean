import HodgeSixfold44Certified
open HodgeSixfold44Certified

-- Planted Fail Control 4: falsely claims q=52, d=52 passes chi4 mod 16 check (true chi4 mod 16 = 14 or 2, not 8)
theorem planted_false_q52_chi4_mod16 :
    checkBaseChi4Mod16 25 xi_q52_d52 G_q52_d52 = true := by decide
