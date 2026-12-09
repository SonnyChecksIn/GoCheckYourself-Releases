import Poseidon2Spec

open Poseidon2Spec

-- Deliberate false claim: BabyBear S-box exponent d = 3 admits a bijection inverse mod p - 1
-- (False: gcd(3, 2013265920) = 3 != 1)
theorem planted_fault_babybear_d3_bijective :
    Nat.gcd 3 (pBabyBear - 1) = 1 := by
  decide
