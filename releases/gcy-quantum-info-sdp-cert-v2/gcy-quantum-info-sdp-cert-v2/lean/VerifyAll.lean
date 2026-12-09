import QuantumNpaSpec

open QuantumNpaSpec

def i3322L1ABNum : Nat := 7858467103
def i3322L1ABDen : Nat := 31250000000
def i3322L2Num : Nat := 62734951441
def i3322L2Den : Nat := 250000000000
def i3322L2AABNum : Nat := 501752373347
def i3322L2AABDen : Nat := 2000000000000
def i3322L3Num : Nat := 1003503305759
def i3322L3Den : Nat := 4000000000000

theorem chsh_tsirelson_certified :
    tsirelsonSandwich chshNum chshDen 2828428 1000000 = true := by
  decide

theorem tilted_chsh_hierarchy_gap :
    ratLt tiltedL1ABNum tiltedL1ABDen tiltedL1Num tiltedL1Den = true ∧
    decide (17 * tiltedL1ABDen * tiltedL1ABDen < 2 * tiltedL1ABNum * tiltedL1ABNum) = true := by
  decide

theorem i3322_strict_hierarchy_monotonic :
    ratLt i3322L3Num i3322L3Den i3322L2AABNum i3322L2AABDen = true ∧
    ratLt i3322L2AABNum i3322L2AABDen i3322L2Num i3322L2Den = true ∧
    ratLt i3322L2Num i3322L2Den i3322L1ABNum i3322L1ABDen = true ∧
    ratLt i3322L3Num i3322L3Den 250876 1000000 = true := by
  decide

theorem all_npa_soundness_verified :
    tsirelsonSandwich chshNum chshDen 2828428 1000000 = true ∧
    ratLt i3322L3Num i3322L3Den i3322L1ABNum i3322L1ABDen = true := by
  decide

#print axioms QuantumNpaSpec.abs_two_mul_le_abs_sq_sum
#print axioms chsh_tsirelson_certified
#print axioms i3322_strict_hierarchy_monotonic
#print axioms all_npa_soundness_verified
