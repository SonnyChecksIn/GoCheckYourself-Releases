/-
  VerifyAll.lean
  Master verification module for the Kang-free Y_m^8 (e = 220) <-> Z'' bridge.
-/

import HodgeChecker
import CertsE220
import BridgeProofs

open HodgeCheck
open CertsE220
open BridgeProofs

theorem ym8_e220_nokang_bridge_verified :
    (∀ (m : Nat), m ≥ 2 → (m % 220 = 30 ∨ m % 220 = 130 ∨ m % 220 = 150 ∨ m % 220 = 190) →
      (220 * m) ∣ ((m - 1) ^ 10 - 1)) ∧
    (∀ (m : Nat), m ≥ 2 → m % 2 = 1 → ((m - 1) ^ 10 - 1) % 2 = 1) ∧
    (∀ (c2 c1 c0 u y t : Int), y * y = u * c0 →
      let d := t * t - u * c2
      let n4 := u * c1 - 2 * y * t
      let nq := -y * (t * t) + u * c1 * t - u * c2 * y
      nq * nq = u * (c2 * (n4 * n4) + c1 * (n4 * d) + c0 * (d * d))) ∧
    (verifyCertFourfold cert_n8_e220_m30 = true ∧ cert_n8_e220_m30.rem = [38, 58, 78, 158, 218] ∧
     verifyCertFourfold cert_n8_e220_m130 = true ∧ cert_n8_e220_m130.rem = [38, 58, 78, 158, 218] ∧
     verifyCertFourfold cert_n8_e220_m150 = true ∧ cert_n8_e220_m150.rem = [38, 58, 78, 158, 218] ∧
     verifyCertFourfold cert_n8_e220_m190 = true ∧ cert_n8_e220_m190.rem = [38, 58, 78, 158, 218]) ∧
    (matMulInt y2Hessian2M y2HalfAdjB = negTwoId10) ∧
    (sortNat (rem5E220 ++ [110]) = rem6E220 ∧
     checkHodge rem6E220 220 = true ∧
     sortNat (scaleTuple 110 109 red110FromE220) = orbW110b ∧
     sortNat (scaleTuple 220 219 rem6E220) = twoW110b ∧
     checkHodge [1, 110, 111, 218] 220 = true ∧
     sortNat (orbW110m220 ++ [2, 110]) = sortNat (twoW110b ++ [1, 111])) ∧
    checkMordW110bS5Descent = true ∧
    checkPhi220Obstruction = true := by
  refine ⟨s220_divides_klein_num, odd_m_klein_num_odd, conic_bundle_parametrization_identity,
    all_e220_ok, cert_Y2_8_smooth_quadric, ?_, cert_Zpp_descent_and_conic_bundle.2.2.2.2.2.2.2.2,
    cert_w110_d220_f2_parity_obstruction⟩
  have h := cert_e220_orbit_and_lefschetz_bridge
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

#print axioms ym8_e220_nokang_bridge_verified
#print axioms s220_divides_klein_num
#print axioms odd_m_klein_num_odd
#print axioms conic_bundle_parametrization_identity
#print axioms all_e220_ok
#print axioms cert_Y2_8_smooth_quadric
#print axioms cert_e220_orbit_and_lefschetz_bridge
#print axioms cert_Zpp_descent_and_conic_bundle
#print axioms cert_w110_d220_f2_parity_obstruction
