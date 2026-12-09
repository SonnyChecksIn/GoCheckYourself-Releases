/-
Machine-checked certificate theorems for NIST FIPS 206 FN-DSA-1024 (n = 1024, d = 10, lam = 256).
Zero Mathlib, kernel-only decidable checks.
-/

import FndsaSpec
import FndsaChecker

namespace Certs1024

open FndsaChecker

def fndsa1024 : SchemeParams :=
  { n := 1024
  , d := 10
  , lam := 256
  , tau := 24
  , sminLo := 102860365318502994933977183112
  , sminHi := 102860365318502994933977183121
  , beta2Floor := 70265242 }

theorem params_ok : checkSchemeParams fndsa1024 = true := by decide

theorem b64_lt_1_bit : checkRenyiLossUpper fndsa1024 64 10291 1 1 = true := by decide

theorem b64_lt_006_bits : checkRenyiLossUpper fndsa1024 64 10291 3 50 = true := by decide

theorem b60_lt_1_bit : checkRenyiLossUpper fndsa1024 60 643 1 1 = true := by decide

theorem b59_lt_2_bits : checkRenyiLossUpper fndsa1024 59 321 2 1 = true := by decide

theorem b59_fails_1_bit : checkUniversalLossAtLeast fndsa1024 59 1 1 = true := by decide

theorem b58_fails_2_bits : checkUniversalLossAtLeast fndsa1024 58 2 1 = true := by decide

theorem b53_fails_1_bit : checkUniversalLossAtLeast fndsa1024 53 1 1 = true := by decide

theorem b53_fails_80_bits : checkUniversalLossAtLeast fndsa1024 53 80 1 = true := by decide

theorem b48_fails_lam : checkUniversalLossAtLeast fndsa1024 48 256 1 = true := by decide

theorem b32_fails_lam : checkUniversalLossAtLeast fndsa1024 32 256 1 = true := by decide

theorem b32_single_ulp_fails_lam : checkSingleUlpExceedsLam fndsa1024 32 = true := by decide

theorem b32_single_ulp_discrete_chain :
    let (_, ln2Hi) := ln2Bounds
    let (invSig2LoS, thetaF2HiS) := singleUlpRateBounds fndsa1024
    let eb := 2 ^ (96 - 32)
    let M := 2 * fndsa1024.n * Qs
    fndsa1024.lam * S * S * ln2Hi + M * eb * eb * thetaF2HiS < M * eb * eb * invSig2LoS := by
  refine FndsaSpec.discrete_single_ulp_budget_exceeded _ _ _ _ _ S _ ?_ ?_
  · decide
  · decide

theorem ldl_contraction_ok :
    let sigmaMaxS := ceildiv (18205 * S) 10000
    let rho := ceildiv ((sigmaMaxS * sigmaMaxS - fndsa1024.sminLo * fndsa1024.sminLo) * S)
                       (sigmaMaxS * sigmaMaxS + fndsa1024.sminLo * fndsa1024.sminLo)
    S * S + rho * rho < 2 * (S * S) := by
  refine FndsaSpec.ldl_contraction_lt_two _ S ?_
  decide

def AllCerts : Prop :=
    (checkSchemeParams fndsa1024 = true) ∧
    (checkRenyiLossUpper fndsa1024 64 10291 1 1 = true) ∧
    (checkRenyiLossUpper fndsa1024 64 10291 3 50 = true) ∧
    (checkRenyiLossUpper fndsa1024 60 643 1 1 = true) ∧
    (checkRenyiLossUpper fndsa1024 59 321 2 1 = true) ∧
    (checkUniversalLossAtLeast fndsa1024 59 1 1 = true) ∧
    (checkUniversalLossAtLeast fndsa1024 58 2 1 = true) ∧
    (checkUniversalLossAtLeast fndsa1024 53 1 1 = true) ∧
    (checkUniversalLossAtLeast fndsa1024 53 80 1 = true) ∧
    (checkUniversalLossAtLeast fndsa1024 48 256 1 = true) ∧
    (checkUniversalLossAtLeast fndsa1024 32 256 1 = true) ∧
    (checkSingleUlpExceedsLam fndsa1024 32 = true) ∧
    (let (_, ln2Hi) := ln2Bounds
     let (invSig2LoS, thetaF2HiS) := singleUlpRateBounds fndsa1024
     let eb := 2 ^ (96 - 32)
     let M := 2 * fndsa1024.n * Qs
     fndsa1024.lam * S * S * ln2Hi + M * eb * eb * thetaF2HiS < M * eb * eb * invSig2LoS) ∧
    (let sigmaMaxS := ceildiv (18205 * S) 10000
     let rho := ceildiv ((sigmaMaxS * sigmaMaxS - fndsa1024.sminLo * fndsa1024.sminLo) * S)
                        (sigmaMaxS * sigmaMaxS + fndsa1024.sminLo * fndsa1024.sminLo)
     S * S + rho * rho < 2 * (S * S))

theorem all_ok : AllCerts :=
  ⟨params_ok, b64_lt_1_bit, b64_lt_006_bits, b60_lt_1_bit, b59_lt_2_bits,
   b59_fails_1_bit, b58_fails_2_bits, b53_fails_1_bit, b53_fails_80_bits,
   b48_fails_lam, b32_fails_lam, b32_single_ulp_fails_lam,
   b32_single_ulp_discrete_chain, ldl_contraction_ok⟩

end Certs1024
