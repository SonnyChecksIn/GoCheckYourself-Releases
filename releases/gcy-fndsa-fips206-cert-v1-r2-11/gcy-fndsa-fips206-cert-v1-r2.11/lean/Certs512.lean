/-
Machine-checked certificate theorems for NIST FIPS 206 FN-DSA-512 (n = 512, d = 9, lam = 128).
Zero Mathlib, kernel-only decidable checks.
-/

import FndsaSpec
import FndsaChecker

namespace Certs512

open FndsaChecker

def fndsa512 : SchemeParams :=
  { n := 512
  , d := 9
  , lam := 128
  , tau := 20
  , sminLo := 101240415805213178930267642509
  , sminHi := 101240415805213178930267642518
  , beta2Floor := 34034726 }

theorem params_ok : checkSchemeParams fndsa512 = true := by decide

theorem b64_lt_1_bit : checkRenyiLossUpper fndsa512 64 16491 1 1 = true := by decide

theorem b64_lt_002_bits : checkRenyiLossUpper fndsa512 64 16491 1 50 = true := by decide

theorem b58_lt_1_bit : checkRenyiLossUpper fndsa512 58 257 1 1 = true := by decide

theorem b57_lt_2_bits : checkRenyiLossUpper fndsa512 57 128 2 1 = true := by decide

theorem b57_fails_1_bit : checkUniversalLossAtLeast fndsa512 57 1 1 = true := by decide

theorem b56_fails_2_bits : checkUniversalLossAtLeast fndsa512 56 2 1 = true := by decide

theorem b53_fails_1_bit : checkUniversalLossAtLeast fndsa512 53 1 1 = true := by decide

theorem b53_fails_20_bits : checkUniversalLossAtLeast fndsa512 53 20 1 = true := by decide

theorem b48_fails_lam : checkUniversalLossAtLeast fndsa512 48 128 1 = true := by decide

theorem b32_fails_lam : checkUniversalLossAtLeast fndsa512 32 128 1 = true := by decide

theorem b32_single_ulp_fails_lam : checkSingleUlpExceedsLam fndsa512 32 = true := by decide

theorem b32_single_ulp_discrete_chain :
    let (_, ln2Hi) := ln2Bounds
    let (invSig2LoS, thetaF2HiS) := singleUlpRateBounds fndsa512
    let eb := 2 ^ (96 - 32)
    let M := 2 * fndsa512.n * Qs
    fndsa512.lam * S * S * ln2Hi + M * eb * eb * thetaF2HiS < M * eb * eb * invSig2LoS := by
  refine FndsaSpec.discrete_single_ulp_budget_exceeded _ _ _ _ _ S _ ?_ ?_
  · decide
  · decide

theorem ldl_contraction_ok :
    let sigmaMaxS := ceildiv (18205 * S) 10000
    let rho := ceildiv ((sigmaMaxS * sigmaMaxS - fndsa512.sminLo * fndsa512.sminLo) * S)
                       (sigmaMaxS * sigmaMaxS + fndsa512.sminLo * fndsa512.sminLo)
    S * S + rho * rho < 2 * (S * S) := by
  refine FndsaSpec.ldl_contraction_lt_two _ S ?_
  decide

def AllCerts : Prop :=
    (checkSchemeParams fndsa512 = true) ∧
    (checkRenyiLossUpper fndsa512 64 16491 1 1 = true) ∧
    (checkRenyiLossUpper fndsa512 64 16491 1 50 = true) ∧
    (checkRenyiLossUpper fndsa512 58 257 1 1 = true) ∧
    (checkRenyiLossUpper fndsa512 57 128 2 1 = true) ∧
    (checkUniversalLossAtLeast fndsa512 57 1 1 = true) ∧
    (checkUniversalLossAtLeast fndsa512 56 2 1 = true) ∧
    (checkUniversalLossAtLeast fndsa512 53 1 1 = true) ∧
    (checkUniversalLossAtLeast fndsa512 53 20 1 = true) ∧
    (checkUniversalLossAtLeast fndsa512 48 128 1 = true) ∧
    (checkUniversalLossAtLeast fndsa512 32 128 1 = true) ∧
    (checkSingleUlpExceedsLam fndsa512 32 = true) ∧
    (let (_, ln2Hi) := ln2Bounds
     let (invSig2LoS, thetaF2HiS) := singleUlpRateBounds fndsa512
     let eb := 2 ^ (96 - 32)
     let M := 2 * fndsa512.n * Qs
     fndsa512.lam * S * S * ln2Hi + M * eb * eb * thetaF2HiS < M * eb * eb * invSig2LoS) ∧
    (let sigmaMaxS := ceildiv (18205 * S) 10000
     let rho := ceildiv ((sigmaMaxS * sigmaMaxS - fndsa512.sminLo * fndsa512.sminLo) * S)
                        (sigmaMaxS * sigmaMaxS + fndsa512.sminLo * fndsa512.sminLo)
     S * S + rho * rho < 2 * (S * S))

theorem all_ok : AllCerts :=
  ⟨params_ok, b64_lt_1_bit, b64_lt_002_bits, b58_lt_1_bit, b57_lt_2_bits,
   b57_fails_1_bit, b56_fails_2_bits, b53_fails_1_bit, b53_fails_20_bits,
   b48_fails_lam, b32_fails_lam, b32_single_ulp_fails_lam,
   b32_single_ulp_discrete_chain, ldl_contraction_ok⟩

end Certs512
