import FndsaSpec
import FndsaChecker
import Certs512
import Certs1024

theorem all_fndsa_certs_verified :
    (∀ ur ui vr vi wr wi W : Int,
      wr * wr + wi * wi = W * W →
      let pr := wr * vr - wi * vi
      let pi := wr * vi + wi * vr
      (W * ur + pr) * (W * ur + pr) + (W * ui + pi) * (W * ui + pi) +
      (W * ur - pr) * (W * ur - pr) + (W * ui - pi) * (W * ui - pi)
      = 2 * (W * W) * ((ur * ur + ui * ui) + (vr * vr + vi * vi))) ∧
    (∀ dMin dMax D1 D2 : Nat,
      dMin ≤ D1 → D1 ≤ dMax → dMin ≤ D2 → D2 ≤ dMax →
      (if D1 ≥ D2 then D1 - D2 else D2 - D1) * (dMax + dMin) ≤ (dMax - dMin) * (D1 + D2)) ∧
    (∀ rho S : Nat, rho < S → S * S + rho * rho < 2 * (S * S)) ∧
    (∀ lam alpha M_dalpha budget S : Nat,
      lam * S + (alpha - 1) * M_dalpha ≤ alpha * budget * S →
      lam * S + (alpha - 1) * M_dalpha ≤ alpha * (budget * S)) ∧
    (FndsaChecker.checkSchemeParams Certs512.fndsa512 = true) ∧
    Certs512.AllCerts ∧
    Certs1024.AllCerts :=
  ⟨FndsaSpec.butterfly_parseval_identity,
   FndsaSpec.schur_split_contraction,
   FndsaSpec.ldl_contraction_lt_two,
   FndsaSpec.renyi_budget_decomposition,
   Certs512.all_ok.1,
   Certs512.all_ok,
   Certs1024.all_ok⟩

#print axioms FndsaSpec.butterfly_parseval_identity
#print axioms FndsaSpec.schur_split_contraction
#print axioms FndsaSpec.discrete_single_ulp_budget_exceeded
#print axioms Certs512.params_ok
#print axioms Certs512.b64_lt_1_bit
#print axioms Certs512.b58_lt_1_bit
#print axioms Certs512.b57_fails_1_bit
#print axioms Certs512.b32_single_ulp_fails_lam
#print axioms Certs512.b32_single_ulp_discrete_chain
#print axioms Certs1024.params_ok
#print axioms Certs1024.b64_lt_1_bit
#print axioms Certs1024.b60_lt_1_bit
#print axioms Certs1024.b59_fails_1_bit
#print axioms Certs1024.b32_single_ulp_fails_lam
#print axioms Certs1024.b32_single_ulp_discrete_chain
#print axioms all_fndsa_certs_verified
