# Reviewer Sign-Off Allowlist — gcy-resolution-statement-read-v1.0.9-rc

This file documents reviewer-signed entries in `claims.json` (`non_claim_allowlist` and `allowed_free_prose`) for `gcy-resolution-statement-read-v1.0.9-rc` under `gcy-claims-v2.5` and `gcy_receipts.py` `v1.2`.

## Signed-Off Quantifier & Key Repeat Entries

1. **File:** `REPORT.md`
   - **Match:** ``across all `38,409` `.lean` files``
   - **Reason:** Repeats already-bound total Lean file count
2. **File:** `REPORT.md`
   - **Match:** ``across all `x : X` ``
   - **Reason:** Formal for-all quantifier binder on residue-field F-finiteness hypothesis in `PrincipalizationTheorem` (`Statements.lean:121-132`)
3. **File:** `REPORT.md`
   - **Match:** ``all `20` trust-hole vectors``
   - **Reason:** Repeats already-bound zero trust-hole vector count (20)
4. **File:** `README.md`
   - **Match:** `one maximal ideal`
   - **Reason:** Statement-level description of SemistableReduction quantifier
