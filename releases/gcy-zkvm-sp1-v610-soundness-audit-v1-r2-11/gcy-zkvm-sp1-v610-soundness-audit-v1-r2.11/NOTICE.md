# License and Attribution Notice (`gcy-zkvm-sp1-v610-soundness-audit-v1-r2.11`)

## 1. Release Bundle License (Go Check Yourself)

The independent audit report, LaTeX source and compiled PDF (`paper/gcy-zkvm-sp1-v610-soundness-audit-v1-r2.11.*`), verification scripts (`verify.py`, `scripts/gcy_claims.py`, `scripts/gcy_receipts.py`), claim manifest (`claims.json`), citation metadata (`CITATION.cff`), allowlist sign-off (`REVIEW-ALLOWLIST.md`), SMT specification/harness scripts (`scripts/*.py`), and captured solver/evaluator JSON receipts (`data/*.json`) authored by **Sonny** (`Go Check Yourself`, `https://gocheckyourself.org`) are released under the **Creative Commons Attribution 4.0 International (CC BY 4.0)** license (`https://creativecommons.org/licenses/by/4.0/`).

## 2. Upstream Subject & Credits (Succinct Labs SP1 `v6.10.0`)

This audit inspects and models algebraic/lookup constraints from:
- **Project:** Succinct SP1 (`sp1-core-machine`, workspace version `6.10.0`)
- **Repository:** `https://github.com/succinctlabs/sp1`
- **Pinned Commit:** `92ce7cfae507be0ce6e54a84fc2f7e2b64c1021e`
- **KoalaBear Field:** `SP1Field` (`p = 2130706433 = 2^31 - 2^24 + 1`) from `crates/primitives/src/lib.rs:28` and `slop/crates/koala-bear/src/lib.rs:2` (Succinct `slop` / Plonky3 `p3-koala-bear` lineage present in `sp1` commit `92ce7cfae507`).
- **Upstream License & Copyright:** Dual-licensed under the **MIT License** (Copyright (c) 2023 **Succinct Labs**) and **Apache License**, Version 2.0. Upstream Rust source files are not redistributed inside this deposit; see `data/constraint_correspondence_ledger.json` for the commit-pinned reproducible correspondence procedure.

## 3. Solver & Tooling Credits

- **Z3 Theorem Prover (`4.8.12`):** Microsoft Research (`https://github.com/Z3Prover/z3`, MIT License), used for `QF_LIA` and `QF_BV` SMT checks (`scripts/smt_scan.py`, `scripts/divrem_scan.py`, `scripts/mem_chips_scan.py`, `scripts/ops_field_scan.py`, `scripts/verify_poly_controls.py`).
