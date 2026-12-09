# Reviewed Quantifier Allowlist (`gcy-zkvm-sp1-v610-soundness-audit-v1-r2.11`)

Every `non_claim_allowlist` or `allowed_free_prose` entry containing quantifier words (`any`, `every`, `all`, `forcing`, `only`, `no other`) is explicitly reviewed below and pinned by `approved_text_digests`.

| File | Exact `match` | `reason` | Review Status |
|---|---|---|---|
| `README.md` | All SMT results reported below come from `7` pre-recorded historical `Z3 4.8.12` (`QF_LIA` and `QF_BV`) receipt files in `data/*.json` (captured `2026-12-06` UTC; `verify.py` checks their canonical query inventory without re-invoking Z3), whereas `verify.py` freshly re-executes offline the `8` pure-Python reduced-polynomial negative controls and `7/7` `LtChip` Python reference traces | Historical Z3 receipt vs fresh offline pure-Python replay disclosure | Reviewed scope clarification |
| `README.md` | all `7` pre-recorded historical Z3 JSON receipt datasets (including `184` individual DivRem `smt2_sha256` receipts and `28` `data/sat_control_witnesses.json` `smt2_sha256`/non-empty-model records without invoking Z3 or evaluating Z3 `SAT` assignments offline) | Offline verifier dataset boundary without Z3 | Reviewed offline verifier description |
| `README.md` | Python 3 standard library modules only, contains zero AST `assert` statements | Python stdlib version | Reviewed stdlib scope |
| `REPORT.md` | All SMT results in this report come from `7` pre-recorded historical `Z3 4.8.12` receipt datasets in `data/*.json` (validated offline without re-invoking Z3), paired with `8` reduced-polynomial negative controls and `7/7` `LtChip` reference traces freshly re-executed offline by `verify.py`. | Verdict prefix clarifying pre-recorded historical Z3 receipts vs offline validation | Reviewed scope clarification |
| `REPORT.md` | all `7` pre-recorded JSON receipt datasets (including `184` individual DivRem `smt2_sha256` receipts and `28` `data/sat_control_witnesses.json` `smt2_sha256`/non-empty-model records without invoking Z3 or evaluating Z3 `SAT` assignments offline) | Offline verifier dataset check without invoking Z3 | Reviewed offline verifier description |
| `README.md` | on exit `0` **and** the exact terminal | B13-R12 exact terminal exit criterion | Reviewed operational rule |
