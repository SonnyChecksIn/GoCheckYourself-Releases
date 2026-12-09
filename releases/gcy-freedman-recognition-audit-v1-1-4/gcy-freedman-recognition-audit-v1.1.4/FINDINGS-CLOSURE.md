# Findings Closure Ledger (`gcy-freedman-recognition-audit-v1.1.4`)

- **Version:** `v1.1.4` (`v1.1.4: verification hardening; findings ledger added; results unchanged.`)
- **Ledger Count (computed in code):** `10` `FIXED` findings.

| Finding | Area | Resolution, `file:line`, & Verification Control | Status |
|---|---|---|---|
| `FR-R8-01` | Release State & Draft Stamp Guards | Enforced `release_state: "PUBLISHED"` with no `DRAFT` / `DO NOT PUBLISH` stamps across TeX and PDF (`scripts/verify_receipts.py:1041`, `nc_draft_stamp_tex`, `nc_draft_stamp_pdf`). | `FIXED` |
| `FR-R8-04` | Homeomorphism vs Diffeomorphism Scope Boundary | Verified `GcySmoothTopPoincareFour` binds `Homeomorph` (`M \simeq_t S^4`), not diffeomorphism, tested by `nc_diffeo_free_prose_append` (`scripts/verify_receipts.py:1070`). | `FIXED` |
| `ISP-R8-01` | Literal-Only Allowlist Guard | Rejected regex-based allowlist bypasses via `gcy-claims-v2.2` literal-only checking (`scripts/verify_receipts.py:1100`, `nc_regex_allowlist_bypass`). | `FIXED` |
| `ISP-R8-03` | Approved Text Digests & External Trust Root | Sealed prose documents and `docs/*.md` under `approved_text_digests` (`scripts/verify_receipts.py:1118`, `nc_docs_prose_tamper`, `nc_unlisted_prose_file`) with external SHA-256 trust root documented in `README.md:45`. | `FIXED` |
| `F01` | Release Date Cross-File Parity | Verified `2026-12-09` / `9 December 2026` / `9 Dec 2026` consistency across `CITATION.cff`, `freedman-1982-audit-public.tex`, and `README.md` (`scripts/verify_receipts.py:1183`, `nc_f01_date_mismatch`). | `FIXED` |
| `C1-02` | Zero Bytecode & Unlisted Cache Rejection | Rejected `__pycache__`, `.pyc`, and `.pyo` entries in Stage 0 and `check_manifest_integrity` (`scripts/verify_receipts.py:472`, `nc_pycache_pyc`). | `FIXED` |
| `C3-03` | Negative-Control Diagnostic Validation | Verified fail-closed negative-control log parsing rejects extra diagnostic errors (`scripts/verify_receipts.py:1169`, `nc_confounded_neg_ctrl_log`). | `FIXED` |
| `FR-R18-01` | Pre-Import Stage 0 & Shadow Module Hardening | Added pre-import Stage 0 inventory checking canonical LF `SHA256SUMS.txt`, strict `os.walk(..., followlinks=False)` symlink/hardlink/non-regular guards, hardcoded `PINNED_FILE_SHA256` & `REQUIRED_FILES`, `INTERPRETER:` preamble, `--stage0-only`, zero `sys.path` mutation, and `spec_from_file_location` loading for `scripts/gcy_claims.py` (`scripts/verify_receipts.py:69`). | `FIXED` |
| `FR-R18-02` | Findings Closure Ledger & Computed Counts | Added `FINDINGS-CLOSURE.md` (this ledger) pinned in `PINNED_FILE_SHA256`, `REQUIRED_FILES`, `SHA256SUMS.txt`, `claims.json`, and `check_closure_ledger` (`scripts/verify_receipts.py:98`), with count computed from ledger rows and `gcy_meta_lint.py --version v1.1.4` exit `0`. | `FIXED` |
| `B13-R13` | `-B -O -I -S` Startup & Env Verification | Verification hardening (`python3 -B -O -I -S scripts/verify_receipts.py`, pre-import `_trusted_start()` exiting `3` on missing `-I`/`-S`, exiting `1` on preset `GCY_TRUSTED_START=1`, `-I -S -B` re-exec scrubbing `PYTHON*`, `ctrl_r2_b13r13_pythonpath` and `ctrl_r2_b13r13_entry_flags_guard` in `scripts/verify_receipts.py:1566`, and `README.md:45` Threat Model). | `FIXED` |
