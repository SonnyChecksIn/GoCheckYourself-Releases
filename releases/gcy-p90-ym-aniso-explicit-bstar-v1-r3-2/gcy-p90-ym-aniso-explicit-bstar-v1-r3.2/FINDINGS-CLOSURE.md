# Findings Closure Ledger — gcy-p90-ym-aniso-explicit-bstar-v1-r3.2

- **Bundle:** `gcy-p90-ym-aniso-explicit-bstar-v1-r3.2`
- **Version:** `1.1.12`
- **Schema:** `gcy-claims-v2.5` + `gcy-receipts-v1.2`
- **Closure Timestamp (UTC):** `2026-12-08T23:06:35Z`
- **Scope:** Verification hardening, finding closures across all prior review rounds, semantic pinning, symlink/non-regular filesystem guards, and documentation updates only. Mathematical statements, proofs, and exact rational certificate/supersolution payloads are unchanged from `r2.3` / `r2.4`.

## Round 1 Review Findings (`r2`, 2026-12-07T03:15Z): `P90-01` .. `P90-08`

| Finding ID | Category | Status | Resolution Carried Forward Through `r2.5` |
|---|---|---|---|
| `P90-01` | Mathematical definition | `CLOSED` (`r2`) | Tightened the robust-chain definition in `MANUSCRIPT.md` Section 5 and Corollary 5.3 (`A_1 subseteq T union {p, p'}` with `k = 1` when `p' in A_1`, and `A_i \ {p'} subset T` for `i >= 2`) so the counted class matches the stated class and contains every Shen chain. |
| `P90-02` | Staggered 3D initial constant | `CLOSED` (`r2` / `r2.3`) | Added the explicit staggered analogue of Lemma 5.2 in `MANUSCRIPT.md` Section 7.5 (`e_j(A) <= 3s - 2`, BFS cut splitting, `C_3 = C_{1,stag} + 216 H_s A_4 A_3 ~ 9.010666`) and added independent exact rational re-computation in `scripts/verify_s3b.py` (Stage C4) and `scripts/verify_bundle.py` (Stage 4b + `PB14`). |
| `P90-03` | Prose/row binding | `CLOSED` (`r2` / `r2.4`) | Added canonical `claims.json` + `row_label_parity()` binding every headline/table value to `(model, quantity)`, added swapped-headline controls (`PB11`, `PB12`, `PB21`), and narrowed Section 9 wording to describe exactly what the secondary numeric pool checks. |
| `P90-04` | Reconstruction labeling | `CLOSED` (`r2`) | Labeled higher-dimensional Shen baselines `D_4`–`D_6` explicitly as `CONJECTURED` reconstructions across `README.md`, `CITATION.cff`, `MANUSCRIPT.md` (Section 0, Section 1.1, Section 6, Section 8, Section 10), `figures/fig1-bounds.svg`, and `claims.json` (`P90-SHEN-RECONSTRUCTION`). |
| `P90-05` | `n = 3` cross-check & exact log bound | `CLOSED` (`r2`) | Explicitly documented `data/stage3_cert_n3.json` (`rho = 5191/100`, `b*(3) >= 25/10382`) as the stronger certified `n = 3` bound while explaining retention of `1/416` as the Stage 2 headline (`MANUSCRIPT.md` Section 0 & Section 6, `README.md`, `claims.json`), and noted that `-log(1 - 1/(2*rho))/4 > 1/(8*rho)`. |
| `P90-06` | Geometric sum lower index | `CLOSED` (`r2`) | Updated Section 1.1, Section 6, and Section 7.5 to use `N_0 = max(2, ceil(d/2))` (and `n_0 = max(2, ceil(d/15))` for Theorem 3') for distinct plaquettes `p != p'`, handling coincident `p = p'` separately via `|Cov(W_p, W_p)| <= 2 N^2`. |
| `P90-07` | Upstream citations & Ref. 8 | `CLOSED` (`r2`) | Pinned exact Shen (`arXiv:2611.39042v1`) theorem/lemma/orientation correspondence in `MANUSCRIPT.md` Section 1.3 and replaced vague Reference 8 with exact Balaban (1984) and Federbush (1986) citations. |
| `P90-08` | Nonempty sets & child-slot domain | `CLOSED` (`r2`) | Required nonempty finite plaquette sets in Lemma 2.1 (`MANUSCRIPT.md` Section 2) and restricted non-root type-tree child slots to `T` (or `M` in staggered 3D) in Section 4, matching the verifier code. |

## Round 2 / Batch 11 Review Findings (`r2.3`, 2026-12-07T16:25Z): `P90-R3`

| Finding ID | Category | Status | Resolution Carried Forward Through `r2.5` |
|---|---|---|---|
| `P90-R3-tail` | Global tail sufficiency | `CLOSED` (`r2.3`) | Added explicit proof in `MANUSCRIPT.md` Section 7.5 that `H_s <= 251^3 = 15,813,251` (`H_s ~ 1551.340287`) suffices for every `u >= 81`, verified in exact rationals in `scripts/verify_s3b.py` (Stage C4) and `scripts/verify_bundle.py` (Stage 4b). |
| `P90-R3-quad` | Quadratic log-bound remark | `CLOSED` (`r2.3`) | Added the exact rational quadratic log-bound remark `(q* + (q*)^2/2)/4 = 1/(8*rho) + 1/(32*rho^2)` (`0.02%`–`0.48%` gain across all 7 certificates) in `MANUSCRIPT.md` Section 6, retaining `1/(8*rho)` as headline fractions. |
| `P90-R3-matrix` | Signed matrix vs positive operator | `CLOSED` (`r2.3`) | Clarified in `MANUSCRIPT.md` Section 5 (Lemma 5.1) and Section 7.5 that the translate-count continuation operator is pointwise non-negative on nonempty sets while `-Dl(S)` appears only in row `I = empty` of the expanded monomial matrix. |
| `P90-R3-super` | Supersolution inventory & scope | `CLOSED` (`r2.3`) | Added explicit inventory of all 5 supersolution JSON files (`stage3_super_n3..6.json`, `s3b_super_U3.json`) with dimensions, depth/K, `gamma`, and entry counts in `MANUSCRIPT.md` Section 8 and `README.md`, with all 5 files shipped verbatim in the release zip. |

## Round 3 / Batch 12B Review Findings (`r2.4`, 2026-12-07T21:21Z): `P90-R12-01` .. `P90-R12-07`

| Finding ID | Severity | Status | Resolution in `r2.4` / `r2.5` |
|---|---|---|---|
| `P90-R12-01` | Blocker | `CLOSED` | Replaced vacuous Stage 7 `PB20` snapshot check in `scripts/verify_bundle.py` with a real planted-bytecode manifest fixture (`scripts/__pycache__/planted.pyc` listed in the fixture manifest so only the prohibited-artifact rule rejects it) passed through production `integrity()`, asserting exact `forbidden bytecode/pycache` rejection diagnostic and proving non-vacuity via `gcy_receipts.run_kill_test` (`ON -> reject`, `DISABLED -> accept`). |
| `P90-R12-02` | Should-fix | `CLOSED` | Made Stage 0 fail-closed BEFORE importing bundle modules in both root `verify.py` (verifies `SHA256SUMS.txt`, hardcoded `PINNED_FILE_SHA256`, exact inventory, symlink/non-regular guards, and recursive AST zero-assert before importing `scripts/verify_bundle.py`) and `scripts/verify_bundle.py` (verifies `integrity(ROOT)` and recursive AST zero-assert before importing `gcy_claims`, `gcy_receipts`, `verify_ym_aniso`, `verify_ym_aniso_stage2`, `verify_ym_aniso_stage3`, `verify_s3b`, or `make_figure`). |
| `P90-R12-03` | Minor | `CLOSED` | Replaced `os.listdir(HERE)` top-level scan with recursive `os.walk(ROOT)` AST zero-assert auditing across every `.py` file anywhere in the bundle (`verify.py` and all `scripts/*.py`), in both `verify.py` and `scripts/verify_bundle.py`. |
| `P90-R12-04` | Should-fix | `CLOSED` | Extended `row_label_parity()` in `scripts/verify_bundle.py` with exact labeled `(model, quantity)` bindings across `MANUSCRIPT.md` (Section 0 summary table, Section 6 Theorem 1'/2' table and quadratic percentages, Section 7.1 readings table, Section 8 data table and all 5 supersolution inventory lines), `README.md`, and `CITATION.cff`, backed by swapped-model planted control `PB21` with an R2 non-vacuity kill test. |
| `P90-R12-05` | Minor | `CLOSED` | Updated headline claim statements in `claims.json`, synced generated blocks in `README.md` and `CITATION.cff`, and updated `MANUSCRIPT.md` Section 0 / Section 7.1 headers so every `PROVED` headline explicitly retains its `written proof + COMPUTED certificate + CITED Shen transfer` input boundary. |
| `P90-R12-06` | Research note | `DEFERRED: post-MJOLNIR research queue` | Coupling-dependent decay range (`r = rho * q < 1`, extended open range `t < 1/(4*rho)` with decaying exponent `m(q) = -log(rho*q)/a`) is recorded as deferred under the research freeze; no new mathematical claims or proofs added in `r2.4` or `r2.5`. |
| `P90-R12-07` | Research note | `DEFERRED: post-MJOLNIR research queue` | General rational logarithmic hierarchy (`b_k = (1/4) sum_{j=1}^k (2*rho)^(-j)/j`) is recorded as deferred under the research freeze; no new mathematical claims or proofs added in `r2.4` or `r2.5`. |

## Round 4 / Batch 13 Tools v3 Hardening (`r2.5`, 2026-12-08T01:14Z)

| Item | Status | Resolution in `r2.5` |
|---|---|---|
| `P90-R13-symlink` | `CLOSED` | Hardened every `os.walk` traversal in `verify.py` and `scripts/verify_bundle.py` to inspect BOTH `dns` and `fns` via `os.path.islink()` and `os.lstat()` (`stat.S_ISLNK`, `stat.S_ISDIR`, `stat.S_ISREG`), rejecting symlinked directories, symlinked files, FIFOs, sockets, and device nodes before opening any file or importing any bundle module. |
| `P90-R13-PB25` | `CLOSED` | Added isolated directory-symlink negative control `PB25` in `scripts/verify_bundle.py` Stage 7 creating a temporary copy outside the bundle with a real `os.symlink` directory pointing outside, asserting exact `forbidden symlinked directory` diagnostic and verifying non-vacuity via `gcy_receipts.run_kill_test` (`ON -> reject`, `DISABLED -> accept`). |
| `P90-R13-R5-docs` | `CLOSED` | Expanded `FINDINGS-CLOSURE.md` to map every prior-round P90 finding individually (`P90-01`..`P90-08`, `P90-R3-*`, `P90-R12-01`..`P90-R12-07`, `P90-R13-*`) and added explicit external archive SHA-256 pre-verification instruction to `README.md` and `MANUSCRIPT.md` Section 9. |
| `P90-R13-quick` | `CLOSED` | Enabled optional `python3 -B -O -I verify.py --quick` fast structural/semantic/control gate (Stage 0 byte pins + symlink/non-regular guards + recursive AST + Stage 0b closed JSON schemas + Stage 4b/5/6/7/8, exiting `0` for rapid robustness/coverage gating) while default `python3 -B -O -I verify.py` continues to run the complete supersolution and certificate replay. |

## Verifier Hardening Controls (`B13-R1` .. `B13-R7`)

- **B13-R1 (Strict parsing & exact inventory):** Strict duplicate-rejecting JSON loading (`gcy_receipts.loads_strict_json`), strict `SHA256SUMS.txt` parsing, `gcy_receipts.check_exact_file_inventory` with bytecode rejection, and `os.lstat` / `os.path.islink` symlink and non-regular filesystem object guards across both `dns` and `fns`.
- **B13-R2 (Non-vacuity kill tests):** Production-path `gcy_receipts.run_kill_test` checks for `PB20` (bytecode artifact rejection), `PB21` (swapped `(model, quantity)` rejection), `PB22` (closed JSON schema unknown-key rejection), `PB23` (integer type and non-negative count rejection), `PB24` (strict UTC timestamp validation), and `PB25` (isolated symlinked directory rejection).
- **B13-R3 (Mutation & read-coverage resilience):** Verified against all 12 mutation families in `l3_mutate.py v3` (including `symlink`, normal and resealed modes) with zero surviving mutations and `l3_coverage.py` with `28/28` non-trust-root files `CHECKED`.
- **B13-R4 / R5 (Canonical modules, closure completeness & historical `ZERO_WRITE` label -> endpoint snapshot):** Byte-identical `scripts/gcy_claims.py` (`gcy-claims-v2.5`) and `scripts/gcy_receipts.py` (`gcy-receipts-v1.2`); full prior-round closure ledger; the historical Batch 13 `ZERO_WRITE` label was superseded in `B13-R9.5` (`P90-R14-04`) by the exact endpoint-snapshot statement (Stage 8 in `scripts/verify_bundle.py` verifies that the package tree — paths, directories, and file hashes — is identical before and after the run, and the bundle passes read-only `chmod -R a-w` execution; the endpoint snapshot does not monitor transient writes during the run); zero AST `assert` statements across all `.py` files.
- **B13-R6 (Toolchain & scope metadata):** Exact scope metadata pins (`bundle_id`, `version`, `schema_version`, `release_state`, `publication_authorized`, `external_specialist_review`) and `CITATION.cff` field/duplicate-key verification.
- **B13-R7 (Semantic pinning):** Hardcoded `PINNED_FILE_SHA256` in trust root `verify.py` covering every payload file (except `verify.py` and `SHA256SUMS.txt`), verified fail-closed before any module import, combined with closed JSON schemas (exact key sets at every depth, strict non-negative integer type checks, forbidden trust-hole key/flag rejection, strict ISO-8601 UTC timestamp parsing and pinning, and XML + byte-for-byte SVG verification) inside `scripts/verify_bundle.py`.

## Round 14 Batch 3 Findings & Rule B13-R9 (`P90-R14-01` .. `P90-R14-06`, Closed in `r2.6`)

**Archival Supersession Note:** `gcy-p90-ym-aniso-explicit-bstar-v1-r2.6` (version `1.1.6`) supersedes `gcy-p90-ym-aniso-explicit-bstar-v1-r2.5` (version `1.1.5`, archive SHA-256 `a1e1760fdf3b6d5802c31a078cc08b41389223d692f1a8bc35a4d9f52e1c1540`).

| ID | Status | Closure & Verification |
|---|---|---|
| `P90-R14-01` | `CLOSED` | Documented B13-R9.3 root-alias policy in `README.md` and `MANUSCRIPT.md` §9 ("Authentication is by content pins. The path used to reach the package root, including any symlinked alias of the root or its parent folders, is not authenticated."); `verify.py` and `scripts/verify_bundle.py` derive `ROOT` via `os.path.abspath` (no prior `.resolve()`) and check all interior entries downward with `os.lstat`. |
| `P90-R14-02` | `CLOSED` | Enforced `st_nlink == 1` via `os.lstat` on every regular file (including `verify.py` and `SHA256SUMS.txt`) in both `verify.py` (`_trust_root_preflight`) and `scripts/verify_bundle.py` (`integrity`), verified by R2 kill test `PB26_hardlink` and Tools v4 `fsshape`. |
| `P90-R14-03` | `CLOSED` | Pinned exact directory inventory `PINNED_DIRS = EXPECTED_DIRS = frozenset({"data", "figures", "scripts"})` in `verify.py` and `scripts/verify_bundle.py`, rejecting empty ordinary dirs and `__pycache__` at any depth pre-import, verified by R2 kill tests `PB26_empty_dir` / `PB26_pycache_dir` and Tools v4 `fsshape`. |
| `P90-R14-04` | `CLOSED` | Replaced zero-write wording in `README.md`, `MANUSCRIPT.md` §9, `verify.py`, and `scripts/verify_bundle.py` with exact B13-R9.5 endpoint-snapshot wording; `snapshot(ROOT)` captures both directory paths (`dir:...`) and file hashes before and after the run. |
| `P90-R14-05` | `CLOSED` | `README.md` names solely `python3 -B -O -I verify.py`. All six subordinate inner scripts (`scripts/verify_bundle.py`, `scripts/verify_ym_aniso.py`, `scripts/verify_ym_aniso_stage2.py`, `scripts/verify_ym_aniso_stage3.py`, `scripts/verify_s3b.py`, `scripts/make_figure.py`) refuse direct `__main__` execution with exit code 2, closing the resealed corrupted-license bypass completely. |
| `P90-R14-06` | `CLOSED` | `README.md`, `MANUSCRIPT.md` §9, and `scripts/verify_bundle.py` keep the `--quick` receipt strictly separate from full mathematical replay; historical `r2.5` full-replay record (`62` of `62` checks in `820 s`, SHA-256 `a1e1760fdf3b6d5802c31a078cc08b41389223d692f1a8bc35a4d9f52e1c1540`) and prior `r2.7` full-replay record (`63` of `63` checks in `786 s`, SHA-256 `d7caaaf9e22e3a0a6420810c487d2a1d989de16aea0e88c9d3fbd0b06c427ef2`) are bound by revision and hash (`P90-R15-03`). |
| `B13-R9` | `CLOSED` | Full filesystem-shape, single authenticated entrypoint, root-alias policy, endpoint snapshot wording, and R2 kill tests (`PB26_empty_dir`, `PB26_pycache_dir`, `PB26_hardlink`). |


### Historical Revision `r2.7` (`v1.1.7`) — Docstring & Version Cleanup (2026-12-08T04:12Z)

- Superseded `gcy-p90-ym-aniso-explicit-bstar-v1-r2.6` (`v1.1.6`, archive SHA-256 `be576921e2c815a71e80815a93e988fcea5019391f791f36c38d707130f6f84e`).
- Cleaned remaining docstring wording/version leftovers in `scripts/verify_bundle.py` (`version 1.1.7`, endpoint-snapshot wording replacing historical `Writes nothing` / `ZERO_WRITE` phrasing, removed alternative direct-run usage line per `B13-R9.4`) and `scripts/make_figure.py` (replaced historical direct-run note with `B13-R9.4` library-module note).

## Round 15 Batch 4 Findings & Rule B13-R10 (`P90-R15-01` .. `P90-R15-05`, Closed in `r2.8`)

**Archival Supersession Note:** `gcy-p90-ym-aniso-explicit-bstar-v1-r2.8` (version `1.1.8`) supersedes `gcy-p90-ym-aniso-explicit-bstar-v1-r2.7` (version `1.1.7`, archive SHA-256 `d7caaaf9e22e3a0a6420810c487d2a1d989de16aea0e88c9d3fbd0b06c427ef2`).

| ID | Status | Closure & Current `r2.8` Anchors |
|---|---|---|
| `P90-R15-01` | `CLOSED` | Installed canonical library-only `scripts/gcy_claims.py` (`v2.5`, SHA-256 `41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6`) and `scripts/gcy_receipts.py` (`v1.2`, SHA-256 `945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503`), and placed pre-import `if __name__ == "__main__":` exit-2 refusal guards above every `import` statement in all 6 remaining subordinate scripts (`scripts/verify_bundle.py`, `scripts/verify_ym_aniso.py`, `scripts/verify_ym_aniso_stage2.py`, `scripts/verify_ym_aniso_stage3.py`, `scripts/verify_s3b.py`, `scripts/make_figure.py`). Verified by Tools v5 `l3_opscheck.py --root verify.py` (`0` not refused). |
| `P90-R15-02` | `CLOSED` | Enforced strict canonical `SHA256SUMS.txt` grammar (`B13-R10.3`: LF only, no CR, lowercase 64-hex, exactly two ASCII spaces, no `*`, no `./`, no trailing whitespace, strictly sorted, no duplicates) in both `verify.py` (`_parse_sha256sums`) and `scripts/verify_bundle.py` (`sums_table`), verified by R2 kill test `PB27` and Tools v5 `manifest` mutation family. |
| `P90-R15-03` | `CLOSED` | Bound prior full-replay record `63` of `63` checks in `786 s` explicitly to prior revision `r2.7` (archive SHA-256 `d7caaaf9e22e3a0a6420810c487d2a1d989de16aea0e88c9d3fbd0b06c427ef2`) and kept `62` of `62` checks in `820 s` explicitly labelled as historical `r2.5` (archive SHA-256 `a1e1760fdf3b6d5802c31a078cc08b41389223d692f1a8bc35a4d9f52e1c1540`) in `README.md` (lines 5, 33), `MANUSCRIPT.md` (lines 5, 428), and `scripts/verify_bundle.py` (quick-gate banner), with root `verify.py` full vs `--quick` documented per `B13-R10.2`. |
| `P90-R15-04` | `CLOSED` | Removed disabled direct-run CLI commands from docstrings in `scripts/verify_ym_aniso.py`, `scripts/verify_ym_aniso_stage2.py`, `scripts/verify_ym_aniso_stage3.py`, `scripts/verify_s3b.py`, `scripts/make_figure.py`, and `scripts/verify_bundle.py`; all docstrings point exclusively to root `python3 -B -O -I verify.py` (or `--quick`). |
| `P90-R15-05` | `CLOSED` | Marked the historical Batch 13 `ZERO_WRITE` label in `FINDINGS-CLOSURE.md` (`B13-R4 / R5`, line 57) explicitly as historical and superseded by the `B13-R9.5` endpoint-snapshot statement, refreshed anchors to current `r2.8` lines, and recorded `B13-R10` / `P90-R15-01..05` closure rows. |
| `B13-R10` | `CLOSED` | Release-verification-only enforcement (`gcy_claims v2.5`, `gcy_receipts v1.2`, pre-import exit-2 refusal across all 8 subordinate `.py` files, strict canonical manifest grammar, root-only replay documentation, and historical closure-anchor cleanup), gated with Tools v5 (`l3_opscheck.py`, 14-family `l3_mutate.py`, and `l3_coverage.py`). |

## Round 16 Batch 6 Findings & Rule B13-R11 (`P90-R16-01` .. `P90-R16-03`, Closed in `r2.9`)

**Archival Supersession Note:** `gcy-p90-ym-aniso-explicit-bstar-v1-r2.9` (version `1.1.9`) supersedes `gcy-p90-ym-aniso-explicit-bstar-v1-r2.8` (version `1.1.8`, archive SHA-256 `bb5079312800653a872773fe9359c86b78188f9d1754746f32e5e26b02a8fa98`).

| ID | Status | Closure & Current `r3.2` Anchors |
|---|---|---|
| `B13-R11` | `CLOSED (BOUNDARY: -I -S on clean interpreter)` | Package-local pre-import `sys.path` strip removing package dirs and `''` before non-`sys`/`os` imports (`verify.py:48-59`); Stage 0 exact dir/file/hash/AST verification before loading authenticated helpers via `importlib.util.spec_from_file_location` (`verify.py:303-356`, zero `sys.path.insert` across `verify.py`, `scripts/verify_bundle.py`, `scripts/verify_ym_aniso_stage2.py`, `scripts/verify_ym_aniso_stage3.py`); exact final receipt lines documented in `README.md:33`. Demonstrated boundary (`P90-R17-01`/`P90-R17-02`/`P90-R17-B12-5`/`B13-R13`): `B13-R11` covers package-local shadowing only; startup hooks (`.pth` files, `sitecustomize.py`, `usercustomize.py` on `PYTHONPATH`) are only excluded when `-S` is given together with `-I`. |
| `P90-R16-01` | `CLOSED` | Explicitly identified `--quick` structural/control mode vs full mathematical replay across `MANUSCRIPT.md` (`lines 4-8`, `422-428`), `README.md` (`line 33`), and detached receipt descriptions (`VERIFY_BUNDLE: QUICK GATE PASSED (...)` vs `VERIFY_BUNDLE: ALL 67 WRAPPER CHECKS PASS, ALL PLANTED FAULTS CAUGHT`). |
| `P90-R16-02` | `CLOSED` | Retained the `"reconstructed baseline"` qualifier directly beside every improvement ratio in `MANUSCRIPT.md` §0 (`lines 17-23`, header and every row). |
| `P90-R16-03` | `CLOSED` | Updated `PB10` text in `scripts/verify_bundle.py:1915` from `"a file written during the run is detected"` to `"a file modification persisting at the final snapshot is detected"`. |

## Round 17 Batch 8 Findings & Rule B13-R12 (`P90-R17-01` .. `P90-R17-02`, Closed in `r3.0`; Qualified under `B13-R12-5` in `r3.1` and `B13-R13` in `r3.2`)

**Archival Supersession Note:** `gcy-p90-ym-aniso-explicit-bstar-v1-r3.0` (version `1.1.10`) superseded `gcy-p90-ym-aniso-explicit-bstar-v1-r2.9` (version `1.1.9`, archive SHA-256 `bf00f6a31dbcf07ace5821cdbf413d9a590b38a635ba1f46011621cfca36fecc`).

| ID | Status | Closure & Current `r3.2` Anchors |
|---|---|---|
| `P90-R17-01` | `CLOSED (BOUNDARY: -I -S on clean interpreter)` | Retained `B13-R12` `_trusted_start()` (`_NEED_SITE = False`) in `verify.py:22-39` as defense in depth after the `B13-R13` entry check (`verify.py:17-21`) and before the `B13-R11` `sys.path` strip and Stage 0 (`-I -S -B` preserving `-O` with a `PYTHON*`-free environment), printing `INTERPRETER:` before Stage 0 and in the receipt preamble (`verify.py:152-163`, `verify.py:321-322`, `scripts/verify_bundle.py:1649-1660`, `scripts/verify_bundle.py:2471`), and supporting `--stage0-only` (`verify.py:175-189`, `verify.py:336-342`). Scope under `B13-R13` is strictly `-I -S` invocation on a clean interpreter (`python3 -B -O -I -S verify.py` or `python3 -B -O -I -S verify.py --quick`); omitting `-I` or `-S` exits `3` (`README.md:28`, `B13-R13`). |
| `P90-R17-02` | `CLOSED` | Qualified `B13-R11` status in `FINDINGS-CLOSURE.md:100` (`PYTHONPATH`) and stated the threat-model boundary in `README.md:28` (mirrored in `MANUSCRIPT.md:422-428`): In scope = clean interpreter invoked with `-B -O -I -S` + trusted-channel archive SHA-256 (Zenodo record or sidecar); Out of scope = invocations omitting `-I` or `-S`, and a modified interpreter; exit-`0` + exact receipt + `INTERPRETER:` rule preserved. |
| `B13-R12` | `CLOSED (BOUNDARY: -I -S on clean interpreter)` | Implemented `R12-1` `_trusted_start()` (retained as defense in depth) + `INTERPRETER:` line + `--stage0-only` (`verify.py:22-39`, `verify.py:152-189`, `verify.py:321-342`), `R12-2` threat-model boundary updated under `B13-R13` (`README.md:28`, `MANUSCRIPT.md:422-428`, `FINDINGS-CLOSURE.md:100` covering `PYTHONPATH` startup hooks), `R12-3` cache-independent `-I -S -B` external-sentinel shadow control `PB28` (`scripts/verify_bundle.py:2178-2311`), and `R12-4` rebuilt environment-independent under `B13-R13` as `PB29` (`scripts/verify_bundle.py:2313-2419`). Startup hooks are only excluded when `-S` is given with `-I`. |

## Round 17 / Rule B13-R12-5 Threat-Model Alignment (`P90-R17-B12-5`, `r3.1`; Superseded by `B13-R13` in `r3.2`)

**Archival Supersession Note:** `gcy-p90-ym-aniso-explicit-bstar-v1-r3.1` (version `1.1.11`) superseded `gcy-p90-ym-aniso-explicit-bstar-v1-r3.0` (version `1.1.10`, archive SHA-256 `a508390d52a320e83d6162d98442e6bd085f3b096d6df221387ea978a864cbad`).

| ID | Status | Closure & Current `r3.2` Anchors |
|---|---|---|
| `P90-R17-B12-5` | `CLOSED (superseded by B13-R13)` | Retained `R12-1` `_trusted_start()` in `verify.py:22-39` as defense in depth; updated supported commands, threat-model boundary, and `R12-4` control `PB29` (now rebuilt environment-independent under `B13-R13` at `scripts/verify_bundle.py:2313-2419`). |

## Round 18 / Rule B13-R13 Verification Hardening (`B13-R13`, Closed in `r3.2`)

**Archival Supersession Note:** `gcy-p90-ym-aniso-explicit-bstar-v1-r3.2` (version `1.1.12`) supersedes `gcy-p90-ym-aniso-explicit-bstar-v1-r3.1` (version `1.1.11`, archive SHA-256 `64077b9c6ca86f7896e87f978aa2d68015dd724637b0b69b4618fb11bab7cd66`).

| Finding ID | Status | Closure & Current `r3.2` Anchors |
|---|---|---|
| `B13-R13` | `CLOSED` | Added pre-import entry check in `verify.py:17-21` requiring `sys.flags.isolated == 1` and `sys.flags.no_site == 1` (else prints exact `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter` and calls `os._exit(3)`) while retaining `_trusted_start()` (`_NEED_SITE = False`, `-I -S -B` + `PYTHON*`-free env + `GCY_TRUSTED_START` preset-guard exit `1`) in `verify.py:22-39`; rebuilt `PB29` (`scripts/verify_bundle.py:2313-2419`) environment-independent with planted `sitecustomize.py`, `usercustomize.py`, `ast.py`, `json.py`, and `hashlib.py` (positive `-S` control writing both `sitecustomize`/`usercustomize` sentinels, negative `-I -S -B` control confirming `CUSTOMIZE_LOADED=False` and `0` of `5` sentinels, and `-I -S -B verify.py --stage0-only` Stage-0 control confirming `0` of `5` sentinels); added `PB30` (`scripts/verify_bundle.py:2421-2451`) verifying exit `3` (`INCOMPATIBLE_ENVIRONMENT` when `-I` is omitted while keeping `-S`) and preset-guard exit `1` (`TRUSTED_START_FAILED`), raising wrapper checks to `67` full (`57` `--quick`); updated supported commands (`python3 -B -O -I -S verify.py` and `--quick`), exit-`3` documentation, trusted-channel archive digest note, and `-S` startup-hook boundary across `README.md:28-33`, `MANUSCRIPT.md:422-428`, `CITATION.cff`, and subordinate script refusal messages; repaired both `lint-r17` anchor warnings and verified `gcy_meta_lint.py` exits `0` with `0` findings. |
