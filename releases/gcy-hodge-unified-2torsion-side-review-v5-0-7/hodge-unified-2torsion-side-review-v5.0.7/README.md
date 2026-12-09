# hodge-unified-2torsion-side-review-v5.0.7

**All-Degree Elementary 2-Torsion Arithmetic Multiplicity Lattice Theorem & Side-Review Verification Pack (`v5.0.7`, Release version).** Where package titles or theorem statements use the word "Unconditional", that word applies strictly to the **arithmetic multiplicity-lattice result only** (`PROVED` / `COMPUTED`); geometric Hodge closure on $X_d^4$ (`Theorem C` / Blocker 3) remains **`OPEN`**.

- **Author:** Sonny (`Go Check Yourself`, `https://gocheckyourself.org`)
- **Version:** `5.0.7` (`Release version`, `publication_authorized: true`, release date `2026-12-08`)
- **Version Note (`v5.0.7`):** Verification hardening.
- **License:** CC-BY-4.0 (`LICENSE-CC-BY-4.0.txt`)

## Offline Verification

**External Archive Authentication & Root-Alias Policy:** Because the root verifier cannot authenticate itself, obtain the archive SHA-256 digest from a trusted channel (the Zenodo record or the sidecar `hodge-unified-2torsion-side-review-v5.0.7.zip.sha256`) and verify `hodge-unified-2torsion-side-review-v5.0.7.zip` before unpacking and running `verify.py`. Authentication is by content pins. The path used to reach the package root, including any symlinked alias of the root or its parent folders, is not authenticated.

**Threat Model (`B13-R12` / `B13-R12-5` / `B13-R13`):**
- **In scope:** A clean Python 3 interpreter (tested on Python 3.13 and 3.14) invoked with `-B -O -I -S` (specifically `python3 -B -O -I -S verify.py` or `python3 -B -O -I -S verify.py --replay-binary`), together with the archive SHA-256 obtained from a trusted channel (Zenodo record or `hodge-unified-2torsion-side-review-v5.0.7.zip.sha256`). At entry, before any import other than `sys` and `os`, `verify.py` enforces `sys.flags.isolated == 1` and `sys.flags.no_site == 1` (exiting with code `3` otherwise), and keeps `_trusted_start()` (`_NEED_SITE = False`) to re-execute into `-I -S -B` (preserving `-O`) with a `PYTHON*`-free environment and `GCY_TRUSTED_START` preset guard (exit `1` on `TRUSTED_START_FAILED`) before any non-`sys`/`os` import and before R11 `sys.path` stripping.
- **Out of scope:** Plain invocation, `-I` without `-S`, or a modified interpreter.
- **Startup-hook boundary:** Startup hooks (`.pth` files, `sitecustomize.py`, `usercustomize.py`) are only excluded when `-S` is given (together with `-I`). Plain `python3` and `-I` without `-S` are not protected: startup hooks run before any script code.
- **Exit code `3`:** Exit code `3` means a wrong interpreter or missing `-I`/`-S` flags; `verify.py` prints `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter` naming the exact retry command.
- **Success criterion:** Success means exit code `0` AND the exact final receipt line `ALL_HODGE_V507_CHECKS_PASS` (preceded by `INTERPRETER: <ver> <exe> flags=<I,S,B[,O]>`).

Run the sole supported verification entrypoint from the unpacked bundle root (pure Python 3 standard library, zero external packages, zero AST `assert` statements):

```bash
# Default root certificate replay (entry check, trusted start, preflight, closed schemas, certificates, log parity, kill & env tests)
python3 -B -O -I -S verify.py

# Authenticated optional fast pure-stdlib binary-rank completeness replay (d in {60, 132, 220, 330, 660})
python3 -B -O -I -S verify.py --replay-binary

# Fast Stage-0-only trust-root preflight (prints HODGE_V507_STAGE0_ONLY_PASS, NOT the full pass receipt)
python3 -B -O -I -S verify.py --stage0-only
```

Success for full verification requires BOTH exit code `0` AND the exact final receipt line `ALL_HODGE_V507_CHECKS_PASS` on stdout (with `INTERPRETER: <ver> <exe> flags=<I,S,B[,O]>` printed before Stage 0 and recorded in the receipt preamble).

Every subordinate Python file (`verify_side_review.py`, `binrank_verify.py`, `verify_e1_e5_exact.py`, `handcheck_lib.py`, `p2_controls.py`, `p2_dims.py`) refuses direct `__main__` execution with exit code 2 as its initial statement before any imports (`B13-R10.1`), whether or not optional `python-flint` is installed. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.

### Verification Scopes (Strictly Separated)
1. **Root certificate replay (`python3 -B -O -I -S verify.py`, default pure stdlib):**
   - **Entry Check, Trusted Start & Stage 0 — Pre-Import Authenticated Bootstrap & Trust Root (`B13-R7`, `B13-R9`, `B13-R10.3`, `B13-R11`, `B13-R12`, `B13-R12-5`, `B13-R13`):** Refuses missing `-I` or `-S` at entry with exit `3` (`INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`), keeps `_trusted_start()` (`_NEED_SITE = False`) to re-exec into `-I -S -B` (preserving `-O`) with a `PYTHON*`-free environment and `GCY_TRUSTED_START` preset guard before any non-`sys`/`os` import, strips package directories and `''` from `sys.path`, emits `INTERPRETER: <ver> <exe> flags=<I,S,B[,O]>`, enforces exact directory inventory (`PINNED_DIRS = frozenset()`, rejecting empty ordinary dirs, `__pycache__`, and unlisted subdirectories), single-link regular files (`st_nlink == 1`), symlink/non-regular object rejection via downward `os.lstat`, hardcoded `PINNED_FILE_SHA256` digests for all 24 non-self/non-manifest files, strict canonical `SHA256SUMS.txt` grammar (`^[0-9a-f]{64}  <path>$`, LF-only, sorted, no duplicates/tabs/stars/`./`/trailing spaces) covering all 25 sealed files (including `verify.py`), and recursive AST zero-`assert` across all 7 `.py` files BEFORE loading `verify_side_review.py` via `importlib.util.spec_from_file_location`.
   - **Stage 1 — Recursive Closed JSON Schemas (`HODGE-R15-03`):** Parses all 4 JSON files (`binrank_result.json`, `cert_2w110_in_S110.json`, `dual_f2_certificates.json`, `p660_exact_certificates.json`) with duplicate-key and NaN/Infinity rejection, recursive closed key sets across every nested object, exact `type(x) is int` checks (rejecting `bool`), length/range/ordering/arithmetic relations, exact `target_d == 660`, and forbidden trust-hole key rejection.
   - **Stage 2 — Pure-Stdlib Certificate Replay:** Replays `PREREG-EXTINCTION-PREDICTIONS.md` SHA-256 pre- and post-run (sealed file unchanged; chronology is author-recorded with no external timestamp), the 33-term constructive certificate `2*W_110 in S_tilde_110`, all 11 pinned $\mathbb{F}_2$ dual separation certificates (`W_70`, `W_110`, `W_114`), and all `p660_exact_certificates.json` source basis lifts + `u_prim` upper/lower certificates.
   - **Stage 3 — Strict Archived Log Grammar & Field-by-Field JSON Parity (`HODGE-R15-02`, `B13-R10.5`):** Validates every line of `binrank_verify.out`, `p2_controls.out`, `p2_dims_3_60.out`, `p2_dims_61_130.out`, and `verify_e1_e5_exact.out` with full-line anchored regexes, raw word-boundary diagnostic rejection, and exact field-by-field parity against `binrank_result.json` and `p660_exact_certificates.json`.
   - **Stage 4 — Isolated R2/R15/R11/R12/R13 Non-Vacuity Kill & Environment Controls (`HODGE-R15-02/03/05/06`, `B13-R11`, `B13-R12`, `B13-R12-5`, `B13-R13`, `HODGE-R18-01`):** Runs 20 isolated controls (19 on platforms without `mkfifo`), reporting every control's name, exit/status, and reason: empty dir, `__pycache__`, hardlink, symlink dir, FIFO, byte-pin mismatch, tab separator in `SHA256SUMS.txt`, duplicate JSON key, top-level unknown key, nested unknown key in `primitive_class_P660`, string-as-int, `bool`-as-int, wrong `target_d=661`, truncated `.out` log, contradictory rank `r2=576 -> 575`, `FAIL` prefix on `[d=660]`, negated terminal marker `NOT ALL_BINRANK_CHECKS_PASS`, cache-independent `-I -S -B` external-sentinel shadow stdlib module (`ast.py`) control (`R12-3`), environment-independent `-I -S -B` + `PYTHONPATH` planted `sitecustomize.py`/`usercustomize.py`/`ast.py`/`json.py`/`hashlib.py` control with `-S` positive control and `CUSTOMIZE_LOADED=False` + `0/5` sentinels negative controls (`R12-4` / `B13-R13` / `HODGE-R18-01`), and missing-`-I` entry-check exit-`3` refusal control (`r13_entry_missing_isolated`).
   - **Stage 5 — Endpoint Tree Snapshot Invariance:** Confirms identical before/after directory and file-hash snapshots and emits the `RECEIPT_PREAMBLE: INTERPRETER: ...` line before `ALL_HODGE_V507_CHECKS_PASS`.
2. **Authenticated optional binary-rank completeness replay (`python3 -B -O -I -S verify.py --replay-binary`, pure stdlib):**
   - Runs after the exact same Stage 0–1 preflight and schema checks; recomputes $\tilde{S}_d$ and exact meet-in-the-middle $B_d^2$ generators, $\mathbb{F}_2$ ranks `(51, 110, 177, 288, 576)`, exact integer Lemma P2 rational-span membership (`in_QL`), source basis completeness, `rank_aug = 578`, `inherited_dim = 2`, `primitive_dim = 1`, `rank_after_u = 579`, and 5 binary-rank planted controls across `d ∈ {60, 132, 220, 330, 660}` (observed workstation runtime `~0.6s`, environment-dependent benchmark).
   - **Explicit dependency boundary:** Source completeness and `dimT = rQ - r2` in `--replay-binary` depend on Lemma P2 (`rQ(d) = d - 1 - \varphi(d)/2`) and Lemma P1 / Theorem E (exponent 2, no 4-torsion). `--replay-binary` does not run FLINT HNF/SNF or the two archived large-prime rank passes.
3. **Archived historical FLINT & legacy script receipts (preserved read-only):**
   - `verify_e1_e5_exact.out`, `p2_controls.out`, `p2_dims_3_60.out`, `p2_dims_61_130.out`, `binrank_verify.out`, `E4-E5-REPAIR-LOG.md`, and the bundled historical scripts (`verify_e1_e5_exact.py`, `handcheck_lib.py`, `p2_controls.py`, `p2_dims.py`, `binrank_verify.py`) record the earlier FLINT HNF/SNF and two-large-prime runs. Direct execution of those historical scripts is refused with exit 2 (`B13-R10.1`); fresh FLINT HNF/SNF reproduction requires a separate external `python-flint` environment.

## Scope & Open Boundaries
- Arithmetic multiplicity-lattice result (`PROVED` / `COMPUTED`); Theorem C states that the provided arithmetic argument does not establish geometric $\mathbb{Q}$-algebraicity on $X_d^4$, and geometric Hodge closure (Blocker 3) remains `OPEN`.
- See `UNIFIED-THEOREM-SIDE-REVIEW.md` and `FINDINGS-CLOSURE.md` for complete findings traceability (`HODGE-R12-01`, `HODGE-R12-02`, `Q2-R04`, `B13-R1..R7`, `B13-R9`, `B13-R10`, `B13-R11`, `B13-R12`, `B13-R12-5`, `B13-R13`, `HODGE-R15-01..07`, `HODGE-R16-01..03`, `HODGE-R17-01..02`, `HODGE-R17-B12-5`, `HODGE-R18-01`).
