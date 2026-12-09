# Contributing & Independent Verification

Independent reproduction, adversarial review, and citation corrections are welcome. Every mirrored deposit in this repository is designed to be checked offline from scratch without trusting any precomputed binary or build cache.

## 1. Reproducing a Release Offline

Clone the repository and run the unified verifier:

```bash
# Verify SHA256SUMS.txt and Python certificate checks across all mirrored deposits
python -O -I scripts/verify_all.py --skip-lean

# Run full verification including Lean 4.34.1 (trustLevel = 0) kernel replay
python -O -I scripts/verify_all.py

# Verify a single deposit
python -O -I scripts/verify_all.py --release gcy-dbn-0170-v1
```

To verify directly against the canonical Zenodo archive download instead of the unpacked Git tree:

1. Download the `.zip` archive from the release's Zenodo record (`https://zenodo.org/records/<record_id>`).
2. Compare its SHA-256 and MD5 against `releases/<slug>/ZENODO-MIRROR.json` and `registry/releases.json`.
3. Extract the archive into an empty folder and run the deposit's recorded verifier (for stdlib-only bundles, `python3 -B -O -I -S verify.py` or `python3 -B -O -I -S scripts/verify_bundle.py`).

## 2. Submitting External Checks, Discrepancies, or Citation Fixes

Structured intake is defined in [`CHECKS.md`](CHECKS.md) and [`schema/check.schema.json`](schema/check.schema.json).

### Option A: Structured GitHub Issue Forms

Open an issue on `https://github.com/SonnyChecksIn/GoCheckYourself-Releases/issues/new/choose` and pick the matching form:

- **Replay result** (`.github/ISSUE_TEMPLATE/replay-result.yml`) — report an independent offline replay (`pass` or `fail`) with structured fields matching `schema/check.schema.json`. Anonymous submissions are allowed.
- **Discrepancy** (`.github/ISSUE_TEMPLATE/discrepancy.yml`) — report a verification failure, checksum mismatch, or unexpected output with minimal reproduction details and expected vs. observed output.
- **Citation fix** (`.github/ISSUE_TEMPLATE/citation-fix.yml`) — report missing prior-work attribution or a bibliographic correction with a primary-source DOI, arXiv identifier, or permanent URL.

Every issue starts with the `Received` label. Only a maintainer moves a check to `Shown`, `Contradicted`, or `Listed`.

### Option B: Machine-Readable Pull Request (`checks/<slug>/<check_id>.json`)

Add a single JSON file at `checks/<slug>/<check_id>.json` conforming to `schema/check.schema.json` with `"route": "github"` and `"status": "Received"`. The `.github/workflows/check-replay.yml` workflow validates the JSON, re-runs the referenced release in a clean runner with its recorded verifier, and posts a comment stating `Shown` or `Contradicted` with the workflow run URL. CI never auto-merges.

A draft HTTP intake specification using the identical schema is documented in [`docs/api/openapi.yaml`](docs/api/openapi.yaml).

## 3. Pull Requests & Mirror Policy

- **Never edit files inside `releases/<slug>/<bundle_root>/` directly.** Unpacked bundles are read-only mirrors of immutable Zenodo deposits. Any mathematical or script correction must ship as a new Zenodo version prior to being ingested via `python -I scripts/mirror_release.py`.
- **Tooling & site PRs (`scripts/`, `schema/`, `CHECKS.md`, `STANDARD.md`, `.github/`):**
  - Keep all scripts in `scripts/` strictly Python 3 standard-library-only with **`0` AST `assert` statements** (use explicit exception raises so every gate holds under `python -B -O -I -S`).
  - Regenerate `README.md` and `docs/` deterministically with `python -B -I scripts/build_pages.py` whenever registry or site templates change.
  - Confirm `python -B -O -I scripts/audit_repo.py` and `python -B -O -I -S scripts/test_check_intake.py` both exit with code `0`.
- **Evidence boundary discipline:** Label every mathematical claim accurately (`PROVED`, `COMPUTED`, `CITED`, `CONJECTURED`, `OPEN`) and credit prior authors accurately.
