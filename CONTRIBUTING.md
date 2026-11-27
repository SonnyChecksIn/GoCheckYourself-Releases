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
3. Extract the archive into an empty folder and run `python -I scripts/verify_bundle.py`.

## 2. Filing Verification Attestations or Issue Reports

Open an issue on `https://github.com/SonnyChecksIn/GoCheckYourself-Releases` using one of the following templates in your title:

- `[Attestation] <slug> — Independent Replay PASS` — include OS, CPU architecture, Python version, Lean 4.34.1 commit string, wall-clock duration, and whether `--full-413-tar` or full Lean replay was executed.
- `[Discrepancy] <slug> — <short summary>` — include the exact failing step, minimal reproduction command, and expected vs. observed output.
- `[Citation] <slug> — <prior work>` — include primary-source DOI, arXiv identifier, or permanent URL so prior researchers receive accurate attribution.

## 3. Pull Requests & Mirror Policy

- **Never edit files inside `releases/<slug>/<bundle_root>/` directly.** Unpacked bundles are read-only mirrors of immutable Zenodo deposits. Any mathematical or script correction must ship as a new Zenodo version prior to being ingested via `python -I scripts/mirror_release.py`.
- **Tooling & site PRs (`scripts/`, `schema/`, `STANDARD.md`, `.github/workflows/`):**
  - Keep all scripts in `scripts/` strictly Python 3 standard-library-only with **`0` AST `assert` statements** (use explicit exception raises so every gate holds under `python -O -I`).
  - Regenerate `README.md` and `docs/` deterministically with `python -I scripts/build_pages.py`.
  - Confirm `python -O -I scripts/audit_repo.py` exits with code `0` (`0` errors across schema, checksums, HTML validity, relative links, and hygiene checks).
- **Evidence boundary discipline:** Label every mathematical claim accurately (`PROVED`, `COMPUTED`, `CITED`, `CONJECTURED`, `OPEN`) and credit prior authors accurately.
