# Security & Verification Integrity Policy

## Scope

This repository is a static, bit-identical mirror of published Zenodo deposits in the [Go Check Yourself](https://zenodo.org/communities/gocheckyourself) community, paired with zero-dependency Python 3 verification scripts and static GitHub Pages output (`docs/`).

- **Offline by design:** All verification scripts (`scripts/verify_all.py`, `scripts/audit_repo.py`, and every mirrored `verify_bundle.py`) execute strictly offline and require no network access, API keys, or external credentials.
- **No secrets in repository:** This repository stores zero tokens, passwords, private keys, or personal contact data.
- **Bit-identical mirror guarantee:** Every file unpacked inside `releases/<slug>/<bundle_root>/` is verified against the deposit's sealed `SHA256SUMS.txt` and pinned to the official Zenodo archive SHA-256 and MD5 in `releases/<slug>/ZENODO-MIRROR.json`.

## Reporting Integrity Issues or Discrepancies

If you discover:

1. A SHA-256 or MD5 mismatch between an unpacked file in `releases/<slug>/` and the canonical Zenodo archive at `https://zenodo.org/records/<record_id>`,
2. A Lean 4.34.1 `trustLevel = 0` kernel-replay discrepancy or unintended axiom dependency,
3. A mathematical error, boundary misstatement, or missing citation credit in a mirrored manuscript or certificate, or
4. A vulnerability in the repository tooling (`scripts/*.py`) or GitHub Actions workflows (`.github/workflows/*.yml`),

please report it via **GitHub Security Advisories** (for tooling/CI security issues) or open a **GitHub Issue** on `https://github.com/SonnyChecksIn/GoCheckYourself-Releases` with:

- The affected release slug and Zenodo Version DOI,
- The exact command run (for example `python -O -I scripts/verify_all.py --release <slug>`),
- Your Python and Lean versions (`python --version`, `lean --version`), and
- The observed stdout/stderr or hash mismatch.

## Immutable Archive Rule

Published Zenodo versions are immutable. If an independent verification report identifies a flaw in a deposit, the original version record remains preserved for auditability and any correction is published as a new Zenodo version (e.g., `v2.0.0`) with a new Version DOI and explicit credit to the reporter.
