# Exact Zero-Float Upper Record (C_1b <= 0.38085563542521737674) for Erdős Problem #36 via Staggered Sub-Cell Relaxation and Integer Cubic Bernstein Certification

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p87-erdos36-upper-record-v1`
- **Predecessor Lineage:** Continues `gcy-p84-erdos36-lower-and-sdp-walls-v1` (`Version DOI: 10.5281/zenodo.24658044`, `Concept DOI: 10.5281/zenodo.24658043`) and `gcy-p41-erdos36-v2` (`Version DOI: 10.5281/zenodo.24592093`, `Concept DOI: 10.5281/zenodo.24565494`)
- **Standard:** The GCY Standard (`https://gocheckyourself.org/standard/`, Gates G1–G11)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p87-erdos36-upper-record-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `11B30`, `11B75` (Primary); `90C05`, `68V15` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p87-erdos36-upper-record-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`18` sealed files including `MANIFEST.json`, plus `SHA256SUMS.txt` itself = `19` files total across `data/`, `lean/`, and `scripts/`) and verified offline with zero disk writes by `scripts/verify_bundle.py`.

## Headline Results & Strict Evidence Separation

For Erdős's Minimum Overlap constant `C_1b = c*`, three shipped exact integer witnesses certify strict improvements over the tightest cited prior upper bounds as of `2026-11-29`: J. P. Samar's `0.3808556354299993*` (`PR #429` consolidated via `willk30` `PR #467` on `teorth/optimizationproblems`) and our predecessor `gcy-p84` upper witnesses (`0.38085563543000688707`):

1. **Lead Record Witness — `Step(75,264)` (`D = 10^22`, `PROVED (cert)`, smallest upper bound among cited works `[1]–[18]` as of `2026-11-29`):**
   $$C_{1b} \le \frac{716617963616089016069360688525318775170960784891}{1881600000000000000000000000000000000000000000000} \le 0.380855635425217376737542882933$$
   (`20d` outward ceiling `0.38085563542521737674`, `argmax_k = -17,800`), beating `PR #467` by **`+4.781923262457117e-12`** (**`630.27x`** larger than `gcy-p84`'s `+7.587e-15` gap to target) and beating `gcy-p84` `Step(75,264)` by **`+4.789510329217727e-12`**.
2. **Half-Grid Record — `Step(37,632)` (`D = 10^22`, `PROVED (cert)`):**
   `<= 0.380855635427321462566869479018` (`argmax_k = 11,642`), beating `PR #467` (`N = 75,264`) on half the grid by **`+2.677837433130521e-12`**.
3. **Quarter-Grid Discontinuous Piecewise-Linear Cubic-Bernstein Record — `DG-1(18,816)` (`D = 10^20`, `PROVED (cert)`):**
   `<= 0.380855635428805365847588608097` (`1,288 / 37,632` dyadic de Casteljau splits, `49,364` nodes, `max_depth = 36` matching the verifier depth cap, `32 / 18,815` continuous joins), beating `PR #467` (`N = 75,264`) on one-quarter of the grid by **`+1.193934152411392e-12`**.
4. **Tightened Continuum Sandwich (`PROVED (cert)` + `CITED` `gcy-p84` floor):**
   `[0.38063177492070689062, 0.380855635425217376737542882933]` (width `0.00022386050451048612`).
5. **Standalone Zero-Mathlib Lean `4.34.1` Core (`PROVED`, `trustLevel = 0`, `0 Classical.choice`):**
   `lean/Erdos36UpperRecordCertified.lean` (`126` constants, `11/11` target theorems [`10` `[propext, Quot.sound]`, `1` `[]` on `theorem9_concrete_upper_record_chain`], `27/27` pinned helper definitions = `38` SHA-256 kernel pins, `12/12` planted false Lean claims individually refuted under `-DwarningAsError=true`).
6. **Evidence Separation & What Stays `OPEN`:**
   - **`PROVED` (`theorem` / `cert`):** `11` Lean `4.34.1` theorems + pure-stdlib 6-prime NTT/CRT/Bernstein exact integer certification of all three shipped JSON witnesses + cross-document headline parity + `17/17` isolated planted Python controls rejected.
   - **`PAPER PROOF (UNREFEREED)`:** Written derivations in `MANUSCRIPT.md` Section 2 establishing exact continuum reduction for `Step(N)` (piecewise-affine interval endpoints) and `DG-1(N)` (piecewise-cubic over `6*N*D^2`).
   - **`COMPUTED`:** Staggered block-mean-fixed optimization diagnostics and unshipped off-grid / cold-start `H0` probes archived in `data/study_predictions_archive.json` (`external_timestamp_authority: false`).
   - **`CITED`:** Predecessor and community bounds (`gcy-p41 v2`, `gcy-p84`, `PR #419`/`#429`/`#467`, `Atris`, `TTT-Discover`, `White 2022`, `Haugland 1996/2016`).
   - **Strictly `OPEN`:** Exact determination of `c* = C_1b`, closing the remaining `0.00022386050451048612` sandwich gap, and independent third-party specialist peer review remain strictly **`OPEN`**.

## Bundle Contents (19 Files, 3 Directories)

- `MANUSCRIPT.md`: Specialist paper (`Sections 1–5`) with continuum-to-grid proofs, `11`-target Formal-to-Informal Bridge, non-goals, full tables, and `21` verified references.
- `EXPLAINER_EVERYONE.md` & `EXPLAINER_KIDS.md`: Plain-English guides preserving all scope and `OPEN` boundaries.
- `PROVENANCE.md`: Study predictions log (`external_timestamp_authority: false`), data/Lean provenance, companion DOIs, and Shoulders of Giants attribution (`[1]–[21]`).
- `LICENSE-CC-BY-4.0.txt`, `CITATION.cff`, `MANIFEST.json`, `SHA256SUMS.txt`: CC-BY-4.0 license, software citation metadata, and 1-to-1 cryptographic digests.
- `data/`: `cert_upper_step_75264_D1e22.json`, `cert_upper_step_37632_D1e22.json`, `cert_upper_dg1_18816_D1e20.json`, and `study_predictions_archive.json`.
- `lean/`: `Erdos36UpperRecordCertified.lean`, `Erdos36UpperRecordCertified_planted_fail.lean` (`12` controls), `CheckReplay.lean`, `b3_expr_pins.json`, and `lean-toolchain`.
- `scripts/verify_bundle.py`: Zero-`assert`, zero-write pure-Python-stdlib + Lean `4.34.1` `B3+/B4+` offline verifier (`--exact-stdlib`, `--skip-lean`, `--only-lean`, fail-closed `--lean`).

## Offline Verification Commands

Run from inside the unpacked `gcy-p87-erdos36-upper-record-v1/` directory (`0` bytes written inside unpacked directory):

```bash
# Pure Python 3 stdlib verification (Stages 0-3; zero third-party packages; skipping Lean):
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-3 (pure Python 3 stdlib) + Stage 4 (Lean 4.34.1 B3+/B4+):
python -B -O -I scripts/verify_bundle.py

# Pure-Python verification (Stages 0-3), skipping Lean:
python -B -O -I scripts/verify_bundle.py --skip-lean

# Lean 4.34.1 B3+/B4+ verification only (strictly fail-closed on --lean and LEAN_BIN):
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
