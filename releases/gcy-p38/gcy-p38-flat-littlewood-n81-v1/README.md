# `gcy-p38-flat-littlewood-n81-v1` — Zero-Float Fejér–Riesz SOS Certified Bounds for High-Degree Flat Littlewood Polynomials (`N = 81, 73, 105`)

- **Author:** Sonny
- **Date (UTC):** `2026-11-26`
- **Archive Standard:** `GCY-1` (`gcy-p38-flat-littlewood-n81-v1.zip`, Version `1.0.0`)
- **Formalization:** Standalone zero-Mathlib Lean 4.34.1 (`lean/FlatLittlewoodSOS.lean`, kernel-replayed via `lean/CheckReplay.lean` at `trustLevel = 0`, `290` constants, `30/30` target theorems, `0` `Classical.choice`, `0` `Quot.sound`, `0` warnings, paired Lean planted negative control refuted) plus zero-dependency Python 3 verifier (`5/5` Python planted negative controls refuted).
- **Evidence Labels:** Every claim is labeled `PROVED` (verified end-to-end in Lean 4, with the standard real-analysis instantiation from `OrdCommRing` to $\mathbb{R}$ proved explicitly in `FLAT-LITTLEWOOD-N81.md` Section 4.1), `COMPUTED`, `CITED`, `CONJECTURED`, or `OPEN`.

## Certified Results (Exact Parseval Normalization $C^+(P) = \sup_{|z|=1}|P(z)| / \sqrt{N}$)

For each witness below, `lean/FlatLittlewoodSOS.lean` formally proves (`PROVED`, `trustLevel = 0`, zero floats) over every linearly ordered commutative ring `R` and every $(c, s) \in R^2$ with $c^2 + s^2 = 1$ that $D^2 ((\mathrm{polyRe}\, g)^2 + (\mathrm{polyIm}\, g)^2) \le K$, together with $g \in \{-1, +1\}^N$, odd skew-symmetry, and the exact cross-multiplied integer inequalities $K \cdot 10^{12} < N \cdot D^2 \cdot U^2$:

- **Primary Witness (`N = 81 = 9^2`, degree `80`, exact integer denominator $\sqrt{81} = 9$):**
  $$C^+(g_{81}) = \frac{\sup_{|z|=1}|g_{81}(z)|}{9} \le \frac{\sqrt{1300002918501915262}}{9 \cdot 10^8} = 1.266863005495\ldots < 1.2668630055 < \mathbf{1.266864}$$
  - Margin vs. `1.280727` (`CITED`, EinsteinArena degree-69 benchmark mark under `/sqrt(71)`): `-0.013863` (from rational ceiling `1.266864`)
  - Margin vs. `1.340925` (`CITED`, Georgiev–Gómez-Serrano–Tao–Wagner 2025, `arXiv:2511.02864`, Problem 6.28): `-0.074061`
- **Compact Prime Witness (`N = 73`, degree `72`):**
  $$C^+(g_{73}) = \frac{\sup_{|z|=1}|g_{73}(z)|}{\sqrt{73}} \le 1.274102625585\ldots < 1.2741026256 < \mathbf{1.274103} < 1.280727$$
- **Degree-Over-100 Witness (`N = 105`, degree `104`):**
  $$C^+(g_{105}) = \frac{\sup_{|z|=1}|g_{105}(z)|}{\sqrt{105}} \le 1.279818335415\ldots < 1.2798183355 < \mathbf{1.279819} < 1.280727$$
- **Scope Note (`OPEN`):** On EinsteinArena's fixed degree-69 (`N = 70` coefficients evaluated under `/sqrt(71)`) live benchmark, our fixed-`N = 70` search reached `1.301541` (`/sqrt(71)`) / `1.310805` (`/sqrt(70)`) (`COMPUTED`), leaving fixed degree `69` (`N = 70`) below `1.280727` honestly `OPEN`.

## Bundle Contents (`9` Sealed Files)

- `FLAT-LITTLEWOOD-N81.md` — Self-contained manuscript with all mathematical definitions, explicit proofs of all verifier identities and the `OrdCommRing -> R` instantiation bridge, verified prior-literature citations, benchmark ledger, and discovery method summary.
- `README.md` — This file.
- `certificates/exact_sos_certificates.json` — Exact integer witnesses (`g81`, `g73`, `g105`), spectral factors `H_N`, autocorrelations `r_c`, `r_H`, and diagonal-dominance slacks (`D = 10^8`, slack `= 1`).
- `certificates/sweep_witnesses.json` — Complete `71`-length computational scaling curve (`N = 13..307`, `COMPUTED`) plus exact binary coefficient vectors for all supplementary `COMPUTED` witnesses listed in Section 3 and Section 6 of `FLAT-LITTLEWOOD-N81.md` (`N = 75, 83, 85, 87, 77, 79, 93, 95, 70`).
- `lean/FlatLittlewoodSOS.lean` — Standalone zero-Mathlib Lean 4.34.1 formalization (`290` constants, `30/30` target theorems, `trustLevel = 0`, `0` `Classical.choice`, `0` `Quot.sound`, `0` warnings).
- `lean/FlatLittlewoodSOS_planted_fail.lean` — Paired Lean negative control (`K81 - 2`, slack `-1`), rejected by `decide` on `res81_diag_dom` (`exit = 1`).
- `lean/CheckReplay.lean` — Zero-Mathlib `trustLevel = 0` kernel-replay verifier.
- `scripts/verify_bundle.py` — Standalone zero-dependency Python 3 standard-library verifier (`SHA256SUMS.txt` + exact integer SOS checks + supplementary sweep witness checks + `5/5` Python planted negative controls + Lean 4.34.1 compile, `trustLevel = 0` kernel replay, and Lean planted negative control; auto-detects `~/.elan` Lean 4.34.1).
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest of all `8` sealed payload files.

## One-Command Offline Verification

From inside the unzipped `gcy-p38-flat-littlewood-n81-v1/` directory:

```bash
python -I scripts/verify_bundle.py
```

(Optionally pass `--lean /path/to/lean` if Lean 4.34.1 is installed outside `PATH` and `~/.elan`.)
