# Go Check Yourself — Certified Exact Bounds for Flat Littlewood (`N = 71`), Autocorrelation `C1`, and Heilbronn's Unit Square (`n = 13`)

- **Deposit ID (`GCY-1`):** `gcy-p34-littlewood-c1-unit-square-13-v1`
- **Author:** Sonny
- **Version:** `1.0.0` (`2026-11-26` UTC)
- **License:** `CC-BY-4.0`
- **Verification Standard:** Standalone zero-Mathlib Lean 4.34.1 (`Kernel.Environment.replay`, `trustLevel = 0`, `0 Classical.choice`, `0` sorry, `0` warnings, `3/3` paired planted Lean controls rejected) + pure Python 3 standard-library verifier (`7/7` planted certificate controls rejected).

## Certified Results Summary

- **Theorem 1 — Flat Littlewood Polynomial (`PROVED` algebraically in Lean 4.34.1 over every `OrdCommRing R`, Fejér–Riesz SOS, `N = 71`, degree `70`; `R = ℝ` instantiation on paper in `MANUSCRIPT.md` §3.2):**
  `C+(g71) = sup_{|z|=1} |g_71(z)| / sqrt(71) <= sqrt(11728234114364398 / (71 * 10^14)) = 1.2852485984313... < 1.285249`.
  Context note: Georgiev et al. (2025, `arXiv:2511.02864`, Problem 6.28, `1.340925`, `CITED`) and `EinsteinArena` (2026, `1.280727`, `CITED`) study the **distinct** 70-coefficient (degree-69) problem over `sqrt(71)` and are not directly comparable as an improvement. The exact minimum at `N = 71` remains `OPEN`.
- **Theorem 2 — Autocorrelation Inequality `C1` (`PROVED`: discrete rational core in Lean 4.34.1 at `n = 2,880` via Kronecker base-`2^64` reflection; continuum step-function reduction `C1 <= 2*n*M / S^2` proved on paper in `MANUSCRIPT.md` §4.1):**
  `C1 <= 15049192068599040 / 10000001000000025 = 1.50491905636799... < 1.504920 < 1.5050 < 1.5053` (Novikov et al. 2025, `arXiv:2506.13131`, `CITED`) `< 1.5098` (Matolcsi–Vinuesa 2010, `arXiv:0907.1379`, `CITED`).
  High-resolution exact integer step witness (`COMPUTED`, pure Python, `n = 77,760`; §4.1 continuum reduction on paper): `C1 <= 15047638252733026990080 / 9999999994000000000900 = 1.50476382617616... < 1.504763826177 < 1.504764`.
  Tighter published upper bounds remain `OPEN` gaps: Georgiev et al. (2025, `arXiv:2511.02864`, `1.5032`, `CITED`), Wang et al. / ThetaEvolve (2025, `arXiv:2511.23473`, `1.50314`, `CITED`), Yuksekgonul et al. (2026, `arXiv:2601.16175`, `< 1.5029`, `CITED`), and `EinsteinArena` (2026, `1.502745`, `CITED`).
- **Theorem 3 — Heilbronn's Problem in the Unit Square (`PROVED` in Lean 4.34.1 on the exact `[0, 10^12]^2` integer lattice, `n = 13`; $1 / (2 S^2)$ scaling on paper in `MANUSCRIPT.md` §5.1):**
  Lean certifies a 13-point configuration with `H_sq(13) >= 5403983333753125518533 / (2 * 10^23) = 0.027019916668765627592665 > 0.027019916668`, agreeing to within `3.46e-13` of the best-known refined Karpov–Friedman–Stead value `0.02701991666911110` (`CITED`) and exceeding P. Karpov's historical August 2011 initial coordinate bound `0.02701927224` (`CITED`). Surpassing `0.02701991666911110` remains `OPEN`.

## Bundle Contents (`12` Sealed Files)

- `MANUSCRIPT.md` — Self-contained manuscript, continuum reductions, exact 13-point table, evidence ledger, and 17 verified references
- `README.md` — This overview and offline verification guide
- `certificates/exact_certificates.json` — All 4 exact integer witnesses (zero floating-point entries)
- `lean/CheckReplay.lean` — Anti-spoofing `trustLevel = 0` kernel-replay verifier
- `lean/FlatLittlewoodFejerRiesz.lean` & `lean/FlatLittlewoodFejerRiesz_planted_fail.lean`
- `lean/AutocorrelationC1Certified.lean` & `lean/AutocorrelationC1Certified_planted_fail.lean`
- `lean/HeilbronnSquare13Certified.lean` & `lean/HeilbronnSquare13Certified_planted_fail.lean`
- `scripts/verify_bundle.py` — Standalone Python 3 standard-library + Lean 4.34.1 end-to-end verifier
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest over all 11 sealed payload files

## One-Command Offline Verification

From inside the unzipped `gcy-p34-littlewood-c1-unit-square-13-v1/` folder:

```bash
python -I scripts/verify_bundle.py
```

*(Requires pinned Lean `4.34.1`; pass `--lean /path/to/lean` if not in `~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/` or on `PATH`, or `--skip-lean` for the exact integer Python checks alone.)*

Expected final line: `ALL_BUNDLE_CHECKS_PASSED` (exit code `0`).
