# Certified Exact Integer-Lattice Upper Bounds for the Min-to-Max Distance Ratio Problem (3D $n = 14$ and 2D $n = 16$)

**Author:** Sonny  
**Date:** 2026-11-26 (UTC)  
**Series:** `Go Check Yourself` (`GCY-1`)  
**Archive:** `gcy-p18-distance-ratio-3d14-2d16-v1.zip`

## Summary of Exact, Machine-Checked Lean 4.34.1 Certificates

| Instance | Pairs | Certified Squared Ratio $R_d = d_{\max}^2 / d_{\min}^2$ (`PROVED`, Lean 4.34.1) | Certified Square-Root Ratio $\rho_d = d_{\max} / d_{\min}$ (`PROVED`, Lean + Prop. 2.2) | Literature Context & Secondary Benchmarks (`CITED`) | Lean 4.34.1 Theorem |
|---|---:|---|---|---|---|
| **3D, $n = 14$** | $91$ | `1000000000001944382221889 / 240050882648986211987529` $= 4.165783474598557588\ldots < 4.1657834746$ | $< 2.0410251039$ | 2026 float64: `4.1657834746` (AdaEvolve, Wu et al. Table A11 — matches ceiling), `4.1657820926` (HeurEvo, Wu et al. Table A11, lower uncertified); secondary comparisons: `4.165783989` (Berthold / FICO June 2025), `4.165849767` (Novikov/Georgiev 2025), `4.168` (Cantrell 2009) | `MinMaxDistCertified.dist_3d_14_certified_ub` & `dist_3d_14_sqrt_ub_sq` |
| **2D, $n = 16$** | $120$ | `1000000000001114328323061 / 77584154146925121269417` $= 12.889229907789710010\ldots < 12.889229908$ | $< 3.5901573654$ | 2026 float64: `12.889229907717521` (Together-AI/CHRONOS on EinsteinArena, displayed `12.8892299` live / `12.889230` Together AI README), `12.8892299077` (AdaEvolve), `12.8892291072` (HeurEvo, lower uncertified); secondary comparisons: `12.88924` (Berthold et al. Jan 2026 Table 1), `12.889246743` (Berthold / FICO June 2025), `12.889266112` (Novikov/Georgiev 2025), `12.890` (Cantrell 2009) | `MinMaxDistCertified.dist_2d_16_certified_ub` & `dist_2d_16_sqrt_ub_sq` |

All numerical upper bounds are rounded strictly **UP** (outward-sound for minimization). Integer-lattice bounds are `PROVED (Lean 4.34.1 kernel)`; the real-number embedding and square-root monotonicity steps are `PROVED (paper, elementary)` in Section 2 of `DISTANCE-RATIO-3D14-2D16.md`. Exact optimal values $R_3(14)$, $R_2(16)$ and formal certification below `4.1657834746` / `12.889229908` remain **`OPEN`**.

## Contents (`8` Sealed Files)

- `DISTANCE-RATIO-3D14-2D16.md` — Self-contained mathematical write-up, similarity invariance and elementary paper real-analysis bridges (Propositions 2.1–2.2), explicit integer coordinate tables, evidence ledger, and 14 references.
- `README.md` & `SHA256SUMS.txt` — Quick-start summary and SHA-256 manifest covering all `7` sealed payload files.
- `certificates/minmax_dist_exact_certificates.json` — Exact zero-float integer witnesses, squared/square-root ceilings, verified reference rationals, and active-set metadata.
- `lean/MinMaxDistanceRatioCertified.lean` — Standalone zero-Mathlib Lean `4.34.1` formalization (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`).
- `lean/MinMaxDistanceRatioCertified_planted_fail.lean` — Paired Lean negative controls (`4/4` 1-ULP tightened bounds refuted by kernel `decide`, `exit = 1`).
- `lean/CheckReplay.lean` — Standalone zero-Mathlib `trustLevel = 0` kernel-replay verifier (`108` constants, `25/25` targets, axioms $\subseteq [\text{propext}]$, `0` `Classical.choice`, `0` `Quot.sound`).
- `scripts/verify_bundle.py` — Zero-dependency Python 3 stdlib + pinned Lean `4.34.1` verifier (explicit `VerificationError` raises safe under `python -O -I`, exact `7`-file manifest + `0` extra files check, JSON/Lean/Manuscript parity check, `6/6` genuine Python planted negative controls, and full Lean replay).

## One-Command Offline Verification

Run from inside the unzipped `gcy-p18-distance-ratio-3d14-2d16-v1/` folder:

```bash
python -I scripts/verify_bundle.py
```

Requirements: Python 3.10+ (standard library only) and Lean `4.34.1` (`lean` in `~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/`, on `PATH`, or passed via `--lean /path/to/lean`). Expected final line: `ALL_BUNDLE_CHECKS_PASSED` (exit code `0`).
