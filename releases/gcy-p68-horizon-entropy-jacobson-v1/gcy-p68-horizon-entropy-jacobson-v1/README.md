# Direction-Dependent Horizon Entropy and Jacobson's Thermodynamic Derivation

**Author:** Sonny  
**License:** CC-BY-4.0  
**Community:** Go Check Yourself  
**Bundle ID:** `gcy-p68-horizon-entropy-jacobson-v1` (Release Candidate 1)

## Overview

This self-contained verification archive accompanies `MANUSCRIPT.md` and tests whether direction-dependent horizon entropy density $\eta(n)$ ($n \in S^2$) in a local Lorentz frame is compatible with Jacobson's local Clausius derivation of Einstein's field equation.

Every major result is classified explicitly by evidence status (`PROVED`, `COMPUTED`, `CITED`, `UNDECIDED`, or `OPEN`):

- **Machine-checked algebra in zero-Mathlib Lean 4.34.1 (`lean/HorizonAlgebra.lean`, `PROVED`):** 20 theorems replayed at kernel `trustLevel := 0` (`lean/CheckReplay.lean`) with `0 sorry`, `0 admit`, `0 native_decide`, `0 Classical.choice`, and pinned SHA-256 hashes of both target theorem types and every local helper definition body. Includes the concrete ordered rational field witness `Q`, product-only Clausius dependence and boost-rescaling cancellation (Theorem 1a–1b), exact null-cone metric kernel characterization (Theorem 1c), single-state resting-dust anisotropic counterexample (Theorem 1d), the 52-point rational unit-sphere proof of the Multiplier Rigidity Core Lemma over any characteristic-zero field (Theorem 2, denominators in $\{1, 3, 7, 9\}$), frozen-frame reciprocal compensation (Theorem 3), flat-vacuum entropy-transport failure and the entropy-stationary $-3/2$ identity (Theorem 6), two-channel second-law cycle obstruction and compensation invariance (Theorem 7), conical-defect replica normalization (Theorem 8), the species-compensation ratio iff criterion, and the Wilson-Dirac corner doubler mass positivity lemma.
- **Planted Lean negative controls (`lean/*_planted_fail.lean`):** Three false propositions (corrupted 52-point sphere certificate weight, unequal two-species ratio equality, and reversed cold-to-hot second-law cycle sign) verified to fail compilation under Lean 4.34.1 with expected diagnostic messages.
- **Zero-dependency pure Python 3 standard-library verifier (`scripts/verify_bundle.py`):** Recomputes exact rational `Fraction` sphere linear combinations, $H_2$ multiplier rank (`8` of `9` for degree $\le 2$; `24` of `25` for degree $\le 4$), moving-dust velocity span (rank `9`), dynamical-frame jet obstruction (`63` of `70` independent second-derivative jet components leaving $H_2$, with $\epsilon = 0$ and Brans–Dicke controls), live Gauss-AGM elliptic-integral area-law ratios and Jacobi symmetric Peschel cross-checks, live 92-node cubic-spline 3+1D mode-by-mode accounting (`modes3d`), sub-threshold Unruh–DeWitt $\tanh\eta_r^* = 2/\pi$ checks, lattice/random-network/species/Wilson-$r$ consistency checks, manuscript/README parity, and 12+ built-in planted Python negative controls—making zero writes inside the unpacked bundle directory.

## Open Walls and Explicit Non-Goals

The following questions remain explicitly **`OPEN`** (or **`UNDECIDED`**) and are not claimed as settled:

- **Microscopic origin of the $1/4$ factor (`OPEN`):** Theorem 8 proves only the algebraic replica-derivative cancellation once $I'_E(1) = I_{\mathrm{reg}} + A/(4G_{\mathrm{ren}})$ is given.
- **Regulator-independent spin-only anisotropy fingerprint (`OPEN`):** Varying the Wilson fermion parameter $r \in [0.5, 2.0]$ at $m = 0.1$ shifts the Dirac axis entropy density by $2.543\times$ (2+1D) and $3.865\times$ (3+1D) and reverses the sign of the 3+1D $(1,1,0)/(1,0,0)$ Dirac-minus-scalar gap (from $-0.006861$ at $r = 0.5$ to $+0.005351$ at $r = 1.0$).
- **Nearest-neighbor mode-by-mode partial cancellation (`UNDECIDED` / `OPEN`):** Tilted 2+1D angles yield $f \approx 0.35\text{--}0.45 \pm 0.2$ (`UNDECIDED`), the $85.5\text{--}88.3\%$ 3+1D cancellation drops to $0.2 \pm 0.1$ on an isotropic-$k^4$ next-neighbor control grid (with a null velocity model already giving $53.7\text{--}62.9\%$), and any physical Clausius temperature interpretation remains `OPEN`.
- **Derivative-dependent Wald entropy, frame-coupled matter backreaction, jittered cubic oscillations, and fresh $L = 16$ random-network replay (`OPEN`).**

## Offline Verification Commands

All checks run completely offline with standard Python 3 (zero third-party Python packages required) and Lean 4.34.1:

```bash
# Full end-to-end verification (SHA256SUMS + Lean 4.34.1 compile/replay/controls + pure-stdlib math & data gates)
python3 -O -I scripts/verify_bundle.py --lean /path/to/lean

# Pure Python stdlib verification only (no Lean toolchain required)
python3 -O -I scripts/verify_bundle.py --skip-lean --exact-stdlib

# Lean 4.34.1 kernel replay and planted negative controls only
python3 -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```

**Measured verification runtimes:** Pure-stdlib mode (`--skip-lean --exact-stdlib`) completes in ~0.5 s; full live Lean 4.34.1 verification (compile + `trustLevel := 0` kernel replay + 3 planted Lean negative controls + all Python gates) completes in ~38 s on a standard desktop CPU.

## Cryptographic Integrity Root Anchor

`SHA256SUMS.txt` provides 1-to-1 SHA-256 verification of every file inside the unpacked directory tree (excluding `SHA256SUMS.txt` itself) to detect accidental corruption. Because `SHA256SUMS.txt` lives inside the archive, the external release archive SHA-256 digest published in the accompanying Zenodo deposit metadata serves as the root cryptographic integrity anchor against end-to-end tampering.

## Bundle Contents

- `MANUSCRIPT.md` — Full monograph (Sections 1–9, Evidence Ledger, Formal-to-Informal Bridge, Open Walls, References).
- `README.md` — Offline verification guide, scope summary, and manifest.
- `LICENSE-CC-BY-4.0.txt` — Creative Commons Attribution 4.0 International license text.
- `SHA256SUMS.txt` — Deterministic SHA-256 checksum manifest (1-to-1 with all archive files).
- `lean/HorizonAlgebra.lean` — Standalone zero-Mathlib Lean 4.34.1 proof suite (20 theorems).
- `lean/CheckReplay.lean` — `trustLevel := 0` kernel-replay and `Expr` type/helper-definition fingerprint tool.
- `lean/CoreLemma_planted_fail.lean` — Planted Lean negative control (corrupted 52-point certificate weight).
- `lean/SpeciesRatio_planted_fail.lean` — Planted Lean negative control (unequal species ratios).
- `lean/Cycle_planted_fail.lean` — Planted Lean negative control (reversed second-law cycle sign).
- `data/core_lemma_52pt_cert.json` — Exact 52 rational unit-sphere points ($d \in \{1,3,7,9\}$) and 8 cleared-integer linear-combination certificates.
- `data/lattice_2d_3d_tables.json` — 2+1D (14 angles) and 3+1D (5 planes) free-scalar area-law, mass-term, modular-slope, Poisson–Delaunay random-network, and jitter tables.
- `data/modes3d_accounting.json` — 92-node exact modular-slope table `s1_table_main` and 3+1D reduced, massless, null-model, and control-grid accounting results.
- `data/detector_2d_3d.json` — 2+1D and 3+1D Unruh–DeWitt sub-threshold, threshold, windowed, and supra-threshold Cherenkov tables.
- `data/species_wilson_r.json` — Wilson-Dirac vs scalar $r = 1$ comparison, T2 random-network plateau, and Wilson-$r \in [0.5, 2.0]$ regulator sensitivity scan.
- `scripts/verify_bundle.py` — Pure Python 3 standard-library offline verifier (`0` AST `assert` statements, `0` writes inside unpacked bundle).
