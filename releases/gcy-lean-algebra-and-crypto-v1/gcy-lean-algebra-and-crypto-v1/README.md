# Zero-Mathlib FIPS 180-4 SHA-256 Reductions, Sparse-Polynomial Hitting Sets, Zarankiewicz Certificates, and Brent FMM Checks (Lean 4 Formal Library)

- **Library ID:** `gcy-lean-algebra-and-crypto-v1`
- **Author:** Sonny
- **Domain:** Algebra, Finite Geometry, and Formal Verification
- **Included Census Families:** `CRYPTO-1`, `ALG-1`, `ALG-2`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **Status:** Staged offline — pending Zenodo release

## Overview

Clean-room formal Lean 4 library pairing a complete live-compiled zero-Mathlib FIPS 180-4 SHA-256 reference evaluation and total bit-string reduction from acyclic NAND CircuitSAT (0 Classical.choice, propext + Quot.sound only, explicit 72L^2 + L + 1000 length bound) with live-compiled zero-Mathlib Zarankiewicz K_{3,3}-free incidence certificates (F2_3, F2_4, Z_16_18_137, Z_18_18_150), sparse-polynomial hitting-set characteristic classifications (Hits K iff p = 0 or 13 <= p; 6th-point grid minima), and the GCY.FMM Brent-equation formal verification suite checking published fast matrix multiplication schemes from the literature. All legacy 15 October headers and namespace prefixes have been cleanly scrubbed.

## Deduplicated Archive Metrics (`COMPUTED`)

| Metric | Count |
|---|---:|
| Total sealed files in archive | 120 |
| Included `.lean` source files | 115 |
| Unique structural theorems and lemmas (namespace-normalized `UniqS`) | 327 |
| Unique structural theorems and lemmas (qualified `UniqQ`) | 395 |
| Total structural theorem/lemma declarations across included files | 446 |
| Locally live-compiled zero-Mathlib modules (`lean -DwarningAsError=true`) | 26 (177 declarations) |
| Heavy-decide zero-Mathlib modules (archival, zero Mathlib imports) | 3 |
| Archival Mathlib-dependent modules (`0 sorry`, `0 admit`, `0 custom axioms`) | 86 |
| `sorry` / `admit` / custom `axiom` / `native_decide` / `unsafe` / `implemented_by` / `partial` / `extern` | 0 / 0 / 0 / 0 / 0 / 0 / 0 / 0 |

## Compilation and Verification Honesty

- **Declared Toolchain and Mathlib Pin:** Zero-Mathlib Lean 4.34.1 (26 modules live-compiled with -DwarningAsError=true, including the full 19-module FIPS 180-4 SHA-256 + NAND CircuitSAT chain and all 4 Zarankiewicz K_{3,3}-free certificates) + archival Mathlib modules (P02/P03 hitting sets and GCY.FMM Brent-equation checks)
- **Locally Live-Compiled Zero-Mathlib Modules (`PROVED` via local Lean 4.34.1 kernel):** 26 module(s) in this archive depend on zero Mathlib imports and compile cleanly offline with `lean -DwarningAsError=true` (zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `partial`, zero `extern`).
- **Archival Mathlib Modules (NOT recompiled locally without Mathlib `.olean` cache):** 86 module(s) import Mathlib (pin `d13f23b723b8 (for archival Mathlib modules)`, Lean `leanprover/lean4:v4.34.1`). Because no local Mathlib `.olean` cache is bundled inside this archive, those modules were NOT recompiled during offline archive sealing. Every archival module has been machine-verified to contain zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `ofReduceBool`, zero `skipKernelTC`, zero `unsafe`, zero `implemented_by`, zero `partial`, and zero `extern`, and matches `LIBRARY-INDEX.json` and `SHA256SUMS.txt` byte-for-byte.
- **Heavy-Decide Zero-Mathlib Modules:** `lean/HittingSetsZeroM/Hitting.lean`, `lean/HittingSetsZeroM/P02IntegerData.lean`, `lean/HittingSetsZeroM/P02v2.lean` import no Mathlib modules but invoke large finite kernel reductions (>60 s per file) and are left outside the default quick `--lean` sweep so replay stays practical.

## Explicit OPEN Boundaries and Non-Goals (`OPEN`)

Explicit Turing-machine polynomial-time witnesses for the SHA-256 reduction, independent Lake compilation of the 86 archival Mathlib modules (`leanprover/lean4:v4.34.1`, Mathlib commit `d13f23b723b8`), and external specialist peer review remain strictly `OPEN`.

## Optional Heavy Supplements and Companion Deposits

Includes 26 live-compiled zero-Mathlib Lean 4.34.1 modules (full 19-module SHA-256 + NAND CircuitSAT reduction using only propext and Quot.sound with zero Classical.choice, 4 Zarankiewicz K_{3,3}-free incidence certificates, HittingCore, LowerLimits, and P02IntegerGcdData), 3 heavy-decide zero-Mathlib hitting-set modules (Hitting.lean, P02v2.lean, P02IntegerData.lean), plus archival Mathlib modules for P02/P03 sparse-polynomial hitting sets and the GCY.FMM Brent-equation verification suite (refactored cleanly from legacy namespace headers; planted damaged-scheme controls and generated P03 split chunks are omitted from the theorem tree). Turing-machine polynomial-time witnesses for the SHA-256 reduction remain explicitly OPEN.

## Live-Compiled Zero-Mathlib Modules

- `lean/HittingSetsZeroM/HittingCore.lean` (15 declarations, `0 sorry`, `0 custom axioms`)
- `lean/HittingSetsZeroM/LowerLimits.lean` (18 declarations, `0 sorry`, `0 custom axioms`)
- `lean/HittingSetsZeroM/P02IntegerGcdData.lean` (7 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/BooleanLayer.lean` (25 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/CircuitEvaluation.lean` (4 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/CircuitReduction.lean` (8 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/CodecBase.lean` (8 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/ControlFacts.lean` (6 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/Discharged.lean` (3 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/Encoding.lean` (13 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/EncodingFaithful.lean` (11 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/Main.lean` (1 declaration, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/NistOneProof.lean` (1 declaration, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/NistTwoProof.lean` (1 declaration, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/NistVectors.lean` (0 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/NumericView.lean` (8 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/RowFF.lean` (1 declaration, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/RowFT.lean` (1 declaration, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/RowTF.lean` (1 declaration, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/RowTT.lean` (1 declaration, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/ShaReference.lean` (0 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Sha256/SourceCodec.lean` (10 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Zarankiewicz/F2_3.lean` (8 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Zarankiewicz/F2_4.lean` (8 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Zarankiewicz/Z_16_18_137_v1_block_rebuild.lean` (9 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Zarankiewicz/Z_18_18_150_v1_block_rebuild.lean` (9 declarations, `0 sorry`, `0 custom axioms`)

## Standing on the Shoulders of Giants (`CITED`)

- NIST FIPS 180-4 Secure Hash Standard (SHA-256 specification and test vectors)
- Kazimierz Zarankiewicz (1951) and KST extremal bipartite-graph incidence theory
- Volker Strassen (1969), Julian D. Laderman (1976), Nicolas T. Courtois, Gregory V. Bard, and Daniel Hulme (2011), Alhussein Fawzi et al. (2022), and Novikov et al. / Georgiev et al. (2025, AlphaEvolve) — published matrix-multiplication schemes formally checked by the GCY.FMM Brent verifier
- Lean 4 and Mathlib community contributors

## Cryptographic Integrity Anchor and Independent Offline Verification

The published archive SHA-256 digest (recorded in the release metadata and `.sha256` sidecar) is the **root cryptographic integrity anchor** for this archive. Inside the unpacked folder, `SHA256SUMS.txt` pins the exact SHA-256 digest of every bundled file (including `LICENSE-CC-BY-4.0.txt`, `README.md`, `LIBRARY-INDEX.json`, `scripts/verify_library.py`, and every `.lean` source file), and `LIBRARY-INDEX.json` pins every `.lean` module's byte size, SHA-256 digest, declaration list, and compilation tier.

Run the bundled zero-write pure-Python verifier from inside the unpacked library folder (`0` Python AST `assert` statements; safe under `python -O -I`):

```bash
python -O -I scripts/verify_library.py --skip-lean
```

To also live-compile every standalone zero-Mathlib module with `lean -DwarningAsError=true` inside a temporary build directory (resolving `lean` via `PATH`, an explicit executable path, `LEAN_BIN`, or auto-detection when omitted):

```bash
python -O -I scripts/verify_library.py --lean lean
```

To compile archival Mathlib modules independently, provision a Lake project pinned to the declared Lean toolchain and Mathlib commit above (plus any external upstream dependency noted in this file).
