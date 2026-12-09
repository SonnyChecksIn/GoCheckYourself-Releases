# Open Quantum Walks, Multi-Exit Routing Algebra, and Compactness Bridge (Bucket A)

- **Library ID:** `gcy-lean-quantum-v1`
- **Author:** Sonny
- **Domain:** Quantum Physics and Open Quantum Networks
- **Included Census Families:** `QUANT-3`, `QUANT-2`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **Status:** Staged offline — pending Zenodo release

## Overview

Clean-room Bucket A formal Lean 4 library covering open quantum walk capture, single-sink C2 closure, combination-lock invariant-subspace orthogonality, multi-exit exact routing algebra, and the 496-line Bridge compactness contraction proof bypassing Jordan blocks. Six standalone zero-Mathlib modules (IntegerCore, N8IntegerCertificates with 44 exact integer certificates, CompactChecker, CheckedAccess, ArithmeticFixtures, and CoreBaseline) compile live under Lean 4.34.1 with warnings as errors; the remaining modules are archival Mathlib formalizations with zero sorry, zero admit, and zero custom axioms.

## Deduplicated Archive Metrics (`COMPUTED`)

| Metric | Count |
|---|---:|
| Total sealed files in archive | 34 |
| Included `.lean` source files | 29 |
| Unique structural theorems and lemmas (namespace-normalized `UniqS`) | 392 |
| Unique structural theorems and lemmas (qualified `UniqQ`) | 402 |
| Total structural theorem/lemma declarations across included files | 411 |
| Locally live-compiled zero-Mathlib modules (`lean -DwarningAsError=true`) | 6 (57 declarations) |
| Heavy-decide zero-Mathlib modules (archival, zero Mathlib imports) | 0 |
| Archival Mathlib-dependent modules (`0 sorry`, `0 admit`, `0 custom axioms`) | 23 |
| `sorry` / `admit` / custom `axiom` / `native_decide` / `unsafe` / `implemented_by` / `partial` / `extern` | 0 / 0 / 0 / 0 / 0 / 0 / 0 / 0 |

## Compilation and Verification Honesty

- **Declared Toolchain and Mathlib Pin:** Lean 4.34.1 + Mathlib d13f23b723b8 (c2-closure/combination-lock archival snapshot built on v4.34.0-rc2 / Mathlib 85e3a25e006c; 6 modules compile standalone zero-Mathlib Lean 4.34.1)
- **Locally Live-Compiled Zero-Mathlib Modules (`PROVED` via local Lean 4.34.1 kernel):** 6 module(s) in this archive depend on zero Mathlib imports and compile cleanly offline with `lean -DwarningAsError=true` (zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `partial`, zero `extern`).
- **Archival Mathlib Modules (NOT recompiled locally without Mathlib `.olean` cache):** 23 module(s) import Mathlib (pin `d13f23b723b8 (and 85e3a25e006c for c2-closure/combination-lock)`, Lean `leanprover/lean4:v4.34.1 (and v4.34.0-rc2)`). Because no local Mathlib `.olean` cache is bundled inside this archive, those modules were NOT recompiled during offline archive sealing. Every archival module has been machine-verified to contain zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `ofReduceBool`, zero `skipKernelTC`, zero `unsafe`, zero `implemented_by`, zero `partial`, and zero `extern`, and matches `LIBRARY-INDEX.json` and `SHA256SUMS.txt` byte-for-byte.

## Explicit OPEN Boundaries and Non-Goals (`OPEN`)

Strictly public mathematical formalizations (Bucket A) only. Physical optical or quantum hardware realizations, switched or time-dependent control architectures, machine-checked Mathlib continuous-time multi-port improper-integral instantiation, independent Lake builds of the 23 archival Mathlib modules, and external specialist peer review remain strictly `OPEN` and outside this deposit.

## Optional Heavy Supplements and Companion Deposits

The 6 machine-generated T2 integer matrix-entry chunk files (76 generated chunk lemmas, 2.46 MB raw) and earlier uncompiled source drafts are excluded from this clean structural library. Strictly Bucket A public mathematics only: zero patent-flagged router designs, zero signed/gated/three-trim hardware constructions, and zero private research notes.

Bucket B hardware and patent-flagged items remain permanently excluded.

- **Companion Tier-1 Deposits:** `gcy-p69-quantum-network-routing-v1 (10.5281/zenodo.24632528)`
- **Related Deposits:** `gcy-p20-quantum-erasure-recovery-v1 (10.5281/zenodo.24631812)`, `paper-21 (portal report; Zenodo deposit pending)`

## Live-Compiled Zero-Mathlib Modules

- `lean/C2Closure/IntegerCore.lean` (0 declarations, `0 sorry`, `0 custom axioms`)
- `lean/C2Closure/N8IntegerCertificates.lean` (44 declarations, `0 sorry`, `0 custom axioms`)
- `lean/T2Evolution/Stage2a/ArithmeticFixtures.lean` (6 declarations, `0 sorry`, `0 custom axioms`)
- `lean/T2Evolution/Stage2a/CheckedAccess.lean` (1 declaration, `0 sorry`, `0 custom axioms`)
- `lean/T2Evolution/Stage2a/CompactChecker.lean` (6 declarations, `0 sorry`, `0 custom axioms`)
- `lean/T2Evolution/Stage2a/CoreBaseline.lean` (0 declarations, `0 sorry`, `0 custom axioms`)

## Standing on the Shoulders of Giants (`CITED`)

- P. L. Knight, M. B. Plenio, F. Caruso, A. W. Chin, A. Datta, S. F. Huelga (noise-assisted and dark-subspace open quantum transport)
- G. Lindblad (1976) and V. Gorini, A. Kossakowski, E. C. G. Sudarshan (1976), quantum dynamical semigroups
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
