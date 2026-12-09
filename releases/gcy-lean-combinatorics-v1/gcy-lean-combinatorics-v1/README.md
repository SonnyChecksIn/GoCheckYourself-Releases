# Covering-Array Extension Hardness, Erdős #1186 Density Core, and Symmetry Averaging (Lean 4 Formal Library)

- **Library ID:** `gcy-lean-combinatorics-v1`
- **Author:** Sonny
- **Domain:** Combinatorics and Discrete Complexity
- **Included Census Families:** `COMB-2`, `COMB-1`, `TOOL-1`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **Status:** Staged offline — pending Zenodo release

## Overview

Deduplicated structural Lean 4 library combining three combinatorics and discrete-complexity families: (1) 3-SAT to one-column covering-array extension reduction correctness (the NP-hardness gadget: `hub_extends_iff`, `satisfying_colour_splits`, `splitting_colour_satisfies`), monotone hypergraph duality, strength-t raising reductions, and polynomial padding/row-count bounds (`ArraysLean` including `LocalTests.lean`, `OneColumnExtension.lean`, `TransferChain/MartysColumn.lean` imported by `RowCount.lean`, `PaddingBound.lean`, and standalone zero-Mathlib `lean/ArraysLean/Rule.lean`; see companion live Tier-1 deposit `gcy-p71-covering-array-extension-v1`, `10.5281/zenodo.24632948`, for the complete NP-completeness argument); (2) the structural core of the Erdős #1186 `k = 4` van der Waerden density lower bound (`delta4_ge_of_windowMin`, conditional on the externally computed `WindowMin` hypothesis) and `Z_2` symmetry compression; and (3) the `CertifiedReductions` symmetry-averaging utility module documenting standard Reynolds, Maschke, and SDP invariance facts.

## Deduplicated Archive Metrics (`COMPUTED`)

| Metric | Count |
|---|---:|
| Total sealed files in archive | 51 |
| Included `.lean` source files | 46 |
| Unique structural theorems and lemmas (namespace-normalized `UniqS`) | 289 |
| Unique structural theorems and lemmas (qualified `UniqQ`) | 344 |
| Total structural theorem/lemma declarations across included files | 346 |
| Locally live-compiled zero-Mathlib modules (`lean -DwarningAsError=true`) | 1 (6 declarations) |
| Heavy-decide zero-Mathlib modules (archival, zero Mathlib imports) | 0 |
| Archival Mathlib-dependent modules (`0 sorry`, `0 admit`, `0 custom axioms`) | 45 (19 direct import, 26 transitive) |
| Declared external supplement imports (zero undeclared missing imports) | 155 |
| `sorry` / `admit` / custom `axiom` / `native_decide` / `unsafe` / `implemented_by` / `partial` / `extern` | 0 / 0 / 0 / 0 / 0 / 0 / 0 / 0 |

## Compilation and Verification Honesty

- **Declared Toolchain and Mathlib Pin:** Lean 4.34.1 + Mathlib d13f23b723b8 (Erdos #1186 Lemma B archival snapshot targets Lean v4.27.0; Rule.lean is standalone zero-Mathlib Lean 4.34.1)
- **Locally Live-Compiled Zero-Mathlib Modules (`PROVED` via local Lean 4.34.1 kernel):** 1 module (`lean/ArraysLean/Rule.lean`, 6 declarations) depends on zero Mathlib imports and compiles cleanly offline with `lean -DwarningAsError=true` (zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `partial`, zero `extern`).
- **Archival Mathlib-Dependent Modules (NOT recompiled locally without Mathlib `.olean` cache):** 45 modules depend on Mathlib (19 import Mathlib directly; 26 depend on Mathlib transitively; pin `d13f23b723b8` + Lean `v4.34.1`, with `Erdos1186/LemmaB` targeting Lean `v4.27.0`). Because no local Mathlib `.olean` cache is bundled inside this archive, those modules were NOT recompiled during offline archive sealing. Every module has been machine-verified to contain zero proof escapes and zero undeclared missing imports, and matches `LIBRARY-INDEX.json` and `SHA256SUMS.txt` byte-for-byte.
- **Conditional `WindowMin` Hypothesis Disclosure (`Erdos1186/LemmaB/Final.lean`):** The headline density theorems `delta4_ge_of_windowMin (hT : cert.WindowMin)` and `certSharp_value (hT : certSharp.WindowMin)` take `WindowMin` as an explicit hypothesis whose finite window minima are computed outside Lean rather than proved analytically inside Lean.
- **Archival Snapshot Trees Note:** `lean/OneColumnExtension/OneColumnExtension.lean` and `lean/TransferChain/MartysColumn.lean` preserve both namespace snapshots so `TransferChain/RowCount.lean` resolves `import MartysColumn` self-containedly without inflating `UniqS`.

## Explicit OPEN Boundaries and Non-Goals (`OPEN`)

NP membership, polynomial-time Turing-machine witnesses, and machine-model complexity bounds for one-column covering-array extension are NOT formalized in Lean (this library proves the 3-SAT to one-column-extension gadget reduction correctness only; see companion Tier-1 deposit `gcy-p71-covering-array-extension-v1`, `10.5281/zenodo.24632948`, for the complete complexity argument). Formalizing the externally computed `WindowMin` bounds inside Lean, exact asymptotic monochromatic 4-AP density `delta_4`, higher `k >= 5` van der Waerden density constants, independent Lake builds of the 45 archival Mathlib-dependent modules against their declared toolchains (plus the separated Erdős #1186 supplement for `Final.lean` and `SGE1186Final.lean`), and external specialist peer review remain strictly `OPEN`.

## Optional Heavy Supplements, External Imports, and Companion Deposits

The 180 machine-generated Erdős #1186 VdW/PSD row-data and weight-check supplement files (9,381 generated chunk lemmas, 1.58 MB raw; including the 155 external modules `CertRowA0..A12`, `CertRowB0..B12`, `SGE1186.MinustRow000..063`, `SGE1186.PlustRow000..063`, and `SGE1186.Weights` declared in `LIBRARY-INDEX.json`) are separated as a data supplement for the companion live Tier-1 Erdős #1186 report (`gcy-p70-erdos1186-delta4-v1`, `10.5281/zenodo.24632701`). Consequently, the final wrapper files `Erdos1186/LemmaB/Final.lean` (via `CertData.lean`) and `Erdos1186/Symmetry/SGE1186Final.lean` do not typecheck from this standalone archive alone without that companion supplement; all structural Lemma B, `VdwDefs`, `VdwLeaf0..7`, `Grid`, `SGBridge`, and `SGCentro` modules are included here. In COMB-2, `lean/TransferChain/MartysColumn.lean` is retained alongside `lean/OneColumnExtension/OneColumnExtension.lean` as the predecessor namespace snapshot imported by `lean/TransferChain/RowCount.lean` (deduplicated under `UniqS`).

| External Import Family | Modules | Category | Provenance |
|---|---:|---|---|
| `CertRowA0`..`CertRowA12`, `CertRowB0`..`CertRowB12` | 26 | `separated_heavy_supplement` | Erdős #1186 Lemma B row-chunk supplement (`gcy-p70-erdos1186-delta4-v1`, `10.5281/zenodo.24632701`) |
| `SGE1186.MinustRow000`..`063`, `SGE1186.PlustRow000`..`063` | 128 | `separated_heavy_supplement` | Erdős #1186 `Z_2`-symmetry PSD row-chunk supplement (`gcy-p70-erdos1186-delta4-v1`, `10.5281/zenodo.24632701`) |
| `SGE1186.Weights` | 1 | `separated_heavy_supplement` | Erdős #1186 `Z_2`-symmetry 128-weight positivity check file (`SGE1186/Weights.lean`, 13.4 KB) |

- **Companion Tier-1 Deposits:** `gcy-p70-erdos1186-delta4-v1 (10.5281/zenodo.24632701)`, `gcy-p71-covering-array-extension-v1 (10.5281/zenodo.24632948)`
- **Related Deposits:** `gcy-p35-covering-arrays-can4-v1 (10.5281/zenodo.24574179)`

## Live-Compiled Zero-Mathlib Modules

- `lean/ArraysLean/Rule.lean` (6 declarations, `0 sorry`, `0 custom axioms`)

## Standing on the Shoulders of Giants (`CITED`)

- Paul Erdos (Problem #1186 on k=4 van der Waerden density lower bounds)
- Carlos Toledo (Lemma B density-averaging approach for Erdos #1186)
- Snively and veljjanoski (Formal Conjectures Erdos #1186 problem statement infrastructure)
- Karin Gatermann and Pablo A. Parrilo (2004), symmetry groups, semidefinite programs, and sums of squares
- Charles J. Colbourn (covering-array theory and strength-t tables)
- Lean 4 and Mathlib community contributors

## Cryptographic Integrity Anchor and Independent Offline Verification

The published archive SHA-256 digest (recorded in the release metadata and `.sha256` sidecar) is the **root cryptographic integrity anchor** for this archive. Inside the unpacked folder, `SHA256SUMS.txt` pins the exact SHA-256 digest of every bundled file (including `LICENSE-CC-BY-4.0.txt`, `README.md`, `LIBRARY-INDEX.json`, `scripts/verify_library.py`, and every `.lean` source file), and `LIBRARY-INDEX.json` pins every `.lean` module's byte size, SHA-256 digest, declaration list, imports, declared external imports, and compilation tier.

Run the bundled zero-write pure-Python verifier from inside the unpacked library folder (`0` Python AST `assert` statements; safe under `python -O -I`):

```bash
python -O -I scripts/verify_library.py --skip-lean
```

To also live-compile every standalone zero-Mathlib module with `lean -DwarningAsError=true` inside a temporary build directory (resolving `lean` via `PATH`, an explicit executable path, `LEAN_BIN`, or auto-detection when omitted):

```bash
python -O -I scripts/verify_library.py --lean lean
```

To compile archival Mathlib-dependent modules independently, provision a Lake project pinned to the declared Lean toolchain and Mathlib commit above (and add the 155 separated Erdős #1186 row/weight supplement modules listed in `LIBRARY-INDEX.json` when compiling `Erdos1186/LemmaB/Final.lean` or `Erdos1186/Symmetry/SGE1186Final.lean`).
