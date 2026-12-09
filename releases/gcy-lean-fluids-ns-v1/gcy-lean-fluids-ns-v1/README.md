# 3D Navier–Stokes Clay 2000 Wording, Slab Reconstruction, Continuation, and Cell-Energy Library (Lean 4 Formal Library)

- **Library ID:** `gcy-lean-fluids-ns-v1`
- **Author:** Sonny
- **Domain:** Fluid Dynamics and Partial Differential Equations
- **Included Census Families:** `FLUID-1`
- **License:** Dual-licensed — Sonny's 333 original Lean 4 modules, documentation, and verifier are under Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`); `lean/Core/NSLemmas/ViscousEnergy.lean` (derived from `NavierStokes.PeriodicUniqueness`) is under the Apache License, Version 2.0 (`Apache-2.0`, see `LICENSE-APACHE-2.0.txt` and `NOTICE.txt`)
- **Status:** Staged offline — pending Zenodo release

## Overview

Companion Tier-2 Mathlib PDE library to the live zero-Mathlib Zenodo deposits `gcy-ns-clay2000-v1` (`10.5281/zenodo.24592416`) and `gcy-ns-type1-418-v1` (`10.5281/zenodo.24593291`). Contains Sonny's 334 deduplicated archival Lean 4 modules covering Clay 2000 statement readings, escape-from-rest series, slab reconstruction, continuation windows, Galilean mean identities, cell-energy and cell-face reductions, and periodic uniqueness checks (bundling 4 previously omitted local helper modules — `NSContinuation/WPrimeTests.lean`, `NSLemmas/CellTests.lean`, `PressurePositiveControl.lean`, and `RoadBProbe.lean` — while declaring 2 superseded duplicate-namespace legacy aliases and 29 external upstream Apache-2.0 imports). `BoundaryLogic.lean` and `Combine.lean` compile standalone zero-Mathlib live under Lean 4.34.1; the remaining 332 modules depend on Mathlib and carry zero proof escapes. Unforced 3D Navier-Stokes global existence and smoothness (Clay (A)/(B)) remain explicitly `OPEN`.

## Deduplicated Archive Metrics (`COMPUTED`)

| Metric | Count |
|---|---:|
| Total sealed files in archive | 341 |
| Included `.lean` source files | 334 (333 `CC-BY-4.0`, 1 `Apache-2.0`, 0 duplicate-hash copies) |
| Unique structural theorems and lemmas (namespace-normalized `UniqS`) | 2662 |
| Unique structural theorems and lemmas (qualified `UniqQ`) | 2734 |
| Total structural theorem/lemma declarations across included files | 3126 |
| Locally live-compiled zero-Mathlib modules (`lean -DwarningAsError=true`) | 2 (8 declarations) |
| Heavy-decide zero-Mathlib modules (archival, zero Mathlib imports) | 0 |
| Archival Mathlib-dependent modules (`0 sorry`, `0 admit`, `0 custom axioms`) | 332 (98 direct import, 234 transitive) |
| Declared external / alias imports (zero undeclared missing imports) | 31 (2 superseded legacy aliases + 29 upstream Apache-2.0) |
| Declared mixed-generation archival overlap pairs (zero undeclared closure collisions) | 5 |
| `sorry` / `admit` / custom `axiom` / `native_decide` / `unsafe` / `implemented_by` / `partial` / `extern` | 0 / 0 / 0 / 0 / 0 / 0 / 0 / 0 |

## Licensing and Provenance Notice

- **Sonny's Original Work (`CC-BY-4.0`, `LICENSE-CC-BY-4.0.txt`):** 333 of the 334 `.lean` files, plus `README.md`, `LIBRARY-INDEX.json`, `SHA256SUMS.txt`, and `scripts/verify_library.py`. Specifically, `lean/Core/AdditiveShear.lean`, `lean/Stragglers/NSLemmas/ReductionOneCell.lean`, and `lean/Stragglers/NSLemmas/PotentialExtension.lean` are Sonny's original proofs that cite or import upstream definitions without reproducing upstream code.
- **Apache-2.0 Derivative (`Apache-2.0`, `LICENSE-APACHE-2.0.txt` and `NOTICE.txt`):** `lean/Core/NSLemmas/ViscousEnergy.lean` is derived from `NavierStokes.PeriodicUniqueness` in OpenAI's `NavierStokesAndEuler` repository (commit `f9e8bc5b38b6e212696e8a30e3e91517af887bbd`, Apache-2.0), modified by Sonny to introduce an explicit viscosity parameter while keeping the exact spatial integration proof. Both the verbatim Apache License 2.0 text (`LICENSE-APACHE-2.0.txt`) and the required modification attribution (`NOTICE.txt`) ship at archive root.

## Compilation, Snapshot Trees, and Verification Honesty

- **Declared Toolchain and Mathlib Pin:** Lean 4.34.1 + Mathlib d13f23b723b8 (requires external upstream OpenAI NavierStokesAndEuler commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd plus the unbundled archival GCY Lean 4.34.1 compatibility overlay for 3 adapted files, and Formal Conjectures commit 8bf45ed70d48b2b2a501de9c00b26bfa38c573ee for the 29 upstream imports; BoundaryLogic and Combine compile standalone zero-Mathlib Lean 4.34.1)
- **Locally Live-Compiled Zero-Mathlib Modules (`PROVED` via local Lean 4.34.1 kernel):** 2 modules (`lean/Core/BoundaryLogic.lean` [7 declarations] and `lean/Core/Combine.lean` [1 declaration], 8 declarations total) depend on zero Mathlib imports and compile cleanly offline with `lean -DwarningAsError=true` (zero errors, zero warnings, zero proof escapes).
- **Archival Mathlib-Dependent Modules (NOT recompiled locally without Mathlib `.olean` cache and external upstream packages):** 332 modules depend on Mathlib (98 import Mathlib directly; 234 depend on Mathlib transitively; pin `d13f23b723b8`, Lean `leanprover/lean4:v4.34.1`) and external upstream packages listed below. Because neither a local Mathlib `.olean` cache nor third-party upstream repositories (nor the unbundled archival GCY Lean 4.34.1 compatibility overlay for `PeriodicCandidateReplay`, `PeriodicPaperTheorem`, and `R3.ComparatorBridge`) are bundled inside this archive, those 332 modules were NOT recompiled during offline archive sealing. Every bundled module has been machine-verified to contain zero proof escapes, zero byte-identical duplicate copies, zero undeclared missing imports, and zero undeclared closure collisions. Note: `lean/Core/ConvolutionBound.lean` sets `set_option backward.isDefEq.respectTransparency.types false`, which is a Lean 4 unification-transparency setting rather than a kernel soundness escape.
- **Archival Snapshot Trees and Parallel-Generation Notice:** This archive aggregates historical snapshot trees both across `lean/Core/` vs `lean/Stragglers/` and across parallel naming generations *within* `lean/Core/` and `lean/Core/JustCheckin/`. Specifically, `lean/Core/JustCheckin/A3Gate.lean`, `A3Statements.lean`, and `A3PressureBoundary.lean` mix legacy aliases (`B0Reuse`/`RestartArithmetic`, excluded here as byte-identical copies of `AxialReuse`/`A1Arithmetic`) and 4 parallel-generation pairs (`A1Duhamel`/`TensorDuhamel`, `A1Product`/`ShiftedProduct`, `A2Reconstruction`/`FieldReconstruction`, `A3Definitions`/`SlabDefinitions`), while `lean/Core/ReadingsCore.lean` pulls in both `FirstHit.lean` and `FirstHitShared.lean`. Those 4 mixed-generation umbrella wrappers are preserved as non-co-buildable archival snapshots rather than one flat co-imported Lake package; all 5 overlapping pairs are listed explicitly below and checked by `scripts/verify_library.py`.

## Explicit OPEN Boundaries and Non-Goals (`OPEN`)

Unforced 3D incompressible Navier-Stokes global existence and smoothness (Clay Millennium statements (A) and (B)), force-free finite-time blow-up, arbitrary-constant non-axisymmetric Type I exclusion, full downstream Lake compilation of the 332 archival Mathlib-dependent modules against Mathlib `d13f23b723b8` plus external upstream `NavierStokesAndEuler` (with the unbundled Lean 4.34.1 compatibility overlay for 3 adapted files) and Formal Conjectures, and external specialist peer review remain strictly `OPEN`.

## External Upstream Dependencies & Superseded Legacy Aliases (31 Declared; 0 Undeclared)

Cleanly separated from third-party upstream repositories: all 609 upstream `NavierStokes/*` files (539 periodic files and 70 `R3/*` files) from OpenAI's `NavierStokesAndEuler` repository (commit `f9e8bc5b38b6e212696e8a30e3e91517af887bbd`, Apache-2.0; native upstream pin Lean `v4.34.0-rc2` / Mathlib `85e3a25e006c`, with the GCY Lean `4.34.1` / Mathlib `d13f23b723b8` compatibility port for `PeriodicCandidateReplay`, `PeriodicPaperTheorem`, and `R3.ComparatorBridge` residing in the unbundled archival GCY compatibility overlay, not yet separately deposited on Zenodo) and the 2 Formal Conjectures comparator files (`FreshReference.lean` and `NavierStokes/ComparatorDefinitions.lean`, commit `8bf45ed70d48b2b2a501de9c00b26bfa38c573ee`, Copyright 2026 The Formal Conjectures Authors, Apache-2.0) are excluded from this archive. In addition, 2 superseded legacy module aliases (`JustCheckin.B0Reuse` -> `AxialReuse.lean`, `JustCheckin.RestartArithmetic` -> `A1Arithmetic.lean`) are excluded so no archive file carries a byte-identical duplicate copy; all 31 external/alias imports (2 aliases + 29 upstream Apache-2.0) and all 5 pre-existing mixed-generation archival overlap pairs are declared explicitly in `LIBRARY-INDEX.json` and the tables below. One bundled module (`lean/Core/NSLemmas/ViscousEnergy.lean`) is derived from `NavierStokes.PeriodicUniqueness` and ships under Apache-2.0 alongside `LICENSE-APACHE-2.0.txt` and `NOTICE.txt`; all other 333 bundled `.lean` modules are original works by Sonny under `CC-BY-4.0`. Unforced 3D Navier-Stokes global regularity remains strictly `OPEN`.

Exploratory private swirl/profile drafts and the incomplete 4-sorry averaging draft (`FLUID-2`) are excluded.

| Imported Module | Category | Provenance / Alias Mapping |
|---|---|---|
| `FreshReference` | `external_upstream_apache2` | Formal Conjectures project (FormalConjectures/Millenium/NavierStokes.lean, commit 8bf45ed70d48b2b2a501de9c00b26bfa38c573ee, Copyright 2026 The Formal Conjectures Authors, Apache-2.0; not bundled) |
| `JustCheckin.B0Reuse` | `renamed_module_alias` | Superseded legacy module alias identical byte-for-byte to bundled `lean/Core/JustCheckin/AxialReuse.lean` (excluded to prevent duplicate declaration clashes inside mixed-generation A3 wrappers) |
| `JustCheckin.RestartArithmetic` | `renamed_module_alias` | Superseded legacy module alias identical byte-for-byte to bundled `lean/Core/JustCheckin/A1Arithmetic.lean` (excluded to prevent duplicate declaration clashes inside mixed-generation A3 wrappers) |
| `NavierStokes.CandidateFromLimits` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.ComparatorBridge` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.ComparatorDefinitions` | `external_upstream_apache2` | Formal Conjectures project (FormalConjectures/Millenium/NavierStokes.lean, commit 8bf45ed70d48b2b2a501de9c00b26bfa38c573ee, Copyright 2026 The Formal Conjectures Authors, Apache-2.0; not bundled) |
| `NavierStokes.ComparatorR3Theorem` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.ComparatorTheorem` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.GenericEndpointExtension` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.MaximalLifespan` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.PeriodicCandidateReplay` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): extracted from upstream NavierStokes/R3/Theorem.lean in the unbundled archival GCY Lean 4.34.1 compatibility overlay (not yet separately deposited on Zenodo; Apache-2.0) |
| `NavierStokes.PeriodicIntegration` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.PeriodicPaperSupport` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.PeriodicPaperTheorem` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): adapted to import PeriodicCandidateReplay in the unbundled archival GCY Lean 4.34.1 compatibility overlay (not yet separately deposited on Zenodo; Apache-2.0) |
| `NavierStokes.PeriodicUniqueness` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.PeriodicViscosity` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.PeriodicViscosityUniqueness` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.ProblemStatement` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.R3.ActualCandidate` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.R3.CompactEnergy` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.R3.ComparatorBridge` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): adapted for Lean 4.34.1 / Mathlib d13f23b723b8 API compatibility in the unbundled archival GCY compatibility overlay (not yet separately deposited on Zenodo; upstream commit f9e8bc5b targets Lean v4.34.0-rc2 / Mathlib 85e3a25e006c; Apache-2.0) |
| `NavierStokes.R3.ParabolicCalculus` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.R3.ParabolicDefinitions` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.R3.PositiveTimeForce` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.R3.ProblemStatement` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.R3.Theorem` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.R3.ViscosityScaling` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.R3CompactCandidate` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.ReferencePath` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.ResidualRegularity` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |
| `NavierStokes.SpatialCurl` | `external_upstream_apache2` | OpenAI NavierStokesAndEuler (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0): verbatim upstream module (OpenAI NavierStokesAndEuler, Apache-2.0; not bundled) |

## Declared Mixed-Generation Archival Overlap Pairs (5 Declared; 0 Undeclared)

| Overlapping Bundled File Pair | Shared Public Decls | Affected Archival Wrapper(s) | Explanation |
|---|---:|---|---|
| `lean/Core/FirstHit.lean` <-> `lean/Core/FirstHitShared.lean` | `2` | `lean/Core/ReadingsCore.lean` | Parallel archival variants differing only in line 1 (`import BoundedWeights` vs `import ScalarBarriers`) within `lean/Core/ReadingsCore.lean`; `ReadingsCore.lean` is a non-co-buildable mixed-generation snapshot. |
| `lean/Core/JustCheckin/A1Duhamel.lean` <-> `lean/Core/JustCheckin/TensorDuhamel.lean` | `22` | `lean/Core/JustCheckin/A3Gate.lean`, `lean/Core/JustCheckin/A3PressureBoundary.lean`, `lean/Core/JustCheckin/A3Statements.lean` | Parallel naming-generation snapshots inside `lean/Core/JustCheckin/` (`A1*` vs `Tensor*` / `Restart*`) pulled together by mixed-generation archival wrappers `A3Gate`, `A3Statements`, `A3PressureBoundary`. |
| `lean/Core/JustCheckin/A1Product.lean` <-> `lean/Core/JustCheckin/ShiftedProduct.lean` | `4` | `lean/Core/JustCheckin/A3Gate.lean`, `lean/Core/JustCheckin/A3PressureBoundary.lean`, `lean/Core/JustCheckin/A3Statements.lean` | Parallel naming-generation snapshots inside `lean/Core/JustCheckin/` (`A1Product` vs `ShiftedProduct`) pulled together by mixed-generation archival wrappers `A3Gate`, `A3Statements`, `A3PressureBoundary`. |
| `lean/Core/JustCheckin/A2Reconstruction.lean` <-> `lean/Core/JustCheckin/FieldReconstruction.lean` | `81` | `lean/Core/JustCheckin/A3Gate.lean`, `lean/Core/JustCheckin/A3PressureBoundary.lean`, `lean/Core/JustCheckin/A3Statements.lean` | Parallel naming-generation snapshots inside `lean/Core/JustCheckin/` (`A2Reconstruction` vs `FieldReconstruction`) pulled together by mixed-generation archival wrappers `A3Gate`, `A3Statements`, `A3PressureBoundary`. |
| `lean/Core/JustCheckin/A3Definitions.lean` <-> `lean/Core/JustCheckin/SlabDefinitions.lean` | `57` | `lean/Core/JustCheckin/A3Gate.lean`, `lean/Core/JustCheckin/A3PressureBoundary.lean`, `lean/Core/JustCheckin/A3Statements.lean` | Parallel naming-generation snapshots inside `lean/Core/JustCheckin/` (`A3Definitions` vs `SlabDefinitions`) pulled together by mixed-generation archival wrappers `A3Gate`, `A3Statements`, `A3PressureBoundary`. |

- **Related Deposits:** `gcy-ns-clay2000-v1 (10.5281/zenodo.24592416)`, `gcy-ns-type1-418-v1 (10.5281/zenodo.24593291)`

## Live-Compiled Zero-Mathlib Modules

- `lean/Core/BoundaryLogic.lean` (7 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Core/Combine.lean` (1 declaration, `0 sorry`, `0 custom axioms`)

## Standing on the Shoulders of Giants (`CITED`)

- Charles L. Fefferman (2000), Clay Mathematics Institute Millennium Problem statement for 3D Navier-Stokes
- Terence Tao (2011), localization and forced-breakdown observations on periodic and Euclidean Navier-Stokes
- Jean Leray (1934) and Eberhard Hopf (1951), weak solutions and energy inequalities
- OpenAI NavierStokesAndEuler public Lean repository (commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0) — external upstream dependency for `NavierStokes/*` (periodic and `R3/*`) and the audited forced periodic construction; source of the single bundled Apache-2.0 derivative `lean/Core/NSLemmas/ViscousEnergy.lean`
- Formal Conjectures project contributors (commit 8bf45ed70d48b2b2a501de9c00b26bfa38c573ee, Apache-2.0; external upstream reference statement; not bundled)
- Lean 4 and Mathlib community contributors

## Cryptographic Integrity Anchor and Independent Offline Verification

The published archive SHA-256 digest (recorded in the release metadata and `.sha256` sidecar) is the **root cryptographic integrity anchor** for this archive. Inside the unpacked folder, `SHA256SUMS.txt` pins the exact SHA-256 digest of every bundled file (including `LICENSE-CC-BY-4.0.txt`, `LICENSE-APACHE-2.0.txt`, `NOTICE.txt`, `README.md`, `LIBRARY-INDEX.json`, `scripts/verify_library.py`, and every `.lean` source file), and `LIBRARY-INDEX.json` pins every `.lean` module's byte size, SHA-256 digest, license, declaration list, imports, declared external/alias imports, declared archival overlaps, and compilation tier.

Run the bundled zero-write pure-Python verifier from inside the unpacked library folder (`0` Python AST `assert` statements; safe under `python -O -I`):

```bash
python -O -I scripts/verify_library.py --skip-lean
```

To also live-compile every standalone zero-Mathlib module with `lean -DwarningAsError=true` inside a temporary build directory (resolving `lean` via `PATH`, an explicit executable path, `LEAN_BIN`, or auto-detection when omitted):

```bash
python -O -I scripts/verify_library.py --lean lean
```

To compile compatible archival Mathlib-dependent sub-trees independently, provision a Lake project pinned to Lean `v4.34.1`, Mathlib `d13f23b723b8`, Formal Conjectures commit `8bf45ed70d48b2b2a501de9c00b26bfa38c573ee`, and OpenAI `NavierStokesAndEuler` commit `f9e8bc5b38b6e212696e8a30e3e91517af887bbd` (applying the archival Lean `4.34.1` compatibility port for `PeriodicCandidateReplay`, `PeriodicPaperTheorem`, and `R3.ComparatorBridge`, or targeting upstream's native Lean `v4.34.0-rc2` / Mathlib `85e3a25e006c` toolchain).
