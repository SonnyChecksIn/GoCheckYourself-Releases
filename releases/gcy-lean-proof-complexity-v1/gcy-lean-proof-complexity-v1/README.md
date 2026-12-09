# Extended Nullstellensatz and Algebraic Proof Complexity Foundations (Lean 4 Formal Library)

- **Library ID:** `gcy-lean-proof-complexity-v1`
- **Author:** Sonny
- **Domain:** Proof Complexity
- **Included Census Families:** `COMP-1A`, `COMP-2`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **Status:** Staged offline — pending Zenodo release

## Overview

Deduplicated structural Lean 4 library covering Extended Nullstellensatz over `F_2` (Theorem A degree-5 floor, Theorem C2 two-bit preservation, Theorem I Column Theorem at every budget `D`, Theorem G completion floor, Theorem P and Corollary P2 product survival, `Rung1` exact PHP families, `U56` one-block shift, the nanoda-checked `Pvnp` rank-floor and pair-survival modules, and the full 10-file structural `PHP_8` checker, trie, soundness, symmetry, and lane core in `lean/Php8/`), together with supporting October circuit, subsystem-closure, and table-design modules. Six duplicate copies of the shared `TheoremI` base tree have been consolidated into one canonical `lean/TheoremI/` tree, and planted negative controls are excluded from the theorem source tree.

## Deduplicated Archive Metrics (`COMPUTED`)

| Metric | Count |
|---|---:|
| Total sealed files in archive | 140 |
| Included `.lean` source files | 135 |
| Unique structural theorems and lemmas (namespace-normalized `UniqS`) | 1726 |
| Unique structural theorems and lemmas (qualified `UniqQ`) | 1745 |
| Total structural theorem/lemma declarations across included files | 1781 |
| Locally live-compiled zero-Mathlib modules (`lean -DwarningAsError=true`) | 2 (9 declarations) |
| Heavy-decide zero-Mathlib modules (archival, zero Mathlib imports) | 0 |
| Archival Mathlib-dependent modules (`0 sorry`, `0 admit`, `0 custom axioms`) | 133 (66 direct import, 67 transitive) |
| Declared external supplement / archival imports (zero undeclared missing imports) | 66 |
| `sorry` / `admit` / custom `axiom` / `native_decide` / `unsafe` / `implemented_by` / `partial` / `extern` | 0 / 0 / 0 / 0 / 0 / 0 / 0 / 0 |

## Compilation, Snapshot Trees, and Verification Honesty

- **Declared Toolchain and Mathlib Pin:** Lean 4.34.1 + Mathlib d13f23b723b8 (plus 2 standalone zero-Mathlib modules: TableDesigns and Php8/PTrie)
- **Locally Live-Compiled Zero-Mathlib Modules (`PROVED` via local Lean 4.34.1 kernel):** 2 modules (`lean/Components/TableDesigns.lean` [9 declarations] and `lean/Php8/PTrie.lean` [0 declarations; defines the `PTrie` pigeon-byte trie and `PTrie.lookup`]) depend on zero Mathlib imports and compile cleanly offline with `lean -DwarningAsError=true` (zero errors, zero warnings, zero proof escapes).
- **Archival Mathlib-Dependent Modules (NOT recompiled locally without Mathlib `.olean` cache):** 133 modules depend on Mathlib (66 import Mathlib directly; 67 depend on Mathlib transitively; pin `d13f23b723b8`, Lean `leanprover/lean4:v4.34.1`). Because no local Mathlib `.olean` cache is bundled inside this archive, those 133 modules were NOT recompiled during offline archive sealing. Every bundled module has been machine-verified to contain zero proof escapes and zero undeclared missing imports, and matches `LIBRARY-INDEX.json` and `SHA256SUMS.txt` byte-for-byte.
- **Archival Snapshot Trees and Standalone Filenames Notice:** The subdirectories `lean/TheoremA/`, `lean/TheoremG/`, `lean/TheoremP/`, `lean/TwoBit/`, `lean/Rung1/`, `lean/U56/`, `lean/Pvnp/`, `lean/Php8/`, `lean/Components/Writer001/`, and `lean/Components/Writer002/` are separate archival snapshot trees rather than one flat Lake root imported simultaneously (6 qualified names, such as `ENS.subst_X`, `ENS.prod_Xv`, and `ENS.le_foldr_max`, carry distinct signatures across trees). In addition, `lean/Components/Writer001/0NN-*.lean` files retain their archival numeric-prefixed filenames and are intended to be built standalone rather than via Lean `import` statements.

## Explicit OPEN Boundaries and Non-Goals (`OPEN`)

Unconditional `P ≠ NP`, general `AC^0[2]`-Frege lower bounds, independent Lake recompilation of the 133 archival Mathlib-dependent modules with upstream Mathlib `d13f23b723b8` (plus the separated `PHP_8` heavy certificate supplement for `Php8/Main.lean`, `Php8/Lane.lean`, and `Php8/Inv2.lean`), and external specialist peer review remain strictly `OPEN`.

## Optional Heavy Supplements, External Imports, and Companion Deposits

The 10 compact structural PHP_8 modules (`lean/Php8/PTrie.lean` [live-compiled zero-Mathlib], `PseudoP.lean` [defining `Enc.checkPseudoP` and `checkPseudoP_sound`], `Base.lean` [defining `php8Base`], `Perm.lean`, `TrieSound.lean`, `Sym.lean`, `Inv2.lean`, `LaneLemmas.lean`, `Lane.lean`, and `Main.lean`) are all bundled here so every definition, checker predicate, and soundness proof is directly inspectable. The 4,670 machine-generated PHP_8 lane L6 chunk, trie, and aggregator files (314,928 generated chunk lemmas, 145.18 MB raw) remain separated as an optional heavy certificate supplement so this structural archive stays compact — specifically, the 65 PHP_8 external imports declared in `LIBRARY-INDEX.json` are `Php8.BaseAll` (11.84 MB, 90,493 lines, 29,908 generated chunk-joining lemmas over 759 `ChkB_*` chunks), `Php8.BaseReps` (1.20 MB, 10,139 lines, 3,327 generated chunk-joining lemmas over 88 `ChkB_*` chunks), 32 `Php8.Chk_*` translate-check wrappers, and 31 `Php8.InvQ_0..30` trie-invariance chunks. In addition, `lean/Components/BridgeCore.lean` imports `InitialDegree` from the cloud-archived October exploratory workspace (`2026-10-22-all-lines-001`), declared explicitly in `LIBRARY-INDEX.json`.

| External Imported Module(s) | Count | Category | Source & Provenance |
|---|---:|---|---|
| `Php8.BaseAll` | 1 | `separated_heavy_supplement` | Generated chunk-joining aggregator (`11.84 MB`, `90,493` lines, `29,908` lemmas over `759` `ChkB_*` chunks + `Php8.Ell`) |
| `Php8.BaseReps` | 1 | `separated_heavy_supplement` | Generated representative chunk aggregator (`1.20 MB`, `10,139` lines, `3,327` lemmas over `88` `ChkB_*` chunks + `Php8.Ell`) |
| `Php8.Chk_*` (`0`..`8` in `Main`; `0`, `9`..`207` step 9 in `Lane`) | 32 | `separated_heavy_supplement` | Machine-generated translate-check wrappers in the separated `145.18 MB` `PHP_8` lane L6 supplement |
| `Php8.InvQ_0`..`Php8.InvQ_30` | 31 | `separated_heavy_supplement` | Machine-generated trie-invariance chunk files aggregated by `lean/Php8/Inv2.lean` |
| `InitialDegree` | 1 | `cloud_archived_exploratory` | Cloud-archived October exploratory folder `2026-10-22-all-lines-001` (imported by `lean/Components/BridgeCore.lean`) |

- **Companion Tier-1 Deposits:** `gcy-p72-ens-foundations-f2-v1 (10.5281/zenodo.24633099)`
- **Related Deposits:** `gcy-ens-count3-v1 (10.5281/zenodo.24592841)`

## Live-Compiled Zero-Mathlib Modules

- `lean/Components/TableDesigns.lean` (9 declarations, `0 sorry`, `0 custom axioms`)
- `lean/Php8/PTrie.lean` (0 declarations; `PTrie` inductive and `lookup` definition, `0 sorry`, `0 custom axioms`)

## Standing on the Shoulders of Giants (`CITED`)

- Alexander Razborov (1998), lower bounds for the Polynomial Calculus and pigeonhole principle
- Samuel R. Buss (1998), algebraic proof systems and Nullstellensatz degree bounds
- Jan Krajicek (2023), proof complexity and Extended Nullstellensatz formulations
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

To compile archival Mathlib-dependent sub-trees independently, provision a Lake project pinned to Lean `v4.34.1` and Mathlib `d13f23b723b8` (adding the separated `PHP_8` heavy certificate supplement when compiling `Php8/Main.lean`, `Php8/Lane.lean`, or `Php8/Inv2.lean`).
