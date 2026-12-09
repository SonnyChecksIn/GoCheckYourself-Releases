# gcy-freedman-recognition-audit-v1.1.4

Independent audit and three-kernel-checker verification receipts for `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy` (`GcySmoothTopPoincareFour`): a kernel-checked Lean proof that every closed (compact, no boundary) smooth homotopy 4-sphere is homeomorphic to S^4, the smooth case of the four-dimensional topological Poincare conjecture, a special case of Freedman's 1982 theorem (and not the smooth Poincare conjecture OpenAI disproved).

- Proof by OpenAI (`openai/math` commit `231fff3d84657fd4e36282e32c099d048bbe6b68`, Apache License, Version 2.0, unchanged).
- Identification, characterization (statement read, scope, dependency of `smooth_dimension_four_false` on it), three-kernel-implementation replay (Lean's own `leanchecker` plus `nanoda_bin 0.4.32` and `lean4lean`), non-vacuity, and reproduction recipe by Go Check Yourself (author: Sonny; identified 5–6 Dec 2026, initial v1.0.0 published 6 Dec 2026, v1.1.4 release date 9 Dec 2026).
- **Version:** `1.1.4` (`gcy-freedman-recognition-audit-v1.1.4`)
- **Version Note:** `v1.1.4: verification hardening; findings ledger added; results unchanged.`

## Verified Claim Ledger
<!-- GCY-SUMMARY:readme_summary:START -->
- [CLAIM:FREEDMAN-WRAPPER-INTERFACE] (PROVED): GcySmoothTopPoincareFour / gcy_smooth_top_poincare_4 provides a pure-Mathlib formal theorem interface over M : Type (universe 0) where T2Space (Hausdorff) is a hypothesis and second-countability is derived (second_countable_of_compact_chart).
- [CLAIM:FREEDMAN-OAI-CLOSURE-SIZE] (COMPUTED): OpenAI's SmoothSphere.lean OAI transitive closure spans 579 files / 70,009 non-comment LOC (8,704 decls), and the reduced source-import closure associated with homeomorphic_of_homotopy spans 565 files / 68,887 non-comment LOC (8,442 decls).
- [CLAIM:FREEDMAN-KERNEL-CENSUS] (COMPUTED): Recorded kernel runs check 72,489 declarations in nanoda_bin 0.4.32, 481,883 in lean4lean --fresh, 11,409,596 export lines, 71,376 constants for homeomorphic_of_homotopy, and 71,378 for gcy_smooth_top_poincare_4 under strictly [propext, Classical.choice, Quot.sound] with 0 OAI opaques.
- [CLAIM:FREEDMAN-NON-VACUITY] (PROVED): Non-vacuity witnesses instantiate GcySmoothTopPoincareFour on S^4 (identity and antipodal), the 5 manifold typeclasses on pure-Mathlib S^2 x S^2, and OAI.Yamabe.exotic_four_sphere_exists under strictly standard axioms.
- [CLAIM:FREEDMAN-WORDING-CENSUS] (COMPUTED): Across the inspected inventory of 109 Family 381 preprint source files and 6 compiled paper.pdf extractions (1,602,852 characters), four papers cite Freedman (1982) externally and zero hits appear for homeomorphic_of_homotopy.
- [CLAIM:FREEDMAN-OPEN-BOUNDARIES] (OPEN): External specialist read of GcySmoothTopPoincareFour remains OPEN; trust in Lean 4.34.1 and Mathlib d13f23b7 is required; specialist reading of the 300-file handle-calculus proof remains OPEN; and local con-leche / con-ron replay remains OPEN.
<!-- GCY-SUMMARY:readme_summary:END -->

## Statement Interface & Hypotheses (`PROVED` / `REVIEWED`)
- **Reusable formal interface:** `GcySmoothTopPoincareFour` / `gcy_smooth_top_poincare_4` (`lean/GcyFreedmanWrapper.lean`) exposes the theorem as a standalone pure-Mathlib proposition (`M : Type`, universe `0`, zero `OAI.*` symbols in type) for external reuse and statement auditing.
- **Hypothesis vs derived property:** `T2Space` (Hausdorff) is a hypothesis; second-countability is derived (`second_countable_of_compact_chart`).
- **Reusable correspondence lemma:** `second_countable_of_compact_chart` proves `SecondCountableTopology M` directly from `[ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]` and `[CompactSpace M]`, documenting why second-countability need not appear as an explicit binder.

## Contents
- `freedman-1982-audit-public.pdf` and `freedman-1982-audit-public.tex`: Standalone verification note and LaTeX source (Sonny, Go Check Yourself).
- `CITATION.cff`: Machine-readable citation metadata with generated claim summary abstract.
- `claims.json`: Canonical `gcy-claims-v2.2` manifest binding claims, status tags, receipts, Lean declarations, generated summary blocks, `approved_text_digests` across all prose docs (including `docs/*.md`, `NOTICE`, and `REVIEW-ALLOWLIST.md`), and documentation spans.
- `REVIEW-ALLOWLIST.md`: Reviewed quantifier-word allowlist entries pinned by `approved_text_digests`.
- `FINDINGS-CLOSURE.md`: Findings closure ledger pinned by `approved_text_digests` and verified by `scripts/verify_receipts.py`.
- `lean/GcyFreedmanWrapper.lean`: 8-line pure-Mathlib statement `GcySmoothTopPoincareFour` (`M : Type`, universe `0`, zero `OAI.*` symbols in type), `gcy_smooth_top_poincare_4`, and `second_countable_of_compact_chart` (unfolding the upstream statement's Mathlib definitions via two one-line abbreviations `Coord4`, `Sphere4`).
- `lean/GcyFreedmanNegControl.lean`: Planted diffeomorphism sanity check (planted proof rejected, distinct from formal disproof; `COMPUTED`, `NEG_CONTROL_RC=1`).
- `lean/GcyFreedmanSmoothCheck.lean`: One-hop direct-edge checker and full BFS census (`71,376` constants, `0` `OAI` opaques, strictly `[propext, Classical.choice, Quot.sound]`).
- `lean/GcyFreedmanNonVacuity.lean`: Non-vacuity witnesses (`S^4` meets every hypothesis under both identity and antipodal maps; `S^2 x S^2` discharges the manifold typeclasses only; `OAI.Yamabe.exotic_four_sphere_exists` also discharges them; `NON_VACUITY_EXIT=0`).
- `logs/freedman_3kernels.log`: Recorded historical kernel runs executed by GCY in a clean-room WSL2 Ubuntu 24.04 environment (three distinct kernel implementations under one operator/environment: C++ `leanchecker` `4.53s` `exit 0`, `lean4export` `11,409,596` lines `exit 0`, Rust `nanoda_bin 0.4.32` `72,489` decls `26.05s` `exit 0`, and Lean-in-Lean `lean4lean --fresh` `481,883` decls `12:11.05` `exit 0`).
- `logs/non_vacuity.log`: Recorded `lake env lean` (`0:18.61`, `exit 0`), `lake build` (`6,441` jobs, `0:44.02`, `exit 0`), and `lake env leanchecker` (`0:21.73`, `exit 0`) runs on `GcyFreedmanNonVacuity`.
- `logs/smooth_poincare_bfs_dep.log`: Recorded kernel BFS verification (`132,902` constants, `7/7` direct chain edges `true`).
- `logs/freedman_wrapper_prints.log`, `logs/neg_control_diffeo.log`, `logs/freedman_audit.log`, `logs/leanchecker_freedman.log`, `logs/pdf_compile.log`: Recorded replay and build logs (`logs/neg_control_diffeo.log` normalizes the local mount prefix on line 1 to bundle-relative `lean/GcyFreedmanNegControl.lean`).
- `docs/STATEMENT-READ.md`, `docs/OPENAI-WORDING-CHECK.md`, `docs/OAI-CONE-SIZE.md`: Statement read (`proof_wanted` lives in `Wanted/Geometry/Manifold/PoincareConjecture.lean` without smoothness or compactness and is not discharged), repository/PDF wording check across the inspected checkout (`four of the six papers` cite Freedman for this step), and OAI-only library size (`579` files / `70,009` non-comment lines for `SmoothSphere.lean`; `565` files / `68,887` lines dropping the two imports used only by `homotopy_of_H2` (the reduced source-import closure associated with `homeomorphic_of_homotopy`); `SmoothSphere.lean` has `105` lines of code in a `132`-line file; two closure files carry `"Parts adapted from Mathlib"`).
- `upstream/SmoothSphere.lean`, `upstream/EulerCharacteristic.lean`: Verbatim upstream files from `openai/math` (`231fff3d`, Apache License, Version 2.0).
- `LICENSE`, `NOTICE`: Verbatim Apache License 2.0 and attribution notices.
- `scripts/verify_receipts.py` and `scripts/gcy_claims.py`: Offline pure-stdlib receipt-integrity, statement-binding, and log-consistency checker (`ZERO_WRITE=1` self-checked via before/after bundle directory snapshot, `0` AST `assert` statements, planted negative controls).
- `SHA256SUMS.txt`: Deterministic SHA-256 manifest of all payload files.

## Offline Verification & Kernel Reproduction
1. **Offline receipt, statement-binding, and log-consistency check** (checks recorded receipts, manifest integrity, statement fingerprints, axiom/edge/witness sets, claim parity, hygiene, and planted negative controls; does not execute Lean or external kernel checkers offline):
```bash
sha256sum -c SHA256SUMS.txt
python3 -B -O -I -S scripts/verify_receipts.py
```

**Threat Model (`B13-R13`):** Trust root: obtain the archive SHA-256 digest from a trusted channel (Zenodo record or `.sha256` sidecar), because the root verifier cannot authenticate itself, plus a clean (`Python 3.12+`) interpreter invoked with `python3 -B -O -I -S scripts/verify_receipts.py`. Startup hooks (`.pth`, `sitecustomize.py`, `usercustomize.py`) are excluded when `-S` is given; omitting `-I` or `-S` exits `3` with `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_receipts.py on a clean interpreter`. In scope: a clean interpreter invoked with `-B -O -I -S` (the verifier retains defense-in-depth `-I -S -B` / `PYTHON*`-scrubbing re-exec and prints `INTERPRETER:` before Stage 0). Out of scope: plain `python3` or `-I` without `-S`, hostile `site-packages` or `.pth` files when `-S` is omitted, and a modified interpreter. Verification succeeds on exit `0` and the exact terminal receipt line `ALL VERIFICATION STAGES PASSED (ZERO_WRITE=1)`.
2. **Historical kernel replays and independent reproduction recipe**:
The kernel logs in `logs/` are recorded historical runs from a clean-room WSL2 Ubuntu 24.04 environment (`leanprover/lean4:v4.34.1`, pinned Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, `openai/math` commit `231fff3d84657fd4e36282e32c099d048bbe6b68`, declarative `lakefile.toml`, zero upstream build scripts executed). To repeat those mathematical checks independently, build `lean/GcyFreedmanWrapper.lean`, `lean/GcyFreedmanSmoothCheck.lean`, `lean/GcyFreedmanNonVacuity.lean`, and `lean/GcyFreedmanNegControl.lean` against `openai/math` at `231fff3d` and run `lake env leanchecker`, `lean4export`, `nanoda_bin 0.4.32`, and `lean4lean --fresh`.

## Explicit OPEN Boundaries
1. External specialist read of the 8-line pure-Mathlib statement `GcySmoothTopPoincareFour` (`M : Type`, universe `0`) remains `OPEN`.
2. Trust in Lean `4.34.1` and pinned Mathlib (`d13f23b7`) definitions is required.
3. Specialist mathematical reading and understanding of the 300-file handle-calculus proof remain `OPEN`.
4. GCY's own replay on alternative Lean kernels `con-leche` and `con-ron` remains `OPEN` (third-party X user Maxirex publicly reports running both on the main theorem, `CITED`).

Methodology note: Drafts, verification code, and cross-checks were developed with an AI-agnostic, multi-provider workflow; no single model forms a judgment or receives authorship credit. The standalone offline script (`scripts/verify_receipts.py`) checks recorded receipts, statement bindings, manifest integrity, and log consistency rather than re-running Lean kernels; the kernel replays in `logs/` are recorded historical runs accompanied by the reproduction recipe above.
