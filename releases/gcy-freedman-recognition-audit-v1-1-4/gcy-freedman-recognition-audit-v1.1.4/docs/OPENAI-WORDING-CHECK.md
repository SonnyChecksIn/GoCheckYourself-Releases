# OpenAI Wording Check & Diff Against `/open-problems/poincare/gcy-audit/`

- **Status:** `COMPUTED` / `CITED` / `REVIEWED` (source files read directly from the inspected `openai/math` checkout at commit `231fff3d84657fd4e36282e32c099d048bbe6b68`, Apache License, Version 2.0).

## 1. Exact Quotes from `openai/math` Repository Docs & Catalog

### `README.md` (`openai-math/README.md`)
- Line 7–12:
  > "This collection includes results at different stages of verification. Not all have accompanying Lean formalizations. We will continue to update this repository with Lean formalizations as we obtain them. ... In our view, these manuscripts are best understood as a form of raw research data, rather than polished academic papers. We defer to the math community completely on matters of credit, precedence, and concurrent work."
- Line 21:
  > "The [Lean library](lean/README.md) and [formalization catalogue](lean/formalization.yaml) describe the available formal proofs, their associated papers, and verification configurations. See the [Comparator instructions](lean/ComparatorChallenges/README.md) for additional checking instructions. The repository has ~42% top-line results formalized."
- Line 44:
  > "The vast majority of results were obtained with the same procedure using an unreleased internal OpenAI model. On average, each result used three hours of ChatGPT Pro thinking compute with that model."

### `lean/README.md` (`openai-math/lean/README.md`)
- Line 3–6:
  > "This directory contains Lean formalizations of some results in this repository. They are organized in a single large library, so we recommend compiling only small portions at a time. See the [Comparator README](ComparatorChallenges/README.md) for more information about how to verify the results."

### `lean/formalization.yaml` (`openai-math/lean/formalization.yaml`)
- Lines 772–775 (only Family 381 paper listed in `sources:`):
  ```yaml
  - title: "The exact Yamabe invariant of an exotic four-sphere"
    authors: ["OpenAI"]
    id: ../preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/paper.pdf
    type: article
  ```
- Lines 1804–1806 (only Family 381 Lean target listed):
  ```yaml
    - comparator_config: ComparatorChallenges/SmoothPoincare.json
      declaration: OAI.Geometry.SmoothPoincare.smooth_dimension_four_false
      file: OAI/Geometry/SmoothPoincare.lean
  ```
- Lines 1988–1989:
  ```yaml
  review:
    status: unchecked
  ```
- **Crucial finding:** `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy` is **NOT** catalogued in `lean\formalization.yaml` as a standalone target or theorem.

### `history.md` (`openai-math/history.md`)
- Lines 5–18 (December 4, 2026):
  > "*Exotic four-spheres and the smooth Poincaré conjecture* ([family 381](CONTENTS.md#family-381)). Six manuscripts give two approaches to constructing exotic four-spheres, one using Khovanov homology and the other using nonabelian monopoles. They also establish results on smooth knotting, the Yamabe invariant, and connected sums."
  > "The accompanying Lean proof establishes that a smooth four-manifold exists which is homeomorphic but not diffeomorphic to the standard four-sphere."

---

## 2. Search Across All Six Family 381 Preprints (`preprints\`)

We scanned all `109` `.tex`, `.md`, and `.txt` files across the six Family 381 directories under `openai-math/preprints/` for: `freedman`, `topological`, `homeomorphic`, `casson`, `handle`, `recognition`, `whitney`, `shrinking`:

| Preprint folder | Files scanned | Term hit counts (case-insensitive word prefix) |
|---|---|---|
| `The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026` | 25 | `freedman`: 4, `topological`: 3, `shrinking`: 1, `homeomorphic`: 1 |
| `Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026` | 17 | `freedman`: 5, `shrinking`: 14, `homeomorphic`: 3 |
| `The-connected-sum-monoid-of-smooth-homotopy-four-spheres-December-4-2026` | 12 | `freedman`: 6, `homeomorphic`: 4, `topological`: 3, `handle`: 73, `shrinking`: 1 |
| `Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026` | 27 | `handle`: 156, `freedman`: 8, `topological`: 10, `homeomorphic`: 5, `recognition`: 1, `shrinking`: 2 |
| `Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026` | 14 | `topological`: 1, `handle`: 62, `shrinking`: 14 |
| `A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group-December-4-2026` | 14 | `freedman`: 8, `topological`: 15, `handle`: 84, `homeomorphic`: 3, `shrinking`: 3 |

### Exact Context of Key Matches in the Preprints
- **`Casson`:** `0` hits across all six preprints.
- **`Whitney`:** `0` hits across all six preprints.
- **`recognition`:** `1` hit total — `Exotic-four-spheres-detected-by-Khovanov-homology/build/X-history.tex:4`: `"Smale proved topological sphere recognition for smooth homotopy spheres above dimension four \cite{Smale}."`
- **`Freedman`:** Four of the six preprints cite M. H. Freedman (1982) as an **external classical theorem** for identifying a closed smooth homotopy 4-sphere with $S^4$ topologically (`Exact Yamabe`, `Monopole degrees`, `Connected sums`, `Khovanov`); the quoted sentence comes from the Exact Yamabe paper (`E-introduction.tex:22`), while the knotted 2-sphere paper cites Freedman for a different unknotting result and Gluing/skein width does not cite Freedman:
  - `The-exact-Yamabe-invariant-of-an-exotic-four-sphere/build/E-introduction.tex:22`: `"By Freedman's theorem $X$ is homeomorphic to $S^4$ \cite{Freedman}."`
  - `Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres/build/D-intro.tex:3-4`: `"Every smooth homotopy four-sphere is homeomorphic to $S^4$ by Freedman's theorem \cite{Freedman}."`
  - `The-connected-sum-monoid-of-smooth-homotopy-four-spheres/build/M-intro.tex:13-15`: `"A smooth homotopy four-sphere is a closed smooth manifold homotopy equivalent to $S^4$. By Freedman's theorem it is homeomorphic to $S^4$ \cite{Freedman}."`
  - `Exotic-four-spheres-detected-by-Khovanov-homology/build/X-head.tex:193`: `"homeomorphic to $S^4$ by Freedman's theorem \cite{Freedman}."`
  - `A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group/build/K-introduction.tex:8-10`: `"By Freedman's theorem, $\pi_1 E\cong\mathbb Z$ characterizes the equator up to topological ambient isotopy \cite{Freedman}, \cite[Theorem~11.7A]{FQ}."`
- **Across the inspected inventory of 109 preprint source files (`.tex`/`.md`/`.txt`) and 6 compiled `paper.pdf` files (`1,602,852` extracted characters), zero discussions appear of a Lean formalization of `homeomorphic_of_homotopy`, Casson handles, Whitney towers, or Bing shrinking in the Lean library.** All `shrinking` hits in those preprints refer to metric/collar/annulus/neighborhood shrinking in the gauge-theory or skein-lasagna prose proofs (`E-geometry.tex`, `D-faces.tex`, `F-disk.tex`, etc.), not Lean topological recognition.

### 2.1 Compiled-PDF & Inspected-Checkout Inventory Check (`pdftotext` across all 6 `paper.pdf`s + sparse-checkout disclosure)
- **Sparse checkout clarification:** The primary local clone at `<openai-math>/` was a shallow (`--depth 1`) sparse checkout (`core.sparseCheckout = true`, checking out `LICENSE`, `README.md`, `history.md`, `lean/`, and the 6 folders under `preprints/`), so `overview.pdf`, `overview.tex`, `CONTENTS.md`, and `lean/docs/381.md` were absent from that primary tree. An independent cross-check of a full `openai/math` clone (from Family 381 commit `14ea6cac`, which added all `2,545` `OAI` `.lean` files including all `579` `SmoothSphere.lean` closure files) verified that `overview.pdf`, `overview.tex`, `CONTENTS.md`, and `lean/docs/381.md` exist upstream at `14ea6cac` and contain `0` hits for `SphereRecognition`, `homeomorphic_of_homotopy`, or `SmoothSphere` (`381.md` links only to the negation comparator for smooth Poincaré). All absence claims in this document apply strictly to this inspected document inventory (`README.md`, `history.md`, `lean/formalization.yaml`, `109` Family 381 preprint sources, `6` `paper.pdf` extractions, and the four cross-checked files at `14ea6cac`).
- **Text extracted directly via `pdftotext` from all 6 compiled `paper.pdf` files under `openai-math/preprints/` (`1,602,852` characters total) confirms:**
- **`homeomorphic_of_homotopy`:** `0` hits across all 6 PDFs.
- **`SphereRecognition`:** `0` hits across all 6 PDFs.
- **`SmoothSphere`:** `0` hits across all 6 PDFs.
- **`Casson`:** `0` hits across all 6 PDFs.
- **`Whitney`:** `0` hits across all 6 PDFs.
- **`shrinking` (`35` hits total, all metric/collar/annulus/ball shrinking — zero Bing shrinking):**
  - `A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group`: `143,703` chars, `3` hits (shrinking concentric spheres / tubular neighborhoods).
  - `Exotic-four-spheres-detected-by-Khovanov-homology`: `618,131` chars, `2` hits (shrinking punctures / placement disks).
  - `Gluing-sweep-operators-and-skein-width-in-dimension-four`: `322,697` chars, `14` hits (shrinking collar sizes / single chart).
  - `Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres`: `194,739` chars, `14` hits (shrinking balls / annuli).
  - `The-connected-sum-monoid-of-smooth-homotopy-four-spheres`: `121,723` chars, `1` hit (shrinking knot exterior).
  - `The-exact-Yamabe-invariant-of-an-exotic-four-sphere`: `201,859` chars, `1` hit (shrinking circle directions).
- **`Freedman` (`17` hits total across 5 PDFs, `0` in Gluing-sweep):** Every single match cites classical Freedman (1982, *J. Differential Geom.* 17, 357–453), Freedman–Quinn (1990), or Freedman–Gompf–Morrison–Walker (2010), e.g. `"By Freedman's theorem X is homeomorphic to S4 [8]"` and `"Every smooth homotopy four-sphere is homeomorphic to S4 by Freedman's theorem [1]."`. None mention a Lean formalization of smooth 4D sphere recognition.

---

## 3. Diff Against OpenAI's Framing & GCY's Existing `/open-problems/poincare/gcy-audit/` Page

1. **What OpenAI presents publicly (`history.md`, `formalization.yaml`, `README.md`, 6 preprints):**
   - OpenAI frames Family 381 entirely around **exotic smooth 4-spheres** (`smooth_dimension_four_false`, Khovanov homology, nonabelian monopoles, Yamabe invariant `-8\sqrt{2}\pi`).
   - In the six inspected Family 381 prose preprints, OpenAI cites Freedman (1982) as an external theorem (`\cite{Freedman}`), rather than presenting a Lean proof of smooth 4D sphere recognition as a separate contribution.
   - However, because Lean 4 / Mathlib has no built-in Freedman theorem (`SmoothPoincare.lean` cannot `sorry` or `axiom` Freedman), OpenAI's Lean codebase had to build `OAI.GeometricTopology.SphereRecognition` + `OAI.DifferentialTopology.Handles` + `OAI.GeometricTopology.Shrinking` internally to prove `filling_homeomorphic` without axioms. That internal component (`homeomorphic_of_homotopy`) is real in the Lean code, even though OpenAI neither headlines it in `history.md` nor catalogues it in `lean/formalization.yaml`.
2. **Diff against GCY's existing live `/open-problems/poincare/gcy-audit/` page (`content/open-problems/poincare-gcy-audit.body.html`):**
   - Our existing `/open-problems/poincare/gcy-audit/` page **already covers** the 3-kernel replay, `GcySmoothTopPoincareFour` (`M : Type`, universe `0`, `71,376` constants, `0` `OAI` opaques, `14/14` direct one-hop edges, planted diffeomorphism control `exit 1`), and `second_countable_of_compact_chart` (lines 22 and 51–52), alongside `smooth_dimension_four_false` (`strong_spc4_disproved`, `132,902`-declaration cone, 6-preprint table).
   - What `/open-problems/poincare/gcy-audit/` does **not** yet break out in detail — and what **must** be verified before any stronger public framing or standalone spotlight — are Checks 2–5 (`STATEMENT-READ.md` unfolding all structures and fields verbatim, `GcyFreedmanNonVacuity.lean` instantiating `S^4` and a second closed smooth 4-manifold, `OAI-CONE-SIZE.md` exact OAI vs Mathlib LOC/declaration breakdown, and `EXPERT-READERS.md`).
