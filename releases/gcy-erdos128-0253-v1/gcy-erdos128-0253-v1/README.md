# Unconditional 253/10000 Sparse Halves in Triangle-Free Graphs (Erdős Problem #128): Exact Level-8 Flag-Algebra Certificate, Finite-Sampling Implication, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-erdos128-0253-v1` (Version `1.0.0`, `2026-11-27`, `GCY Standard`)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

## Main Result & Scope Summary

- **Unconditional Sparse-Half Bound (`PROVED`, computer-assisted):** Every finite triangle-free simple graph on $n$ vertices has $\lfloor n/2 \rfloor$ vertices spanning at most `(253/10000) * n^2 = 0.0253 * n^2` edges (`kappa* = 253/5000`). No external max-cut assumption or graphon-attainment step is used.
- **Literature Comparison (`CITED`):** Improves unconditionally over Razborov (2022, *Sbornik: Mathematics* 213) `27/1024 ≈ 0.026367` (best refereed bound) and Sarid (August 2026, unrefereed, conditional on the Balogh–Clemen–Lidický max-cut theorem) `131/5000 = 0.0262`.
- **Exact Level-8 Certificate (`COMPUTED`, pure Python 3 stdlib):** `data/cert_full_0253.json` (SHA-256 `d832965c232e40e2001afddd3d4a7fd6641cae86c4c65becd6bd71e76d3045a8`) certifies all `410/410` triangle-free graphs on `8` vertices strictly negative (`0` nonnegative hosts; exact maximum `-15162574515000158283235844852570943 / 700000000000000000000000000000000000000000 ≈ -2.166082e-8` at host index `61`), across `61` PSD matrices (`48` uncoloured blocks + `13` localisers; `1,885/1,885` strictly positive rational SOS weights), `15` multiplier groups (`3,421/3,421` nonnegative multipliers), and `57` exhaustively partitioned flag families (`229,766` labelled graphs), cross-checked independently by `scripts/independent_eval.py`.
- **Standalone Zero-Mathlib Lean `4.34.1` Core (`PROVED`):** A standalone zero-Mathlib Lean `4.34.1` core (`lean/Erdos128Certified.lean` + `lean/CheckReplay.lean`) compiles with `-DwarningAsError=true` (`0` errors, `0` warnings) and passes `trustLevel = 0` kernel replay (`172` constants, `12/12` pinned canonical `Expr` theorem types, `41/41` pinned transitive local helper definitions, `0 Classical.choice`, `6/6` planted Lean controls refuted by kernel `decide`), kernel-checking `12` supporting arithmetic, cardinality, half-algebra, coherent-bucket, finite-sampling, pipage-rounding, and denominator lemmas; the `410`-host certificate check is exact Python stdlib and the graph-theoretic steps are written proofs in `MANUSCRIPT.md`.
- **Explicit Open Walls (`OPEN`):**
  - The sharp Erdős–Rousseau conjecture `1/50 = 0.0200` remains strictly **`OPEN`** (the non-adjacent pair-half construction has a Clebsch ceiling of `6/256 = 3/128 = 0.0234375 ≈ 0.0234`).
  - Full Lean kernelization of the `410`-host rooted density contractions (verified here in exact arbitrary-precision Python stdlib) and outside specialist peer review remain **`OPEN`**.

## Cryptographic Integrity Anchor

The published SHA-256 digest of the release zip archive is the **root cryptographic integrity anchor** for this deposit. Verify the downloaded archive SHA-256 against the published Zenodo record before unpacking; once unpacked, `scripts/verify_bundle.py` enforces exact disk manifest parity, `SHA256SUMS.txt` verification across all `9` sealed payload files, certificate SHA-256 verification, and canonical Lean type and helper digest pinning.

## Bundle Contents (`10` Files)

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full mathematical manuscript (Sections 1–6), Claim Taxonomy, Formal-to-Informal Bridge, written finite-sampling proof, certificate summary, controls, and 17 references |
| `README.md` | Overview, integrity anchor notice, and offline verification commands |
| `LICENSE-CC-BY-4.0.txt` | Creative Commons Attribution 4.0 International license text |
| `data/cert_full_0253.json` | Exact rational level-8 flag-algebra certificate (`3,111,369` bytes, `48` blocks, `15` multiplier groups, `13` localisers) |
| `lean/Erdos128Certified.lean` | Standalone zero-Mathlib Lean `4.34.1` core (`172` constants, `12` target theorems, `0 Classical.choice`) |
| `lean/Erdos128Certified_planted_fail.lean` | `6` standalone planted Lean negative controls refuted by kernel `decide` |
| `lean/CheckReplay.lean` | Zero-Mathlib `trustLevel = 0` kernel-replay and canonical `Expr` SHA-256 type-and-helper pin verifier |
| `scripts/verify_bundle.py` | Pure Python 3 stdlib zero-assert, zero-write offline verifier (Stages 0–5) |
| `scripts/independent_eval.py` | Second standalone pure Python 3 stdlib host evaluator built directly from Section 2.2/3 (410/410 hosts) |
| `SHA256SUMS.txt` | Exact SHA-256 digests of the `9` sealed payload files |

## Offline Verification Commands

Requires Python 3 (standard library only — zero third-party packages) and optionally standalone zero-Mathlib Lean `4.34.1`. Every command writes `0` bytes inside the unpacked `gcy-erdos128-0253-v1/` folder.

```bash
# Full exact-stdlib + Lean 4.34.1 verification (default)
python -O -I scripts/verify_bundle.py

# Pure-Python exact-stdlib verification only (no Lean installation required)
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Independent second evaluator across all 410 eight-vertex hosts
python -O -I scripts/independent_eval.py data/cert_full_0253.json

# Explicit Lean 4.34.1 binary path (clean/stripped PATH; fails closed on invalid binary)
python -O -I scripts/verify_bundle.py --lean /path/to/lean

# Optional full-61 Bareiss strict-PD cross-check (adds block-4 110x110 and block-3 177x177)
python -O -I scripts/verify_bundle.py --bareiss-all-61
```
