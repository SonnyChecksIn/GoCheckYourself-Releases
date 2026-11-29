# Tightened Continuum Lower Bound (c* >= 0.38063177492070689062), Three Semidefinite-Programming Obstruction Theorems, and Exact Cubic-Bernstein Upper Witness for Erdős Problem #36

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p84-erdos36-lower-and-sdp-walls-v1`
- **Predecessor Lineage:** Continues `gcy-p41-erdos36-v2` (`https://doi.org/10.5281/zenodo.24592093`, Concept DOI `10.5281/zenodo.24565494`) and `gcy-p41` v1 (`10.5281/zenodo.24565495`)
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p84-erdos36-lower-and-sdp-walls-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `11B75` (Primary); `05D10`, `90C22`, `42A82`, `03B35` (Secondary)

---

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p84-erdos36-lower-and-sdp-walls-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`26` sealed payload files including `MANIFEST.json`, plus `SHA256SUMS.txt` itself = `27` files total across `3` directories `data/`, `lean/`, `scripts/`) and verified offline by `scripts/verify_bundle.py`.

---

## Lead Results and Explicit Evidence Boundaries

Continuing `gcy-p41-erdos36-v2` (`10.5281/zenodo.24592093`, which proved `0.380623402716 <= c* <= 0.380871622293`), this deposit establishes three advances on Erdős's Minimum Overlap Problem (`#36`):

1. **Tightened Global Continuum Lower Bound (`c* >= 0.38063177492070689062`) (`PROVED` Core + `COMPUTED` + `PAPER PROOF (UNREFEREED)`):**
   - Upgrading the limiting origin leaf (`h_1 in [0, 0.0015]`) of the `17`-leaf random-offset certificate to `n = 240` with Round-4 interior MET, wrapped-boundary $(z_0 \pm z_n)$ triangles, and boundary-$u$ RLT cuts raises the unconditional continuum lower bound to **`c* >= 0.38063177492070689062`** (`+0.024239` over Moser 1959 `0.356393`, `+0.0016268` over White 2022 `0.379005`, `+0.0015118` over Kim–Pilanci 2026 `0.37912`, `+8.3722e-6` over `gcy-p41-erdos36-v2`, `+2.5445e-6` over J. P. Samar's open `PR #443` `0.380629230443`, and `+1.5603e-7` over prior unpublished `E36-JF2B`).
   - All `17` leaf dual matrices are independently certified strictly positive definite in pure Python 3 stdlib integer Cholesky–Gershgorin (`diag_shift = 0`, Machin $\pi < 10^{-50}$, `Leaf 0 rel_margin >= 0.9999991` at `eps = 5e-10`, global minimum per-leaf **`rel_margin >= 0.9988658`** on `Leaf 2` at `eps = 5e-13`).
   - Clarabel discrete `EvenDisc(256)` (`status = AlmostSolved`, `min_eig_perp = -6.75e-9`, non-monotone `n`-ladder, **`COMPUTED`** in `data/phase1a_exact_clarabel_shor_ladder.json`) has primal UB diagnostic `0.3806309530` strictly below `0.38063177492070689062`; whether discrete `EvenDisc(256)` embeds feasibly into the continuum Level-1 Shor relaxation remains **`OPEN`**.

2. **Three SDP Obstruction Results Explaining Relaxation Saturation Below `0.3806434808813632` (`PROVED` + `COMPUTED` + `HEURISTIC`):**
   - **Wall 1 (91-Atom Purely-Even Linear-Epigraph Ceiling, `PROVED (cert)`):** An explicit `91`-atom `192`-bin purely-even (`z_odd === 0`, all odd moments `0`) rational mixture proves $D^*_\infty(z_{\mathrm{odd}} \equiv 0) < \mathbf{0.3806434808813632}$, blocking **`94.70%`** of `[E36-JF2B, E36-EXACT]` (`94.77%` of `[L_cert, DG-1(18,816)]`) against **every** linear-epigraph SDP. Matching 3D/4D champion even moments `(h_2..h_8)` still leaves mixtures `< 0.3807858404756032` (`3D`, `31.16%` of `[E36-JF2B, E36-EXACT]`) and `< 0.3807816581675840` (`4D`, `33.02%`), whereas discrete/same-offset mixture Self-Weighted $L^2/L^1$ Rayleigh surges above `0.4010266298082259` (`0.4103984453552336` in `4D`) — an atom-dispersion mixture diagnostic rather than an achieved continuum `SD-2` lower-bound crossing (single-offset continuum `SD-2` reduces to the linear epigraph bound, whereas continuum quadratic lifting requires independent two-replica offsets).
   - **Wall 2 (Odd-Functional Partitioning Transition at `n = 20`, `PROVED` Lemma + `COMPUTED` Scans):** Branching on `5` tested odd functionals beats the discrete even ceiling `D*` on `5 / 5` 1D scans at `n = 12` and `2 / 5` at `n = 16`, then stalls on **`0 / 5`** tested scans at `n = 20` (`COMPUTED`); Lean `theorem7_odd_partition_origin_leaf_ceiling` proves the conditional Origin-Leaf Impossibility Lemma (`PROVED`).
   - **Wall 3 (Shift-Mollified Fourier Degree-4 Frequency-Escape & Quantitative Barriers):** Diagonal `(C1)` rank-1 collapse and the algebraic `tail_esc` zero-variance (`Var === 0`) identity are **`PROVED`** (`theorem11`, `theorem12`); the concrete `91`-atom `K = 12, M_moll = 128, delta = 0.32` witness `< 0.3806434807923163` is **`COMPUTED`** (`data/cert_frequency_escape_obstruction.json`); `theorem13` proves the worst-case a-priori truncation-plus-smoothing error bound at `M <= 32, delta = 0.50` exceeds **`4.523e-4`** (`> 2.02x` global gap); and Poincaré fixed-grid `F4` passes `105/105` checks (`COMPUTED`) while its `0.3269 * n^(-1.055)` `n >= 997` threshold is strictly **`HEURISTIC`**.

3. **Zero-Float `DG-1(18,816)` Discontinuous PL Cubic-Bernstein & `Step(75,264)` Upper Witnesses (`PROVED` + `COMPUTED`):**
   - Exact 6-prime deterministic NTT + CRT + direct big-integer cross-checks + integer cubic Bernstein certification establish **discontinuous piecewise-linear** `DG-1(18,816, D = 10^20)` `<= 0.380855635430006903288049384773` (**`0 / 37,632` dyadic splits**, `3,402 / 18,815` continuous joins) and companion `Step(75,264, D = 10^22)` `<= 0.380855635430006887066760609530` (sandwich gap `0.00022386050929999645` to `Step(75,264)`, `0.00022386050929240938` to open `PR #429 N = 75,264`; beating prior unpublished `Step(37,632)` `E36-IMMORTALITY`, `Step(18,816)` `E36-EXACT`, open `PR #429 N = 37,632`, `gcy-p41-erdos36-v2`, and Haugland `2016` `0.380926`).
   - **Honest comparison:** External open `PR #429 N = 75,264` (`0.3808556354299993`, `teorth/optimizationproblems` unmerged) sits `7.603e-15` lower than `DG-1(18,816)` (`7.587e-15` lower than `Step(75,264)`) and is explicitly reported as uncrossed.

---

## Trust Boundary and Strictly `OPEN` Walls

- **`PROVED` (Standalone Zero-Mathlib Lean `4.34.1` `B3+/B4+`):** `lean/Erdos36LowerAndWallsCertified.lean` (`311` constants, `19 / 19` pinned `DECL_TYPE` target theorems [`3 []`, `1 [propext]`, `15 [Quot.sound, propext]`], `54 / 54` pinned individual `LOCAL_DECL` transitive helper definitions, `trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 native_decide`, `15 / 15` planted Lean false controls refuted individually by `decide`). Part A proves constructive integer/algebraic laws; Part B proves exact rational orderings and cover checks on frozen JSON scalars.
- **`COMPUTED` + `PROVED` (100% Pure Python 3 Stdlib):** `scripts/verify_bundle.py` uses Python 3 standard library exclusively (`0` third-party packages, `0` AST `assert` statements, safe under `python -B -O -I`, `zero_write = True`, `22 / 22` isolated planted Python negative controls rejected).
- **`PAPER PROOF (UNREFEREED)` + `CONDITIONAL` on `CITED`:** Continuum integral reductions live in `MANUSCRIPT.md` Sections 2–4 alongside Swinnerton-Dyer (`1959`), Haugland (`1996, 2016`), and White (`2022`).
- **Strictly `OPEN`:** Deciding continuum feasibility of `EvenDisc(256)` for Level-1 Shor, crossing **`0.3806434808813632`** unconditionally on the continuum lower bound (conjectured/`HEURISTIC` to require full-dimensional degree-4 moment matrices `dim >= 529..1176` or non-SDP duality), surpassing open `PR #429 N = 75,264` (`0.3808556354299993`), determining $c^*$ exactly, Lean formalization of continuous real-analysis steps, and external specialist peer review all remain strictly **`OPEN`**.

---

## Bundle Contents (`27` Files, `3` Directories)

- `MANUSCRIPT.md`: Specialist manuscript (`Sections 1–6`) with Evidence Taxonomy, Root Cryptographic Integrity Anchor, Formal-to-Informal Bridge & Non-Goals, all derivations, study forecast accounting, and `28` 1-to-1 references.
- `README.md`, `EXPLAINER_EVERYONE.md`, `EXPLAINER_KIDS.md`, `PROVENANCE.md`: Overview, plain-English guides, and provenance/attribution ledger.
- `LICENSE-CC-BY-4.0.txt`, `CITATION.cff`, `MANIFEST.json`, `SHA256SUMS.txt`: CC-BY-4.0 license, software citation metadata, and cryptographic manifests.
- `data/`: `11` verified JSON certificates and diagnostic records (`cert_global_e36_sandwich_n240.json`, `cert_deepest_even_minimax_ceiling.json`, `cert_even_4d_champion_n192.json`, `cert_even_3d_champion_n192.json`, `cert_frequency_escape_obstruction.json`, `cert_upper_dg1_18816_D1e20.json`, `cert_upper_step_75264_D1e22.json`, `phase1a_exact_clarabel_shor_ladder.json`, `phase1d_smoothing_truncation_tradeoff.json`, `phase2b_poincare_f4_audit.json`, `phase3a_odd_functional_partition_diag.json`) plus `study_forecasts_archive.json` (`12` JSON files total, zero external timestamp claimed on workspace forecasts).
- `lean/`: `Erdos36LowerAndWallsCertified.lean`, `CheckReplay.lean`, `Erdos36LowerAndWallsCertified_planted_fail.lean`, `b3_expr_pins.json`, `lean-toolchain`.
- `scripts/verify_bundle.py`: Zero-assert pure-Python 3 stdlib + Lean `4.34.1` offline verifier (Stages `0`–`5`, supporting `--exact-stdlib`, `--skip-lean`, `--only-lean`, `--lean`).

---

## Offline Verification Commands

From inside the unpacked `gcy-p84-erdos36-lower-and-sdp-walls-v1/` directory (writes `0` bytes inside the unpacked directory; requires zero third-party Python packages):

```bash
# Zero-install pure-Python 3 stdlib replay (Stages 0-4; 22/22 Python controls):
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-4 (pure Python stdlib) + Stage 5 (Lean 4.34.1 B3+/B4+):
python -B -O -I scripts/verify_bundle.py

# Pure-Python verification (Stages 0-4), skipping Lean:
python -B -O -I scripts/verify_bundle.py --skip-lean

# Lean 4.34.1 B3+/B4+ verification only (strictly fail-closed on invalid --lean path):
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
