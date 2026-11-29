# Provenance Ledger and Attribution (Shoulders of Giants)

- **Deposit ID:** `gcy-p85-hodge-sixfold-44-obstruction-v1` (GCY-2 Standard)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **Archival Study Predictions Log (`data/study_predictions_archive.json`):**
  - `external_timestamp_authority: false` (logged locally in the study workspace at `2026-11-29T16:45:29Z` prior to executing Phase 1 search runs; no third-party external timestamping authority was used; archived in sanitized form alongside outcomes)
  - **Refuted Prediction Notice:** Hypothesis `P1c` (`q = 68`, `d = 68`) predicted that removing bounded `{-1, 0, 1}` coefficient constraints would reduce $\ell_{2, 68}(\xi_{68})$ from `10` down to `8` or `9`. Exact certification proved the opposite (`opt_ell = 10`, `18`-leaf Farkas B&B tree in `target_q68_d68_certified`); `P1c` is explicitly archived as **`FALSIFIED`**.

---

## 1. Study Archive, Solver Provenance, and Independent Verification Lineage

1. **Calibration Prerequisite (`data/phase0_calibration.json`):** Before writing or running any Phase 1 unrestricted-integer search, all definitions from Miranda, Movasati, Rufino, and Villaflor (`arXiv:2609.27301v2`, 26 September 2026) were independently re-implemented from scratch and calibrated (`16 / 16` exceptional elements $q \le 69$ in $\mathcal{Q}$ satisfying $\xi_q \in B_q / D_q$ and $2\xi_q \in D_q + \widetilde{S}_q$ under the `-sum tau_d` recurrence for **Definition 4.8** [used for **Proposition 4.2**] with eq. `(24)`, exact `d = 6` generator matrix match from **Section 4.4**, `23 / 23` Table 1 and Table 3 exact length matches, `17 / 17` Table 2 and Table 4 representatives, and `4 / 4` composite controls `{24, 36, 40, 60}`). As documented in `MANUSCRIPT.md` Section 2.1, testing all four `(outer, inner)` sign conventions under `Remark 4.1`'s tuple-addition notation confirms `(-1, +1)` is the unique choice reproducing `Proposition 4.2` and Table 2 representatives, while leaving open whether the authors' internal implementation uses an opposite sign convention inside $\tau_d$.
2. **Exact Lean/Farkas Certificates vs `SciPy`/`HiGHS` Higher-`k` Diagnostic Bounds (`data/`):**
   - `data/phase1_certificates.json`: All `15` target unrestricted-integer LLL basis transformations (`H = U * G`, `G = C * H`), witness vectors, `2 * xi_d in L_d` identities, and integer Farkas branch-and-bound lower-bound trees (`PROVED` in Lean `4.34.1` and `COMPUTED` from scratch by `scripts/verify_bundle.py`).
   - `data/phase1_higher_k_and_span_results.json` and `data/phase1_deep_and_min_cocycles.json`: All `18` exhaustive `T_{<=6}(d)` span rank checks, dual integer cocycles, and minimal mod-`2` dual cocycles (`COMPUTED`), plus `30` higher-`k` / deep-`44` rows up to `d = 1320` (`29` non-Lean levels sharing `(68, 204)` with `target_certs`). On those `29` non-Lean rows, exact `best_rep_tuple` upper witnesses (`rep - xi_d in L_d`) and `2*xi_d in L_d` are `COMPUTED` by `scripts/verify_bundle.py`, while the lower bounds (`>= 7, 8, 10`) are **`SOLVER-REPORTED (not replayed)`**, originally reported by `scipy.optimize.milp` (`SciPy 1.18.1`, `NumPy 2.5.4`, **`HiGHS 1.12.0`**, git hash `4f96ee8`) over `float64` matrix `[I_K, -I_K, H^T]` (`options = {"time_limit": 60.0, "mip_rel_gap": 0.0, "threads": 2}`, default HiGHS feasibility tolerances `primal_feasibility_tolerance = 1e-7`, `dual_feasibility_tolerance = 1e-7`, and default HiGHS MIP gap/integrality tolerances, discretized as `ceil(dual - 1e-6)` from raw floats including `6.999999999996143` at `d = 616` and `7.000000000000017` at `d = 1056`).
   - `data/study_predictions_archive.json`: Sanitized archival predictions record (`external_timestamp_authority: false`, `P1c` `FALSIFIED`).
3. **Standalone Zero-Mathlib Lean `4.34.1` Core (`lean/`):** `lean/HodgeSixfold44Certified.lean` imports zero Mathlib modules, compiles cleanly under `-DwarningAsError=true`, replays through `lean/CheckReplay.lean` using `Lean.Kernel.Environment.replay` at **`trustLevel = 0`** (`1241` kernel constants, `55 / 55` pinned `DECL_TYPE` target theorems, `256 / 256` pinned `LOCAL_DECL` helper definitions, `0 Classical.choice`, `0 sorry`, `0 admit`, `0 native_decide`), and includes `11` individually refuted planted false theorems (`HodgeSixfold44Certified_planted_fail.lean` through `_10.lean`).
4. **Zero-Assert Pure-Python 3 Stdlib Replay (`scripts/verify_bundle.py`):** Uses Python 3 standard library imports exclusively (`0` third-party packages, `0` AST `assert` statements, safe under `python -B -O -I`, `zero_write = True`) and rejects `15 / 15` isolated planted Python negative controls.

---

## 2. Companion Deposit Lineage (`Go Check Yourself`)

This deposit continues four published deposits in the Go Check Yourself Fermat Hodge series:

- **`gcy-p74-hodge-fermat-delsarte-cm-v1`** (Version DOI `10.5281/zenodo.24633821`; Concept DOI `10.5281/zenodo.24633820`, 2026) — Lean-certified unimodular length-6 Hodge reductions (`Z_idx = 1`) and Delsarte domination reducing even-dimensional Fermat varieties $X_m^{2r}$ to $X_m^4$.
- **`gcy-p80-hodge-even-fermat-v1`** (Version DOI `10.5281/zenodo.24641541`; Concept DOI `10.5281/zenodo.24641540`, 2026) — closes `70 / 74` even-degree Fermat fourfolds $X_m^4$ ($4 \le m \le 150$) without invoking Su-Jeong Kang (2016), and proves all `8` Bucket-4 gap classes bypass Shioda–Katsura trees in Buckets `0`–`3`.
- **`gcy-p82-hodge-fermat-70-140-uniruled-v1`** (Version DOI `10.5281/zenodo.24653022`; Concept DOI `10.5281/zenodo.24653021`, 2026) — closes `m = 70` and `m = 140` (`70 / 74` to `72 / 74` without Kang 2016) via twisted-cubic uniruledness, plus four-mechanism obstructions on `m = 110` and `m = 114`.
- **`gcy-p83-hodge-fermat-110-conic-bundle-v1`** (Version DOI `10.5281/zenodo.24655137`; Concept DOI `10.5281/zenodo.24655136`, 2026) — closes `m = 110` via an intermediate $S_5$ conic-bundle quotient (`72 / 74` to `73 / 74` without Kang 2016) and pairs with Miranda–Movasati–Rufino–Villaflor (`arXiv:2609.27301v2`, Proposition 4.3) to remove Kang (2016) from all even dimensions $X_{110}^{2r}$ and $X_{55}^{2r}$, while proving the all-subgroup $h^{4,0} \ge 1$ obstruction on `m = 114`.

The present deposit (`gcy-p85`) shifts from even-dimensional fourfold/2r-fold closures to the **Fermat sixfolds** $X_{44}^6, X_{51}^6, X_{52}^6, X_{68}^6$ highlighted as a Table 3 suggestion in Remark 4.15 of `arXiv:2609.27301v2`, answering Remark 4.12 within $D_d + \widetilde{S}_d$ (and $\operatorname{span}_{\mathbb{Z}}(T_{\le 6}(d) \cup L_d)$ on `18` tested pairs) using exact unrestricted-integer Farkas certificates, infinite-family modular/parity proofs, and exhaustive length-$\le 6$ cocycle checks.

---

## 3. Attribution (Shoulders of Giants)

This work depends directly on prior mathematical results, algorithms, and software developed by:

- **W. V. D. Hodge (1950)** — formulation of the Hodge Conjecture on smooth projective complex varieties.
- **S. Lefschetz (1924)** — the Lefschetz `(1,1)` theorem identifying $(1,1)$-Hodge classes with algebraic divisors.
- **P. Deligne (1971, 1974, 1982, 2000)** — mixed Hodge theory, absolute Hodge cycles on abelian varieties (with J. S. Milne), and the Clay Millennium statement of the Hodge Conjecture.
- **T. Shioda and T. Katsura (1979)** and **T. Shioda (1979, 1981, 1982)** — inductive Fermat cohomology structure, group characters $B_d$, and linear equivalence submodule $D_d$.
- **D. S. Kubert (1979)** and **N. Aoki (1983, 1987, 1991)** — distribution relations, proof that $2\xi_q \in D_q + S_q$ (`2`-torsion killing), and $p$-standard characters $S_d$.
- **Z. Ran (1980/1981)** — classification of low-degree Hodge cycles on Fermat hypersurfaces.
- **S.-J. Kang (2016)** — refined motivic dimension closing all Fermat fourfolds (treated in `arXiv:2609.27301v2` as settling Fermat varieties of dimension at most `4`, making $X_{44}^6$ the smallest open Fermat hypersurface).
- **G. da Silva Jr (2021)** — computational verification notes on the Hodge Conjecture for Fermat varieties.
- **Maximiliano Miranda, Hossein Movasati, Lucas Rufino, and Roberto Villaflor (`arXiv:2609.27301v2`, 26 September 2026)** — *Lengths of Hodge characters in Fermat varieties*, including Definition 4.8 / eq. `(24)` / Proposition 4.2, Theorem 4.3, Proposition 4.3 (length-$\le 6$ reduction), Theorem 4.4 ($d < 65$, $d \notin \{44, 51, 52\}$), Remark 4.12 (difficulty of length lower bounds), Remark 4.15 (Table 3 suggestion for $\xi_{44}, \xi_{51}, \xi_{52}, \xi_{68}$), Section 4.4 (bounded `SciPy`/`HiGHS` MILP and `d = 6` generator matrix), and Tables 1–4.
- **R. Jumagulov (`arXiv:2608.18134`, 2026)** — census and distribution-wall obstructions for odd-degree Fermat fourfolds up to `199`.
- **E. Markman (2025, `arXiv:2502.03415`, `arXiv:2509.23403`)** and **S. Floccari & L. Fu (2026, `arXiv:2504.13607`)** — algebraic cycles on Weil-type abelian fourfolds and split-Weil sixfolds.
- **A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász (1982)** — LLL lattice basis reduction (used in generating compact unimodular basis matrices `H_lll`, whose exact equivalence with the full generator set is verified unconditionally by exact matrices `U` and `C` without trusting LLL itself).
- **The Lean 4 team (`leanprover/lean4` `v4.34.1`)** — standalone theorem prover and kernel environment replay infrastructure.
