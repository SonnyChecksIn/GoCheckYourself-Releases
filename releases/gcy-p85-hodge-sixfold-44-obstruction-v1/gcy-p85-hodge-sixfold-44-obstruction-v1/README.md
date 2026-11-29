# Certified Unrestricted-Integer Length Lower Bounds Within Linear-Plus-Standard Relations for Fermat Sixfold Hodge Characters xi_44, xi_51, xi_52, and xi_68

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p85-hodge-sixfold-44-obstruction-v1`
- **Companion Deposits:** Continues `gcy-p83` (`10.5281/zenodo.24655137`), `gcy-p82` (`10.5281/zenodo.24653022`), `gcy-p80` (`10.5281/zenodo.24641541`), and `gcy-p74` (`10.5281/zenodo.24633821`)
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p85-hodge-sixfold-44-obstruction-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `14C30` (Primary); `14J70`, `11G15`, `90C10`, `03B35` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p85-hodge-sixfold-44-obstruction-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`29` sealed payload files including `MANIFEST.json`, plus `SHA256SUMS.txt` itself = `30` files total across `3` directories `data/`, `lean/`, `scripts/`) and verified offline by `scripts/verify_bundle.py`.

## Lead Results and Strict Evidence Scope

Miranda, Movasati, Rufino, and Villaflor (`arXiv:2609.27301v2`, 26 September 2026) prove the Hodge Conjecture for Fermat varieties of degree $d < 65$ excluding $\{44, 51, 52\}$ (Theorem 4.4) and **suggest, based on Table 3 (Remark 4.15)**, that the Hodge Conjecture on Fermat sixfolds $X_d^6 \subset \mathbb{P}^7$ holds if and only if the four exceptional characters $\xi_{44}, \xi_{51}, \xi_{52}, \xi_{68}$ are algebraic (identifying $X_{44}^6$ as the smallest degree and smallest dimension open Fermat variety, conditional on Kang 2016 closing all Fermat fourfolds). By their **Proposition 4.3**, finding a representative of geometric length $\le 6$ yields algebraicity on $X_q^n$ in all dimensions; however, their bounded `SciPy` `milp` / `HiGHS` search (`x in {-1, 0, 1}^k`, `Ax <= v` in **Section 4.4**) found lengths `7, 10, 7, 10` at base degree (`7, 7, 7, 8` lifted) and noted in **Remark 4.12** that proving length lower bounds is *"a quite hard problem."*

Removing all coefficient restrictions and optimizing over **arbitrary unrestricted integers** $z \in \mathbb{Z}^r$ inside the full linear-plus-standard lattice $L_d := (D_d + \widetilde{S}_d) / D_d$ establishes:

1. **Lean-Certified Answer to Remark 4.12 Across `15` Targets (`PROVED`):** Standalone zero-Mathlib Lean `4.34.1` (`lean/HodgeSixfold44Certified.lean`, replayed via `lean/CheckReplay.lean` at `trustLevel = 0`, `0 Classical.choice`) proves exact unrestricted-integer optima **within $D_d + \widetilde{S}_d$**:
   - `q = 44` (`d = 44, 88, 132, 176, 220`): $\ell_{2, d}(\xi_{44}) = \mathbf{7}$ across all `5` levels;
   - `q = 51` (`d = 51, 102, 153, 204`): $\ell_{2, d}(\xi_{51}) \in \{\mathbf{10}, \mathbf{7}, \mathbf{10}, \mathbf{7}\}$;
   - `q = 52` (`d = 52, 104, 156`): $\ell_{2, d}(\xi_{52}) = \mathbf{7}$ across all `3` levels;
   - `q = 68` (`d = 68, 136, 204`): $\ell_{2, d}(\xi_{68}) \in \{\mathbf{10}, \mathbf{10}, \mathbf{8}\}$ (`d = 204` exact optimum `8` vs CVP `9`).
2. **`29` Higher-`k` / Deep-`44` Levels Through `d = 1320` (`COMPUTED` Witnesses / `SOLVER-REPORTED` Lower Bounds) and `18` Exhaustive $T_{\le 6}(d)$ Span Audits (`COMPUTED`):** After full Phase 0 calibration (`16 / 16` $q \le 69$ in $\mathcal{Q}$ under `-sum tau_d` for **Definition 4.8**, eq. `(24)`, **Proposition 4.2**, `23 / 23` Table 1/3 matches, `17 / 17` reps, `4 / 4` composites, `10 / 10` Lean LLL calibration controls), exact HNF replay confirms `best_rep_tuple` upper witnesses (`rep - xi_d in L_d`, lengths `{7, 8, 10}`) and $2\xi_d \in L_d$ across all `29` non-Lean levels (`44` distinct `(q, d)` levels total reaching `d = 1320`), while the `>= 7, 8, 10` lower bounds on those `29` non-Lean levels are **`SOLVER-REPORTED (not replayed)`** by `SciPy 1.18.1` / `HiGHS 1.12.0` (`4f96ee8`; raw floats include `6.999999999996143` at `d = 616` and `7.000000000000017` at `d = 1056`). Across `18` tested `(q, d)` pairs, `100%` of length-`4` and length-`6` Hodge tuples $T_{\le 6}(d)$ lie in $\operatorname{span}_{\mathbb{Q}}(L_d)$ without adding rank and fail to span $\xi_q^{(d)}$ (`18 / 18` minimal mod-`2` cocycles, `COMPUTED`).
3. **All-Quantified Modular and $M_{11}(k)$ Laws (`PROVED` + `COMPUTED` + `SOLVER-REPORTED` at `d = 484`):** Lean theorems prove base-degree unrestricted-integer lower bounds (`>= 7` on `44, 52`, `>= 10` on `51`, `>= 8` on `68`) and prove for all $k \ge 1$ that the `5`-coordinate functional $M_{11}(k)(w) = \sum_{j=1}^5 w_{4kj}$ satisfies $M_{11}(k)(\xi_{44}^{(44k)}) \equiv 1 \pmod 2$ while vanishing mod `2` on $D_{44k}$, $s_2$, $s_{11}$ ($11 \nmid k$), and every top-level $s_p$ at level $44k$ with $p \mid k$ ($p \ge 2$) and $11 \nmid p$; annihilation on the full generated lattice $L_{44k}$ (including proper-divisor lifts) is `COMPUTED` for `k = 1..14` (`1..10, 12..14` vanish mod `2`; `k = 11`, `d = 484` fails on $s_{11}$ as predicted, where no Farkas tree is shipped and `SciPy/HiGHS` MILP reports `7` as `SOLVER-REPORTED`).
4. **Archival Predictions Log (`external_timestamp_authority: false`, `P1c` `FALSIFIED`):** Hypothesis `P1c` (`q = 68, d = 68` predicted `8` or `9`) in `data/study_predictions_archive.json` was **`FALSIFIED`** by exact certified optimum **`10`** (`target_q68_d68_certified`).

### Trust Boundaries and Strictly `OPEN` Walls (Non-Goals)

- **Strict `D_d + tilde{S}_d` Scope (`W-1`):** Every lower bound $\ell_{2, d}(\xi_q) \ge 7$ applies strictly **within $D_d + \widetilde{S}_d$** (and $\operatorname{span}_{\mathbb{Z}}(T_{\le 6}(d) \cup L_d)$ on the `18` span-tested pairs). Unknown algebraic cycles outside $D_d + \widetilde{S}_d$ or untested lift levels remain open; **$X_{44}^6, X_{51}^6, X_{52}^6, X_{68}^6$ and the general Clay Hodge Conjecture remain strictly `OPEN`**.
- **All-$k$ Generator Family Scope (`W-2`):** The all-$k$ Lean $M_{11}$ theorems apply to $D_{44k}$, $s_2$, $s_{11}$ ($11 \nmid k$), and every top-level $s_p$ at level $44k$ ($p \mid k, 11 \nmid p$); proper-divisor lifts in $L_{44k}$ are `COMPUTED` for `k = 1..14`.
- **Lean Kernel Audit:** `lean/HodgeSixfold44Certified.lean` compiles under `-DwarningAsError=true` (`1241` kernel constants, `55 / 55` pinned targets [`53` `(propext, Quot.sound)` + `2` `()`], `256 / 256` pinned local helpers, `trustLevel = 0`, `0 Classical.choice`, `11 / 11` planted Lean controls refuted). Literature context includes Shioda and Katsura (1979), Shioda (1979, 1981, 1982), Aoki (1983, 1987, 1991), Lenstra–Lenstra–Lovász (1982), Kang (2016), Jumagulov (`arXiv:2608.18134`, 2026), and Miranda–Movasati–Rufino–Villaflor (`arXiv:2609.27301v2`, 2026).
- **Pure-Stdlib Replay:** `scripts/verify_bundle.py` uses Python 3 standard library only (`0` third-party imports, `0` AST `assert`s, safe under `python -B -O -I`, `zero_write = True`, `15 / 15` planted Python negative controls rejected).

## Bundle Contents (30 Files, 3 Directories)

- `MANUSCRIPT.md`: Specialist manuscript (`Sections 1–8`), Formal-to-Informal Bridge, full tables across `44` `(q, d)` levels (`15` Lean-certified + `29` solver-reported lower bounds with replayed witnesses) and `18` `T_{<=6}(d)` pairs, `P1c` falsification scorecard, and `17` verified references.
- `README.md`, `EXPLAINER_EVERYONE.md`, `EXPLAINER_KIDS.md`, `PROVENANCE.md`: Overview, plain-English guides, and Shoulders of Giants provenance ledger.
- `LICENSE-CC-BY-4.0.txt`, `CITATION.cff`, `MANIFEST.json`, `SHA256SUMS.txt`: CC-BY-4.0 license, software citation metadata, and 1-to-1 cryptographic manifests.
- `data/`: `phase0_calibration.json`, `phase1_certificates.json`, `phase1_deep_and_min_cocycles.json`, `phase1_higher_k_and_span_results.json`, and `study_predictions_archive.json`.
- `lean/`: `HodgeSixfold44Certified.lean`, `CheckReplay.lean`, `b3_expr_pins.json`, `lean-toolchain`, and `11` planted negative controls (`HodgeSixfold44Certified_planted_fail.lean`, `_1.lean`..`_10.lean`).
- `scripts/verify_bundle.py`: Zero-assert pure-stdlib offline verifier (`Stages 0–6`, supporting `--exact-stdlib`, `--skip-lean`, `--only-lean`, `--lean`).

## Offline Verification Commands

From inside the unpacked `gcy-p85-hodge-sixfold-44-obstruction-v1/` directory (writes `0` bytes inside the unpacked directory; requires zero third-party Python packages):

```bash
# Zero-install pure-Python 3 stdlib replay (Stages 0-5; zero third-party packages):
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-5 (pure Python stdlib) + Stage 6 (Lean 4.34.1 B3+/B4+):
python -B -O -I scripts/verify_bundle.py

# Pure-Python verification (Stages 0-5), skipping Lean:
python -B -O -I scripts/verify_bundle.py --skip-lean

# Lean 4.34.1 B3+/B4+ verification only (strictly fail-closed on invalid --lean path):
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
