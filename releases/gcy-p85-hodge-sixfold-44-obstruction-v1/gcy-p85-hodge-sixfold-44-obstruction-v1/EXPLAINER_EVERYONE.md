# Plain-English Guide: Testing the Hardest Fermat Sixfold Puzzle Pieces Against Every Integer Relation

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p85-hodge-sixfold-44-obstruction-v1`
- **Companion Deposits:** `gcy-p74` (`10.5281/zenodo.24633821`), `gcy-p80` (`10.5281/zenodo.24641541`), `gcy-p82` (`10.5281/zenodo.24653022`), `gcy-p83` (`10.5281/zenodo.24655137`)

---

## What Question Is This About?

In geometry, the **Hodge Conjecture** asks whether every balanced topological shape inside a smooth complex polynomial space can actually be built out of simpler polynomial pieces (**algebraic cycles**). In full generality, it is one of the seven Clay Millennium Prize Problems and remains strictly **`OPEN`**.

Mathematicians test concrete polynomial families where symmetries turn geometry into exact arithmetic. A famous benchmark is the family of **Fermat sixfolds** $X_d^6$:
$$x_0^d + x_1^d + x_2^d + x_3^d + x_4^d + x_5^d + x_6^d + x_7^d = 0$$
in seven-dimensional projective space.

In September 2026, Miranda, Movasati, Rufino, and Villaflor (`arXiv:2609.27301v2`) proved the Hodge Conjecture for all Fermat varieties of degree $d < 65$ except $44, 51, 52$ (Theorem 4.4) and **suggested, based on Table 3 (Remark 4.15)**, that closing the Hodge Conjecture for **every** Fermat sixfold holds if and only if just **four exceptional arithmetic puzzle pieces** are algebraic:
$$\xi_{44}, \quad \xi_{51}, \quad \xi_{52}, \quad \xi_{68},$$
making degree-`44` sixfold $X_{44}^6$ the smallest Fermat variety in both degree and dimension whose Hodge Conjecture status remains **`OPEN`** (conditional on Su-Jeong Kang 2016 closing all Fermat fourfolds). They also proved (**Proposition 4.3**, combining Lefschetz's theorem with Kang 2016) that if you can reshape any of those four pieces into a form with **length at most `6`** (`6` or fewer nonzero numbers) using valid Fermat algebraic relations, the entire degree closes automatically.

When they searched by computer using `SciPy` `milp` / `HiGHS` (**Section 4.4**), however, their optimizer restricted every relation multiplier to **`{-1, 0, +1}`**, only finding lengths **`7, 10, 7, 10`** at base degree (and **`7, 7, 7, 8`** after lifting to higher multiples). They noted in **Remark 4.12** that proving actual lower bounds on these lengths is *"a quite hard problem."* That left a natural question:

> **What happens if we drop the `{-1, 0, +1}` limit completely and allow arbitrary positive or negative integer multipliers `z in Z^r`?** Could unrestricted integers collapse $\xi_{44}, \xi_{51}, \xi_{52}, \xi_{68}$ down to length `6` — or can we prove exact lower bounds inside the known linear-plus-standard relations?

---

## What This Deposit Establishes (And What Stays `OPEN`)

### 1. Answer to Remark 4.12 Within Linear-Plus-Standard Relations (`PROVED` + `COMPUTED` + `SOLVER-REPORTED`)

Working with **completely unrestricted integers** inside the full known relation lattice $L_d = (D_d + \widetilde{S}_d)/D_d$:

- **Exact Lean-Certified Optima Across `15` Target Levels (`PROVED`):** Using exact integer Farkas branch-and-bound trees checked at `trustLevel = 0` in standalone Lean `4.34.1`, the exact minimum unrestricted-integer length within $D_d + \widetilde{S}_d$ is:
  - **`q = 44` (`d = 44, 88, 132, 176, 220`):** exact minimum **`7`** on all `5` levels (never `<= 6`);
  - **`q = 51` (`d = 51, 102, 153, 204`):** exact minimum **`10, 7, 10, 7`** (`10` at odd multiples, `7` at even multiples);
  - **`q = 52` (`d = 52, 104, 156`):** exact minimum **`7, 7, 7`**;
  - **`q = 68` (`d = 68, 136, 204`):** exact minimum **`10, 10, 8`** (notice a heuristic lattice solver gave `9` at `d = 204`, whereas exact MILP + Farkas certified `8`).
- **`29` Additional Levels Up to `d = 1320` (`COMPUTED` Witnesses / `SOLVER-REPORTED` Lower Bounds):** Across `29` non-Lean higher-multiple rows (`44` distinct `(q, d)` levels in total, including `22` multiples of `44` reaching `d = 1320`), exact Python integer replay checks every length-`7, 8, 10` upper witness and $2\xi_d \in L_d$ (`COMPUTED`), while the lower bounds `>= 7, 8, 10` on those `29` levels are **`SOLVER-REPORTED (not replayed)`** by `SciPy 1.18.1` / `HiGHS 1.12.0` (with no integer Farkas trees shipped above `d = 204`).
- **Exhaustive Length-`<= 6` Span Closure Check Across `18` Levels (`COMPUTED`):** On `18` tested `(q, d)` pairs, enumerating `100%` of all length-`4` and length-`6` Hodge characters $T_{\le 6}(d)$ confirms that adding every short Hodge tuple adds zero new rank to $L_d$ and still excludes $\xi_q^{(d)}$, witnessed by explicit mod-`2` parity cocycles of support size `1` to `6`.
- **All-Quantified Modular and Parity Laws (`PROVED` + `COMPUTED`):** Standalone Lean theorems prove the base bounds (`>= 7` for `q = 44, 52`, `>= 10` for `q = 51`, `>= 8` for `q = 68`) for **all** integer vectors, plus the `5`-coordinate parity invariant $M_{11}(k)(w) = w_{4k} + w_{8k} + w_{12k} + w_{16k} + w_{20k}$ that evaluates to `1 (mod 2)` on $\xi_{44}^{(44k)}$ for every $k \ge 1$ while vanishing mod `2` on $D_{44k}$, $s_2$, $s_{11}$ ($11 \nmid k$), and every top-level $s_p$ at level $44k$ ($p \mid k$, $11 \nmid p$) (`COMPUTED` on the full generated lattice $L_{44k}$ for `k = 1..14`, failing on $s_{11}$ at `k = 11`, `d = 484`, where `SciPy/HiGHS` MILP reports `7` as `SOLVER-REPORTED` and no Farkas tree is shipped).

### 2. Why `2 * xi_q` Collapses and Why Fractional LP Gives Zero

A classical theorem of Kubert (1979) and Aoki (1983) guarantees $2 \xi_q \in D_q + S_q$. Our Lean `4.34.1` theorems verify this explicitly on all `15` targets and `10` calibration cases. That means two things at once:
1. Any standard fractional linear program (`x` rational) sees `xi_q = 0.5 * (2 * xi_q)` and returns dual lower bound **`0`**. Only **integer** dual arguments (Farkas branch-and-bound cuts and modular/parity congruences) can certify lower bounds above `0`.
2. Any even multiple $2m \xi_q$ already lies inside $D_d + \widetilde{S}_d$ (length `0`), while every odd multiple $(2m+1)\xi_q$ has the exact same minimum length in $D_d + \widetilde{S}_d$ as $\xi_q$.

### 3. Honest Archival Prediction Outcome (`P1c` `FALSIFIED`)

Before running the Phase 1 search, we saved a local workspace study log (`data/study_predictions_archive.json`, marked **`external_timestamp_authority: false`** since it carries no third-party timestamp). Alongside confirmed bounds (`P1a`, `P1b`, `P2a`, `P2b`, `P3`, `P4`), our sharp numerical prediction **`P1c`** — guessing that unrestricted integers would pull `q = 68, d = 68` down from `10` to `8` or `9` — was **`FALSIFIED`**: the exact Lean-certified global minimum at `d = 68` is **`10`**.

### 4. What Remains Strictly `OPEN`

**Proving $\ell_{2, d}(\xi_q) \ge 7$ within $D_d + \widetilde{S}_d$ does NOT prove geometric impossibility.** It proves that linear-plus-standard Fermat relations (and all length-$\le 6$ Hodge tuples on the `18` span-checked pairs) cannot shrink $\xi_{44}, \xi_{51}, \xi_{52}, \xi_{68}$ to length `<= 6` at any tested level. Whether unknown geometric algebraic cycles **outside** $D_d + \widetilde{S}_d$ (such as higher-dimensional Delsarte/Weil constructions or non-standard complete intersections), or an untested lift multiple, settle $X_{44}^6, X_{51}^6, X_{52}^6, X_{68}^6$ remains strictly **`OPEN`**. So does the general Clay Hodge Conjecture.

---

## How Anyone Can Check Everything Offline Yourself

Unzip the archive and run from inside the unpacked `gcy-p85-hodge-sixfold-44-obstruction-v1/` folder (writes `0` bytes inside the folder and uses pure Python 3 standard library only):

```bash
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
```

With Lean `4.34.1` installed, run the full verification including standalone kernel replay (`1241` constants, `55 / 55` target theorem pins, `256 / 256` local helper pins, `trustLevel = 0`, `0 Classical.choice`, `11 / 11` planted Lean false controls refuted, `15 / 15` planted Python negative controls rejected):

```bash
python -B -O -I scripts/verify_bundle.py
```
