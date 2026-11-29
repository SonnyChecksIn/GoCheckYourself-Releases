# Provenance Ledger and Attribution (Shoulders of Giants)

- **Deposit ID:** `gcy-p81-zhang-zagier-82a-upper-v1` (GCY-2 Standard)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **Pre-Registration Digest (Sealed Before Computation):** `SHA-256 = c10beca004c1c69e1ca164fd9e0b1638cd4184dd4e6ff5d9cdb1212ec826584e` (sealed `2026-11-29T06:39:59Z`)

---

## 1. Exact Polynomial Provenance Independence Audit

To ensure transparent attribution relative to both the merged benchmark `[Pin26]` and live open pull request `#330` on `teorth/optimizationproblems` (Problem `82a`), every denominator and numerator polynomial in `data/upper_certificate_zz_lll.json` was compared by exact canonical coefficient vector against both reference certificates (`data/arb_certification_receipt.json`, `provenance_independence` block):

| Comparison Target | Denominator Overlap (`5` deg-`112` denoms) | Non-$\{Q_1..Q_5\}$ Numerator Overlap (`14` non-active nums) | Summary |
|---|---:|---:|---|
| Open PR `#330` (`teorth/optimizationproblems`, as of 20 Nov 2026) | **`0`** | **`0`** | **`100%` disjoint beyond the classical five active polynomials $Q_1, \dots, Q_5$.** Zero PR `#330` polynomials were copied, used as factors, or used as seeds. |
| Merged `[Pin26]` (`rpinho/c82-height-certificate`, October 2026) | **`0`** | **`1`** (`P1_0_d16`) | **Zero denominators shared.** One degree-`16` polynomial (`P1_0_d16`, $w^{16} - 4w^{15} + \dots - 11w + 1$) independently rediscovered by our Phase 1 LLL sweep against $\tau_5^*$ and used here solely as a *numerator* coincides mathematically with `[Pin26]`'s degree-`16` denominator `P9`. |

### Origin Breakdown of All `24` Polynomials in `data/upper_certificate_zz_lll.json`
- **5 Denominators (all degree `112`, monic, proved irreducible over $\mathbb{Z}[w]$, $|\operatorname{Res}(R_j, Q_k)| = 1$ for $k \in \{1, 2, 4, 5\}$):**
  All 5 (`SP_d112_e85_q55_s101_a52b49_p_d0`, `SW_d112_e85_q7_s100_a48b52_m_d0`, `SP_d112_e85_q25_s101_a52b49_p_d0`, `SP_d112_e85_q25_s101_a52b49_p_d1`, `SP_d112_e90_q40_s98_a49b49_m_d0`) were synthesized in this work via finite-degree energy-shifted soft-$Q_5$-regularized Nyquist-safe $M_6$-ideal CVP and exact-Jensen/Doche-RC descent.
- **5 Classical Active Numerators:** $Q_1(w) = w$, $Q_2(w) = w - 1$, $Q_3(w) = w^3 + w^2 - 2w + 1$, $Q_4(w) = w^4 - 2w^3 + 4w^2 - 3w + 1$, $Q_5(w) = w^8 - 3w^7 + 8w^6 - 16w^5 + 26w^4 - 27w^3 + 17w^2 - 6w + 1$ (`CITED`: Zagier 1993, Doche 2001, Flammang 2018).
- **7 Phase-1-Discovered Numerators:** `P1_0_d16` (degree `16`, coinciding mathematically with `[Pin26]`'s `P9`), `P1_1_d3`, `P1_6_d9`, `P1_12_d6`, `P1_15_d14`, `P1_18_d13`, `P1_24_d16` — extracted from our Phase 1 multi-lattice search against $\tau_5^*$.
- **7 Clamped Active-Spike LLL Numerators:** `SPN1_w05_a1.0_d56_r11`, `SPN1_w_a1.0_d44_m1_5`, `SPN1_w_a1.0_d56_m0_1`, `SPN1_w_a1.0_d36_r9`, `SPN2_w05_a1.0_d40_r4`, `SPN2_w05_a1.0_d56_r7`, `SPN3_unif_a0.85_d54_r1` — synthesized via closed-loop clamped active-spike LLL column generation.

---

## 2. Prior Companion Deposits

This deposit builds directly on our prior Zenodo deposits in the same series:
- **`gcy-p77-zhang-zagier-82a-v1`** (`https://doi.org/10.5281/zenodo.24638084`, 2026) — supplies the certified lower bound $C_{82a} \ge 999{,}329 / 4{,}000{,}000 = 0.24983225$ and our earlier upper bound `0.253383` (superseded here by `0.2518731`).
- **`gcy-p79-zhang-zagier-limit-v1`** (`https://doi.org/10.5281/zenodo.24640795`, 2026) — supplies the unconditional 2D off-circle support reduction, the certified continuous five-polynomial ceiling $V_5 \le 0.249834913651 < 1/4$, the high-resolution five-polynomial equilibrium measure $\mu_5^*$, and the uniform-disk $w$-plane obstruction Theorem B2 ($C_{\tilde{\tau}} \le 1.625512$).

---

## 3. Attribution (Shoulders of Giants)

This work relies directly on the mathematical theory, open benchmarks, and open-source verification infrastructure created by:

- **Shou-Wu Zhang (1992, 1995)** — positivity of arithmetic heights on algebraic surfaces and varieties and formulation of the Zhang-Zagier height problem.
- **Don Zagier (1993)** — explicit auxiliary-polynomial lower bound $C_{82a} \ge \frac{1}{2}\log\bigl((1+\sqrt{5})/2\bigr) = 0.2406059\dots$ and algebraic numbers near $0$ and $1$.
- **Christopher J. Smyth (1980/81, 1984) and Georges Rhin & Christopher J. Smyth (1995)** — foundational auxiliary-function and linear-programming methods for heights and Mahler measures.
- **Christophe Doche (2001)** — improved lower bound (`0.24824`) and the rational-function perturbation upper-bound limit-point construction certified in this deposit.
- **Igor E. Pritsker (2005)** — weighted potential theory and integer Chebyshev / transfinite diameter methods for small integer polynomials.
- **Julián Aguirre, Juan Carlos Peral, and Jean-Pierre Serre (2008)** — auxiliary polynomials and sharp lower bounds for traces and heights of algebraic integers.
- **Valérie Flammang (2018)** — integer transfinite diameter and explicit auxiliary-polynomial lower bound `0.24874`.
- **Alexander Smith (2024, *Annals of Mathematics* 200)** — algebraic integer distribution, equilibrium measures, and sharp auxiliary-function limits.
- **José Ignacio Burgos Gil, Ricardo Menares, B. Qu, and Martín Sombra (2026, arXiv:2601.18978)** — linear-programming characterization of the essential minimum $C_{82a}$.
- **Gregory P. Dresden (2003)** — historical upper bound (`0.39679`) on sums of heights.
- **R. Pinho (`[Pin26]` and open PR `#330`), V. Patankar (open PR `#280`), M. Grinsztajn (`[Gri26]`), Épi (`[Epi26]`), C. Toledo (`[T2026c]`), Giraudin (2026), T. S. Tomar (2026), `willk30` (open PR `#440`), and Terence Tao (`teorth/optimizationproblems`)** — community benchmark certificates, checkers, and curation of Problem `82a`.
- **Fredrik Johansson and the FLINT/Arb contributors (`python-flint 0.9.0`)** — rigorous multiprecision ball arithmetic and exact integer polynomial factorization.
- **The Lean 4 team (`leanprover/lean4` `v4.34.1`)** — the Lean 4 theorem prover and kernel environment replay infrastructure.
