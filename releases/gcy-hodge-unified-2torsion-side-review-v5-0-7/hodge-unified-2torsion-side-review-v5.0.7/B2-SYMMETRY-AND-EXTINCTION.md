# Kubert–Sinnott Involution Symmetry, Unconditional All-Degree Arithmetic Multiplicity Lattice 2-Torsion & Preregistered Extinction Outcomes (`E1–E5`, v5.0.7)

- **Date (UTC):** `2026-12-07T19:30Z` *(scope & verification routing updated in `v5.0.7`, `2026-12-08`; mathematical theorems and preregistration unchanged; preregistration chronology is author-recorded with no external timestamp)*
- **Seats:** Horizon Gemini + Claude Lead (`P2-PROOF-v0.md`, `R3-B` `binrank_verify.py`).
- **Status:** Release version (`v5.0.7`, `publication_authorized: true`, release date `2026-12-08`; arithmetic multiplicity-lattice result only — geometric Hodge closure on $X_d^4$ remains `OPEN` per Theorem C; zero PII).
- **Sealed preregistration anchor (NEVER edited):** `PREREG-EXTINCTION-PREDICTIONS.md` SHA-256 = `f64cce688f8ef26fdeb3fc975aaf37bcd1b8d39a22ceff31471c7e4bdaba81b2` (verified byte-identical pre- and post-run; chronology is author-recorded, with no external timestamp).

---

## 1. Unconditional All-Degree Symmetry Theorem (`PROVED` via Joint P1 + P2)

Full proofs and primary-source notation dictionary are in `UNIFIED-THEOREM-SIDE-REVIEW.md` (Theorem E) and `P2-PROOF-v0.md`:

1. **Lemma P1 (`PROVED` + `CITED` Kubert 1979 [K1]/[K2]):** Inside $A_d = \mathbb{Z}[\mathbb{Z}/d\mathbb{Z}]/\mathbb{Z}e_0$, $K_d^{\mathrm{full}} = D^1(d)$ (`[K1]` eq. `(1.2)` p. 182), $U^1(d) = \mathbb{Z}e_0 \oplus U_d^{\circ}$ is free of rank $\varphi(d)$ (`[K1]` Thm 1.8 p. 183, Thm 4.14(i),(iii) p. 199), and $\tilde{S}_d = K_d + D_{\mathrm{pair}}$ identically for all $d \ge 2$. Therefore
   $$T(\tilde{S}_d) \;\cong\; \frac{(U_d^{\circ})^+}{N U_d^{\circ}} \;=\; \hat{H}^0(C_2, U_d^{\circ}; \sigma) \;=\; \hat{H}^1(C_2, U_d^{\circ}; -\sigma), \qquad 2 \cdot T(\tilde{S}_d) = 0,$$
   with exact $\mathbb{F}_2$-dimension $2^{g(d)-1} - 1$ for all $d \ge 3$ (`[K2]` Thm 2.16 p. 211; Cor 5.5(ii) p. 222) and $0$ for the sole exception $d = 2$ (`[K2]` Cor 5.5(i) p. 222). *(No priority claim on Kubert's classical theorems.)*
2. **Lemma P2 (`PROVED`, Claude Lead `P2-PROOF-v0.md` v0.1 + `CITED` $B_{1,\psi} \ne 0$):** For every $d \ge 3$, $\mathbb{Q}\tilde{S}_d = \{v \in \mathbb{Q}^{d-1} : \sum_a v_a B_1(ta/d) = 0\ \forall t \in (\mathbb{Z}/d\mathbb{Z})^\times\}$, so $B_d^2 \subseteq \mathbb{Q}\tilde{S}_d$ unconditionally for all $d \ge 2$.
3. **Joint consequence (`PROVED`, all $d \ge 2$):** $T(L_d) \cong (\mathbb{Z}/2\mathbb{Z})^{t(d)}$ ($t(2) = 0$, $0 \le t(d) \le 2^{g(d)-1} - 1$ for $d \ge 3$) for **every** $d \ge 2$; no odd-prime or $4$-torsion can ever appear, and Theorem B's $\mathbb{F}_2$-duality holds unconditionally for all $d \ge 2$. Geometric Hodge closure on $X_d^4$ remains strictly separate (`Theorem C`).

---

## 2. Preregistered Extinction Outcomes Ledger (`E1–E5`, Honest Scorecard)

Verification evidence is separated strictly into three scopes (all active runs enter through the sole authenticated root entrypoint `verify.py`; historical subordinate scripts refuse direct execution with exit 2 per `B13-R10.1`):
- **(a) Archived FLINT exact HNF/SNF receipts (historical, read-only):** `verify_e1_e5_exact.out` (from historical `verify_e1_e5_exact.py`, verified for strict full-line grammar and JSON parity by `verify.py`) records the `E1–E4` finite HNF/SNF computations and the exact SNF computation for `E5` (no fresh FLINT run is executed by `verify.py`).
- **(b) Root pure-stdlib certificate replay (`python3 -B -O -I -S verify.py`):** Independently replays `PREREG-EXTINCTION-PREDICTIONS.md` SHA-256 pre/post, the constructive `2*W_110` certificate, all 11 pinned $\mathbb{F}_2$ duals, and all upper (`2v in L_q`, `2u_prim in L_660`) and lower ($\mathbb{F}_2$ dual) certificates in `p660_exact_certificates.json`.
- **(c) Authenticated optional pure-stdlib binary-rank completeness replay (`python3 -B -O -I -S verify.py --replay-binary`):** Recomputes exact $\mathbb{F}_2$ ranks across `d ∈ {60, 132, 220, 330, 660}`, exact integer Lemma P2 membership (`in_QL`), source basis completeness, `inherited_dim = 2`, `primitive_dim = 1`, and 5 binary-rank planted controls. Source completeness and `dimT = rQ - r2` in this mode depend on Lemma P2 (`rQ(d) = d - 1 - \varphi(d)/2`) and Lemma P1 / Theorem E (exponent 2); archived `binrank_verify.out` additionally records the historical two-large-prime rank passes (`1000003`, `998244353`).

Scorecard: **4 HITS, 1 INFORMATIVE MISS (`E5`, preserved honestly)**.

| ID | Prior $P$ | Verified Exact Result (`v5.0.7`, scope noted) | Outcome |
|---|---:|---|---|
| **E1** | `0.70` | *(Archived FLINT HNF receipt `verify_e1_e5_exact.out`)* Explicit source cyclicity `T(L_d) == {2:1}` on all `3p` (`p ∈ {11,13,17,19,23,29,31,37}`); exact FLINT HNF confirms `33→66` and `39→78` extinguish while all `4` preregistered `p ∈ {23,29,31,37}` survive doubling (`4/4`). | **HIT** |
| **E2** | `0.80` | *(Archived FLINT HNF receipt `verify_e1_e5_exact.out`)* Explicit source cyclicity `T(L_d) == {2:1}` on all `4p` (`p ∈ {11,13,17,19}`); exact FLINT HNF confirms all `4` survive doubling (`4/4`). | **HIT** |
| **E3** | `0.85` | *(Archived FLINT SNF receipt `verify_e1_e5_exact.out`; all-degree no odd/4-torsion also `PROVED` by Theorem E)* `80/80` degrees in `[121, 200]` (`199/199` across `d = 2..200`): `0` Kubert–Sinnott mismatches, `0` rank mismatches, `0` odd/4-torsion (`{}`: `42`, `{2:1}`: `36`, `{2:2}`: `2` on `[121, 200]`). | **HIT** |
| **E4** | `0.55` | *(Archived FLINT HNF receipt `verify_e1_e5_exact.out`)* Exact FLINT HNF membership (`H_aug == H`) on **both** scopes: **(a)** restricted falsification box (`d ∈ [33,60], k ∈ {2..6}`, `8` cyclic sources) AND **(b)** full prediction-text scope (`d ∈ [33,95], k ∈ {2..5}`, `21` cyclic sources up to `D = 475`) both yield **`0` composite-only extinctions** (`d = 33, 39` extinguish exclusively on even multipliers). | **HIT** *(both scopes)* |
| **E5** | `0.75` | **(a) Archived FLINT SNF (`verify_e1_e5_exact.out`)**, **(b) Root certificate replay (`python3 -B -O -I -S verify.py`)**, and **(c) Optional binary-rank completeness replay (`python3 -B -O -I -S verify.py --replay-binary`, plus archived `binrank_verify.out` with two large-prime passes)**: full torsion bases on all four maximal proper divisors `{60, 132, 220, 330}` (`dimT = 0, 1, 2, 1`) lift to a `2`-dimensional subspace inside $T(L_{660}) \cong (\mathbb{Z}/2)^3$, leaving exact **`dim_F2 P_660 = 1`**. Witness `u_prim` + `342`-term upper cert + `16`-coord `phi_prim` give an unconditional lower bound `≥ 1` via default `verify.py` (`Q2-R04`: missing cert is fatal); source completeness and exact `= 1` in `--replay-binary` depend on `rQ` (Lemma P2) and exponent 2 (Lemma P1 / Theorem E). | **MISS** *(preserved & certified)* |

*(Terminology & scope guard: "primitive" strictly means nonzero in the algebraic quotient $P_{660}$. No canonical representative, splitting, or geometric Hodge claim is implied. Any scan of new 4-effective-prime levels will be preregistered prospectively before running.)*
