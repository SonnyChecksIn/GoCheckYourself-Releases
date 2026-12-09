# Hodge Conjecture Closure for All Klein 8-Folds $Y_m^8$ ($m \ge 2$) Without Kang (2016) — Conditional on H1–H4, H7, the Cited Theorems of Hironaka, Conte–Murre, and Deligne, and the Unchecked Geometric Steps of `gcy-p83` ($Z'' \sim_{\mathrm{bir}} Z''_{\mathrm{mod}}$ and Dominance/Birationality of $\Psi$)

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p94-hodge-ym8-e220-nokang-v1` · **Version:** `1.0.0` · **License:** `CC-BY-4.0`
- **Companion Deposits:** `gcy-p91-hodge-klein-completeness-v2` (`10.5281/zenodo.24803288`) and `gcy-p83-hodge-fermat-110-conic-bundle-v1` (`10.5281/zenodo.24655137`)
- **AMS / MSC Classification:** `14C30` (Primary); `14E08`, `14J70`, `14M25`, `11G15`, `03B35` (Secondary)

> Methodology note: Drafts, verification code, and adversarial cross-checks were developed with an AI-agnostic, multi-provider workflow; no single model forms a judgment or receives authorship credit. Every result labelled COMPUTED rests solely on the standalone, offline, deterministic replay scripts and planted-fault checks accompanying this note.

---

## 1. Evidence Taxonomy

Every statement below carries an explicit evidence tag:
- **`PROVED`:** Unconditionally established inside standalone zero-Mathlib Lean `4.34.1` (`lean/HodgeChecker.lean`, `lean/BridgeProofs.lean`, `lean/CertsE220.lean`, `lean/VerifyAll.lean`, replayed via `lean/CheckReplay.lean` at `trustLevel = 0`, `-DwarningAsError=true`, `leanchecker` exit `0`, zero `Classical.choice`, zero `sorry`, zero `native_decide`), or by explicit elementary algebraic deduction verified line-by-line here.
- **`COMPUTED`:** Verified by exact pure-integer/rational Python 3 stdlib replay (`scripts/verify_bundle.py` invoking `scripts/verify_ym8_e220_bridge.py` inside a manifest-checked temporary copy under `python3 -u -B -O -I`, `0` floats, `0` AST `assert`s, `zero_write = True`, `9/9` isolated planted negative controls rejected with exit `1`).
- **`CITED`:** Published theorem or prior preprint result attributed strictly to its authors.
- **`CONDITIONAL`:** Geometric rational Hodge Conjecture statement or unmechanized geometric step (including dominance and birationality of $\Psi$ and $Z'' \sim_{\mathrm{bir}} Z''_{\mathrm{mod}}$ from `gcy-p83`, which are not Lean-checked and not proved in an external published paper) combining our `PROVED` + `COMPUTED` invariants with explicitly cited external theorems (`H1–H5`, classical smooth quadric cohomology at $m = 2$, Hironaka 1964, Conte–Murre 1978, Deligne 1974) and GCY completeness `H7` (`gcy-p91`).
- **`OPEN`:** Explicit formalization/literature boundary (mechanizing the geometric algebraic-geometry steps in Lean; independent external refereeing of `gcy-p83`, `gcy-p91`, and this bridge; the general Clay Hodge Conjecture).

---

## 2. Executive Summary: Bridging `gcy-p91-v2`, $\mathbb{F}_2$ Parity Obstruction, and `gcy-p83`

Three components combine into a `[Kan16]`-free closure of the rational Hodge Conjecture for **all** Klein 8-folds
$$Y_m^8 = \{y_0^{m-1} y_1 + y_1^{m-1} y_2 + \cdots + y_9^{m-1} y_0 = 0\} \subset \mathbb{P}^9 \qquad (m \ge 2)$$
**conditional on published `H1–H4`, GCY's `H7` (`gcy-p91`), classical smooth quadric cohomology at $m = 2$, the cited theorems of Hironaka, Conte–Murre, and Deligne, and the geometric steps of `gcy-p83` ($Z'' \sim_{\mathrm{bir}} Z''_{\mathrm{mod}}$ and dominance/birationality of $\Psi$)**:

1. **Completeness & `12/13` Remainder-`0` Reduction (`gcy-p91-v2`, `CITED` + `PROVED` + `COMPUTED`):**
   - For $n = 8$ ($N = 10$), completeness of the `13`-denominator exceptional set $E^8(K) = \{33, 55, 62, 66, 110, 124, 186, 220, 330, 363, 682, 726, 2046\}$ (`60` residue classes) is `PROVED` in `gcy-p91` (`H7`).
   - All `12/13` denominators other than `e = 220` (`40` certificates in `inputs/certs_n8_nokang.json` plus `124, 186, 682, 2046` in `inputs/alg1_all_certificates.json`) decompose to **remainder `0`** inside $D_e + \widetilde{S}_e$, verified live for all `60` residues (`COMPUTED` in Stage 1 of `scripts/verify_ym8_e220_bridge.py`). Every `S`-generator with `k / gcd(i, k) < 3` is verified pure linear in $D_e$.
   - Thus $Y_m^8$ depended on `[Kan16]` **solely** through `e = 220`, $S_{220} = \{30, 130, 150, 190\}$.

2. **Why Abelian `D_d + \tilde{S}_d + B_d^2 + *-split` Cannot Clear `e = 220` (`PROVED` + `COMPUTED`):**
   - In `CertsE220.lean` (`all_e220_ok`, `axioms=[]`) and Stage 2 of `verify_ym8_e220_bridge.py`, all `4` residues `[m]_{220} \in \{30, 130, 150, 190\}` share the identical length-`5` remainder `rem_tup = [38, 58, 78, 158, 218]` at `d = 220`.
   - Padding by $\varepsilon_{220} = (110)$ gives `[38, 58, 78, 110, 158, 218] = 2 \cdot (19, 29, 39, 55, 79, 109) = (-1) \cdot (2 \cdot W_{110,2}) \pmod{220}`.
   - The explicit $\mathbb{F}_2$ parity witness $\phi_{220}$ (`58` nonzero entries in `inputs/w110_witnesses.json`) is orthogonal mod `2` to **all** `1,449` generators of $D_{220} + \widetilde{S}_{220}$ (`PROVED` in `cert_w110_d220_f2_parity_obstruction`) and all `242` grade-2 Hodge quadruples $B_{220}^2$ (`COMPUTED` in Stage 4), while evaluating to **`1 (mod 2)`** on `rem_tup`, `2 * W_110_2`, and all `4` test vectors $\alpha_0(m)$ ($m \in \{30, 130, 150, 190\}$). Hence abelian Shioda induction (`D_220 + \tilde{S}_220 + B_220^2`) is provably blocked at `d = 220`.

3. **Breaking the Parity Wall via Non-Abelian $S_5$ Conic Bundle $Z''$ (`gcy-p83`, `PROVED (polynomial identity)` + `CONDITIONAL (geometry)`):**
   - The intermediate non-abelian quotient $Z'' = X_{110}^4 / (H_W \rtimes S_{\{0,1,3,4,5\}})$ (`|H_W| = 110,000`, `|G''| = 13,200,000`, Hodge diamond `[0, 27, 156, 27, 0]`) maps to the degree-`12` conic bundle $Z''_{\mathrm{mod}} = \{q^2 = u \cdot \Phi_{11}(e_1, e_2, e_3, e_4, u^5)\} \subset \mathbb{P}(1, 2, 3, 4, 1, 6)$. Here `conic_bundle_parametrization_identity` is **`PROVED (polynomial identity)`** in Lean `4.34.1`, while dominance and birationality of $\Psi$ and $Z'' \sim_{\mathrm{bir}} Z''_{\mathrm{mod}}$ (from `gcy-p83`, not Lean-checked and not in an external published paper) are **`CONDITIONAL (geometry)`**. Under Hironaka (1964, `CITED`), any smooth resolution $\widetilde{Z''}$ is uniruled and satisfies the rational Hodge Conjecture by **Conte–Murre (1978, `CITED`)**.
   - Zero-leak $S_5$-descent (`PROVED` in `checkMordW110bS5Descent`, `8` blocks, `0` leak into $H_{\alpha_2}^\perp \setminus M_{\mathrm{ord}}(W_{110,2})$), Deligne (1974, `CITED`), $P_{H_{\alpha_2}}$ projection, and $\mathbb{Q}[\sigma_0]$-irreducibility of $M_{\mathrm{ord}}(W_{110,2}) \cong \mathbb{Q}(\zeta_{110})$ (`dim = 40`) give $M_{\mathrm{ord}}(W_{110,2}) \subseteq \mathfrak{C}_{110}^4$ (`CONDITIONAL`).
   - Lifting to degree `220` (`[MMRV26]` Prop. 3.2, `CITED`), Galois scaling by `219 ≡ -1 (mod 220)`, deleting $\varepsilon_{220} = (110)$ (`[MMRV26]` Def. 3.10, Def. 3.11, Rem. 3.12, Prop. 3.8, `CITED`), adding $D_{220} + \widetilde{S}_{220}$ (`CertsE220.lean`, `PROVED`), and pulling back / pushing forward along `[PV]` Props. 2.1–2.2 (`H1`, `H4`, `CITED`) yield $\alpha_0(m) \in \mathfrak{C}_{220}^8$ and algebraicity of the `e = 220` orbit on $Y_m^8$ for **every** $m \ge 2$ with $[m]_{220} \in S_{220}$ — with zero `[Kan16]` and zero `[MMRV26]` Thm 1.1.

---

## 3. Small-$m$ & Parity Edge-Case Audit ($m = 2$, $2m = 4$, Odd vs Even $m$, All $m \ge 2$)

1. **$m = 2$ (Degenerate Monomial Covering, Smooth Quadric $Y_2^8$, `PROVED` + `CITED`):**
   - At $m = 2$, $d(2) = \frac{(2-1)^{10} - (-1)^{10}}{2} = 0$, and the Klein exponent matrix $A$ has $\det(A) = 0$, so Pastrana–Villaflor's monomial map $\phi : X_{md}^8 \dashrightarrow Y_m^8$ is **not defined** at $m = 2$.
   - However, $Y_2^8 = \{y_0 y_1 + y_1 y_2 + \cdots + y_9 y_0 = 0\} \subset \mathbb{P}^9$ has symmetric Hessian matrix $2M$ ($10 \times 10$ circulant with `1` at $(j - i) \equiv \pm 1 \pmod{10}$). Unlike dimensions $n \in \{6, 10, 14\}$ where $4 \mid (n+2)$ forces zero eigenvalues $\cos(\pi/2)=0$, here $N = 10 \not\equiv 0 \pmod 4$. Lean certificate `cert_Y2_8_smooth_quadric` (`PROVED`) proves $(2M) \cdot B = -2 I_{10}$ for an explicit integer matrix $B$, and `bareiss_det_int` (`COMPUTED`) gives $\det(2M) = -4 \neq 0$.
   - Thus $Y_2^8$ is a **smooth 8-dimensional quadric hypersurface** in $\mathbb{P}^9$. Its rational Hodge Conjecture holds classically (`CITED`: Lefschetz hyperplane theorem + Schubert calculus of the two linear $\mathbb{P}^4$ rulings spanning $V(0)$), with zero `[Kan16]`. Moreover, $2 \notin S_e$ for all `13` denominators in $E^8(K)$.

2. **Odd $m \ge 3$ (`PROVED` in Lean `odd_m_klein_num_odd`):**
   - For every odd $m \ge 3$, $m - 1$ is even $\ge 2$, so $(m - 1)^{10} - 1$ is odd. Hence $d(m) = \frac{(m - 1)^{10} - 1}{m}$ is **odd**, so $220 \nmid d(m)$ (`e = 220` never occurs for odd $m$).
   - Odd $m$ can enter $E^8(K)$ only through odd denominators `{33, 55, 363}` (smallest $m = 5 \in S_{55}$), all of which reduce to remainder `0` in `inputs/certs_n8_nokang.json`.

3. **Even $m \ge 4$ ($m \equiv 0 \pmod 4$ vs $m \equiv 2 \pmod 4$, `PROVED` in Lean `s220_divides_klein_num`):**
   - For even $m \ge 4$, factoring $(m - 1)^{10} - 1 = \bigl((m - 1)^2 - 1\bigr)\sum_{j=0}^{4} (m - 1)^{2j} = m(m - 2)\sum_{j=0}^{4} (m - 1)^{2j}$ gives $d(m) = (m - 2)\sum_{j=0}^{4} (m - 1)^{2j}$. Since $m - 1$ is odd, the $5$-term sum of odd squares is odd ($v_2 = 0$), so $v_2\bigl((m - 1)^{10} - 1\bigr) = v_2(m) + v_2(m - 2)$ and subtracting $v_2(m)$ yields $v_2(d(m)) = v_2((m - 1)^{10} - 1) - v_2(m) = v_2(m - 2)$ (matching `[PV]` Lemma 3.2, `CITED`). When $4 \mid m$, $m - 2 \equiv 2 \pmod 4$, so $v_2(d(m)) = 1$, $4 \nmid d(m)$, and $e = 220$ cannot appear (for example $m = 4$, $2m = 8$, gives $d(4) = (3^{10}-1)/4 = 14762 = 2 \cdot 11^2 \cdot 61$).
   - Whenever $m \ge 2$ satisfies $[m]_{220} \in S_{220} = \{30, 130, 150, 190\}$, we have $m \ge 30$, $m \equiv 2 \pmod 4$ ($4 \mid d(m)$), $5 \mid m$, and $11 \mid d(m)$. Lean's all-quantified theorem `s220_divides_klein_num` (`PROVED`) establishes $(220 \cdot m) \mid ((m - 1)^{10} - 1)$ for **every** $m \ge 2$ in those `4` residue classes.

4. **Transfer Across Arbitrary $m \ge 30$ with $[m]_{220} \in S_{220}$ (`PROVED` + `CONDITIONAL` on `H1`, `H4`):**
   - By `[PV]` Prop. 2.1–2.2 (`H1`, `CITED`), for $i = d/220$, $\alpha(i) \cdot B = \frac{md}{220}(-(1-m)^9, \dots, -1)$ is the `(md/220)`-lift to $X_{md}^8$ of a unit multiple of $\alpha_0(m) = (1, 1-m, \dots, (1-m)^9) \in \mathfrak{B}_{220}^8$ (verified explicitly on the $10 \times 10$ matrix $A, B = \operatorname{adj}(A)$ in Stage 2 for $m \in \{30, 130, 150, 190, 250\}$).
   - Because $\alpha_0(m)$ depends solely on $[m]_{220}$ (`[1, 191, 181, 31, 201, 111, 81, 71, 141, 91]` up to coordinate permutation across all `4` residues), proving $\alpha_0(m) \in \mathfrak{C}_{220}^8$ for the `4` residues discharges `e = 220` for **all** $m \ge 2$ (`H4`, `[MMRV26]` Prop. 3.2 & 3.4).

---

## 4. Exact Arrow-by-Arrow Algebraic Bridge (`[38, 58, 78, 158, 218]` $\leftrightarrow$ `W_110_2` $\leftrightarrow$ $Z''$)

1. **Conic-Bundle Algebraicity of `W_110_2` on $X_{110}^4$ (`gcy-p83`, `PROVED (polynomial identity)` + `CONDITIONAL (geometry)`):**
   - $W_{110,2} = [1, 31, 55, 71, 81, 91] \in \mathfrak{B}_{110}^4$.
   - `G'' = H_W \rtimes S_{\{0,1,3,4,5\}}` (`|H_W| = 110,000`, `|G''| = 13,200,000`) gives $Z'' = X_{110}^4 / G''$.
   - **`PROVED (polynomial identity)`:** `conic_bundle_parametrization_identity` in `BridgeProofs.lean` proves the exact all-quantified integer identity $n_q^2 = u (c_2 n_4^2 + c_1 n_4 d + c_0 d^2)$ whenever $y^2 = u c_0$, and `cert_Zpp_descent_and_conic_bundle` certifies the `p_11` test evaluations, smooth fiber `(1, -3, -3, -1)` (`C_2 = -88 != 0`, `disc = 266937`), and `h^{4,0} = 0` degree inequalities.
   - **`CONDITIONAL (geometry from gcy-p83, not Lean-checked)`:** In `gcy-p83`, the morphism $X_{110}^4 \to Z''_{\mathrm{mod}} \subset \mathbb{P}(1, 2, 3, 4, 1, 6)$ has generic projective fiber cardinality `13,200,000 = |G''|` (`Z'' \sim_{\mathrm{bir}} Z''_{\mathrm{mod}}`), and the stereographic map $\Psi : Y \times \mathbb{P}^1_t \dashrightarrow Z''_{\mathrm{mod}}$ is dominant of degree `2` over the irreducible threefold $Y = \{y^2 = u C_0(1, e_2, e_3, u)\}$. Applying Hironaka's resolution of singularities (1964, `CITED`) yields a smooth uniruled projective fourfold $\widetilde{Z''}$, which satisfies the rational Hodge Conjecture by **Conte–Murre (1978, `CITED`)**. Resolving $X_{110}^4 \dashrightarrow \widetilde{Z''}$ via $\widetilde{X} \xrightarrow{\varepsilon} X_{110}^4$ and $\widetilde{X} \xrightarrow{\tilde{\pi}} \widetilde{Z''}$ yields $\varepsilon_* \tilde{\pi}^* \rho^* (\pi^*)^{-1}(\eta) = \eta$ for all $\eta \in H^{2,2}(X_{110}^4, \mathbb{Q})^{G''}$ (**Deligne 1974, `CITED`**).
   - **`PROVED` (descent combinatorics) + `CONDITIONAL` (algebraicity transfer):** `checkMordW110bS5Descent` proves `8` $S_5$-blocks inside $M_{\mathrm{ord}}(W_{110,2})$ with `0` leak into $H_{\alpha_2}^\perp \setminus M_{\mathrm{ord}}(W_{110,2})$. Applying $P_{H_{\alpha_2}}$ yields a nonzero algebraic class in $M_{\mathrm{ord}}(W_{110,2}) \cap H^{2,2}(X_{110}^4, \mathbb{Q})$, and irreducibility of $M_{\mathrm{ord}}(W_{110,2}) \cong \mathbb{Q}(\zeta_{110})$ (`dim = 40`) under $\sigma_0 = (\zeta_{110}, 1, 1, 1, 1, 1)$ forces $M_{\mathrm{ord}}(W_{110,2}) \subseteq \mathfrak{C}_{110}^4$ (`CONDITIONAL`).

2. **Lift & Orbit Match (`PROVED` in `cert_e220_orbit_and_lefschetz_bridge`, `CONDITIONAL` on `H4`):**
   - $(19, 29, 39, 55, 79, 109) \equiv 109 \cdot W_{110,2} \pmod{110}$ lies in $M_{\mathrm{ord}}(W_{110,2}) \subseteq \mathfrak{C}_{110}^4$.
   - Lifting to degree `220` (`[MMRV26]` Prop. 3.2, `CITED`) places `rem6E220 = [38, 58, 78, 110, 158, 218]` in $\mathfrak{C}_{220}^4$, where `219 * rem6E220 mod 220 = 2 * W_110_2 = [2, 62, 110, 142, 162, 182]`.
   - *(Companion `X_{220}^4` primitive wall)*: `W_110_m220 = [1, 62, 111, 142, 162, 182]` closes from `2 * W_110_2` via the Lefschetz `(1,1)` grade-2 Hodge quadruple `[1, 110, 111, 218]` (`H5`), verified by `sortNat (orbW110m220 ++ [2, 110]) = sortNat (twoW110b ++ [1, 111])`.

3. **Deletion of $\varepsilon_{220} = (110)$ via Exact `[MMRV26]` Quotations (`CITED` + `PROVED`):**
   To address whether `[MMRV26]` Proposition 3.8 covers deleting a single middle element $d/2$ (rather than only pairs $(a, d-a)$), we quote `[MMRV26]` (`arXiv:2609.27301v2`, `sections/s03.tex`) verbatim:
   - **Definition 3.10 (`[MMRV26]`):** *"Let $d\in\mathbb{N}$ be an even number. Then we define $\varepsilon_d:=\left(\frac{d}{2}\right)\in\mathfrak{B}^{-1}_d$. Note that $\mathfrak{B}^{-1}_d=\{\varepsilon_d\}$."*
   - **Definition 3.11 (`[MMRV26]`):** *"Let $n\in\mathbb{Z}_{\ge -1}$ odd, $m\in\mathbb{N}^{n+2}$ and $d:=\text{lcm}(m)$. We define the set of algebraic tuples $\mathfrak{C}^n_m:=\left\{\alpha\in\mathfrak{A}^n_m: \alpha*\varepsilon_d\in\mathfrak{C}^{n+1}_{(m,d)}\right\}$."*
   - **Remark 3.12 (`[MMRV26]`):** *"Since $\mathfrak{C}^{n+1}_{(m,d)}\subseteq\mathfrak{B}^{n+1}_{(m,d)}$, it follows by (21) that $\mathfrak{C}^n_m\subseteq\mathfrak{B}^n_m$. Noting that $\varepsilon_d*\varepsilon_d=(\frac{d}{2},\frac{d}{2})\in\mathfrak{D}^0_d=\mathfrak{C}^0_d$ it follows that $\varepsilon_d\in\mathfrak{C}^{-1}_d.$"*
   - **Proposition 3.8 (`[MMRV26]`):** *"The lift, permutation, join and deletion preserve algebraic tuples."* Its proof explicitly states: *"For the join and deletion let $\alpha\in\mathfrak{C}^n_m$ and $\alpha'\in\mathfrak{A}^{n'}_{m'}$. We want to show that $\alpha'\in\mathfrak{C}^{n'}_{m'}\Longleftrightarrow\alpha*\alpha'\in\mathfrak{C}^{n+n'+2}_{(m,m')}.$"* It explicitly handles all parity combinations including $n$ odd (`n = -1` for $\varepsilon_d \in \mathfrak{C}^{-1}_d$ and `n = 3` for `rem5E220`) via $\varepsilon_{d'}$-padding and `Proposition 3.5`.
   - **Application:** Since `rem6E220 = rem5E220 * \varepsilon_{220} \in \mathfrak{C}_{220}^4`, **Definition 3.11 directly gives `rem5E220 = (38, 58, 78, 158, 218) \in \mathfrak{C}_{220}^3`**, and **Proposition 3.8 + Theorem 4.1 (`[MMRV26]`)** allow deleting both `D_pair` terms (`H2`), the single `D_half` term `[110] = \varepsilon_{220} \in \mathfrak{C}_{220}^{-1}` (`H2`/`H4`), and all `793` `S` terms (`H3`/`H4`, with all `45` sub-threshold `k/gcd(i,k) < 3` terms verified pure linear in `D_{220}`) in `CertsE220.lean` (`all_e220_ok`). Hence $\alpha_0(m) \in \mathfrak{C}_{220}^8$ for all $m \in \{30, 130, 150, 190\}$.

---

## 5. Exact Dependency List (`H1–H5`, `H7`, `gcy-p83` Geometry & Cited Theorems)

- **For $Y_m^8$ (all $m \ge 2$):**
  - `H1` (`CITED`): `[PV]` Prop. 2.1, Prop. 2.2, Remark 2.1, (3.1).
  - `H2` (`CITED`): Linear cycles on Fermat varieties are algebraic (`[Ran81]`, `[Shi79]`, `[MMRV26]` Prop. 3.6).
  - `H3` (`CITED`): Aoki standard cycles are algebraic (`[Aok83]`, `[Aok87]`, `[MMRV26]` Prop. 3.7).
  - `H4` (`CITED`): Lift, join, deletion, permutation preserve algebraicity (`[MMRV26]` Defs. 3.10–3.11, Rem. 3.12, Props. 3.2–3.8, Thm 4.1).
  - `H7` (`PROVED` in `gcy-p91` for $N \le 10$): Completeness of $E^8(K)$ (`13` denominators, `60` residues).
  - `gcy-p83` geometric steps (`CONDITIONAL`, not Lean-checked and not in an external published paper): $Z'' \sim_{\mathrm{bir}} Z''_{\mathrm{mod}}$ and dominance/birationality of $\Psi : Y \times \mathbb{P}^1_t \dashrightarrow Z''_{\mathrm{mod}}$.
  - Smooth quadric cohomology ($m = 2$, `CITED`), Hironaka (1964, `CITED`), Conte–Murre (1978, `CITED`), Deligne (1974, `CITED`).
  - **Eliminated completely:** `[Kan16]` (`H6`) and `[MMRV26]` Thm 1.1 (`H8`).
- **Additional for companion `W_110_m220` on $X_{220}^4$:** `H5` (`CITED`, Lefschetz `(1,1)` on Fermat surface $X_{220}^2$ for `[1, 110, 111, 218]`).
- **Explicitly `OPEN`:** Lean mechanization of the cited algebraic-geometry steps (`H1–H5`, Hironaka, Conte–Murre, Deligne) and the `gcy-p83` geometric steps ($Z'' \sim_{\mathrm{bir}} Z''_{\mathrm{mod}}$ and dominance/birationality of $\Psi$), independent external peer review of `gcy-p91`, `gcy-p83`, and this bridge, and the general Clay Millennium Hodge Conjecture for arbitrary smooth projective complex varieties.

---

## 6. Bundled Inputs & Verification Architecture

### Bundled Inputs (`inputs/`, `MANIFEST.sha256`, SHA-256 Pinned in `scripts/verify_ym8_e220_bridge.py`)
- `inputs/alg1_all_certificates.json` (`5,776,163` bytes): `e8c0ed8b0e83a6e21513aee6adf031ade4803b69803e8d16f3f55032baf53065`
- `inputs/certs_n8_nokang.json` (`3,864,628` bytes): `236d3a1c51bca501f82c496583329151010fc38c518b730ca1b0e89ea270c2db`
- `inputs/exceptional_n8.json` (`1,901` bytes): `8ab232f2a439f5f2109440552292bc7d2d8694475f284d677412fd1b4f8d7c94`
- `inputs/hodge_nonabelian_certificates.json` (`196,204` bytes): `685288cf04631f39c37a9ff7c66ec896a47a714086002bdc4f91b0cc362e6cba`
- `inputs/w110_witnesses.json` (`2,840` bytes): `87c4b023b7be3a44d456b14aee4b171a12fa593611433b1afecbfc4e1d34540f`
- `inputs/MANIFEST.sha256`: `89b74dfa616cf6558887305bc175e0d54a45046f3449fab5b064551c9486adfb`

### Pure-Python Stage 0 Runner (`scripts/verify_bundle.py`) & Bridge Verifier (`scripts/verify_ym8_e220_bridge.py`)
- `scripts/verify_bundle.py` refuses symlinks and duplicate manifest entries, verifies `SHA256SUMS.txt` 1-to-1 and `inputs/MANIFEST.sha256`, enforces `0` AST `assert` statements and `0` float literals across `scripts/*.py`, enforces prose/citation parity, copies the bundle to an isolated temporary directory, executes `scripts/verify_ym8_e220_bridge.py` (`9/9` isolated `python3 -B -O -I` planted negative controls exiting `1`: `corrupt_alg1_e220_coeff`, `delete_e220_residue_190`, `delete_e62_from_nokang`, `false_m2_singular`, `false_lefschetz_link`, `tampered_phi220_witness`, `tampered_hw_order`, `tampered_p11_term`, `tampered_input_sha256`), and enforces `zero_write=True` on both the source tree and temporary copy.

### Zero-Mathlib Lean `4.34.1` Package (`lean/`)
- `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.34.1`) compile `HodgeChecker.lean`, `CertsE220.lean`, `BridgeProofs.lean`, and `VerifyAll.lean` with `-DwarningAsError=true`. Note: compiling `CertsE220.lean` requires **`> 7 GB` RAM**; `HodgeChecker.lean`, `BridgeProofs.lean`, and `scripts/verify_bundle.py` run cleanly in `< 2 GB` RAM.
- `lake env leanchecker VerifyAll` replays the kernel proof term independently; `CheckReplay.lean` enforces `trustLevel = 0`, `0 Classical.choice`, `0 sorryAx`, and `0 Lean.ofReduceBool`.
- `PlantedFault.lean` contains `4` deliberate false statements that must fail (`exit 1`) via kernel `decide` refutation.

---

## 7. Prior Art Attributed ("Shoulders of Giants", `CITED`)

- [1] W. V. D. Hodge, *The topological invariants of algebraic varieties*, Proc. Internat. Congr. Math. (1950), Vol. 1, AMS (1952), 182–192.
- [2] P. Deligne, *The Hodge Conjecture*, Clay Mathematics Institute Millennium Problem Description (2000).
- [3] S. Lefschetz, *L'Analysis Situs et la Géométrie Algébrique*, Gauthier-Villars, Paris (1924).
- [4] H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic zero: I–II*, Ann. of Math. (2) 79 (1964), 109–326.
- [5] P. Deligne, *Théorie de Hodge. III*, Publ. Math. IHÉS 44 (1974), 5–77.
- [6] A. Conte and J. P. Murre, *The Hodge conjecture for fourfolds admitting a covering by rational curves*, Math. Ann. 238 (1978), 79–88.
- [7] T. Shioda and T. Katsura, *On Fermat varieties*, Tohoku Math. J. (2) 31 (1979), 97–115.
- [8] T. Shioda, *The Hodge conjecture for Fermat varieties*, Math. Ann. 245 (1979), 175–184; *An explicit algorithm for computing the Picard number of certain algebraic surfaces*, Amer. J. Math. 108 (1986), 415–432.
- [9] Z. Ran, *Cycles on Fermat hypersurfaces*, Compositio Math. 42 (1980/1981), 121–142 (`[Ran81]`).
- [10] N. Aoki, *On some arithmetic problems related to the Hodge cycles on the Fermat varieties*, Math. Ann. 266 (1983), 23–54 (`[Aok83]`); *Some new algebraic cycles on Fermat varieties*, J. Math. Soc. Japan 39 (1987), 385–396 (`[Aok87]`).
- [11] M. Miranda, H. Movasati, L. Rufino, and R. Villaflor, *Lengths of Hodge characters in Fermat varieties*, `arXiv:2609.27301v2` (2026) (`[MMRV26]`).
- [12] M. Pastrana and R. Villaflor, *Hodge cycles of Klein hypersurfaces*, `arXiv:2611.29763v1` (2026) (`[PV]`).
- [13] Sonny, `gcy-p91-hodge-klein-completeness-v2` (`10.5281/zenodo.24803288`, 2026) and `gcy-p83-hodge-fermat-110-conic-bundle-v1` (`10.5281/zenodo.24655137`, 2026), together with the Lean 4 team (`leanprover/lean4` `v4.34.1`).
