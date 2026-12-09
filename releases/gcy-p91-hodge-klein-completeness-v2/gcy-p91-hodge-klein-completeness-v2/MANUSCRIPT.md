# Completeness of the Pastrana–Villaflor Exceptional Denominators and Algorithm 1 Hodge-Conjecture Verification for Klein Hypersurfaces (n = 4, 6, 8, 10, 12, 14)

**Sonny** (https://gocheckyourself.org) · bundle `gcy-p91-hodge-klein-completeness-v2` · version 2.0.0 · **GCY Standard** (Full Deposit)

Every claim carries one label: **PROVED** (written proof here; computer-assisted where a finite computation is part of the proof), **COMPUTED** (finite machine check, reproduced by `scripts/verify_bundle.py` and `scripts/verify_alg1_all.py`), **CITED** (from published or public preprint literature), **CONDITIONAL** (explicitly naming every cited hypothesis `H1–H8`), **CONJECTURED**, or **OPEN**.

---

## Abstract

Building directly on Pastrana and Villaflor (`arXiv:2611.29763` [PV]), M. Miranda, H. Movasati, L. Rufino, and R. Villaflor (*Lengths of Hodge characters in Fermat varieties*, `arXiv:2609.27301v2` [MMRV26]), Aoki, Shioda, Ran, K. Momihara (`arXiv:2011.14523`, `arXiv:2011.14528`), and S.-J. Kang ([Kan16]), we establish combinatorial completeness of the exceptional denominator sets $E^n(K)$ for $n = 4, 6, 8, 10, 12, 14$ and explicit Algorithm 1 algebraic-cycle decompositions across all `73` exceptional denominators (`143` certificates in `data/alg1_all_certificates.json`, plus `40` `n=8` remainder-`0` certificates in `data/certs_n8_nokang.json`):

- **Combinatorial completeness (`PROVED` for $n=4,6,8$ via `v1`, reviewed by both seats; `COMPUTED` for $n=10,12,14$ by two implementations (one seat) of the same Lemma C pipeline, Claude replay at $N=14$ only, plus a lemma-free brute-force search by both seats agreeing for $e \le 10^6$):**
  - $n = 4$: $E^4(K) =$ `{14, 21, 28, 39, 42, 78, 84, 126, 156, 168, 210}` (`11` denominators, `30` residue classes).
  - $n = 6$: $E^6(K) =$ `{20, 30, 60, 102, 120, 170, 204, 510}` (`8` denominators, `26` residue classes).
  - $n = 8$: $E^8(K) =$ `{33, 55, 62, 66, 110, 124, 186, 220, 330, 363, 682, 726, 2046}` (`13` denominators, `60` residue classes).
  - $n = 10$: $E^{10}(K) =$ `{14, 20, 21, 28, 30, 39, 42, 52, 60, 70, 78, 84, 90, 105, 120, 126, 140, 155, 156, 168, 180, 182, 195, 210, 234, 280, 310, 360, 390, 420, 546, 620, 630, 910, 1170, 1638, 2730, 8190}` (`38` denominators, `192` residue classes).
  - $n = 12$: $E^{12}(K) =$ `{254, 508, 762, 3279, 6558, 10922, 32766}` (`7` denominators, `42` residue classes).
  - $n = 14$: $E^{14}(K) =$ `{20, 30, 60, 68, 102, 120, 136, 170, 204, 255, 272, 510, 1542, 2570, 7710, 8738, 26214, 43690, 131070}` (`19` denominators, `122` residue classes).

- **Hodge conjecture for $Y_m^{10}$ and $Y_m^{12}$ without [Kan16]:** We verify the Hodge conjecture for $Y_m^{10}$ and $Y_m^{12}$ for all $m \ge 2$ assuming `H1–H5` and `H7` (published results and completeness; Kang `[Kan16]` is NOT used, because a degree-`390` lifted decomposition for `n=10, e=195` yields remainder length `3` plus $\varepsilon_{390}$, a Hodge character on the Fermat surface $X_{390}^2$ covered by Lefschetz `(1,1)`).

- **Conditional and open dimensions ($n = 6, 8, 14$):**
  - For $n = 8$, we verify the Hodge conjecture for $Y_m^8$ for all $m \ge 2$ (`CONDITIONAL` on `H1–H5`, `H7`, and `[Kan16]` Cor. 3.2 only through the single orbit `e = 220`, $S_{220} = \{30, 130, 150, 190\}$; the other `12` denominators `{33, 55, 62, 66, 110, 124, 186, 330, 363, 682, 726, 2046}` reduce directly to remainder `0`).
  - For $n = 6$, the conclusion holds for `[m]_{204} \notin \{20, 44, 128, 152\}` (`CONDITIONAL` on `H1–H8`), while `e = 204` ($\xi_{68}$, length `8` upper bound only) remains `OPEN`.
  - For $n = 14$, `18/19` denominators give zero remainder (for every $m \ge 2$ with `[m]_{255} \notin \{23, 29, 38, 59, 83, 98, 164, 194\}`: `CONDITIONAL` on `H1–H5` and `H7`), while `e = 255` (length `16` upper bound only) remains `OPEN`.

- **Binary-rotation identity (`PROVED`):** Explicit telescoping identity in $D_e + S_e$ for every even $N = n+2 \ge 4$, $e = 2(2^N - 1)$, $m = 2^{N-1}$ (scoped to a single Galois orbit per dimension; does not establish Hodge for a family by itself).

---

## 0. Explicit Hypotheses (`H1–H8`) and Priority (`CITED` / `OPEN`)

Every Hodge-conjecture statement above is explicit about its dependencies:
- **H1 (`CITED`):** [PV] Prop. 2.1, Prop. 2.2, Remark 2.1, (3.1): Hodge for $Y_m^n$ holds iff $\alpha_0 \in \mathfrak{C}_e^n$ for all $e \in E_m^n(K)$, where $\alpha_0 = (1, u, \dots, u^{n+1})$ and $u = 1 - m \bmod e$; characters in $D_m^n(K)$ are algebraic (Prop. 2.2).
- **H2 (`CITED`):** Linear cycles on Fermat varieties are algebraic (Ran; Shioda; [MMRV26] Prop. 3.6).
- **H3 (`CITED`):** Aoki standard cycles are algebraic ([MMRV26] Prop. 3.7, proof deferred to Aoki).
- **H4 (`CITED`):** Lift, join, deletion, and permutation preserve algebraicity, and a Hodge character in $D + \widetilde{S}$ lifts to an algebraic cycle ([MMRV26] Props. 3.2–3.5, 3.8, proof of Thm 4.1; Shioda's inductive structure).
- **H5 (`CITED`):** Lefschetz `(1,1)` theorem for Fermat surfaces $X_d^2$ (covers remainder length $\le 4$ or length `3` + $\varepsilon$).
- **H6 (`CITED`, NOT used for $n=10,12$; acceptance in the literature is not uniform):** S.-J. Kang (`[Kan16]`, Bull. Aust. Math. Soc. 93(2), 2016, 223–230), Cor. 3.2, asserting the Hodge conjecture for Fermat fourfolds $X_m^4$ of every degree $m$ (covers remainder length `5` or `6`). Note that three separate references on Fermat fourfolds (`arXiv:2101.04739`, `arXiv:2105.04695`, and `arXiv:2608.18134`) do not cite `[Kan16]` and restrict fourfolds to small degrees or $\gcd(m,6)=1$. Here `[Kan16]` enters for `n = 6` and strictly for the lone `e = 220` orbit in `n = 8`.
- **H7 (`PROVED` in `v1` for $N \le 10$; general-$N$ statement in `§4`, finite checks `COMPUTED` for $N=12, 14, 16$):** Lemma R, Lemma X ([PV] Prop. 3.1 / Aoki Dirichlet-character necessity; Washington GTM 83 Ch. 4), and covering inequality Lemma C. Note that the general-$N$ Lemma C formula itself was reviewed line by line only in `n <= 8`; for `n = 10, 12, 14` its outputs agree across two implementations (from one seat) of the same Lemma C pipeline, Claude replay at `N = 14` only, and exhaustive lemma-free brute force by both seats up to $10^6$.
- **H8 (`CITED`, $e = 220$ at $n = 8$ and $n = 6$ inheritance only):** [MMRV26] Thm 1.1 (`d < 65`, `d != 44, 51, 52`) and Aoki's reduction ([MMRV26] Cor. 4.2) for denominators discharged in [PV] by citation (note `40` exact remainder-`0` certificates in `data/certs_n8_nokang.json` remove `[MMRV26]` Thm 1.1 from all `n = 8` denominators except `e = 220`).

- **Literature notes on [PV] (`CITED` / `OPEN`):**
  1. [PV] Thm 4.1 searches $e \le 10^7$ ($n = 2,4,6$) and $e \le 10^6$ ($n = 8$), giving inclusions $E_m^n \subseteq \dots$, whereas [PV] Thm 0.4 and Cor. 0.5 state equalities for $m \le 10^7$ and $m \le 10^6$. The paper does not supply the intermediate step connecting an $e$-bound to an $m$-bound; proving full $e$-completeness removes the $m$-restriction altogether.
  2. For `n = 8, e = 220`, [PV]'s own decomposition leaves $\xi_{55}$; [MMRV26] Thm 1.1 covers degree `55` (Table 4 representative $(19,29,39,79,109)_{110}$ of length `5`), so $\xi_{55}$ appears already covered under [MMRV26] + `[Kan16]`.
  3. On `e = 60, f = 4`: both $\langle 17 \rangle$ and $\langle 23 \rangle$ satisfy Lemma R (`Stage 7`). Source context on a secondary Aoki restatement remains `OPEN`.

---

## 1. Input Reduction and Lemma R (`CITED` / `PROVED`)

For $e \ge 3$ and a residue $m \bmod e$, put $N = n+2$ and $u = 1 - m \bmod e$. By [PV] (4.1), $e \in E_m^n(K)$ iff:
- (i) $\sum_{j<N} u^j \equiv 0 \pmod{e}$;
- (ii) $u^j \not\equiv 0 \pmod{e}$ for all $j$;
- (iii) $\sum_{j<N} \langle t u^j \rangle_e = (N/2) e$ for every unit $t \bmod e$;
- (iv) $e \nmid u^h + 1$ for every $h \mid N/2$.

**Lemma R (`PROVED`).** Let $H = \langle u \rangle \le (\mathbb{Z}/e)^*$ and $k = |H|$. Conditions (i)–(iv) hold iff $\gcd(u,e)=1$, $k \mid N$, $-1 \notin H$, and $\sum_{h \in H} \langle t h \rangle_e = k e / 2$ for every unit $t \bmod e$. Moreover $E^n(K) = \bigcup_{f \mid n+2} F_f$ where $F_f$ corresponds by Stickelberger purity ([M1] Prop. 2.7; Momihara [M2] Problem 6.3) to Aoki's $P_f^*$.

---

## 2. Character Necessity and Lemma C (`PROVED`)

For $e = \prod q_i$ ($q_i = p_i^{a_i}$), put $G_i = (\mathbb{Z}/q_i)^*$, $u_i = u \bmod q_i$, $W_i = \langle -1, u_i \rangle$, $\Gamma_i = G_i / W_i$, $A = \{i : \Gamma_i = 1\}$, $B = \{j : \Gamma_j \neq 1\}$.

**Lemma X (`PROVED` from Washington Ch. 4).** Every odd Dirichlet character $\chi$ of $(\mathbb{Z}/e)^*$ with $\chi(u) = 1$ has a prime $\ell \mid e$ with $\ell \nmid f_\chi$ and $\chi^*(\ell) = 1$.

**Lemma C (`PROVED`).** Choose an odd character $\chi^0$ trivial on $H$ with maximal support; then $I_0 = \{i : \chi_i^0 = 1\} \subseteq A$. Averaging $\chi = \chi^0 \lambda$ over $\lambda \in \widehat{\Gamma}_S$ for any nonempty $S \subseteq B$ yields
$$1 \le \sum_{j \in S} \frac{1}{|\Gamma_j|} + \sum_{i \in A} \frac{1}{\operatorname{ord}_{\Gamma_S}(p_i)}, \qquad \Gamma_S = \prod_{j \in S} \Gamma_j.$$

**Corollary C1 (`PROVED`).** Every anchor satisfies $\varphi(q_i) = |W_i| \le 2N$, yielding finite prime sets $P_A(N)$, and every non-anchor prime power $q_j \parallel e$ satisfies $q_j \mid p^{Nr} - 1$ for some $p \in P_A(N)$ and $r \le R := 2|P_A(N)|$.

---

## 3. Completeness Results Across n = 4..14 (`PROVED` / `COMPUTED` Two-Implementation)

### 3.1 Verification for n = 2, 4, 6, 8 (`N = 4, 6, 8, 10`)
All `1,586,808` candidate `(e, u)` pairs produced by pure-Python and C Lemma C DFS in `data/candidates/` are tested exhaustively in `scripts/verify_bundle.py`:
- $n=2$ (`N=4`): `2,690` candidates (`max_e = 65,520`) -> `4` denominators, `10` classes (`{20, 30, 60, 120}`).
- $n=4$ (`N=6`): `200,474` candidates (`max_e = 53,529,840`) -> `11` denominators, `30` classes (`{14, 21, 28, 39, 42, 78, 84, 126, 156, 168, 210}`).
- $n=6$ (`N=8`): `54,790` candidates (`max_e = 66,406,080`) -> `8` denominators, `26` classes (`{20, 30, 60, 102, 120, 170, 204, 510}`).
- $n=8$ (`N=10`): `1,328,854` candidates (`max_e = 570,623,341,200`) -> `13` denominators, `60` classes (`{33, 55, 62, 66, 110, 124, 186, 220, 330, 363, 682, 726, 2046}`).

### 3.2 Two-Implementation Extension to n = 10, 12, 14 (`N = 12, 14, 16`)
Above $e = 10^6$, we ran **two separate implementations (from one seat) of the same Lemma C + exact unit-sum pipeline** (recorded in `data/completeness_N12_N14_N16.json`, with independent Claude-seat Lemma C replay at `N = 14` only), alongside a lemma-free brute-force sweep by both seats of all $e \le 10^6$:
- **`N = 12` (`n = 10`):**
  - `P_A(12) = {2, 3, 5, 7, 13}`, `R = 10`, `108` non-anchor prime-power choices over `25` prime powers; `1` prime above `3.317e24` (`14551915228363037109375001`) certified by deterministic Pocklington `(n-1)` proof (`src/ntlib.py`).
  - Note on `src/dfs.c` bug fix in v2: `N=12` has `|P_A| = 5 > 4`, which overflowed the static `Bo[MAXB][4]` and `L[4]` buffers of `v1`; raised to `MAXA 16, MAXP 16` with `1ULL << k`.
  - Replay timings (`4` exact workers): `bound.py` `7.84s`, `dfs.c` `208.724s` (`66,915,590` candidates, `max_candidate_e = 605,750,213,184,480`), `exact_test.c` `39.682s`, total `256.246s`.
  - Exact PASS sets (`38` denominators, `192` residues, `max_e = 8190`) match `data/tables/exceptional_n10.json`, the factored exact DFS, and lemma-free brute force `<= 10^6` (`176.6M` roots) element for element. P–V Remark 4.2 lists the same `38` denominators for `e < 10^6`.
- **`N = 14` (`n = 12`):**
  - Factored exact Lemma C DFS (`301,274` candidates up to `4,161,182,160`) and second-seat replay of `bound.py + dfs.c + exact_test.c` match lemma-free brute force `<= 10^6` (`31.3M` roots): `7` denominators, `42` residues, `max_e = 32766`.
- **`N = 16` (`n = 14`):**
  - `P_A(16) = {2, 3, 5, 17}`, `R = 8`, `158` non-anchor prime-power choices over `23` prime powers; `8` primes above `3.317e24` certified by deterministic Pocklington `(n-1)` proofs in `data/completeness_N12_N14_N16.json`.
  - Both `src/dfs.c` and `src/exact_test.c` were extended to `__int128` for candidate parsing/emission/testing because `max_candidate_e = 827,240,261,886,336,764,160` (`~8.27e20`) exceeds `4e18`.
  - Replay timings (`4` exact workers): `bound.py` `30.204s`, `dfs.c` `166.195s` (`64,956,542` candidates), `exact_test.c` `64.502s`, total `260.9s`.
  - Exact PASS sets (`19` denominators, `122` residues, `max_e = 131070`) match `data/tables/exceptional_n14.json`, the factored exact DFS, and lemma-free brute force `<= 10^6` (`78.5M` roots) element for element.

### 3.3 Even Dimensions n <= 30 up to 10^7 (`COMPUTED`)
Exact counts verified in Stage 6 across `data/tables/exceptional_n{n}.json` and `data/tables/summary.json`:

| n | #denominators | #residue classes | max e found |
|---|---|---|---|
| 2 | 4 | 10 | 120 |
| 4 | 11 | 30 | 210 |
| 6 | 8 | 26 | 510 |
| 8 | 13 | 60 | 2046 |
| 10 | 38 | 192 | 8190 |
| 12 | 7 | 42 | 32766 |
| 14 | 19 | 122 | 131070 |
| 16 | 46 | 252 | 524286 |
| 18 | 59 | 470 | 2097150 |
| 20 | 22 | 240 | 8388606 |
| 22 | 108 | 736 | 6710886 |
| 24 | 5 | 60 | 4782966 |
| 26 | 62 | 676 | 6170930 |
| 28 | 138 | 1362 | 9896238 |
| 30 | 24 | 234 | 6684774 |

---

## 4. Binary-Rotation Telescoping Identity for All Even Dimensions (`PROVED`)

**Theorem (Binary-rotation family; `PROVED`).** Let $N = n+2 \ge 4$ be even, $k = 2^N - 1$, $e = 2k$, and $m = 2^{N-1}$.
1. *Closed form of $\alpha_0$:* Since $u = 1 - m \equiv k + 2^{N-1} \pmod{e}$ (same parity, and $2^N \equiv 1 \pmod{k}$), we have $u^j \equiv k + 2^{N-j} \pmod{e}$ for $1 \le j \le N-1$, so $\alpha_0 = (1) + \sum_{j=1}^{N-1} (k + 2^j)$ in $R_e$.
2. *Generators:* Using Aoki's standard characters $s_{2,i} = (i, k+i, -2i, k)$ (`p = 2`, `q = e = 2k` with `k = 2^N - 1 >= 15 >= 3`, `i` odd, no zero entry; depending on `H2` and `H3`):
   - for odd $a \le N-1$, $s_{2, k-2^a} = (k-2^a) + (-2^a) + (2^{a+1}) + (k)$;
   - for even $b$ with $2 \le b \le N-2$, $s_{2, k+2^b} = (k+2^b) + (2^b) + (-2^{b+1}) + (k)$.
3. *Telescoping identity:* Adding the linear cycles $\sum_{a \text{ odd} \le N-1} [(k-2^a)+(k+2^a)]$, adding $s_{2,1}$, subtracting $\sum_{a \text{ odd}} s_{2,k-2^a}$, and adding $\sum_{b \text{ even}, 2 \le b \le N-2} s_{2,k+2^b}$ cancels all $(k)$ terms ($1 - N/2 + (N/2-1) = 0$), cancels all $(k-2^a)$ terms, and telescopes $(\pm 2^j)$ with $-(2^N) = -(k+1)$ cancelling $(k+1)$ from $s_{2,1}$, leaving exactly $\alpha_0 \in D_e + S_e$.
4. *Scope:* For $N \le 16$, $S_e$ forms a single Galois orbit (`e = 510, 2046, 8190, 32766, 131070`), so this identity discharges the largest denominator class in each dimension $n = 6..14$. For $N > 16$, whether $S_e$ contains other orbits is `OPEN`. This identity applies to one orbit per dimension and is not a Hodge theorem for any full family $Y_m^n$ by itself.

---

## 5. Algorithm 1 Algebraic-Cycle Decompositions (`COMPUTED` Exact, 143 + 40 Certificates)

`data/alg1_all_certificates.json` stores `143` exact decompositions and `data/certs_n8_nokang.json` adds `40` `n=8` remainder-`0` decompositions (`4` from Claude at `e = 62` plus `36` from Gemini across `{33, 55, 66, 110, 330, 363, 726}`), all verified by `scripts/verify_alg1_all.py` (rebuilding every $D$-pair, $D$-half, and Aoki standard generator from parameters, verifying nonnegativity and exact Hodge conditions on every remainder, tying certified `(n, e)` and $S_e$ directly to `data/tables/exceptional_n{n}.json` + live Lemma R recomputation, and rejecting `6/6` planted faults including full deletion of `e = 8190` and perturbation on `e = 62`):

- **$n = 6$ (`4` non-$n=2$ denominators):** `102`, `170`, `510` have remainder length `0`; `e = 204` ($\xi_{68}$) has upper-bound remainder length `8` (`OPEN` — recall `rem_len > 6` is only an upper bound and never disproves algebraicity).
- **$n = 8$ (`12/13` denominators at remainder `0`, `[Kan16]` via `e = 220` only):** `124`, `186`, `682`, `2046` (in `data/alg1_all_certificates.json`) plus `33, 55, 62, 66, 110, 330, 363, 726` (`40` certificates in `data/certs_n8_nokang.json`) all have remainder length `0`, removing `[Kan16]` and `[MMRV26]` Thm 1.1 from `12` of the `13` denominators (note `e = 62` has not yet been checked in Lean). Only `e = 220` ($S_{220} = \{30, 130, 150, 190\}$) has remainder length `5` (decomposing via [PV] + [MMRV26] Table 4 on degree `55`, requiring `H6 = [Kan16]` Cor. 3.2; non-reduction below length `5` holds under the search coefficient boxes and lifts rather than proving impossibility).
- **$n = 10$ (`38/38` denominators, ZERO `[Kan16]` dependency):**
  - `34` denominators reduce to remainder length `0` in $D_e + \widetilde{S}_e$.
  - `3` denominators (`120`, `280`, `360`) reduce to remainder length `4` (`Lefschetz (1,1)` on a Fermat surface via `H5`).
  - `1` denominator (`e = 195`, orbit `{18, 24, 63, 174}`) lifts to degree `d = 390` where $\alpha_0(m=18) \in D_{390} + \widetilde{S}_{390} + (25, 205, 355)_{390}$. Adding $\varepsilon_{390} = (195)$ gives a length-`4` Hodge character on $X_{390}^2$, algebraic by `H5` (Lefschetz `(1,1)`), removing `[Kan16]` from $n=10$.
- **$n = 12$ (`7/7` denominators, ZERO `[Kan16]` dependency):** All `7` denominators (`254, 508, 762, 3279, 6558, 10922, 32766`) reduce to remainder length `0` in $D_e + \widetilde{S}_e$.
- **$n = 14$ (`19` denominators):** `18/19` denominators reduce to remainder length `0` in $D_e + \widetilde{S}_e$; `e = 255` (`3·5·17`, reducing to Fermat degrees `85, 51, 15`) stays `OPEN` with ILP upper bound length `16` only.

---

## 6. Reproduce Offline

```bash
python -B -O -I scripts/verify_bundle.py
python -B -O -I scripts/verify_alg1_all.py
python -B -O -I scripts/verify_bundle.py --full
```

---

## References

- [PV] M. Pastrana, R. Villaflor, *Hodge cycles of Klein hypersurfaces*, arXiv:2611.29763v1 (2026).
- [MMRV26] M. Miranda, H. Movasati, L. Rufino, R. Villaflor, *Lengths of Hodge characters in Fermat varieties*, arXiv:2609.27301v2 (2026).
- [Kan16] S.-J. Kang, *Refined motivic dimension of some Fermat varieties*, Bull. Aust. Math. Soc. 93(2) (2016), 223–230.
- [M1] K. Momihara, *Pure Gauss sums and skew Hadamard difference sets*, arXiv:2011.14523.
- [M2] K. Momihara, *Powers of Gauss sums in quadratic fields*, arXiv:2011.14528 (Problem 6.3).
- [Aok97] / [Aok04] N. Aoki, pure non-semi-primitive Gauss sums (`f=3,4`, 1997; Dirichlet criterion, 2004).
- [AS83] N. Aoki and T. Shioda, generators of the Hodge group of Fermat varieties (1983).
- [Ran81] Z. Ran, *Cycles on Fermat hypersurfaces* (1981).
- [Was97] L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer GTM 83, Ch. 4.
- [AMV21] arXiv:2101.04739; survey arXiv:2105.04695; Fermat fourfolds of odd degree `<= 199`: arXiv:2608.18134 (2026).
