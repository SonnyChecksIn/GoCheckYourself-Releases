# Reviewer Sign-Off Allowlist — gcy-p92-krajicek-rank-obstruction-v1-r3.3

This file documents all quantifier-word entries in `claims.json` (`non_claim_allowlist`) for `gcy-p92-krajicek-rank-obstruction-v1-r3.3` under `gcy-claims-v2.5`.

## Signed-Off Quantifier Entries

### Entry 1 (`README.md`)
- **File:** `README.md`
- **Reason:** Primary-source dependency note

```text
**Primary-source dependency (`CITED` / `OPEN`):** All `[K24]` and `[K26]` consequences below are conditional on the `CITED` quotations extracted from `arXiv:2301.10617v3` and `arXiv:2609.35927v2`
```

### Entry 2 (`README.md`)
- **File:** `README.md`
- **Reason:** Offline verifier suite counts

```text
11 cases: 9 exhaustive, 2 sampled at 60 tuples each; 176 designs total; 10 exact survival enumerations; general odd-prime rank-1 system/design witness pairs for `3 <= p <= 19`, exact nonzero-sampling rectangular/local-minor formulas, plus Example 3.3 including the $\mathbf F_3$ $(2,2)$ rank-1 regression control and the H(2) failure control), verifies 155,490 exact rational comparisons, outward slope bounds ($\le 2.9496 < 3.7725 \le$), and integer parameter bounds for 4 ≤ n ≤ 200000 (n = 2, 3 handled separately)
```

### Entry 3 (`paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`)
- **File:** `paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`
- **Reason:** Primary-source dependency disclosure in TeX abstract

```text
All [K24] and [K26] consequences below are conditional on \texttt{CITED} quotations extracted from arXiv \code{2301.10617v3} and \code{2609.35927v2}; verbatim LaTeX
```

### Entry 4 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Written proof steps for Proposition C'

```text
 Run the $2(K-1)$ levels of the tree of Theorem 5.1, which ends at a leaf carrying a pair $(g_t,h_t)$ with $g_t$ linear and $\deg h_t\le d-1$. Continue with the binary search on $(g_t,h_t)$, label the final leaf by the $(i,j)$ found (by any pair if the search runs into $g=0$), and pad with queries $0=?$ to length $e'$; this is possible since $2(K-1)+X\le e'$. If $(g_t,h_t)$ is a conflict pair for $\omega$, then $D_{h_t}(g_t)\ne0$ and $T'(\omega)\in D^\rho\times R^\rho$. So $T'$ errs only where the pair is not a conflict pair, which has probability $\le f_p^K$ over the random coefficients for each fixed $\omega$; averaging over the uniform distribution on $\Omega(n,d)$ and fixing the best coefficients, as in Theorem 5.1, gives $\mathrm{Prob}_\omega[T'\text{ errs}]\le f_p^K$. Lemma 5.2 gives the bound on $\chi$.
```

### Entry 5 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Written mathematical proof steps for anchored lemmas/theorems

```text
 Choose independent uniform coefficient vectors $(u^{(t)},v^{(t)})$, $t=1,\dots,K$, giving pairs $(g_t,h_t)$. The tree runs the two-query test of Lemma 4.2 for $t=1,\dots,K-1$ in sequence, always running all $K-1$ tests so that every path has length $2(K-1)$. A leaf is labelled $(g_t,h_t)$ for the least $t\le K-1$ whose test returned $b\neq 0$, and $(g_K,h_K)$ if none did. For a fixed $\omega$ the $K$ events "test $t$ misses" are independent, each of probability at most $f_p$ (Lemmas 3.2 and 4.1). So the leaf label is a non-conflict with probability at most $f_p^K$. Averaging over $\omega\sim\mu$ and exchanging expectations shows that some fixed choice of coefficients (and hence a deterministic tree $T_\mu$ depending on $\mu$) achieves at most $f_p^K$. $\square$
```

### Entry 6 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Notation bridge linking [K26] parameters to H(d)

```text
We write $C$ for the constant hidden in Lemma 4.4's $O(d\log n)$, and $K$ for the number of tests (to avoid a clash with the step bound $k=k(n)$). We take the elements of $\Omega(n,d)$ to be degree-$d$ $\neg\mathcal{PHP}_n$-designs, as [K26, Thm 3.3] requires. The axioms of $\neg\mathcal{PHP}_n$ have degree $\le 2$ and no $0/1$ root, so H(d) holds for every $d\ge 2$. Since $d=(\log k)^{O(\ell)}$, the requirement $d\le n/2$ restricts $k$: for $k=2^{n^\delta}$ and $d=(\log k)^{a}$ it reads $n^{a\delta}\le n/2$, i.e. $\delta<1/a$ (and $n$ large); this is consistent with Krajíček's "sufficiently small $\delta$".
```

### Entry 7 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Expository quantifier discussion following Remark 6.5

```text
* The hypothesis says "for a $(d,e')$-tree $T'$". The proof runs by contraposition through [K26, Thm 3.3]: a short refutation yields (via [K24, Thm 3.2]) *some* tree $T$ that finds conflict pairs, Lemma 4.4 turns it into some $T'$, and the hypothesis must apply to that $T'$, which is not known in advance. An existential reading would let the hypothesis be met by a tree chosen to behave badly, and the literal for-all reading is trivial by Remark 6.5. If the author intends another reading, Corollary C must be restated; Propositions C and C$'$ (bounds on specific trees) do not depend on the reading.
```

### Entry 8 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* For $2\le d\le n/2$, [K26, Cor. 4.2] constructs maps $L:S(n,d)\to\mathbf F_p$ satisfying conditions 1 and 2 of Definition 3.1; they are $\mathbf F_p$-linear with $L(1)=1$ and vanish on $V(n,d)$ (designs). "For $2\le d\le n/2$ let $\Omega(n,d)$ be the set of all maps $\omega\in\mathsf{Des}(n,d)$" given by a restriction $\rho$ with $n_\rho=2d$ and $L\in\mathsf{Des}(n,d)^\rho$, with $\omega(g):=L(g^\rho)$. **So everything below assumes $2\le d\le n/2$
```

### Entry 9 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Written mathematical proof steps for anchored lemmas/theorems

```text
 Apply Theorem 5.1 to the uniform distribution on $\Omega(n,d)$ (nonempty by Corollary 4.2) to get a $(d,2(K-1))$-tree $T$ that misses a conflict pair with probability $\le f_p^K$. Lemma 4.4 gives $T'$ of height $\le 2(K-1)+Cd\log n\le e'$ that errs only where $T$ misses. Pad to $T''$ and apply Lemma 5.2. Finally $K\ge(e'-Cd\log n)/2\ge (d\log k-1-Cd\log n)/2\ge (d\,n^\delta-d(C\log n+1))/2\ge d\,n^\delta/4$, so $f_p^K\le k^{-c_pd}$. $\square$
```

### Entry 10 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* "Let $\ell\ge 2$. Assume that for a $(d,e')$-tree $T'$ with $d=(\log k)^{O(\ell)}$ and $e'=O(\log n)+O(d\log n)=d(\log k)$ it holds that: $\mathrm{Prob}_{\rho,P}[\chi(P,\rho)=1]\ge k^{-O(1)}$ (3) … Then for all $n\gg1$ any $F_\ell(MOD_p)$-refutation of $\neg\mathcal{PHP}_n$ requires at least $k(n)$ steps." The estimate $e'\le d\log k$ uses "$k\ge n^3/2$ as any refutation of $\neg\mathcal{PHP}_n$ must use all polynomials $Q_{i_1,i_2;j}$".
```

### Entry 11 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Case split inside Lemma 3.2 proof

```text
 Suppose $\omega(x_J)=a^J$ for every squarefree $x_J$ with $|J|\le d$. With Lemma 3.1, linearity and $\omega(1)=1$, $\omega$ agrees with evaluation at $a$ on all of $\mathbf F_p^{\le d}[\bar x]$. Item 3 with $g=1$ gives $f(a)=\omega(f)=0$ for every axiom of degree $\le d$, contradicting H(d). So there is an inclusion-minimal $I$, $|I|\le d$, with $\delta:=\omega(x_I)-a^I\neq 0$. Since $\omega(1)=1$ and $\omega(x_i)=a_i$, $|I|\ge 2$.
```

### Entry 12 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* A path $P$ runs from the root to a leaf; $A(P)$ is the set of all $g-a$ such that $g=?$ is queried on $P$ and $P$ follows the edge $g=a$; $W(P):=\mathrm{Span}(V(n,d)\cup A(P))$. $\chi(P,\rho)=1$ iff $\mathrm{lab}(P)\notin D^\rho\times R^\rho$ and $1\notin\mathrm{Span}(W(P)^\rho)$. "$T'$ errs on $\omega=(\rho,L)$" means $T'(\omega)\notin D^\rho\times R^\rho$.
```

### Entry 13 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* "Let $T$ be a $(d,e)$-tree over $S(n,d)$. Then there is $(d,e')$-tree $T'$ with $e'\le e+O(d\log n)$ such that for any $\omega=(\rho,L)\in\Omega(n,d)$ if $T(\omega)$ is a conflict pair for $\omega$ then $T'(\omega)$ is a pair $(i,j)\in D^\rho\times R^\rho$." (The proof is only sketched in [K26], by a binary search, with a reference.)
```

### Entry 14 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Primary-source dependency disclosure in abstract

```text
**Primary-source dependency (`CITED` / `OPEN`):** all [K24] and [K26] consequences below are conditional on the `CITED` quotations extracted from arXiv `2301.10617v3` and `2609.35927v2`; verbatim reconciliation against the LaTeX source and the published *Proc. AMS*
```

### Entry 15 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Stage 4 summary sentence

```text
The comparison was also checked with rigorous rational bounds for every prime $p<120$, every $S\le 4999$, and $S=2^t$ for $t$ up to $196$ ($155{,}490$ exact cases), with no failure; $S=1$ is trivial ($K=1$, height $0$) (COMPUTED
```

### Entry 16 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Written mathematical proof steps for anchored lemmas/theorems

```text
 Fix $\omega=(\rho,L)\in\Omega(n,d)$ and $h$ with $\deg h\le d-1$. For linear $g$ (no constant term) put $D_h(g):=\omega(gh)-\omega(g)\omega(h)$. By items 1–2 of Definition 2.1, $D_h$ is $\mathbf F_p$-linear in $g$.
```

### Entry 17 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* "Assume that every path in $T'$ has the length $e'$. Then $\mathrm{Prob}_\omega[T'\text{ errs on }\omega]\ge\mathrm{Prob}_{\rho,P}[\chi(P,\rho)=1]$", with $\omega,\rho$ and the path $P$ of $T'$ chosen uniformly.
```

### Entry 18 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Verbatim CITED quotation of Krajicek [K24, Thm 3.2]

```text
* "Let $(h,\mathcal E,L)$ be an ENS- or UENS-refutation of $\mathcal F$ of degree $d$. Let $S:=|\mathcal E|$ and assume $e^{h/p}\ge 2S^2$. Then there is no $(d,h+\log S,S^{-1})$ pseudo-solution of $\mathcal F$."
```

### Entry 19 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Written mathematical proof steps for anchored lemmas/theorems

```text
 *Case 1: some $a_i\notin\{0,1\}$* (possible only for odd $p$). The column $m=x_i$ lies in $\mathcal M$ since $d\ge 2$, and by Lemma 3.1 $B(i,x_i)=\omega(x_i^2)-a_i^2=a_i-a_i^2\neq 0$.
```

### Entry 20 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Mermaid overview diagram label

```text
Theorem 5.1: height 2(K-1), miss prob <= f_p^K, any distribution — PROVED
```

### Entry 21 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Evidence status legend

```text
Every statement carries one label: PROVED (written proof given here)
```

### Entry 22 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Mermaid overview diagram label

```text
Theorem A: no pseudo-solution at Thm 3.2 parameters, all p — PROVED
```

### Entry 23 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Case split inside Lemma 3.2 proof

```text
*Case 2: all $a_i\in\{0,1\}$
```

### Entry 24 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Written proof steps for Proposition C'

```text
 Run the $2(K-1)$ levels of the tree of Theorem 5.1, which ends at a leaf carrying a pair $(g_t,h_t)$ with $g_t$ linear and $\deg h_t\le d-1$. Continue with the binary search on $(g_t,h_t)$, label the final leaf by the $(i,j)$ found (by any pair if the search runs into $g=0$), and pad with queries $0=?$ to length $e'$; this is possible since $2(K-1)+X\le e'$. If $(g_t,h_t)$ is a conflict pair for $\omega$, then $D_{h_t}(g_t)\ne0$ and $T'(\omega)\in D^\rho\times R^\rho$. So $T'$ errs only where the pair is not a conflict pair, which has probability $\le f_p^K$ over the random coefficients for each fixed $\omega$; averaging over the uniform distribution on $\Omega(n,d)$ and fixing the best coefficients, as in Theorem 5.1, gives $\mathrm{Prob}_\omega[T'\text{ errs}]\le f_p^K$. Lemma 5.2 gives the bound on $\chi$.
```

### Entry 25 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Written mathematical proof steps for anchored lemmas/theorems

```text
 Choose independent uniform coefficient vectors $(u^{(t)},v^{(t)})$, $t=1,\dots,K$, giving pairs $(g_t,h_t)$. The tree runs the two-query test of Lemma 4.2 for $t=1,\dots,K-1$ in sequence, always running all $K-1$ tests so that every path has length $2(K-1)$. A leaf is labelled $(g_t,h_t)$ for the least $t\le K-1$ whose test returned $b\neq 0$, and $(g_K,h_K)$ if none did. For a fixed $\omega$ the $K$ events "test $t$ misses" are independent, each of probability at most $f_p$ (Lemmas 3.2 and 4.1). So the leaf label is a non-conflict with probability at most $f_p^K$. Averaging over $\omega\sim\mu$ and exchanging expectations shows that some fixed choice of coefficients (and hence a deterministic tree $T_\mu$ depending on $\mu$) achieves at most $f_p^K$. $\square$
```

### Entry 26 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Notation bridge linking [K26] parameters to H(d)

```text
We write $C$ for the constant hidden in Lemma 4.4's $O(d\log n)$, and $K$ for the number of tests (to avoid a clash with the step bound $k=k(n)$). We take the elements of $\Omega(n,d)$ to be degree-$d$ $\neg\mathcal{PHP}_n$-designs, as [K26, Thm 3.3] requires. The axioms of $\neg\mathcal{PHP}_n$ have degree $\le 2$ and no $0/1$ root, so H(d) holds for every $d\ge 2$. Since $d=(\log k)^{O(\ell)}$, the requirement $d\le n/2$ restricts $k$: for $k=2^{n^\delta}$ and $d=(\log k)^{a}$ it reads $n^{a\delta}\le n/2$, i.e. $\delta<1/a$ (and $n$ large); this is consistent with Krajíček's "sufficiently small $\delta$".
```

### Entry 27 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Expository quantifier discussion following Remark 6.5

```text
* The hypothesis says "for a $(d,e')$-tree $T'$". The proof runs by contraposition through [K26, Thm 3.3]: a short refutation yields (via [K24, Thm 3.2]) *some* tree $T$ that finds conflict pairs, Lemma 4.4 turns it into some $T'$, and the hypothesis must apply to that $T'$, which is not known in advance. An existential reading would let the hypothesis be met by a tree chosen to behave badly, and the literal for-all reading is trivial by Remark 6.5. If the author intends another reading, Corollary C must be restated; Propositions C and C$'$ (bounds on specific trees) do not depend on the reading.
```

### Entry 28 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* For $2\le d\le n/2$, [K26, Cor. 4.2] constructs maps $L:S(n,d)\to\mathbf F_p$ satisfying conditions 1 and 2 of Definition 3.1; they are $\mathbf F_p$-linear with $L(1)=1$ and vanish on $V(n,d)$ (designs). "For $2\le d\le n/2$ let $\Omega(n,d)$ be the set of all maps $\omega\in\mathsf{Des}(n,d)$" given by a restriction $\rho$ with $n_\rho=2d$ and $L\in\mathsf{Des}(n,d)^\rho$, with $\omega(g):=L(g^\rho)$. **So everything below assumes $2\le d\le n/2$
```

### Entry 29 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Written mathematical proof steps for anchored lemmas/theorems

```text
 Apply Theorem 5.1 to the uniform distribution on $\Omega(n,d)$ (nonempty by Corollary 4.2) to get a $(d,2(K-1))$-tree $T$ that misses a conflict pair with probability $\le f_p^K$. Lemma 4.4 gives $T'$ of height $\le 2(K-1)+Cd\log n\le e'$ that errs only where $T$ misses. Pad to $T''$ and apply Lemma 5.2. Finally $K\ge(e'-Cd\log n)/2\ge (d\log k-1-Cd\log n)/2\ge (d\,n^\delta-d(C\log n+1))/2\ge d\,n^\delta/4$, so $f_p^K\le k^{-c_pd}$. $\square$
```

### Entry 30 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* "Let $\ell\ge 2$. Assume that for a $(d,e')$-tree $T'$ with $d=(\log k)^{O(\ell)}$ and $e'=O(\log n)+O(d\log n)=d(\log k)$ it holds that: $\mathrm{Prob}_{\rho,P}[\chi(P,\rho)=1]\ge k^{-O(1)}$ (3) … Then for all $n\gg1$ any $F_\ell(MOD_p)$-refutation of $\neg\mathcal{PHP}_n$ requires at least $k(n)$ steps." The estimate $e'\le d\log k$ uses "$k\ge n^3/2$ as any refutation of $\neg\mathcal{PHP}_n$ must use all polynomials $Q_{i_1,i_2;j}$".
```

### Entry 31 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Case split inside Lemma 3.2 proof

```text
 Suppose $\omega(x_J)=a^J$ for every squarefree $x_J$ with $|J|\le d$. With Lemma 3.1, linearity and $\omega(1)=1$, $\omega$ agrees with evaluation at $a$ on all of $\mathbf F_p^{\le d}[\bar x]$. Item 3 with $g=1$ gives $f(a)=\omega(f)=0$ for every axiom of degree $\le d$, contradicting H(d). So there is an inclusion-minimal $I$, $|I|\le d$, with $\delta:=\omega(x_I)-a^I\neq 0$. Since $\omega(1)=1$ and $\omega(x_i)=a_i$, $|I|\ge 2$.
```

### Entry 32 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* A path $P$ runs from the root to a leaf; $A(P)$ is the set of all $g-a$ such that $g=?$ is queried on $P$ and $P$ follows the edge $g=a$; $W(P):=\mathrm{Span}(V(n,d)\cup A(P))$. $\chi(P,\rho)=1$ iff $\mathrm{lab}(P)\notin D^\rho\times R^\rho$ and $1\notin\mathrm{Span}(W(P)^\rho)$. "$T'$ errs on $\omega=(\rho,L)$" means $T'(\omega)\notin D^\rho\times R^\rho$.
```

### Entry 33 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* "Let $T$ be a $(d,e)$-tree over $S(n,d)$. Then there is $(d,e')$-tree $T'$ with $e'\le e+O(d\log n)$ such that for any $\omega=(\rho,L)\in\Omega(n,d)$ if $T(\omega)$ is a conflict pair for $\omega$ then $T'(\omega)$ is a pair $(i,j)\in D^\rho\times R^\rho$." (The proof is only sketched in [K26], by a binary search, with a reference.)
```

### Entry 34 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Primary-source dependency disclosure in abstract

```text
**Primary-source dependency (`CITED` / `OPEN`):** all [K24] and [K26] consequences below are conditional on the `CITED` quotations extracted from arXiv `2301.10617v3` and `2609.35927v2`; verbatim reconciliation against the LaTeX source and the published *Proc. AMS*
```

### Entry 35 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Stage 4 summary sentence

```text
The comparison was also checked with rigorous rational bounds for every prime $p<120$, every $S\le 4999$, and $S=2^t$ for $t$ up to $196$ ($155{,}490$ exact cases), with no failure; $S=1$ is trivial ($K=1$, height $0$) (COMPUTED
```

### Entry 36 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Written mathematical proof steps for anchored lemmas/theorems

```text
 Fix $\omega=(\rho,L)\in\Omega(n,d)$ and $h$ with $\deg h\le d-1$. For linear $g$ (no constant term) put $D_h(g):=\omega(gh)-\omega(g)\omega(h)$. By items 1–2 of Definition 2.1, $D_h$ is $\mathbf F_p$-linear in $g$.
```

### Entry 37 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Verbatim CITED definitions and lemmas extracted from [K26]

```text
* "Assume that every path in $T'$ has the length $e'$. Then $\mathrm{Prob}_\omega[T'\text{ errs on }\omega]\ge\mathrm{Prob}_{\rho,P}[\chi(P,\rho)=1]$", with $\omega,\rho$ and the path $P$ of $T'$ chosen uniformly.
```

### Entry 38 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Verbatim CITED quotation of Krajicek [K24, Thm 3.2]

```text
* "Let $(h,\mathcal E,L)$ be an ENS- or UENS-refutation of $\mathcal F$ of degree $d$. Let $S:=|\mathcal E|$ and assume $e^{h/p}\ge 2S^2$. Then there is no $(d,h+\log S,S^{-1})$ pseudo-solution of $\mathcal F$."
```

### Entry 39 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Written mathematical proof steps for anchored lemmas/theorems

```text
 *Case 1: some $a_i\notin\{0,1\}$* (possible only for odd $p$). The column $m=x_i$ lies in $\mathcal M$ since $d\ge 2$, and by Lemma 3.1 $B(i,x_i)=\omega(x_i^2)-a_i^2=a_i-a_i^2\neq 0$.
```

### Entry 40 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Mermaid overview diagram label

```text
Theorem 5.1: height 2(K-1), miss prob <= f_p^K, any distribution — PROVED
```

### Entry 41 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Evidence status legend

```text
Every statement carries one label: PROVED (written proof given here)
```

### Entry 42 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Mermaid overview diagram label

```text
Theorem A: no pseudo-solution at Thm 3.2 parameters, all p — PROVED
```

### Entry 43 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Case split inside Lemma 3.2 proof

```text
*Case 2: all $a_i\in\{0,1\}$
```

### Entry 44 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Introduction summary of GCY rank-floor, search-tree, and parameter-exclusion theorems

```text
GCY proves the existence (by averaging over the distribution, not an efficient uniform construction) of deterministic adaptive search trees $T_\mu$ finding conflict pairs for *any* distribution $\mu$ on designs under hypothesis H(d) (which is a proved consequence of the extension property in the setting of [K24, Thm 3.2] when $d\ge 2$), while crediting the tensor (multiplication) test from Hadamard-code PCPs (`CITED`) and Krajíček's framework [K24, K26]. GCY proved the defect-matrix rank lower bound (Lemma 3.2, with the rank-$2$ floor over $\mathbf F_2$ making the comparison with [K24, Thm 3.2] close; Remark 6.3), Theorem A (no pseudo-solutions at [K24, Thm 3.2] parameters for any prime $p$), Corollary B (negative answer to [K24, Problem 3.5] for $p\ge 11$ base 2, $p\ge 17$ natural log), and Propositions C and C$'$ ($k^{-\Omega(d)}$-error trees over $\neg\mathcal{PHP}_n$ via binary-search extraction).
```

### Entry 45 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Introduction summary of GCY rank-floor, search-tree, and parameter-exclusion theorems

```text
GCY proves the existence (by averaging over the distribution, not an efficient uniform construction) of deterministic adaptive search trees $T_\mu$ finding conflict pairs for *any* distribution $\mu$ on designs under hypothesis H(d) (which is a proved consequence of the extension property in the setting of [K24, Thm 3.2] when $d\ge 2$), while crediting the tensor (multiplication) test from Hadamard-code PCPs (`CITED`) and Krajíček's framework [K24, K26]. GCY proved the defect-matrix rank lower bound (Lemma 3.2, with the rank-$2$ floor over $\mathbf F_2$ making the comparison with [K24, Thm 3.2] close; Remark 6.3), Theorem A (no pseudo-solutions at [K24, Thm 3.2] parameters for any prime $p$), Corollary B (negative answer to [K24, Problem 3.5] for $p\ge 11$ base 2, $p\ge 17$ natural log), and Propositions C and C$'$ ($k^{-\Omega(d)}$-error trees over $\neg\mathcal{PHP}_n$ via binary-search extraction).
```

### Entry 46 (`paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`)
- **File:** `paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`
- **Reason:** Introduction summary of GCY theorems and upstream Tensor Test credit in LaTeX source

```text
Crediting Kraj\'{\i}\v{c}ek's framework [K24, K26] and the tensor (multiplication) test from Hadamard-code PCPs [ALMSS98, AB09], GCY proves the existence (by averaging over the distribution, not an efficient uniform construction) of deterministic adaptive search trees $T_\mu$ that find conflict pairs for any distribution $\mu$ on designs under hypothesis $H(d)$ (a proved consequence of the extension property in [K24, Thm.~3.2] when $d \ge 2$). GCY proved the defect-matrix rank-$2$ floor over $\F_2$ and rank-$1$ floor over odd $\F_p$ (Lemma~\ref{lem:rank}, closing $p=2$ against [K24, Thm.~3.2]), Theorem~\ref{thm:A} (excluding pseudo-solutions at [K24, Thm.~3.2] parameters for every prime $p$), Corollary~\ref{cor:B} (negative answer to [K24, Problem~3.5] for $p \ge 11$ base~2, $p \ge 17$ base~$e$), and Proposition~\ref{prop:Cprime} ($k^{-\Omega(d)}$-error trees over $\neg\PHP_n$ via binary-search extraction).
```

### Entry 47 (`README.md`)
- **File:** `README.md`
- **Reason:** GCY original mathematical contributions in README (split around anchored claim spans)

```text
Under the axiom-unsolvability hypothesis $H(d)$ ($d \ge 2$), GCY proved the defect-matrix rank floor ($\operatorname{rank}_{\mathbf{F}_2} B \ge 2$ and $\operatorname{rank}_{\mathbf{F}_p} B \ge 1$ for odd $p$, sharp for every odd prime $p$ via the general rank-1 witness of Lemma 3.3a and over $\mathbf{F}_3$ in Example 3.3), proved exact adaptive 2-query survival bounds ($
```

### Entry 48 (`README.md`)
- **File:** `README.md`
- **Reason:** GCY original mathematical contributions in README (split around anchored claim spans)

```text
$, $f_p = (2p-1)/p^2$, nonzero-sampling formula $1 - \frac{(p^n-p^{n-r})(p^m-p^{m-1})}{(p^n-1)(p^m-1)}$ specializing to $(p^{r-1}-1)/(p^r-1)$ on local $r \times r$ minors while minor localization stays `OPEN`, design-specific $f(\omega) \le 1/p + (1-1/p)p^{-|I|}$ when all degree-1 moments $a_i \in \{0,1\}$), ruled out pseudo-solutions at `[K24, Thm 3.2]` parameters for every prime $p$, answered `[K24, Problem 3.5]` negatively (conditional on the `CITED` formulation and definitions) for $p \ge 11$ (base-2) and $p \ge 17$ (natural log), and proved the existence (by averaging over the design distribution, not an efficient uniform construction) of $(d, e')$-trees over $\neg\mathcal{PHP}_n$ with $k^{-\Omega(d)}$ error for `[K26, Thm 6.1]` (while proving trivial constant-query trees refute a literal "every tree" reading of `[K26, Thm 6.1(3)]`).
```

### Entry 49 (`README.md`)
- **File:** `README.md`
- **Reason:** B13-R13 / Round 18 version note in README

```text
Verification hardening (`r3.3`, `B13-R13` / `P92-R18-01`): sole supported command is `python3 -B -O -I -S verify.py` on a clean interpreter, with entry-flag enforcement exiting `3` on missing `-I` or `-S`, rebuilt environment-independent `PYTHONPATH` / startup-hook control (`P29`), new entry-flag exit-`3` control (`P30`), updated threat-model scope boundary, recompiled 6-page PDF, and updated `FINDINGS-CLOSURE.md`.
```

### Entry 50 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** B13-R13 / Round 18 version note in MANUSCRIPT

```text
Verification hardening (`r3.3`, `B13-R13` / `P92-R18-01`): sole supported command is `python3 -B -O -I -S verify.py` on a clean interpreter, with entry-flag enforcement exiting `3` on missing `-I` or `-S`, rebuilt environment-independent `PYTHONPATH` / startup-hook control (`P29`), new entry-flag exit-`3` control (`P30`), updated threat-model scope boundary, recompiled 6-page PDF, and updated `FINDINGS-CLOSURE.md`.
```

### Entry 51 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** B13-R13 / Round 18 version note in REPORT

```text
Verification hardening (`r3.3`, `B13-R13` / `P92-R18-01`): sole supported command is `python3 -B -O -I -S verify.py` on a clean interpreter, with entry-flag enforcement exiting `3` on missing `-I` or `-S`, rebuilt environment-independent `PYTHONPATH` / startup-hook control (`P29`), new entry-flag exit-`3` control (`P30`), updated threat-model scope boundary, recompiled 6-page PDF, and updated `FINDINGS-CLOSURE.md`.
```

### Entry 52 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Abstract summary of Lemma 3.3a, Lemma 4.1a, Remark 4.1b, and OPEN localization

```text
Separately, Lemma 3.3a establishes a general rank-$1$ witness for every odd prime $p$, and Lemma 4.1a / Remark 4.1b record the exact nonzero-sampling formula $1-\frac{(p^n-p^{n-r})(p^m-p^{m-1})}{(p^n-1)(p^m-1)}$, reducing to $(p^{r-1}-1)/(p^r-1)$ on a known local $r\times r$ minor, while sub-linear localization of an unknown minor remains `OPEN`.
```

### Entry 53 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Abstract summary of Lemma 3.3a, Lemma 4.1a, Remark 4.1b, and OPEN localization

```text
Separately, Lemma 3.3a establishes a general rank-$1$ witness for every odd prime $p$, and Lemma 4.1a / Remark 4.1b record the exact nonzero-sampling formula $1-\frac{(p^n-p^{n-r})(p^m-p^{m-1})}{(p^n-1)(p^m-1)}$, reducing to $(p^{r-1}-1)/(p^r-1)$ on a known local $r\times r$ minor, while sub-linear localization of an unknown minor remains `OPEN`.
```

### Entry 54 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Cross-reference to Lemma 3.3a

```text
Lemma 3.3a below extends this sharpness construction to every odd prime $p$.
```

### Entry 55 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Cross-reference to Lemma 3.3a

```text
Lemma 3.3a below extends this sharpness construction to every odd prime $p$.
```

### Entry 56 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Lemma 3.3a general odd-prime rank-one witness statement

```text
**Lemma 3.3a (general odd-prime rank-one witness; PROVED, COMPUTED for odd $3 \le p \le 19$):** For every odd prime $p$ and every $a \in \{2,\dots,p-1\}$, take variables $x, y$, $d = 2$, and the axiom $f(x,y) = xy - (a+1)y + 1$ together with $x^2 - x$ and $y^2 - y$ over $\mathbf F_p$. Then $H(2)$ holds, and the degree-$2$ design determined by $\omega(x) = a$, $\omega(y) = 1$, and $\omega(xy) = a$ satisfies $\omega(f) = 0$ and has defect matrix $B = \bigl(\begin{smallmatrix}a(1-a) & 0\\ 0 & 0\end{smallmatrix}\bigr)$ of rank $1$. Hence $\operatorname{rank}_{\mathbf F_p} B \ge 1$ is sharp for every odd prime $p$ (yielding $p - 2$ explicit system/design witness pairs per odd prime as $a$ varies).
```

### Entry 57 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Lemma 3.3a general odd-prime rank-one witness statement

```text
**Lemma 3.3a (general odd-prime rank-one witness; PROVED, COMPUTED for odd $3 \le p \le 19$):** For every odd prime $p$ and every $a \in \{2,\dots,p-1\}$, take variables $x, y$, $d = 2$, and the axiom $f(x,y) = xy - (a+1)y + 1$ together with $x^2 - x$ and $y^2 - y$ over $\mathbf F_p$. Then $H(2)$ holds, and the degree-$2$ design determined by $\omega(x) = a$, $\omega(y) = 1$, and $\omega(xy) = a$ satisfies $\omega(f) = 0$ and has defect matrix $B = \bigl(\begin{smallmatrix}a(1-a) & 0\\ 0 & 0\end{smallmatrix}\bigr)$ of rank $1$. Hence $\operatorname{rank}_{\mathbf F_p} B \ge 1$ is sharp for every odd prime $p$ (yielding $p - 2$ explicit system/design witness pairs per odd prime as $a$ varies).
```

### Entry 58 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Lemma 3.3a proof and Stage 3 check citation

```text
On $(x,y) \in \{0,1\}^2$, $f$ takes the values $f(0,0) = 1$, $f(1,0) = 1$, $f(0,1) = -a$, and $f(1,1) = 1 - a$, all nonzero modulo $p$ because $a \in \{2,\dots,p-1\}$; hence $H(2)$ holds. Over the $d = 2$ monomials with Boolean reduction $x^2=x$, $y^2=y$, any choice of $(\omega(x),\omega(y),\omega(xy))$ with $\omega(xy) = (a+1)\omega(y) - 1$ defines a valid degree-$2$ design annihilating $f(x,y)g$ (for $\deg g = 0$) and $(x^2-x)$, $(y^2-y)$. Taking $\omega(x)=a$, $\omega(y)=1$, $\omega(xy)=a$ gives $\omega(f) = a - (a+1) + 1 = 0$, off-diagonal entry $\omega(xy)-ab = a - a\cdot 1 = 0$, bottom-right diagonal entry $1 - 1^2 = 0$, and top-left diagonal entry $a - a^2 = a(1-a) \not\equiv 0 \pmod p$. Thus $\operatorname{rank}_{\mathbf F_p} B = 1$. (`COMPUTED` across all $p \in \{3,5,7,11,13,17,19\}$ in `scripts/verify_bundle.py` Stage 3) $\square$
```

### Entry 59 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Lemma 3.3a proof and Stage 3 check citation

```text
On $(x,y) \in \{0,1\}^2$, $f$ takes the values $f(0,0) = 1$, $f(1,0) = 1$, $f(0,1) = -a$, and $f(1,1) = 1 - a$, all nonzero modulo $p$ because $a \in \{2,\dots,p-1\}$; hence $H(2)$ holds. Over the $d = 2$ monomials with Boolean reduction $x^2=x$, $y^2=y$, any choice of $(\omega(x),\omega(y),\omega(xy))$ with $\omega(xy) = (a+1)\omega(y) - 1$ defines a valid degree-$2$ design annihilating $f(x,y)g$ (for $\deg g = 0$) and $(x^2-x)$, $(y^2-y)$. Taking $\omega(x)=a$, $\omega(y)=1$, $\omega(xy)=a$ gives $\omega(f) = a - (a+1) + 1 = 0$, off-diagonal entry $\omega(xy)-ab = a - a\cdot 1 = 0$, bottom-right diagonal entry $1 - 1^2 = 0$, and top-left diagonal entry $a - a^2 = a(1-a) \not\equiv 0 \pmod p$. Thus $\operatorname{rank}_{\mathbf F_p} B = 1$. (`COMPUTED` across all $p \in \{3,5,7,11,13,17,19\}$ in `scripts/verify_bundle.py` Stage 3) $\square$
```

### Entry 60 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** Lemma 4.1a proof and Remark 4.1b local minor vs OPEN localization

```text
Among the $p^n - 1$ nonzero vectors $u \in \mathbf F_p^n \setminus \{0\}$, the condition $u^{\top} B = 0$ cuts out a subspace of dimension $n - r$ (containing $0$), leaving exactly $p^n - p^{n-r}$ vectors $u \neq 0$ with $w := u^{\top} B \neq 0$. For each such nonzero $w \in \mathbf F_p^m \setminus \{0\}$, the linear map $v \mapsto w^{\top} v$ has kernel of size $p^{m-1}$ (which contains $0$), so exactly $p^m - p^{m-1}$ nonzero vectors $v \in \mathbf F_p^m \setminus \{0\}$ satisfy $w^{\top} v \neq 0$. Dividing by $(p^n - 1)(p^m - 1)$ and subtracting from $1$ gives the stated formula; substituting $n = m = r$ cancels $(p^r - 1)$ and yields $1 - (p^r - p^{r-1})/(p^r - 1) = (p^{r-1} - 1)/(p^r - 1)$. (`COMPUTED` by exact enumeration across finite rectangular and full-rank cases in `scripts/verify_bundle.py` Stage 1) $\square$

**Remark 4.1b (local minor test vs `OPEN` localization):** If a fixed $r \times r$ invertible submatrix (minor) of $B$ is known in advance (e.g., the $1 \times 1$ entry of Lemma 3.2 Case 1 or the $|I| \times |I|$ diagonal minor $\delta \cdot \mathrm{Id}$ of Case 2) and nonzero test vectors $(u, v)$ are restricted to its rows and columns, Lemma 4.1a gives exact two-query miss probability $(p^{r-1}-1)/(p^r-1)$ ($0$ for $r=1$, $1/3$ for $p=2, r=2$). Because the support of the invertible minor varies with an unknown design $\omega$, the distribution-dependent deterministic trees $T_\mu$ ($\forall\mu\,\exists T_\mu$, Theorem 5.1) still sample globally over all coordinates; whether sub-linear variable/minor localization across arbitrary unknown distributions $\mu$ can sharpen Theorem A or Corollary B remains `OPEN`.
```

### Entry 61 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** Lemma 4.1a proof and Remark 4.1b local minor vs OPEN localization

```text
Among the $p^n - 1$ nonzero vectors $u \in \mathbf F_p^n \setminus \{0\}$, the condition $u^{\top} B = 0$ cuts out a subspace of dimension $n - r$ (containing $0$), leaving exactly $p^n - p^{n-r}$ vectors $u \neq 0$ with $w := u^{\top} B \neq 0$. For each such nonzero $w \in \mathbf F_p^m \setminus \{0\}$, the linear map $v \mapsto w^{\top} v$ has kernel of size $p^{m-1}$ (which contains $0$), so exactly $p^m - p^{m-1}$ nonzero vectors $v \in \mathbf F_p^m \setminus \{0\}$ satisfy $w^{\top} v \neq 0$. Dividing by $(p^n - 1)(p^m - 1)$ and subtracting from $1$ gives the stated formula; substituting $n = m = r$ cancels $(p^r - 1)$ and yields $1 - (p^r - p^{r-1})/(p^r - 1) = (p^{r-1} - 1)/(p^r - 1)$. (`COMPUTED` by exact enumeration across finite rectangular and full-rank cases in `scripts/verify_bundle.py` Stage 1) $\square$

**Remark 4.1b (local minor test vs `OPEN` localization):** If a fixed $r \times r$ invertible submatrix (minor) of $B$ is known in advance (e.g., the $1 \times 1$ entry of Lemma 3.2 Case 1 or the $|I| \times |I|$ diagonal minor $\delta \cdot \mathrm{Id}$ of Case 2) and nonzero test vectors $(u, v)$ are restricted to its rows and columns, Lemma 4.1a gives exact two-query miss probability $(p^{r-1}-1)/(p^r-1)$ ($0$ for $r=1$, $1/3$ for $p=2, r=2$). Because the support of the invertible minor varies with an unknown design $\omega$, the distribution-dependent deterministic trees $T_\mu$ ($\forall\mu\,\exists T_\mu$, Theorem 5.1) still sample globally over all coordinates; whether sub-linear variable/minor localization across arbitrary unknown distributions $\mu$ can sharpen Theorem A or Corollary B remains `OPEN`.
```

### Entry 62 (`paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`)
- **File:** `paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`
- **Reason:** TeX abstract summary of Lemma 3.3a, Lemma 4.1a, Remark 4.1b, and OPEN localization

```text
Separately, Lemma~\ref{lem:oddwitness} gives a general rank-$1$ witness over $\F_p$ for every odd prime $p$, and Lemma~\ref{lem:nonzero} and Remark~\ref{rem:localminor} establish the exact nonzero-sampling formula $1 - \frac{(p^n-p^{n-r})(p^m-p^{m-1})}{(p^n-1)(p^m-1)}$ specializing to $(p^{r-1}-1)/(p^r-1)$ on a known $r\times r$ minor, while sub-linear localization of an unknown minor remains \texttt{OPEN}.
```

### Entry 63 (`paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`)
- **File:** `paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`
- **Reason:** TeX cross-reference to Lemma lem:oddwitness

```text
Lemma~\ref{lem:oddwitness} extends this sharpness construction to every odd prime $p$.
```

### Entry 64 (`paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`)
- **File:** `paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`
- **Reason:** TeX statement and proof of general odd-prime witness Lemma lem:oddwitness

```text
\begin{lemma}[General odd-prime rank-one witness; \texttt{PROVED}, \texttt{COMPUTED} for $3\le p\le 19$]\label{lem:oddwitness}
For every odd prime $p$ and every $a \in \{2,\dots,p-1\}$, take variables $x,y$, $d=2$, and the axiom $f(x,y)=xy-(a+1)y+1$ (plus $x^2-x$, $y^2-y$) over $\F_p$. Then $H(2)$ holds, and the design $\omega(x)=a$, $\omega(y)=1$, $\omega(xy)=a$ satisfies $\omega(f)=0$ and has defect matrix $B = \bigl(\begin{smallmatrix}a(1-a) & 0\\ 0 & 0\end{smallmatrix}\bigr)$ of rank~$1$ ($p-2$ explicit system/design witness pairs per odd prime as $a$ varies).
\end{lemma}
\begin{proof}
On $\{0,1\}^2$, $f$ evaluates to $1,1,-a,1-a \not\equiv 0 \pmod p$ since $a\in\{2,\dots,p-1\}$, so $H(2)$ holds. Substituting $\omega(x)=a$, $\omega(y)=1$, $\omega(xy)=a$ gives $\omega(f)=a-(a+1)+1=0$, $\omega(xy)-ab=0$, $b-b^2=0$, and $a-a^2=a(1-a)\not\equiv 0\pmod p$. Verified in exact arithmetic for $p\in\{3,5,7,11,13,17,19\}$ in \code{scripts/verify_bundle.py} Stage~3.
\end{proof}
```

### Entry 65 (`paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`)
- **File:** `paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`
- **Reason:** TeX statements and proof of nonzero-sampling survival and local minor remark

```text
\begin{lemma}[Exact nonzero-sampling survival; \texttt{PROVED}, \texttt{COMPUTED}]\label{lem:nonzero}
Let $B \in \F_p^{n\times m}$ have rank $r \ge 1$. When $u\in\F_p^n\setminus\{0\}$ and $v\in\F_p^m\setminus\{0\}$ are uniform nonzero,
\[
\Pr_{u\ne 0,\,v\ne 0}\bigl[u^\top B v = 0\bigr] = 1 - \frac{(p^n-p^{n-r})(p^m-p^{m-1})}{(p^n-1)(p^m-1)},
\]
specializing on a square full-rank $r\times r$ matrix ($n=m=r$) to $(p^{r-1}-1)/(p^r-1)$ ($0$ for $r=1$, $1/3$ for $p=2,r=2$, $1/4$ for $p=3,r=2$).
\end{lemma}
\begin{proof}
Among the $p^n-1$ nonzero vectors $u$, $u^\top B = 0$ cuts out a subspace of dimension $n-r$, leaving $p^n-p^{n-r}$ vectors $u$ with $w:=u^\top B \ne 0$; for each such $w$, $\ker(v\mapsto w^\top v)$ has size $p^{m-1}$, leaving $p^m-p^{m-1}$ nonzero $v$ with $w^\top v\ne 0$. Verified by exact enumeration in \code{scripts/verify_bundle.py} Stage~1.
\end{proof}

\begin{remark}[Local minor test vs \texttt{OPEN} localization; \texttt{PROVED}]\label{rem:localminor}
Restricting nonzero sampling to a fixed $r\times r$ invertible minor of $B$ yields exact miss probability $(p^{r-1}-1)/(p^r-1)$ ($0$ on a $1\times 1$ minor). Because the invertible minor varies with an unknown design $\omega$, the distribution-dependent deterministic trees $T_\mu$ ($\forall\mu\,\exists T_\mu$, Theorem~\ref{thm:tree}) still sample globally; whether sub-linear minor localization across unknown distributions can improve Theorem~\ref{thm:A} or Corollary~\ref{cor:B} remains \texttt{OPEN}.
\end{remark}
```

### Entry 66 (`README.md`)
- **File:** `README.md`
- **Reason:** B13-R10.3 exact manifest grammar description in README

```text
enforces exact canonical `SHA256SUMS.txt` grammar (`B13-R10.3`: LF only, lowercase 64-hex, two spaces, sorted unique canonical paths, no tabs/`*`/`./`/trailing spaces)
```

### Entry 67 (`README.md`)
- **File:** `README.md`
- **Reason:** B13-R13 threat-model boundary and interpreter flags paragraph in README

```text
**Threat model (`B13-R13`):** **In scope:** a clean Python 3 interpreter (tested on Python `3.13` and `3.14`) invoked with `-B -O -I -S` (sole supported command: `python3 -B -O -I -S verify.py`), together with verifying the external archive SHA-256 digest obtained from a trusted channel (the Zenodo record or sidecar), because root cannot authenticate itself. **Out of scope:** invocation without `-I -S` and a modified interpreter. Startup hooks (including `sitecustomize.py`, `usercustomize.py`, and `site-packages` `.pth` files) are only excluded when `-S` is given with `-I`. If `verify.py` is launched without both `-I` and `-S`, it exits with status `3` (exit `3` means wrong interpreter or flags and names the exact retry command: `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`). As defense in depth, `verify.py` retains `_trusted_start()` re-execution under `-I -S -B` (preserving `-O` if given) with a `PYTHON*`-free environment and preset-guard refusal (exit `1` with `TRUSTED_START_FAILED`), and prints `INTERPRETER: <version> <executable> flags=I,S,B[,O]` before Stage 0 and in the receipt preamble. Success means exit `0` AND `ALL_STAGES_PASSED` followed by the exact terminal receipt line `PASS` (the fast self-test flag `--stage0-only` checks Stage 0 only and emits `STAGE0_ONLY_OK: gcy-p92-krajicek-rank-obstruction-v1-r3.3`, not the full receipt).
```

### Entry 68 (`MANUSCRIPT.md`)
- **File:** `MANUSCRIPT.md`
- **Reason:** B13-R13 startup-hook exclusion and exit-3 statement in MANUSCRIPT

```text
Startup hooks (such as `sitecustomize.py`, `usercustomize.py`, and `.pth` files) are only excluded when `-S` is given with `-I`; exit `3` means wrong interpreter or flags and names the exact retry command (`INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`).
```

### Entry 69 (`REPORT.md`)
- **File:** `REPORT.md`
- **Reason:** B13-R13 startup-hook exclusion and exit-3 statement in REPORT

```text
Startup hooks (such as `sitecustomize.py`, `usercustomize.py`, and `.pth` files) are only excluded when `-S` is given with `-I`; exit `3` means wrong interpreter or flags and names the exact retry command (`INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`).
```

### Entry 70 (`paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`)
- **File:** `paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`
- **Reason:** B13-R13 startup-hook exclusion and exit-3 statement in TeX verification summary

```text
Startup hooks (\code{sitecustomize.py}, \code{usercustomize.py}, and \code{.pth} files) are only excluded when \texttt{-S} is given with \texttt{-I}; exit~3 means wrong interpreter or flags and names the exact retry command.
```

### Entry 71 (`README.md`)
- **File:** `README.md`
- **Reason:** B13-R13 Stage 6 30-control verification summary in README

```text
rejects all 30 planted negative controls with non-vacuity kill tests (preserving per-control diagnostics, cache-independent external-sentinel shadow checks `P28`, environment-independent `PYTHONPATH` + `sitecustomize.py`/`usercustomize.py` control `P29`, and entry-flag exit-`3` control `P30`).
```

### Entry 72 (`paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`)
- **File:** `paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex`
- **Reason:** B13-R13 Stage 6 30-control count in TeX verification section

```text
(6)~30 planted negative controls with non-vacuity kill tests, all rejected.
```
