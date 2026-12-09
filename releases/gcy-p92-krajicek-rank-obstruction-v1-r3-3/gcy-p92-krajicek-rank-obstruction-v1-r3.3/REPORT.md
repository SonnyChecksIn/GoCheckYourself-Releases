# A Rank Obstruction for Pseudo-Solutions of Low-Degree Unsolvable Systems

**Sonny**

Bundle `gcy-p92-krajicek-rank-obstruction-v1-r3.3` · version 1.2.3 · 2026-12-08 · https://gocheckyourself.org

- **Version Note (`1.2.3`):** Verification hardening (`r3.3`, `B13-R13` / `P92-R18-01`): sole supported command is `python3 -B -O -I -S verify.py` on a clean interpreter, with entry-flag enforcement exiting `3` on missing `-I` or `-S`, rebuilt environment-independent `PYTHONPATH` / startup-hook control (`P29`), new entry-flag exit-`3` control (`P30`), updated threat-model scope boundary, recompiled 6-page PDF, and updated `FINDINGS-CLOSURE.md`.

*Every statement carries one label: PROVED (written proof given here), COMPUTED (finite machine check: `scripts/verify_bundle.py`, standard library, exact arithmetic; original check scripts in `scripts/supplementary/`, Appendix A), CITED (taken from the literature), OPEN.*

---

## Abstract

Krajíček [K24] reduced lower bounds for $\mathrm{AC}^0[p]$-Frege refutations of a polynomial system over $\mathbf F_p$ to the existence of a *pseudo-solution*: a set of degree-$d$ designs on which every shallow search tree querying values of low-degree polynomials fails, with noticeable probability, to find a conflict pair; in [K26] he reduced this further, for the negation of the pigeonhole principle, to a property of such search trees. **Primary-source dependency (`CITED` / `OPEN`):** all [K24] and [K26] consequences below are conditional on the `CITED` quotations extracted from arXiv `2301.10617v3` and `2609.35927v2`; verbatim reconciliation against the LaTeX source and the published *Proc. AMS* 152 (2024) text of [K24] remains `OPEN`. We rule out pseudo-solutions at the parameters of [K24, Thm 3.2] for every prime $p$ and all $d\ge 2$, answer [K24, Problem 3.5] negatively for all primes $p\ge 11$ (base-2 logarithms; $p\ge 17$ with natural logarithms), and prove the existence (by averaging over the design distribution, not efficient uniform construction) of $(d,\lfloor d\log k\rfloor)$-trees over $\neg\mathcal{PHP}_n$ with error $k^{-\Omega(d)}$ relevant to [K26, Thm 6.1]. Specifically, under the hypothesis that the axioms of degree $\le d$ have no common $0/1$ root (with $d\ge 2$), every degree-$d$ design has a "multiplication-defect" matrix of rank at least $2$ over $\mathbf F_2$ and at least $1$ over $\mathbf F_p$ for odd $p$. The uniform odd-characteristic bound is sharp, witnessed over $\mathbf F_3$ (Example 3.3). A random linear form times a random polynomial of degree $\le d-1$ then exposes a conflict pair with constant probability, and two adaptive queries suffice to check it. Repeating the test gives, for every probability distribution $\mu$ on designs, a deterministic tree $T_\mu$ (which may depend on $\mu$; quantifier order $\forall\mu\,\exists T_\mu$, existence by averaging, not efficient uniform construction) of height $2(K-1)$ that misses with probability at most $f_p^K$, where $f_2=5/8$ and $f_p=(2p-1)/p^2$ for odd $p$ (and, when all degree-1 moments $a_i\in\{0,1\}$, design-specific bound $f(\omega)\le 1/p+(1-1/p)p^{-|I|}$ via $R\ge |I|$ for an inclusion-minimal discrepant set $I$). Separately, Lemma 3.3a establishes a general rank-$1$ witness for every odd prime $p$, and Lemma 4.1a / Remark 4.1b record the exact nonzero-sampling formula $1-\frac{(p^n-p^{n-r})(p^m-p^{m-1})}{(p^n-1)(p^m-1)}$, reducing to $(p^{r-1}-1)/(p^r-1)$ on a known local $r\times r$ minor, while sub-linear localization of an unknown minor remains `OPEN`. Consequences (`PROVED`, conditional on the `CITED` statements as quoted from arXiv `2301.10617v3` and `2609.35927v2`): (i) at the parameters of [K24, Thm 3.2], pseudo-solutions do not exist, for every prime $p$; (ii) [K24, Problem 3.5] has a negative answer for every prime $p\ge 11$ (base-2 logarithms; $p\ge 17$ with natural logarithms), and remains open by this method for $p\in\{2,3,5,7\}$ (respectively $p\le 13$); (iii) for [K26, Thm 6.1] with $2\le d\le n/2$ and $e'=\lfloor d\log k\rfloor$: for every $k(n)\ge n^3/2$ there is a $(d,e')$-tree of uniform path length $e'$ over $\neg\mathcal{PHP}_n$ that finds a pair in $D^\rho\times R^\rho$ except with probability at most $k^{-c'_p(d-2)}$ (and at most $k^{-c_p d}$ when $k\ge 4(n+1)^4$, non-trivial already at $d=2$; a binary search on the linear factor of the conflict pair replaces [K26, Lemma 4.4], while an analogous $k^{-c_p d}$ bound holds via [K26, Lemma 4.4] for $k=2^{n^\delta}$). Hence by [K26, Lemma 5.2], any reading of hypothesis (3) that requires the bound to hold for this tree (or for every tree produced via [K26, Lemma 4.4] at $k=2^{n^\delta}$) fails whenever $d\to\infty$ (and at every $2\le d\le n/2$ against $\Omega(1)$ for $k\ge 4(n+1)^4$ or $k=2^{n^\delta}$). Separately, under a literal "every tree" reading, hypothesis (3) already fails for trivial trees that query constants, so the intended quantifier needs confirmation from the author. The probabilistic step is the standard tensor (multiplication) test from Hadamard-code PCPs. This note does not bear on whether $\mathrm{AC}^0[p]$-Frege lower bounds hold; it examines one sufficient condition for them.

---

## 1. Introduction

Krajíček's Extended Nullstellensatz paper [K24] gives a sufficient condition for $\mathrm{AC}^0[p]$-Frege lower bounds: if an unsolvable system $\mathcal F$ has a $(d,\,h+\log S,\,S^{-1})$-pseudo-solution, then it has no ENS or UENS refutation of degree $d$ with $S$ extension polynomials and accuracy $h$ satisfying $e^{h/p}\ge 2S^2$ [K24, Thm 3.2] (CITED). He asks for families admitting pseudo-solutions at polylogarithmic parameters [K24, Problem 3.5] (CITED). In [K26] he specialises the route to $\neg\mathcal{PHP}_n$ and writes that "It appears rather difficult to analyze directly how hard it is to find by a tree a conflict pair for maps from $\Omega(n,d)$", and that "It appears possible that the hypothesis in the theorem holds for $k(n)=2^{n^\delta}$, for sufficiently small $\delta>0$, even with the bound in (3) being $\Omega(1)$" [K26, §4 and end of §6] (CITED).

GCY proves the existence (by averaging over the distribution, not an efficient uniform construction) of deterministic adaptive search trees $T_\mu$ finding conflict pairs for *any* distribution $\mu$ on designs under hypothesis H(d) (which is a proved consequence of the extension property in the setting of [K24, Thm 3.2] when $d\ge 2$), while crediting the tensor (multiplication) test from Hadamard-code PCPs (`CITED`) and Krajíček's framework [K24, K26]. GCY proved the defect-matrix rank lower bound (Lemma 3.2, with the rank-$2$ floor over $\mathbf F_2$ making the comparison with [K24, Thm 3.2] close; Remark 6.3), Theorem A (no pseudo-solutions at [K24, Thm 3.2] parameters for any prime $p$), Corollary B (negative answer to [K24, Problem 3.5] for $p\ge 11$ base 2, $p\ge 17$ natural log), and Propositions C and C$'$ ($k^{-\Omega(d)}$-error trees over $\neg\mathcal{PHP}_n$ via binary-search extraction).

```mermaid
flowchart LR
  H["Hypothesis H(d): axioms of degree <= d have no common 0/1 root, d >= 2"] --> L1["Lemma 3.2: rank B >= 2 (F2), >= 1 (odd p) — PROVED"]
  L1 --> L2["Lemma 4.1: one test survives w.p. 1/p + (1-1/p)p^-R — PROVED"]
  L2 --> L3["Lemma 4.2: two adaptive queries per test — PROVED"]
  L3 --> T["Theorem 5.1: height 2(K-1), miss prob <= f_p^K, any distribution — PROVED"]
  T --> C1["Theorem A: no pseudo-solution at Thm 3.2 parameters, all p — PROVED"]
  T --> C2["Corollary B: Problem 3.5 negative for p >= 11 — PROVED; p <= 7 OPEN"]
  T --> C3["Propositions C, C': Thm 6.1 of [K26], trees with error k^-Omega(d) — PROVED given CITED Lemma 5.2 (and 4.4 for C)"]
  C3 --> Q["Remark 6.5: literal every-tree reading of (3) fails trivially — quantifier question for the author"]
```

**What is claimed and what is not.** The distribution-dependent deterministic tree bound (Theorem 5.1: for every distribution $\mu$ there exists a deterministic tree $T_\mu$ — existence by averaging, not efficient uniform construction; $T_\mu$ may depend on $\mu$) holds for every H(d) system ($d\ge 2$). Its consequences are claimed at the parameters of [K24, Thm 3.2], [K24, Problem 3.5] ($p\ge 11$ base 2; $p\ge 17$ natural log), and [K26, Thm 6.1] ($2\le d\le n/2$, $e'=\lfloor d\log k\rfloor$, under the stated $k(n)$ bounds and quantifier readings). It is not claimed for [K26, Thm 3.3] with arbitrary $O$-constants; see Remark 6.2. It is an obstruction to one method. It is not a lower bound, and it is not evidence against lower bounds.

---

## 2. Setting and definitions

All definitions are from [K24, §3]; [K26] restates Def. 3.1 and Thm 3.2 without change (CITED). Quotations below were taken from arXiv 2301.10617v3 and 2609.35927v2 through a text-extraction tool and remain to be checked verbatim against the LaTeX source. **The published Proc. AMS text of [K24] was not checked.**

Fix a prime $p$ and variables $\bar x = (x_1,\dots,x_n)$. $\mathbf F_p^{\le d}[\bar x]$ denotes the polynomials of degree $\le d$. A system $\mathcal F_n$ contains $x_i^2-x_i$ for every $i$ and obeys Krajíček's size and degree condition (2) for a constant $c$ (in particular $\max_{f\in\mathcal F_n}\deg f\le c$). The standing assumption of [K24, §3] is: "We shall consider systems $\mathcal F_n$ that have no solution in $\mathbf F_p$." All logarithms are base 2 [K24] (CITED).

**Definition 2.1 (design; [K24, §3], CITED).** "A degree $d$ $\mathcal F_n$-design is any map $\omega:\mathbf F_p^{\le d}[\bar x]\to\mathbf F_p$ satisfying the following three conditions:
1. For all $a\in\mathbf F_p$: $\omega(a)=a$.
2. For all $g,h\in\mathbf F_p^{\le d}[\bar x]$: $\omega(g)+\omega(h)=\omega(g+h)$.
3. For any two polynomials $f\in\mathcal F_n$ and $g\in\mathbf F_p^{\le d}[\bar x]$, if $\deg(fg)\le d$ then: $\omega(fg)=0$."

The domain is all of $\mathbf F_p^{\le d}[\bar x]$, not its multilinear part.

**Definition 2.2 (trees, conflict pairs; [K24, §3], CITED).** "An $\mathbf F_p^{\le d}[\bar x]$-tree $T$ is a finite $p$-ary tree whose each inner node (i.e. a non-leaf) is labeled by a query $g=?$ for some polynomial $g\in\mathbf F_p^{\le d}[\bar x]$ [and] the $p$ outgoing edges are labeled by $g=a$, for all $a\in\mathbf F_p$." Leaves are labelled by elements of an arbitrary nonempty set; here they are labelled by pairs of polynomials. "The height of $T$ is the maximum number of edges on a path from the root to a leaf." A tree of height $\le e$ is a $(d,e)$-tree. A conflict pair for $\omega$ is a pair $g,g'\in\mathbf F_p^{\le d}[\bar x]$ "such that $\deg(gg')\le d$ and $\omega(g)\cdot\omega(g')\neq\omega(gg')$." $T(\omega)$ is the label of the leaf reached when each query $g=?$ is answered by $\omega(g)$.

**Definition 2.3 ([K24, Def. 3.1], CITED).** "For any $d,e\ge 0$ and $1\ge\gamma\ge 0$, a $(d,e,\gamma)$-solution of $\mathcal F_n$ is a non-empty finite set $\Omega$ of degree $d$ $\mathcal F_n$-designs $\omega$ such that for any $(d,e)$-tree $T$:
$$\mathrm{Prob}_{\omega\in\Omega}[T(\omega)\text{ is not a conflict pair for }\omega]\ \ge\ \gamma\text{."}$$
The probability is uniform on $\Omega$. Theorem 3.2 calls these pseudo-solutions.

**Theorem 2.4 ([K24, Thm 3.2], CITED).** "Let $(h,\mathcal E,L)$ be an ENS- or UENS-refutation of $\mathcal F$ of degree $d$. Let $S:=|\mathcal E|$ and assume $e^{h/p}\ge 2S^2$. Then there is no $(d,h+\log S,S^{-1})$ pseudo-solution of $\mathcal F$."

**Problem 2.5 ([K24, Problem 3.5], CITED).** "Construct families $\mathcal F_n$ (containing all polynomials $x^2-x$ and obeying (2) for some constant $c\ge 1$) and for any constant $r\ge 1$ and $n\gg 1$ [a] $((\log n)^r,\ r\log n,\ n^{-r})$ pseudo-solution of $\mathcal F_n$."

**Our hypothesis.** For a system $\mathcal F$ and $d\ge 2$ we use

> **H(d):** the axioms of $\mathcal F$ of degree $\le d$ have no common root in $\{0,1\}^n$.

*Remarks on H(d).*
- (PROVED) H(d) is needed. If some axiom has degree $>d$, evaluation at a $0/1$ root of the low-degree axioms is a design with no conflict pairs at all. Example: the eight width-3 clauses on 3 variables at $d=2$ (COMPUTED, Appendix A). For $d=1$ the defect matrix below has no columns.
- (PROVED, using the CITED extension property of [K24, §2]) In the setting of Theorem 2.4, H(d) holds automatically. Recall [K24, Def. 2.1] (CITED): an ENS-refutation $(h,\mathcal E,L)$ has $L$ an NS-refutation of $\mathcal F\cup\mathcal E\cup\mathcal R(\mathcal E)$, where the extension polynomials are $E_{i,\bar g}=g_i\prod_{u\le h}\big(1-\sum_{j\le m}r_{uj}g_j\big)$ (stratified into levels, the $g_j$ of a level using only $\bar x$ and extension variables of lower levels), $\mathcal R(\mathcal E)=\{r^p-r\}$, and the degree of $L=\sum_f h_f f$ is $\max_f\deg(h_ff)$. *Extension property* (CITED): every $a\in\{0,1\}^n$ extends to an assignment $b\in\mathbf F_p$ of the extension variables at which every polynomial of $\mathcal E\cup\mathcal R(\mathcal E)$ vanishes. For ENS this is the proof of [K24, Lemma 2.2]: level by level, if some $g_j$ does not vanish at the current point set $r_{1j}=g_j^{-1}$ there and all other variables of the block to $0$, which kills the factor $u=1$; if all $g_j$ vanish set the block to $0$; $\mathcal R(\mathcal E)$ vanishes on $\mathbf F_p$. For UENS ($\mathcal E$ of products $(g_1-r_1)\cdots(g_h-r_h)$, [K24, Def. 2.3]) the extension property is [K24, Lemma 2.4], which needs $|\mathcal E|<e^{h/p}$; this follows from $e^{h/p}\ge 2S^2>S$. Now suppose a degree-$d$ ENS- or UENS-refutation $L$ exists and $a\in\{0,1\}^n$ is a common root of the axioms of $\mathcal F$ of degree $\le d$. A term $h_ff$ with $h_f\neq 0$ and $\deg(h_ff)\le d$ has $\deg f\le d$, so every axiom of $\mathcal F$ that $L$ uses vanishes at $a$. Evaluating $L$ at $(a,b)$ gives $1=0$. So H(d) holds. (Checked against arXiv 2301.10617v3; the ECCC TR23-007 and PAMS texts were not checked for whether they state the UENS extension property differently, e.g. as an axiom rather than as a lemma. Either form suffices here.)
- (CITED/PROVED) For Problem 2.5, H(d) holds for $d=(\log n)^r\ge c$, i.e. for $n\gg 1$, *given* Krajíček's standing assumption that $\mathcal F_n$ is unsolvable. Problem 3.5's text does not restate that assumption; we rely on it. Without it the problem would be trivial, since evaluation at a $0/1$ solution is a pseudo-solution for every $\gamma$.

---

## 3. The defect matrix and a rank lemma

Fix a degree-$d$ design $\omega$, $d\ge 2$. Put $a_i=\omega(x_i)$. Let $\mathcal M$ be the set of squarefree monomials of degree $1,\dots,d-1$, and define the $n\times|\mathcal M|$ matrix
$$B(i,m)\;=\;\omega(x_i m)-a_i\,\omega(m),\qquad 1\le i\le n,\ m\in\mathcal M .$$
For a squarefree $x_I=\prod_{i\in I}x_i$ write $a^I=\prod_{i\in I}a_i$.

**Lemma 3.1 (Boolean reduction; PROVED).** If $\omega$ is a degree-$d$ design for a system containing all $x_i^2-x_i$, then $\omega(\mu)=\omega(\mathrm{ml}(\mu))$ for every monomial $\mu$ of degree $\le d$, where $\mathrm{ml}$ is multilinearisation.

*Proof.* If $\mu=x_i^2\mu'$ with $\deg\mu'\le d-2$, then $\deg((x_i^2-x_i)\mu')\le d$, so $\omega(x_i^2\mu')=\omega(x_i\mu')$ by item 3 with $g=\mu'$. Induct on $\deg\mu-\deg\mathrm{ml}(\mu)$. $\square$

**Lemma 3.2 (rank floor; PROVED).** Assume H(d), $d\ge 2$. Then $\operatorname{rank}_{\mathbf F_p}B\ge 1$. If every $a_i\in\{0,1\}$, which is always the case for $p=2$, then $\operatorname{rank}B\ge 2$.

*Proof.* *Case 1: some $a_i\notin\{0,1\}$* (possible only for odd $p$). The column $m=x_i$ lies in $\mathcal M$ since $d\ge 2$, and by Lemma 3.1 $B(i,x_i)=\omega(x_i^2)-a_i^2=a_i-a_i^2\neq 0$.

*Case 2: all $a_i\in\{0,1\}$.* Suppose $\omega(x_J)=a^J$ for every squarefree $x_J$ with $|J|\le d$. With Lemma 3.1, linearity and $\omega(1)=1$, $\omega$ agrees with evaluation at $a$ on all of $\mathbf F_p^{\le d}[\bar x]$. Item 3 with $g=1$ gives $f(a)=\omega(f)=0$ for every axiom of degree $\le d$, contradicting H(d). So there is an inclusion-minimal $I$, $|I|\le d$, with $\delta:=\omega(x_I)-a^I\neq 0$. Since $\omega(1)=1$ and $\omega(x_i)=a_i$, $|I|\ge 2$.

Take rows $i\in I$ and columns $x_{I\setminus j}$, $j\in I$. These columns have degree $|I|-1\in[1,d-1]$, so they lie in $\mathcal M$.
- Diagonal ($i=j$): $B(i,x_{I\setminus i})=\omega(x_I)-a_i\,\omega(x_{I\setminus i})=\omega(x_I)-a^I=\delta$, by minimality.
- Off-diagonal ($i\ne j$): $i\in I\setminus j$, so $x_ix_{I\setminus j}=x_i^2x_{I\setminus\{i,j\}}$, which has degree $|I|\le d$. By Lemma 3.1 and minimality, $\omega(x_ix_{I\setminus j})=\omega(x_{I\setminus j})=a^{I\setminus j}$. Hence $B(i,x_{I\setminus j})=(1-a_i)\,a^{I\setminus j}$. This is $0$, because $a_i$ divides $a^{I\setminus j}$ and $a_i(1-a_i)=0$.

So this $|I|\times|I|$ minor equals $\delta\cdot\mathrm{Id}$, and $\operatorname{rank}B\ge|I|\ge 2$. $\square$

**Example 3.3 (uniform odd-characteristic bound is sharp, witnessed over $\mathbf F_3$; PROVED by hand, COMPUTED).** Over $\mathbf F_3$, take variables $x,y$, $d=2$, and the single axiom $f=1+y+2xy$ together with $x^2-x$ and $y^2-y$. The polynomial $f$ takes the values $1,2,1,1$ at $(0,0),(0,1),(1,0),(1,1)$, so H(2) holds. A design is determined by $\omega(x)=a$, $\omega(y)=b$; then $\omega(xy)=1+b$, and there are $9$ designs. For $(a,b)=(2,1)$ one gets $\omega(xy)=2$ and, with columns $x,y$,
$$B=\begin{pmatrix}a-a^2 & \omega(xy)-ab\\ \omega(xy)-ab & b-b^2\end{pmatrix}=\begin{pmatrix}1&0\\0&0\end{pmatrix},$$
which has rank $1$. Three of the nine designs have rank $1$; all of them have some $a_i\notin\{0,1\}$. The designs with $a,b\in\{0,1\}$ all have rank $2$, as Lemma 3.2 requires. Similarly, $(a,b)=(2,2)$ yields $\omega(xy)=0$ (satisfying $\omega(1+y+2xy)=0$), $I=\{x,y\}$ with discrepancy $2 \pmod 3$, defect matrix $B=\bigl(\begin{smallmatrix}1&2\\2&1\end{smallmatrix}\bigr)$ of rank $1$, and exact survival $5/9 > 11/27$, showing why Corollary 4.1a requires all degree-1 moments $a_i\in\{0,1\}$. This witnesses sharpness of the uniform odd-characteristic bound $\operatorname{rank} B \ge 1$ over $\mathbf F_3$. (COMPUTED in `second_read_rank1_hunt.py` and verified in `scripts/verify_bundle.py` Stage 3; the hand computation above agrees.) Lemma 3.3a below extends this sharpness construction to every odd prime $p$.

**Lemma 3.3a (general odd-prime rank-one witness; PROVED, COMPUTED for odd $3 \le p \le 19$):** For every odd prime $p$ and every $a \in \{2,\dots,p-1\}$, take variables $x, y$, $d = 2$, and the axiom $f(x,y) = xy - (a+1)y + 1$ together with $x^2 - x$ and $y^2 - y$ over $\mathbf F_p$. Then $H(2)$ holds, and the degree-$2$ design determined by $\omega(x) = a$, $\omega(y) = 1$, and $\omega(xy) = a$ satisfies $\omega(f) = 0$ and has defect matrix $B = \bigl(\begin{smallmatrix}a(1-a) & 0\\ 0 & 0\end{smallmatrix}\bigr)$ of rank $1$. Hence $\operatorname{rank}_{\mathbf F_p} B \ge 1$ is sharp for every odd prime $p$ (yielding $p - 2$ explicit system/design witness pairs per odd prime as $a$ varies).

*Proof.* On $(x,y) \in \{0,1\}^2$, $f$ takes the values $f(0,0) = 1$, $f(1,0) = 1$, $f(0,1) = -a$, and $f(1,1) = 1 - a$, all nonzero modulo $p$ because $a \in \{2,\dots,p-1\}$; hence $H(2)$ holds. Over the $d = 2$ monomials with Boolean reduction $x^2=x$, $y^2=y$, any choice of $(\omega(x),\omega(y),\omega(xy))$ with $\omega(xy) = (a+1)\omega(y) - 1$ defines a valid degree-$2$ design annihilating $f(x,y)g$ (for $\deg g = 0$) and $(x^2-x)$, $(y^2-y)$. Taking $\omega(x)=a$, $\omega(y)=1$, $\omega(xy)=a$ gives $\omega(f) = a - (a+1) + 1 = 0$, off-diagonal entry $\omega(xy)-ab = a - a\cdot 1 = 0$, bottom-right diagonal entry $1 - 1^2 = 0$, and top-left diagonal entry $a - a^2 = a(1-a) \not\equiv 0 \pmod p$. Thus $\operatorname{rank}_{\mathbf F_p} B = 1$. (`COMPUTED` across all $p \in \{3,5,7,11,13,17,19\}$ in `scripts/verify_bundle.py` Stage 3) $\square$

---

## 4. The two-query test

**Lemma 4.1 (bilinear survival; PROVED; the standard tensor-test computation).** Let $u\in\mathbf F_p^n$ and $v\in\mathbf F_p^{\mathcal M}$ be independent and uniform. Put $g=\sum_iu_ix_i$ and $h=\sum_{m}v_m m$, so that $\deg(gh)\le d$. Then
$$\omega(gh)-\omega(g)\,\omega(h)=u^{\top}Bv,\qquad \Pr_{u,v}\big[u^{\top}Bv=0\big]=\frac1p+\Big(1-\frac1p\Big)p^{-R},\quad R=\operatorname{rank}B .$$
Hence, under H(d), the pair $(g,h)$ fails to be a conflict pair with probability at most
$$f_2=\tfrac58\quad(p=2,\ R\ge 2),\qquad f_p=\tfrac{2p-1}{p^2}\quad(p\text{ odd},\ R\ge 1).$$

*Proof.* By linearity, $\omega(gh)=\sum_{i,m}u_iv_m\,\omega(x_im)$ and $\omega(g)\omega(h)=\sum_{i,m}u_ia_iv_m\,\omega(m)$; subtract. The map $u\mapsto u^{\top}B$ is linear onto the row space of $B$, so $u^{\top}B$ is uniform on that $R$-dimensional space. It is $0$ with probability $p^{-R}$; otherwise $u^{\top}Bv$ is uniform on $\mathbf F_p$ and is $0$ with probability $1/p$. Then substitute $R\ge 2$ at $p=2$ ($\tfrac12+\tfrac12\cdot\tfrac14$) or $R\ge 1$ at odd $p$. $\square$

For the design of Example 3.3 the survival probability is exactly $5/9=f_3$ (COMPUTED by enumeration from the definition), so the uniform odd-characteristic bound $f_p$ cannot be improved using the uniform Lemma 3.2 bound $R\ge 1$ alone.

**Lemma 4.1a (exact nonzero-sampling survival formula; PROVED, COMPUTED):** Let $B \in \mathbf F_p^{n \times m}$ have rank $r = \operatorname{rank}_{\mathbf F_p} B \ge 1$. When $u \in \mathbf F_p^n \setminus \{0\}$ and $v \in \mathbf F_p^m \setminus \{0\}$ are sampled uniformly and independently over nonzero vectors,
$$\Pr_{u\neq 0,\,v\neq 0}\big[u^{\top}Bv=0\big]\ =\ 1 - \frac{(p^n - p^{n-r})(p^m - p^{m-1})}{(p^n - 1)(p^m - 1)}.$$
In particular, on a square full-rank $r \times r$ matrix ($n = m = r$), the nonzero-sampling survival probability simplifies to $(p^{r-1} - 1)/(p^r - 1)$ (giving $0$ for $r = 1$, $1/3 < 5/8$ for $p = 2, r = 2$, and $1/4 < 5/9$ for $p = 3, r = 2$).

*Proof.* Among the $p^n - 1$ nonzero vectors $u \in \mathbf F_p^n \setminus \{0\}$, the condition $u^{\top} B = 0$ cuts out a subspace of dimension $n - r$ (containing $0$), leaving exactly $p^n - p^{n-r}$ vectors $u \neq 0$ with $w := u^{\top} B \neq 0$. For each such nonzero $w \in \mathbf F_p^m \setminus \{0\}$, the linear map $v \mapsto w^{\top} v$ has kernel of size $p^{m-1}$ (which contains $0$), so exactly $p^m - p^{m-1}$ nonzero vectors $v \in \mathbf F_p^m \setminus \{0\}$ satisfy $w^{\top} v \neq 0$. Dividing by $(p^n - 1)(p^m - 1)$ and subtracting from $1$ gives the stated formula; substituting $n = m = r$ cancels $(p^r - 1)$ and yields $1 - (p^r - p^{r-1})/(p^r - 1) = (p^{r-1} - 1)/(p^r - 1)$. (`COMPUTED` by exact enumeration across finite rectangular and full-rank cases in `scripts/verify_bundle.py` Stage 1) $\square$

**Remark 4.1b (local minor test vs `OPEN` localization):** If a fixed $r \times r$ invertible submatrix (minor) of $B$ is known in advance (e.g., the $1 \times 1$ entry of Lemma 3.2 Case 1 or the $|I| \times |I|$ diagonal minor $\delta \cdot \mathrm{Id}$ of Case 2) and nonzero test vectors $(u, v)$ are restricted to its rows and columns, Lemma 4.1a gives exact two-query miss probability $(p^{r-1}-1)/(p^r-1)$ ($0$ for $r=1$, $1/3$ for $p=2, r=2$). Because the support of the invertible minor varies with an unknown design $\omega$, the distribution-dependent deterministic trees $T_\mu$ ($\forall\mu\,\exists T_\mu$, Theorem 5.1) still sample globally over all coordinates; whether sub-linear variable/minor localization across arbitrary unknown distributions $\mu$ can sharpen Theorem A or Corollary B remains `OPEN`.

**Corollary 4.1a (design-specific bound; PROVED).** If $\omega$ has Boolean degree-1 moments ($a_i\in\{0,1\}$ for all $i$) and $I$ is an inclusion-minimal discrepant monomial ($\omega(x_I)-a^I\ne 0$), then Lemma 3.2 gives $R=\operatorname{rank} B\ge |I|$ and Lemma 4.1 yields the design-specific bound
$$f(\omega)\ \le\ \frac1p+\Big(1-\frac1p\Big)p^{-|I|}.$$

**Lemma 4.2 (two adaptive queries decide one test; PROVED).** Query $g$ and receive $a=\omega(g)$. Then query $q_a:=gh-ah$, which has degree $\le d$, and receive $b=\omega(q_a)=\omega(gh)-a\,\omega(h)$. Then $b\neq 0$ if and only if $(g,h)$ is a conflict pair for $\omega$.

*Proof.* Items 1 and 2 of Definition 2.1. $\square$

The second query depends on the answer to the earlier one; this is allowed, since the trees of Definition 2.2 are adaptive and may query any polynomial of degree $\le d$. Leaves may carry any pair as a label.

---

## 5. Trees against an arbitrary distribution

**Theorem 5.1 (PROVED).** Let $\mathcal F$ satisfy H(d), $d\ge 2$. For every probability distribution $\mu$ on degree-$d$ $\mathcal F$-designs and every integer $K\ge 1$, there is a deterministic $(d,\,2(K-1))$-tree $T_\mu$ (quantifier order $\forall\mu\,\exists T_\mu$, existence by averaging, not efficient uniform construction; the tree may depend on $\mu$), every root-to-leaf path of which has length exactly $2(K-1)$, such that
$$\Pr_{\omega\sim\mu}\big[T_\mu(\omega)\text{ is not a conflict pair for }\omega\big]\ \le\ f_p^{\,K}.$$

*Proof.* Choose independent uniform coefficient vectors $(u^{(t)},v^{(t)})$, $t=1,\dots,K$, giving pairs $(g_t,h_t)$. The tree runs the two-query test of Lemma 4.2 for $t=1,\dots,K-1$ in sequence, always running all $K-1$ tests so that every path has length $2(K-1)$. A leaf is labelled $(g_t,h_t)$ for the least $t\le K-1$ whose test returned $b\neq 0$, and $(g_K,h_K)$ if none did. For a fixed $\omega$ the $K$ events "test $t$ misses" are independent, each of probability at most $f_p$ (Lemmas 3.2 and 4.1). So the leaf label is a non-conflict with probability at most $f_p^K$. Averaging over $\omega\sim\mu$ and exchanging expectations shows that some fixed choice of coefficients (and hence a deterministic tree $T_\mu$ depending on $\mu$) achieves at most $f_p^K$. $\square$

Definition 2.3 allows $T$ to depend on $\Omega$; the uniform distribution on $\Omega$ is a special case of $\mu$. If $\mathcal F$ has no degree-$d$ design at all (equivalently, a degree-$d$ Nullstellensatz refutation exists; standard duality [BIKPP96]), there is no pseudo-solution trivially.

---

## 6. Consequences for Krajíček's route

### The parameters of [K24, Thm 3.2]

**Theorem A (PROVED; exact comparison COMPUTED).** Let $p$ be prime, $d\ge 2$, and let $\mathcal F$ satisfy H(d). Then for every integer $S\ge 1$ and every real $h$ with $e^{h/p}\ge 2S^2$, $\mathcal F$ has no $(d,\,h+\log S,\,S^{-1})$-pseudo-solution. In particular, this holds whenever the hypothesis of [K24, Thm 3.2] holds with $d\ge 2$, since H(d) is then automatic (§2).

*The case $d\le 1$ (PROVED).* Theorem A says nothing for $d\le 1$, and this note's obstruction does not apply there. At $d\le 1$ no pair can be a conflict pair: if $\deg(gg')\le 1$, one factor, say $g'$, is a constant $c$, and $\omega(cg)=c\,\omega(g)=\omega(c)\omega(g)$ by items 1 and 2 of Definition 2.1. Hence at $d\le1$ every nonempty finite set of degree-$d$ designs is a $(d,e,1)$-pseudo-solution for every $e$, and [K24, Thm 3.2] at $d\le 1$ amounts to the statement that a degree-$\le1$ refutation leaves no degree-$\le 1$ design.

*Proof.* Let $K$ be least with $f_p^K<1/S$. Theorem 5.1 (uniform $\mu$ on a candidate $\Omega$) gives a tree with miss probability $<1/S$, so it remains to check $2(K-1)\le h+\log S$. Minimality gives $f_p^{K-1}\ge 1/S$, so $2(K-1)\le \dfrac{2}{\log(1/f_p)}\log S$. On the other side,
$$h+\log S\ \ge\ p\ln(2S^2)+\log S\ =\ (2p\ln 2+1)\log S+p\ln 2 .$$
So it suffices that $2/\log(1/f_p)\le 2p\ln2+1$. At $p=2$ this reads
$$\frac{2}{\log_2(8/5)}\ \le\ 2.9496\ <\ 3.7725\ \le\ 4\ln 2+1,$$
with an intercept $2\ln 2\approx1.386$ in favour of the tree. For odd $p$, $1/f_p=p^2/(2p-1)$ increases with $p$ and already at $p=3$ gives $2/\log_2(9/5)\approx 2.36\le 6\ln2+1\approx 5.16$. $\square$

The comparison was also checked with rigorous rational bounds for every prime $p<120$, every $S\le 4999$, and $S=2^t$ for $t$ up to $196$ ($155{,}490$ exact cases), with no failure; $S=1$ is trivial ($K=1$, height $0$) (COMPUTED, `scripts/verify_bundle.py` Stage 4; cf. `second_read_params.py`).

**Remark 6.2 (scope; Thm 3.3 of [K26]).** [K26, Thm 3.3] asks for a $((\log k)^{O(\ell)},\,O(\log k),\,k^{-O(1)})$-solution with unspecified constants. Theorem A covers it only at the parameters it inherits from [K24, Thm 3.2], namely height at least $(2p\ln2+1)\log S$ against $\gamma=1/S$. Theorem 5.1 needs height about $\frac{2}{\log(1/f_p)}\log(1/\gamma)$, so a height $c_1\log k$ against $\gamma=k^{-c_2}$ with $c_2$ large compared with $c_1$ is **not** excluded here.

**Remark 6.3 (why rank 2 matters at $p=2$; COMPUTED).** With only $\operatorname{rank}B\ge 1$ over $\mathbf F_2$ the survival bound would be $3/4$. That is the familiar tensor-test constant, and the tree slope would be $2/\log_2(4/3)\approx 4.819 > 3.773 > 4\ln 2+1$. The comparison then fails already at $S=2^3$. The rank-$2$ floor of Lemma 3.2 is what closes $p=2$.

### Problem 3.5

**Corollary B (PROVED; thresholds COMPUTED).** Let $p\ge 11$ be prime. Let $\mathcal F_n$ satisfy (2) with constant $c$ and be unsolvable (Krajíček's standing assumption). Then for every constant $r\ge 1$ and all $n$ with $(\log n)^r\ge\max(2,c)$, $\mathcal F_n$ has no $((\log n)^r,\,r\log n,\,n^{-r})$-pseudo-solution. So, conditional on the CITED formulation and definitions of [K24], Problem 3.5 has a negative answer for every such $p$. With natural logarithms in place of base-2 logarithms, the same holds for every prime $p\ge 17$.

*Proof.* Put $d=(\log n)^r$ and $e=r\log n$; H(d) holds by §2. Take $K=\lfloor e/2\rfloor+1$, so $2(K-1)\le e$ and $K>e/2$. Then $f_p^K<f_p^{e/2}=n^{-\frac r2\log(1/f_p)}\le n^{-r}$ as soon as $\log_2(1/f_p)\ge 2$, i.e. $p^2\ge 4(2p-1)$, i.e. $p^2-8p+4\ge 0$, i.e. $p\ge 4+2\sqrt3\approx 7.46$. Among primes this means $p\ge 11$; at $p=7$, $1/f_7=49/13\approx3.77<4$. With natural logarithms the condition is $1/f_p\ge e^2\approx 7.39$: $1/f_{13}=6.76$ falls short and $1/f_{17}\approx 8.76$ does not. $\square$

**OPEN.** For $p\in\{2,3,5,7\}$ (base 2), respectively $p\le 13$ (natural logarithms), this method does not decide Problem 3.5. Sub-linear minor/variable localization over arbitrary unknown distributions on designs (Remark 4.1b) also remains OPEN; a better test, localization strategy, or sharper rank bound might decide Problem 3.5, and this remains OPEN here.

### Theorem 6.1 of [K26]

[K26] works with $\neg\mathcal{PHP}_n$: $n+1$ pigeons, $n$ holes, variables $x_{ij}$ with $i\in[n+1]$, $j\in[n]$, so $N:=n(n+1)$ variables, and trees over $S(n,d):=\mathbf F_p^{\le d}[\mathrm{Var}(\neg\mathcal{PHP}_n)]$ (CITED). The relevant definitions and statements, as extracted (CITED; to be checked verbatim):

- **Restrictions.** $\rho$ is "a partial injective map $\rho:\subseteq[n+1]\to[n]$", $D^\rho:=[n+1]\setminus\mathrm{dom}(\rho)$, $R^\rho:=[n]\setminus\mathrm{rng}(\rho)$, $n_\rho:=|R^\rho|$. The restriction $g^\rho$ is obtained by substituting $0/1$ values for some variables, and $x_{ij}^\rho=x_{ij}\Leftrightarrow(i,j)\in D^\rho\times R^\rho$; every other $x_{ij}$ becomes a constant in $\{0,1\}$.
- **Corollary 4.2 and Definition 4.3.** For $2\le d\le n/2$, [K26, Cor. 4.2] constructs maps $L:S(n,d)\to\mathbf F_p$ satisfying conditions 1 and 2 of Definition 3.1; they are $\mathbf F_p$-linear with $L(1)=1$ and vanish on $V(n,d)$ (designs). "For $2\le d\le n/2$ let $\Omega(n,d)$ be the set of all maps $\omega\in\mathsf{Des}(n,d)$" given by a restriction $\rho$ with $n_\rho=2d$ and $L\in\mathsf{Des}(n,d)^\rho$, with $\omega(g):=L(g^\rho)$. **So everything below assumes $2\le d\le n/2$.**
- **Lemma 4.4.** "Let $T$ be a $(d,e)$-tree over $S(n,d)$. Then there is $(d,e')$-tree $T'$ with $e'\le e+O(d\log n)$ such that for any $\omega=(\rho,L)\in\Omega(n,d)$ if $T(\omega)$ is a conflict pair for $\omega$ then $T'(\omega)$ is a pair $(i,j)\in D^\rho\times R^\rho$." (The proof is only sketched in [K26], by a binary search, with a reference.)
- **Paths.** A path $P$ runs from the root to a leaf; $A(P)$ is the set of all $g-a$ such that $g=?$ is queried on $P$ and $P$ follows the edge $g=a$; $W(P):=\mathrm{Span}(V(n,d)\cup A(P))$. $\chi(P,\rho)=1$ iff $\mathrm{lab}(P)\notin D^\rho\times R^\rho$ and $1\notin\mathrm{Span}(W(P)^\rho)$. "$T'$ errs on $\omega=(\rho,L)$" means $T'(\omega)\notin D^\rho\times R^\rho$.
- **Lemma 5.2.** "Assume that every path in $T'$ has the length $e'$. Then $\mathrm{Prob}_\omega[T'\text{ errs on }\omega]\ge\mathrm{Prob}_{\rho,P}[\chi(P,\rho)=1]$", with $\omega,\rho$ and the path $P$ of $T'$ chosen uniformly.
- **Theorem 6.1.** "Let $\ell\ge 2$. Assume that for a $(d,e')$-tree $T'$ with $d=(\log k)^{O(\ell)}$ and $e'=O(\log n)+O(d\log n)=d(\log k)$ it holds that: $\mathrm{Prob}_{\rho,P}[\chi(P,\rho)=1]\ge k^{-O(1)}$ (3) … Then for all $n\gg1$ any $F_\ell(MOD_p)$-refutation of $\neg\mathcal{PHP}_n$ requires at least $k(n)$ steps." The estimate $e'\le d\log k$ uses "$k\ge n^3/2$ as any refutation of $\neg\mathcal{PHP}_n$ must use all polynomials $Q_{i_1,i_2;j}$".

We write $C$ for the constant hidden in Lemma 4.4's $O(d\log n)$, and $K$ for the number of tests (to avoid a clash with the step bound $k=k(n)$). We take the elements of $\Omega(n,d)$ to be degree-$d$ $\neg\mathcal{PHP}_n$-designs, as [K26, Thm 3.3] requires. The axioms of $\neg\mathcal{PHP}_n$ have degree $\le 2$ and no $0/1$ root, so H(d) holds for every $d\ge 2$. Since $d=(\log k)^{O(\ell)}$, the requirement $d\le n/2$ restricts $k$: for $k=2^{n^\delta}$ and $d=(\log k)^{a}$ it reads $n^{a\delta}\le n/2$, i.e. $\delta<1/a$ (and $n$ large); this is consistent with Krajíček's "sufficiently small $\delta$".

**Padding (PROVED).** Any $(d,e')$-tree $T'$ of height $\le e'$ can be padded to a tree $T''$ in which every path has length exactly $e'$: below each leaf at depth $m<e'$ hang a complete $p$-ary tree of depth $e'-m$ all of whose inner nodes query the constant $0$ (a polynomial of degree $0\le d$), and give all its leaves the label of the original leaf. Every design answers $\omega(0)=0$, so $T''(\omega)=T'(\omega)$ for every $\omega$, and $T''$ errs exactly where $T'$ errs. Lemma 5.2 then applies to $T''$ as stated. (We never need the "w.l.o.g." step inside the proof of Lemma 5.2, only Lemma 5.2 for trees that already have uniform depth.)

**Proposition C (via Lemma 4.4; PROVED, conditional on the CITED Lemmas 4.4 and 5.2).** Let $\delta>0$, $k(n)=2^{n^\delta}$, $2\le d=d(n)\le n/2$, and $e'=\lfloor d\log k\rfloor$. For all $n$ with $C\log n+1\le n^\delta/2$, there is a $(d,e')$-tree $T''$ over $S(n,d)$, every path of length $e'$, obtained by padding Lemma 4.4's tree $T'$ built from a tree $T$ of Theorem 5.1, with
$$\mathrm{Prob}_\omega[T''\text{ errs}]\ \le\ f_p^{K},\qquad \mathrm{Prob}_{\rho,P}[\chi(P,\rho)=1]\ \le\ f_p^{K}\ \le\ k^{-c_p d},\qquad K=\Big\lfloor\tfrac{e'-Cd\log n}{2}\Big\rfloor+1,\quad c_p=\tfrac14\log(1/f_p)>0 .$$

*Proof.* Apply Theorem 5.1 to the uniform distribution on $\Omega(n,d)$ (nonempty by Corollary 4.2) to get a $(d,2(K-1))$-tree $T$ that misses a conflict pair with probability $\le f_p^K$. Lemma 4.4 gives $T'$ of height $\le 2(K-1)+Cd\log n\le e'$ that errs only where $T$ misses. Pad to $T''$ and apply Lemma 5.2. Finally $K\ge(e'-Cd\log n)/2\ge (d\log k-1-Cd\log n)/2\ge (d\,n^\delta-d(C\log n+1))/2\ge d\,n^\delta/4$, so $f_p^K\le k^{-c_pd}$. $\square$

**Proposition C$'$ (direct extraction, no Lemma 4.4; PROVED, conditional on the CITED Lemma 5.2 and the CITED description of $\Omega(n,d)$ and of restrictions).** Let $2\le d\le n/2$, $X:=2\lceil\log_2 N\rceil$, $e'\ge X$ an integer, and $K=\lfloor (e'-X)/2\rfloor+1$. There is a $(d,e')$-tree $T'$ over $S(n,d)$, every path of length $e'$, leaves labelled by pairs $(i,j)$, with
$$\mathrm{Prob}_\omega[T'\text{ errs}]\le f_p^K\quad\text{and hence}\quad \mathrm{Prob}_{\rho,P}[\chi(P,\rho)=1]\le f_p^K .$$
With $e'=\lfloor d\log k\rfloor$:
1. if $k\ge n^3/2$ (the range used in [K26, Thm 6.1]) and $n\ge 4$, then $f_p^K\le k^{-c'_p(d-2)}$ with $c'_p=\tfrac12\log(1/f_p)$;
2. if $k\ge 4(n+1)^4$, then $f_p^K\le k^{-c_p d}$ with $c_p=\tfrac14\log(1/f_p)$.

*Proof.* Fix $\omega=(\rho,L)\in\Omega(n,d)$ and $h$ with $\deg h\le d-1$. For linear $g$ (no constant term) put $D_h(g):=\omega(gh)-\omega(g)\omega(h)$. By items 1–2 of Definition 2.1, $D_h$ is $\mathbf F_p$-linear in $g$.

*Claim: if $D_h(x_{ij})\neq 0$ then $(i,j)\in D^\rho\times R^\rho$.* If $(i,j)\notin D^\rho\times R^\rho$, then $x_{ij}^\rho=c\in\{0,1\}$. Restriction is substitution, hence multiplicative, so $(x_{ij}h)^\rho=c\,h^\rho$. By linearity of $L$ and $L(1)=1$, $\omega(x_{ij}h)=c\,\omega(h)$ and $\omega(x_{ij})=c$, so $D_h(x_{ij})=0$.

*Binary search.* Let $g=\sum_{(i,j)\in U}\gamma_{ij}x_{ij}$ with $D_h(g)\ne0$. Split $U=U_1\sqcup U_2$ into halves and let $g_{U_1}$ be the part of $g$ on $U_1$. Query $g_{U_1}=?$, receive $a$, then query $g_{U_1}h-ah=?$, receive $b=D_h(g_{U_1})$ (Lemma 4.2; both queries have degree $\le d$). If $b\neq0$ keep $U_1$, else keep $U_2$; in the second case $D_h(g_{U_2})=D_h(g)-b\neq0$. After $\lceil\log_2|U|\rceil\le\lceil\log_2N\rceil$ rounds, i.e. at most $X$ queries, $U=\{(i,j)\}$ with $\gamma_{ij}D_h(x_{ij})\neq0$, so $(i,j)\in D^\rho\times R^\rho$ by the Claim.

*Tree.* Run the $2(K-1)$ levels of the tree of Theorem 5.1, which ends at a leaf carrying a pair $(g_t,h_t)$ with $g_t$ linear and $\deg h_t\le d-1$. Continue with the binary search on $(g_t,h_t)$, label the final leaf by the $(i,j)$ found (by any pair if the search runs into $g=0$), and pad with queries $0=?$ to length $e'$; this is possible since $2(K-1)+X\le e'$. If $(g_t,h_t)$ is a conflict pair for $\omega$, then $D_{h_t}(g_t)\ne0$ and $T'(\omega)\in D^\rho\times R^\rho$. So $T'$ errs only where the pair is not a conflict pair, which has probability $\le f_p^K$ over the random coefficients for each fixed $\omega$; averaging over the uniform distribution on $\Omega(n,d)$ and fixing the best coefficients, as in Theorem 5.1, gives $\mathrm{Prob}_\omega[T'\text{ errs}]\le f_p^K$. Lemma 5.2 gives the bound on $\chi$.

*Parameters.* $K\ge(e'-X+1)/2\ge(d\log k-X)/2$. (1) For $n\ge4$, $\lceil\log_2(n(n+1))\rceil\le 3\log_2n-1\le\log_2 k$ (for $n\ge5$ because $\log_2 n\ge 2+\log_2(1+1/n)$; $n=4$ by direct check; COMPUTED for $4\le n\le 2\cdot10^5$ in `r1_param_checks.py`), so $X\le 2\log k$, $e'\ge X$ for $d\ge2$, and $K\ge (d-2)\log k/2$. (2) $X\le 2\log_2(n(n+1))+2\le 4\log_2(n+1)+2\le\log_2 k$, so $d\log k-X\ge(d-1)\log k\ge (d/2)\log k$ and $K\ge (d/4)\log k$. $\square$

**Corollary C (PROVED, conditional as in Propositions C and C$'$).** (a) If hypothesis (3) of [K26, Thm 6.1] is required for every tree of the form "Lemma 4.4 applied to some $(d,e)$-tree $T$, padded to depth $e'$" (the trees the contrapositive proof can produce), then for $k=2^{n^\delta}$ it fails in its "$\Omega(1)$" form for every $2\le d\le n/2$, and in its "$k^{-O(1)}$" form as soon as $c_pd$ exceeds the constant in the exponent, e.g. whenever $d\to\infty$ (Proposition C). (b) If (3) is required for every $(d,e')$-tree with all paths of length $e'$, it fails for every $k(n)\ge n^3/2$ when $d\to\infty$, and in its "$\Omega(1)$" form for every $d\ge2$ once $k\ge4(n+1)^4$ (Proposition C$'$); but under reading (b) it also fails for trivial reasons (Remark 6.5), so there the content of Proposition C$'$ is the error bound, not the failure of (3). In either case [K26, Thm 6.1] cannot yield a lower bound through Lemma 5.2 in these regimes.

**Remark 6.5 (a literal "every tree" reading makes (3) fail for trivial reasons; PROVED from the CITED definitions).** Let $T_1$ be the complete $p$-ary $(d,e')$-tree all of whose inner nodes query the constant $1$, with any leaf labels. Every path $P$ other than the all-"$1=1$" path contains an edge $1=a$ with $a\neq1$, so $A(P)$ contains the nonzero constant $1-a$ and $1\in\mathrm{Span}(W(P)^\rho)$, i.e. $\chi(P,\rho)=0$. Since $P$ is a uniformly random path, $\mathrm{Prob}_{\rho,P}[\chi=1]\le p^{-e'}$, about $k^{-d\log_2p}$. So if (3) is required for every $(d,e')$-tree, it fails for this tree without any use of this note. (Lemma 5.2 is not contradicted: with a fixed leaf label $(i,j)$, $T_1$ errs unless $(i,j)\in D^\rho\times R^\rho$, which for most $\rho$ it is not.) Hence the literal "every tree" reading cannot be what is intended, and the quantifier in (3) needs to be confirmed with the author. The same mechanism also lowers $\chi$ on the padding branches of $T''$ in Proposition C, and reading (a) of Corollary C may be trivial for a similar reason (for example if Lemma 4.4 keeps the queries of $T$ and is applied to $T_1$); since Lemma 4.4's construction is only sketched in [K26], this note does not claim this. What this note adds that does not come from the path distribution is the error side: there are trees with $\mathrm{Prob}_\omega[T'\text{ errs}]\le k^{-\Omega(d)}$ (Propositions C and C$'$), while trivial trees such as $T_1$ err with large probability. Since Lemma 5.2 gives $\mathrm{Prob}_{\rho,P}[\chi=1]\le\mathrm{Prob}_\omega[T'\text{ errs}]$, any reading of (3) that applies to such a tree fails. (A similar observation, with a row-sum tree at $p=2$, appears in an informal repository; see §7.)

**Reading of the quantifier.** The hypothesis says "for a $(d,e')$-tree $T'$". The proof runs by contraposition through [K26, Thm 3.3]: a short refutation yields (via [K24, Thm 3.2]) *some* tree $T$ that finds conflict pairs, Lemma 4.4 turns it into some $T'$, and the hypothesis must apply to that $T'$, which is not known in advance. An existential reading would let the hypothesis be met by a tree chosen to behave badly, and the literal for-all reading is trivial by Remark 6.5. If the author intends another reading, Corollary C must be restated; Propositions C and C$'$ (bounds on specific trees) do not depend on the reading.

---

## 7. Remarks

**What is standard (CITED).** Lemma 4.1 is the multiplication (tensor) consistency test from the Hadamard-code PCP for NP [ALMSS98; AB09, Ch. 11]: a table that is not multiplicative is caught by a random product query with constant probability. Designs as dual objects to Nullstellensatz refutations go back to [BIKPP96] and [BIKPRS97]. Lemma 4.2 is a direct use of linearity.

**What is used here.** (i) The rank floor (Lemma 3.2), in particular rank $\ge 2$ over $\mathbf F_2$ under H(d), which gives $5/8$ instead of $3/4$ and is exactly what is needed at $p=2$ (Remark 6.3). (ii) The observation that Krajíček's trees can implement the test with two adaptive queries, because they may query arbitrary polynomials of degree $\le d$; and, for $\neg\mathcal{PHP}_n$, that the linear factor of the conflict pair allows a variable in $D^\rho\times R^\rho$ to be found by binary search with $O(\log n)$ further queries (Proposition C$'$). (iii) The resulting parameter comparisons with [K24, Thm 3.2], [K24, Problem 3.5] and [K26, Thm 6.1].

**Related informal material (CITED).** An informal public GitHub repository, TomzxCode/p-np (file `GOAL.md`, compiled 2026-10-04; not peer reviewed), records for $p=2$ that, under its reading of the quantifier, hypothesis (3) of [K26, Thm 6.1] would be violated by a simple row-sum tree, and classifies this as a reading gap requiring confirmation from the author rather than an error in the paper. It does not treat [K24, Thm 3.2], [K24, Problem 3.5], or a rank bound for the defect matrix. Remark 6.5 is an observation of the same kind.

**Scope.** This examines one route to $\mathrm{AC}^0[p]$-Frege lower bounds. It does not examine Krajíček's program as a whole, and it says nothing about whether such lower bounds hold for $\neg\mathcal{PHP}_n$ or any other system. Variants of the definition may avoid the obstruction, for example trees restricted to a smaller query class, size measured differently from height, or parameters outside those of Remark 6.2. The obstruction depends on trees being able to query arbitrary low-degree polynomials.

**Status of the checks.** The arguments were checked by internal replays, an independent second read, and independent multi-pass analytical verification. The note has not been refereed. The published Proc. AMS text of [K24] was **not** checked directly (the publisher page could not be reached). The copy on the author's homepage matches arXiv v3 on Definition 3.1, Theorem 3.2 and Problem 3.5, but it carries no version mark. A line-by-line comparison with the published version is outstanding.

---

## Appendix A. Computations (COMPUTED)

`scripts/verify_bundle.py` (Python 3, standard library only, exact rational and $\mathbf F_p$ arithmetic) independently re-derives the core finite checks (Stage 1–4 subsets, including 11 design-space cases: 9 exhaustive and 2 sampled at 60 tuples each, 176 designs total; Example 3.3; and exact rational threshold checks) from scratch, with 30 planted negative controls, non-vacuity kill tests, and canonical `claims.json` verification via `scripts/gcy_claims.py` and `scripts/gcy_receipts.py`; run `python3 -B -O -I -S verify.py` on a clean interpreter after obtaining the archive SHA-256 digest from a trusted channel (the Zenodo record or sidecar), because root cannot authenticate itself. Startup hooks (such as `sitecustomize.py`, `usercustomize.py`, and `.pth` files) are only excluded when `-S` is given with `-I`; exit `3` means wrong interpreter or flags and names the exact retry command (`INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`). The archival check scripts and their captured outputs are in `scripts/supplementary/` (direct execution of all non-root scripts is refused with exit 2 per `B13-R10.1`; all verification runs through `python3 -B -O -I -S verify.py` from the package root). They are finite sanity checks. The statements above rest on the written proofs.

| Script | What it checks | Result |
|---|---|---|
| `second_read_rank_attack.py` (+ `-OUTPUT`, `-EXTRA-OUTPUT`); core subset re-derived in `verify_bundle.py` Stage 2 | Design spaces over the **full** (non-multilinear) monomial space of degree $\le d$ for random 2-/3-CNFs ($n=4..7$), $K_5$ perfect matching, $\mathrm{PHP}^3_2$, over $\mathbf F_2,\mathbf F_3,\mathbf F_5$, $d\in\{2,3\}$. Rank by RREF mod $p$ (order-independent). Survival computed from the definition by expanding $gh$, not from $B$. Lemma 4.2 asserted at every evaluation. | 26 systems with designs; 0 violations of Lemma 3.2 under H(d); exact survival equals $1/p+(1-1/p)p^{-R}$ in every enumerable case (e.g. $5/8$, $17/32$, $11/27$, $83/243$); rank-0 designs appear exactly when H(d) fails or $d=1$. |
| `second_read_rank1_hunt.py` (+ `-OUTPUT`) | Rank-1 designs over $\mathbf F_3$ under H(2) | Example 3.3: 9 designs, 3 of rank 1, survival $5/9$. |
| `second_read_params.py` (+ `-OUTPUT`); `verify_bundle.py` Stage 4 | Theorem A comparison (in `verify_bundle.py` with rigorous rational bounds on $\ln 2$ and $\log_2 S$); Problem 3.5 thresholds | 0 failures for $p<120$, $S\le4999$ and $S=2^t$, $t\le196$; outward slope bounds $\le 2.9496$ vs $\ge 3.7725$; rank-1-only fails at $S=2^3$; thresholds $p\ge11$ (base 2), $p\ge17$ (base $e$). |
| `php_rank_check_rref.py` (+ `-OUTPUT`) | $\neg\mathrm{PHP}^5_4$ over $\mathbf F_2$, $d=3$, multilinear encoding; rank via order-independent leading-bit Gaussian elimination | 200 random designs from a 95-dimensional design space: all rank 15. (This replaces the earlier `php_rank_check.py`, whose rank routine was order-dependent; the numbers agree. `php_rank_check.py` and its output are included for comparison.) |
| `r1_param_checks.py` (+ `-OUTPUT`) | v2 parameter checks for Proposition C$'$ and the $d\le1$ remark | $\lceil\log_2(n(n+1))\rceil\le 3\log_2 n-1$ for all $4\le n\le 2\cdot10^5$ (fails only at $n=2,3$); $2+4\log_2(n+1)\ge 2\lceil\log_2(n(n+1))\rceil$ for all $n\le2\cdot10^5$; constants $c_p,c'_p$; no conflict pairs at $d=1$ in a random $\mathbf F_3$ check. |

---

## References

- [K24] J. Krajíček, *Extended Nullstellensatz proof systems*, arXiv:2301.10617 (v3, 27 Sep 2023); Proc. Amer. Math. Soc. 152 (2024), DOI 10.1090/proc/16709. Also ECCC TR23-007. (Quoted from arXiv v3; published text not checked directly.)
- [K26] J. Krajíček, *Pseudo-solutions of polynomial systems and the lower bound problem for $\mathrm{AC}^0[p]$-Frege systems*, arXiv:2609.35927 (v2, 30 Sep 2026).
- [BIKPP96] P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower bounds on Hilbert's Nullstellensatz and propositional proofs*, Proc. London Math. Soc. 73 (1996).
- [BIKPRS97] S. Buss, R. Impagliazzo, J. Krajíček, P. Pudlák, A. Razborov, J. Sgall, *Proof complexity in algebraic systems and bounded depth Frege systems with modular counting*, Comput. Complexity 6 (1996/97).
- [ALMSS98] S. Arora, C. Lund, R. Motwani, M. Sudan, M. Szegedy, *Proof verification and the hardness of approximation problems*, J. ACM 45 (1998).
- [TomzxCode] TomzxCode/p-np, GitHub repository, file `GOAL.md` (compiled 2026-10-04), informal.
- [AB09] S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Ch. 11 (the Hadamard-code PCP).

