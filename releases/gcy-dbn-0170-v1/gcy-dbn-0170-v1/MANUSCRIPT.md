# Certified Conditional Upper-Bound Certificates for the de Bruijn–Newman Constant ($\Lambda \le 17/100$, $343/2000$, and $43/250$)

**Author:** Sonny  
**Archive:** `gcy-dbn-0170-v1` (`GCY-1` Release Standard, Version `1.0.0`)  
**License:** `CC-BY-4.0`  
**Portal:** `https://gocheckyourself.org`

---

## Abstract and Prominent Evidence Boundary

Let $\Lambda \in \mathbb{R}$ denote the de Bruijn–Newman constant (de Bruijn 1950; Newman 1976). By Rodgers and Tao (2020), $\Lambda \ge 0$, so the Riemann hypothesis ($\Lambda \le 0$) is equivalent to $\Lambda = 0$ and remains **OPEN**. The sharpest peer-reviewed upper bound in the published literature is $\Lambda \le 0.2$ (Polymath15 2019; Platt and Trudgian 2021), while Jude Gomila (2026) released an unrefereed computer-assisted pipeline targeting $\Lambda \le 0.1787854$ and several other unrefereed 2026 preprints report smaller bounds down to $0.107965$ (including bounds relying on an imported unrefereed $\operatorname{Re}(s) > 7/8$ zero-free result; none of the certificates here use that input).

This standalone, self-contained archive supplies three **CONDITIONAL** computer-assisted certificate packages along the Polymath15–Platt–Trudgian–Gomila route:

| Conditional Bound | Exact Rational | $T$ | $y_0$ | $Y$ | Finite Rows $N$ | Changed Steps | Extra Analytic Condition |
|---|---|---|---|---|---|---|---|
| **$\Lambda \le 0.170$** | $17/100$ | $3279/20000$ | $11/100$ | $409909/500000$ | $691{,}008 \dots 14{,}500{,}000$ ($13{,}808{,}993$) | 9 | Frozen radius (proved for all $y > 0$) |
| **$\Lambda \le 0.1715$** | $343/2000$ | $1643/10000$ | $12/100$ | $819391/1000000$ | $691{,}008 \dots 12{,}000{,}000$ ($11{,}308{,}993$) | 5 | Frozen radius (proved for all $y > 0$) |
| **$\Lambda \le 0.172$** | $43/250$ | $3271/20000$ | $13/100$ | $820305/1000000$ | $691{,}008 \dots 12{,}000{,}000$ ($11{,}308{,}993$) | 4 | None |

In all three tuples, $X = 6{,}000{,}350{,}665{,}532$, the optional common-phase credit is switched off everywhere, and $T + y_0^2 / 2$ equals the stated rational bound identically.

### Exact Evidence Classification (Read Before Citing)

Every claim in this archive carries an explicit evidence label:

- **`PROVED (Lean 4.34.1 kernel)`** — Standalone zero-Mathlib Lean 4.34.1 (`lean/DeBruijnNewmanCertified.lean`, replayed via `lean/CheckReplay.lean` at `trustLevel = 0`, `64` constants, `30/30` target declarations, axioms $\subseteq [\texttt{propext}]$, `0 Classical.choice`, `0 Quot.sound`, `0 sorry`, `0` warnings; `4/4` genuine planted negative controls refuted by kernel `decide`):
  1. General algebraic soundness (over $\mathbb{Z}$ with cleared denominators) of directed floor/ceiling rational export, removal of nonnegative common-phase credit, correction-cap height transfer, high-height $R_2$ transfer with $\theta$-monotonicity, Möbius plus-branch criterion, and frozen block-charge domination.
  2. General frozen-radius rational bound $q_a = a^2 - t/16 > 2^{13} N > (25/24) N$ for ALL $691{,}008 \le a \le N \le 14{,}500{,}000$ and ALL $0 < t \le 1/2$, together with the exact rational Taylor upper bound $\sum_{j=0}^8 (1/25)^j/j! + R_9 < 25/24$ (bridging to $e^{1/25} < 25/24$ and $g_a(y)^2 N^y < 1$ for every $y > 0$).
  3. Exact tuple identities $T + y_0^2/2 \in \{17/100, 343/2000, 43/250\}$, strict ordering below $0.1787854 < 0.2 < 0.22 < 0.5$, exact height covers $Y^2 > 1 - 2T$, Platt–Trudgian verified-height margin ($(X+1)/2 \le 3{,}000{,}175{,}332{,}800 - 33.5$), and wall time-overhang and canopy geometry ($T + 2^{-30} < 1/2$, $\mathrm{TOP}^2 \ge 1 - 2 T_U$).
  4. Exact verification of all `15/15` frozen-radius subshards, all `42/42` finite directed binary64-to-decimal exports, exact refutation of the deliberately inward $\theta$ control, strict positivity of all `76/76` final gate exact rationals, and exact rational recomposition of all `3` plain margins, `2` short-block margins, and `15` high-height $R_2$ subshard margins and provisos.
- **`PROVED (paper, scoped)`** — Self-contained mathematical arguments in Section 3 for the ten written changed proof steps (correction cap, no common-phase credit, wall time guard, total height rule with band/table extensions, block charge inequality with two height rules and frozen domination, frozen-radius analytic step, optimised mollifier tables via auxiliary-disk reduction, handover at $1{,}080{,}000$, raised input caps, and directed binary64-to-decimal export). Every step is conditional on the explicitly named inherited premises and has not undergone journal peer review.
- **`COMPUTED`** — The `42` immutable stage/gate/export certificate files stored in `certificates/` (produced by server FLINT/Arb runs, NOT regenerated inside this archive) together with full offline exact verification by `scripts/verify_bundle.py`: `42/42` historical SHA-256 hashes, `6/6` verification recipes in exact `Fraction` arithmetic, complete 95-digit outward-rounded interval recomputation of `CORRECTION-CAP.json` (including Machin $\pi$, $e_0, \gamma_0, k_0$, strict convexity $t/2 - 1/(\ln 2000)^2 > 0$, $m = 2 \dots 2000$ termwise sum, and tail cap), block-charge small-amplitude verification ($H_4$: $\max a_i^* < 1$) and exact subset-product endpoint counts for all `15` block subshards, wall box-count geometry re-derivation (`6912`, `6496`, `6272`), certificate-to-Lean exact list parity and headline values & counts parity in `MANUSCRIPT.md`, and `6/6` genuine planted Python negative controls.
- **`CONDITIONAL`** — The three headline bounds $\Lambda \le 17/100$, $\Lambda \le 343/2000$, and $\Lambda \le 43/250$. Each follows **only if** (i) the published Polymath15 and Platt–Trudgian results hold as cited, (ii) the inherited pipeline's open referee questions (`I1`–`I7`, Section 2.4) hold, (iii) the written changed steps (Section 3) pass independent specialist review, and (iv) the retained native FLINT/Arb stage evaluations (finite rows, wall, height, error, tail) are reproduced and verified from source on an independent 64-bit toolchain.
- **`OPEN`** — Independent specialist review of the inherited pipeline (`I1`–`I7`) and changed steps; independent fresh native regeneration of the 1–2 hour FLINT/Arb server stages (the raw `0.170` producer directory is archived off-machine and not shipped in this archive); public availability of the two held `0.170` mollifier weight tables (`moll-691008.tab`, `moll-1080000.tab`, whose SHA-256 hashes are pinned in `certificates/0p170/tuple.json`); independent source and per-row log verification of any separate full-row recomputation program (not shipped and not relied upon here); and the Riemann hypothesis ($\Lambda = 0$).

---

## 1. Mathematical Background and Literature Context

### 1.1 Definition of the de Bruijn–Newman Constant $\Lambda$

Recall the Riemann xi function
$$\xi(s) = \frac{1}{2} s(s-1)\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\zeta(s).$$
Under the Polymath15 (2019) and Rodgers–Tao (2020) normalization, it admits the classical Fourier integral representation
$$H_0(z) := \frac{1}{8}\,\xi\!\left(\frac{1}{2} + \frac{iz}{2}\right) = \int_0^\infty \Phi(u) \cos(zu)\,du, \qquad \Phi(u) = \sum_{n=1}^\infty \left(2\pi^2 n^4 e^{9u} - 3\pi n^2 e^{5u}\right) \exp\!\left(-\pi n^2 e^{4u}\right). \tag{1}$$
De Bruijn (1950) introduced the one-parameter heat-flow deformation for $t \in \mathbb{R}$,
$$H_t(z) = \int_0^\infty e^{t u^2} \Phi(u) \cos(zu)\,du,$$
which satisfies the backward heat equation $\partial_t H_t = -\partial_z^2 H_t$ with $H_0$ as in (1) (Polymath15 normalization). De Bruijn proved that if $H_t$ has only real zeros, then $H_s$ has only real zeros for every $s \ge t$, and established $\Lambda \le 1/2$ (`CITED`).

Newman (1976) proved that there exists a single real threshold $\Lambda \in (-\infty, 1/2]$ such that $H_t$ has only real zeros if and only if $t \ge \Lambda$, and conjectured that $\Lambda \ge 0$ (`CITED`). Because the zeros of $H_0(z)$ correspond to the nontrivial zeros $\rho = (1 + iz)/2$ of $\zeta(s)$, so a zero of $H_0$ at real $x$ has $\operatorname{Im}\rho = x/2$, the Riemann hypothesis is equivalent to $\Lambda \le 0$.

### 1.2 Published Benchmarks and Recent Unrefereed Preprints (`CITED`)

| Year | Authors | Result | Verification / Venue Status |
|---|---|---|---|
| 1950 | N. G. de Bruijn | $\Lambda \le 1/2$ | Peer-reviewed (*Duke Math. J.* 17, 197–226) |
| 1976 | C. M. Newman | Existence of $\Lambda$; conjecture $\Lambda \ge 0$ | Peer-reviewed (*Proc. Amer. Math. Soc.* 61, 245–251) |
| 1994 | G. Csordas, W. Smith, R. S. Varga | Lehmer-pair mechanism for lower bounds on $\Lambda$ | Peer-reviewed (*Constr. Approx.* 10, 107–129) |
| 2009 | H. Ki, Y.-O. Kim, J. Lee | $\Lambda < 1/2$ (strict inequality) | Peer-reviewed (*Adv. Math.* 222, 281–306) |
| 2019 | D. H. J. Polymath (Polymath15) | $\Lambda \le 0.22$ (effective heat-flow criterion) | Peer-reviewed (*Res. Math. Sci.* 6, Art. 31) |
| 2020 | B. Rodgers, T. Tao | $\Lambda \ge 0$ (proving Newman's conjecture) | Peer-reviewed (*Forum Math. Pi* 8, e6) |
| 2021 | D. Platt, T. Trudgian | RH verified up to $H = 3{,}000{,}175{,}332{,}800$; corollary $\Lambda \le 0.2$ | Peer-reviewed (*Bull. London Math. Soc.* 53, 792–797) |
| 2026 | J. Gomila | $\Lambda \le 0.1787854$ (inherited pipeline & referee checklist) | Unrefereed preprint & code package |
| 2026 | D. M. Kornaus | $\Lambda < 0.172422$ (collision exclusion) | Unrefereed (Zenodo `22658444`) |
| 2026 | Mosaic Intelligence | $\Lambda \le 0.1965$, $3/16$, $0.16$, $0.1595$ | Unrefereed (Zenodo `20724170`, `21175533`; Tao $C_{21}$ page `21a`) |
| 2026 | S. Gordon | $\Lambda < 0.157657$ (zero dynamics / rational barrier) | Unrefereed preprint & partial formalization |
| 2026 | M. Planat, D. J. Raymond | $\Lambda < 0.156821$ (collision exclusion) | Unrefereed (`arXiv:2611.06245`) |
| 2026 | D. J. Raymond | $\Lambda \le 0.149395073827688$; and $\Lambda \le 0.107964910079$ (relies on an imported unrefereed $\operatorname{Re}(s) > 7/8$ zero-free result; its author calls the bound unconditional) | Unrefereed (Zenodo `23781981`, `23752103`) |
| 2026 | C. Hakimoglu-Brown | $\Lambda \le 0.13963$ (conditional on $\operatorname{Re}(s) > 7/8$ zero-free region) | Unrefereed (`arXiv:2610.12803`) |

None of the unrefereed 2026 claims by others have been assessed in this archive; they are listed for full scientific transparency. The certificates here use **only** the peer-reviewed height $H = 3{,}000{,}175{,}332{,}800$ of Platt and Trudgian (2021) and the peer-reviewed criterion of Polymath15 (2019), without assuming any unrefereed zero-free strip for $\zeta(s)$.

---

## 2. Polymath15 Criterion, Normalization, and Five-Stage Architecture

### 2.1 The Polymath15 Criterion and Effective Approximation (`CITED`)

Let $T \in (0, 1/2)$, $y_0 \in (0, 1)$, and $X \ge 200$. Under the normalization of Polymath15 (2019, Theorem 1.2), if:
1. *(Initial-time zero verification)* All nontrivial zeros of $\zeta(s)$ with $0 < \operatorname{Im}(s) \le X/2$ lie on the critical line $\operatorname{Re}(s) = 1/2$;
2. *(Curved intermediate-time barrier / wall)* $H_t(x + iy) \ne 0$ on the curved barrier connecting $(t, y) = (0, 1)$ to $(T, y_0)$ over $x \in [X, X + \sqrt{1 - y_0^2}]$ (and the associated upper-boundary barrier); and
3. *(Final-time zero-free strip)* $H_T(x + iy) \ne 0$ for all $x \ge X$ and $y \in [y_0, \sqrt{1 - 2T}]$;

then the de Bruijn–Newman constant satisfies
$$\Lambda \le T + \frac{y_0^2}{2}.$$

To certify nonvanishing at positive time $t \in (0, 1/2]$, Polymath15 (2019, Theorem 1.3, Proposition 6.6, equations (20)–(23)) approximates the normalized function $f_t(x + iy)$ (nonvanishing iff $H_t(x + iy) \ne 0$) by a truncated Dirichlet polynomial sum $B + \gamma \overline{A}$ (plus a small residual error bounded in magnitude by $E$): for an integer truncation index $N \ge 2$ indexing the window $x \in [x_N, x_{N+1})$, define
$$q_N = N^2 - \frac{t}{16}, \qquad x_N = 4\pi q_N, \qquad r_N = \frac{1}{50} - \frac{1}{2}\ln q_N < 0,$$
$$g_N(y) = e^{r_N y}, \qquad g_N'(y) = r_N g_N(y) < 0, \qquad c_N(y) = \frac{1 - g_N(y)}{1 + g_N(y)},$$
$$h_N(y) = 1 - 3y + \frac{4y(1+y)}{x_N^2}, \qquad \sigma_N(y) = \frac{1 + y}{2} + \frac{t}{4}\ln q_N - \frac{t \max(0, h_N(y))}{2 x_N^2},$$
$$\beta(m) = \exp\!\left(\frac{t (\ln m)^2}{4}\right), \qquad \kappa_N = \frac{t}{2(x_N - 6)}.$$

For any real mollifier vector $\lambda = (\lambda_d)_{d \in D}$ supported on a finite divisor set $D$ with $\lambda_1 = 1$, define the convolved coefficients for active integers $n \ge 1$,
$$b_n = \sum_{\substack{d \mid n,\, d \in D \\ n/d \le N}} \lambda_d\,\beta(n/d), \qquad a_n = \sum_{\substack{d \mid n,\, d \in D \\ n/d \le N}} \lambda_d\,\beta(n/d)\,(n/d)^y,$$
together with the per-term $L$-type charge, normalizer, and $\kappa$-correction:
$$\operatorname{ch}_n(y) = \max\!\Big(\big|b_n - g_N(y) a_n\big|,\; c_N(y)\big|b_n + g_N(y) a_n\big|\Big),$$
$$L_{\mathrm{sum}}(N, y) = \sum_{n \ge 2 \text{ active}} \operatorname{ch}_n(y)\,n^{-\sigma_N(y)}, \qquad M_N(y) = \sum_{d \in D} |\lambda_d|\,d^{-\sigma_N(y)} \ge 1,$$
$$Q_N(y) = 1 - g_N(y) - L_{\mathrm{sum}}(N, y), \qquad K_N(y) = g_N(y) \sum_{m=2}^{N} \beta(m)\,\big(m^{\kappa_N y} - 1\big)\,m^{y - \sigma_N(y)} \ge 0,$$
$$F_N(y) = \frac{Q_N(y)}{M_N(y)} - K_N(y),$$
where the nonnegative $\kappa$-correction $K_N(y)$ arises from replacing $m^{y(1+\kappa_N)}$ by $m^y$ in the secondary Dirichlet sum of Polymath15's effective approximation setup (Polymath15 2019, Theorem 1.3 and Proposition 6.6; Gomila 2026), and its binding to the native floor sits inside the disclosed open inherited premises `I3`–`I4`. Whenever $F_N(y) - E > 0$ uniformly across $N \in [N_{\mathrm{start}}, J]$ and $y \in [y_0, Y]$ (with $Y \ge \sqrt{1 - 2T}$) and the tail stage certifies nonvanishing for all $N \ge J$, the final-time strip $x \ge X$, $y \in [y_0, \sqrt{1-2T}]$ is zero-free.

### 2.2 The Three Tuples and Verified-Height Arithmetic (`PROVED (Lean 4.34.1 kernel)`)

With $X = 6{,}000{,}350{,}665{,}532$ and $N_{\mathrm{start}} = 691{,}008$, the Platt–Trudgian (2021) height $H = 3{,}000{,}175{,}332{,}800$ satisfies:
- $X / 2 = 3{,}000{,}175{,}332{,}766 = H - 34 < H$ (Polymath15 hypothesis (i) as printed);
- $(X + 1)/2 = 3{,}000{,}175{,}332{,}766.5 = H - 33.5 < H$, which strictly bounds $(X + \sqrt{1 - y_0^2})/2$ for every $0 < y_0 < 1$.

For the three parameter tuples:
1. **`0.170`:** $T = 3279/20000$, $y_0 = 11/100$, $Y = 409909/500000$, $J = 14{,}500{,}000$, $y_1 = 1/8$, handover $H_{\mathrm{moll}} = 1{,}080{,}000$.
   - $T + y_0^2/2 = \frac{3279}{20000} + \frac{121}{20000} = \frac{3400}{20000} = \frac{17}{100} = 0.170$.
   - $Y^2 - (1 - 2T) = \frac{1{,}553{,}124}{10^{12}} > 0$.
2. **`0.1715`:** $T = 1643/10000$, $y_0 = 12/100$, $Y = 819391/1000000$, $J = 12{,}000{,}000$, $y_1 = 1/8$, handover $H_{\mathrm{moll}} = 1{,}028{,}000$.
   - $T + y_0^2/2 = \frac{3286}{20000} + \frac{144}{20000} = \frac{3430}{20000} = \frac{343}{2000} = 0.1715$.
   - $Y^2 - (1 - 2T) = \frac{1{,}610{,}881}{10^{12}} > 0$.
3. **`0.172`:** $T = 3271/20000$, $y_0 = 13/100$, $Y = 820305/1000000$, $J = 12{,}000{,}000$, no block, handover $H_{\mathrm{moll}} = 1{,}028{,}000$.
   - $T + y_0^2/2 = \frac{3271}{20000} + \frac{169}{20000} = \frac{3440}{20000} = \frac{43}{250} = 0.172$.
   - $Y^2 - (1 - 2T) = \frac{293{,}025}{10^{12}} > 0$.

Every identity and inequality above is formally proved in `lean/DeBruijnNewmanCertified.lean` (`tuple_0p170_exact`, `tuple_0p1715_exact`, `tuple_0p172_exact`, `bounds_strict_ordering`, `height_cover_all_three_exact`, `platt_trudgian_height_margin`).

### 2.3 Five-Stage Pipeline Overview and Stored Stage Summary (`COMPUTED`)

Each certificate combines five computational stages stored in `certificates/<bound>/`:
- **Wall (`STEP3.json`):** Convex-zero-exclusion cover of the lower staircase ($t \in [t_{\mathrm{start}}, 129/800]$, $y \in [\sqrt{y_0^2 + 2(T - t)}, 1809/10000]$) and upper time slab ($t \in [129/800, T]$, $y \in [\sqrt{y_0^2 + 2(T - t)}, 1029/1250]$) over $x \in [X, X+1]$ (`32` $x$-subintervals per $(t, y)$ tile), joined to the retained `1185`-prism upper wall on $t \in [0, 129/800]$, $y \in [1809/10000, 1]$.
- **Finite rows (`STEP4.json`):** Sharded interval lower bounds on $F_N(y_0)$ for every integer $N \in [691{,}008, J]$, split at $H_{\mathrm{moll}}$ between the `64`-divisor mollifier (`mtype = 7`, divisors of $30{,}030 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13$) and the `4`-divisor mollifier (`mtype = 3`, divisors of $6 = 2 \cdot 3$), with common-phase credit disabled (`SG_GROUP_OFF = 1`).
- **Height transfer (`STEP5.json` / `STEP5B.json`, `HEIGHT.json`, `height-k*-*.csv`):** Interval-arithmetic upper-right Dini derivative bounds over cells covering $[N_{\mathrm{start}}, J] \times [y_0, Y]$ (total rule) and block subshards $\times [y_0, 1/8]$ (two-regime $R_2$ rule for `0.170` and `0.1715`), with every binary64 endpoint exported in its safe direction via exact hexadecimal dyadics.
- **Additive error & correction cap (`STEP6.json`, `CORRECTION-CAP.json`):** Exact rational upper bounds $E$ (two $N$-range pieces) and $K_{\mathrm{cap}}$, plus exact rational recomposition of every plain, short-block, and high-height $R_2$ margin and proviso.
- **Tail (`STEP7.json`):** Contraction ratio $D < 1$ and post-error lower bound $> 0$ covering all $N \ge J$ and $y \in [y_0, Y]$ (`48` interval gates).

Summary of stored stage metrics (all lower bounds rounded **down**, all upper bounds rounded **up**):

| Metric | `0.170` ($17/100$) | `0.1715` ($343/2000$) | `0.172` ($43/250$) |
|---|---|---|---|
| Finite rows covered (all positive) | $13{,}808{,}993$ (`85` shards) | $11{,}308{,}993$ (`73` shards) | $11{,}308{,}993$ (`67` shards) |
| Plain rows / Block rows | $13{,}759{,}841$ / $49{,}152$ | $11{,}296{,}705$ / $12{,}288$ | $11{,}308{,}993$ / $0$ |
| Smallest plain-row floor (lower) | $0.000217735$ ($N = 1{,}104{,}576$) | $0.000737721$ ($N = 695{,}104$) | $0.00381064$ ($N = 1{,}028{,}000$) |
| Smallest block-row floor (lower) | $0.000770655$ ($N = 1{,}080{,}000$) | $0.00572024$ ($N = 1{,}028{,}000$) | not used |
| Wall boxes settled (0 splits) | $6{,}912$ | $6{,}496$ | $6{,}272$ |
| Smallest wall floor (lower) | $0.05727$ | $0.20105$ | $0.30283$ |
| Height cells, worst $R_{\mathrm{upper}}$ (upper, $<0$) | $106$, $-0.04197$ | $116$, $-0.08128$ | $95$, $-0.08640$ |
| Error $E$ (upper) | $3.4745 \times 10^{-7}$ | $3.1976 \times 10^{-7}$ | $3.0928 \times 10^{-7}$ |
| Correction cap $K_{\mathrm{cap}}$ (upper) | $3.4887 \times 10^{-10}$ | $2.4923 \times 10^{-10}$ | $2.2400 \times 10^{-10}$ |
| Plain margin (lower) | $0.00021738$ | $0.00073740$ | $0.0038103$ |
| Short-block margin on $[y_0, 1/8]$ (lower) | $0.00077030$ | $0.0057199$ | not used |
| Worst $R_2$ margin on $[1/8, Y]$ (lower) | $0.0052569$ | $0.0051348$ | not used |
| Tail ratio $D$ at $J$ (upper, $<1$) | $0.99558$ | $0.95080$ | $0.87283$ |
| Tail post-error at $J$ (lower, $>0$) | $0.002856$ | $0.031663$ | $0.081802$ |
| Strict positive final gates in `GATES.json` | $36$ | $30$ | $10$ |

Notice that margins at `0.170` are narrow (`plain margin` $\approx 2.17 \times 10^{-4}$, `tail ratio` $D \approx 0.995574$, `tail slack` $1 - D \approx 0.004426$). The `0.172` certificate has the shortest list of changed steps (`4` vs `5` vs `9`) and widest margins (`plain margin` $\approx 3.81 \times 10^{-3}$, $D \approx 0.87282$).

### 2.4 Open Inherited Pipeline Conditions (`I1`–`I7`, `OPEN`)

All three certificates inherit the analytic structure and open referee checklist of Jude Gomila (2026) (who labels his package *"computer-assisted unconditional proof; not yet peer reviewed"*). Even after verifying every changed step in Section 3 and every arithmetic gate in Section 4, each headline bound remains **CONDITIONAL** on:
- **I1 (Criterion weld):** Exact correspondence between the implemented boundary/strip conditions and Polymath15 (2019, Theorem 1.2), including endpoints $t = 0, T$.
- **I2 (Closed barrier theorem and retained upper wall):** The inherited closed-prism barrier theorem and the retained `1185`-prism upper-wall certificate on $[X, X+1] \times [1809/10000, 1]$, $t \in [0, 129/800]$ (the earlier upstream `883`-prism certificate is historical provenance for Gomila's route and is not a separate numerical input here).
- **I3 (Barrier coefficients and error constants):** Full derivation and source-to-mathematics verification of the wall evaluator, quadrature bindings, barrier coefficients, and additive error constants.
- **I4 (Floor-to-modulus identification):** Identification of the native finite functional with a valid lower bound on $|f_t|$, with the correction $K_N(y)$ counted inside the floor separately from the approximation error $E$.
- **I5 (Global height and $x$-window transfer):** Complete source-to-proof verification of transferring a left-edge lower bound at $x_N$ across the window $[x_N, x_{N+1})$ and from $y_0$ to $[y_0, Y]$.
- **I6 (Per-term Dini implementation and sector enumeration):** Full source audit of the interval implementation of the per-term Dini bound, endpoint-count treatment, and exhaustive sector enumeration (which also carries the head primes once common-phase credit is disabled).
- **I7 (Retained upper wall and unregenerated native runs):** Independent fresh native 64-bit FLINT/Arb compilation and regeneration of the retained upper wall ($0 \le t \le 129/800$) and the five native stages (`finite_two.c`, `dini_total.c`, `wall_certifier.py`, `tail_join.c`, and companion `0.1715`/`0.172` binaries), none of which are re-executed inside this offline verification archive.

---

## 3. Self-Contained Derivations of the Changed Proof Steps

Every argument in this section is labeled `PROVED (paper, scoped)` under the inherited premises (`I1`–`I7`), with the algebraic cores also formalized in `lean/DeBruijnNewmanCertified.lean` (`PROVED (Lean 4.34.1 kernel)`).

### 3.1 Correction Cap (Used in `0.172`, `0.1715`, `0.170`)

In Gomila's original pipeline, monotonicity of $K_N(y)$ in $y$ was obtained from the endpoint inequality $\Xi(N) = \tfrac{1}{50} - \tfrac{1}{2}\ln(N^2 - T/16) + \tfrac{1}{2}\ln N + \tfrac{T\ln N}{2(x_N - 6)} + \tfrac{1}{y_0} < 0$. At $T = 3271/20000$ and $y_0 = 13/100$, $\Xi(691{,}008) \approx +0.989 > 0$, so monotonicity of $K_N(y)$ cannot be concluded by that test.

**Lemma 3.1 (Uniform Correction Cap Transfer).** Assume on $[y_0, Y]$ that:
1. $Q_N(y)$ is nondecreasing in $y$ (supplied by the total height rule, Section 3.4);
2. $M_N(y)$ is positive and nonincreasing in $y$ (from $\sigma_N'(y) \ge 1/2$ and $|\lambda_d| \ge 0$);
3. The native finite floor satisfies the inequality $\mathrm{floor}_N(y_0) \le Q_N(y_0)/M_N(y_0) - K_N(y_0)$ with $\mathrm{floor}_N(y_0) \ge 0$ and $K_N(y_0) \ge 0$;
4. $0 \le K_N(y) \le K_{\mathrm{cap}}$ uniformly over $N \in [N_{\mathrm{start}}, J]$ and $y \in [y_0, Y]$.

Then for every $y \in [y_0, Y]$,
$$F_N(y) = \frac{Q_N(y)}{M_N(y)} - K_N(y) \ge \mathrm{floor}_N(y_0) - K_{\mathrm{cap}}.$$

*Proof.* By (3), $Q_N(y_0) \ge M_N(y_0)(\mathrm{floor}_N(y_0) + K_N(y_0)) \ge 0$. By (1) and (2), $Q_N(y) \ge Q_N(y_0) \ge 0$ and $0 < M_N(y) \le M_N(y_0)$, so $Q_N(y)/M_N(y) \ge Q_N(y_0)/M_N(y_0) \ge \mathrm{floor}_N(y_0) + K_N(y_0)$. Subtracting $K_N(y) \le K_{\mathrm{cap}}$ and dropping $K_N(y_0) \ge 0$ gives the inequality. *(Formalized over cleared integers in Lean as `correction_cap_transfer_core`.)* $\square$

**Explicit outward-rounded computation of $K_{\mathrm{cap}}$.** From the inherited Polymath15 effective approximation setup as implemented in Gomila (2026) (Polymath15 2019, Theorem 1.3 and Proposition 6.6; sitting explicitly inside disclosed open premises `I3`–`I4`), the nonnegative $\kappa$-correction is $K_N(y) = g_N(y) \sum_{m=2}^{N} \beta(m)\,(m^{\kappa_N y} - 1)\,m^{y - \sigma_N(y)}$. Put $q_0 = N_{\mathrm{start}}^2 - t/16$, $x_0 = 4\pi q_0$, $\gamma_0 = \exp((\tfrac{1}{50} - \tfrac{1}{2}\ln q_0) y_0)$, $k_0 = t / (2(x_0 - 6))$, and $e_0 = (1 - Y)/2 + (t/4)\ln q_0 - t/(2 x_0^2)$. Across all $N \in [N_{\mathrm{start}}, J]$ and $y \in [y_0, Y]$: $g_N(y) \le \gamma_0$ (decreasing in $y$ and $N$), $\kappa_N \le k_0$ (decreasing in $N$), $\sigma_N(y) - y \ge e_0$ (using $\max(0, h_N(y)) \le 1$, $q_N \ge q_0$, $x_N \ge x_0$), and $m^{\kappa_N y} - 1 \le k_0 Y (\ln m) m^{k_0 Y}$ (by the mean value theorem for $e^u - 1 \le u e^u$, $u \ge 0$). Substituting these termwise upper bounds into $K_N(y)$ and writing $\ell = \ln m$ and $f(\ell) = \ell \exp\!\big(\tfrac{t}{4}\ell^2 - (e_0 - k_0 Y)\ell\big)$ yields
$$K_N(y) \le \gamma_0 k_0 Y \sum_{m=2}^{N} f(\ln m) \le \gamma_0 k_0 Y \sum_{m=2}^{J} f(\ln m).$$
Since $\frac{d^2}{d\ell^2}\ln f(\ell) = \frac{t}{2} - \frac{1}{\ell^2} > 0$ for all $\ell \ge \ln 2000$ (specifically $t/2 - 1/(\ln 2000)^2 > 0.0644 > 0$ at all three tuples), $\ln f$ — and hence $f$ itself — is strictly convex on $[\ln 2000, \ln J]$. Therefore every summand with $2001 \le m \le J$ is bounded above by $\max(f(\ln 2000), f(\ln J))$, yielding
$$K_{\mathrm{cap}} \ge \gamma_0 k_0 Y \left(\sum_{m=2}^{2000} f(\ln m) + (J - 2000)\max\!\big(f(\ln 2000), f(\ln J)\big)\right).$$
`scripts/verify_bundle.py` independently recomputes $\pi$ via Machin's identity with rigorous remainder, recomputes $e_0, \gamma_0, k_0$, verifies strict convexity, sums $m = 2 \dots 2000$, and checks strict containment inside `CORRECTION-CAP.json` in 95-digit outward-rounded interval arithmetic for all three tuples (`COMPUTED`).

### 3.2 Removal of Common-Phase Credit (Used in `0.172`, `0.1715`, `0.170`)

An optional nonnegative phase-grouping gain $\Delta \ge 0$ used in earlier runs is disabled everywhere (`SG_GROUP_OFF = 1`, `pair_branch = REMOVED`). Dropping $\Delta \ge 0$ preserves any lower bound (`no_common_phase_credit_preserves_lower` in Lean). In the height stage, removing the pair branch requires keeping all head primes in the ordinary charged sum $n = 2 \dots 4095$ (except block primes moved to $\mathrm{CH}_k$) and using strict interval separation to discard a branch of $h(y) = \max(u(y), v(y))$; at any undecided tie, the upper-right Dini derivative satisfies $D^+ \max(u, v) \le \max(D^+ u, D^+ v)$ (since for every $s > 0$, $\max(u(y+s), v(y+s)) - \max(u(y), v(y)) \le \max(u(y+s) - u(y), v(y+s) - v(y))$ whenever $u(y) = v(y)$, and similarly after multiplying by a positive differentiable weight; at a zero of $|u|$, $D^+|u| \le |u'|$).

### 3.3 Wall Time Guard and Geometry (Used in `0.172`, `0.1715`, `0.170`)

Every declared rational time interval $[a, b]$ in the wall mesh must satisfy $0 \le a < b \le T$ in exact rationals. Outward conversion to interval balls may overhang $T$ by at most $\varepsilon = 2^{-30}$, which remains strictly inside the Polymath15 approximation domain $t \in (0, 1/2)$ since $T + 2^{-30} < 1/2$ (`wall_time_and_canopy_geometry` in Lean). If the interval evaluator excludes zero on an enclosing ball $B \supset [a, b]$, then zero is excluded at every $t \in [a, b]$.

With $Y_B = 1809/10000$, $T_U = 129/800$, $\mathrm{TOP} = 1029/1250$, and $t_{\mathrm{start}} = T - (Y_B^2 - y_0^2)/2$:
- For $t \le t_{\mathrm{start}}$, $\sqrt{y_0^2 + 2(T - t)} \ge Y_B$, covered by the retained `1185`-prism upper wall on $[X, X+1] \times [Y_B, 1]$, $t \in [0, T_U]$.
- On $[t_{\mathrm{start}}, T_U]$, each time slab $[a, b]$ has lower edge $\lfloor \sqrt{y_0^2 + 2(T - b)} \rfloor_{10^{-12}}$ up to $Y_B$.
- On $[T_U, T]$, $\mathrm{TOP}^2 = (1029/1250)^2 = 0.67765824 > 1 - 2 T_U = 0.6775$ covers the upper curve $\sqrt{1 - 2t}$ (`wall_time_and_canopy_geometry` in Lean).
- Along $x$, $[X, X + 1] \supset [X, X + \sqrt{1 - y_0^2}]$ is partitioned into $N_X = 32$ equal strips, with $N_S = 13$ staircase time slices on $[t_{\mathrm{start}}, T_U]$ and $N_T = 6$ slab time slices on $[T_U, T]$ (adaptive $y$-steps $1/100$ below $1/5$, $1/50$ on $[1/5, 2/5)$, and $1/25$ on $[2/5, \mathrm{TOP}]$), yielding exact tile counts `6912` (`0.170`), `6496` (`0.1715`), and `6272` (`0.172`), all settled with `0` splits.

### 3.4 Total Height Rule, Band Transfer, and Per-Term Dini Bound (Used in `0.172`, `0.1715`, `0.170`)

Let $f_N(y) = g_N(y) + L_{\mathrm{sum}}(N, y) = 1 - Q_N(y)$. The inherited height criterion required $\mathrm{HEAD}(C) \le 0$ and every sector derivative $D \le 0$ separately (proving $L_{\mathrm{sum}}$ nonincreasing), which is genuinely false at $y_0 \le 0.13$ because $c'/c = 2|r|g/(1-g^2)$ drives positive derivatives for small $n$. However, the chain only needs $Q_N = 1 - f_N$ nondecreasing (or controlled by a bounded positive-part integral $I_N$).

**Lemma 3.2 (Dini Calculus and Step-Function Band Bound).** Let $f$ be continuous on $[y_0, Y]$ and $D^+ f(y) = \limsup_{h \to 0^+} (f(y+h) - f(y))/h$.
1. For finitely many functions, $D^+(\sum f_j) \le \sum D^+ f_j$; if $f$ is $C^1$, $D^+ f = f'$.
2. If $y_0 = s_0 < s_1 < \dots < s_m = Y$ and $\varphi$ is the right-continuous step function with $\varphi(y) = \varphi_j$ on $[s_{j-1}, s_j)$ satisfying $D^+ f(y) \le \varphi(y)$ on $[y_0, Y)$, then for every $y \in [y_0, Y]$,
   $$f(y) - f(y_0) \le \int_{y_0}^y \varphi(s)\,ds \le I := \sum_{j=1}^m \max(0, \varphi_j)(s_j - s_{j-1}).$$
   In particular, if $\varphi_j \le 0$ everywhere then $f$ is nonincreasing ($Q = 1 - f$ is nondecreasing), and if $\varphi_j \le -\theta$ ($\theta \ge 0$) on $[y_0, y_1)$ then $Q(y_1) \ge Q(y_0) + \theta(y_1 - y_0)$.

*Proof.* Put $\Phi(y) = \int_{y_0}^y \varphi(s)\,ds$ and $u = f - \Phi$. Then $u$ is continuous and $D^+ u(y) = D^+ f(y) - \varphi(y) \le 0$ on $[y_0, Y)$. If $u(y_2) > u(y_1)$ for some $y_0 \le y_1 < y_2 \le Y$, choose $\varepsilon > 0$ with $u(y_2) - u(y_1) > \varepsilon(y_2 - y_1)$, set $\psi(y) = u(y) - u(y_1) - \varepsilon(y - y_1)$, and let $y^* = \sup\{y \in [y_1, y_2] : \psi(y) \le 0\}$. By continuity $\psi(y^*) = 0$, $y^* < y_2$, and $\psi(y) > 0$ on $(y^*, y_2]$, forcing $D^+ \psi(y^*) \ge 0$, i.e., $D^+ u(y^*) \ge \varepsilon > 0$, a contradiction. Thus $u$ is nonincreasing, giving $f(y) - f(y_0) \le \Phi(y) \le I$. $\square$

**Per-term Dini bound for arbitrary real mollifier tables (`Lemma B_4`).** For any fixed real $\lambda_d$ ($d \in D$, $\lambda_1 = 1$) and $n \ge 2$ with $\ell = \ln n$, writing $\phi(n) = \exp(t\ell^2/4 - \sigma\ell)$, $C_0 = \sum_{d\text{ active}} \lambda_d \exp(t(\ln^2 d - 2\ell\ln d)/4)$, $C_y = \sum_{d\text{ active}} \lambda_d \exp(t(\ln^2 d - 2\ell\ln d)/4) d^{-y}$, $C_{yd} = \partial_y C_y$, and $w = e^{(\ell + r)y}$ yields
$$\operatorname{ch}_n(y)\,n^{-\sigma} = \phi(n) \max(|H_-|, c|H_+|), \qquad H_\pm = C_0 \pm w C_y.$$
Because $\sigma_N'(y) = \tfrac{1}{2} + \tfrac{3t}{2x_N^2} - \tfrac{2t(1+2y)}{x_N^4} \ge \tfrac{1}{2}$ below the kink $h_N(y) = 0$ and $\sigma_N'(y) = \tfrac{1}{2}$ above it (and $x_N^2 > 4$), $(\phi(n))' \le -(\ell/2)\phi(n)$ in the upper-Dini sense. Hence $D^+(\operatorname{ch}_n n^{-\sigma}) \le \phi(n) D_n(y)$ where $D_- = D^+|H_-| - (\ell/2)|H_-|$, $D_+ = c(D^+|H_+| + (c'/c - \ell/2)|H_+|)$, and $D_n = \max(D_-, D_+)$ unless strict interval separation isolates the active branch. None of these derivative identities depends on the Euler product shape of $\lambda_d$.

**Sector counting bound and total height rule (`Theorem T_0`).** For $n \in \{2, \dots, 4095\}$ the complete head sum is enclosed over each cell $C = [v_a, v_b] \times [y_a, y_b]$ (`HEAD`). For $n \ge 4096$, each integer lies in a sector with gcd pattern divisor $d_G$ and active divisor suffix; on any rational sub-box $[\ell_a, \ell_b]$ with $\ell_a \ne 0$, Lindemann–Weierstrass implies $e^{\ell_a} \notin \mathbb{Z}$, so the number of multiples of $d_G$ with $\ln n \in [\ell_a, \ell_b]$ is exactly $\lfloor e^{\ell_b}/d_G \rfloor - \lfloor e^{\ell_a}/d_G \rfloor$, bounding the positive-part sector derivative sum by
$$\mathrm{SMASS}_{\mathrm{sector}} = \sum_{\text{sub-boxes}} \left(\left\lfloor \frac{e^{\ell_b}}{d_G} \right\rfloor - \left\lfloor \frac{e^{\ell_a}}{d_G} \right\rfloor\right) \sup_{\text{box}}\phi \cdot \max\!\big(0, \sup_{\text{box}} D\big).$$
Adding $g'(C) < 0$ (which supplies a negative derivative credit of magnitude $|r| g \approx 2.3$ to $3.1$) yields the **total height rule**: if
$$\mathrm{HEAD}(C) + \mathrm{SMASS}(C) + \sup_C g' \le 0$$
on every cell covering $[N_{\mathrm{start}}, J] \times [y_0, Y]$, then $Q_N$ is nondecreasing on $[y_0, Y]$. In all three stored runs (`0.172`, `0.1715`, `0.170`), every cell satisfies this strict negative total-derivative bound (`band_mass_upper = 0`, `band_pos_leaves = 0` at `0.170`), so the integrated band excess is $I = 0$. *(Precision note on rule hierarchy: same-side implications hold — inherited pointwise $\Rightarrow$ termwise pointwise $\Rightarrow$ total pointwise $\Rightarrow$ total band, and termwise pointwise $\Rightarrow$ termwise band $\Rightarrow$ total band — while for a fixed positive budget, termwise band and total pointwise premises are in general incomparable.)*

### 3.5 Retained-Channel Block Charge Inequality and Two-Regime $R_2$ Transfer (Used in `0.1715`, `0.170`)

Let $p_1 < \dots < p_k$ be the $k$ smallest primes above $13$ (hence coprime to $D$, so for any subset $S \subseteq \{1, \dots, k\}$ with squarefree product $p_S = \prod_{i \in S} p_i \le N$, the only divisor $d \in D$ dividing $p_S$ is $d = 1$, giving $b_{p_S} = \beta(p_S)$ and $a_{p_S} = \beta(p_S) p_S^y$). Let $\mathcal{P}(N) = \{S : p_S \le N\}$ (containing $\varnothing$ and all singletons since $p_k \le N$), $B_k = \{p_S : S \in \mathcal{P}(N)\}$, and $A_n(\gamma) = (b_n + \gamma a_n) n^{-\sigma}/(1 + \gamma)$ for $|\gamma| \le g < 1$. Write $u_i = p_i^y \ge 1$ and $U_S = p_S^y = \prod_{i \in S} u_i$.

1. **Möbius supremum and plus-branch criterion:** For real $b, a$ and $0 \le g < 1$, $\gamma \mapsto (b + a\gamma)/(1 + \gamma)$ is analytic on $|\gamma| \le g$, maps $|\gamma| = g$ to a conjugation-symmetric circle meeting $\mathbb{R}$ at $f(\pm g)$, and attains its supremum at $\gamma \in \{+g, -g\}$:
   $$\sup_{|\gamma| \le g}\left|\frac{b + a\gamma}{1 + \gamma}\right| = \max\!\left(\frac{|b + ag|}{1 + g},\, \frac{|b - ag|}{1 - g}\right), \qquad (1 - g)|A_n(\gamma)| \le \operatorname{ch}_n\,n^{-\sigma}.$$
   For $b > 0$ and $a = b u$ ($u \ge 1$), the supremum sits at $\gamma = +g$ if and only if $g^2 u \le 1$ (`mobius_plus_branch_part_a` and `mobius_plus_branch_part_b` in Lean). Under hypothesis $H_3$ ($g^2 N^y \le 1$), every $S \in \mathcal{P}(N)$ satisfies $a_S^* := \sup_{|\gamma| \le g} |A_S(\gamma)| = \beta(p_S) p_S^{-\sigma} \frac{1 + g U_S}{1 + g}$.
2. **Block identity and fixed-$\gamma$ lower bound:** For unimodular completely multiplicative phases $e_{p_S} = \prod_{i \in S} e_{p_i}$ and $|A_i| \le a_i^* < 1$ (hypothesis $H_4$, independently verified $< 0.017$ across all `15` block subshards by `scripts/verify_bundle.py`),
   $$\sum_{S \in \mathcal{P}(N)} A_S e_{p_S} = \prod_{i=1}^k (1 + A_i e_{p_i}) - \sum_{S \notin \mathcal{P}(N)} \left(\prod_{i \in S} A_i\right) e_{p_S} + \sum_{\substack{S \in \mathcal{P}(N) \\ |S| \ge 2}} \left(A_S - \prod_{i \in S} A_i\right) e_{p_S},$$
   so by the triangle inequality,
   $$\left|\sum_{S \in \mathcal{P}(N)} A_S(\gamma) e_{p_S}\right| \ge L(\gamma) := \prod_{i=1}^k (1 - |A_i(\gamma)|) - \sum_{\substack{S \in \mathcal{P}(N) \\ |S| \ge 2}} \left|A_S(\gamma) - \prod_{i \in S} A_i(\gamma)\right| - \sum_{S \notin \mathcal{P}(N)} \prod_{i \in S} |A_i(\gamma)|.$$
3. **Supermultiplicativity and $\gamma$-defect polynomial:** Since $(\sum_{i \in S} \ln p_i)^2 \ge \sum_{i \in S} (\ln p_i)^2$, $\beta(p_S) \ge \prod_{i \in S} \beta(p_i)$. Moreover, for $s = |S| \ge 2$,
   $$G_S(\gamma) := \frac{1 + \gamma U_S}{1 + \gamma} - \prod_{i \in S} \frac{1 + \gamma u_i}{1 + \gamma} = \frac{1}{(1+\gamma)^s}\sum_{j=1}^{s-1} c_j \gamma^j, \qquad c_j = \binom{s-1}{j} + U_S \binom{s-1}{j-1} - e_j(u_S).$$
   Writing $v_i = u_i - 1 \ge 0$ and expanding $e_j(u) = \sum_{m=0}^j \binom{s-m}{j-m} e_m(v)$ shows $c_j \ge 0$ for every $1 \le j \le s-1$ by Pascal's identity, so $|G_S(\gamma)| \le \Gamma_{\mathrm{bound}}(S) := (1-g)^{-s} \sum_{j=1}^{s-1} c_j g^j$.
4. **Uniform disk bound and composition:** Setting
   $$d_S^{**} = \left(\beta(p_S) - \prod_{i \in S}\beta(p_i)\right)p_S^{-\sigma}\frac{1 + g U_S}{1 + g} + \left(\prod_{i \in S}\beta(p_i)\right)p_S^{-\sigma}\Gamma_{\mathrm{bound}}(S),$$
   $$L_*(g) = \prod_{i=1}^k (1 - a_i^*) - \sum_{\substack{S \in \mathcal{P}(N) \\ |S| \ge 2}} d_S^{**} - \sum_{S \notin \mathcal{P}(N)} \prod_{i \in S} a_i^*, \qquad \mathrm{CH}_k = (1 - g)(1 - L_*(g)),$$
   yields $L(\gamma) \ge L_*(g)$ uniformly on $|\gamma| \le g$, and hence $|Z(\gamma, e)| \ge 1 - g - L_{\mathrm{sum,new}}$ where $L_{\mathrm{sum,new}} = \sum_{n \ge 2, n \notin B_k} \operatorname{ch}_n n^{-\sigma} + \mathrm{CH}_k$. Notice that $L_*(g) = L(+g) - \varepsilon_k$ with $\varepsilon_k \ge 0$, and none of the three debit terms (defect, missing odd subsets, missing even subsets) may be dropped (explicit exact rational counterexamples exist for each).
5. **Frozen-form domination:** On a subshard $N_{\mathrm{start}} \le N \le N_{\mathrm{end}}$ with $g_e = g(N_{\mathrm{end}}) \le g(N) \le g_a = g(N_{\mathrm{start}}) < 1$, we have $1 - g_e \ge 1 - g(N) > 0$ and $L_*(g_a) \le L_*(g(N)) \le 1$ (since $a_i^*, (1+gU_S)/(1+g), g^j/(1-g)^s$ are nondecreasing in $g$, provided the frozen-radius condition $g_a^2 N^y \le 1$ holds). Multiplying gives $(1 - g_e)(1 - L_*(g_a)) \ge (1 - g(N))(1 - L_*(g(N)))$ (`frozen_block_charge_domination` in Lean), confirming the frozen block charge is conservative.
6. **Two-regime $R_2$ transfer across $y_1 = 1/8$:** On $[y_0, y_1]$, the block total height rule $\mathrm{HEAD}_{\notin B} + \sup \mathrm{CH}_k' + \mathrm{SMASS}_{\notin B} + \sup g' \le 0$ ($\mathrm{CH}_k$ is $C^1$ below the $\sigma$-kink near $y \approx 1/3$, enclosed on $N$-cells via Lemma D$_6$) keeps $F_{\mathrm{new}}(N, y) \ge \mathrm{floor}_{\mathrm{block}}(N, y_0) - K_{\mathrm{cap}}$. Simultaneously, the no-block total height rule holds with strict margin $\theta > 0$ on $[y_0, y_1]$, i.e., $\mathrm{HEAD} + \mathrm{SMASS} + \sup g' \le -\theta$, and with margin $0$ on $[y_1, Y]$. By Lemma 3.2, $Q(y) \ge Q(y_1) \ge Q(y_0) + \theta(y_1 - y_0)$ for all $y \in [y_1, Y]$. Given $0 < M_l \le M(y_0) \le M_u$, $0 < M(y) \le M(y_0)$, $Q(y_0) \ge M(y_0) f_{\mathrm{noblock}}$, $0 \le \theta' \le \theta$, $d = y_1 - y_0 > 0$, and the nonnegativity proviso $(M_u\text{ if }f_{\mathrm{noblock}} < 0\text{ else }M_l) f_{\mathrm{noblock}} + \theta' d \ge 0$, clearing denominators proves
   $$F(N, y) \ge f_{\mathrm{noblock}} + \frac{\theta' (y_1 - y_0)}{M_u} - K_{\mathrm{cap}}$$
   for all $y \in [y_1, Y]$ (`r2_transfer_theta_mono_core` in Lean).

### 3.6 Frozen-Radius Theorem for All $0 < t \le 1/2$ and All $y > 0$ (Used in `0.1715`, `0.170`)

**Proposition 3.3 (Frozen-Radius Condition).** Let $691{,}008 \le a \le N \le 14{,}500{,}000$ and $0 < t \le 1/2$. Set $q_a = a^2 - t/16$ and $g_a(y) = \exp\!\big((\tfrac{1}{50} - \tfrac{1}{2}\ln q_a) y\big)$. Then for every real $y > 0$,
$$g_a(y)^2 N^y = \left(\frac{e^{1/25} N}{q_a}\right)^y < 1.$$

*Proof.* Observe that $a \ge 691{,}008$ and $N \le 14{,}500{,}000$ with $0 < t \le 1/2$ imply
$$q_a = a^2 - \frac{t}{16} > 8192 N = 2^{13} N > \frac{25}{24} N$$
(`frozen_radius_all_domain_gt_8192N` and `frozen_radius_all_domain_gt_25_24_N` in Lean). Moreover, by the Taylor series of $e^{1/25}$ truncated at $j = 8$ with geometric remainder bound $\frac{1}{9!\,25^9}\cdot \frac{1}{1 - 1/250}$,
$$e^{1/25} < \sum_{j=0}^8 \frac{1}{j!\,25^j} + \frac{250}{249 \cdot 9!\,25^9} < \frac{25}{24}$$
(`exp_one_twentyfifth_taylor_lt_25_24` in Lean). Hence $0 < e^{1/25} N / q_a < 1$, so raising to any positive power $y > 0$ gives $g_a(y)^2 N^y < 1$. *(Note: this general proof supersedes the legacy proof note's narrower $0 < t \le 129/800$ domain clause, covering all operating times $T \in \{3271/20000, 1643/10000, 3279/20000\} \subset (0, 1/2]$.)* $\square$

In addition, all `15` actual block subshards ($9$ for `0.170`, $6$ for `0.1715`) individually satisfy $q_a > (25/24)b$ in `lean/DeBruijnNewmanCertified.lean` (`frozen_radius_all_15_sound`), with explicit $y_0$-upper enclosures $\le 0.2292$ (`0.170`) and $\le 0.2003$ (`0.1715`) verified in `scripts/verify_bundle.py`.

### 3.7 Optimised Mollifier Tables via Auxiliary-Disk Reduction (Used in `0.170`)

For any fixed real mollifier table $\lambda = (\lambda_d)_{d \in D}$ with $\lambda_1 = 1$, let $s^* = \sigma + i\operatorname{Im}(s^*)$ be the actual complex exponent and write $e_n = n^{-i\operatorname{Im}(s^*)}$ (completely multiplicative). After isolating the $\kappa$-correction $K_N(y)$, the target Dirichlet approximation has the form $B + \gamma \overline{A}$ where $A = \sum_{m \le N} \beta(m) m^{y - s^*}$ and $B = \sum_{m \le N} \beta(m) m^{-s^*}$. Define the auxiliary disk parameter $w = \gamma \overline{A}/A$ when $A \ne 0$ and $w = 0$ when $A = 0$. Then $|w| \le |\gamma| \le g$ and $B + \gamma \overline{A} = B + w A$. Multiplying by the fixed real mollifier $\sum_{d \in D} \lambda_d d^{-s^*}$ yields
$$\left(\sum_{d \in D} \lambda_d d^{-s^*}\right)(B + w A) = (1 + w) + \sum_{n \ge 2 \text{ active}} (b_n + w a_n) n^{-\sigma} e_n$$
uniformly for every $|w| \le g$, using only complete multiplicativity $e_{dm} = e_d e_m$ and $\lambda_1 = 1$. Since $|\sum_{d \in D} \lambda_d d^{-s^*}| \le M(\lambda) = \sum_{d \in D} |\lambda_d| d^{-\sigma}$, dividing by $M(\lambda)$ yields the exact same lower bound in the same error units whenever the numerator is positive, with the common-phase credit disabled (since Euler cancellation $b_p = 0$ at support primes is no longer used). On block indices $p_S$ coprime to $D$, only $d = 1$ divides $p_S$, so $b_{p_S} = \beta(p_S)$ and $a_{p_S} = \beta(p_S) p_S^y$ hold verbatim.

**Hold transparency note:** Per the legacy release hold policy, the two raw weight table files (`moll-691008.tab` and `moll-1080000.tab`) are **held** and omitted from this public archive; their cryptographic SHA-256 digests (`9aac488f...` and `06e9a9cb...`) remain pinned in `certificates/0p170/tuple.json`.

### 3.8 Handover at $N = 1{,}080{,}000$ (Used in `0.170`)

Splitting the integer range $[691{,}008, 14{,}500{,}000]$ at $H_{\mathrm{moll}} = 1{,}080{,}000$ instead of $1{,}028{,}000$ partitions the integers into two disjoint exact intervals $[691{,}008, 1{,}079{,}999]$ (`mtype = 7`, `64`-divisor mollifier) and $[1{,}080{,}000, 14{,}500{,}000]$ (`mtype = 3`, `4`-divisor mollifier). Because a positive lower bound certifies nonvanishing pointwise on each $x$-window $[x_N, x_{N+1})$, no continuity of the auxiliary mollifier across $N = H_{\mathrm{moll}}$ is required. Consistency across finite shards, block shards, and height legs (zero straddling shards) is verified exactly by `scripts/verify_bundle.py`.

### 3.9 Raised Input Caps (Used in `0.170`)

1. **Error screen:** Convenience guards $\sigma > 1.67$ and $y_{\mathrm{top}} < 0.824$ in earlier code were relaxed to $0.68$ / exact domain checks, while retaining every operative analytic inequality (`bt_exponent_upper - sigma_lower < -1`, $y_{\mathrm{top}} \le 1$, $0 < t \le 1/2$, $x \ge 200$) unchanged.
2. **Tail join:** Increasing the finite-to-tail join from $J = 12{,}000{,}000$ to $J = 14{,}500{,}000$ and setting the tail lower height to $y_0 = 11/100$ (`lower_y_squared = 121/10000` in `0p170/STEP7.json`) does not alter the verified height $H$ at $t = 0$. All monotone cap derivatives ($-(T/2)\ln a + 1/(q - \ln a) < 0$ and $1 - \sigma + 1/(q - \ln a) < 0$ for $q = \ln N \ge \ln J$) and `48` tail interval gates remain evaluated at the declared $J$ and $y_0$.

### 3.10 Directed Binary64-to-Decimal Export (Used in `0.172`, `0.1715`, `0.170`)

Height stages log binary64 endpoints as exact hexadecimal dyadic rationals $q = p / 2^k$. On any decimal grid $h = 10^e > 0$, exporting a lower bound as $L = h \lfloor q/h \rfloor$ and an upper bound as $U = -h \lfloor -q/h \rfloor$ guarantees $L \le q \le U$ unconditionally (`directed_floor_export_le` and `directed_ceil_export_ge` in Lean). All `44` endpoint/sentinel fields in `certificates/directed/DIRECTED-EXPORTS.json` are classified into:
- **`42` finite endpoints** (`21` of which had been rounded inward in an earlier naive print and were repaired to outward directed decimals), every single one verified in Lean (`directed_exports_all_42_sound`) and Python (`float.fromhex` $\to$ exact `Fraction`); and
- **`2` unused `inf` sentinels** (`theta_lower_below_y1` on the two `0.170` TOTAL legs, excluded from all arithmetic).

Every single one of the `76` final gates across all three bounds (`36` at `0.170`, `30` at `0.1715`, `10` at `0.172`) recomposes strictly positive in exact rationals (`final_gates_all_76_positive`, `plain_margins_all_3_recomposed`, `block_low_margins_all_2_recomposed`, `r2_subshards_all_15_sound`), preserving six leading significant digits on every comparable gate. A real negative control (`certificates/directed/WRONG-DIRECTION-CONTROL.json`) proves that an inward-rounded $\theta$ (`1.6172943298374978 > 7283646141204571 / 4503599627370496`) is rejected even though a naive margin-positivity test alone would accept it (`wrong_direction_control_exact` in Lean).

---

## 4. Machine-Checked Lean 4.34.1 Algebraic and Gate Core

The standalone zero-Mathlib Lean 4.34.1 module `lean/DeBruijnNewmanCertified.lean` compiles cleanly (`0` errors, `0` warnings, `0 sorry`) and replays through `lean/CheckReplay.lean` at `trustLevel = 0`:

- **Constants replayed:** `64`
- **Target declarations verified:** `30 / 30`
- **Axioms:** strictly $\subseteq [\texttt{propext}]$ (`0 Classical.choice`, `0 Quot.sound`, `0 native_decide`, `0` custom axioms, `0` unsafe/opaque declarations)
- **Planted Lean negative controls (`lean/DeBruijnNewmanCertified_planted_fail.lean`):** `4 / 4` genuinely mutated false theorems (`plant1` inward $\theta$ export, `plant2` $10^{-5}$-tightened `0.170` tuple bound, `plant3` $2\times 10^{-6}$-lowered $Y$ cover, `plant4` exceeded Platt–Trudgian height) are refuted by the Lean 4.34.1 kernel (`EXIT = 1`).

---

## 5. Complete Audit and Evidence Ledger of All 19 Legacy Results

This table audits all `19` entries from the legacy de Bruijn–Newman family (`17` numbered results plus `2` open questions) under the strict `GCY-1` evidence standard:

| # | Legacy Item | Strict `GCY-1` Label | Exact Local Verification / Audit Status |
|---|---|---|---|
| 1 | Polymath15 criterion ($\Lambda \le T + y_0^2/2$) + Platt–Trudgian verified height $H = 3{,}000{,}175{,}332{,}800$ | **`CITED`** + **`PROVED (Lean 4.34.1 kernel)`** (height margin) | Primary-source verified; exact margin $X/2 = H - 34$, $(X+1)/2 = H - 33.5$ proved in Lean (`platt_trudgian_height_margin`). |
| 2 | Conditional bound $\Lambda \le 43/250 = 0.172$ (`4` changed steps) | **`CONDITIONAL`** | Tuple, height cover, wall geometry, and all `10` gates Lean-proved; stored stage arithmetic verified offline; conditional on `I1`–`I7` and native runs. |
| 3 | Conditional bound $\Lambda \le 343/2000 = 0.1715$ (`5` changed steps + frozen radius) | **`CONDITIONAL`** | Tuple, height cover, wall geometry, `6` frozen-radius subshards, `6` $R_2$ subshards, and all `30` gates Lean-proved; conditional on `I1`–`I7` and native runs. |
| 4 | Conditional bound $\Lambda \le 17/100 = 0.170$ (`9` changed steps + frozen radius) | **`CONDITIONAL`** | Tuple, height cover, wall geometry, `9` frozen-radius subshards, `9` $R_2$ subshards, and all `36` gates Lean-proved; margins thin; conditional on `I1`–`I7` and native runs. |
| 5 | All five stages pass for the three tuples (stored outputs) | **`COMPUTED`** | All `42/42` immutable certificate files verified against historical SHA-256 hashes; stored stage runs are **not** regenerated inside this archive (`0.170` server producer directory is archived off-machine). |
| 6 | Stored results agree with one another and exact arithmetic (`6` recipes) | **`COMPUTED`** + **`PROVED (Lean 4.34.1 kernel)`** (`76` gates, `42` exports) | Full offline replay in `scripts/verify_bundle.py` (exact `Fraction` + 95-digit outward `Decimal` interval recomputation of `K_cap` and `H_4` + `6/6` planted Python controls) + Lean `trustLevel = 0`. |
| 7 | Correction cap step | **`PROVED (paper, scoped)`** + **`PROVED (Lean 4.34.1 kernel)`** (transfer core) + **`COMPUTED`** (95-digit cap) | Algebraic transfer proved in Lean (`correction_cap_transfer_core`); all `3` caps recomputed from scratch at 95 digits with strict convexity check. |
| 8 | Removal of common-phase credit | **`PROVED (paper, scoped)`** + **`PROVED (Lean 4.34.1 kernel)`** (monotonicity) | Algebraic monotonicity proved in Lean (`no_common_phase_credit_preserves_lower`); `SG_GROUP_OFF = 1` verified on all `225` shards across all `3` bounds. |
| 9 | Wall time guard | **`PROVED (paper, scoped)`** + **`PROVED (Lean 4.34.1 kernel)`** (overhang & canopy) | Overhang $T + 2^{-30} < 1/2$, canopy $\mathrm{TOP}^2 \ge 1 - 2 T_U$, and transition times proved in Lean; exact box counts `6912`/`6496`/`6272` re-derived in Python. |
| 10 | Total height rule (with band/table extensions) | **`PROVED (paper, scoped)`** | Dini step-function proof, per-term table extension, and sector-counting bound derived in Section 3.4 (band hierarchy phrasing tightened); zero positive band mass at `0.170`. |
| 11 | Block charge inequality with two height rules ($R_2$) | **`PROVED (paper, scoped)`** + **`PROVED (Lean 4.34.1 kernel)`** (Möbius, frozen domination, $R_2$ transfer) | Möbius plus-branch iff, frozen domination, $R_2$ $\theta$-monotonicity, and all `15` $R_2$ subshard recompositions proved in Lean; `H_4` and subset-product counts recomputed in Python. |
| 12 | Optimised mollifier tables (`0.170`) | **`PROVED (paper, scoped)`** | Derived via auxiliary-disk reduction ($w = \gamma\overline{A}/A$) in Section 3.7; raw `.tab` files are **held** per release hold policy (SHA-256 hashes pinned in `0p170/tuple.json`). |
| 13 | Handover at $N = 1{,}080{,}000$ (`0.170`) | **`PROVED (paper, scoped)`** + **`COMPUTED`** (shard tiling) | Disjoint domain composition derived in Section 3.8; non-straddling shard tiling verified across all `85` shards (`13{,}808{,}993` rows) in Python. |
| 14 | Finite-row program with block and table branches (`0.170`) | **`COMPUTED`** (stored shard outputs); **`OPEN`** (independent native rerun) | Stored `STEP4.json` shard tiling, `PASS` flags, `uncert_rows = 0`, and floors verified offline. Legacy text reported an internal second-program recomputation of all `13{,}808{,}993` rows; because its source and per-row log are not shipped here, that report is **not** claimed as independently verified evidence in this archive. |
| 15 | Raised input caps (error prefilter & tail join $J = 14.5\text{M}$, $y_0 = 11/100$) | **`PROVED (paper, scoped)`** | Operative analytic guards retained; tail `J = 14{,}500{,}000`, `lower_y_squared = 121/10000`, `48` gates verified in `0p170/STEP7.json`. |
| 16 | Frozen-radius condition ($g_a(y)^2 N^y < 1$ for all $y > 0$) | **`PROVED (Lean 4.34.1 kernel)`** (rational core + Taylor $e^{1/25} < 25/24$) + **`PROVED (paper, elementary)`** | Fixed to cover all $0 < t \le 1/2$ and all $691{,}008 \le a \le N \le 14{,}500{,}000$ (`frozen_radius_all_domain_gt_8192N`, `frozen_radius_all_15_sound`). |
| 17 | Directed binary64-to-decimal export | **`PROVED (Lean 4.34.1 kernel)`** (general containment + all `42` exports + `76` gates) + **`COMPUTED`** (hex decoding) | General floor/ceil export theorems, all `42` finite exports (`2` unused `inf` sentinels excluded), wrong-direction refutation, and all `76` gates Lean-proved and Python-verified. |
| 18 | Inherited pipeline open referee questions (`I1`–`I7`) and fresh native reruns | **`OPEN`** | Explicitly retained as open conditional premises; not discharged by offline gate verification. |
| 19 | The Riemann hypothesis ($\Lambda = 0$) | **`OPEN`** | By Rodgers and Tao (2020), $\Lambda \ge 0$; no positive upper bound decides $\Lambda = 0$. |

---

## 6. Offline Verification Protocol

Unzip `gcy-dbn-0170-v1.zip` into a clean directory and run from inside `gcy-dbn-0170-v1/`:

```bash
python -I scripts/verify_bundle.py
```

The verifier uses **zero** third-party Python packages (standard library only), contains **zero** `assert` statements (safe under both `python -I` and `python -O -I`), and executes:
1. Exact payload SHA-256 integrity verification (`0` missing, `0` extra files) and historical `42/42` legacy certificate hash verification.
2. All `6` verification recipes in exact `Fraction` arithmetic (tuples, `225` finite shards across `36{,}426{,}979` total rows, correction-cap cross-checks, final plain/block/$R_2$ margins and provisos, wall/height/tail stage consistency and wall box-count re-derivation, `44`-field directed export hex decoding and `76`-gate CSV/JSON exact match, wrong-direction control).
3. Independent 95-digit outward-rounded interval recomputation of `CORRECTION-CAP.json` (including Machin $\pi$ enclosure and convexity check) plus block-charge $H_4$ and exact subset-product counts for all `15` block subshards.
4. Certificate-to-Lean exact list parity and headline values & counts parity in `MANUSCRIPT.md`.
5. `6/6` genuine planted Python negative controls (inward $\theta$ export, dropped shard, inflated error $E$, tightened $K_{\mathrm{cap}}$, mutated tuple $T$, negated gate margin — each rejected via explicit `VerificationError`).
6. Pinned Lean 4.34.1 compilation (`0` errors, `0` warnings), `CheckReplay.lean` kernel replay at `trustLevel = 0` (`64` constants, `30/30` targets, `0 Classical.choice`, `0 Quot.sound`), and `4/4` planted Lean negative controls (`EXIT != 0`).

Expected final output: `ALL_BUNDLE_CHECKS_PASSED` (`exit code 0`, runtime $\approx 30$ seconds). Reviewers without a local Lean 4.34.1 toolchain can pass `--skip-lean` to run all Python verification stages and planted controls (`PYTHON_STAGES_PASSED (Lean skipped via --skip-lean)`, `exit code 0`).

---

## 7. Primary-Source Verified References (`CITED`)

1. **N. G. de Bruijn**, "The roots of trigonometric integrals", *Duke Mathematical Journal*, Vol. 17, No. 3 (1950), pp. 197–226. DOI: `10.1215/S0012-7094-50-01720-0`.
2. **C. M. Newman**, "Fourier transforms with only real zeros", *Proceedings of the American Mathematical Society*, Vol. 61, No. 2 (1976), pp. 245–251. DOI: `10.1090/S0002-9939-1976-0434982-5`.
3. **G. Csordas, W. Smith, and R. S. Varga**, "Lehmer pairs of zeros, the de Bruijn–Newman constant $\Lambda$, and the Riemann Hypothesis", *Constructive Approximation*, Vol. 10, No. 1 (1994), pp. 107–129. DOI: `10.1007/BF01205170`.
4. **H. Ki, Y.-O. Kim, and J. Lee**, "On the de Bruijn–Newman constant", *Advances in Mathematics*, Vol. 222, No. 1 (2009), pp. 281–306. DOI: `10.1016/j.aim.2009.04.003`.
5. **D. H. J. Polymath**, "Effective approximation of heat flow evolution of the Riemann $\xi$ function, and a new upper bound for the de Bruijn–Newman constant", *Research in the Mathematical Sciences*, Vol. 6, Issue 3 (2019), Art. 31. DOI: `10.1007/s40687-019-0193-1`; `arXiv:1904.12438`.
6. **B. Rodgers and T. Tao**, "The de Bruijn–Newman constant is non-negative", *Forum of Mathematics, Pi*, Vol. 8 (2020), e6. DOI: `10.1017/fmp.2020.6`; `arXiv:1801.05914`.
7. **D. Platt and T. Trudgian**, "The Riemann hypothesis is true up to $3 \cdot 10^{12}$", *Bulletin of the London Mathematical Society*, Vol. 53, Issue 3 (2021), pp. 792–797. DOI: `10.1112/blms.12460`; `arXiv:2004.09765`.
8. **A. Selberg**, "On the zeros of Riemann's zeta-function", *Skrifter utgitt av Det Norske Videnskaps-Akademi i Oslo I. Mat.-Naturv. Klasse*, No. 10 (1942), pp. 1–59.
9. **J. B. Conrey**, "More than two fifths of the zeros of the Riemann zeta function are on the critical line", *Journal für die reine und angewandte Mathematik*, Vol. 399 (1989), pp. 1–26. DOI: `10.1515/crll.1989.399.1`.
10. **F. Johansson**, "Arb: efficient arbitrary-precision midpoint-radius interval arithmetic", *IEEE Transactions on Computers*, Vol. 66, No. 8 (2017), pp. 1281–1292. DOI: `10.1109/TC.2017.2690633`; `arXiv:1611.02831`.
11. **J. Gomila**, "$\Lambda \le 0.1787854$", note (`https://judegomila.com/posts/riemann-lambda-0.1787854`) and audit repository (`https://github.com/judegomila/dbn-lambda-01787854-candidate-audit`, paper-pinned commit `6222740efae58d773a70ff929cf12a34932d2af0` and HEAD `a74738deb6d5e0f76887cb36901da08b68dca705`, 2026; unrefereed).
12. **T. Tao and contributors**, *Optimization Problems* maintained constants table, constant $C_{21}$ (page `21a`, de Bruijn–Newman constant), `https://teorth.github.io/optimizationproblems/constants/21a.html` (accessed 2026-11-26).
13. **C. Hakimoglu-Brown**, "A conditional bound $\Lambda \le 0.13963$ for the de Bruijn–Newman constant" (2026), `arXiv:2610.12803` (unrefereed).
14. **M. Planat and D. J. Raymond**, "Certified Collision Exclusion and an Unconditional Upper Bound $\Lambda < 0.156821$ for the de Bruijn–Newman Constant" (2026), `arXiv:2611.06245` (unrefereed).
15. **D. M. Kornaus**, "Collision Exclusion in the de Bruijn-Newman Heat Flow" (2026, $\Lambda < 0.172422$), Zenodo, DOI: `10.5281/zenodo.22658444` (unrefereed).
16. **D. J. Raymond**, "Correlated translated probes and the bound $\Lambda < 0.149396$ for the de Bruijn–Newman constant" (2026), Zenodo, DOI: `10.5281/zenodo.23781981`, and "A computer-assisted bound $\Lambda \le 0.107964910079$ for the de Bruijn–Newman constant" (2026), Zenodo, DOI: `10.5281/zenodo.23752103` (unrefereed; relies on an imported unrefereed $\operatorname{Re}(s) > 7/8$ zero-free result, though its author calls the bound unconditional).
17. **S. Gordon**, "An upper bound $\Lambda < 0.157657$ for the de Bruijn–Newman constant" (2026), SSRN `7608638` / `dbn-upper-bound` (unrefereed).
18. **Mosaic Intelligence**, "A certified unconditional upper bound $\Lambda \le 0.1965$ for the de Bruijn–Newman constant" (2026), Zenodo, DOI: `10.5281/zenodo.20724170`; "A certified unconditional upper bound $\Lambda \le 0.1875$ for the de Bruijn–Newman constant" (2026), Zenodo, DOI: `10.5281/zenodo.21175533`; and subsequent $0.16$ / $0.1595$ entries listed on Tao's $C_{21}$ (page `21a`) table (unrefereed).
