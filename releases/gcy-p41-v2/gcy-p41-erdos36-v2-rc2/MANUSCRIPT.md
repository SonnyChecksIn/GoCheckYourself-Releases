# Certified Continuum Bounds and Minimizer Localization for Erdős Problem `#36` (Minimum Overlap): `0.380623402716 <= c* <= 0.380871622293` via a 17-Leaf 1D Bessel Random-Offset SDP

- **Author:** Sonny
- **Date (UTC):** 2026-11-27
- **Deposit Slug:** `gcy-p41-erdos36-v2` (Version 2.0.0, superseding Version 1.0.0 DOI `10.5281/zenodo.24565495`, Concept DOI `10.5281/zenodo.24565494`)
- **License:** CC-BY-4.0
- **Rounding Convention (Strict Outward):** Every displayed lower bound (and every diagnostic lower margin/pivot) is strictly truncated downward (floor) below its certified 256-bit Arb / exact-rational value; every displayed upper bound and bracket width is strictly rounded upward (ceiling) above its exact rational or 256-bit Arb value.
- **Evidence Labels:** Every claim is labeled `PROVED`, `COMPUTED`, `CITED`, `CONJECTURED`, or `OPEN`. Determining the exact value of Erdős's minimum overlap constant $c^*$ remains `OPEN`.

---

## Abstract

Building on Erdős (1955), Moser (1959), Swinnerton-Dyer's theorem as published in Haugland (1996), Haugland (2016), Anstreicher (2009), White (2022), Georgiev–Gómez-Serrano–Tao–Wagner (2025), Yuksekgonul et al. (2026), Bicker (2026, Aster), Kim–Pilanci (2026), Liam Price (2026), Atris Labs (2026), and Will Kirschenman (2026) (`CITED`), we present a compact, self-contained offline verification deposit (`17` 1D leaves, `115,675` bytes = `112.96 KiB` certificate JSON) establishing three certified results for Erdős's minimum overlap constant
$$c^* = \inf_{\substack{f : [-1, 1] \to [0, 1] \\ \int_{-1}^1 f(x)\,dx = 1}} \Omega(f), \qquad \Omega(f) = \sup_{t \in [-2, 2]} \int_{\mathbb{R}} f(x)\bigl(1 - f(x + t)\bigr)\,\mathbf{1}_{[-1,1]}(x)\mathbf{1}_{[-1,1]}(x + t)\,dx.$$
By Swinnerton-Dyer's theorem as published in Haugland (1996) together with $L^1$ density of step functions (also restated in Haugland 2016 and White 2022, `CITED`), this continuum infimum $c^*$ equals Erdős's discrete limit $\lim_{n \to \infty} M(n)/n$.

1. **Global Continuum Lower Bound (`PROVED` — paper continuum reduction + 256-bit Arb / exact-integer certification + Lean-checked integer/rational algebraic core):**
   $$c^* \;\ge\; \mathbf{0.380623402716} \qquad (\text{strict 16-decimal floor } \mathbf{0.3806234027168730},\; \text{Arb ball } [0.3806234027168730165245169 \pm 7.87 \times 10^{-27}]).$$
   Every measurable admissible function $f$ is covered via exact reflection symmetry ($h \mapsto -h$) and a gap-free `17`-leaf 1D partition of the linear moment $h(f) = -2\int_{-1}^1 x f(x)\,dx \in [0, 1]$, replacing the `413`-leaf 5D harmonic-branching archive (`534 MiB`) of Version 1.0.0 (`0.380600332185`, `PROVED`/`COMPUTED`) while improving the global lower bound by `+0.000023070531` (`+2.31e-5`). All `17/17` leaves replay from raw dual parameters in `~1.0` s via our zero-dependency pure-Python exact-integer backend (`--exact-stdlib`) or `~3.3` s via our dual 256-bit Arb backend (Gershgorin + zero-shift Cholesky).
2. **Self-Contained Upper Witnesses & Tightened Two-Sided Bracket (`PROVED` — exact integer + 256-bit Arb / exact `isqrt`):**
   - A bundled `600`-piece discontinuous degree-1 piecewise-linear witness (`data/upper_pwl_dg1_n600.json`, constructed via asymmetric refinement of our Version 1.0.0 `600`-step witness, independent of TTT-Discover's `600`-piece step construction) certifies via exact integer cubic cross-correlation and 256-bit Arb / exact-rational quadratic derivative root isolation:
     $$c^* \;\le\; \mathbf{0.380871622293} \qquad (\text{strict 16-decimal ceiling } \mathbf{0.3808716222921195},\; \text{Arb ball } [0.3808716222921194056666\ldots \pm 3.93 \times 10^{-77}]).$$
   - A bundled `1200`-step piecewise-constant witness (`data/upper_step_n1200.json`) certifies via zero-float carry-free Kronecker exact integer convolution:
     $$c^* \;\le\; \frac{142826858367008447}{375000000000000000} \;\le\; \mathbf{0.380871622313} \qquad (\text{strict 16-decimal ceiling } \mathbf{0.3808716223120226}).$$
   - Together, the self-contained outward-rounded bracket is
     $$\mathbf{0.380623402716} \;\le\; c^* \;\le\; \mathbf{0.380871622293}, \qquad \text{width } \le \mathbf{0.000248219576} < 0.000249.$$
3. **Self-Contained Minimizer Localization Corollary (`PROVED` — paper reduction + 256-bit Arb / exact-integer certification):**
   Leaves `3..16` (`14` leaves covering `[0.006, 1.000]`) certify
   $$\Omega(f) \;\ge\; \mathbf{0.380884317851} \qquad (\text{strict 16-decimal floor } \mathbf{0.3808843178519172},\; \text{Arb ball } [0.3808843178519172198911820 \pm 4.82 \times 10^{-26}])$$
   for every admissible measurable $f$ with $|h(f)| \ge 0.006$. Consequently, **every admissible measurable $f$ with $\Omega(f) < 0.3808843178519172$ satisfies $|h(f)| < 0.006$** — directly from Leaves `3..16` alone. Combining this outer threshold with any valid upper bound strictly below `0.3808843178519172` — in particular our self-contained bundled witnesses `PWL600` ($\le 0.3808716222921195$, margin `>= 0.000012695559`) or `Step1200` ($\le 0.3808716223120226$) — proves inside this bundle (without external `CITED` upper bounds) that $c^* < 0.3808843178519172$, and hence **every global minimizer (if one exists) and eventually every minimizing sequence satisfies $|h(f)| < 0.006$**.

---

## 1. Benchmark Context (`CITED` / `PROVED` / `COMPUTED`)

| Milestone / Source | Lower Bound | Upper Bound | Bracket Width | Evidence Label |
|---|---:|---:|---:|---|
| Moser (1959, $\sqrt{4-\sqrt{15}}$) / Haugland (1996, 2016) | `0.356393` | `0.380927` | `0.024534` | `CITED` |
| White (2022, `arXiv:2201.05704`) | `0.379005` | `0.380927` | `0.001922` | `CITED` |
| Georgiev–Gómez-Serrano–Tao–Wagner (2025, `arXiv:2511.02864`) | `0.379005` | `0.380924` | `0.001919` | `CITED` |
| Yuksekgonul et al. (2026, `arXiv:2601.16175`, `600`-piece) | — | `0.380876` | — | `CITED` |
| Bicker (2026, Aster, `arXiv:2602.07040`, `8,192`-step) | — | `0.380874` | — | `CITED` |
| Kim–Pilanci (2026, `arXiv:2606.31182`) | `0.37912` | — | — | `CITED` |
| Liam Price (2026, GitHub `Leeham06972452/erdos-36-lower-bound`) | `0.38055470` | — | — | `CITED` |
| Atris Labs (2026, `114,688`-step, commit `1fa857a021dd`, `2026-10-13` UTC; `1b.html`) | — | `0.3808585504*` | — | `CITED` |
| Will Kirschenman (`willk30`, `teorth/optimizationproblems` PR `#420`, `2026-11-27`) | `0.38059129` *(Arb)* | — | — | `CITED` |
| Prior Deposit Version 1.0.0 (`10.5281/zenodo.24565495`, `413` 5D leaves) | `0.380600332185` | `0.380873604599` | `0.000273272414` | `COMPUTED` / `PROVED` |
| **This Deposit Version 2.0.0 (`17` 1D leaves + PWL600/Step1200)** | **`0.380623402716`** *(16-dec `0.3806234027168730`)* | **`0.380871622293`** *(16-dec `0.3808716222921195`)* | **`<= 0.000248219576`** *(self-contained)* | **`PROVED`** *(paper + Arb/exact-int + Lean core)* |

*Benchmark notes (`CITED`):*
- Compared to prior certified lower bounds, Version 2.0.0 improves the global lower bound by `+0.001618402716` over White (2022), `+0.000068702716` over Liam Price (2026), `+0.00003211` over Will Kirschenman (PR `#420`, `0.38059129` in 200-bit Arb / `0.38059112` in `mpmath.iv`, plus Lean 4.33.1 discrete `19/50 = 0.3800`), and `+0.000023070531` over Version 1.0.0 while compressing the entire certificate archive from `534 MiB` (`413` leaves) to `112.96 KiB` (`17` leaves, `~4,840x` smaller).
- Pairing our certified lower bound with Atris Labs (2026) `0.3808585504*` (exact rational `0.38085855031642856010...`, independently replayed by Carlos Toledo `[T2026b]`, `CITED`) leaves an `OPEN` gap of `~0.00023515`.
- On `teorth/optimizationproblems` (`constants/1b.html`), `[S2026]` (`sagaistrue`, Zenodo `10.5281/zenodo.23603555`, `CONJECTURED`/`CITED`) registers an unverified golden-ratio heuristic interval `[0.380422666213373, 0.380422678036171]` with zero witness construction and a preregistered `L-KILL` threshold `U_0 = 0.380422678036171`; our certified lower bound `0.3806234027168730` strictly exceeds `U_0` by `+0.00020072` (as do Price 2026, Kirschenman PR `#420`, and Version 1.0.0).

---

## 2. Self-Contained Continuum-to-Discrete Bridge (`PROVED`)

This section presents the complete, self-contained logical chain from an arbitrary Lebesgue measurable admissible function $f : [-1, 1] \to [0, 1]$ with $\int_{-1}^1 f = 1$ (with zero symmetry, continuity, or monotonicity assumptions) to our 17 dual matrices $M_\ell \succ 0$ and the $|h(f)| < 0.006$ localization corollary:

1. **Discrete-to-continuum equivalence (`CITED`):** By Swinnerton-Dyer's theorem as published in Haugland (1996) together with $L^1$ density of step functions (also restated in Haugland 2016 and White 2022), Erdős's discrete constant $\lim_{n \to \infty} M(n)/n$ equals the continuum infimum $c^* = \inf_{f \in \mathcal{F}} \Omega(f)$.
2. **Domain shift & reflection reduction (§2.1, `PROVED`):** Translating $[-1, 1] \to [0, 2]$ leaves $\Omega(f)$ invariant. Every $f \in \mathcal{F}$ has linear moment $h(f) \in [-1, 1]$, and reflection $\check{f}(x) = f(2 - x)$ preserves $\Omega$ while negating $h$, reducing $[-1, 1]$ to $[0, 1]$ (and $|h(f)| \ge 0.006$ to $[0.006, 1]$).
3. **Zero-error random-offset binning (§2.2, Lemma 2, `PROVED`):** Averaging over a uniform random grid offset $u \sim \mathrm{Unif}(0, 1)$ gives the exact Tonelli identity $\mathbb{E}_u[a(u)^T A_\mu b(u)] \le N_+ \Omega(f)$ for arbitrary measurable $f \in \mathcal{F}$.
4. **Exact $L^2([0, 2])$ Parseval–Bessel variance bound (§2.3, Lemma 3, `PROVED`):** Zero-sum cancellation $\sum_i z_i(u) = 0$ removes edge-bin distortion identically, giving $\mathbb{E}_u[\hat{h}(u)] = h(f)$ and $\mathbb{E}_u[z(u)^T (w_h w_h^T + \frac{4}{\pi^2 n^3} P_{\mathrm{wrap}}) z(u)] \le h(f)^2 + \frac{4}{\pi^2 n^2}$.
5. **Exact-`u` PSD lift & concave endpoint covering (§2.4, Theorem 4, `PROVED`):** For each leaf $\ell \in \{0, \dots, 16\}$ covering $[h_{\mathrm{lo}}, h_{\mathrm{hi}}]$, strict positive definiteness $M_\ell \succ 0$ implies $y(u)^T M_\ell y(u) \ge 0$ pointwise for $y(u) = (1, u - \frac{1}{2}, z(u))^T$; linearity of $\mathbb{E}_u$ (no independence between $u$ and $z(u)$ assumed) and concavity ($\alpha \ge 0$) yield $\Omega(f) \ge \min(B_\ell(h_{\mathrm{lo}}), B_\ell(h_{\mathrm{hi}}))$.
   - **Important (Zero Symmetry Assumed in the Proof):** Complement-reflection invariance $\tilde{f}(x) = 1 - f(2 - x)$ is **NEVER** assumed on $f$ in Theorem 4 or during verification! It was used strictly as an offline solver heuristic to accelerate finding Leaf 0's `223 x 223` dual matrix $M_0$. Both the proof and both verifier backends (`256-bit Arb` and `--exact-stdlib`) certify the **full unrestricted `223 x 223` matrix $M_0 \succ 0$**, which holds unconditionally for every arbitrary (including strongly asymmetric) measurable $f \in \mathcal{F}$.
6. **Global cover & localization (§3–§4, `PROVED`):** The 17 intervals partition $[0, 1]$ with zero gaps, giving $c^* \ge 0.3806234027168730$. Leaves `3..16` partition $[0.006, 1]$ with $\Omega(f) \ge 0.3808843178519172$; combining this outer lower bound with any valid upper bound strictly below `0.3808843178519172` (such as bundled `PWL600` $\le 0.380871622293$ or `Step1200` $\le 0.380871622313$) implies every admissible $f$ with $\Omega(f) \le 0.380871622293$ — in particular every global minimizer (if one exists) and eventually every minimizing sequence — satisfies $|h(f)| < 0.006$.

### 2.1 Domain Shift, Linear Moment Range, and Exact Symmetries

Let $\mathcal{F}$ denote the class of Lebesgue measurable functions $f : [0, 2] \to [0, 1]$ with $\int_0^2 f(x)\,dx = 1$, extended by $0$ outside $[0, 2]$, and set $g(x) = (1 - f(x))\mathbf{1}_{[0, 2]}(x)$ and $z(x) = 2 f(x) - 1 \in [-1, 1]$ on $[0, 2]$ (so $\int_0^2 z(x)\,dx = 0$). Translating $[-1, 1] \to [0, 2]$ leaves $M_f(t) = \int_{\mathbb{R}} f(x) g(x+t)\,dx$ and $\Omega(f) = \sup_{t \in [-2, 2]} M_f(t)$ unchanged. Define the linear moment
$$h(f) := -\int_0^2 (x - 1) z(x)\,dx = -2\int_0^2 (x - 1) f(x)\,dx.$$

**Proposition 1 (Range and Symmetries, `PROVED`).** For every $f \in \mathcal{F}$:
1. $h(f) \in [-1, 1]$, because
   $$1 - h(f) = 2\int_0^1 (1 - x)(1 - f(x))\,dx + 2\int_1^2 (x - 1) f(x)\,dx \ge 0, \qquad 1 + h(f) = 2\int_0^1 (1 - x) f(x)\,dx + 2\int_1^2 (x - 1)(1 - f(x))\,dx \ge 0.$$
2. **Reflection symmetry:** $\check{f}(x) := f(2 - x)$ belongs to $\mathcal{F}$, satisfies $M_{\check{f}}(t) = M_f(-t)$ for all $t \in \mathbb{R}$, hence $\Omega(\check{f}) = \Omega(f)$, and satisfies $h(\check{f}) = -h(f)$. Therefore certifying $\Omega(f) \ge L$ for all $f \in \mathcal{F}$ with $h(f) \in [0, 1]$ establishes $\Omega(f) \ge L$ for all $f \in \mathcal{F}$, and certifying $\Omega(f) \ge L_{\mathrm{out}}$ on $h(f) \in [0.006, 1]$ establishes $\Omega(f) \ge L_{\mathrm{out}}$ whenever $|h(f)| \ge 0.006$.
3. **Complement-reflection invariance:** $\tilde{f}(x) := 1 - f(2 - x)$ belongs to $\mathcal{F}$, satisfies $M_{\tilde{f}}(t) = M_f(t)$ identically for all $t \in \mathbb{R}$ (substituting $y = 2 - x - t$), and preserves $h(\tilde{f}) = h(f)$. *(Discrete `Int` counterparts are kernel-checked in `lean/Erdos36V2Certified.lean`, `theorem1`, `theorem2`, `theorem3`.)*

### 2.2 Exact Random-Offset Binning Lemma (Zero Discretization Error)

Fix an integer $n \ge 2$, $\Delta = 2/n$, and $m = n + 1$. For a uniform random offset $u \in (0, 1)$ and $i \in \mathbb{Z}$, define the shifted grid intervals $B_i(u) = [(i - u)\Delta, (i + 1 - u)\Delta]$. For every $u \in (0, 1)$, $B_i(u) \cap [0, 2] = \emptyset$ whenever $i < 0$ or $i > n$, while the $m = n + 1$ intervals $B_0(u) \cap [0, 2] = [0, (1-u)\Delta]$, $B_i(u) \subset [0, 2]$ ($1 \le i \le n - 1$), and $B_n(u) \cap [0, 2] = [2 - u\Delta, 2]$ are pairwise disjoint (since $n \ge 2$) and partition $[0, 2]$. Define the normalized bin vectors in $\mathbb{R}^m$:
$$a_i(u) = \frac{1}{\Delta}\int_{B_i(u)} f(x)\,dx, \qquad b_i(u) = \frac{1}{\Delta}\int_{B_i(u)} g(x)\,dx, \qquad c_i(u) = \frac{1}{\Delta}|B_i(u) \cap [0, 2]|, \qquad z_i(u) = 2 a_i(u) - c_i(u).$$
Pointwise for every $u \in (0, 1)$, $c(u) = (1-u, 1, \dots, 1, u)^T$, $a_i(u) + b_i(u) = c_i(u)$, $|z_i(u)| \le c_i(u)$, and $\sum_{i=0}^n z_i(u) = 0$.

**Lemma 2 (Random-Offset Binning Identity, `PROVED`).** For every $f \in \mathcal{F}$, every $n \ge 2$, and every lag $j \in \{-n, \dots, n\}$,
$$\mathbb{E}_u\left[\Delta \sum_{0 \le i,\, i+j \le n} a_i(u) b_{i+j}(u)\right] = \int_{-2}^2 \Lambda_j(t)\, M_f(t)\,dt, \qquad \Lambda_j(t) := \frac{1}{\Delta}\max\!\left(0,\, 1 - \frac{|t - j\Delta|}{\Delta}\right) \ge 0.$$
Consequently, for any real signed asymmetric weight vector $\mu = (\mu_{-n}, \dots, \mu_n) \in \mathbb{R}^{2n+1}$ with $(A_\mu)_{ik} = \Delta \mu_{k-i}$ ($0 \le i, k \le n$), writing $I_j := \int_{-2}^2 \Lambda_j(t)\,dt$ ($I_j = 1$ for $|j| \le n-1$, $I_{\pm n} = \frac{1}{2}$) and $N_+ := \sum_{j=-n}^n \max(\mu_j, 0)\, I_j$, we have
$$\mathbb{E}_u\bigl[a(u)^T A_\mu b(u)\bigr] \;\le\; N_+\, \Omega(f).$$

*Proof.* Since $f, g \ge 0$ vanish outside $[0, 2]$, Tonelli's theorem gives
$$\mathbb{E}_u\left[\Delta \sum_{i \in \mathbb{Z}} a_i(u) b_{i+j}(u)\right] = \frac{1}{\Delta}\int_0^2 \int_0^2 f(x) g(y)\,\mathbb{P}_u\!\bigl(\exists\, i \in \mathbb{Z}: x \in B_i(u),\; y \in B_{i+j}(u)\bigr)\,dx\,dy.$$
Because shifting $u \in (0, 1)$ shifts all grid boundaries uniformly by $\Delta$, the probability that $x$ and $y$ fall into bins separated by index $j$ depends solely on $t = y - x$ and equals $\max(0, 1 - |t - j\Delta|/\Delta)$. Changing variables $y = x + t$ yields $\int_{-2}^2 \Lambda_j(t) M_f(t)\,dt$. Since $\Lambda_j(t) \ge 0$ and $0 \le M_f(t) \le \Omega(f)$ everywhere on $[-2, 2]$, negative entries $\mu_j < 0$ contribute $\le 0$ and positive entries satisfy $\mu_j \int_{-2}^2 \Lambda_j M_f \le \mu_j I_j \Omega(f)$. Summing over $j = -n, \dots, n$ completes the proof. $\square$

### 2.3 Exact $L^2([0, 2])$ Bessel Variance Inequality

Define the unshifted bin-center linear weights $w_{h, i} := -\Delta\bigl((i + \frac{1}{2})\Delta - 1\bigr)$ ($0 \le i \le n$) and the random-offset moment estimator $\hat{h}(u) := w_h^T z(u)$.

**Lemma 3 (Exact Bessel Variance Bound, `PROVED`).** For every $f \in \mathcal{F}$ and every $n \ge 2$, let $P_{\mathrm{wrap}} := I_m + e_0 e_n^T + e_n e_0^T$ and $H_{\mathrm{hi}} := w_h w_h^T + \frac{4}{\pi^2 n^3} P_{\mathrm{wrap}}$. Then:
$$\mathbb{E}_u[\hat{h}(u)] = h(f) \qquad \text{and} \qquad \mathbb{E}_u\!\bigl[z(u)^T H_{\mathrm{hi}} z(u)\bigr] \;\le\; h(f)^2 + \frac{4}{\pi^2 n^2}.$$

*Proof.* Because $\sum_{i=0}^n z_i(u) = 0$ pointwise, subtracting the constant $u\Delta^2 \sum_{i=0}^n z_i(u) = 0$ replaces $(i + \frac{1}{2})\Delta$ by the actual bin midpoint $(i + \frac{1}{2} - u)\Delta$ on every bin $B_i(u)$ (including the clipped boundary bins $B_0(u)$ and $B_n(u)$, with zero edge distortion):
$$\hat{h}(u) - h(f) = \int_0^2 r(x, u)\, z(x)\,dx, \qquad r(x, u) := \Delta\!\left(\left\{\frac{x}{\Delta} + u\right\} - \frac{1}{2}\right).$$
Since $\int_0^1 r(x, u)\,du = 0$ for every $x$, Fubini's theorem gives $\mathbb{E}_u[\hat{h}(u)] = h(f)$. Expanding the $1$-periodic sawtooth $\{\theta\} - \frac{1}{2} = -\frac{1}{\pi}\sum_{k=1}^\infty \frac{\sin(2\pi k \theta)}{k}$ in $L^2([0, 1])$ at $\theta = \frac{nx}{2} + u$ and applying Parseval's identity in $u \in [0, 1]$ yields
$$\operatorname{Var}_u(\hat{h}(u)) = \frac{2}{\pi^2 n^2} \sum_{k=1}^\infty \frac{\langle z, \psi_{k,c}\rangle^2 + \langle z, \psi_{k,s}\rangle^2}{k^2} \;\le\; \frac{2}{\pi^2 n^2} \sum_{k=1}^\infty \bigl(\langle z, \psi_{k,c}\rangle^2 + \langle z, \psi_{k,s}\rangle^2\bigr),$$
where $\psi_{k,c}(x) = \cos(k n \pi x)$ and $\psi_{k,s}(x) = \sin(k n \pi x)$ are orthonormal in $L^2([0, 2])$. For any fixed $u \in (0, 1)$ and $n \ge 2$, define the $n$ wrapped bin indicators $\phi_0^{(u)} = \Delta^{-1/2}\mathbf{1}_{(B_0(u)\cup B_n(u))\cap[0,2]}$ and $\phi_i^{(u)} = \Delta^{-1/2}\mathbf{1}_{B_i(u)}$ ($1 \le i \le n-1$). These $n$ functions are orthonormal in $L^2([0, 2])$, satisfy $\sum_{i=0}^{n-1} \langle z, \phi_i^{(u)}\rangle^2 = \Delta\bigl((z_0(u)+z_n(u))^2 + \sum_{i=1}^{n-1} z_i(u)^2\bigr) = \Delta\, z(u)^T P_{\mathrm{wrap}} z(u)$, and are strictly orthogonal to every $\psi_{k,c}, \psi_{k,s}$ (which have period $\Delta/k$ and integrate to $0$ over both each interior bin $B_i(u)$ and the wrapped boundary bin of total length $\Delta$). By Bessel's inequality in $L^2([0, 2])$ and $\|z\|_{L^2([0,2])}^2 \le 2$,
$$\Delta\, z(u)^T P_{\mathrm{wrap}} z(u) + \sum_{k=1}^\infty \bigl(\langle z, \psi_{k,c}\rangle^2 + \langle z, \psi_{k,s}\rangle^2\bigr) \;\le\; \|z\|_{L^2([0,2])}^2 \;\le\; 2.$$
Multiplying by $\frac{2}{\pi^2 n^2}$, taking $\mathbb{E}_u$, substituting $\frac{2}{\pi^2 n^2}\Delta = \frac{4}{\pi^2 n^3}$, and adding $h(f)^2$ completes the proof. $\square$

### 2.4 Exact-`u` `(n+3) x (n+3)` PSD Lift and Concave 2-Endpoint Covering

Decompose $A_\mu = W_\mu + K_\mu$ into its symmetric part $W_\mu = \frac{1}{2}(A_\mu + A_\mu^T)$ and skew-symmetric part $K_\mu = \frac{1}{2}(A_\mu - A_\mu^T)$. Substituting $a(u) = \frac{1}{2}(c(u) + z(u))$ and $b(u) = \frac{1}{2}(c(u) - z(u))$ gives the exact pointwise identity (discrete `Int` counterpart kernel-checked in `theorem4`):
$$4 a(u)^T A_\mu b(u) = c(u)^T W_\mu c(u) - z(u)^T W_\mu z(u) + 2 z(u)^T K_\mu c(u).$$
Write $\delta(u) := u - \frac{1}{2} \in [-\frac{1}{2}, \frac{1}{2}]$, $\bar{c} := (\frac{1}{2}, 1, \dots, 1, \frac{1}{2})^T$, and $e_\delta := (-1, 0, \dots, 0, +1)^T$, so $c(u) = \bar{c} + \delta(u) e_\delta$ pointwise. Given dual parameters $\mu \in \mathbb{R}^{2n+1}$ (with $N_+ > 0$), $\lambda \in \mathbb{R}_{\ge 0}^m$, $\nu \in \mathbb{R}^m$, $\alpha \ge 0$, $\beta, \gamma_0, \gamma_1, \gamma_2, s_0, s_1 \in \mathbb{R}$, form the constant symmetric `(n+3) x (n+3)` matrix
$$M := \begin{pmatrix} \gamma_0 & \frac{1}{2}\gamma_1 & \frac{1}{2} r_0^T \\ \frac{1}{2}\gamma_1 & \gamma_2 & v_{\mathrm{eff}}^T \\ \frac{1}{2} r_0 & v_{\mathrm{eff}} & S \end{pmatrix},$$
where $r_0 = 2 K_\mu \bar{c} - \beta w_h + s_0 \mathbf{1}$, $v_{\mathrm{eff}} = K_\mu e_\delta + s_1 \mathbf{1}$, and $S = \operatorname{Diag}(\lambda) + \frac{1}{2}(\nu \mathbf{1}^T + \mathbf{1}\nu^T) + \alpha H_{\mathrm{hi}} - W_\mu$.

**Theorem 4 (Exact-`u` Dual Lower Bound & Concave Covering, `PROVED`).** If $M \succ 0$, $\alpha \ge 0$, $\lambda \ge 0$, and $N_+ > 0$, then for every $f \in \mathcal{F}$ with $h(f) \in [h_{\mathrm{lo}}, h_{\mathrm{hi}}] \subseteq [0, 1]$,
$$\Omega(f) \;\ge\; B(h(f)) \;\ge\; \min\!\bigl(B(h_{\mathrm{lo}}),\, B(h_{\mathrm{hi}})\bigr),$$
where
$$B(h) := \frac{\operatorname{tr}(W_\mu C_{\mathrm{avg}}) - \gamma_0 - \frac{1}{12}\gamma_2 - \sum_{i=0}^n \lambda_i (C_{\mathrm{avg}})_{ii} - \alpha \frac{4}{\pi^2 n^2} - \alpha h^2 + \beta h}{4 N_+}, \qquad C_{\mathrm{avg}} := \bar{c}\bar{c}^T + \frac{1}{12} e_\delta e_\delta^T.$$

*Proof.* Set $y(u) := (1, \delta(u), z(u))^T \in \mathbb{R}^{n+3}$. Expanding $y(u)^T M y(u) \ge 0$ pointwise and noting that $\mathbf{1}^T z(u) = 0$ annihilates $s_0, s_1, \nu$ identically (`theorem4`) gives
$$4 a(u)^T A_\mu b(u) \;\ge\; c(u)^T W_\mu c(u) - \gamma_0 - \gamma_1 \delta(u) - \gamma_2 \delta(u)^2 + \beta w_h^T z(u) - \sum_{i=0}^n \lambda_i z_i(u)^2 - \alpha z(u)^T H_{\mathrm{hi}} z(u)$$
pointwise for every $u \in (0, 1)$. Taking $\mathbb{E}_u$ by linearity of expectation (requiring zero independence between $u$ and $z(u)$), using $\mathbb{E}[\delta] = 0$, $\mathbb{E}[\delta^2] = \frac{1}{12}$, $\mathbb{E}[c(u)c(u)^T] = C_{\mathrm{avg}}$, $\lambda_i \ge 0$ with $z_i(u)^2 \le c_i(u)^2$ pointwise, Lemma 2, and Lemma 3 yields $4 N_+ \Omega(f) \ge 4 N_+ B(h(f))$. Finally, since $\alpha \ge 0$ and $N_+ > 0$, $B''(h) = -\frac{\alpha}{2 N_+} \le 0$ so $B$ is concave on $[h_{\mathrm{lo}}, h_{\mathrm{hi}}]$ and attains its minimum at an endpoint (discrete `Int` counterpart in `theorem5`). $\square$

*Offline Solver Acceleration Only (Zero Symmetry Assumed in the Proof):* When searching offline for Leaf 0's dual parameters ($n = 220$), imposing the dual-space constraint $\gamma_1 = 0, s_0 = 0, J\lambda = \lambda, J\nu = \nu$ (where $(Jv)_i = v_{n-i}$) commutes $M$ with $U = \operatorname{diag}(+1, -1, -J)$ and splits the SDP into two half-size blocks for `~10x` faster solving. Neither Theorem 4 nor `scripts/verify_bundle.py` invokes this symmetry: verification reconstructs and proves strict positive definiteness of the **full unrestricted `223 x 223` matrix $M_0 \succ 0$**, which remains unconditionally valid for every arbitrary (possibly asymmetric) measurable $f \in \mathcal{F}$.

---

## 3. Dual 256-Bit Arb & Pure-Stdlib Exact-Integer Certification (`PROVED`)

`scripts/verify_bundle.py` supports two independent rigorous proof backends, both placing **zero trust** in the solver or floating-point hints:

1. **Default 256-bit Arb Backend (`python-flint` + `numpy`):** Computes an untrusted float64 congruence preconditioner $R_f$ (`np.all(np.isfinite(R_f))`), embeds $R_f$ as an exact zero-radius 256-bit Arb matrix $R_a$, forms $B_a = R_a M_a R_a^T$ in `flint.arb_mat`, and certifies $B_a \succ 0$ on **every leaf** by **two independent zero-shift methods**:
   - **Gershgorin Circle Theorem (zero Cholesky code):** verifies $B_{ii} - \sum_{j \ne i} |B_{ij}| > 0$ strictly in 256-bit Arb for every row $i$.
   - **Zero-Shift 256-bit Arb Cholesky:** verifies every pivot $s_i > 0$ strictly in 256-bit Arb with zero diagonal shift.
   Because $B = R M R^T \succ 0$ forces $\ker(R^T) = \{0\}$ and $v^T M v = (R^{-T} v)^T B (R^{-T} v) > 0$ for all $v \ne 0$, soundness is independent of $R_f$.
2. **Zero-Dependency Pure-Stdlib Exact-Integer Backend (`--exact-stdlib`, Python 3 stdlib only):** Self-certifies 50-digit rational bounds $\pi_{\mathrm{lo}} < \pi < \pi_{\mathrm{hi}}$ via Machin's alternating series, constructs the exact scaled integer matrix $M_{\mathrm{int}} = S \cdot M(b_{\mathrm{lo}})$ with $b_{\mathrm{lo}} \le \frac{4}{\pi_{\mathrm{hi}}^2 n^3}$ (Loewner-conservative since $\alpha \ge 0, P_{\mathrm{wrap}} \succeq 0$), and proves $M \succ 0$ in **100% exact Python integer arithmetic** via $E = Q^2 M_{\mathrm{int}} - S (B B^T)$ satisfying strict Gershgorin diagonal dominance $E_{ii} > \sum_{j \ne i} |E_{ij}|$ for every row $i$ (with exact `Fraction` $LDL^T$ fallback). Evaluates $B(h)$ in exact `Fraction` using $\pi_{\mathrm{lo}} < \pi$, reproducing all `17/17` strict 16-decimal floors identically to 256-bit Arb.

Every displayed lower bound AND every diagnostic Gershgorin margin / Cholesky pivot below is strictly truncated downward (`arb_floor_decimal_str`, verified in code `<=` the exact 256-bit Arb lower bound; diagnostic 7-dec digits reflect float64 BLAS `eigh` preconditioning on our reference platform while soundness only requires every margin and pivot `> 0`):

| Leaf | `n` | Interval $[h_{\mathrm{lo}}, h_{\mathrm{hi}}]$ | Min Gershgorin Margin (7-dec floor) | Min Cholesky Pivot (7-dec floor) | Strict 12-Dec Floor at $h_{\mathrm{lo}}$ | Strict 12-Dec Floor at $h_{\mathrm{hi}}$ | Certified Strict 12-Dec Floor | Certified Strict 16-Dec Floor |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| `0` | `220` | `[0.000, 0.0015]` | `>= 0.9999999` | `>= 0.9999999` | **`0.380623402716`** | `0.380623426155` | **`0.380623402716`** *(global limiter)* | **`0.3806234027168730`** |
| `1` | `140` | `[0.0015, 0.003]` | `>= 0.9999999` | `>= 0.9999999` | `0.380638040944` | `0.380678092895` | `0.380638040944` | `0.3806380409441842` |
| `2` | `140` | `[0.003, 0.006]` | `>= 0.9999984` | `>= 0.9999985` | `0.380686520043` | `0.380831885894` | `0.380686520043` | `0.3806865200438288` |
| `3` | `100` | `[0.006, 0.010]` | `>= 0.9999999` | `>= 0.9999999` | **`0.380884317851`** | `0.381208349472` | **`0.380884317851`** *(outer limiter)* | **`0.3808843178519172`** |
| `4` | `80` | `[0.010, 0.016]` | `>= 0.9999999` | `>= 0.9999999` | `0.381261620111` | `0.381921401412` | `0.381261620111` | `0.3812616201119449` |
| `5` | `60` | `[0.016, 0.026]` | `>= 0.9999999` | `>= 0.9999999` | `0.382011425304` | `0.383422821685` | `0.382011425304` | `0.3820114253040496` |
| `6` | `40` | `[0.026, 0.042]` | `>= 0.9999999` | `>= 0.9999999` | `0.383527678485` | `0.386165814440` | `0.383527678485` | `0.3835276784855725` |
| `7` | `40` | `[0.042, 0.065]` | `>= 0.9999999` | `>= 0.9999999` | `0.386442930865` | `0.390857909196` | `0.386442930865` | `0.3864429308654852` |
| `8` | `40` | `[0.065, 0.095]` | `>= 0.9999999` | `>= 0.9999999` | `0.391129425424` | `0.397275194856` | `0.391129425424` | `0.3911294254249139` |
| `9` | `40` | `[0.095, 0.140]` | `>= 0.9999998` | `>= 0.9999998` | `0.397510305161` | `0.406854414114` | `0.397510305161` | `0.3975103051617149` |
| `10` | `40` | `[0.140, 0.200]` | `>= 0.9999999` | `>= 0.9999999` | `0.407016884965` | `0.418960679100` | `0.407016884965` | `0.4070168849652399` |
| `11` | `40` | `[0.200, 0.280]` | `>= 0.9999998` | `>= 0.9999999` | `0.419125135944` | `0.433976560823` | `0.419125135944` | `0.4191251359444398` |
| `12` | `40` | `[0.280, 0.380]` | `>= 0.9999999` | `>= 0.9999999` | `0.434300768316` | `0.451325836501` | `0.434300768316` | `0.4343007683165332` |
| `13` | `40` | `[0.380, 0.500]` | `>= 0.9999999` | `>= 0.9999999` | `0.452195416301` | `0.472087336100` | `0.452195416301` | `0.4521954163011293` |
| `14` | `40` | `[0.500, 0.650]` | `>= 0.9999999` | `>= 0.9999999` | `0.475280211964` | `0.502949224691` | `0.475280211964` | `0.4752802119647762` |
| `15` | `40` | `[0.650, 0.820]` | `>= 0.9999998` | `>= 0.9999999` | `0.513461068995` | `0.528186710581` | `0.513461068995` | `0.5134610689958892` |
| `16` | `40` | `[0.820, 1.000]` | `>= 0.9999997` | `>= 0.9999998` | `0.580895829399` | `0.580895836949` | `0.580895829399` | `0.5808958293995244` |
| **Global** | **`17` leaves** | **`[0.000, 1.000]`** | **All `>= 0.9999984`** | **All `>= 0.9999985`** | — | — | **`c* >= 0.380623402716`** | **`0.3806234027168730`** |

---

## 4. Self-Contained Upper Witnesses & Minimizer Localization (`PROVED`)

Both bundled upper witnesses were produced independently by asymmetric sequential linear programming and discontinuous degree-1 piecewise-linear refinement starting from our Version 1.0.0 `600`-step witness (`0.380873604599`), distinct from TTT-Discover's `600`-piece step construction (`0.380876`, `CITED`):

1. **Piecewise-Linear Cubic Witness (`data/upper_pwl_dg1_n600.json`, `8,934` bytes):**
   On $N = 600$ uniform intervals of width $2/N$ on $[0, 2]$, $f$ is affine on each interval with exact integer endpoints $p_{L,i}/D, p_{R,i}/D \in [0, 1]$ ($D = 10^8$, $\sum_i (p_{L,i} + p_{R,i}) = N D$). Consequently $M_f(t)$ is an exact piecewise cubic polynomial on each of the $2N = 1{,}200$ shift intervals $[2(k-N)/N, 2(k+1-N)/N]$ with exact integer coefficients $q_0, q_1, q_2, q_3$ divided by $3 N D^2$. `scripts/verify_bundle.py` computes all four signed integer cross-correlations via carry-free Kronecker packing, verifies exact continuity across all $2N - 1$ knots, boundary vanishing $M_f(\pm 2) = 0$, the exact Fubini integral identity $\int_{-2}^2 M_f(t)\,dt = 1$ (`integral_check == 18 N^2 D^2`), isolates all interior derivative roots $q_1 + 2 q_2 \theta + 3 q_3 \theta^2 = 0$ (`202` interior peaks) in 256-bit Arb (or exact closed-form `isqrt` rational enclosures in `--exact-stdlib`), and actively verifies that the stored outward IEEE-754 upper bound (`ub_arb_hi = 0.38087162229211946`) is strictly $\ge$ the certified supremum:
   $$c^* \;\le\; \Omega(f_{\mathrm{PWL600}}) \;\le\; \mathbf{0.380871622293} \qquad (\text{strict 16-dec ceiling } \mathbf{0.3808716222921195},\; h(f_{\mathrm{PWL600}}) \approx -0.0003942).$$
2. **Piecewise-Constant Step Witness (`data/upper_step_n1200.json`, `8,795` bytes):**
   On $N = 1{,}200$ uniform bins ($D = 10^8$, $\sum p_i = N D / 2$), $M_f(t)$ is piecewise linear between grid shifts $t_k = 2k/N$ (discrete `Int` counterpart in `theorem8`), so $\Omega(f) = \max_{|k| \le N} M_f(2k/N)$. Carry-free Kronecker exact integer convolution (with Fubini mass check and direct $O(N)$ argmax check at $k = 315$) certifies
   $$c^* \;\le\; \Omega(f_{\mathrm{Step1200}}) = \frac{142826858367008447}{375000000000000000} \;\le\; \mathbf{0.380871622313} \qquad (\text{strict 16-dec ceiling } \mathbf{0.3808716223120226},\; h(f_{\mathrm{Step1200}}) \approx -0.0003942).$$
3. **Self-Contained Minimizer Localization Corollary (`PROVED`):**
   Leaves `3..16` alone establish that $\Omega(f) \ge 0.3808843178519172$ whenever $|h(f)| \ge 0.006$, hence any admissible $f \in \mathcal{F}$ with $\Omega(f) < 0.3808843178519172$ satisfies $|h(f)| < 0.006$. Combining this threshold with any valid upper bound strictly below `0.3808843178519172` — such as our self-contained `PWL600` ($\le 0.3808716222921195$, separation `>= 0.000012695559`) or `Step1200` ($\le 0.3808716223120226$) — proves without external dependencies that **every global minimizer (if one exists) and eventually every minimizing sequence satisfies $|h(f)| < 0.006$**.

---

## 5. Formal-to-Informal Bridge & Non-Goals

| Component / Claim | Verification Layer | Status & Scope |
|---|---|---|
| Discrete-to-continuum equivalence $\lim M(n)/n = c^*$ | Swinnerton-Dyer's theorem in Haugland (1996) + $L^1$ density; Haugland (2016), White (2022) | **`CITED`** — standard equivalence in the literature. |
| Domain shift, Tonelli random-offset binning lemma (Lemma 2), $L^2([0,2])$ Bessel variance bound (Lemma 3), exact-`u` expectation lift (Theorem 4), piecewise-cubic / piecewise-linear upper reductions | Self-contained mathematical proof in `MANUSCRIPT.md` §§2, 4 | **`PROVED` (paper)** — additionally spot-checked on asymmetric continuum stress tests (`0` violations) conducted outside this archive; continuum integrals are not formalized inside Lean 4. |
| Discrete `Int` algebraic/symmetry/concavity/tiling theorems (Part A: `theorem1`–`theorem8`, where `theorem7` is the integer contrapositive localization step) + frozen rational cover & outward-rounded integer bracket arithmetic (Part B: `theorem9`–`theorem10`, `axioms = []`) | Standalone zero-Mathlib Lean 4.34.1 (`lean/Erdos36V2Certified.lean`, `11/11` targets, `180` constants, `trustLevel = 0`, `0 Classical.choice`, exact axiom equality, all `11/11` target `(levelParams, Expr)` types AND all `41/41` local non-theorem helper definitions SHA-256 pinned in `scripts/verify_bundle.py`, `4/4` planted controls genuinely refuted by `decide`) | **`PROVED` (paper + 256-bit Arb / exact-stdlib) + Lean-checked integer/rational algebraic core** — Part A is over discrete `Int` and Part B checks frozen outward-rounded integer constants (not linked inside Lean to the floating-point JSON dual matrices). |
| `17/17` full unrestricted `(n+3) x (n+3)` dual matrices $M_\ell \succ 0$, exact `Fraction` cover, concave endpoints & interior checks, `PWL600` cubic upper bound (with active `ub_arb_hi` check), `Step1200` exact Kronecker upper bound, and self-contained `|h| < 0.006` separation | Standalone zero-`assert` offline verifier `scripts/verify_bundle.py` (`python -O -I`, TWO independent backends: default 256-bit Arb dual Gershgorin+Cholesky AND zero-dependency `--exact-stdlib` pure-Python exact integer/Fraction; `18/18` built-in planted controls rejected) | **`PROVED` (256-bit Arb & exact-integer machine-verified)** — zero trust in solver or float hints. |
| Pure 1D box+Bessel SDP saturation near `~0.380623`–`0.380640` vs Atris Labs `0.3808585504*` (`CITED`) | Single-point `h = 0` & discrete `u = 0` relaxation scaling diagnostics (outside archive) | **`COMPUTED` / `OPEN`** — closing the remaining `~2.35e-4` structural gap requires stronger valid inequalities beyond pure 1D box+Bessel SDP; exact value of $c^*$ remains **`OPEN`**. |

---

## 6. Offline Verification & Integrity Anchor

**Root Integrity Anchor:** The **published release zip's cryptographic SHA-256 digest** (recorded in Zenodo metadata and `SHA256SUMS-RELEASE.txt`) is the root integrity anchor against archive substitution. Inside the unpacked archive, `SHA256SUMS.txt` and Stage 3 parity checks guard against accidental bundle drift, single-file corruption, and outward-rounding discrepancies.

Run from inside the unzipped `gcy-p41-erdos36-v2-rc2/` directory (writes zero files into the bundle folder by default; pass `--report <path>` for opt-in JSON output; prints exact per-stage timings):

```bash
# Zero-dependency pure Python 3 stdlib exact-integer verification (no pip packages, no Lean; ~3-4 s):
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Python + 256-bit Arb dual PSD (Gershgorin + zero-shift Cholesky) + 18 controls (~10 s):
python -O -I scripts/verify_bundle.py --skip-lean

# Full verification (SHA-256 + 256-bit Arb dual PSD + PWL600/Step1200 + parity + 18 controls + Lean 4.34.1; ~20-35 s):
python -O -I scripts/verify_bundle.py
```

---

## References (Standing on the Shoulders of Giants, `CITED`)

- P. Erdős (1955), *Some remarks on number theory*, Riveon Lematematika 9, 45–48.
- L. Moser (1959), *On the minimal overlap problem of Erdős*, Acta Arithmetica 5, 117–119.
- J. K. Haugland (1996), *Advances in the minimum overlap problem*, J. Number Theory 58(1), 71–78 (contains Swinnerton-Dyer's theorem equating $\lim_{n\to\infty} M(n)/n$ with the step-function infimum).
- K. M. Anstreicher (2009), *Semidefinite programming versus the reformulation-linearization technique for nonconvex quadratically constrained quadratic programming*, J. Global Optim. 43, 471–484.
- J. K. Haugland (2016), *The minimum overlap problem revisited*, `arXiv:1609.08000` (`https://arxiv.org/abs/1609.08000`).
- E. P. White (2022), *Erdős' minimum overlap problem*, `arXiv:2201.05704` (`https://arxiv.org/abs/2201.05704`).
- B. Georgiev, J. Gómez-Serrano, T. Tao, and A. Z. Wagner (2025), *Mathematical exploration and discovery at scale*, `arXiv:2511.02864` (`https://arxiv.org/abs/2511.02864`).
- M. Yuksekgonul, D. Koceja, X. Li, F. Bianchi, J. McCaleb, X. Wang, J. Kautz, Y. Choi, J. Zou, C. Guestrin, and Y. Sun (2026), *Learning to Discover at Test Time*, `arXiv:2601.16175` (`https://arxiv.org/abs/2601.16175`).
- E. Bicker (2026), *Aster: Autonomous Scientific Discovery over 20x Faster Than Existing Methods*, `arXiv:2602.07040` (`https://arxiv.org/abs/2602.07040`).
- S. Kim and M. Pilanci (2026), *AI-Assisted Discovery of Convex Relaxations via Dual Agents*, `arXiv:2606.31182` (`https://arxiv.org/abs/2606.31182`).
- Liam Price (2026), continuum lower bound `0.38055470` for Erdős Problem `#36`, `https://github.com/Leeham06972452/erdos-36-lower-bound`.
- Atris Labs (2026), *Record constructions for open math constants, with exact scorers* (`114,688`-step upper bound `0.3808585504*`, exact `0.38085855031642856010...`, commit `1fa857a021dd`, `2026-10-13T23:29:49Z` UTC), `https://github.com/atrislabs/records/tree/1fa857a021ddbb4064708daf336758b866f75cb4`, recorded on `https://teorth.github.io/optimizationproblems/constants/1b.html`; independently replayed by Carlos Toledo (2026), `https://github.com/carlostoledo1891/cert-machine/tree/5de570c069758dcd6bccc9941442e05e315212a9`.
- `sagaistrue` (2026), *Galois Pairing–Trace Correspondence for Two Erdős-Type Extremal Constants (`C1a`/`C1b`), with Symmetric Verdict-Line Preregistration Card* (`[S2026]`, unverified heuristic interval `[0.380422666213373, 0.380422678036171]`, zero witness), Zenodo `https://doi.org/10.5281/zenodo.23603555`.
- Will Kirschenman (`willk30`, `2026-11-27`), `teorth/optimizationproblems` PR `#420` (`https://github.com/teorth/optimizationproblems/pull/420`), 92-box Fourier-dual lower bound `0.38059129` (200-bit Arb; `0.38059112` `mpmath.iv`) and Lean 4.33.1 discrete `19/50 = 0.3800`, `https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1b-lower`.
- Sonny (2026), *Certified Bounds for Erdős' Minimum Overlap Problem (`#36`): `0.380600332185 <= c <= 0.380873604599`* (Version 1.0.0), Zenodo `10.5281/zenodo.24565495` (Concept DOI `10.5281/zenodo.24565494`).
