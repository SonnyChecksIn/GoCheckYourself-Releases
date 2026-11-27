# Complete Primal-Dual Conic Relaxation & Verification Specification for Erdős Problem `#36`

- **Author:** Sonny
- **Date (UTC):** `2026-11-26`
- **Bundle:** `gcy-p41-erdos36-minimum-overlap-v1`
- **Purpose:** Self-contained mathematical derivation of the exact conic relaxation certified by all `413` dual certificates (`gcy-p41-erdos36-all-413-leaf-certs-v1.tar`) and checked by `scripts/verify_erdos36_certificates.py`, together with the step-function continuum reduction for the upper bound. Every displayed continuous identity and inequality below holds for every admissible measurable function $f : [-1, 1] \to [0, 1]$ with $\int_{-1}^1 f(x)\,dx = 1$.

---

## 1. Continuous Problem & Klein-4 Symmetry Reduction

Let $f : [-1, 1] \to [0, 1]$ be measurable with $\int_{-1}^1 f(x)\,dx = 1$, and define $g(x) = 1 - f(x)$ on $[-1, 1]$ (extending both $f$ and $g$ by $0$ outside $[-1, 1]$). Then $0 \le g(x) \le 1$ and $\int_{-1}^1 g(x)\,dx = 1$.

Define the overlap functional for $t \in [-2, 2]$:
$$M_f(t) = \int_{\mathbb{R}} f(x)\,g(x + t)\,dx = \int_{\max(-1,-1-t)}^{\min(1,1-t)} f(x)\bigl(1 - f(x + t)\bigr)\,dx,$$
and set $\Omega = \sup_{t \in [-2, 2]} M_f(t)$. Erdős's minimum overlap constant is $c = \inf_f \Omega$. Note $M_f(t) \ge 0$, $M_f(t) = 0$ for $|t| \ge 2$, and by Fubini's theorem:
$$\int_{-2}^2 M_f(t)\,dt = \left(\int_{-1}^1 f(x)\,dx\right)\left(\int_{-1}^1 g(y)\,dy\right) = 1.$$

### Global Parameter Coordinates $(h, p, q)$
For any admissible $f$, define the three real coordinates:
$$h := \int_{-2}^2 t\,M_f(t)\,dt, \qquad p := c_1 = \int_{-1}^1 f(x)\cos(\pi x)\,dx, \qquad q := d_1 = \int_{-1}^1 f(x)\sin(\pi x)\,dx.$$

Evaluating $h$ via Fubini's theorem (using $y = x + t$, $g = 1 - f$, $\int_{-1}^1 y\,dy = 0$):
$$h = \iint_{[-1,1]^2} (y - x)\,f(x)\,g(y)\,dx\,dy = \int_{-1}^1 y\,g(y)\,dy - \int_{-1}^1 x\,f(x)\,dx = -2\int_{-1}^1 x\,f(x)\,dx.$$
Since $f \ge 0$, $\int_{-1}^1 f = 1$, and $|x| \le 1$, we have $h \in [-2, 2]$ (indeed $|h| \le 1$), and since $0 \le f \le 1$ on $[-1, 1]$, we have $|c_k|, |d_k| \le \int_{-1}^1 \max(0, \cos(k\pi x))\,dx = \frac{2}{\pi} < 1$ for every $k \ge 1$.

### Symmetry Reduction to $[0, 2] \times [0, 1] \times [-1, 1]$
The Klein-4 orbit $\{f(x),\, f(-x),\, 1 - f(x),\, 1 - f(-x)\}$ preserves admissibility ($0 \le \tilde{f} \le 1$, $\int_{-1}^1 \tilde{f} = 1$) and preserves $\Omega = \sup_{t \in [-2,2]} M_f(t)$:
- $f_1(x) = f(-x)$: $M_{f_1}(t) = M_f(-t)$, so $(h, p, q) \mapsto (-h, p, -q)$;
- $f_2(x) = 1 - f(x)$: $M_{f_2}(t) = M_f(-t)$, so $(h, p, q) \mapsto (-h, -p, -q)$;
- $f_3(x) = 1 - f(-x)$: $M_{f_3}(t) = M_f(t)$, so $(h, p, q) \mapsto (h, -p, q)$.

Hence every admissible $f$ has an orbit representative with $(h, p, q) \in [0, 2] \times [0, 1] \times [-1, 1]$ and the same $\Omega$ (the integer sign-flip witness for this orbit is kernel-checked in `lean/Erdos36Paper41Foundations.lean`, `theorem5_fourier_cones_and_symmetry_reduction`). Partitioning $[0, 2] \times [0, 1] \times [-1, 1]$ into `331` gap-free 3D boxes (and partitioning $\mathbb{R}^2$ for $(c_8, d_8)$ on the `9` limiting boxes) guarantees that every admissible $f$ falls into at least one of the `413` certified leaves.

---

## 2. Primal Variables of a Leaf Relaxation

Fix integer resolution parameters $(N, T, R)$ with $N$ even, $1 \le R \le T$, $2R - 1 < 2T$, and optional cut orders $(K_{\mathrm{even}}, M_{\mathrm{odd}})$ (for enhanced leaves, $K_{\mathrm{even}} = M_{\mathrm{odd}} = 60$). Set the cell width $L = 2/N$ and partition $[0, 2]$ into $N$ cells $I_j = [(j-1)L,\, jL]$ ($j = 1, \dots, N$).

Every admissible $f$ maps deterministically to the following finite-dimensional primal vector:

| Symbol | Definition from $f$ | Index Range |
|---|---|---|
| $\Omega$ | $\sup_{t \in [-2,2]} M_f(t)$ | scalar ($\in [0, 1]$) |
| $w_j$ | $\frac{1}{L}\int_{(j-1)L}^{jL} M_f(t)\,dt$ | $j = 1, \dots, N$ |
| $v_j$ | $\frac{1}{L}\int_{(j-1)L}^{jL} M_f(-t)\,dt$ | $j = 1, \dots, N$ |
| $c_k,\, d_k$ | $\int_{-1}^1 f(x)\cos(k\pi x)\,dx,\; \int_{-1}^1 f(x)\sin(k\pi x)\,dx$ | $k = 1, \dots, T$ |
| $a_m,\, b_m$ | $\frac{1}{2}\int_{-1}^1 f(x)\cos\!\left(\frac{(2m+1)\pi x}{2}\right)dx,\; \frac{1}{2}\int_{-1}^1 f(x)\sin\!\left(\frac{(2m+1)\pi x}{2}\right)dx$ | $m = 0, \dots, R-1$ |
| $a_m^*$ | $a_m - \gamma_m$, where $\gamma_m = \frac{(-1)^m}{(2m+1)\pi}$ | $m = 0, \dots, R-1$ |
| $\varepsilon_m,\, \delta_m$ | Normalized $T$-tail remainders in §3.4 below ($|\varepsilon_m|, |\delta_m| \le 1$) | $m = 0, \dots, R-1$ |

---

## 3. Sound Primal Constraint Families (All Derived from $f \in [0, 1], \int_{-1}^1 f = 1$)

### 3.1 Mass, Nonnegativity, and Objective Bounds
Since $0 \le M_f(t) \le \Omega \le 1$ on $[-2, 2]$ and $\int_{-2}^2 M_f(t)\,dt = 1$:
$$0 \le w_j \le \Omega, \qquad 0 \le v_j \le \Omega \quad (j = 1, \dots, N), \qquad L\sum_{j=1}^N (w_j + v_j) = 1.$$

### 3.2 Mean (Order-1) and Second Moment Inequalities (Exact Derivation of $\frac{2}{3} + \frac{h^2}{2}$)
By Fubini's theorem, $\int_{-1}^1 f = \int_{-1}^1 g = 1$, $f + g = 1$, and $\int_{-1}^1 y g(y)\,dy = -\int_{-1}^1 x f(x)\,dx = \frac{h}{2}$:
$$\begin{aligned}
\int_{-2}^2 t^2 M_f(t)\,dt
&= \iint_{[-1,1]^2} (y - x)^2 f(x)\,g(y)\,dx\,dy \\
&= \int_{-1}^1 y^2 g(y)\,dy + \int_{-1}^1 x^2 f(x)\,dx - 2\left(\int_{-1}^1 x f(x)\,dx\right)\left(\int_{-1}^1 y g(y)\,dy\right) \\
&= \int_{-1}^1 x^2\bigl(f(x) + g(x)\bigr)\,dx - 2\left(-\frac{h}{2}\right)\left(+\frac{h}{2}\right)
= \frac{2}{3} + \frac{h^2}{2}.
\end{aligned}$$
On cell $I_j = [(j-1)L, jL]$, $M_f \ge 0$ and $(j-1)L \le t \le jL$ imply:
1. **Mean (order-1) moment:**
   $$h = \int_0^2 t M_f(t)\,dt - \int_0^2 t M_f(-t)\,dt \le L^2 \sum_{j=1}^N \bigl(j w_j - (j-1) v_j\bigr).$$
2. **Second moment:**
   $$L^3 \sum_{j=1}^N (j-1)^2 (w_j + v_j) \le \int_{-2}^2 t^2 M_f(t)\,dt = \frac{2}{3} + \frac{h^2}{2}.$$

### 3.3 Even-Harmonic Box Bounds and Parseval Second-Order Cone
Because $\{ \frac{1}{\sqrt{2}}, \cos(k\pi x), \sin(k\pi x) \}_{k \ge 1}$ is orthonormal in $L^2([-1, 1])$ and $f(x)^2 \le f(x)$:
$$|c_k| \le \frac{2}{\pi}, \qquad |d_k| \le \frac{2}{\pi} \quad (k = 1, \dots, T),$$
$$\frac{1}{2} + \sum_{k=1}^\infty (c_k^2 + d_k^2) = \int_{-1}^1 f(x)^2\,dx \le \int_{-1}^1 f(x)\,dx = 1 \implies \sum_{k=1}^T (c_k^2 + d_k^2) \le \frac{1}{2}.$$
The latter is the Lorentz cone constraint $\bigl(\frac{1}{\sqrt{2}},\, c_1, \dots, c_T,\, d_1, \dots, d_T\bigr) \in \mathcal{L}_{1+2T}$.

### 3.4 Odd-Frequency Fourier Expansions and $T$-Tail Bounds (White 2022)
Expanding $f(x) \sim \frac{1}{2} + \sum_{k=1}^\infty (c_k \cos(k\pi x) + d_k \sin(k\pi x))$ in $L^2([-1, 1])$ and integrating against $\frac{1}{2}\cos(\frac{n\pi x}{2})$ and $\frac{1}{2}\sin(\frac{n\pi x}{2})$ for odd $n = 2m + 1$ ($m = 0, \dots, R-1$, $s_m = (-1)^m$):
$$\gamma_m = \frac{1}{4}\int_{-1}^1 \cos\!\left(\frac{n\pi x}{2}\right)dx = \frac{s_m}{n\pi},$$
$$F_a(m, k) := \frac{1}{2}\int_{-1}^1 \cos(k\pi x)\cos\!\left(\frac{n\pi x}{2}\right)dx = \frac{2n\,s_m(-1)^k}{\pi(n^2 - 4k^2)},$$
$$F_b(m, k) := \frac{1}{2}\int_{-1}^1 \sin(k\pi x)\sin\!\left(\frac{n\pi x}{2}\right)dx = \frac{4k\,s_m(-1)^k}{\pi(n^2 - 4k^2)}.$$
Hence, with $a_m^* = a_m - \gamma_m$:
$$a_m^* = \sum_{k=1}^T F_a(m, k)\,c_k + E_m \varepsilon_m, \qquad b_m = \sum_{k=1}^T F_b(m, k)\,d_k + D_m \delta_m,$$
where for $2T > n$ and $k \ge T + 1$, $4k^2 - n^2 \ge k^2(4 - n^2/T^2) > 0$. Applying Cauchy–Schwarz with $\sum_{k>T} c_k^2 \le \frac{1}{2}$, $\sum_{k>T} d_k^2 \le \frac{1}{2}$ and the integral test $\sum_{k=T+1}^\infty k^{-4} \le \int_T^\infty x^{-4}\,dx = \frac{1}{3T^3}$, $\sum_{k=T+1}^\infty k^{-2} \le \int_T^\infty x^{-2}\,dx = \frac{1}{T}$ gives:
$$E_m := \frac{2n}{\pi\bigl(4 - n^2/T^2\bigr)\sqrt{6T^3}}, \qquad D_m := \frac{4}{\pi\bigl(4 - n^2/T^2\bigr)\sqrt{2T}}, \qquad |\varepsilon_m| \le 1, \quad |\delta_m| \le 1.$$

### 3.5 Cell-Wise Trigonometric Enclosures (Legacy Midpoint-Lipschitz vs ExactTrig)
For any integer frequency $r \ge 1$ and cell $I_j = [(j-1)L, jL]$ ($j = 1, \dots, N$), define the angle $\theta_r(t) = \frac{r\pi t}{2} \in \bigl[\frac{r\pi(j-1)}{N},\, \frac{r\pi j}{N}\bigr]$. Since $M_f \ge 0$, any cell-wise enclosures satisfying
$$\cos^{\mathrm{lo}}_{r,j} \le \cos\theta_r(t) \le \cos^{\mathrm{hi}}_{r,j}, \qquad \sin^{\mathrm{lo}}_{r,j} \le \sin\theta_r(t) \le \sin^{\mathrm{hi}}_{r,j} \qquad (\forall\, t \in I_j)$$
yield exact integral enclosures over $[-2, 2]$:
$$\frac{L}{2}\sum_{j=1}^N \cos^{\mathrm{lo}}_{r,j}(w_j + v_j) \;\le\; \frac{1}{2}\int_{-2}^2 M_f(t)\cos\!\left(\frac{r\pi t}{2}\right)dt \;\le\; \frac{L}{2}\sum_{j=1}^N \cos^{\mathrm{hi}}_{r,j}(w_j + v_j),$$
$$\frac{L}{2}\sum_{j=1}^N \bigl(\sin^{\mathrm{lo}}_{r,j} w_j - \sin^{\mathrm{hi}}_{r,j} v_j\bigr) \;\le\; \frac{1}{2}\int_{-2}^2 M_f(t)\sin\!\left(\frac{r\pi t}{2}\right)dt \;\le\; \frac{L}{2}\sum_{j=1}^N \bigl(\sin^{\mathrm{hi}}_{r,j} w_j - \sin^{\mathrm{lo}}_{r,j} v_j\bigr),$$
because $\cos$ is even and $\sin$ is odd ($\int_{-2}^2 M_f(t)\sin(\omega t)\,dt = \int_0^2 (M_f(t) - M_f(-t))\sin(\omega t)\,dt$).

Two rigorous cell enclosures are used across the `413` certificates:
1. **Legacy midpoint-Lipschitz mode (`exact_trig = 0`, format tag `paper32_accepted`, `306` leaves):** Using midpoint $t_j^{\mathrm{mid}} = (j - \frac{1}{2})L$ and $\left|\frac{d}{dt}\cos(\frac{r\pi t}{2})\right| \le \frac{r\pi}{2}$ over half-width $L/2 = 1/N$, the Lipschitz radius is $\rho_r = \frac{r\pi}{2N}$:
   $$\cos^{\mathrm{lo/hi}}_{r,j} = \cos\!\left(\frac{r\pi(2j-1)}{2N}\right) \mp \frac{r\pi}{2N}, \qquad \sin^{\mathrm{lo/hi}}_{r,j} = \sin\!\left(\frac{r\pi(2j-1)}{2N}\right) \mp \frac{r\pi}{2N}.$$
2. **Exact cell-endpoint + interior-extremum mode (`exact_trig = 1`, format tag `paper41_v1`, `107` leaves):** On $I_j$, the angle span has length $\frac{r\pi}{N} < \pi$ (here $r \le 120 \ll N = 400{,}000$), so at most one integer multiple $m_c \pi$ and at most one odd half-integer multiple $\frac{\mathrm{odd}_2}{2}\pi$ can lie strictly inside $\bigl(\frac{r\pi(j-1)}{N}, \frac{r\pi j}{N}\bigr)$. Hence the exact minimum/maximum of $\cos$ and $\sin$ on $I_j$ are obtained by taking the endpoint min/max at $\frac{r\pi(j-1)}{N}, \frac{r\pi j}{N}$ and setting $\cos^{\mathrm{hi}} = +1$ (if even $m_c$ hits), $\cos^{\mathrm{lo}} = -1$ (if odd $m_c$ hits), $\sin^{\mathrm{hi}} = +1$ (if $\mathrm{odd}_2 \equiv 1 \pmod 4$ hits), or $\sin^{\mathrm{lo}} = -1$ (if $\mathrm{odd}_2 \equiv 3 \pmod 4$ hits), all checked with exact integer inequalities `mc * N < r*(j-1) + r` and `odd2 * N < 2*r*(j-1) + 2*r`.

### 3.6 Overlap Fourier Identities, Even/Odd Lorentz Cones, and Sine Inequalities
Let $\widehat{f}(\omega) = \int_{-1}^1 f(x)e^{-i\omega x}\,dx$ and $\widehat{\mathbf{1}}(\omega) = \int_{-1}^1 e^{-i\omega x}\,dx = \frac{2\sin\omega}{\omega}$. From $M_f(t) = \int_{\mathbb{R}} f(x)g(x+t)\,dx$:
$$\int_{-2}^2 M_f(t)e^{-i\omega t}\,dt = \overline{\widehat{f}(\omega)}\,\widehat{g}(\omega) = \widehat{\mathbf{1}}(\omega)\,\overline{\widehat{f}(\omega)} - |\widehat{f}(\omega)|^2.$$
Taking real and imaginary parts yields, for every $\omega \in \mathbb{R}$:
$$\int_{-2}^2 M_f(t)\cos(\omega t)\,dt = \widehat{\mathbf{1}}(\omega)\operatorname{Re}\widehat{f}(\omega) - |\widehat{f}(\omega)|^2, \qquad \int_{-2}^2 M_f(t)\sin(\omega t)\,dt = -\widehat{\mathbf{1}}(\omega)\int_{-1}^1 f(x)\sin(\omega x)\,dx.$$

1. **Even frequencies ($\omega = k\pi$, $r = 2k$, $k = 1, \dots, R$):** Here $\widehat{\mathbf{1}}(k\pi) = 0$ and $\widehat{f}(k\pi) = c_k - id_k$:
   $$\frac{1}{2}\int_{-2}^2 M_f(t)\cos(k\pi t)\,dt = -\frac{1}{2}(c_k^2 + d_k^2), \qquad \frac{1}{2}\int_{-2}^2 M_f(t)\sin(k\pi t)\,dt = 0.$$
   Writing $F_{\mathrm{even},k} := \frac{L}{2}\sum_{j=1}^N \cos^{\mathrm{lo}}_{2k,j}(w_j+v_j) \le -\frac{1}{2}(c_k^2 + d_k^2)$ gives $c_k^2 + d_k^2 \le -2F_{\mathrm{even},k}$, equivalently the 4D Lorentz cone:
   $$\left(\frac{1}{2} - F_{\mathrm{even},k},\;\; \frac{1}{2} + F_{\mathrm{even},k},\;\; c_k,\;\; d_k\right) \in \mathcal{L}_4.$$
   The even sine identity yields the two linear inequalities $F^{\mathrm{sin,lo}}_{\mathrm{even},k} \le 0 \le F^{\mathrm{sin,hi}}_{\mathrm{even},k}$.
   In addition, for $k = 1$ (and for $k = 8$ on any bounded harmonic rectangle), the upper cosine enclosure gives the quadratic upper bound (`cosup` / `cosup_8`):
   $$-\frac{L}{2}\sum_{j=1}^N \cos^{\mathrm{hi}}_{2k,j}(w_j + v_j) \le \frac{1}{2}(c_k^2 + d_k^2).$$

2. **Odd frequencies ($\omega = \frac{n\pi}{2}$, $r = n = 2m + 1$, $m = 0, \dots, R-1$):** Here $\widehat{\mathbf{1}}(\frac{n\pi}{2}) = \frac{4(-1)^m}{n\pi} = 4\gamma_m$ and $\widehat{f}(\frac{n\pi}{2}) = 2a_m - 2ib_m$:
   $$\int_{-2}^2 M_f(t)\cos\!\left(\frac{n\pi t}{2}\right)dt = 8\gamma_m a_m - 4(a_m^2 + b_m^2), \qquad \frac{1}{2}\int_{-2}^2 M_f(t)\sin\!\left(\frac{n\pi t}{2}\right)dt = -4\gamma_m b_m.$$
   Setting $F_{\mathrm{odd},m} := \frac{L}{8}\sum_{j=1}^N \cos^{\mathrm{lo}}_{n,j}(w_j + v_j)$ and $Q_m := F_{\mathrm{odd},m} - \gamma_m a_m^*$, the identity $a_m = a_m^* + \gamma_m$ gives
   $$2(\gamma_m^2 - Q_m) \ge (a_m^* + \gamma_m)^2 + b_m^2,$$
   equivalently the 4D Lorentz cone:
   $$\left(\frac{1}{2} + \gamma_m^2 - Q_m,\;\; \frac{1}{2} - \gamma_m^2 + Q_m,\;\; a_m^* + \gamma_m,\;\; b_m\right) \in \mathcal{L}_4.$$
   The odd sine identity yields $F^{\mathrm{sin,lo}}_{\mathrm{odd},m} \le -4\gamma_m b_m \le F^{\mathrm{sin,hi}}_{\mathrm{odd},m}$.

### 3.7 Hermitian Toeplitz PSD Pair `kp_f`, `kp_g` (Kim & Pilanci 2026)
Let $D = 2R + 1$ and define $e(x) = \bigl(1,\, e^{-i\frac{\pi}{2}x},\, e^{-i\frac{2\pi}{2}x},\, \dots,\, e^{-i\frac{2R\pi}{2}x}\bigr)^T \in \mathbb{C}^D$. Extending $f(x) = 0$ outside $[-1, 1]$, we have $0 \le f(x) \le 1$ on $[-2, 2]$ and $\frac{1}{4}\int_{-2}^2 e(x)e(x)^*\,dx = I_D$ by orthogonality on $[-2, 2]$. Therefore both Hermitian $D \times D$ Toeplitz matrices are positive semidefinite:
$$T_f := \frac{1}{4}\int_{-2}^2 f(x)\,e(x)e(x)^*\,dx \succeq 0, \qquad I_D - T_f = \frac{1}{4}\int_{-2}^2 \bigl(1 - f(x)\bigr)\,e(x)e(x)^*\,dx \succeq 0.$$
Their exact entries are linear in $(c_k, d_k, a_m^*, b_m)$:
- Diagonal ($r = c$): $(T_f)_{r,r} = \frac{1}{4}\int_{-1}^1 f(x)\,dx = \frac{1}{4}$, hence $(I_D - T_f)_{r,r} = \frac{3}{4}$.
- Off-diagonal ($\mathrm{lag} = |r - c| \in \{1, \dots, 2R\}$, $\sigma = \operatorname{sgn}(r - c)$):
  $$(T_f)_{r,c} = \begin{cases}
  \frac{1}{2}\bigl((a_m^* + \gamma_m) - i\sigma\,b_m\bigr), & \mathrm{lag} = 2m + 1 \text{ (odd)},\\[4pt]
  \frac{1}{4}\bigl(c_k - i\sigma\,d_k\bigr), & \mathrm{lag} = 2k \text{ (even)}.
  \end{cases}$$

For any dual Hermitian positive definite integer matrices $S_f \succ 0$ (`kp_f`) and $S_g \succ 0$ (`kp_g`), defining the lag sums
$$\alpha_{\mathrm{lag}} = \sum_{j=0}^{2R-\mathrm{lag}} \bigl((S_f)_{j+\mathrm{lag}, j}^{\mathrm{Re}} - (S_g)_{j+\mathrm{lag}, j}^{\mathrm{Re}}\bigr), \qquad \beta_{\mathrm{lag}} = \sum_{j=0}^{2R-\mathrm{lag}} \bigl((S_g)_{j+\mathrm{lag}, j}^{\mathrm{Im}} - (S_f)_{j+\mathrm{lag}, j}^{\mathrm{Im}}\bigr),$$
the nonnegative trace pairing $\operatorname{tr}(S_f T_f) + \operatorname{tr}(S_g(I_D - T_f)) \ge 0$ equals:
$$\frac{1}{4}\sum_{i=0}^{2R}\bigl((S_f)_{i,i}^{\mathrm{Re}} + 3(S_g)_{i,i}^{\mathrm{Re}}\bigr) + \sum_{m=0}^{R-1}\bigl(\alpha_{2m+1}(a_m^* + \gamma_m) + \beta_{2m+1} b_m\bigr) + \sum_{k=1}^{R}\left(\frac{\alpha_{2k}}{2}c_k + \frac{\beta_{2k}}{2}d_k\right) \ge 0.$$

### 3.8 Five Even and Odd Parseval-Overlap Linear Cuts (`paper41_v1` Leaves, $K_{\mathrm{even}} = M_{\mathrm{odd}} = 60$)
All five cuts hold over $[-2, 2]$ (equivalently for the symmetrized overlap $M_s(t) = \frac{1}{2}(M_f(t) + M_f(-t))$ on $[0, 2]$, where $\sup M_f \ge \sup M_s$ and $\int_{-2}^2 M_f(t)\cos(\omega t)\,dt = 2\int_0^2 M_s(t)\cos(\omega t)\,dt$):

1. **`mcos_neg` ($k = R+1, \dots, K_{\mathrm{even}}$):**
   $$\frac{1}{2}\int_{-2}^2 M_f(t)\cos(k\pi t)\,dt = -\frac{1}{2}(c_k^2 + d_k^2) \le 0 \implies \frac{L}{2}\sum_{j=1}^N \cos^{\mathrm{lo}}_{2k,j}(w_j + v_j) \le 0.$$
   (Also high-order even sine cuts `msin_lo`, `msin_hi` from $\frac{1}{2}\int_{-2}^2 M_f(t)\sin(k\pi t)\,dt = 0$.)
2. **`par_even` ($K_{\mathrm{even}} = 60$):** From $\sum_{k=1}^{K_{\mathrm{even}}} (c_k^2 + d_k^2) \le \int_{-1}^1 f^2 - \frac{1}{2} \le \frac{1}{2}$:
   $$-\frac{1}{2}\sum_{k=1}^{K_{\mathrm{even}}} \int_{-2}^2 M_f(t)\cos(k\pi t)\,dt = \frac{1}{2}\sum_{k=1}^{K_{\mathrm{even}}} (c_k^2 + d_k^2) \le \frac{1}{4} \implies -\frac{L}{2}\sum_{j=1}^N \left(\sum_{k=1}^{K_{\mathrm{even}}} \cos^{\mathrm{hi}}_{2k,j}\right)(w_j + v_j) \le \frac{1}{4}.$$
3. **`par_even_ge2` (valid whenever $c_1 \ge p_0 \ge 0$):** Subtracting $\frac{1}{2}c_1^2 \ge \frac{1}{2}p_0^2$:
   $$-\frac{1}{2}\sum_{k=2}^{K_{\mathrm{even}}} \int_{-2}^2 M_f(t)\cos(k\pi t)\,dt \le \frac{1}{4} - \frac{1}{2}p_0^2 \implies -\frac{L}{2}\sum_{j=1}^N \left(\sum_{k=2}^{K_{\mathrm{even}}} \cos^{\mathrm{hi}}_{2k,j}\right)(w_j + v_j) \le \frac{1}{4} - \frac{1}{2}p_0^2.$$
4. **`modd_ub` ($m = R, \dots, M_{\mathrm{odd}}-1$, $n = 2m+1$):** Completing the square in the odd cosine identity:
   $$\frac{1}{2}\int_{-2}^2 M_f(t)\cos\!\left(\frac{n\pi t}{2}\right)dt = 2\gamma_m^2 - 2\bigl((a_m^*)^2 + b_m^2\bigr) \le 2\gamma_m^2 = \frac{2}{\pi^2(2m+1)^2}.$$
   Denoting $\mathrm{odd\_const}_m := \frac{4}{\pi^2(2m+1)^2}$, this gives $\frac{L}{2}\sum_{j=1}^N \cos^{\mathrm{lo}}_{n,j}(w_j+v_j) \le \frac{1}{2}\mathrm{odd\_const}_m$.
5. **`par_odd` ($M_{\mathrm{odd}} = 60$):** The functions $\bigl\{\cos(\frac{(2m+1)\pi x}{2}),\, \sin(\frac{(2m+1)\pi x}{2})\bigr\}_{m \ge 0}$ form an orthonormal system in $L^2([-1, 1])$, and the inner products of $f - \frac{1}{2}$ with them are $2a_m^*$ and $2b_m$. By Bessel's inequality:
   $$\sum_{m=0}^{M_{\mathrm{odd}}-1} \bigl((2a_m^*)^2 + (2b_m)^2\bigr) \le \int_{-1}^1 \left(f(x) - \frac{1}{2}\right)^2 dx = \int_{-1}^1 f(x)^2\,dx - \frac{1}{2} \le \frac{1}{2} \implies 2\sum_{m=0}^{M_{\mathrm{odd}}-1} \bigl((a_m^*)^2 + b_m^2\bigr) \le \frac{1}{4}.$$
   Combining with $\frac{1}{2}\int_{-2}^2 M_f(t)\cos(\frac{(2m+1)\pi t}{2})\,dt = 2\gamma_m^2 - 2((a_m^*)^2 + b_m^2)$ yields:
   $$-\frac{1}{2}\sum_{m=0}^{M_{\mathrm{odd}}-1} \int_{-2}^2 M_f(t)\cos\!\left(\frac{(2m+1)\pi t}{2}\right)dt \le \frac{1}{4} - \frac{1}{2}\sum_{m=0}^{M_{\mathrm{odd}}-1} \mathrm{odd\_const}_m.$$

### 3.9 Separable 5D Concave Vertex Lifting & Unbounded Half-Plane Rules
On a 3D box $[h_0, h_1] \times [p_0, p_1] \times [q_0, q_1]$ (and optional $(c_8, d_8)$ rectangle $[c_0, c_1] \times [d_0, d_1] \subseteq \mathbb{R}^2$), every dual stationarity inequality, Lorentz cone, and PSD matrix check is **independent** of $(h, p, q, c_8, d_8)$. Only the dual cost function $\mathrm{Cost}(z; h, p, q, c_8, d_8)$ depends on the coordinates of $f$:
- In **whole-box relaxation** mode, box extrema ($h_1^2, h_0, p_1^2, \max(q_0^2, q_1^2)$, etc.) are substituted directly.
- In **concave vertex** modes (`concave point-objective vertices` and `separable concave harmonic-box vertices`), the dual certificate is evaluated at the exact point $(h, p, q, c_8, d_8)$ of $f$. Because every quadratic coefficient ($y_{\mathrm{mom}}, y_{\mathrm{cosup}}, y_{\mathrm{cosup},8}$) is nonnegative, $\mathrm{Cost}$ is a separable sum of 1D convex quadratics, so the resulting dual lower bound $-\frac{\mathrm{Base}^{\mathrm{hi}} + \mathrm{Cost}}{H}$ is a separable sum of 1D concave quadratics and attains its minimum over the box at the coordinate endpoints (the exact integer endpoint lemma is kernel-checked in `Erdos36Paper41Foundations.theorem4_concave_8vertex_minimum_principle` and `theorem6_separable_concave_5d_minimum`).
- On **unbounded harmonic half-planes** (where any of $c_0, c_1, d_0, d_1$ is `null` = $\pm\infty$), the verifier enforces `em["y_cosup"] == 0` AND enforces zero linear multipliers on every missing side (`y_c[0] == 0` if `c0 is None`, `y_c[1] == 0` if `c1 is None`, `y_d[0] == 0` if `d0 is None`, `y_d[1] == 0` if `d1 is None`), leaving only valid linear inequalities on the finite sides.

---

## 4. Exact Term-by-Term Dual Verification Formula & Outward Rounding

Every certificate supplies an integer denominator $H > 0$ (`denominator`) and nonnegative integer multipliers (with signed integer entries for the Lorentz cone vectors `z_*` and Hermitian matrices `kp_f`, `kp_g`). Note the uniform scaling convention relative to the primal rows in §3: `y_sum`, `y_mom`, `y_mean` absorb a factor of $L = 2/N$ (so their primal RHS is multiplied by $N/2$), while `y_cosup`, `y_mcos_neg`, `y_msin_lo`, `y_msin_hi`, `y_par_even`, `y_par_even_ge2`, `y_modd_ub`, `y_par_odd`, and `em["y_cosup"]` absorb a factor of $1/N = L/2$ (so their primal RHS is multiplied by $N$).

### Dual Feasibility Checks Checked by `scripts/verify_erdos36_certificates.py`
1. **Cones & PSD:**
   - $y_{\mathrm{cos},e,m} \ge 0$, $y_{\mathrm{cos},e,m}^2 \ge \|z_{\mathrm{cos},e,m}\|_2^2$ (and likewise for odd $m = 0,\dots,R-1$);
   - $y_{\mathrm{par}} \ge 0$, $y_{\mathrm{par}}^2 \ge \|z_{\mathrm{par}}\|_2^2$;
   - $S_f \succ 0$ (`kp_f`) and $S_g \succ 0$ (`kp_g`) strictly Hermitian positive definite (exact $\mathbb{Z}[i]$ Sylvester/Bareiss in default Route 2, or exact `flint.fmpq` Hermitian $LDL^*$ in Route 1).
2. **Eliminated Fourier & tail multipliers ($\ge 0$ via lower interval endpoint):**
   $$\mathrm{odd\_a}_m = (z_{\mathrm{cosodd},m,1} + \alpha_{2m+1}) + \gamma_m(y_{\mathrm{cosodd},m} - z_{\mathrm{cosodd},m,0}),$$
   $$\mathrm{odd\_b}_m = (z_{\mathrm{cosodd},m,2} + \beta_{2m+1}) + 4\gamma_m(y_{\mathrm{sin\_upper\_odd},m} - y_{\mathrm{sin\_lower\_odd},m}),$$
   $$\mathrm{cu}_k = y_{\mathrm{ckbound\_L},k} + z_{\mathrm{par},k} + \sum_{m=0}^{R-1} F_a(m,k)\,\mathrm{odd\_a}_m + \mathbf{1}_{k \le R}\!\left(\frac{\alpha_{2k}}{2} + z_{\mathrm{coseven},k-1,1}\right) + \mathbf{1}_{k=1}(y_{c_1,0}-y_{c_1,1}) + \sum_{\mathrm{em}: k_{\mathrm{em}}=k}(y_{c,0}-y_{c,1}) \ge 0,$$
   $$\mathrm{du}_k = y_{\mathrm{dkbound\_L},k} + z_{\mathrm{par},T+k} + \sum_{m=0}^{R-1} F_b(m,k)\,\mathrm{odd\_b}_m + \mathbf{1}_{k \le R}\!\left(\frac{\beta_{2k}}{2} + z_{\mathrm{coseven},k-1,2}\right) + \mathbf{1}_{k=1}(y_{d_1,0}-y_{d_1,1}) + \sum_{\mathrm{em}: k_{\mathrm{em}}=k}(y_{d,0}-y_{d,1}) \ge 0,$$
   $$\mathrm{eu}_m = \mathrm{odd\_a}_m + y_{\mathrm{ep\_L},m} \ge 0, \qquad \mathrm{vu}_m = \mathrm{odd\_b}_m + y_{\mathrm{del\_L},m} \ge 0.$$
3. **Spatial stationarity across all $N$ cells ($j = 0, \dots, N-1$, checked with exact Q256 upper enclosures multiplied by $4N \cdot 2^{256}$):**
   For each cell $j$, $y_{\mathrm{wbound\_U},j} \ge \mathrm{sw}^{\mathrm{hi}}_j$ and $y_{\mathrm{vbound\_U},j} \ge \mathrm{sv}^{\mathrm{hi}}_j$, where every positive cosine weight multiplies $\cos^{\mathrm{hi}}$, every nonpositive cosine weight (`z_cos - y_cos <= 0`, `-y_mcos_neg`, `-y_modd_ub`) multiplies $\cos^{\mathrm{lo}}$, the subtracted moment term uses $\lfloor 4j^2 \cdot 2^{256}/N^2 \rfloor$, and the added/subtracted mean terms use $\lceil 2(j+1)\cdot 2^{256}/N \rceil$ on $w$ and $\lfloor 2j\cdot 2^{256}/N \rfloor$ on $v$.
4. **Objective normalization slack:**
   $$\mathrm{slack} := H - \sum_{j=0}^{N-1} (y_{\mathrm{wbound\_U},j} + y_{\mathrm{vbound\_U},j}) \ge 0.$$

### Dual Objective Formula
Combining all parameter-independent RHS terms into $\mathrm{Base}(z)$ (evaluated with outward interval arithmetic and taking its **upper** endpoint $\mathrm{Base}^{\mathrm{hi}}$):
$$\begin{aligned}
\mathrm{Base}(z) =\;& \mathrm{slack} + \frac{N}{2}(y_{\mathrm{sum},1} - y_{\mathrm{sum},0}) + \frac{1}{\sqrt{2}}\,y_{\mathrm{par}} + \frac{2}{\pi}\sum_{k=1}^T \bigl(y_{\mathrm{ckbound\_L},k} + y_{\mathrm{dkbound\_L},k} + \mathrm{cu}_k + \mathrm{du}_k\bigr) \\
&+ \frac{1}{4}\sum_{i=0}^{2R}\bigl((S_f)_{i,i}^{\mathrm{Re}} + 3(S_g)_{i,i}^{\mathrm{Re}}\bigr)
+ \sum_{m=0}^{R-1}\Bigl[\frac{z_{\mathrm{coseven},m,0} + y_{\mathrm{coseven},m} + z_{\mathrm{cosodd},m,0} + y_{\mathrm{cosodd},m}}{2} \\
&\qquad + \gamma_m^2(y_{\mathrm{cosodd},m} - z_{\mathrm{cosodd},m,0}) + \gamma_m(z_{\mathrm{cosodd},m,1} + \alpha_{2m+1}) + E_m(\mathrm{eu}_m + y_{\mathrm{ep\_L},m}) + D_m(\mathrm{vu}_m + y_{\mathrm{del\_L},m})\Bigr] \\
&+ \mathbf{1}_{\mathrm{exact\_trig}=1}\left[\frac{N}{4}y_{\mathrm{par\_even}} + \frac{N}{2}\sum_{m=R}^{M_{\mathrm{odd}}-1}\mathrm{odd\_const}_m\,y_{\mathrm{modd\_ub},m} + N\left(\frac{1}{4} - \frac{1}{2}\sum_{m=0}^{M_{\mathrm{odd}}-1}\mathrm{odd\_const}_m\right)y_{\mathrm{par\_odd}}\right].
\end{aligned}$$
Adding the exact rational box/vertex cost $\mathrm{Cost}^{\max}(z; B)$ (including $\mathrm{fixed\_ge2} = \frac{N}{2}(\frac{1}{2} - p_0^2)y_{\mathrm{par\_even\_ge2}}$ when $p_0 \ge 0$), weak duality certifies:
$$\Omega(f) \;\ge\; \mathrm{lower} := -\frac{\mathrm{Base}^{\mathrm{hi}}(z) + \mathrm{Cost}^{\max}(z; B)}{H}.$$
If $\mathrm{lower} > 1$, the leaf is certified **infeasible** (since every admissible $f$ has $\Omega(f) \le 1$).

---

## 5. Certificate JSON Field-to-Mathematics Mapping

Note: the manifest `cert_format` strings `"paper32_accepted"` (`306` leaves, `exact_trig = 0`) and `"paper41_v1"` (`107` leaves, `exact_trig = 1`) are self-contained format version tags distinguishing the legacy midpoint-Lipschitz schema from the exact-trigonometric + Parseval-cut + harmonic-plane schema; no external document is needed to interpret or verify any field.

| JSON Key (`cert["integers"]`) | Type / Length | Mathematical Multiplier / Constraint |
|---|---|---|
| `denominator` | `int > 0` | Objective normalization $H \ge \sum (y_{\mathrm{wbound\_U}} + y_{\mathrm{vbound\_U}})$ |
| `y_wbound_U`, `y_vbound_U` | `int[N] >= 0` | Upper cell bounds $w_j \le \Omega$, $v_j \le \Omega$ |
| `y_sum` | `int[2] >= 0` | Mass equality $L\sum(w_j + v_j) = 1$ (split into $\pm$, scaled by $L$) |
| `y_mean` | `int >= 0` | Order-1 mean moment $L^2\sum(jw_j - (j-1)v_j) \ge h$ (scaled by $L$) |
| `y_mom` | `int >= 0` | Second moment $L^3\sum(j-1)^2(w_j+v_j) \le \frac{2}{3} + \frac{h^2}{2}$ (scaled by $L$) |
| `y_cosup` | `int >= 0` | Fundamental cosine upper cut $-\frac{L}{2}\sum\cos^{\mathrm{hi}}_2(w+v) \le \frac{1}{2}(p^2+q^2)$ (scaled by $1/N$) |
| `y_c1`, `y_d1` | `int[2] >= 0` | Box bounds $p_0 \le c_1 \le p_1$, $q_0 \le d_1 \le q_1$ (`[lower, upper]`) |
| `y_par`, `z_par` | `int >= 0`, `int[2T]` | Dual Lorentz cone for Parseval $\sqrt{\sum(c_k^2+d_k^2)} \le \frac{1}{\sqrt{2}}$ |
| `y_coseven`, `z_coseven` | `int[R] >= 0`, `int[R][3]` | Dual $\mathcal{L}_4$ cones for even cosine harmonics $k = 1,\dots,R$ |
| `y_cosodd`, `z_cosodd` | `int[R] >= 0`, `int[R][3]` | Dual $\mathcal{L}_4$ cones for odd cosine harmonics $m = 0,\dots,R-1$ |
| `y_sin_lower_even`, `y_sin_upper_even` | `int[R] >= 0` | Even sine zero-integral enclosures $F^{\mathrm{sin,lo}} \le 0 \le F^{\mathrm{sin,hi}}$ |
| `y_sin_lower_odd`, `y_sin_upper_odd` | `int[R] >= 0` | Odd sine enclosures $F^{\mathrm{sin,lo}} \le -4\gamma_m b_m \le F^{\mathrm{sin,hi}}$ |
| `y_ckbound_L`, `y_dkbound_L` | `int[T] >= 0` | Lower Fourier box bounds $c_k \ge -\frac{2}{\pi}$, $d_k \ge -\frac{2}{\pi}$ (upper bounds eliminated via `cu`, `du`) |
| `y_ep_L`, `y_del_L` | `int[R] >= 0` | Lower tail bounds $\varepsilon_m \ge -1$, $\delta_m \ge -1$ (upper bounds eliminated via `eu`, `vu`) |
| `kp_f_re`, `kp_f_im`, `kp_g_re`, `kp_g_im` | `int[2R+1][2R+1]` | Hermitian PD dual matrices $S_f \succ 0, S_g \succ 0$ for $T_f \succeq 0, I_D - T_f \succeq 0$ |
| `exact_trig`, `K_even`, `M_odd` | `int` (`paper41_v1` only) | Enables `ExactTrig` (`1`) and sets Parseval-overlap cut orders (`60, 60`) |
| `y_mcos_neg`, `y_msin_lo`, `y_msin_hi` | `int[K_even-R] >= 0` (`paper41_v1`) | Higher even cosine $\le 0$ and sine $= 0$ cuts for $k = R+1,\dots,K_{\mathrm{even}}$ (scaled by $1/N$) |
| `y_par_even`, `y_par_even_ge2` | `int >= 0` (`paper41_v1`) | Even Parseval-overlap sum cuts over $k=1..K_{\mathrm{even}}$ and $k=2..K_{\mathrm{even}}$ (scaled by $1/N$) |
| `y_modd_ub`, `y_par_odd` | `int[M_odd-R] >= 0`, `int >= 0` (`paper41_v1`) | Higher odd cosine upper cuts ($m=R..M_{\mathrm{odd}}-1$) and odd Bessel-overlap sum cut (scaled by $1/N$) |
| `extra_mults` | `list[dict]` (`paper41_v1`) | Harmonic rectangle bounds `y_c[2]`, `y_d[2]`, `y_cosup` on harmonic $k$ (here $k = 8$) |

---

## 6. Step-Function Upper Bound: Continuum-to-Grid Reduction

Let $f : [-1, 1] \to [0, 1]$ be piecewise constant on the $n$ uniform subintervals $J_i = [-1 + i\Delta,\, -1 + (i+1)\Delta]$ ($\Delta = 2/n$, $i = 0, \dots, n-1$), taking rational value $f_i = p_i / D$ on $J_i$ with $0 \le p_i \le D$ and $\sum_{i=0}^{n-1} p_i = nD/2$ (hence $\int_{-1}^1 f = 1$). Set $g_i = 1 - f_i = (D - p_i)/D$.

For any real shift $t \in [k\Delta, (k+1)\Delta]$ ($k \in \{-n, \dots, n-1\}$), write $t = (k + \theta)\Delta$ with $\theta \in [0, 1]$. For every index $i$, the shifted interval $J_i + t$ overlaps $J_{i+k}$ on a subinterval of length $(1 - \theta)\Delta$ and overlaps $J_{i+k+1}$ on a subinterval of length $\theta\Delta$ (interpreting $g_m = 0$ outside $\{0, \dots, n-1\}$). Integrating directly gives:
$$M_f\bigl((k + \theta)\Delta\bigr) = (1 - \theta)\,M_f(k\Delta) + \theta\,M_f\bigl((k+1)\Delta\bigr) \qquad (\forall\,\theta \in [0, 1]).$$
Thus $M_f(t)$ is **piecewise linear** on $[-2, 2]$ with breakpoints exclusively at the uniform grid nodes $t_k = k\Delta = 2k/n$, and therefore attains its exact continuum supremum at a grid node (the integer interpolation lemma is formally kernel-checked in `Erdos36Paper41Foundations.theorem1_piecewise_linear_max_principle`):
$$\sup_{t \in [-2, 2]} M_f(t) = \max_{-(n-1) \le k \le n-1} M_f\!\left(\frac{2k}{n}\right) = \frac{2}{n D^2} \max_{-(n-1) \le k \le n-1} \sum_{i = \max(0,-k)}^{\min(n, n-k)-1} p_i (D - p_{i+k}).$$
In `lean/Erdos36Paper41CertifiedBounds.lean`, `theorem9_sharp600_p41_kronecker_ub` verifies all `1,199` shifts of the $n = 600$, $D = 1{,}000{,}000$ witness via carry-free base-$2^{64}$ polynomial multiplication (`kronecker_no_carry_digit_extract`), establishing $c \le 1190230014371 / 3125000000000 = 0.380873604599$ (`PROVED`), with the maximum `114262081379616` attained at both $k = -45$ and $k = +45$.
