# Explicit Tightened Constants for Large-N Lattice U(N) Yang-Mills Area Law (arXiv:2505.16585)

- **Bundle ID:** `gcy-ym-arealaw-explicit-2505-v1`
- **Standard:** GCY Standard (`gcy-standard/2026`)
- **Author:** Sonny
- **License:** CC-BY-4.0
- **Primary Source:** Sky Cao, Ron Nissim, and Scott Sheffield, *Expanded regimes of area law for lattice Yang-Mills theories*, `arXiv:2505.16585` (2025), building on K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Annals of Physics 110 (1978), 440-471 (`10.1016/0003-4916(78)90039-8`).

Nothing in this deposit establishes or refutes the Clay Yang–Mills Existence and Mass Gap Millennium Problem.

---

## 1. Executive Summary and Evidence Inventory

This deposit replaces every asymptotic placeholder and loose combinatorial estimate in the finite-$N$ Master Loop Equation (MLE) contraction proofs of Cao, Nissim, and Sheffield (`arXiv:2505.16585`, Theorems 3.1 and 4.1) with explicit, tightened rational thresholds across dimensions $d \in \{2, 3, 4, 5\}$ for pure $\mathrm{U}(N)$ lattice Yang-Mills theory. Every bound preserves the published prefactor $C_{1,d} = 2$ and achieves string-tension factor $\alpha \le 1/2$ (string tension lower bound $C_{2,d} \ge \ln 2 \approx 0.693147$) throughout $\beta \le \beta_0(d)$ and $N \ge N_0(d)$.

In dimension $d = 4$:
- **Perimeter-separated form (Theorem 1.1 shape, all rectangular loops $R, L \ge 1$):** $\beta_0(4) = 1/16{,}000 = 6.25 \times 10^{-5}$ (compared with $2.5 \times 10^{-41}$ in `arXiv:2505.16585`, a factor of $2.5 \times 10^{36}$ improvement) and $N_0(4) = 1{,}520$ (compared with $1.048576 \times 10^{16}$, a factor of $\approx 6.898526 \times 10^{12}$ reduction), with perimeter factor $C_{\mathrm{perim}}(4)^{|\ell|} = (20/19)^{6|\ell|} \le 1.360374142000^{|\ell|}$.
- **All-rectangles pure-area form (all $R, L \ge 1$ via $|\ell| \le 4\,\mathrm{area}(\ell)$):** $\beta_0^{\mathrm{rect}}(4) = 1/50{,}000 = 2.00 \times 10^{-5}$ ($8.0 \times 10^{35}\times$ larger than $2.5 \times 10^{-41}$) and $N_0^{\mathrm{rect}}(4) = 1{,}360$ ($\approx 7.710118 \times 10^{12}\times$ smaller than $1.048576 \times 10^{16}$). The final display of the proof of Theorem 4.1 in `arXiv:2505.16585` uses $|\ell| \le \mathrm{area}(\ell)$, which holds when $(R-2)(L-2) \ge 4$; the `all_rect` form here instead uses $|\ell| \le 4\,\mathrm{area}(\ell)$, valid for all $R, L \ge 1$.
- **Truncated model (Theorem 3.1):** $N_0^{\mathrm{trunc}}(4) = 480$ (down from $1.048576 \times 10^{16}$, with truncation floor $B_{\mathrm{trunc}} = \lfloor \theta_{B,\min} N_0^{\mathrm{trunc}} \rfloor = 18$ certified for Lemma B(1)-(3)) with area-law base $\frac{160}{3}\beta \le 53.333333333334\,\beta$ (down from $4000\,\beta$, $75\times$ smaller).

Evidence labels used throughout this document:
- `PROVED`: Complete mathematical argument in Sections 3-5 and/or kernel-checked Lean 4.34.1 proof (`trustLevel = 0`, axioms subset of `[propext]`).
- `COMPUTED`: Finite exact `fractions.Fraction` and outward $256$-bit `flint.arb` interval verification replayed offline from scratch by `scripts/verify_bundle.py`.
- `CONDITIONAL`: Statement relying on the cited MLE / string-trajectory / Osterwalder-Seiler structural theorems of `arXiv:2505.16585` (`CITED` primary source) not formalized in Lean 4.
- `CITED`: Definition, theorem, or published constant taken verbatim from `arXiv:2505.16585` or Osterwalder-Seiler (1978).
- `OPEN`: Unresolved boundary, unformalized structural bridge, or non-goal.

---

## 2. Model Setup and Published Baseline (`CITED`)

Let $\Lambda = [-L, L]^d \subset \mathbb{Z}^d$ ($d \ge 2$) be a finite cubic lattice with positively oriented edges $E_\Lambda^+$ and positively oriented plaquettes $\mathcal{P}_\Lambda^+$. For gauge group $G = \mathrm{U}(N)$, product Haar measure $dU = \prod_{e \in E_\Lambda^+} dU_e$, and inverse coupling $\beta \ge 0$, the Wilson lattice Yang-Mills measure is (`arXiv:2505.16585`, Section 2):
$$d\mu_{\Lambda, \beta, N}(U) = \frac{1}{Z_{\Lambda, \beta, N}} \prod_{p \in \mathcal{P}_\Lambda^+} \exp\big(2\beta \operatorname{Re}\operatorname{Tr}(U_p)\big)\,dU, \qquad W_\ell(U) = \frac{1}{N}\operatorname{Tr}(U_\ell).$$
For an odd truncation parameter $B \ge 1$, the truncated exponential is $\exp_B(x) = \sum_{k=0}^B x^k / \Gamma(k+1)$ and the tail is $\tau_B(x) = \exp(x) - \exp_B(x)$. The truncated measure $\mu_{\Lambda,\beta,N,B}$ replaces $\exp$ with $\exp_B$.

In `arXiv:2505.16585` (equations `(1)`-`(3)`, lines 368-375 of `main.tex`):
- $N_0^{\mathrm{pub}}(d) = 10^{10} d^{10}$, $\beta_0^{\mathrm{pub}}(d) = 10^{-10d} d^{-1}$, $\frac{1}{2d}10^{-3} N \le B \le \frac{1}{d}10^{-3} N$ ($B$ odd).
- **Theorem 3.1 (`thm:truncated-model-area-law`):** $|\langle W_\ell \rangle_{\Lambda,\beta,N,B}| \le 2 N^{|\ell|/4 - 1} (10^3 d \beta)^{\mathrm{area}(\ell)}$.
- **Theorem 4.1 (`thm:area-law`):** $|\langle W_\ell \rangle_{\Lambda,\beta,N}| \le 2|\ell| N^{|\ell|/4 - 1} \alpha_{\mathrm{pub}}^{\mathrm{area}(\ell)}$ with $\alpha_{\mathrm{pub}} = 2 \times 10^{3d} \max(10^3 d \beta, \exp(-10^{-7} d^{-2} N))$.
- **Theorem 1.1 (`thm:area-law-main`):** Combines Theorem 4.1 with Osterwalder-Seiler (1978, Theorem 5.1) for $1 \le N < N_0^{\mathrm{pub}}(d)$ to obtain $|\langle W_\ell \rangle_{\Lambda,\beta,N}| \le C_{1,d} C_N^{|\ell|} \exp(-C_{2,d}\mathrm{area}(\ell))$ for all $N \ge 1$ and $\beta \le \beta_0(d)$.

---

## 3. Complete Proofs of Tightened Inequalities (`PROVED`)

Every parameter tuple $(d, \mathrm{form}, \theta_{12}, \theta_3, \theta_4, \rho, c_Q, \beta_0, B_{\min}, N_0, L_\eta, r_{\mathrm{net}}, e_{\mathrm{lo}}, u_{\mathrm{bad}})$ operates inside the exact Master Loop Equation framework of `arXiv:2505.16585` with $\lambda = N^{-1}$, $B$ an odd integer in $[\theta_{B,\min} N, \theta_{B,\max} N]$, $\theta_{B,\max} = \theta_{12} / m_d$, $\theta_{B,\min} = \frac{9}{10}\theta_{B,\max}$, $m_d = 2(d-1)$, $\Delta_d = 4(m_d - 1) = 8d - 12$, and $c_M = 2\Delta_d + 1 = 16d - 23$.

### 3.1 Lattice Geometry Invariants (`PROVED`, formalized in Lean 4)
Each lattice edge $e \in E_\Lambda^+$ belongs to $m_d = 2(d-1)$ positively oriented plaquettes (one for each of the $\pm$ directions along the $d-1$ axes orthogonal to $e$). Each plaquette $p \in \mathcal{P}_\Lambda^+$ has $4$ boundary edges, and on each boundary edge $p$ shares that edge with $m_d - 1 = 2d - 3$ other plaquettes in $\mathcal{P}_\Lambda^+$. Hence the plaquette adjacency graph $\mathcal{G} = (\mathcal{P}_\Lambda^+, \sim)$ has maximum degree at most
$$\Delta_d = 4(m_d - 1) = 8d - 12, \qquad c_M := 2\Delta_d + 1 = 16d - 23.$$
For all $d \ge 2$, this identity is proved in Lean 4 (`YmAreaLawLean.geom_invariants_exact` and `geom_invariants_verified`).

### 3.2 Odd-$B$ Existence and Threshold $N_0(d)$ (`PROVED`, verified in Lean 4)
Any interval $[a, b] \subset \mathbb{R}$ of length $b - a \ge 2$ contains at least one odd integer (since consecutive odd integers differ by $2$). Setting $a = \theta_{B,\min} N$ and $b = \theta_{B,\max} N$, for every $N \ge N_0$:
1. $b - a = (\theta_{B,\max} - \theta_{B,\min}) N \ge (\theta_{B,\max} - \theta_{B,\min}) N_0 \ge 2$, guaranteeing an odd integer $B \in [\theta_{B,\min} N, \theta_{B,\max} N]$.
2. $B \ge \theta_{B,\min} N \ge \theta_{B,\min} N_0 \ge B_{\min}$, so every monotonicity step in $B \ge B_{\min}$ holds for all $N \ge N_0$.

### 3.3 Exact Rational Truncated-Exponential Bounds (`PROVED`, verified in Lean 4)
Let $\eta_0 := 2\beta_0 / \theta_{B,\min}$. Whenever $\beta \le \beta_0$ and $B \ge \theta_{B,\min} N$, any real $|x| \le 2N\beta$ satisfies $|x| \le \eta_0 B$. In all eight configurations $\eta_0 < 1/2$, and $e \le e_{\mathrm{hi}} := 2718282/1000000$ holds by degree-$12$ rational Taylor enclosure of $\exp(1)$.

**Lemma A (Factorial and exponential enclosure).** For integer $n \ge 1$, $\Gamma(n+1) > n^n e^{-n}$ (since $e^n = \sum_{j \ge 0} n^j / \Gamma(j+1) > n^n / \Gamma(n+1)$). For rational $x \ge 0$ and integer $\mathrm{deg} \ge 0$ with $x < \mathrm{deg} + 2$, letting $s = \sum_{k=0}^{\mathrm{deg}} x^k / \Gamma(k+1)$ and $t = x^{\mathrm{deg}+1}/\Gamma(\mathrm{deg}+2)$,
$$s \le \exp(x) \le s + \frac{t}{1 - x / (\mathrm{deg} + 2)}.$$
*Proof.* Every omitted term $\frac{x^{\mathrm{deg}+1+m}}{\Gamma(\mathrm{deg}+2+m)}$ for $m \ge 0$ is bounded above by $t \cdot (x/(\mathrm{deg}+2))^m$, and summing the convergent geometric series yields the upper bound. The lower bound drops non-negative tail terms.

**Lemma B (Truncated tail and truncation-level bounds).** Set
$$\delta_\tau(B) := \frac{e\,\eta_0}{1 - \eta_0}\big(e^{1+\eta_0}\eta_0\big)^B.$$
For all $|x| \le \eta_0 B$:
1. $|\tau_B(x)| \le \frac{e\,\eta_0}{1-\eta_0}(e\eta_0)^B = \delta_\tau(B) e^{-\eta_0 B}$.
2. $\exp_B(x) \ge \exp(x) - |\tau_B(x)| \ge (1 - \delta_\tau(B)) e^{-\eta_0 B} > 0$, whence $|\tau_B(x)| \le \frac{\delta_\tau(B)}{1 - \delta_\tau(B)} \exp_B(x)$.
3. For all $0 \le k \le B$, $|\exp_k(x)| \le \rho^{-(B-k)} \exp_B(x)$ at $\rho = 9/10$:
   - *Subcase $0 \le k \le \lfloor B/2 \rfloor$:* Since $B$ is odd, $B - k \ge (B+1)/2$, while $|\exp_k(x)| \le \exp(|x|) \le e^{\eta_0 B}$. Thus $\rho^{B-k} |\exp_k(x)| \le \rho^{(B+1)/2} e^{\eta_0 B} \le (1-\delta_\tau(B)) e^{-\eta_0 B} \le \exp_B(x)$ whenever $(\rho e^{4\eta_0})^B \le (1 - \delta_\tau(B))^2 / \rho$, verified rationally at both $B_{\min}$ (Theorem 4.1) and $B_{\mathrm{trunc}} = \lfloor \theta_{B,\min} N_0^{\mathrm{trunc}} \rfloor = 18$ (Theorem 3.1), and monotone in $B \ge B_{\mathrm{trunc}}$ since $\rho e^{4\eta_0} < 1$.
   - *Subcase $\lfloor B/2 \rfloor < k < B$:* Here $k+1 \ge (B+3)/2 > B/2$, so every $j \ge k+1$ satisfies $|x|/(j+1) < 2\eta_0 < 1$, $\Gamma(j+1) > (j/e)^j > (B/(2e))^j$, and $B < 2j$. Summing the geometric tail gives $|\exp_k(x) - \exp_B(x)| \le \frac{(2e\eta_0)^{k+1}}{1 - 2\eta_0}$. Dividing by $\exp_B(x) \ge (1 - \delta_\tau(B)) e^{-\eta_0 B}$ and using $e^{\eta_0 B} < e^{2\eta_0 (k+1)}$ gives
   $$|\exp_k(x)| \le \left(1 + \frac{(2 e e^{2\eta_0} \eta_0)^{(B+3)/2}}{(1 - \delta_\tau(B))(1 - 2\eta_0)}\right)\exp_B(x) \le \rho^{-1}\exp_B(x) \le \rho^{-(B-k)}\exp_B(x),$$
   verified rationally at both $B_{\min}$ and $B_{\mathrm{trunc}} = 18$ and monotone in $B \ge B_{\mathrm{trunc}}$ since $2 e e^{2\eta_0} \eta_0 < 1$. (The case $k = B$ is immediate.)

### 3.4 Shared Edge-Budget Contraction (`PROVED`, verified in Lean 4)
Define $\Omega_B$ (for Theorem 3.1) and $\Omega$ (for Theorem 4.1) with edge-occurrence bound $\max_{e \in E_\Lambda^+} n_e(s, K) \le 1 + m_d B$ (matching Remark 4.6 of `arXiv:2505.16585`, since every rectangular loop $\ell$ is simple so $n_e(\ell, B) \le 1 + m_d B$, and every operation preserves or reduces $n_e$).

For any non-null string $s = (s_1,\dots,s_n)$ and designated good edge $\mathbf{e}$ in $s_1$ assigned to lattice edge $e$:
- Letting $k_i(e)$ be the number of occurrences of $e, e^{-1}$ in $s_i$, the number of splittings at $\mathbf{e}$ is at most $k_1(e) - 1$ and the number of mergers at $\mathbf{e}$ is at most $\sum_{i=2}^n k_i(e)$. Because $\lambda = N^{-1}$, each splitting contributes $\lambda = N^{-1}$ and each merger contributes $\lambda^{-1} N^{-2} = N^{-1}$. Summing both:
  $$|\mathbb{S}_\pm(s,\mathbf{e})|\lambda + |\mathbb{M}_\pm(s,\mathbf{e})|\lambda^{-1} N^{-2} \le \frac{(k_1(e)-1) + \sum_{i=2}^n k_i(e)}{N} \le \frac{n_e(s, K) - 1}{N} \le \frac{m_d B}{N} \le m_d \theta_{B,\max} = \theta_{12} = \frac{1}{4}.$$
- There are at most $2 m_d = 4(d-1)$ deformations (at most $m_d$ positive and $m_d$ negative), contributing $\frac{2 m_d \beta}{\lambda \gamma \rho N} = \frac{2 m_d \beta}{\gamma \rho} \le \theta_3$ whenever $\gamma \ge \gamma_0 := \frac{2 m_d \beta}{\theta_3 \rho}$ (with $\theta_3 = 1/5$ for Theorem 4.1 and $\theta_3^{\mathrm{trunc}} = 1/4$ for Theorem 3.1, where no revival occurs).
- For revival in Theorem 4.1 (`arXiv:2505.16585`, Proposition 4.11): since $K$ is already zeroed on $\partial Q$, any non-zero revival $J \le K$ supported on $\partial \tilde{Q}$ has support in $\partial(\tilde{Q} \setminus Q) = \partial(Q' \setminus Q)$, of cardinality at most $\Delta_d (|Q'| - |Q|)$. Since $\sum_{j_1,j_2 \ge 0} (N\beta)^{j_1+j_2} / (\Gamma(j_1+1)\Gamma(j_2+1)) = \exp(2N\beta)$, the revival sum is bounded by $\exp(2\Delta_d N\beta (|Q'|-|Q|)) \le \exp(\Delta_d \eta_0 B (|Q'|-|Q|))$. Combined with the norm weight $\exp(c_Q B |Q|)$ ($c_Q = 1/2$) and $|Q'| - |Q| \ge 1$, the revival contraction factor is at most $\exp(-(c_Q - \Delta_d \eta_0) B_{\min}) \le \theta_4 = 1/20$, verified by rational Taylor lower bound on $\exp((c_Q - \Delta_d\eta_0) B_{\min})$.

Summing the contraction contributions gives $\theta_{12} + \theta_3 + \theta_4 = 1/4 + 1/5 + 1/20 = 1/2$ (Theorem 4.1) and $1/4 + 1/4 = 1/2$ (Theorem 3.1), yielding $\|f\|_{\lambda,\gamma,\rho} \le 2 \|g\|_{\lambda,\gamma,\rho}$ and prefactor $C_{1,d} = 2$.

### 3.5 Terminal Boundary Decomposition and Plaquette Cost (`PROVED`)
Following `arXiv:2505.16585` Propositions 4.10 and 4.12 with exact degree $\Delta_d$ (`|\partial \tilde{Q}| \le \Delta_d |\tilde{Q}|`):
1. In Proposition 4.10 Case 2, assuming $|\mathrm{supp}(B-K) \cup Q \cup \tilde{Q}| \le \mathrm{area}(\ell) - \Delta_d M(P)$ yields $|\tilde{Q}| \ge \mathrm{area}(s)$ and $|\tilde{Q}| \le M(P)$, $|Q| \le M(P)$, so $\mathrm{area}(\ell) \le |\mathrm{supp}(B-K)| + (\Delta_d + 1) M(P)$.
2. In Case 3, $|\mathrm{supp}(B-K) \cup Q \cup \tilde{Q}| > \mathrm{area}(\ell) - \Delta_d M(P)$ produces a connected subset $Q' \subseteq Q \cup \tilde{Q}$ of size $|Q'| \le M(P)$ with $|\mathrm{supp}(B-K)| + M(P) \ge \mathrm{area}(\ell) - \Delta_d M(P)$, hence $|\mathrm{supp}(B-K)| + (\Delta_d + 1) M(P) \ge \mathrm{area}(\ell)$.
3. Cases 1 and 4 give $|\mathrm{supp}(B-K)| + M(P) \ge \mathrm{area}(\ell)$.
4. Subtracting $|\partial Q| \le \Delta_d |Q| \le \Delta_d M(P)$ across all cases yields for every $(s,K,Q) \in \partial_1\Omega$:
   $$|\mathrm{supp}(B-K) \setminus \partial Q| \ge \big(\mathrm{area}(\ell) - (2\Delta_d + 1) M(P)\big)_+ = \big(\mathrm{area}(\ell) - c_M M(P)\big)_+.$$

In Lemma 4.13 (`lemma:terminal-string-bound`), for each $p \in \partial Q$ ($|\partial Q| \le \Delta_d |Q| \le \Delta_d M(P)$), Lemma B(2) gives $|\exp_{K(p)}(x)| \le \frac{e^{2\eta_0 B}}{1 - \delta_\tau(B)} \exp_B(x)$. Together with $\exp(c_Q B |Q|) \le \exp(c_Q B M(P))$ and $|\tau_B(x)| \le \frac{e\eta_0}{(1-\eta_0)(1-\delta_\tau(B))}(e^{1+\eta_0}\eta_0)^B \exp_B(x)$ for each of the $M(P)$ plaquettes in $P_0$, the combined bad-plaquette cost per unit of $M(P) \ge 1$ is at most
$$\mathrm{pref}_{\mathrm{hi}} \cdot \exp(-r_{\mathrm{net}} B), \qquad \mathrm{pref}_{\mathrm{hi}} := \frac{e_{\mathrm{hi}}\eta_0}{(1-\eta_0)(1-\delta_\tau(B))^{\Delta_d + 1}},$$
where $r_{\mathrm{net}} = -\ln(e^{1+\eta_0}\eta_0) - c_Q - 2\Delta_d\eta_0$. Using the rational witness $L_\eta \le -\ln\eta_0$ (verified via $\mathrm{expUpper}(L_\eta, 25) \le 1/\eta_0$) and $r_{\mathrm{net},\mathrm{lo}} = L_\eta - 1 - \eta_0 - c_Q - 2\Delta_d\eta_0$, Lean 4 certifies $\mathrm{pref}_{\mathrm{hi}} < 1$ and $\mathrm{pref}_{\mathrm{hi}} \le u_{\mathrm{bad}}^{c_M} e_{\mathrm{lo}}^{B_{\min}}$ where $e_{\mathrm{lo}} \le \exp(r_{\mathrm{net},\mathrm{lo}})$ and $K_{\mathrm{eff}} u_{\mathrm{bad}} \le 1/2$. Therefore every $P \subseteq \mathcal{P}_\Lambda^+$ satisfies
$$\gamma_{\mathrm{good}}^{(\mathrm{area}(\ell) - c_M M(P))_+} \big(\mathrm{pref}_{\mathrm{hi}} e^{-r_{\mathrm{net}} B}\big)^{M(P)} \le \max(\gamma_{\mathrm{good}}, u_{\mathrm{bad}})^{\mathrm{area}(\ell)}.$$

### 3.6 Exact Disjoint-Event Connected Cluster Counting (`PROVED`)
Let $B(\ell) \subset \mathcal{P}_\Lambda^+$ be the set of plaquettes sharing an edge with $\ell$; since $\ell$ has $|\ell|$ edges and each edge lies in $m_d$ plaquettes, $|B(\ell)| \le m_d |\ell|$. On $\mathcal{G} = (\mathcal{P}_\Lambda^+, \sim)$ (max degree $\Delta_d$), assign i.i.d. $\mathrm{Bernoulli}(p)$ open/closed states $\omega \in \{0,1\}^{\mathcal{P}_\Lambda^+}$ with $p = 1/\Delta_d$. For any $\mathcal{C} \subseteq \mathcal{P}_\Lambda^+$ with $\mathcal{C} \cup \ell$ connected (every component meets $B(\ell)$) and $|\mathcal{C}| = m \le \mathrm{area}(\ell)$, let $E(\mathcal{C})$ be the event that the union of open connected components meeting $B(\ell)$ equals $\mathcal{C}$.

The events $\{E(\mathcal{C})\}$ are pairwise disjoint across all such $\mathcal{C}$ (including $\mathcal{C} = \varnothing$), because each configuration $\omega$ produces a unique union of open components touching $B(\ell)$. On $E(\mathcal{C})$:
- All $m$ plaquettes of $\mathcal{C}$ are open ($p^m$).
- All plaquettes in $\partial_{\mathcal{G}} \mathcal{C} \cup (B(\ell) \setminus \mathcal{C})$ are closed. If $\mathcal{C}$ has $k$ components $\mathcal{C}_1,\dots,\mathcal{C}_k$ of sizes $n_1,\dots,n_k$, a spanning tree in $\mathcal{C}_i$ uses $n_i - 1$ internal edges, leaving $|\partial_{\mathcal{G}} \mathcal{C}_i| \le (\Delta_d - 2)n_i + 2$, so $|\partial_{\mathcal{G}}\mathcal{C}| \le (\Delta_d - 2)m + 2k$. Each component $\mathcal{C}_i$ contains at least one plaquette of $B(\ell)$, so $|B(\ell) \setminus \mathcal{C}| \le |B(\ell)| - k$. Thus $|\partial_{\mathcal{G}}\mathcal{C} \cup (B(\ell)\setminus\mathcal{C})| \le (\Delta_d - 2)m + k + |B(\ell)| \le (\Delta_d - 1)m + m_d|\ell|$.

Hence $\mathbb{P}(E(\mathcal{C})) \ge p^m (1-p)^{(\Delta_d - 1)m + m_d |\ell|}$. At $p = 1/\Delta_d$, $p^{-1}(1-p)^{-(\Delta_d-1)} = \frac{\Delta_d^{\Delta_d}}{(\Delta_d-1)^{\Delta_d-1}} > 1$ and $(1-p)^{-m_d} = (\frac{\Delta_d}{\Delta_d-1})^{m_d} =: C_{\mathrm{perim}}(d)$. Since there are $2^m \le 2^{\mathrm{area}(\ell)}$ choices of $P_0 \subseteq \mathcal{C}$ and $m \le \mathrm{area}(\ell)$, summing over all disjoint events $E(\mathcal{C})$ with $|\mathcal{C}| \le \mathrm{area}(\ell)$ yields
$$\sum_{\substack{\mathcal{C} \subseteq \mathcal{P}_\Lambda^+,\, |\mathcal{C}| \le \mathrm{area}(\ell) \\ \mathcal{C} \cup \ell \text{ connected}}} 2^{|\mathcal{C}|} \le C_{\mathrm{perim}}(d)^{|\ell|} K_{\mathrm{comb}}(d)^{\mathrm{area}(\ell)}, \qquad K_{\mathrm{comb}}(d) := 2\frac{\Delta_d^{\Delta_d}}{(\Delta_d-1)^{\Delta_d-1}}.$$
For the perimeter-separated form, $C_{\mathrm{perim}}(d)^{|\ell|}$ remains explicit. The final display of the proof of Theorem 4.1 in `arXiv:2505.16585` uses $|\ell| \le \mathrm{area}(\ell)$, which holds when $(R-2)(L-2) \ge 4$; the `all_rect` form here instead uses $|\ell| = 2(R+L) \le 4RL = 4\,\mathrm{area}(\ell)$, valid for all $R, L \ge 1$, so $C_{\mathrm{perim}}(d)^{|\ell|} \le (C_{\mathrm{perim}}(d)^4)^{\mathrm{area}(\ell)}$ and $K_{\mathrm{eff}}(d) = K_{\mathrm{comb}}(d) C_{\mathrm{perim}}(d)^4$.

---

## 4. Verified Parameter Tables (`d = 2..5`) (`PROVED` / `COMPUTED`)

All values below are exact rationals or outward-rounded decimal bounds from `data/verified_constants.json` (`256`-bit `flint.arb` + exact `fractions.Fraction` + Lean 4.34.1 `VerifyAll.lean`). Upper bounds (`<=`) round strictly upward; lower bounds (`>=`) truncate strictly downward.

### 4.1 Primary Four-Dimensional Comparison (`d = 4`)

| Quantity (`d = 4`) | Published (`arXiv:2505.16585`) | Tightened `perim_sep` | Tightened `all_rect` | Gain (`perim_sep`) |
|---|---|---|---|---|
| $\beta_0(4)$ threshold | $2.5 \times 10^{-41}$ | `1/16000` ($6.25 \times 10^{-5}$) | `1/50000` ($2.00 \times 10^{-5}$) | $2.5 \times 10^{36}\times$ larger |
| $N_0(4)$ threshold | $10{,}485{,}760{,}000{,}000{,}000$ | $1{,}520$ | $1{,}360$ | $\ge 6{,}898{,}526{,}315{,}789.47\times$ smaller |
| $N_0^{\mathrm{trunc}}(4)$ (Thm 3.1) | $10{,}485{,}760{,}000{,}000{,}000$ | $480$ | $480$ | $\ge 2.18 \times 10^{13}\times$ smaller |
| Cluster base $K_{\mathrm{eff}}(4)$ | $2{,}000{,}000{,}000{,}000$ | $\le 106.001373065618$ | $\le 363.032046514983$ | $\approx 1.89 \times 10^{10}\times$ smaller |
| Perimeter factor $C_{\mathrm{perim}}(4)$ | $e^8$ (area-folded when $(R-2)(L-2) \ge 4$) | $\le 1.360374142000$ | absorbed (`^4` into $K_{\mathrm{eff}}$) | valid for all $R,L \ge 1$ |
| Good-plaquette $\alpha$ slope | $8 \times 10^{15}\beta$ | $\le 7066.758204374520\,\beta$ | $\le 24202.136434332192\,\beta$ | $\approx 1.13 \times 10^{12}\times$ smaller |
| Bad-plaquette exponent in $N$ | $6.25 \times 10^{-9} N$ | $\ge 0.003719922995\,N$ | $\ge 0.004847088498\,N$ | $\ge 5.95 \times 10^5\times$ larger |
| Truncated Thm 3.1 base | $4000\,\beta$ | $(160/3)\beta \le 53.333333333334\,\beta$ | $(160/3)\beta \le 53.333333333334\,\beta$ | $75\times$ smaller |

### 4.2 Full `d = 2..5` Certified Configurations (`perim_sep`, `all_rect`, and Truncated Theorem 3.1)

| `d` | Form | $\beta_0(d)$ | $N_0(d)$ | $N_0^{\mathrm{trunc}}(d)$ | $B_{\mathrm{trunc}}$ | $B_{\min}$ | $K_{\mathrm{eff}} \le$ | $C_{\mathrm{perim}} \le$ | $\alpha_{\mathrm{good}}(\beta_0) \le$ | $\alpha_{\mathrm{bad}}(N_0) \le$ | $r_{\mathrm{bad},N} \ge$ | Thm 3.1 slope $\le$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 | `perim_sep` | `1/1000` | 160 | 160 | 18 | 17 | 18.962962962963 | 1.777777777778 | 0.421399176955 | 0.154360488350 | 0.029622575513 | 17.777777777778 |
| 3 | `perim_sep` | `1/6000` | 658 | 320 | 18 | 37 | 62.500776285541 | 1.416296701046 | 0.462968713227 | 0.307119031258 | 0.007830607908 | 35.555555555556 |
| 4 | `perim_sep` | `1/16000` | 1520 | 480 | 18 | 57 | 106.001373065618 | 1.360374142000 | 0.441672387774 | 0.331053306317 | 0.003719922995 | 53.333333333334 |
| 5 | `perim_sep` | `1/30000` | 2667 | 640 | 18 | 75 | 149.497262757505 | 1.337685863325 | 0.442954852615 | 0.413421958605 | 0.002175788462 | 71.111111111112 |
| 2 | `all_rect` | `1/10000` | 160 | 160 | 18 | 13 | 189.415750760668 | 1.777777777778 | 0.420923890580 | 0.099723365204 | 0.060204889175 | 17.777777777778 |
| 3 | `all_rect` | `1/25000` | 552 | 320 | 18 | 31 | 251.479382756449 | 1.416296701046 | 0.447074458234 | 0.398687423060 | 0.011294953042 | 35.555555555556 |
| 4 | `all_rect` | `1/50000` | 1360 | 480 | 18 | 51 | 363.032046514983 | 1.360374142000 | 0.484042728687 | 0.431692954769 | 0.004847088498 | 53.333333333334 |
| 5 | `all_rect` | `1/90000` | 2525 | 640 | 18 | 71 | 478.684969256222 | 1.337685863325 | 0.472775278278 | 0.402515160722 | 0.002762311338 | 71.111111111112 |

**Exact Tightened Statements (`CONDITIONAL` on the MLE / trajectory framework of `arXiv:2505.16585`):**
For every $d \in \{2, 3, 4, 5\}$ and any rectangular loop $\ell \subset \Lambda$ ($R, L \ge 1$):
- **Truncated model (Theorem 3.1):** For $\beta \le \beta_0(d)$ and $N \ge N_0^{\mathrm{trunc}}(d)$ with odd $B \in [\theta_{B,\min} N, \theta_{B,\max} N]$, $|\langle W_\ell \rangle_{\Lambda,\beta,N,B}| \le 2 N^{|\ell|/4 - 1} \big(\frac{160}{9}(d-1)\beta\big)^{\mathrm{area}(\ell)}$.
- **Original model, perimeter-separated (Theorem 4.1):** For $\beta \le \beta_0(d)$ and $N \ge N_0(d)$,
  $$|\langle W_\ell \rangle_{\Lambda,\beta,N}| \le 2 N^{|\ell|/4 - 1} C_{\mathrm{perim}}(d)^{|\ell|} \max\big(s_{\mathrm{good}}^{\mathrm{perim}}(d)\,\beta,\; c_{\mathrm{bad}}(d, N)\big)^{\mathrm{area}(\ell)} \le 2 N^{|\ell|/4 - 1} C_{\mathrm{perim}}(d)^{|\ell|} 2^{-\mathrm{area}(\ell)}.$$
- **Original model, all-rectangles pure-area (Theorem 4.1):** For $\beta \le \beta_0^{\mathrm{rect}}(d)$ and $N \ge N_0^{\mathrm{rect}}(d)$,
  $$|\langle W_\ell \rangle_{\Lambda,\beta,N}| \le 2 N^{|\ell|/4 - 1} \max\big(s_{\mathrm{good}}^{\mathrm{rect}}(d)\,\beta,\; c_{\mathrm{bad}}^{\mathrm{rect}}(d, N)\big)^{\mathrm{area}(\ell)} \le 2 N^{|\ell|/4 - 1} 2^{-\mathrm{area}(\ell)}.$$
  Here $c_{\mathrm{bad}}(d,N) \le \alpha_{\mathrm{bad}}(N_0) \le 1/2$ and $c_{\mathrm{bad}}(d,N) \le K_{\mathrm{eff}}(d) \exp(-r_{\mathrm{bad},N} N)$ for all $N \ge N_0(d)$.

---

## 5. Formal-to-Informal Scope and Bridge Table

| Component | Status | Formalization / Tooling | Exact Axioms / Scope |
|---|---|---|---|
| Lattice geometry invariants ($\Delta_d = 8d - 12$, $c_M = 16d - 23$ for all $d \ge 2$) | `PROVED` | Lean 4.34.1 `YmAreaLawLean.geom_invariants_exact`, `geom_invariants_verified` | `[propext]` |
| All 8 parameter inequality chains ($\theta$-budget, odd-$B$ existence, $K_{\mathrm{eff}}$, $\alpha_{\mathrm{good}} \le 1/2$, Taylor $\exp$ bounds, subcases A/B at $B_{\min}$ and $B_{\mathrm{trunc}} = 18$, revival $\le \theta_4$, bad-cluster decay $\le 1/2$, Thm 3.1 check) | `PROVED` | Lean 4.34.1 `cert_d2_perim_ok` .. `cert_d5_allrect_ok`, `cert_d2_perim_trunc_b3_ok` .. `cert_d5_allrect_trunc_b3_ok`, `all_ym_arealaw_certs_ok`, `all_ym_trunc_b3_certs_ok` (`AreaLawChecker.lean`, `VerifyAll.lean`) | `[propext]` (zero `Quot.sound`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Classical.choice`; B3+ pinned 20 targets + 58 helpers, `trustLevel = 0`) |
| Pure stdlib exact rational + Taylor enclosure of all 8 configs | `COMPUTED` | `scripts/verify_bundle.py` Stage 2 (`--exact-stdlib`) | Python 3 stdlib `fractions.Fraction` only, zero writes |
| Outward 256-bit interval check for $\ln\eta_0$, $\delta_\tau$, $\alpha_{\mathrm{bad}}(N_0) < 1/2$, $r_{\mathrm{bad},N}$ | `COMPUTED` | `scripts/verify_bundle.py` Stage 3 (`flint.arb` `prec = 256`) | Skipped only under `--exact-stdlib` |
| Paper proofs of Sections 3.1-3.6 (disjoint cluster events, edge budget, revival boundary, `all_rect` bound for `R,L >= 1`) | `PROVED` (paper) | Section 3 of this manuscript | Unformalized in Lean 4; checked by dual Python/Lean arithmetic |
| MLE / string-trajectory / surface-exploration framework (`arXiv:2505.16585` Sec. 2-4) | `CITED` | Cao-Nissim-Sheffield (`arXiv:2505.16585`) | Not formalized in Lean 4; theorem claims are `CONDITIONAL` on this structural bridge |
| Osterwalder-Seiler crossover for $1 \le N < N_0(d)$ (`arXiv:2505.16585` Thm 1.1) | `CITED` / `OPEN` | Osterwalder-Seiler (1978, Thm 5.1) | External theorem for $1 \le N < N_0(d)$; explicit constants for $1 \le N < N_0(d)$ remain `OPEN` |

---

## 6. Explicit OPEN Walls and Non-Goals (`OPEN`)

1. **Unformalized Structural MLE / Trajectory Bridge (`OPEN`):** Lean 4 certifies the entire finite algebraic and rational Taylor chain (`verifyDimCert`, `verifyTruncB3Cert`, `verifyLemmaB3At`, and `geom_invariants_exact`) at `trustLevel = 0`, while the Haar-measure Master Loop Equation, string-trajectory exploration, and Banach fixed-point setup of `arXiv:2505.16585` remain paper proofs (`CITED` / `CONDITIONAL`) not yet mechanized in Lean 4.
2. **Gauge Group Scope (`OPEN`):** Both `arXiv:2505.16585` and the tightened thresholds here apply strictly to $G = \mathrm{U}(N)$ on finite lattices $\Lambda = [-L, L]^d \subset \mathbb{Z}^d$, $d \ge 2$, and rectangular loops $\ell$. Extending explicit tightened constants to $\mathrm{SU}(N)$ and $\mathrm{SO}(N)$ (noted as expected in Remark 1.2(5) of `arXiv:2505.16585`) remains `OPEN`.
3. **Osterwalder-Seiler Crossover Below $N_0(d)$ (`OPEN`):** For $1 \le N < N_0(d)$ (e.g. $1 \le N \le 1519$ in $d = 4$ `perim_sep`, including physical $\mathrm{U}(3)$), Theorem 1.1 still invokes Osterwalder-Seiler (1978, Theorem 5.1) without explicit tightened thresholds. Extending the contraction argument to larger $\beta$ (compare `arXiv:2509.04688`, which covers $\beta < c_d N$ dynamically with an $N$-decaying string tension) also remains `OPEN`.
4. **Clay Millennium Non-Goal (`OPEN`):** Nothing in this deposit establishes or refutes the Clay Yang–Mills Existence and Mass Gap Millennium Problem.

---

## 7. Planted Negative Controls (`COMPUTED` / `PROVED`)

The offline verifier (`scripts/verify_bundle.py`) and Lean 4 suite (`lean/PlantedFault.lean`) enforce fail-closed rejection on explicit adversarial faults, asserting both non-zero exit code and exact error reason tags:

| ID | Fault Type | Mutation Planted | Expected Failure Tag / Pattern | Exit |
|---|---|---|---|---|
| `PY-NC1` | `contraction_budget` | $\theta_3 = 3/10$ ($\sum \theta = 3/5 > 1/2$) | `FAULT:CONTRACTION_BUDGET_EXCEEDED` | 1 (sub-check 2) |
| `PY-NC2` | `beta_too_large` | $\beta_0(4)$ tripled (`3/16000`) | `FAULT:ALPHA_GOOD_EXCEEDS_HALF` | 1 (sub-check 2) |
| `PY-NC3` | `N0_too_small_for_odd_B` | $N_0(4) = 100$ (interval width $< 2$) | `FAULT:ODD_B_INTERVAL_TOO_NARROW` | 1 (sub-check 2) |
| `PY-NC4` | `cluster_cM_too_small` | $c_M = 10 < 2\Delta_4 + 1 = 41$ | `FAULT:CLUSTER_CM_UNDERCOUNT` | 1 (sub-check 2) |
| `PY-NC5` | `revival_cQ_too_small` | $c_Q = 1/100$ (revival $> \theta_4$) | `FAULT:REVIVAL_CONTRACTION_FAILED` | 1 (sub-check 2) |
| `PY-NC6` | `tampered_sha256_manifest` | Mutate 1 byte of `data/verified_constants.json` | `FAULT:SHA256_MISMATCH` | 1 |
| `PY-NC7` | `tampered_parity_number` | Replace `1/16000` with `1/15999` in memory | `FAULT:PARITY_MISMATCH` | 1 |
| `PY-NC8` | `hygiene_violation_or_assert` | Inject banned word or Python AST `assert` | `FAULT:HYGIENE_OR_AST_VIOLATION` | 1 |
| `PY-NC9` | `B_trunc_or_N0_trunc_invalid` | $N_0^{\mathrm{trunc}}(4) = 400$, $B_{\mathrm{trunc}} = 15$ | `FAULT:TRUNC_B_OR_N0_INVALID` | 1 (sub-check 2) |
| `LEAN-NC1` | `plantedBadD4` (`PlantedFault.lean`) | $\beta_0 = 1/5000$ in $d = 4$ | ``Tactic `decide` proved that the proposition ... is false`` | 1 |
| `LEAN-NC2` | `plantedBadBudgetD4` (`PlantedFault.lean`) | $\theta_3 = 3/10$ in $d = 4$ | ``Tactic `decide` proved that the proposition ... is false`` | 1 |
| `LEAN-NC3` | `plantedBadTruncN0D4` (`PlantedFault.lean`) | $N_0^{\mathrm{trunc}} = 400$, $B_{\mathrm{trunc}} = 15$ in $d = 4$ | ``Tactic `decide` proved that the proposition ... is false`` | 1 |
| `LEAN-B4` | Invalid `--lean` path | Non-existent `--lean` executable | `FAULT:INVALID_LEAN_BINARY` | 1 |

---

## 8. References (`CITED`)

1. Sky Cao, Ron Nissim, and Scott Sheffield, *Expanded regimes of area law for lattice Yang-Mills theories*, `arXiv:2505.16585` (2025).
2. Konrad Osterwalder and Erhard Seiler, *Gauge field theories on a lattice*, Annals of Physics 110 (1978), 440-471, `doi:10.1016/0003-4916(78)90039-8`.
3. Sky Cao, Ron Nissim, and Scott Sheffield, *Dynamical approach to area law for lattice Yang-Mills*, `arXiv:2509.04688` (2025).
4. Sky Cao, Minjae Park, and Scott Sheffield, *Random surfaces and lattice Yang-Mills*, `arXiv:2307.06790` (2023).
5. Sourav Chatterjee, *Rigorous solution of strongly coupled SO(N) lattice gauge theory in the large N limit*, Communications in Mathematical Physics 366 (2019), 203-268, `doi:10.1007/s00220-019-03353-3`.
6. Hao Shen, Scott A. Smith, and Rongchan Zhu, *A new derivation of the finite N master loop equation for lattice Yang-Mills*, Electronic Journal of Probability 29 (2024), Paper No. 29, `doi:10.1214/24-ejp1090`.
7. Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A Nonasymptotic Theory of Independence*, Oxford University Press (2013), `doi:10.1093/acprof:oso/9780199535255.001.0001`.
