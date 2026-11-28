# Exact Eventual Multi-Port Routing in Open Quantum Networks: Algebraic Observability Criteria, Multi-Port Dissipativity, and a 21.5-Million-Configuration Static-Ladder Zero-Capacity Census

**Author:** Sonny  
**Primary Tracks:** Quantum Physics (`quant-ph`), Mathematical Physics (`math-ph`), Logic in Computer Science (`cs.LO`)  
**Verification Standard:** GCY-2 (`gcy-p69-quantum-network-routing-v1`, Version 1.0.0) — standalone zero-Mathlib Lean 4.34.1 (`Kernel.Environment.replay`, `trustLevel = 0`, `619` replayed constants across `1` zero-Mathlib module, `27` cryptographically pinned target declarations, `206` pinned transitive local helper definitions, `0 Classical.choice`, `0 sorry`, `0 native_decide`), `4/4` compiler-refuted planted Lean controls, `7/7` isolated planted Python negative controls, and full-scope pure Python 3 stdlib exact replay of all `80,843` dual-prime pair certificates covering `21,518,402` labelled static-ladder configurations (`--exact-stdlib`).

---

## Abstract

We investigate exact eventual multi-port routing in finite-dimensional one-excitation open quantum networks with Hermitian network Hamiltonians $H_0$ (storage) and $H_C$ (release after cutting a rung key $C$), $m$ distinct site catchers $w_j$ with positive absorption rates $\gamma_j > 0$, and effective non-Hermitian generator $G_C = -i H_C - \frac{1}{2} \sum_{j=1}^m \gamma_j |w_j\rangle\langle w_j|$. Defining eventual port capture $q_j(x) = \gamma_j \int_0^\infty |\langle w_j, e^{t G_C} x\rangle|^2\,dt$ and capture matrix $Q_{jl} = q_j(x_l)$ for normalized parked states $x_l \in D_0$, exact distinct-destination routing requires $Q = I_m$.

1. **Exact Multi-Port Routing Equivalence, Pair-Exclusion Invariance & Cayley–Hamilton Reduction (`PROVED`, `trustLevel = 0`):** In `lean/QuantumRoutingCertified.lean` (zero Mathlib, `0 Classical.choice`), we prove that $Q = I_m$ holds if and only if every parked unit state $x_l$ lies in $E_l = D_0 \cap U_l \cap K_C$, where $U_l = \bigcap_{j \neq l} U(G_C, \varphi_j)$ is the wrong-port invisible subspace and $K_C$ is the post-key bright subspace; distinct routing subspaces intersect only at $0$ and are mutually orthogonal under output inner-product balance; adding rank-one or arbitrary simultaneous wrong-port damping leaves joint invisibility unchanged (justifying pair-exclusion lifting to arbitrary catcher supersets); and any monic degree-$N$ annihilating polynomial reduces infinite output moments to $k < N$. We also formalize the refuted brightness-only shortcut (`halfSplit_planted_shortcut_fails`), passive one-excitation symmetric copy and nonorthogonal overlap obstructions, disconnected two-dimer positive routing and connected three-path full-rank controls, and exact symmetry certification of the eight-rung twisted balanced code splitter.
2. **Multi-Port Dissipativity & Analytic Dynamics Bridge (`PROVED` algebraic core in Lean `trustLevel = 0`; continuous-time multi-port Mathlib instantiation `OPEN`):** We formalize the multi-port algebraic core generalizing single-sink compactness dynamics (`bridge_multiport_dark_of_gen_orth`, `bridge_multiport_re_inner_gen`, `bridge_multiport_dissipative_nonpos`, and `bridge_discrete_telescoping_balance` over arbitrary `OrderedCommRingCore R` and `ComplexPair R`), and present the complete finite-dimensional continuous-time analytic proof in Section 3 extending the single-sink compactness contraction method without Jordan-block expansions. Machine-checked continuous-time improper-integral instantiation of `CaptureModel` in Mathlib for $m \ge 2$ ports remains explicitly `OPEN` in this standalone zero-Mathlib deposit.
3. **Exhaustive `21,518,402`-Configuration Static Unit-Coupling Zero-Capacity Census (`COMPUTED` + soundness `PROVED`):** Over all twisted and untwisted ring ladders with $n = 3, \dots, 16$ rungs, all `1`-, `2`-, and `3`-rung removal keys, and all placements of `2` or `3` always-on site catchers at rate $\gamma = 2$ (`2,209,690` two-catcher plus `19,308,712` three-catcher configurations, `21,518,402` total), exact symmetry reduction yields `80,843` ordered-pair representatives: `61,388` certified by full-rank modular minors over Gaussian-integer homomorphisms at primes `p_1 = 1,000,033` (`i_1 = 350,504`) and `p_2 = 1,000,081` (`i_2 = 111,009`), `19,453` certified by coinciding modular rank lower bounds and exact rational $H_C$-invariant port-zero kernel bases (all denominators dividing `60`), and `2` exceptional $n = 3$ untwisted all-rung-cut representatives closed unconditionally by the Lean-checked integer polynomial identity $5 H_C = -5 I_6 + 14 H_0 + 3 H_0^2 - 2 H_0^3$. Across this entire finite menu, the exact distinct-destination routing capacity is `0`.

Non-unit or weighted couplings, unequal rates, time-dependent or switched controls, general noisy channels, multi-excitation states, $n > 16$ or key sizes $k > 3$, and physical hardware realizations remain strictly outside scope (`OPEN`).

---

## 1. Prior Foundations & Positioning (`CITED`)

No priority claim is made for Kalman–Hautus observability, open-quantum-walk dark subspaces, flat-band compact localized storage, or quantum no-cloning theorems. This deposit stands directly on established control theory, quantum transport, and quantum cloning foundations:

- **Observability & Krylov Subspace Foundations (`CITED`):** C. Lanczos (1950) [1] introduced Krylov subspace iterations; R. E. Kalman (1960) [2] and M. L. J. Hautus (1969) [3] established finite-dimensional observability criteria characterizing invisible subspaces as maximal invariant subspaces inside measurement kernels.
- **Quantum No-Cloning & Splitting Boundaries (`CITED`):** W. K. Wootters and W. H. Zurek (1982) [4] and D. Dieks (1982) [5] proved exact deterministic cloning of arbitrary unknown states is excluded by linearity; V. Bužek and M. Hillery (1996) [6] and D. Bruß et al. (1998) [7] established the `5/6` optimal symmetric 1-to-2 qubit-cloning fidelity with ancillary resources; L.-M. Duan and G.-C. Guo (1998) [8] characterized probabilistic exact cloning of linearly independent states.
- **Quantum Network Transport, Routing & Dark-Subspace Storage (`CITED`):** M. Christandl, N. Datta, A. Ekert, and A. J. Landahl (2004) [9] constructed fixed engineered spin networks achieving perfect state transfer; D. Burgarth and V. Giovannetti (2007) [10] analyzed algebraic controllability and observability on quantum spin networks; F. Caruso et al. (2009) [11] linked invariant dark subspaces to incomplete absorption in open quantum networks; C. Chudzicki and F. W. Strauch (2010) [12] and P. J. Pemberton-Ross and A. Kay (2011) [13] established multi-state quantum routing protocols on controlled spin networks; L. Novo et al. (2015) [14] formalized Krylov dimensionality reduction for continuous-time quantum walks; M. Röntgen et al. (2019) [15] analyzed local-symmetry compact localized storage and controlled transfer; F. Thiel et al. (2020) [16] characterized dark-state detection limits; S. Cavazzoni et al. (2022) [17] studied graph perturbations achieving unit transport efficiency; and C. Danieli, H. Liu, R. A. Römer, and R. A. Vicencio (2026) [18] established flat-band quantum storage and localized-gate release (`Phys. Rev. Lett. 136, 066302`, `arXiv:2508.01846`).
- **Distinct Scope of This Deposit (Bounded Comparison):** Rather than duplicating single-sink capture tables, diamond-chain formulas, or `[[4, 1, 2]]` erasure codes, this deposit delivers a **standalone zero-Mathlib Lean 4.34.1 (`trustLevel = 0`, `0 Classical.choice`, `B3+`)** formalization of the multi-port routing equivalence, multi-port damping invariance, multi-port dissipativity algebraic core, and finite-certificate soundness theorems, paired with an offline pure-Python stdlib replayer certifying all `80,843` dual-prime pair certificates across `21,518,402` labelled static unit-coupling ring-ladder configurations.

---

## 2. Formal-to-Informal Bridge & Non-Goals

Every claim in this deposit carries an explicit evidence tag (`PROVED`, `COMPUTED`, `CITED`, or `OPEN`). The table below lists all `27` standalone zero-Mathlib Lean 4.34.1 target theorems and their exact kernel axiom profiles; `scripts/verify_bundle.py` cross-checks every row 1-to-1 against both the leading docstring header of `lean/QuantumRoutingCertified.lean` and live `lean/CheckReplay.lean` `DECL_OK` output.

### 2.1 Standalone Zero-Mathlib Lean 4.34.1 Targets (`PROVED`, `trustLevel = 0`, `0 Classical.choice`)

The single zero-Mathlib module `lean/QuantumRoutingCertified.lean` compiles offline under Lean 4.34.1 (`-DwarningAsError=true`, `0` warnings, `0` errors) and replays all `619` local constants onto clean `Std` via `lean/CheckReplay.lean` at `trustLevel = 0` (`27/27` pinned canonical `Expr` theorem types, `206/206` pinned transitive local helper definitions, `8` targets axiom-free `[]`, `9` targets `[propext]`, `10` targets `[Quot.sound, propext]`, `0` custom axioms, `0` `opaque`, `0` `unsafe`, `0 Classical.choice`).

| Module | Target Declaration | Axioms | Formal Scope (`PROVED`) |
| --- | --- | --- | --- |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.invisible_add_damping` | `[propext]` | Rank-one port damping leaves that port's own invisible subspace unchanged |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.jointInvisible_add_feedback` | `[propext]` | Arbitrary linear feedback vanishing on common port kernel preserves joint invisibility |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.jointInvisible_add_port_damping` | `[Quot.sound, propext]` | Simultaneous multi-port damping preserves joint invisibility (pair-exclusion superset lifting) |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.invisibleUpTo_eq_invisible_of_monic` | `[propext]` | Cayley–Hamilton reduction: monic degree-`N` polynomial relation reduces all moments to `k < N` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.column_iff` | `[propext]` | Single-column routing equivalence: unit state captures `1` at port `l`, `0` elsewhere iff bright and wrong-port invisible |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.captureIsIdentity_iff` | `[propext]` | Multi-port exact routing equivalence: `Q = I_m` iff every parked unit state `x_l` lies in `E_l = D_0 cap U_l cap K_C` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.captureIsIdentity_iff_finite_moments` | `[propext]` | Finite-moment form of exact routing equivalence (`k < N`) under monic annihilation |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.routingSpace_disjoint` | `[]` | Distinct routing subspaces `E_l` and `E_r` (`l != r`) intersect only at `0` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.routingSpace_orthogonal_of_output_balance` | `[]` | Output inner-product balance forces mutual orthogonality of distinct routing subspaces |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.routes_iff_diagonal_and_no_cross` | `[propext]` | Capture matrix `Q = I_m` iff all diagonal entries equal `1` and all off-diagonal entries equal `0` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.route_from_balance` | `[propext]` | Balance plus zero crosstalk and zero residual imply `Q = I_m` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.bridge_multiport_dark_of_gen_orth` | `[Quot.sound, propext]` | Multi-port `Bridge` induction: generator-invisible states satisfy `G^k z = (-i)^k A^k z` and `phi_j (A^k z) = 0` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.bridge_multiport_re_inner_gen` | `[Quot.sound, propext]` | Multi-port dissipativity identity: `Re <v, G_multi v> = -sum_j gamma_j |<w_j, v>|^2` for symmetric `A` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.bridge_multiport_dissipative_nonpos` | `[Quot.sound, propext]` | Nonpositivity `Re <v, G_multi v> <= 0` for `gamma_j >= 0`, with zero equality characterization |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.bridge_discrete_telescoping_balance` | `[]` | Discrete telescoping norm conservation and dark-floor capture upper bound |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.gaussInt_modP_add` | `[Quot.sound, propext]` | Additive homomorphism property of modular Gaussian-integer reduction `Z[i] -> Z/pZ` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.gaussInt_modP_mul` | `[Quot.sound, propext]` | Multiplicative homomorphism property when `im^2 + 1 = 0 (mod p)` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.gaussInt_nonzero_of_modP_nonzero` | `[propext]` | Nonzero modular image certifies nonzero Gaussian integer (complex minor rank lower bound) |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.census_primes_i_square_valid` | `[]` | Kernel verification of `350504^2 + 1 = 0 (mod 1000033)` and `111009^2 + 1 = 0 (mod 1000081)` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.rational_invariant_basis_sound` | `[Quot.sound, propext]` | Cleared-denominator `s H B = B T`, port-zero rows, and free-block `s I_d` certify `d` independent common-dark vectors |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.exceptional_n3_poly_identity` | `[]` | Kernel verification of `5 H_C = -5 I_6 + 14 H_0 + 3 H_0^2 - 2 H_0^3` for `n = 3` untwisted all-rung cut |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.poly_invariance_preserves_dark` | `[]` | Any scaled cubic polynomial relation `c H_C = p(H_0)` preserves every `H_0`-invariant port-zero subspace under `H_C` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.halfSplit_planted_shortcut_fails` | `[]` | Refutation of brightness-only shortcut: two identical half-splitting ports cannot satisfy `Q = I_2` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.passive_copy_and_overlap_obstruction` | `[Quot.sound, propext]` | Passive one-excitation symmetric fidelity bound `2 f <= cap` and overlap obstruction `0 < p < q -> p q != p^2` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.positive_dimer_and_connected_path_controls` | `[Quot.sound, propext]` | Disconnected two-dimer positive routing control and connected 3-path full-rank Gaussian-integer determinant witness |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.stepH0_16_eq_matVecInt` | `[Quot.sound, propext]` | Exact equivalence between strict 16-site step recurrence and full `16 x 16` matrix-vector product `H0_n8_twisted` |
| `QuantumRoutingCertified.lean` | `QuantumRoutingCertified.balanced_splitter_n8_certified` | `[]` | Exact `n = 8` twisted balanced code splitter: orthogonality, `16`-moment parking, and rail-exchange port swap `4 <-> 12` |

### 2.2 Bridge to Continuous-Time Analysis, Python Census Replay & Non-Goals

| Layer | Location | Status | Exact Bridge & Scope Boundary |
| --- | --- | --- | --- |
| Standalone zero-Mathlib Lean 4.34.1 | `lean/QuantumRoutingCertified.lean` | `PROVED` (replayed offline) | Complete formal proof of all `27` algebraic observability, pair-exclusion, multi-port dissipativity, Cayley–Hamilton, modular/rational soundness, `n = 3` polynomial closure, and finite witness theorems (`619` constants, `206` pinned local helpers, `0 Classical.choice`). |
| Continuous-time analytic dynamics bridge | Section 3 (paper proof); archival Mathlib 1-sink `Bridge.lean` not bundled here | `PROVED` on paper; Mathlib multi-port `CaptureModel` instantiation `OPEN` | Section 3 gives the full finite-dimensional proof discharging `CaptureModel` for $m \ge 1$ ports via unit-sphere compactness without Jordan blocks, generalizing the unbundled archival Mathlib single-sink `Bridge.lean` file. Machine-checked continuous-time improper-integral instantiation in Mathlib for $m \ge 2$ ports is NOT claimed as compiled in this zero-Mathlib deposit and remains `OPEN`. |
| Pure-Python 3 stdlib census replayer | `scripts/verify_bundle.py`, `data/pair_certificates.jsonl`, `data/census_summary.json` | `COMPUTED` (replayed offline) | Replays 100% of all `80,843` pair representatives (`61,388` full-rank modular minors, `19,453` exact cleared-denominator rational invariant kernels, `2` exceptional `n = 3` polynomial closures), verifies exact automorphism groups and disjoint orbit partitions covering all `21,518,402` labelled configurations, and rejects `7/7` isolated planted Python controls. |
| Extended controls, larger sizes, noise & hardware | Section 5 | `OPEN` (non-goals) | Static non-unit/weighted couplings, unequal rates, time-dependent or switched gates, arbitrary ladder sizes $n > 16$, key sizes $k > 3$, general noisy open-system channels, multi-excitation states, and physical device realizations remain strictly `OPEN`. |

---

## 3. Exact Multi-Port Routing Criterion & Continuous-Time Analytic Bridge (`PROVED` on Paper; Algebraic Core `PROVED` in Lean)

Let $\mathcal{H} \cong \mathbb{C}^N$ be the finite-dimensional one-excitation Hilbert space, $H_0 = H_0^*$ the pre-key Hermitian Hamiltonian, $H_C = H_C^*$ the post-key Hermitian Hamiltonian, and $w_1, \dots, w_m \in \mathcal{H}$ distinct site catchers with positive absorption rates $\gamma_j > 0$. Define the port matrix $W = (\sqrt{\gamma_1} w_1, \dots, \sqrt{\gamma_m} w_m)$ and effective non-Hermitian generator

$$G_C = -i H_C - \frac{1}{2} W W^* = -i H_C - \frac{1}{2} \sum_{j=1}^m \gamma_j |w_j\rangle\langle w_j|.$$

Let $K_0 = \operatorname{span}\{H_0^k w_j : 0 \le k < N,\; 1 \le j \le m\}$ and $D_0 = K_0^\perp$ be the pre-key bright and dark subspaces, and define $K_C, D_C = K_C^\perp$ identically for $H_C$. For an initial state $x \in \mathcal{H}$, let $\psi(t) = e^{t G_C} x$ and define eventual port capture and residual survival by

$$q_j(x) = \gamma_j \int_0^\infty |\langle w_j, e^{t G_C} x\rangle|^2\,dt, \qquad \operatorname{res}(x) = \lim_{t \to \infty} \|e^{t G_C} x\|^2.$$

### 3.1 Continuous-Time Multi-Port Compactness Bridge (`PROVED` on Paper; Mathlib Multi-Port Instantiation `OPEN`)

1. **Invariant Reduction & Dissipativity:** Because $H_C$ is Hermitian, both $K_C$ and $D_C = K_C^\perp$ are $H_C$-invariant; every $y \in D_C$ satisfies $\langle w_j, y\rangle = 0$ for all $j$, so $G_C y = -i H_C y \in D_C$, and $\|e^{t G_C} y\| = \|y\|$ for all $t \ge 0$. Conversely, $G_C$ maps $K_C$ into $K_C$. Along any trajectory $\psi(t) = e^{t G_C} x$,
   $$\frac{d}{dt} \|\psi(t)\|^2 = 2 \operatorname{Re}\langle \psi(t), G_C \psi(t)\rangle = -\sum_{j=1}^m \gamma_j |\langle w_j, \psi(t)\rangle|^2 \le 0,$$
   whose exact multi-port algebraic identity is formalized in Lean (`bridge_multiport_re_inner_gen`, `bridge_multiport_dissipative_nonpos`).
2. **Strict Unit-Time Contraction on $K_C$ Without Jordan Blocks:** For any nonzero $x \in K_C$, suppose $\|e^{G_C} x\| = \|x\|$. Monotonicity forces $\|\psi(u)\|^2$ to be constant on $[0, 1]$, hence its derivative vanishes on $(0, 1)$, so $\gamma_j |\langle w_j, e^{u G_C} x\rangle|^2 = 0$ and $\langle w_j, e^{u G_C} x\rangle = 0$ for every $j$ and $u \in (0, 1)$. Differentiating repeatedly at $u = 1/2$ gives $\langle w_j, G_C^k z\rangle = 0$ for all $j, k \ge 0$ at $z = e^{(1/2) G_C} x \in K_C$. By the Lean-proved multi-port induction (`bridge_multiport_dark_of_gen_orth`), $\langle w_j, H_C^k z\rangle = 0$ for all $j, k$, placing $z \in D_C \cap K_C = \{0\}$, which contradicts invertibility of $e^{(1/2) G_C}$ and $x \neq 0$. Thus $\|e^{G_C} x\| < \|x\|$ for every nonzero $x \in K_C$.
3. **Uniform Geometric Decay & Improper-Integral Balance:** Because $K_C \cap S(\mathcal{H})$ is compact in finite dimension, $c = \sup_{x \in K_C, \|x\|=1} \|e^{G_C} x\| < 1$. Hence $\|e^{t G_C} x\| \le c^{\lfloor t \rfloor} \|x\| \to 0$ exponentially on $K_C$, yielding $\operatorname{res}(x) = \|P_{D_C} x\|^2$ (so $\operatorname{res}(x) = 0 \iff x \in K_C$), absolute integrability on $[0, \infty)$, and by the fundamental theorem of calculus
   $$\sum_{j=1}^m q_j(x) + \operatorname{res}(x) = \|x\|^2.$$
4. **Zero-Capture Analytic Equivalence:** Since the integrand $|\langle w_j, e^{t G_C} x\rangle|^2$ is continuous and nonnegative, $q_j(x) = 0$ iff $\langle w_j, e^{t G_C} x\rangle = 0$ for all $t \ge 0$. Real-analyticity of $t \mapsto e^{t G_C} x$ makes this equivalent to $\langle w_j, G_C^k x\rangle = 0$ for all $k \ge 0$, which Cayley–Hamilton (`invisibleUpTo_eq_invisible_of_monic`) reduces to $0 \le k < N$.
5. **Mutual Orthogonality of Distinct Routing Subspaces:** For $x \in E_l$ and $y \in E_r$ ($l \neq r$), every port $j$ has either $\langle w_j, e^{t G_C} x\rangle \equiv 0$ ($j \neq l$) or $\langle w_j, e^{t G_C} y\rangle \equiv 0$ ($j \neq r$). Therefore $\frac{d}{dt} \langle e^{t G_C} x, e^{t G_C} y\rangle = -\sum_j \gamma_j \overline{\langle w_j, e^{t G_C} x\rangle}\langle w_j, e^{t G_C} y\rangle = 0$, while both trajectories decay to $0$ because $E_l, E_r \subseteq K_C$. Hence $\langle x, y\rangle = 0$ (`routingSpace_orthogonal_of_output_balance`), implying $\sum_{j=1}^m \dim E_j \le \dim D_0$ and exact destination capacity $\#\{j : E_j \neq \{0\}\} \le \min(m, \dim D_0)$.

### 3.2 Pair-Exclusion Reduction (`PROVED` in Lean `trustLevel = 0`)

For an ordered pair $(a, b)$ of distinct catchers (`own = a`, `wrong = b`) at uniform bench rate $\gamma = 2$, write $G_a = -i H_C - |a\rangle\langle a|$ and $M_a = i G_a = H_C - i |a\rangle\langle a|$ (or its complex conjugate $H_C + i |a\rangle\langle a|$, which preserves complex rank over $\mathbb{C}$ while $D_{a,b}(H_C)$ is real). By `jointInvisible_add_port_damping`, adding damping at $b$ or any additional wrong catchers acts as zero on any all-wrong-output-invisible invariant subspace. Consequently, any state routed exclusively to $a$ in an $m$-catcher network ($m \ge 2$) must lie in $U_b(G_a) = \bigcap_{k < N} \ker(e_b^* M_a^k)$ for every other catcher $b \neq a$. If $U_b(G_a) = D_{a,b}(H_C)$ (the common dark subspace for $H_C$ and ports $\{a, b\}$), then $U_b(G_a) \cap K_C = \{0\}$ and no nonzero state can route exclusively to $a$ in ANY catcher superset containing $\{a, b\}$ — independently of $D_0$.

---

## 4. Exhaustive `21,518,402`-Configuration Static-Ladder Zero-Capacity Census (`COMPUTED`)

### 4.1 Model Family & Exact Symmetry Reduction

We exhaustively audit the static unit-coupling ring-ladder family:
- **Sizes & Closures:** $n = 3, \dots, 16$ rungs ($N = 2n \in \{6, \dots, 32\}$ sites), both `twisted` (single $2n$-cycle $(i, (i+1) \bmod 2n)$ plus $n$ rungs $(i, i+n)$) and `untwisted` (prism $C_n \square K_2$: two $n$-cycles plus $n$ rungs $(i, i+n)$), all intact hopping couplings equal to `1`.
- **Keys & Catchers:** Every `1`-, `2`-, or `3`-rung removal key $C \subseteq \{1, \dots, n\}$ ($1 \le |C| \le 3$), and every placement of `2` or `3` always-on distinct site catchers at uniform rate $\gamma = 2$.
- **Exact Automorphism Reduction:** The intact automorphism group has order $4n$ for both closures (rotations and reflections of the $2n$-cycle for `twisted`; rung rotations, reflections, and rail swap for `untwisted`). Every key orbit and key-stabilizer ordered catcher-pair orbit is explicitly enumerated with disjoint-partition checks in `scripts/verify_bundle.py`, reducing all `21,518,402` labelled configurations (`2,209,690` two-catcher + `19,308,712` three-catcher) to exactly **`80,843`** ordered-pair representatives in `data/pair_certificates.jsonl`.

### 4.2 Two-Sided Exact Certificate Architecture (No Modular Upper-Bound Reliance)

For each of the `80,843` ordered-pair representatives `(n, closure, key, a, b)`:
1. **Complex Rank Lower Bound (`61,388` Full-Rank + `19,453` Partial-Rank):** Reduce $M = H_C + i |a\rangle\langle a| \in \mathbb{Z}[i]^{N \times N}$ via the ring homomorphism $\mathbb{Z}[i] \to \mathbb{Z}/p\mathbb{Z}$ sending $i \mapsto \mathrm{im}$ with $\mathrm{im}^2 + 1 \equiv 0 \pmod p$ (`gaussInt_modP_add`, `gaussInt_modP_mul`, `gaussInt_nonzero_of_modP_nonzero`). Both primary prime `p_1 = 1,000,033` (`im_1 = 350,504`) and independent replay prime `p_2 = 1,000,081` (`im_2 = 111,009`) are kernel-verified (`census_primes_i_square_valid`). A nonzero modular $r$-minor certifies $\operatorname{rank}_{\mathbb{C}} \mathcal{O}(M, e_b) \ge r$. When $r = 2n$ (`61,388` representatives), $U_b(G_a) = \{0\}$ unconditionally.
2. **Exact Rational Invariant-Kernel Upper Bound (`19,453` Representatives):** Modular rank is NEVER used as an upper bound. Whenever $r < 2n$ (except the two $n = 3$ rows below), `data/pair_certificates.jsonl` provides an explicit exact rational matrix $B \in \mathbb{Q}^{N \times d}$ ($d = 2n - r$, every denominator in $\{1, 2, 3, 4, 5\}$, hence cleared exactly by scale $s = 60$) with $B_{\text{free}} = I_d$, zero rows at $a$ and $b$, and exact invariance $H_C B = B T$ for $T = (H_C B)_{\text{free}}$. By `rational_invariant_basis_sound`, the $d$ columns are linearly independent and lie in $D_{a,b}(H_C) \subseteq U_b(G_a)$, forcing $\dim U_b(G_a) = \dim D_{a,b}(H_C) = d$ and $U_b(G_a) = D_{a,b}(H_C)$ over $\mathbb{C}$.
3. **Exact `n = 3` Untwisted All-Rung-Cut Polynomial Closure (`2` Representatives):** When $n = 3$, `untwisted`, and `key = [1, 2, 3]`, cutting all three rungs separates the prism into two disjoint triangles, creating a genuine rank gap ($\operatorname{rank} \mathcal{O}(M, e_b) = 2$ vs joint dark codimension $4$) across `2` pair representatives (`own = 0, wrong in {3, 4}`, total pair multiplicity `6 + 12 = 18`). Both are closed unconditionally by the exact `6 x 6` integer matrix polynomial identity (`exceptional_n3_poly_identity` and `poly_invariance_preserves_dark` in Lean):
   $$5 H_C = -5 I_6 + 14 H_0 + 3 H_0^2 - 2 H_0^3.$$
   Because $H_C$ is a polynomial in $H_0$, every pre-cut dark subspace $D_0$ (which is $H_0$-invariant and port-zero) remains $H_C$-invariant and port-zero for every catcher placement, so $D_0 \subseteq D_C$ and $D_0 \cap K_C = \{0\}$.

### 4.3 Complete 28-Family Census Table (`COMPUTED`, Exact Zero Capacity Everywhere)

| `n` | Closure | Key Orbits | Pair Reps | Labelled Ordered Pairs | Unresolved (Closed by Poly) | 2-Catcher Configs | 3-Catcher Configs | Exact Max Routing Capacity |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3` | `twisted` | `3` | `19` | `210` | `0` | `105` | `140` | `0` |
| `3` | `untwisted` | `3` | `19` | `210` | `2` | `105` | `140` | `0` |
| `4` | `twisted` | `4` | `52` | `784` | `0` | `392` | `784` | `0` |
| `4` | `untwisted` | `4` | `58` | `784` | `0` | `392` | `784` | `0` |
| `5` | `twisted` | `5` | `115` | `2,250` | `0` | `1,125` | `3,000` | `0` |
| `5` | `untwisted` | `5` | `115` | `2,250` | `0` | `1,125` | `3,000` | `0` |
| `6` | `twisted` | `7` | `230` | `5,412` | `0` | `2,706` | `9,020` | `0` |
| `6` | `untwisted` | `7` | `239` | `5,412` | `0` | `2,706` | `9,020` | `0` |
| `7` | `twisted` | `8` | `413` | `11,466` | `0` | `5,733` | `22,932` | `0` |
| `7` | `untwisted` | `8` | `413` | `11,466` | `0` | `5,733` | `22,932` | `0` |
| `8` | `twisted` | `10` | `696` | `22,080` | `0` | `11,040` | `51,520` | `0` |
| `8` | `untwisted` | `10` | `708` | `22,080` | `0` | `11,040` | `51,520` | `0` |
| `9` | `twisted` | `12` | `1,101` | `39,474` | `0` | `19,737` | `105,264` | `0` |
| `9` | `untwisted` | `12` | `1,101` | `39,474` | `0` | `19,737` | `105,264` | `0` |
| `10` | `twisted` | `14` | `1,670` | `66,500` | `0` | `33,250` | `199,500` | `0` |
| `10` | `untwisted` | `14` | `1,685` | `66,500` | `0` | `33,250` | `199,500` | `0` |
| `11` | `twisted` | `16` | `2,431` | `106,722` | `0` | `53,361` | `355,740` | `0` |
| `11` | `untwisted` | `16` | `2,431` | `106,722` | `0` | `53,361` | `355,740` | `0` |
| `12` | `twisted` | `19` | `3,436` | `164,496` | `0` | `82,248` | `603,152` | `0` |
| `12` | `untwisted` | `19` | `3,454` | `164,496` | `0` | `82,248` | `603,152` | `0` |
| `13` | `twisted` | `21` | `4,719` | `245,050` | `0` | `122,525` | `980,200` | `0` |
| `13` | `untwisted` | `21` | `4,719` | `245,050` | `0` | `122,525` | `980,200` | `0` |
| `14` | `twisted` | `24` | `6,342` | `354,564` | `0` | `177,282` | `1,536,444` | `0` |
| `14` | `untwisted` | `24` | `6,363` | `354,564` | `0` | `177,282` | `1,536,444` | `0` |
| `15` | `twisted` | `27` | `8,345` | `500,250` | `0` | `250,125` | `2,334,500` | `0` |
| `15` | `untwisted` | `27` | `8,345` | `500,250` | `0` | `250,125` | `2,334,500` | `0` |
| `16` | `twisted` | `30` | `10,800` | `690,432` | `0` | `345,216` | `3,452,160` | `0` |
| `16` | `untwisted` | `30` | `10,824` | `690,432` | `0` | `345,216` | `3,452,160` | `0` |
| **Total** | **28 families** | **380** | **`80,843`** | **`4,419,380`** | **`2`** | **`2,209,690`** | **`19,308,712`** | **`0` (`21,518,402` configs)** |

### 4.4 Positive & Negative Boundary Controls (`PROVED` + `COMPUTED`)

To verify that the algebraic criteria and census software distinguish genuinely routable networks from splitters and rank-full exclusions, four exact controls are checked in both Lean 4.34.1 and Python:
1. **Disconnected Two-Dimer Positive Control (`positive_dimer_and_connected_path_controls`):** On $H_{\text{dimer}}$ with two disjoint edges `{0, 1}` and `{2, 3}` and catchers `0, 2`, wrong-port observability has rank `2 < 4` while common darkness is `0`, admitting exact block-diagonal routing $Q = I_2$.
2. **Connected Three-Path Negative Control (`positive_dimer_and_connected_path_controls`):** On the 3-site path `0-1-2` with catchers `0, 2`, the wrong-port observability matrix $[e_2, M e_2, M^2 e_2]$ has Gaussian-integer determinant `-1 != 0`, proving full complex rank `3` and zero wrong-port-invisible states.
3. **Eight-Rung Twisted Balanced Code Splitter (`balanced_splitter_n8_certified`):** On the intact `n = 8` twisted ladder with catchers at sites `4` and `12` and key rung `2`, the orthogonal vectors $x_0 = e_1 - e_7 + e_9 - e_{15}$ and $x_1 = e_2 - e_6 + e_{10} - e_{14}$ have squared norm `4`, annihilate all `16` pre-cut output moments at both catchers, and are fixed by rail exchange `i -> (i + 8) mod 16`, which commutes with $H_C$ while swapping `4 <-> 12`. Thus each output receives probability `1/2` ($Q = \frac{1}{2} J_2 \neq I_2$), illustrating that full release and balanced splitting do not yield exclusive routing (`halfSplit_planted_shortcut_fails`).
4. **One-Excitation Passive Copy & Overlap Bounds (`passive_copy_and_overlap_obstruction`):** In the one-excitation two-output encoding, unconditional local copy fidelities satisfy $f_a + f_b \le 1$, so symmetric passive splitting satisfies $f_a = f_b \le 1/2$ (attained by the balanced erasure splitter when local temporal-mode decoding is available), distinct from the `5/6` Bužek–Hillery symmetric qubit-cloner benchmark [6, 7], which uses ancillary resources.

---

## 5. Exact Open Boundaries & Contract Limits (`OPEN`)

1. **Continuous-Time Multi-Port Mathlib Instantiation (`OPEN`):** While the single-sink compactness bridge has an archival Mathlib formalization and Section 3 proves the finite-dimensional multi-port continuous-time analytic theorem on paper, machine-checked Mathlib instantiation of `CaptureModel` via improper integrals $\gamma_j \int_0^\infty |\langle w_j, e^{t G_C} x\rangle|^2\,dt$ for $m \ge 2$ ports remains `OPEN` outside this zero-Mathlib bundle.
2. **Finite Static Unit-Coupling Menu Boundary (`OPEN`):** The `21,518,402`-configuration zero-capacity census applies strictly to static unit-coupling twisted and untwisted ring ladders $n = 3, \dots, 16$, uniform rate $\gamma = 2$, always-on site catchers ($m \in \{2, 3\}$), and `1`–`3`-rung removals. Arbitrary ladder sizes $n > 16$, keys $|C| > 3$, unequal absorption rates, weighted or non-uniform graph couplings, switched or time-dependent control schedules, and general graph topologies remain `OPEN`.
3. **Approximate Routing, Noise Channels & Multi-Excitation Models (`OPEN`):** Exact capacity zero does not imply zero capture probability; approximate low-leakage delivery, general noisy decoherence channels, continuous-parameter scaling, temporal pulse-shape preservation, multi-excitation dynamics, physical hardware realizations, and independent external peer review remain strictly `OPEN`.

---

## 6. Offline Reproducibility & Root Cryptographic Integrity Anchor

**Root Cryptographic Integrity Anchor:** The published archive SHA-256 digest (listed on the deposit metadata sheet) is the root cryptographic integrity anchor for this bundle; anyone modifying a local copy can modify internal files together, whereas checking the archive SHA-256 beforehand and then running `scripts/verify_bundle.py` catches accidental drift and verifies every bundled theorem, certificate row, automorphism orbit, polynomial identity, and manifest digest from scratch.

From inside the unpacked `gcy-p69-quantum-network-routing-v1/` directory, run:

```bash
python -O -I scripts/verify_bundle.py
```

Optional verification modes:

```bash
# Pure Python 3 stdlib exhaustive 80,843-row / 21,518,402-config replay without Lean installed
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Fast Lean-focused replay (Stage 0 integrity + Lean header/Bridge parity + live Lean B3+ replay & 4/4 planted controls)
python -O -I scripts/verify_bundle.py --only-lean

# Explicit Lean 4.34.1 binary path (works under stripped PATH; fails closed on invalid paths)
python -O -I scripts/verify_bundle.py --lean /path/to/lean
```

The verifier uses Python 3 standard library only (`0` third-party packages, `0` AST `assert` statements), writes `0` bytes inside the unpacked bundle directory (compiling Lean `.olean` files inside a temporary directory), checks exact `14`-file and `3`-directory disk manifests plus `SHA256SUMS.txt`, replays 100% of all `80,843` pair certificates covering `21,518,402` labelled configurations via 48-bit lane-packed exact modular arithmetic and cleared-denominator integer kernel verification, checks exact parity across `MANUSCRIPT.md`, `README.md`, `CITATION.cff`, `data/census_summary.json`, and `lean/QuantumRoutingCertified.lean` header docstrings plus a strict clean-room hygiene scan, rejects `7/7` isolated `python -O -I` planted Python controls, compiles `lean/QuantumRoutingCertified.lean` with `-DwarningAsError=true`, executes `lean/CheckReplay.lean --emit-canonical` at `trustLevel = 0` (`619` constants, `27/27` pinned target types + `206/206` pinned transitive local helpers independently re-hashed in Python SHA-256 + live Section 2.1 Bridge and Lean-header axiom cross-check), and verifies strict kernel `decide` refutation of all `4/4` planted Lean controls.

---

## 7. References

- [1] C. Lanczos (1950), *"An iteration method for the solution of the eigenvalue problem of linear differential and integral operators"*, J. Res. Natl. Bur. Stand. 45, 255–282.
- [2] R. E. Kalman (1960), *"On the general theory of control systems"*, Proc. IFAC World Congress 1, 481–492.
- [3] M. L. J. Hautus (1969), *"Controllability and observability conditions of linear autonomous systems"*, Indag. Math. 72, 443–448.
- [4] W. K. Wootters and W. H. Zurek (1982), *"A single quantum cannot be cloned"*, Nature 299, 802–803.
- [5] D. Dieks (1982), *"Communication by EPR devices"*, Phys. Lett. A 92, 271–272.
- [6] V. Bužek and M. Hillery (1996), *"Quantum copying: Beyond the no-cloning theorem"*, Phys. Rev. A 54, 1844–1852 (`arXiv:quant-ph/9607018`).
- [7] D. Bruß, D. P. DiVincenzo, A. Ekert, C. A. Fuchs, C. Macchiavello, and J. A. Smolin (1998), *"Optimal universal and state-dependent quantum cloning"*, Phys. Rev. A 57, 2368–2378 (`arXiv:quant-ph/9705038`).
- [8] L.-M. Duan and G.-C. Guo (1998), *"Probabilistic cloning and identification of linearly independent quantum states"*, Phys. Rev. Lett. 80, 4999–5002 (`arXiv:quant-ph/9804064`).
- [9] M. Christandl, N. Datta, A. Ekert, and A. J. Landahl (2004), *"Perfect state transfer in quantum spin networks"*, Phys. Rev. Lett. 92, 187902 (`arXiv:quant-ph/0309131`).
- [10] D. Burgarth and V. Giovannetti (2007), *"Generalized controllability of quantum systems"*, Phys. Rev. Lett. 99, 100501 (`arXiv:0704.3027`).
- [11] F. Caruso, A. W. Chin, A. Datta, S. F. Huelga, and M. B. Plenio (2009), *"Highly efficient energy excitation transfer in light-harvesting complexes: The fundamental role of noise-assisted transport"*, J. Chem. Phys. 131, 105106 (`arXiv:0901.4454`).
- [12] C. Chudzicki and F. W. Strauch (2010), *"Parallel state transfer and efficient quantum routing on quantum networks"*, Phys. Rev. Lett. 105, 260501 (`arXiv:1008.2186`).
- [13] P. J. Pemberton-Ross and A. Kay (2011), *"Perfect quantum routing in regular spin networks"*, Phys. Rev. Lett. 106, 020503 (`arXiv:1007.2786`).
- [14] L. Novo, S. Chakraborty, M. Mohseni, H. Neven, and Y. Omar (2015), *"Systematic dimensionality reduction for quantum walks: Optimal spatial search and transport on non-regular graphs"*, Sci. Rep. 5, 13304 (`arXiv:1508.05586`).
- [15] M. Röntgen, C. V. Morfonios, I. Brouzos, F. K. Diakonos, and P. Schmelcher (2019), *"Quantum network transfer and storage with compact localized states induced by local symmetries"*, Phys. Rev. Lett. 123, 080504 (`arXiv:1811.02950`).
- [16] F. Thiel, I. Mualem, D. Meidan, E. Barkai, and D. A. Kessler (2020), *"Dark states of quantum search cause imperfect detection"*, Phys. Rev. Research 2, 043107 (`arXiv:1906.08108`).
- [17] S. Cavazzoni, L. Razzoli, P. Bordone, and M. G. A. Paris (2022), *"Perturbed graphs achieve unit transport efficiency without environmental noise"*, Phys. Rev. E 106, 024118 (`arXiv:2204.06040`).
- [18] C. Danieli, H. Liu, R. A. Römer, and R. A. Vicencio (2026), *"Quantum storage with flat bands"*, Phys. Rev. Lett. 136, 066302 (`arXiv:2508.01846`).
