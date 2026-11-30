# Four-Dimensional SU(3) Multi-Link 2B3 Lattice Yang-Mills Mass Gap Past 0.8320 to beta_W = 0.8322 (4.4384x SZZ) and Non-Abelian Multiscale RG Obstruction Theorems

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p86-ym-su3-08322-and-obstructions-v1` (The GCY Standard)
- **Companion Deposits:** Continues `gcy-p73-ym-uv-interface-v1` (`10.5281/zenodo.24633620`, Concept `10.5281/zenodo.24633619`), `gcy-p67-ym-c21-and-obstructions-v1` (`10.5281/zenodo.24633414`, Concept `10.5281/zenodo.24633413`), `gcy-p67-ym-su3-07230-v1` (`10.5281/zenodo.24592592`, Concept `10.5281/zenodo.24592591`), `gcy-p66-ym-su3-06800-strong-end-v1` (`10.5281/zenodo.24574537`, Concept `10.5281/zenodo.24574536`), and `gcy-p54-v2` (`10.5281/zenodo.24570349`)
- **AMS / MSC Classification:** `81T25` (Lattice field theory), `81T13` (Yang-Mills), `82B20`, `81T08`, `03B35`

---

## 1. Abstract, Scope Boundaries, and Claim Taxonomy

### 1.1 Summary of Results

Consider four-dimensional pure lattice Yang-Mills theory on even finite tori $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^4$ ($L \ge 4$ even) and the thermodynamic limit $\mathbb{Z}^4$ with compact gauge group $G \in \{SU(3), SU(2), U(1)\}$ under the standard Wilson normalization
$$-S_W(U) \;=\; \beta_W \sum_p \frac{1}{N}\operatorname{Re}\operatorname{Tr}(U_p), \tag{1.1}$$
where $\gamma_W := \beta_W/3$ on $SU(3)$, $\frac{1}{2}\operatorname{Re}\operatorname{Tr}(U_p) = \cos\phi_p$ on $SU(2)$, and $\cos\theta_p$ on $U(1)$. Under this convention, Shen, Zhu, and Zhu (2023) [20] proved strong-coupling mass-gap and Langevin spectral-gap bounds up to $\beta_W = 0.1875$ on $SU(3)$ (`SZZ` baseline), which `gcy-p66` [22] and `gcy-p67` [23] extended via single-link decimation to $\beta_W = 0.7230$ on $SU(3)$ and $\beta_W = 0.5325$ on $SU(2)$, while follow-up single-link analysis encountered a realizable single-link $S_8$ saturation wall at $\beta_W = 0.8320$ attained at the 6-staple background $M_6 = \operatorname{diag}(6, 0, 0)$.

This deposit resolves two complementary mathematical investigations:

1. **Unconditional Multi-Link `2B3` 4D `SU(3)` Mass Gap Past `0.8320` (`PROVED` + `COMPUTED` + `UPSTREAM-ARB256-CERTIFIED`):** Replacing single-link $S_8$ conditioning by a **3-block sequential Gauss-Seidel (`2B3`) block-Glauber decomposition** with zero dropped cross-block commutators, a sharp $\mathbb{Z}_3$-invariant $SU(3)$ Deltoid sum-of-squares bound, 16-piece $t$-split quadrature, star-shaped $m$-space inclusion, and exact Holley-Stroock transfer certifies unconditional physical mass gaps $m_{\mathrm{phys}} > 0$ and unrestricted $L^2(\mu_W)$ Langevin spectral gaps $\rho_{\mathrm{unr}} > 0$ (uniform in all even $L \ge 4$ and $\mathbb{Z}^4$) at **`beta_W = 33/40 = 0.8250`** (`4.4000x` SZZ), **`beta_W = 8321/10000 = 0.8321 > 0.8320`** (`4.4379x` SZZ), and **`beta_W = 4161/5000 = 0.8322 > 0.8320`** (**`4.4384x` SZZ**), while rejecting both mandatory negative controls (`4D U(1)` at $\beta = 1.01$ [5, 7] and `5D SU(2)` at $\beta_W = 2.25$ [3]).
2. **Rigorous Multiscale & Operator Obstructions (`PROVED` + `KILLED` + `COMPUTED`):**
   - **Branch A (`1`-Step `2x` Interior Conditional-Poincaré) `KILLED`:** Exact open-cell Hessians match `4D U(1)` identically up to `su(2)` half-angle normalization (`0.20943058 * 4 ≈ 0.83772233`), `5D SU(2)` is strictly stiffer than `4D SU(2)` on both flat (`0.21922359 * 4 ≈ 0.87689437`) and frustrated (`0.15010369 * 4 ≈ 0.60041476 > 0.11520846 * 4 ≈ 0.46083385`) boundaries, and `2`-scale `4^4` `SU(2)` Monte Carlo exhibits `79.07%`–`94.03%` coarse Polyakov variance leakage (`RECORDED-MC`).
   - **`4D SU(2)` $L^2$ `B_3` Lift Past `0.5325` `KILLED`:** Bounded above algebraically by the Haar cap `0.324213 << 0.5325`.
   - **Scale-$L$ Saturation & Three-Part Tomboulis Ratio Obstruction (`KILLED` for standard 2-sided single-cell ratio bridge):** Although **unprojected** full-character $D_4 \circ P_4$ blocking on `4D SU(2)` Wilson relaxes onto the Heat-Kernel manifold and contracts into $\le 0.5325$ in finite steps $K = [0, 2, 4, 7, 10, 18, 37, 77]$ (`UPSTREAM-ARB256-CERTIFIED`), **every simultaneous two-sided `2^4 -> 1^4` Tomboulis ratio scheme** [9, 17] hits three proved walls above $\beta \approx 1.5891 / 2.75$: empty 1-step Wilson $\alpha$-window above $\beta_{\mathrm{cross}}^{(W)} = 1.5891408458$, exact `2^4 -> 1^4` vortex-ratio sign inversion driven by the `192 x 192` 1-loop Hessian (`48` toron vs `57` periodic zero modes, $3\ln\beta$ vs $\frac{9}{4}\ln\beta$), and the `2^4 -> 1^4` Ito-Seiler bulk normalization ceiling $2^{43}/(3^4 \cdot 5^{12} \cdot 7^4) \approx 0.185256 < 1/5$ (`+1.686016` nats deficit) [18].

### 1.2 Root Cryptographic Integrity Anchor and Strict Claim Taxonomy

**Root Cryptographic Integrity Anchor:** The published archive SHA-256 digest of `gcy-p86-ym-su3-08322-and-obstructions-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit (since modifying an unpacked file together with `scripts/verify_bundle.py` cannot be prevented internally without checking the external archive digest). Every payload file is sealed 1-to-1 in `SHA256SUMS.txt` and `MANIFEST.json`.

Every claim in this manuscript carries one of the following explicit evidence tags:

| Tag | Meaning & Offline Replay Scope |
|---|---|
| **`PROVED`** | Complete mathematical proof in this manuscript or standalone zero-Mathlib Lean `4.34.1` theorem replayed via `lean/CheckReplay.lean` at `trustLevel = 0`, `0 Classical.choice` (`27` targets across `YMC7Certified` & `YMC8Certified`; Theorem `15` assumes the verified numerical Stage A/B/C upper/lower rational bounds as explicit hypotheses). |
| **`COMPUTED`** | Reproduced deterministically from scratch in pure Python 3 stdlib (`0` third-party libraries) by `scripts/verify_bundle.py` (default and `--exact-stdlib`), including 60-digit integer-scaled outward interval bounds and dense $192 \times 192$ / $124 \times 124$ / $45 \times 45$ / $27 \times 27$ symmetric eigenvalue decomposition. |
| **`UPSTREAM-ARB256-CERTIFIED`** | High-precision 256-bit / 1024-bit FLINT/Arb (`flint.arb` [19]) multi-leaf branch-and-bound certificates (`Stage A`, `Stage B`, `Stage C` `TM4` + Rump Hermitian Cholesky [15]) and unprojected full-character trajectories generated upstream and stored in `data/*.json`. Structure, conservation, and aggregates are audited by `scripts/verify_bundle.py`, and key spot witnesses are optionally re-evaluated under `--with-arb`, while the full upstream adaptive leaf sweeps are not re-executed by default in pure stdlib. |
| **`RECORDED-MC`** | Finite-volume Monte Carlo empirical diagnostics (`80k` Haar-$SU(3)$, `10k` shifted-domain samples, 2-scale `4^4` / `4^3 x 2^2`, and `2^4` / `2^5` / `4^4` / `(4,4,2,2)` TI/bridge runs) included strictly to cross-check physical tightness and failure modes; zero `PROVED` bound relies on Monte Carlo. |
| **`KILLED` / `CITED` / `CONJECTURED` / `OPEN`** | Falsified route (`KILLED`), prior literature theorem/algorithm (`CITED` / `CONDITIONAL`), unproved hypothesis (`CONJECTURED`), or unresolved frontier (`OPEN`: intermediate crossover windows and Clay Millennium 4D continuum Yang-Mills [14]). |

---

## 2. Formal-to-Informal Bridge and Explicit Non-Goals (27 Lean 4.34.1 Targets)

### 2.1 Kernel Replay Guarantees (`YMC7Certified` & `YMC8Certified`)

Both formal modules compile cleanly from zero external dependencies (zero Mathlib) under `leanprover/lean4:v4.34.1` with `-DwarningAsError=true` (`0` errors, `0` warnings, `0 sorry`, `0 admit`, `0 native_decide`, `0 unsafe`, `0 Classical.choice`). Passing both `.olean` modules through `lean/CheckReplay.lean` (`Kernel.Environment.replay` at `trustLevel = 0`) verifies:

- **`lean/YMC7Certified.lean`:** `397` local constants, `15/15` pinned canonical `(levelParams, Expr)` `DECL_TYPE` target theorem digests (all `[propext, Quot.sound]`), `109/109` pinned transitive `LOCAL_DECL` helper definition digests (`lean/b3_expr_pins_ymc7.json`), and `16/16` isolated planted false Lean propositions individually refuted in `lean/YMC7Certified_planted_fail.lean`.
- **`lean/YMC8Certified.lean`:** `187` local constants, `12/12` pinned canonical `(levelParams, Expr)` `DECL_TYPE` target theorem digests (`11` `[propext, Quot.sound]`, `1` strictly empty `[]`), `55/55` pinned transitive `LOCAL_DECL` helper definition digests (`lean/b3_expr_pins_ymc8.json`), and `12/12` isolated planted false Lean propositions individually refuted in `lean/YMC8Certified_planted_fail.lean`.

### 2.2 Complete 27-Theorem Bridge Table

| # | Module & Lean Theorem | What Lean Formally Proves (`trustLevel = 0`, `0 Classical.choice`) | Manuscript / Analytic Companion | Numeric / Audit Witness (`data/` & Verifier) |
|---:|---|---|---|---|
| 1 | `YMC7Certified.weyl_creutz_d345_scaling_and_4d_marginal_uniqueness` | Exact $D_4 \circ P_{2^{d-2}}$ leading law $2^{d-4}\beta - (2^{d-2}-1)N^2/48$, $2^{d-4}=1$ iff $d=4$, exact `SU(2)`/`SU(3)`/`U(1)` shifts & 5D unstable Creutz crossing | §3.1 (`PROVED`) | `ym_c7_phase0...json`, live `d=3,4,5` HK (`COMPUTED`) |
| 2 | `YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch` | $\forall L \ge 2$: $(L^2-1)/(12L^2) < 1/12$, monotone saturation & strict gap below 1-loop 4D YM at $L = 2, 3, 4, 8, 16$ | §3.2 (`PROVED`) | Scale-$L$ outward IV check (`COMPUTED`) |
| 3 | `YMC7Certified.tomboulis_denominator_obstruction_and_ratio_sign_reversal` | $2^{43} < 3^4 \cdot 5^{12} \cdot 7^4$, `1/5` strict inequality, plus explicit integer counterexample showing $Z^+ \le F Z_{\mathrm{eff}}^+$ & $Z \le F Z_{\mathrm{eff}}$ cannot control ratio sign | §3.3, §6.2 (`PROVED`) | Ito-Seiler rational + `-ln` check (`COMPUTED`) |
| 4 | `YMC7Certified.fixed_cell_conditional_poincare_dual_litmus_obstruction` | Exact integer comparison of `4D SU(2)`, `4D U(1)`, and `5D SU(2)` open-cell gaps (`4D SU(2) = U(1)`, `5D > 4D` flat & frustrated) | §4 (`PROVED` + `KILLED`) | `phase1a` open-cell Hessians (`COMPUTED`) |
| 5 | `YMC7Certified.su3_real_z_deltoid_expectation_bound` | 1-line linear expectation identity and $\operatorname{Re}(e^{-i\pi/3}\operatorname{Tr}(W G)) \le \delta$ implication | §5.1 (`PROVED`) | Stage A `rho_5, delta_5` (`UPSTREAM-ARB256`) |
| 6 | `YMC7Certified.shifted_parabolic_deltoid_domain_inclusion_theorem` | Exact shifted domain membership $M_{\mathrm{eff}} = M_4 + G_1 + G_2 \in \mathcal{D}_{\mathrm{eff}}(4, 2\rho_5, 6 + 2\delta_5)$ | §5.1 (`PROVED`) | `shifted_domain_10k_check` (`RECORDED-MC`) |
| 7 | `YMC7Certified.su3_deltoid_sos_and_tsplit_oscillation_bound` | Preliminary quadratic $SU(3)$ Deltoid sum-of-squares $y^2 - 2x^2 \le 3/4$ & weighted $t$-split inequality | §5.2 (`PROVED`) | Stage B oscillation bins (`UPSTREAM-ARB256`) |
| 8 | `YMC7Certified.holley_stroock_variance_and_spectral_gap_transfer` | Discrete finite-state Holley-Stroock variance ratio and spectral-gap transfer with factor $e^{2\mathrm{osc}}$ | §5.2 (`PROVED`) [12] | Stage D `exp2osc, cm, c2` (`COMPUTED`) |
| 9 | `YMC7Certified.joint_per_box_covering_soundness_theorem` | Joint box-cover supremum/infimum aggregation and `c1 <= gam * sqrt(V/lam)` soundness | §5.3 (`PROVED`) | Stage C 4D partition coverage (`COMPUTED`) |
| 10 | `YMC7Certified.block_glauber_2b3_monotone_witness_and_gs_equivalence` | Exact $5 \times 5$ matrix fixed-point $b_5 + T_5 s \le s \implies \alpha_{2B3} = 6 c_m s_0$, zero-commutator-drop `2B3` GS collapse & Gaussian reduction | §5.1 (`PROVED`) | Stage D `5x5` exact witness (`COMPUTED`) |
| 11 | `YMC7Certified.unrestricted_l2_gap_and_mass_gap_from_2b3_contraction` | From $\alpha_{2B3} < 1$, $6c_{1,6} < 1$, and $\alpha_{2B3} U_N(2m_{\mathrm{phys}}) \le 1$ to all-orders $\forall M \in \mathbb{N},\; \alpha_{2B3} S_M(2m_{\mathrm{phys}}) \le 1$ (implying $m_{\mathrm{phys}} \le -\tfrac{1}{2}\ln\alpha_{2B3}$) & $\rho_{\mathrm{unr}} > 0$ | §5.3 (`PROVED`) | Stage D `U_3` envelope & outward `-ln(alpha)/2` (`COMPUTED`) |
| 12 | `YMC7Certified.su3_sharp_deltoid_sos_nine_sixteenths` | Homogeneous quartic SOS $256 D_S(S,X,Y) \ge 0 \implies y_0^2 - 3 x_0^2 \le 9/16$ (zero $X$-range restriction, sharp at $\cos\theta=1/4$) | §5.2 (`PROVED`) | Sharp Deltoid Arb witness (`--with-arb`) |
| 13 | `YMC7Certified.unitary_entry_duality_and_16piece_tsplit_quadrature` | Row/col unitarity averaging & exact 16-piece weights $\sum_{r=1}^{16} (33-2r)/512 = 1/2$ | §5.2 (`PROVED`) | Stage B 16-piece weight sum (`COMPUTED`) |
| 14 | `YMC7Certified.star_shaped_shifted_parabolic_deltoid_inclusion` | $\forall s=p/q \in (0,1)$ with $s\epsilon_1 \le \epsilon_2, sd_1 \le d_2, s\epsilon_1 \le k$: $s\cdot\mathcal{D}(k,\epsilon_1,d_1) \subset \mathcal{D}(k,\epsilon_2,d_2)$ | §5.3 (`PROVED`) | `m2b3_08321 in m2b3_08322` (`COMPUTED`) |
| 15 | `YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus` | Kernel verification of `m2b3_08250`, `m2b3_08321 > 0.8320`, `m2b3_08322 > 0.8320` (with all-orders `S_M(2m_phys)` bounds via `U_3`), plus `4D U(1)` `1.01`, `5D SU(2)` `2.25`, and `SU(2)` `0.3243 < 0.5325` | §5.3–§5.4 (`PROVED` on Stage A–C inputs) | `ym_c7_2b3_su3_08322_cert.json` (`COMPUTED`) |
| 16 | `YMC8Certified.z2_center_twist_character_sign_law` | $\mathbb{Z}_2$ twist sign $(-1)^{2j}$ involution & $Z_{\mathrm{tw}} \le Z_{\mathrm{per}}$ | §6.1 (`PROVED`) | Character weights (`COMPUTED`) |
| 17 | `YMC8Certified.z3_center_twist_real_projection_law` | $SU(3)$ $\mathbb{Z}_3$ conjugate-pair reality & $2(Z_{\mathrm{per}} - Z_{\mathrm{tw}}) = 3 Z_{\mathrm{nontriv}} \ge 0$ | §6.1 (`PROVED`) | $SU(3)$ character table [20] |
| 18 | `YMC8Certified.d4_o_p4_convolution_twist_equivariance` | $D_4 \circ P_4$ twist equivariance & strict 4th-power contraction ($0 < a < b \implies a^4 < b^4$) | §6.1 (`PROVED`) | `D_4 o P_4` flow (`COMPUTED`) |
| 19 | `YMC8Certified.tomboulis_ratio_two_sided_monotone_obstruction` | Simultaneous two-sided RP bounds fail across ratio inversion or bulk deficit | §6.2 (`PROVED`) | Seam comparison (`COMPUTED`) |
| 20 | `YMC8Certified.ito_seiler_2_4_exact_rational_obstruction` | Exact `2^4 -> 1^4` denominator ceiling $2^{43}/(3^4\cdot 5^{12}\cdot 7^4) = 8796093022208 / 47480712890625 < 1/5 < 1$ | §6.2 (`PROVED`) [18] | `ito_seiler_ratio` (`COMPUTED`) |
| 21 | `YMC8Certified.tomboulis_alpha_window_empty_above_crossover` | $\alpha_{\max}^W < 1 = \alpha_{\min}^{\mathrm{RP}} \implies [\alpha_{\min}^{\mathrm{RP}}, \alpha_{\max}^W] = \varnothing$ on `[2.25, 20.0]` | §6.2 (`PROVED`) | Outward bisected $\alpha_{\max}^W$ (`COMPUTED`) |
| 22 | `YMC8Certified.su2_2_4_vs_1_4_toron_zero_mode_deficit_law` | $192 = 57 + 135 = 48 + 144$, $\mathrm{slope}_{2^4} = 3 > 9/4 = \mathrm{slope}_{1^4}$, $+\frac{3}{4}\ln\beta$ excess | §6.2 (`PROVED`) | Live $192\times 192$ 1-loop Hessian (`COMPUTED`) |
| 23 | `YMC8Certified.u1_half_flux_2_4_classical_lower_bound` | $16(1 - \cos(\pi/4)) > 4.686 \implies \Delta S_{\min}^{U(1)} > 4.686\beta > 0$ on $2^4$ | §6.3 (`PROVED`) | Outward `iv_cos` check (`COMPUTED`) |
| 24 | `YMC8Certified.su2_toron_anticommutator_zero_action_identity` | Exact quaternion `SU(2)` toron $[i\sigma_1, i\sigma_3] = -I_2 \implies (-I_2)[V_0, V_1] = +I_2$ (`axioms = []`) | §6.3 (`PROVED`) | `max_toron_bg_err == 0.0` (`COMPUTED`) |
| 25 | `YMC8Certified.five_d_creutz_expansion_obstruction` | Monotone expansive `5D` step $\beta_{\mathrm{eff}} \ge \beta + \delta$ never descends into $\beta_{\mathrm{sc}}$ | §6.1 (`PROVED`) [3] | `5D SU(2)` HK at `5.0` (`COMPUTED`) |
| 26 | `YMC8Certified.finite_step_4d_contraction_descent_to_basin` | Finite-step-$K$ descent of contracting 4D flow into $\le \beta_{\mathrm{sc}}$ | §6.1 (`PROVED`) | `K=[0,2,4,7,10,18,37,77]` (`UPSTREAM-ARB256`) |
| 27 | `YMC8Certified.ym_c8_master_obstruction_and_dual_litmus_separation` | Master conjunction uniting Ito-Seiler, empty $\alpha$-window above `1.58914`, $+\frac{3}{4}$ toron excess, `U(1)` bound, and 4D vs 5D split | §6 (`PROVED`) | Full Stage 3 check (`COMPUTED`) |

### 2.3 Explicit Non-Goals of the Lean Formalization

`lean/YMC7Certified.lean` and `lean/YMC8Certified.lean` do **not** formalize: (a) Haar measure integration, Peter-Weyl decompositions, or Witten Laplacians inside Mathlib/Lean (those continuous analytic reductions are derived mathematically in Sections 3–6 and in [22, 23]); (b) the upstream multi-leaf 256-bit Arb subdivision sweeps of Stage A/B/C (Theorem `15` takes the rational bounds from `data/ym_c7_2b3_su3_08322_cert.json` explicitly as inputs); (c) empirical Monte Carlo runs (`RECORDED-MC`); or (d) any continuum $a \to 0$ limit [14].

---

## 3. Phase 0: d = 3, 4, 5 Creutz Scaling, Scale-L Saturation, and Axial-Tree Bianchi/BCH Diagnosis

### 3.1 Exact d = 3, 4, 5 ($r = 2^{d-2}$) $D_4 \circ P_r$ Separation Law (`PROVED` + `COMPUTED`)

Moving $r = 2^{d-2}$ parallel transverse plaquette copies onto one planar $2 \times 2$ reflection-positive blocking step $D_4 \circ P_r$ on the compact Heat Kernel $K_t(e^X) \propto j_G(X)^{-1/2} e^{-\|X\|^2/(4t)}$ leaves an unbalanced Jacobian weight $j_G(X)^{-(r-1)/2}$, yielding the weak-coupling asymptotic flow (Theorem 1; [3, 6, 9, 19]):
$$\beta_{\mathrm{eff}}^{SU(N)}(d, \beta) \;=\; 2^{d-4}\,\beta \;-\; \frac{(2^{d-2}-1)\,N^2}{48} \;+\; O(\beta^{-1}), \qquad \beta_{\mathrm{eff}}^{U(1)}(d, \beta) \;=\; 2^{d-4}\,\beta \;+\; O(e^{-2\pi^2\beta}). \tag{3.1}$$

From `data/ym_c7_phase0_dual_litmus_and_bianchi.json`:

| Dimension $d$ ($r=2^{d-2}$) | Tree $2^{d-4}$ | `SU(2)` Analytic Shift (Arb at $\beta=20$) | `SU(3)` Analytic Shift (Arb at $\beta=8$) | `U(1)` Shift (at $\beta=10$) | Global Flow Behavior & 5D Fixed Point $\beta_c^{(5D)}$ |
|---|---|---|---|---|---|
| **$d=3$ ($r=2$)** | $1/2$ | $-1/12 = -0.083333$ (`-0.084037`) | $-3/16 = -0.187500$ (`-0.193001`) | `0` (`< 1e-40`) | Strict contraction $\beta_{\mathrm{eff}} < \beta$ (`PROVED`) |
| **$d=4$ ($r=4$)** | $1$ (unique marginal) | $-1/4 = -0.250000$ (`-0.251057`) | $-9/16 = -0.562500$ (`-0.573422`) | HK `< 1e-40`; Wilson `> +0.35` | Strict non-Abelian contraction vs Abelian stall/expansion (`PROVED`) |
| **$d=5$ ($r=8$)** | $2$ (Creutz unstable) | $-7/12 = -0.583333$ (`-0.585843` at `10`) | $-21/16 = -1.312500$ (`-1.329421`) | `0` (`< 1e-40`) | 5D HK fixed points: `0.6506887` (`SU(2)`), `1.4850811` (`SU(3)`), `0.1988939` (`U(1)`); 5D Wilson: `0.3466514` (`SU(2)`), `0.1564357` (`U(1)`); strict UV expansion above $\beta_c^{(5D)}$ (`COMPUTED`) |

Pure-stdlib integer-scaled interval replay in `scripts/verify_bundle.py` reproduces the $d = 3, 4, 5$ `SU(2)` Heat-Kernel 1-step separation at $\beta = 10$ from scratch (`COMPUTED`).

### 3.2 Exact Diagnosis of the `2.92%` Migdal-Kadanoff Discrepancy (`PROVED` + `COMPUTED`)

Under $L \times$ scalar plaquette blocking $D_{L^2} \circ P_{L^2}$ in $d = 4$, the Weyl-Jacobian shift saturates at $-\frac{(L^2 - 1)N^2}{12 L^2} \to -\frac{N^2}{12}$ (`-0.083333 N^2`), whereas 1-loop continuum 4D Yang-Mills scales logarithmically as $-\frac{11 N^2 \ln L}{12 \pi^2}$ (Theorem 2). The deceptive proximity at $L = 2$ breaks down sharply across larger $L$:

| Blocking Factor $L$ | Scalar Weyl / $N^2$ | 1-Loop 4D YM / $N^2$ | Weyl / 1-Loop Ratio | **Discrepancy** | Status |
|---:|---:|---:|---:|---:|---|
| `2` | `-0.062500` | `-0.064378` | `97.0829%` | **`2.9171%`** | `PROVED` + `COMPUTED` |
| `3` | `-0.074074` | `-0.102037` | `72.5956%` | **`27.4044%`** | `PROVED` + `COMPUTED` |
| `4` | `-0.078125` | `-0.128756` | `60.6768%` | **`39.3232%`** | `PROVED` + `COMPUTED` |
| `8` | `-0.082031` | `-0.193134` | `42.4738%` | **`57.5262%`** | `PROVED` + `COMPUTED` |
| `16` | `-0.083008` | `-0.257512` | `32.2346%` | **`67.7654%`** | `PROVED` + `COMPUTED` |

### 3.3 Axial-Tree $2^4$ & $2^5$ Wick BCH Energy & Paramagnetic Shift (`COMPUTED`)

Gauge-fixing a maximal axial spanning tree on periodic $(\mathbb{Z}/2\mathbb{Z})^d$ isolates `45` interior fiber links (`96` plaquettes, `64` cubes in $d=4$) and `124` interior fiber links (`320` plaquettes, `320` cubes in $d=5$). Pure-stdlib replay in `scripts/verify_bundle.py` reproduces from scratch: (i) zero linearized Bianchi error (`max = 0.0`), (ii) identical flat Gaussian Hessians between `U(1)` and 3-color `SU(2)`, (iii) pure non-Abelian Wick BCH cube commutator energies **`191.25`** (`4D`, `2.988281` per cube) and **`683.55`** (`5D`, `2.136094` per cube) versus identically `0.0` on `U(1)`, and (iv) exact open-cell magnetic-background 1-loop paramagnetic shift $\Delta\Gamma_{\mathrm{nonab}}/B^2 \approx -1/36 = -0.027779$ (`4D`) and $-1/64 = -0.015624$ (`5D`) as $B \to 0$.

---

## 4. Phase 1A: Conditional-Poincare Dual-Litmus Obstruction and Branch A Refutation

Phase 1A tested whether a 1-step $2\times$ interior Bianchi-fiber conditional-Poincaré gap $\operatorname{Var}(f \mid U_{\mathrm{coarse}})$ passes the mandatory `4D U(1)` and `5D SU(2)` negative controls cleanly (`data/ym_c7_phase1a_conditional_poincare.json`). Three findings **`KILL`** Branch A decisively (Lean Theorem 4):

1. **Flat-Boundary `4D SU(2) = 4D U(1)` Equivalence (`COMPUTED`):** Removing the zero-momentum mode by fixing exterior coarse links on an open $[0,2]^d$ cell yields strictly positive fiber Hessians across all three theories; accounting for $\exp(i v \cdot \sigma/2)$ normalization (`factor 4`), the `4D SU(2)` minimum positive eigenvalue `0.20943058 * 4 ≈ 0.83772233` (`0.2094305836850967 * 4 = 0.8377223347403868`, 3-fold color degenerate across `21` variables) equals `4D U(1)` (`0.8377223347403859` across `7` variables) to machine precision (`COMPUTED` from scratch).
2. **Reversed 4D vs. 5D Stiffness (`COMPUTED` + `PROVED`):** Non-asymptotically-free `5D SU(2)` is **strictly stiffer** than `4D SU(2)` on both flat (`0.21922359 * 4 ≈ 0.87689437` vs `5D U(1)` `0.87689437 > 0.83772233`) and frustrated (`0.15010369 * 4 ≈ 0.60041476 > 0.11520846 * 4 ≈ 0.46083385`, matching `U(1)` `0.60041408 > 0.46083336` up to $10^{-6}$ FD step) open-cell boundaries (`COMPUTED` from scratch), directly violating the dual litmus. Frustrated open boundaries lift global conjugation symmetry (`0` Hessian zero modes), leaving both theories gapped locally while failing dimensionality ordering.
3. **2-Scale Monte Carlo Coarse-Variance Leakage (`RECORDED-MC`):** Freezing coarse 2-skeleton links (`0.0` boundary mutation) on `4^4` (`4D SU(2)`, `4D U(1)`) and `4^3 x 2^2` (`5D SU(2)`) shows the 5D Creutz transition jump (`mean_plaq_1x1`: `0.3961` at `1.50` to `0.7020` at `2.25`) while `4D SU(2)` coarse-surviving Polyakov variance fraction rises to `86.37%` (`2.25`), `94.03%` (`3.00`), and `79.07%` (`5.00`), demonstrating that fixed-scale conditional fiber contraction fails to control coarse holonomy uniformly in $\beta_W$.

---

## 5. Branch B2: Unconditional 4D SU(3) Multi-Link 2B3 Mass Gap Past 0.8320 to beta_W = 0.8322

### 5.1 Three-Block `2B3` Gauss-Seidel Decomposition (`PROVED`, Theorem 10)

Inside an even-site 8-link star $S_8(v)$ (after gauge-fixing $e_b = I$ for exterior link $\ell \ni e_a$), partition $S_8(v) \setminus \{e_b\} = B_3^{(0)} \sqcup B_3^{(1)} \sqcup \{e_{-a}\}$ into three sequential blocks: $B_3^{(0)} = \{e_a, e_c, e_{-c}\}$ (T-junction hub $e_a$, conditionally independent arms $e_c, e_{-c}$), $B_3^{(1)} = \{e_{-b}, e_d, e_{-d}\}$, and antipodal singleton $\{e_{-a}\}$. Integrating $e_c, e_{-c}$ given $U_a$ and complement $R_4 = \{e_d, e_{-d}, e_{-b}, e_{-a}\}$ replaces two frozen staples in the field of $e_a$ by two annealed potentials $\Phi_{\pm c}(U_a) = \ln Z_{SU(3)}(M_{5,\pm c} + S_{a,\pm c}^\dagger U_a)$. Splitting each $\Phi_{\pm c}$ at linear order using $G_{\pm c} = \mathbb{E}_{\mu_{M_{5,\pm c}}}[U_{\pm c}]$ shrinks the effective linear staple matrix $M_{\mathrm{eff}} = M_4 + S_{a,c} G_c + S_{a,-c} G_{-c}$ from $\mathcal{D}_6$ ($\|M_6\|_{\mathrm{op}} \le 6$) into the **shifted parabolic-deltoid domain** $\mathcal{D}_{\mathrm{eff}}(4, 2\rho_5, 6 + 2\delta_5)$ (Theorem 6), while leaving only the exact integral remainder $R_{\pm c}(U_a) = \gamma_W^2 \int_0^1 (1-t)\, Q_{M_{5,\pm c} + t W}(W)\,dt$ with **zero commutator drop**. Monotone iteration across the exact 5-coordinate symmetry-reduced `2B3` Dobrushin operator $b_5 + T_5 s \le s$ (Theorem 10) yields unconditional contraction $\alpha_{2B3} = 6 c_m s_0 < 1$, certified physical mass-gap lower bound $0 < m_{\mathrm{phys}}^{\mathrm{lb}} \le -\frac{1}{2}\ln\alpha_{2B3}$ (proved via the all-orders geometric-tail upper envelope $\alpha_{2B3} U_N(2 m_{\mathrm{phys}}^{\mathrm{lb}}) \le 1 \implies \forall M \in \mathbb{N},\; \alpha_{2B3} S_M(2 m_{\mathrm{phys}}^{\mathrm{lb}}) \le 1$ in Theorem 11), and unrestricted $L^2(\mu_W)$ spectral gap $\rho_{\mathrm{unr}} \ge (1 - \alpha_{2B3})(1 - 6 c_{1,6})\lambda_{1,6} > 0$ (uniform in all even $L \ge 4$ and $\mathbb{Z}^4$ [10, 20, 22, 23]).

### 5.2 Sharp Deltoid SOS, 16-Piece Quadrature, Degree-2 `TM4`, and Holley-Stroock Transfer (`PROVED` + `UPSTREAM-ARB256`)

Four mathematical sharpenings reduce oscillation and Hessian conservatism cleanly:

1. **Sharp $\mathbb{Z}_3$-Invariant $SU(3)$ Deltoid Sum-of-Squares (Theorem 12):** Without any range restriction on $X$, the homogeneous quartic identity
   $$256\, D_S(S, X, Y) \;=\; (8X + 3S)^2\big((8X + 13S)^2 + 8 S^2\big) + 2W\big((8X + 12S)^2 + 27 S^2\big) + W^2, \quad W = 16Y^2 - 48X^2 - 27S^2, \tag{5.1}$$
   proves $y_0^2 - 3 x_0^2 \le 9/16$ everywhere on $SU(3)$ (sharp at $\cos\theta = 1/4$).
2. **Unitary-Entry Duality & Exact 16-Piece $t$-Split (Theorem 13):** Averaging row-$k$ and column-$k$ unitarity eliminates off-diagonal matrix parameters inside dual $Q$-bounds, while partitioning $t \in [0, 1]$ into 16 subintervals with exact weights $(33 - 2r)/512$ ($\sum_{r=1}^{16} = 1/2$) across `2,269` active adaptive 3D Weyl bins tightens $\mathrm{osc}^{\mathrm{ub}}$ to `0.016846`.
3. **Degree-2 4D Taylor Models (`TM4`, 15 monomials + multilinear corner hull) & Exact Rump Hermitian Cholesky [15]:** Writing scaled singular values $x_i = m_i / \gamma_W$ ($x_{\max} = k_{\mathrm{froz}} + \epsilon$) and normalized $\mathbb{Z}_3$-reduced phase $\phi = \frac{\pi}{3} t$ ($t \in [0, 1]$), each Stage C spectral hyperrectangle in `data/ym_c7_2b3_su3_08322_cert.json` uses the 4D coordinates $(u_0, t, a_{2,x}, b_{2,x})$, where $u_0 = x_0 / x_{\max} \in [0, 1]$, $(a_{2,x}, b_{2,x}) = x_2(\cos(\pi t), -\sin(\pi t))$ lies in the lower half-plane ($b_{2,x} \in [-x_{\max}, 0]$), and $a_{2,x} = x_2\cos(\pi t)$ switches sign at $t = 1/2$ ($\phi = \pi/6$): Sector $A$ ($t \in [0, 1/4]$) and Sector $B$ ($t \in [1/4, 1/2]$) obey $a_{2,x} \in [0, x_{\max}]$, whereas Sector $C$ ($t \in [1/2, 1]$) obeys $a_{2,x} \in [-x_{\max}, 0]$. Thus the exact 4D partition domain is the union
   $$\Omega(x_{\max}) \;=\; \Big([0, 1] \times [0, \tfrac{1}{2}] \times [0, x_{\max}] \times [-x_{\max}, 0]\Big) \;\cup\; \Big([0, 1] \times [\tfrac{1}{2}, 1] \times [-x_{\max}, 0] \times [-x_{\max}, 0]\Big)$$
   of exact 4D Lebesgue volume $x_{\max}^2$. Across every Stage C box (verified in pure stdlib for per-box containment inside $\Omega(x_{\max})$, non-crossing of $t = 1/2$, sign switch on $a_{2,x}$, pairwise disjoint open interiors, and exact volume sum $x_{\max}^2$, `diff = 0`), all `10` irreducible $M \le 2$ Witten Laplacian sectors [8] plus the exact $M \ge 3$ analytic floor $32/3 - 4\gamma_W x_{\max}$ are bounded at 256-bit Arb precision (`max_rump_err <= 0.6500` on `0.8321`/`0.8322`, `<= 0.9798` on `0.8250`; CG completeness error `<= 3.697e-76`, Peter-Weyl unitarity error `<= 5.602e-76`).
4. **Holley-Stroock Transfer (Theorem 8) & Star-Shaped `m`-Space Inclusion (Theorem 14):** Bounding $R_{\pm c}$ via $e^{2\mathrm{osc}^{\mathrm{ub}}}$ yields $c_m \ge e^{2\mathrm{osc}^{\mathrm{ub}}} c_{1,\mathrm{eff}}$ and $c_2 \ge \gamma_W^2 V_6 e^{2\mathrm{osc}^{\mathrm{ub}}} / \lambda_{1,\mathrm{eff}}$. For $s = \beta_{\mathrm{lo}}/\beta_{\mathrm{hi}} \in (0, 1)$, whenever $s\epsilon_1 \le \epsilon_2$, $s d_1 \le d_2$, and $s\epsilon_1 \le k$, $s \cdot \mathcal{D}(k, \epsilon_1, d_1) \subset \mathcal{D}(k, \epsilon_2, d_2)$ holds identically in $m$-space, enabling `m2b3_08321` to certify fresh Stage A/B leaves while inheriting `m2b3_08322`'s exact $m$-subbox Stage C bounds (`vol diff == 0`).

### 5.3 Certified 4D `SU(3)` `2B3` Milestones & Clean-Room Audits

| Milestone | Exact $\beta_W$ | SZZ Mult. | `> 0.8320`? | $\rho_5^{\mathrm{ub}}$ / $\delta_5^{\mathrm{ub}}$ (`Stage A`) | $\mathrm{osc}^{\mathrm{ub}}$ (`Stage B`) | $c_{1,6}^{\mathrm{ub}}$ ($\lambda_{1,6}^{\mathrm{lb}}$) | $c_{1,\mathrm{eff}}^{\mathrm{ub}}$ ($\lambda_{1,\mathrm{eff}}^{\mathrm{lb}}$) | **$\alpha_{2B3}^{\mathrm{ub}}$** (`< 1`) | **$m_{\mathrm{phys}}^{\mathrm{lb}}$** (`> 0`) | **$\rho_{\mathrm{unr}}^{\mathrm{lb}}$** (`> 0`) |
|---|---|---:|---|---|---|---|---|---|---|---|
| **`m2b3_08250`** | `33/40` (`0.8250`) | `4.4000x` | Above `0.8150` | `0.28913` / `0.43987` | `0.017086` | `0.091486` (`2.1350`) | `0.087731` (`2.2350`) | **`0.996316`** | **`0.0018456`** | **`0.0035483`** |
| **`m2b3_08321`** | `8321/10000` (`0.8321`) | `4.4379x` | **YES** | `0.29182` / `0.44250` | `0.016840` | `0.091208` (`2.1600`) | `0.088155` (`2.2560`) | **`0.999681`** | **`0.0001596`** | **`0.0003122`** |
| **`m2b3_08322`** | `4161/5000` (`0.8322`) | **`4.4384x`** | **YES** | `0.29185` / `0.44298` | `0.016846` | `0.091200` (`2.1600`) | `0.088159` (`2.2560`) | **`0.999685`** | **`0.0001576`** | **`0.0003083`** |

*Evidence split:* Stage A (`334`–`353` leaves), Stage B (`209` / `2,269` bins), and Stage C leaf sweeps (`3,544`–`18,010` + `2,615`–`16,663` leaves) are **`UPSTREAM-ARB256-CERTIFIED`**; Stage B weights/`osc`, Stage C exact 4D domain containment inside $\Omega(x_{\max})$ & pairwise disjointness & volume `x_max^2` & $M \ge 3$ floors & outward $c_1$, star-shaped `0.8321 in 0.8322`, and all Stage D `5x5` witnesses, rational all-orders upper-envelope bounds $\alpha_{2B3} U_3(2 m_{\mathrm{phys}}) \le 1$, and outward `-ln(alpha)/2` bounds are **`COMPUTED`** from scratch in pure Python stdlib AND **`PROVED`** (Theorem 11 & Theorem 15 prove $\forall M \in \mathbb{N},\; \alpha_{2B3} S_M(2m_{\mathrm{phys}}) \le 1$ in Lean `4.34.1`, rigorously implying $m_{\mathrm{phys}} \le -\frac{1}{2}\ln\alpha_{2B3}$ from the exponential series without relying on a lower-bound partial sum).

Diagnostic `cleanroom_checks_headline` (`RECORDED-MC`, at $\beta_W = 0.8322$): `commutator_fd` gives `antisym_opnorm = 0.058208 > 0.05` and `|adj - opp| = 0.00e+00`; all 6 Haar-$SU(3)$ `80k` backgrounds (`p6I: 0.214726`, `m3I: 0.172368`, `diag_6_0_0: 0.236418`, `diag_6_4_4: 0.224643`, `noncomm_q8: 0.228258`, `parab_4_4_0: 0.228220`) lie strictly below `V_max = 0.238000`; and 10,000 shifted-domain matrices all stay inside $\mathcal{D}_{\mathrm{eff}}$ (`max_SD1 = -0.5357`, `max_SP1 = -1.4629`, `max_SP2 = -1.4423`, `max_SP3 = -3.0878`, all `< 0`).

### 5.4 Dual-Litmus Separation & `4D SU(2)` $L^2$ Cap (`PROVED` + `COMPUTED` + `KILLED`)

- **4D `U(1)` at $\beta = 1.01$ (`PROVED` / `COMPUTED`):** $c_1^{U(1)}(1.01) = 1.01/\sqrt{2} = 0.714178 \gg c_1^* = (\sqrt{37}-5)/12 \approx 0.090230$, giving $S_6$ denominator $-4.202834 < 0$ (contraction fails cleanly).
- **5D `SU(2)` at $\beta_W = 2.25$ (`PROVED` / `COMPUTED`):** $c_1^{\mathrm{Haar}}(2.25) = 2.25/(2\sqrt{3}) = 0.649519$, giving $(8 c_1^{\mathrm{Haar}})^2 = 27 \gg 1$ (contraction fails cleanly).
- **`4D SU(2)` $L^2$ `B_3` Cap (`KILLED`):** Capped algebraically at $2\sqrt{3}(\sqrt{153}-9)/36 = 0.324213 \ll 0.5325$; exceeding `0.5325` on 4D `SU(2)` via $L^2$ Poincaré on $S_8$ is **`KILLED`**.

---

## 6. Track YM-C8: Unprojected 2x Character Descent vs. Three-Part Tomboulis Ratio Obstruction

### 6.1 Unprojected `2x` $D_4 \circ P_r$ Flow vs. 1-Step Wilson Projection (`UPSTREAM-ARB256` + `COMPUTED` + `PROVED`)

Under 1-step Wilson projection, `4D SU(2)` `D_4 o P_4` crosses from contraction to expansion at exact bracket **$\beta_{\mathrm{cross}}^{(W)} = 1.5891408458$** (`COMPUTED` from scratch in pure stdlib via 60-digit outward Bessel $I_2/I_1$). Retaining all higher characters in **exact unprojected** $D_4 \circ P_4$ flow (`UPSTREAM-ARB256-CERTIFIED`, 1024-bit Arb) relaxes the Wilson weight onto the Heat-Kernel trajectory within 2–3 steps and drives $\rho_{1/2}$ into the strong-coupling basin ($\beta_W \le 0.5325$) in finite steps $K = [0, 2, 4, 7, 10, 18, 37, 77]$ across $\beta_W \in \{0.5, 0.835, 1.5, 2.25, 3.0, 5.0, 10.0, 20.0\}$, matching `4D SU(2)` HK identically; `4D SU(3)` HK enters $\beta_W \le 0.8350$ in $K = [0, 0, 1, 3, 4, 7, 16, 34]$ steps (`UPSTREAM-ARB256-CERTIFIED`). Meanwhile both negative controls fail: `4D U(1)` Wilson expands strictly at every $\beta \ge 1.01$ ($\Delta\beta \ge +0.351384$, `COMPUTED` from scratch) and `5D SU(2)` expands everywhere above its Creutz points (`+0.2030` HK at `0.835` up to `+19.4154` at `20.0`, `COMPUTED` at `5.0, 20.0`).

### 6.2 Three-Part Tomboulis `2^4 -> 1^4` Ratio Obstruction (`KILLED` + `PROVED` + `COMPUTED`)

Attempting to close a simultaneous two-sided reflection-positivity interpolating window $[\alpha_{\min}^{\mathrm{RP}}, \alpha_{\max}^W]$ controlling $Z_{\mathrm{tw}}(2L) \le \mathcal{N}(\alpha) Z_{\mathrm{tw}}(L)$ and $Z_{\mathrm{per}}(2L) \ge \mathcal{N}(\alpha) Z_{\mathrm{per}}(L)$ on `2^4 -> 1^4` [9, 17] encounters **three independent proved obstructions**:

1. **Obstruction (A) — Empty Wilson $\alpha$-Window Above $\beta_{\mathrm{cross}}^{(W)} = 1.5891408458$ (`PROVED` Theorem 21 + `COMPUTED`):** RP transverse factorization requires $\alpha \ge \alpha_{\min}^{\mathrm{RP}} = 1.0$, whereas 1-step Wilson character contraction requires $\alpha \le \alpha_{\max}^W(\beta_W) < 1$: $\alpha_{\max}^W = 0.921291$ (`2.25`), `0.898884` (`3.0`), `0.913728` (`5.0`), `0.952195` (`10.0`), `0.975459` (`20.0`) — all bisected from scratch in pure stdlib.
2. **Obstruction (B) — Exact `2^4 -> 1^4` Vortex-Ratio Sign Inversion & `192 x 192` Toron Hessian (`PROVED` Theorem 22 + `COMPUTED` + `RECORDED-MC`):** In empirical TI Monte Carlo (`ym_c8_phase1b_seam_and_hessian.json`, `RECORDED-MC`), $\Delta_{\mathrm{ratio}} = \ln R_{\mathrm{exact}}(2^4) - \ln R_{\mathrm{MK}}(1^4)$ flips from positive (`+0.4877` at `2.25`, `+0.2108` at `2.50`) to negative (`-0.0011` at `2.75`, `-0.0739` at `2.85`, `-0.1247` at `3.00`, `-0.3569` at `4.00`, `-0.5753` at `5.00`). From-scratch exact `192 x 192` Hessian diagonalization (`COMPUTED` in `scripts/verify_bundle.py`, `~0.33s`) proves the exact structural cause: periodic vacuum has `57` zero modes (`45` gauge + `12` Polyakov with `6` quartic commutator modes, exponent $135/2 + 6/4 = 69$) whereas the flat `SU(2)` toron saddle $U_0 = i\sigma_1, U_1 = i\sigma_3$ (`max_err = 0.0`, Theorem 24) has `48` gauge zero modes and `144` quadratic modes (`min eig = 0.5`, `0` quartic modes, exponent $144/2 = 72$, $\Delta F_{\mathrm{1-loop, nz}} = -2.6696$), forcing $F_v(2^4) \sim 3\ln\beta$ vs $F_v(1^4) \sim \frac{9}{4}\ln\beta$ ($+\frac{3}{4}\ln\beta$ deficit).
3. **Obstruction (C) — Ito-Seiler `2^4 -> 1^4` Bulk Normalization Deficit (`PROVED` Theorem 20 + `COMPUTED`, [18]):** Any `2^4 -> 1^4` two-sided lower bound on $Z_{\mathrm{per}}$ incurs the exact rational factor $2^{43} / (3^4 \cdot 5^{12} \cdot 7^4) = 8796093022208 / 47480712890625 \approx 0.185256 < 1/5$ (`+1.686016` nats per cell), exceeding 1-step `SU(2)` HK $\rho_{1/2}$ log-gain at every coupling (`1.59x` at `0.80`, `7.77x` at `1.50`, `19.30x` at `2.25`, `35.88x` at `3.00`, `104.82x` at `5.00`, `1768.36x` at `20.0`).

### 6.3 $2^4$ Negative-Control Separation and Finite-Size Scaling (`COMPUTED` + `RECORDED-MC`)

At $\beta = 5.0$ on $2^4$, half-flux `U(1)` forces exact classical saddle action $\Delta S_{\min}^{U(1)} = 16(1 - \cos(\pi/4))\beta > 4.6862\beta$ (Theorem 23; `COMPUTED`), giving $F_v^{U(1)}(5.0) = 21.3922$ ($R = 5.123 \times 10^{-10}$, `RECORDED-MC`) vs flat `SU(2)` toron $F_v^{SU(2)}(5.0) = 5.0845$ ($R = 6.192 \times 10^{-3}$), a `1.209e+7x` separation, while `5D SU(2)` $2^5$ gives $F_v^{5D}(5.0) = 9.2092$ (`61.9x` smaller than `4D SU(2)`). On larger `(4,4,2,2)` twisted planes (`RECORDED-MC`), $F_v$ drops sharply relative to $2^4$ (`0.1022 +/- 0.0278` at `2.25`, `0.2399 +/- 0.0396` at `3.0`, `0.8943 +/- 0.1008` at `5.0`).

---

## 7. Sanitized Archival Study Predictions Outcome Archive

`data/study_predictions_archive.json` records the locally logged study hypotheses from `YM-C7` (`2026-11-29T08:33:22Z`) and `YM-C8` (`2026-11-29T13:11:02Z`) with **`external_timestamp_authority: false`**. Both confirmed bounds and negative/unreached branches are archived candidly:

- `C7_P0_1` & `C7_P0_2` (`d=3,4,5` Creutz, scale-$L$, BCH, Tomboulis `0.185256`): **`CONFIRMED`**.
- `C7_P1A` (Phase 1A conditional-Poincaré dual litmus + coarse Polyakov leakage): **`CONFIRMED_KILL_OF_BRANCH_A`**.
- `C7_P1B_core` (`2B3` past `0.8320` + dual litmus): **`CONFIRMED`** (`0.8321`, `0.8322` = `4.4384x` SZZ).
- `C7_P1B_stretch` (`[0.8350, 0.8800]` stretch & `4D SU(2)` $L^2$ lift): **`UNREACHED_AND_SU2_L2_KILLED`** (Holley-Stroock $e^{2\mathrm{osc}} \approx 1.0343$ caps `2B3` near `0.8322`; `4D SU(2)` $L^2$ `B_3` cap `0.324213 << 0.5325`).
- `C8_P0_1`, `C8_P1_1`, `C8_P2_1` (unprojected flow `K=[0,2,4,7,10,18,37,77]`, `1.209e+7x` `SU(2)/U(1)`, `12` Lean targets): **`CONFIRMED`**.
- `C8_P0_2` (two-sided Tomboulis window across `[0.835, 5.0]`): **`TOMBOULIS_TWO_SIDED_WINDOW_KILLED`**.

---

## 8. Open Frontier Walls (Clay Millennium & Crossover Windows) and Offline Verification

### 8.1 Strictly `OPEN` Frontier Boundaries

1. **Continuum 4D Yang-Mills Existence and Mass Gap ($a \to 0$): `OPEN`.** All unconditional mass-gap bounds proved here hold on the 4D Euclidean Wilson lattice $\mathbb{Z}^4$ in the strong-coupling regime ($\beta_W \le 0.8322$ on $SU(3)$). Constructing a scaling limit $a \to 0$ obeying all Osterwalder-Schrader axioms with strict physical mass gap $m_{\mathrm{phys}} > 0$ [14] remains strictly **`OPEN`**.
2. **Non-Perturbative Intermediate Crossover Windows: `OPEN`.** Between the strong-coupling thresholds proved unconditionally (`0.8322` here on $SU(3)$, `0.5325` in `gcy-p67` on $SU(2)$) and the ultraviolet Balaban [13] / chessboard thresholds (`~106` / `~55`, cf. `gcy-p73` [25]), the windows **`(0.8322, ~106)`** (`4D SU(3)`) and **`(0.5325, ~55)`** (`4D SU(2)`) remain strictly **`OPEN`**.
3. **Structural Origin of Both Open Barriers:** Pushing unconditional $SU(3)$ Poincaré bounds past `~0.835` requires avoiding the Holley-Stroock factor $e^{2\mathrm{osc}}$ on annealed 2/3-link Witten Laplacians, while converting unprojected $D_4 \circ P_4$ contraction into a two-sided lattice bridge requires conditional twisted-sector Poincaré/log-Sobolev contraction (canceling $Z_{\mathrm{bulk}}$ before blocking) or blocking at scales $L \ge 4$ rather than `2^4 -> 1^4`.

### 8.2 Offline Verification Protocol (`0` AST Asserts, `zero_write = True`)

From inside the unpacked `gcy-p86-ym-su3-08322-and-obstructions-v1/` directory (`0` bytes written inside the directory):

```bash
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
python -B -O -I scripts/verify_bundle.py
python -B -O -I scripts/verify_bundle.py --skip-lean
python -B -O -I scripts/verify_bundle.py --with-arb
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```

`scripts/verify_bundle.py` contains `0` Python AST `assert` statements, requires zero third-party packages in default and `--exact-stdlib` modes (`--with-arb` lazily imports optional `flint` and `mpmath`), rejects `19/19` isolated `python -B -O -I` planted negative controls (including out-of-domain and `t = 1/2` sign-spoofed Stage C boxes plus a borderline wrong-direction Taylor witness), compiles BOTH `YMC7Certified.lean` and `YMC8Certified.lean` under `-DwarningAsError=true` inside temporary directories, replays `CheckReplay.lean` at `trustLevel = 0`, re-hashes all `27` target signatures and `164` helper definitions directly in Python, rejects `2/2` tampered pins, and individually refutes all `28/28` planted Lean false controls (`16` in `YMC7Certified_planted_fail.lean` + `12` in `YMC8Certified_planted_fail.lean`), while enforcing strictly fail-closed `--lean` and `LEAN_BIN` resolution.

---

## 9. Attribution (Shoulders of Giants) and References

[1] K. G. Wilson, *Confinement of quarks*, Phys. Rev. D **10** (8), 2445–2459 (1974). DOI: `10.1103/PhysRevD.10.2445`.
[2] K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*, Ann. Phys. **110** (2), 440–471 (1978). DOI: `10.1016/0003-4916(78)90039-8`.
[3] M. Creutz, *Confinement and the critical dimensionality of space-time*, Phys. Rev. Lett. **43**, 553 (1979).
[4] M. Creutz, *Monte Carlo study of quantized $SU(2)$ gauge theory*, Phys. Rev. D **21**, 2308 (1980).
[5] A. H. Guth, *Existence proof of a nonconfining phase in four-dimensional $U(1)$ lattice gauge theory*, Phys. Rev. D **21** (8), 2291–2307 (1980). DOI: `10.1103/PhysRevD.21.2291`.
[6] E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics, Vol. 159, Springer-Verlag, Berlin (1982). DOI: `10.1007/3-540-11559-5`.
[7] J. Fröhlich and T. Spencer, *Massless phases and symmetry restoration in abelian gauge theories and spin systems*, Commun. Math. Phys. **83** (3), 411–454 (1982). DOI: `10.1007/BF01213755`.
[8] E. Witten, *Constraints on supersymmetry breaking*, Nucl. Phys. B **202**, 253 (1982).
[9] E. T. Tomboulis, *Permanent confinement in four-dimensional non-Abelian lattice gauge theory*, Phys. Rev. Lett. **50**, 885 (1983).
[10] R. L. Dobrushin and S. B. Shlosman, *Constructive criterion for the uniqueness of Gibbs field*, in *Statistical Physics and Dynamical Systems: Rigorous Results*, Progress in Physics, Vol. 10, Birkhäuser, Boston, pp. 347–370 (1985). DOI: `10.1007/978-1-4899-6653-7_20`.
[11] R. Kotecký and D. Preiss, *Cluster expansion for abstract polymer models*, Commun. Math. Phys. **103** (3), 491–498 (1986). DOI: `10.1007/BF01211762`.
[12] R. Holley and D. W. Stroock, *Logarithmic Sobolev inequalities and stochastic Ising models*, J. Stat. Phys. **46** (5–6), 1159–1194 (1987). DOI: `10.1007/BF01011161`.
[13] T. Balaban, *Large field renormalization II. Localization, exponentiation, and bounds for the $\mathbf{R}$ operation*, Commun. Math. Phys. **122** (3), 355–392 (1989). DOI: `10.1007/BF01238433`.
[14] A. Jaffe and E. Witten, *Quantum Yang-Mills Theory*, Clay Mathematics Institute problem description (2000/2006).
[15] S. M. Rump, *Verification of positive definiteness*, BIT Numer. Math. **46** (2), 433–452 (2006). DOI: `10.1007/s10543-006-0056-1`.
[16] R. Fernández and A. Procacci, *Cluster expansion for abstract polymer models. New bounds from an old approach*, Commun. Math. Phys. **274** (1), 123–140 (2007). `arXiv:math-ph/0605041`. DOI: `10.1007/s00220-007-0279-2`.
[17] E. T. Tomboulis, *Confinement for all values of the coupling in four-dimensional $SU(2)$ gauge theory*, `arXiv:0707.2179` (2007).
[18] K. R. Ito and E. Seiler, *Further discussion of Tomboulis' approach to the confinement problem*, `arXiv:0803.3019` (2008) (building on `arXiv:0711.4930`, 2007).
[19] F. Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval arithmetic*, IEEE Trans. Comput. **66** (8), 1281–1292 (2017). DOI: `10.1109/TC.2017.2690633`.
[20] H. Shen, R. Zhu, and X. Zhu, *A stochastic analysis approach to lattice Yang-Mills at strong coupling*, Commun. Math. Phys. **400** (2), 805–851 (2023). `arXiv:2204.12737`. DOI: `10.1007/s00220-022-04609-1`.
[21] Sonny, *Exact 2nd-Order Strong-Coupling Bare-$g$ Adjoint Hopping Suppression and Spin-Network Diagonalization for $SU(N)$ Lattice Yang-Mills (`gcy-p54-v2`)*, Zenodo (2026). DOI: `10.5281/zenodo.24570349`.
[22] Sonny, *Certified Strong-Coupling Block-Contraction Bounds, with Conditional Correlation-Decay and Langevin Spectral-Gap Consequences, for Four-Dimensional Lattice Yang-Mills Theory (`gcy-p66`)*, Zenodo (2026). DOI: `10.5281/zenodo.24574537` (Concept DOI `10.5281/zenodo.24574536`).
[23] Sonny, *Unconditional Strong-Coupling Correlation-Decay and Unrestricted $L^2$ Langevin Spectral-Gap Bounds for Four-Dimensional Lattice Yang-Mills Theory ($SU(3)$ to $\beta_W = 0.7230$, $SU(2)$ to $\beta_W = 0.5325$), Exact Rooted Plaquette-Complex Counts $c(15)$–$c(20)$, and Finite-Volume $(2 \times 2) \times \infty$ $SU(2)$ Transfer-Matrix Gaps (`gcy-p67`)*, Zenodo (2026). DOI: `10.5281/zenodo.24592592` (Concept DOI `10.5281/zenodo.24592591`).
[24] Sonny, *Four-Dimensional Lattice Yang-Mills Addendum: Exact Adjoint-Isometry Equivalence, Rooted Complex Count $c(21) = 796,719$, Multi-Link Obstruction Theorems, and Clean-Room Haar Audits (`gcy-p67-ym-c21`)*, Zenodo (2026). DOI: `10.5281/zenodo.24633414` (Concept DOI `10.5281/zenodo.24633413`).
[25] Sonny, *Four-Dimensional Yang-Mills Continuum-UV Interface: `HasExcitations` Structural Bridge, Crossover Collapse, Frustrated $SU(2)$ Collar Zero Modes, and Standalone Zero-Mathlib Lean 4 Core (`gcy-p73`)*, Zenodo (2026). DOI: `10.5281/zenodo.24633620` (Concept DOI `10.5281/zenodo.24633619`).
