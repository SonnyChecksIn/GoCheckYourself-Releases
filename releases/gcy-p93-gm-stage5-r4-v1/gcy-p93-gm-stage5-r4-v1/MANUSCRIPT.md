# Guth-Maynard Stage 5 Branch R4: Continuous Sigma-Interval Closure, Unconditional k=3 Threshold-Splitting, and Explicit Crossover Thresholds

- **Bundle ID:** `gcy-p93-gm-stage5-r4-v1` (Version `1.0.0`, GCY Standard `gcy-standard/2026`)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **License:** CC BY 4.0 (`LICENSE`)
- **Cryptographic Integrity Anchor:** The published archive `SHA-256` digest is the root cryptographic integrity anchor for this deposit; `SHA256SUMS.txt` and `scripts/verify_bundle.py` guard every member file against drift.

---

## 1. Executive Summary and Evidence Taxonomy

This deposit establishes explicit, machine-checked bounds for Stage 5 Branch `R4` of the Guth-Maynard zero-density framework (`arXiv:2405.20552`) across the intermediate Dirichlet polynomial band $\sigma \in [7/10, 8/10]$, separating analytic proofs, zero-Mathlib Lean `4.34.1` algebraic/convexity theorems, `256`-bit `flint.arb` rigorous interval computations, cited external literature, and explicit `OPEN` walls:

1. **Continuous $\sigma$-interval closure on $[7/10, 8/10]$ (`PROVED` + `COMPUTED (arb)`):**
   For $\alpha \in [1/100, 5/(6 + 10\sigma)]$ across all $\sigma \in [7/10, 8/10]$, fixed exponent signs reduce the interval bound on each adaptive $\sigma$-box to a maximum of affine functions in $\sigma$ (`PROVED` convexity + Lean theorem `theta_convex_tangent_int`). Rigorous upper bounds over the adaptive `flint.arb` $\sigma$-cover (`COMPUTED (arb)`) give:
   - $T_1 \ge T_{\mathrm{sliver}} = 10^{1,413,240.104}$ (`ceil = 1,413,241`, under $|b_n| \le \tfrac{1}{2} d_2(n)$, `74` subintervals, peak box `[2459/3200, 9837/12800]`),
   - $10^{420,324.5361}$ (`ceil = 420,325`, under $|b_n| \le 1$, `59` subintervals, peak box `[2459/3200, 9837/12800]`),
   - Component 1a continuum upper bound $\log_{10} T_1 = 264,301.6755$ (`ceil = 264,302`, `57` subintervals, peak box `[4819/6400, 9639/12800]`).
   This sliver onset sits more than $2.0589 \times 10^6\times$ lower in $\log_{10} T$ (`ratio_bellotti_over_sliver_log10 = 2,058,937.5`) than Bellotti's $\exp(6.7 \times 10^{12}) \approx 10^{2.90977303 \times 10^{12}}$ (`arXiv:2405.12545`). Note that these two thresholds govern different regimes and directions rather than a head-to-head comparison: Bellotti's $\exp(6.7 \times 10^{12})$ is the upper height limit of her explicit log-free zero-density estimate near the $1$-line ($\sigma \in [\alpha_0, 1]$, $\alpha_0 \in [0.985, 0.9927]$), whereas $T_{\mathrm{sliver}}$ is the lower onset height for the small- and intermediate-$N$ Guth-Maynard `R4` band on $\sigma \in [7/10, 8/10]$; the ratio simply confirms that the `[7/10, 8/10]` onset sits well below the $\exp(6.7 \times 10^{12})$ reference ceiling used in downstream checks.
2. **Unconditional `k=3` (`R4`) Key Proposition vs. `k=2` `L^2-Energy1` boundary (`PROVED` + `CITED` + `CONDITIONAL` + `OPEN`):**
   - Primary-source audit (`CITED`, `arXiv:2405.20552` `L280` / `L1909`): `lmm:SpectralBound` (`ImBound`) uses $\|a\|_2^2 \le MD$ on Terms 0-4, whereas `lmm:Energy1` (Terms 5-7) requires $\|a\|_\infty$; obtaining `thrm:LargeValues` under $\ell^2$ normalization alone remains `OPEN`.
   - For `R4` (`k=3`), outside $\sigma \in (0.7285, 0.7637)$ Components 1b ($k=4$) and 3 ($k=3$) MVT/HM bounds overlap directly (`PROVED` in Lean `kp_k3_*`, `k4_k3_hm_overlap_above_42_55`); inside `up_4 < lo_3`, Threshold-Splitting $a_m = a_m^{(\le B)} + a_m^{(> B)}$ ($B = M_{\mathrm{sub,hi}}^\delta$, $\delta \in [1/1000, 55/1000]$) pairs `lmm:SpectralBound` ($D_3$) and `lmm:Energy1` ($\|a^{(\le B)}\|_\infty \le B$) on the main part with direct MVT plus $d_6^q \le d_{6^q}$ ($q \in \{3,4,5\}$, `PROVED` in Lean `choose_pow_le_choose_pow_r`, `dk_prod_pow_le_dkq`) and `(V/2)^{-2}` factor `4` on the tail (`PROVED` + `CITED` GM Terms 0-4 and Energy 1).
   - For `k=2`, `TrackA_norm` ($|a_m| \le 1$, unconditional) gives $\sigma = 3/4$ crossover ceilings `467` (vs. KLN) and `1,283` (vs. Ingham) (`COMPUTED (arb)`). `TrackB_core_k2` ($d_{im} = \sqrt{D_2}$ across all 8 terms) gives `1,211` (vs. KLN) and `3,460` (vs. Ingham), and `TrackB_full_uncond` (unconditional `R4` small-$N$ branch plus `k=2`) gives `172,205` (vs. KLN) and `350,325` (vs. Ingham), both explicitly `CONDITIONAL` on the open $k=2$ `L^2-Energy1` hypothesis. The purely unconditional sup-norm path `TrackB_k2_sup_uncond` ($\|a\|_\infty \le \tfrac{1}{4} d_{4,\max}(M)$) gives $\log_{10} N = 2.103167773 \times 10^{12} > \log_{10} N_{\mathrm{Ingham}} = 1.745863817 \times 10^{12}$ at $T = \exp(6.7 \times 10^{12})$, leaving unconditional replacement of $T^{o(1)}$ at $k=2$ `OPEN`.
3. **Spillover MVT coverage for $\sigma \ge 39/50$ (`PROVED` + `COMPUTED (arb)`):**
   Removing the `alpha_s < 1` spillover guard ensures MVT spillover over $[M_{\mathrm{kp,max}}, \max(8 M_{\mathrm{kp,max}}, M_{\mathrm{top}})]$ is always evaluated, and Lean theorem `k3_covers_spill_ge_39_50` (`PROVED`) establishes continuous Component 3 coverage up to $a_{\max} = 5/(6 + 10\sigma)$ for all $\sigma \ge 39/50 = 0.78$.
4. **Heuristic-free `C_mid` envelope and all-$T \ge T_{\mathrm{sliv\_chk}}$ monotonicity (`PROVED` + `COMPUTED (arb)`):**
   Zero-heuristic box envelopes evaluated at both $T_{\mathrm{sliv\_chk}} = 10^{1,413,251}$ and Bellotti's upper anchor $\exp(6.7 \times 10^{12})$ across `400` `k=2` boxes and `40` `R4` boxes attain their binding worst-case values at the lower anchor $T_{\mathrm{sliv\_chk}} = 10^{1,413,251}$ (strictly larger than at $\exp(6.7 \times 10^{12})$ by proved monotonicity): `k=2` worst `2.7687608e-1170` (`worst_C_mid_k2_continuum`) and `R4` worst `1.9311995e-420` (`worst_C_mid_r4_continuum`, overall `worst_C_mid_over_lT250_above_Tsliver = 1.9311995e-420`). Normalizing by $(\log T)^{250}$ does not contradict `R4`'s maximum derived polylog degree `r4_max_derived_polylog_deg = 1305`: while `k=2` has max derived polylog degree `289/4 = 72.25 < 250` directly, each `R4` term with degree $d > 250$ carries a positive power-saving gap $g > 0$ (factor $T^{-g}$), giving $\ln$-derivative $(d - 250)/\ln T - g$. At $T_{\mathrm{sliv\_chk}} = 10^{1,413,251}$, the global worst excess degree gives slope $(1305 - 250)/\ln T_{\mathrm{sliv\_chk}} = 0.000324203$ (`3.242e-4`), and every active term satisfies $(d - 250)/(\ln T_{\mathrm{sliv\_chk}} \cdot g) \le 0.0727970 < 0.25$ (a conservative safety margin well inside `< 1`), establishing negative log-derivative for all $T \ge 10^{1,413,251}$.

---

## 2. Continuous Sigma-Cover and Convexity Reduction (`B1`)

On the full domain $(\sigma, \eta) \in [7/10, 8/10] \times [0, 3/100]$, `256`-bit `flint.arb` ball arithmetic checks verify uniform exponent signs:
$$1 - 2\sigma + \eta < 0, \qquad 2 - 2\sigma + \eta > 0, \qquad 4 - 6\sigma + 3\eta < 0.$$
Consequently, on any fixed $\sigma$-box $[s_{\mathrm{lo}}, s_{\mathrm{hi}}]$ and fixed $(\alpha_{\mathrm{lo}}, \alpha_{\mathrm{hi}}, k, \eta)$, every term in `eval_smallN_interval_log10` is affine in $\sigma$. The box bound, being a maximum of affine functions in $\sigma$, is convex in $\sigma$ (`PROVED`). Meanwhile, the midpoint linear tangent $\theta_{\mathrm{tan}}(\sigma)$ satisfies $\theta_{\mathrm{tan}}(\sigma) \le \theta_{\mathrm{GM}}(\sigma)$ for all rational $\sigma = p/q$ (`PROVED` in Lean `theta_convex_tangent_int`, residual $600(p q_m - p_m q)^2 \ge 0$), so subtracting the linear lower bound $\theta_{\mathrm{tan}}(\sigma) \log_{10} T_1$ preserves convexity and endpoint checks at $s_{\mathrm{lo}}$ and $s_{\mathrm{hi}}$ certify the entire continuum $[s_{\mathrm{lo}}, s_{\mathrm{hi}}]$. In addition, because $\theta_{\mathrm{GM}}'(\sigma) = -120/(3+5\sigma)^2 < 0$, $-\theta_{\mathrm{GM}}(\sigma)$ is monotonically increasing across $[s_{\mathrm{lo}}, s_{\mathrm{hi}}]$ (`-\theta` monotonicity), yielding $2^{-\theta_{\mathrm{GM}}(\sigma)} \le 2^{-\theta_{\mathrm{GM}}(s_{\mathrm{hi}})}$ and $T^{-\theta_{\mathrm{GM}}(\sigma)} \le T^{-\theta_{\mathrm{GM}}(s_{\mathrm{hi}})}$ whenever a box envelope bounds $-\theta_{\mathrm{GM}}(\sigma)$ uniformly from above (`verify_gm_stage5_r4_v2.py` around `L1814`–`L1845`).

Adaptive refinement (`40` base slabs of width `1/400`, refined down to `1/12800` near peaks) produces rigorous upper bounds over a $\sigma$-cover (`COMPUTED (arb)`):

| Target / Band | Cover Subintervals | Rigorous Upper Bound ($\log_{10} T_1$) | Integer Ceiling | Peak $\sigma$-Box |
|---|---|---|---|---|
| `bn_d2_half` ($|b_n| \le \tfrac{1}{2} d_2(n)$) | `74` | `1,413,240.104` | `1,413,241` | `[2459/3200, 9837/12800]` |
| `bn_le_1` ($|b_n| \le 1$) | `59` | `420,324.5361` | `420,325` | `[2459/3200, 9837/12800]` |
| `comp1a` ($[5/42, a_{b1,\mathrm{hi}}(\sigma)]$) | `57` | `264,301.6755` | `264,302` | `[4819/6400, 9639/12800]` |

At $\sigma = 4/5$, the $\alpha < 10^{35358}$ boundary sits at `371/10000` (`|b_n| <= 1`) and `301/5000` (`|b_n| <= d_2(n)/2`), and $C_{\mathrm{mid}}$ is anchored at $T_{\mathrm{sliv\_chk}} = 10^{1,413,251}$ (`1413241 + 10`).

---

## 3. Scaling Audit, Threshold-Splitting, Spillover Coverage, and Monotonicity (`B2`–`B3`)

### 3.1 `R4` (`k=3`) Threshold-Splitting and Divisor-Power Inequality
In Guth-Maynard (`arXiv:2405.20552`, `CITED` `L280` / `L1909`), `lmm:SpectralBound` (`ImBound`) bounds Terms 0-4 via $\|a\|_2^2 \le MD$, whereas `lmm:Energy1` bounds Terms 5-7 using $\|a\|_\infty$. For `R4` (`k=3`):
1. Outside $\sigma \in (0.7285, 0.7637)$, Component 1b ($k=4$) and Component 3 ($k=3$) MVT/HM intervals overlap directly (`up_4 >= lo_3`), `PROVED` in Lean (`kp_k3_left_overlap`, `kp_k3_right_overlap_lo`, `kp_k3_right_overlap_hi_lo_le_8_9`, `kp_k3_right_overlap_hi_alpha_ge_25_27`, `k4_k3_hm_overlap_above_42_55`).
2. Inside `up_4 < lo_3`, `eval_kp_k3_band` runs on $[3\cdot\mathrm{up}_4, 3\cdot\mathrm{lo}_3]$, splitting $a_m = a_m^{(\le B)} + a_m^{(> B)}$ at $B = M_{\mathrm{sub,hi}}^\delta$ ($\delta \in [1/1000, 55/1000]$). The main part uses `lmm:SpectralBound` ($D_3$, `CITED`) and `lmm:Energy1` ($\|a^{(\le B)}\|_\infty \le B$, `CITED`); the tail uses direct MVT with $(V/2)^{-2}$ factor `4` and the divisor-power inequality $d_r(n)^q \le d_{r^q}(n)$ (`PROVED` in Lean `choose_pow_le_choose_pow_r` and `dk_prod_pow_le_dkq` for all $n, r, q \ge 1$, applied at $r = 6, q \in \{3, 4, 5\}$).

### 3.2 `k=2` Crossover Thresholds at $\sigma = 3/4$ and Short-Interval $x_0(\varepsilon)$
Against the Chiarini-Swiatkowski explicit Ingham and KLN benchmarks (`arXiv:2507.15184`, `CITED`), `256`-bit `arb` crossover ceilings $\lceil \log_{10} T_{\mathrm{cross}} \rceil$ at $\sigma = 3/4$ (`COMPUTED (arb)`) are:

| Track | Scope / Condition | vs. KLN (`ceil`) | vs. Ingham (`ceil`) |
|---|---|---|---|
| `TrackA_norm` | Unconditional for $\|a_m\| \le 1$ (`PROVED` / `COMPUTED (arb)`) | `467` | `1,283` |
| `TrackB_core_k2` | `CONDITIONAL` on open $k=2$ `L^2-Energy1` ($d_{im} = \sqrt{D_2}$) | `1,211` | `3,460` |
| `TrackB_full_uncond` | Unconditional `R4` small-$N$ + `CONDITIONAL` $k=2$ `L^2-Energy1` | `172,205` | `350,325` |
| `TrackB_k2_sup_uncond` | Unconditional $\|a\|_\infty \le \tfrac{1}{4} d_{4,\max}(M)$ at $\exp(6.7 \times 10^{12})$ | `OPEN` ($\log_{10} N = 2.103167773 \times 10^{12}$ vs. Ingham `1.745863817e12`) | `OPEN` |

For short-interval primes (`C_ext = 10^{30}, A = 20, \eta = 1/2`, `CONDITIONAL` on `R1` `[HB]` $B > |T|^{1/2}$, `R2`/`R3` external constants, and $k=2$ `L^2-Energy1`, using Cully-Hugill-Johnston `arXiv:2111.10001` and Bellotti `arXiv:2402.04272` `1/53.989`), `COMPUTED (arb)` $\lceil \log_{10}(\log x_0) \rceil$ thresholds are `21` ($\varepsilon = 1/120$) and `24` ($\varepsilon = 1/1000$).

### 3.3 Spillover MVT Coverage (`B3`) and Closed `C_mid` Envelope / Monotonicity
- **Spillover (`B3`):** Removing the `alpha_s < 1` guard evaluates $[M_{\mathrm{kp,max}}, \max(8 M_{\mathrm{kp,max}}, M_{\mathrm{top}})]$ whenever $M_{\mathrm{top}} > M_{\mathrm{kp,max}}$, and Lean `k3_covers_spill_ge_39_50` (`PROVED`) establishes Component 3 coverage up to $a_{\max} = 5/(6 + 10\sigma)$ for all $\sigma \ge 39/50$.
- **Zero-heuristic `C_mid` envelope (`PROVED` + `COMPUTED (arb)`):** Evaluating Comp 1a at endpoints vs. $\theta_{\mathrm{tan}}$, Comp 1b/3 ($\eta = 0$) with a single fixed method per box around $3/4$ using $-\theta_{\mathrm{GM}}(\sigma)$ monotonicity ($2^{-\theta(\sigma)} \le 2^{-\theta(s_{\mathrm{hi}})}$ and $T_1^{e(s) - \theta(s)}$ bounded via exact nonpositive identities / endpoint check around `L1840` plus `arb` ball arithmetic for `k=5 HM t2`), and Comp 2 on the fixed union $[3\cdot\mathrm{up}_4(s_{\mathrm{hi}}), 3\cdot\mathrm{lo}_3(s_{\mathrm{lo}})]$ across $\{T_{\mathrm{sliv\_chk}} = 10^{1,413,251}, \exp(6.7 \times 10^{12})\}$ attains its binding worst-case values at $T_{\mathrm{sliv\_chk}} = 10^{1,413,251}$: `2.7687608e-1170` across `400` `k=2` boxes and `1.9311995e-420` across `40` `R4` boxes (values at $\exp(6.7 \times 10^{12})$ are strictly smaller).
- **All-$T \ge 10^{1,413,251}$ monotonicity (`PROVED` + `COMPUTED (arb)`):** For `k=2`, every derived polylog degree is at most `289/4 = 72.25 < 250`. For `R4`, although the largest derived polylog degree reaches `r4_max_derived_polylog_deg = 1305 > 250`, normalizing by $(\log T)^{250}$ does not contradict monotonicity because every term with $d > 250$ carries a positive power-saving gap $g > 0$ ($T^{-g}$); its $\ln T$-derivative is $(d - 250)/\ln T - g$. At $T_{\mathrm{sliv\_chk}} = 10^{1,413,251}$, the global worst excess degree gives slope $(1305 - 250)/\ln T_{\mathrm{sliv\_chk}} = 0.000324203$ (`3.242e-4`), and every active component/box checks $(d - 250)/(\ln T_{\mathrm{sliv\_chk}} \cdot g) \le 0.0727970 < 0.25$ (a conservative safety margin well below the `< 1` threshold required for negative log-derivative), with zero skipped boxes.

---

## 4. Formal-to-Informal Bridge and Non-Goals

Zero-Mathlib Lean `4.34.1` (`lean/GmStage5R4V2Checker.lean`, verified by `lake build -- -DwarningAsError=true` and `lake env leanchecker VerifyAll`, `0 sorry`, `0 admit`, `0 native_decide`, `0 custom axiom`) separates proved algebraic theorems from externally computed interval ceilings:

| Claim / Component | Paper / Analytic / `arb` Scope | Lean `4.34.1` Formal Scope | Evidence Label |
|---|---|---|---|
| Prime-power and divisor inequality $d_r(n)^q \le d_{r^q}(n)$ | All $n, r, q \ge 1$ | Quantified `Nat`/`Int` theorems (`prime_power_step_*`, `choose_pow_le_choose_pow_r`, `dk_prod_pow_le_dkq`), axioms `[propext, Quot.sound]` | `PROVED` |
| Finite-$n$ $b_n$ bound on $(z, 2z]$ | Unique divisor $e=1$ and $\lvert b_n\rvert \le \min(d_2(n)/2, \lfloor n/z \rfloor)$ | `bn_near_z_unique_divisor` (no axioms), `min_le_half_sum` (`[propext]`), `bn_div_bound` (`[propext, Classical.choice, Quot.sound]`) | `PROVED` |
| Convex tangent & overlap inequalities | $\theta_{\mathrm{tan}}(\sigma) \le \theta_{\mathrm{GM}}(\sigma)$, `k=4`/`k=3` overlaps, $\sigma \ge 39/50$ spill | Quantified `Int` theorems (`theta_convex_tangent_int`, `mvt_ratio_ge_five_fourths`, `hm_ratio_ge_five_fourths`, `kp_k3_*`, `k4_k3_hm_overlap_above_42_55`, `k3_covers_spill_ge_39_50`), axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$ | `PROVED` |
| Sliver, Comp 1a, crossover, $x_0$, and $C_{\mathrm{mid}}$ numbers | `256`-bit `flint.arb` over adaptive $\sigma$-cover + exact `Fraction` | Recorded as `Nat`/`RatEx` literals in `r4_v2_certificates_ok` (`decide`, no axioms); Lean checks ordering/consistency, not `arb` evaluation ab initio | `COMPUTED (arb)` |
| Guth-Maynard Terms 0-4 `lmm:SpectralBound` and Terms 5-7 `lmm:Energy1` | Primary `arXiv:2405.20552` statements + Ingham/KLN/Bellotti/CHJ/PT21 | Not formalized in Lean | `CITED` |
| `k=2` `L^2-Energy1`, `[HB]` $B > \lvert T \rvert^{1/2}$, `[Hu]` / `[J]` constants, RH | Outside current proof/computation scope | Not formalized in Lean | `OPEN` |

**Explicit Non-Goals and `OPEN` Boundaries:**
- Obtaining `thrm:LargeValues` at $k=2$ under $\ell^2$ normalization alone (`arXiv:2405.20552` `L280`) remains `OPEN`; `TrackB_k2_sup_uncond` does not improve on Ingham at $T = \exp(6.7 \times 10^{12})$.
- Explicit constants for `[HB]` ($B > |T|^{1/2}$), `[Hu]` ($\sigma \in [0.8, 0.985]$), and `[J]` ($T > \exp(6.7 \times 10^{12})$) remain `OPEN`.
- External specialist peer review and formalizing the analytic `arb` / literature steps in Lean remain `OPEN`.
- Nothing in this deposit establishes or refutes the Riemann Hypothesis.

---

## 5. Planted Negative Controls and Verification

`scripts/verify_bundle.py` performs Stage 0 manifest-checked temporary-copy isolation (`SHA256SUMS.txt` 1-to-1, zero symlinks/duplicates, `0` Python AST `assert` statements, `zero_write=True`), verifies exact JSON parity (`D9199060799BC9AA243A7C17C679727626AA938FAB35211B231F7AD70C24CB39`) and `6/6` planted Python/`arb` faults (exit `1` with expected reason strings), plus `1/1` Lean `4.34.1` planted negative control (`lean/PlantedFault.lean`, exit `1` on false `32 * (5 * 3 - 3 * 4) <= 45 * (6 * 3 - 4 * 4)` i.e. `96 <= 90`):

| Control | Target / Mechanism | Expected Outcome |
|---|---|---|
| `FAULT_PRIME_POWER_INEQ` | Perturbs prime-power step check at $a=2, k=3$ | Exit `1` (`Step identity failed at a=2, k=3`) |
| `FAULT_BN_EDGE_BOUND` | Perturbs $|b_n|$ bound at $n=15, z=10$ | Exit `1` (`|b_n| > 1 on (z, 2z] at n=15, z=10`) |
| `FAULT_RANKIN_EULER_TAIL` | Under-truncates geometric Euler tail at $p=2$ | Exit `1` (`Invalid zeta(1+eta) upper bound`) |
| `FAULT_HM_SLIVER_SUBDIVISION` | Drops $|W|$ factor in HM $T_0$-subdivision exponent | Exit `1` (`dropped-|W| HM`) |
| `FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT` | Re-enables genuine `[1/100, 5/42]` shortcut omitting `[5/42, a_max]` | Exit `1` (`coverage ended at 5/42 < 200/541`) |
| `FAULT_CROSSOVER_OR_X0` | Perturbs `c_vk_inv` to `5.3989` vs. independent Bellotti `53.989` residual | Exit `1` (`Independent Bellotti 2024 residual check failed`) |
| `lean/PlantedFault.lean` | Asserts false `k=4`/`k=3` overlap at $\sigma = 3/4$ (`96 <= 90`) | Exit `1` (`decide` failure) |

Offline replay from a fresh unpack:

```bash
sha256sum -c SHA256SUMS.txt
python3 -B -O -I scripts/verify_bundle.py            # Full Python (python-flint >= 0.9.0) + Lean 4.34.1
python3 -B -O -I scripts/verify_bundle.py --exact-stdlib  # Pure Python 3 stdlib checks + Lean 4.34.1
```

---

## 6. References

- [1] L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*, `arXiv:2405.20552` (2024).
- [2] L. Chiarini and J. Swiatkowski, *Explicit zero-density estimates for the Riemann zeta-function*, `arXiv:2507.15184` (2025).
- [3] C. Bellotti, *Explicit bounds for the Riemann zeta-function on the 1-line and applications to primes in short intervals*, `arXiv:2402.04272` (2024).
- [4] C. Bellotti, *Explicit log-free zero-density estimate for the Riemann zeta-function near the 1-line*, `arXiv:2405.12545` (2025).
- [5] M. Cully-Hugill and D. R. Johnston, *Explicit estimates for the primes in short intervals*, `arXiv:2111.10001` (2023).
- [6] D. J. Platt and T. S. Trudgian, *The Riemann hypothesis is true up to $3 \times 10^{12}$*, *Bull. Lond. Math. Soc.* (2021).
- [7] T. S. Trudgian, *An improved error term in the Riemann-von Mangoldt formula*, *Bull. Aust. Math. Soc.* (2014).
- [8] D. R. Heath-Brown, *The twelfth power moment of the Riemann-zeta function*, *J. Lond. Math. Soc.* (1979).
- [9] A. E. Ingham, *On the estimation of $N(\sigma, T)$*, *Q. J. Math.* (1940).
- [10] M. N. Huxley, *On the difference between consecutive primes*, *Invent. Math.* (1972).
