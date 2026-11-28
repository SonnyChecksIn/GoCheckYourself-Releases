# Four-Dimensional Yang–Mills Continuum-UV Interface: HasExcitations Structural Bridge, Direct-Action Crossover Collapse, Frustrated SU(2) Collar Zero Modes, and Standalone Zero-Mathlib Lean 4 Core

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p73-ym-uv-interface-v1` (Version `1.0.0`, `2026-11-28`, `GCY-2` Standard)
- **AMS / MSC Classification:** `81T13`, `81T25`, `81T08`, `82B20`, `03B35`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

---

## 1. Problem Statement, Claim Taxonomy, Integrity Anchor, and Bridge

### 1.1 Subfield Context and Standing on the Shoulders of Giants

Constructive four-dimensional Euclidean Yang–Mills theory connects two distinct mathematical regimes: the ultraviolet (UV) renormalization-group (RG) scaling limit at weak lattice coupling $\beta \to \infty$ and the strong-coupling cluster-expansion regime at small $\beta > 0$. This deposit studies three concrete structural seams at the continuum-UV interface of four-dimensional lattice Yang–Mills theory:

1. **The `HasExcitations` ($m < \infty$) Structural Bridge:** note upfront that $m < \infty$ (existence of non-vacuum excitations, i.e., a non-trivial Hilbert space with $P_{E > 0} \ne 0$) is the **easy direction** that rules out only a trivial one-dimensional vacuum; the Millennium mass-gap question requires a strictly positive mass gap $m > 0$, which nothing in this deposit establishes (`OPEN`). Conditional on the external public Lean repository `OpenAI-YM-20261028` (`https://github.com/yang-mills-group/OpenAI-YM-20261028`, pinned git commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `CITED` — not bundled and not re-compiled or audited in Mathlib here) discharging `Hierarchy.TraceTest` (continuum short-distance two-point asymptotic `shortDistance` and positivity `amplitudePositive`), `OS.Selection.Certificate` (`UniqueHeat` and `Hierarchy`), and `EveryPhase.Completed` (surjective spectral intertwiner `L.J`), this deposit maps all eight adapter signatures onto verbatim declarations at commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, explicitly separates the `CITED` upstream inputs from the `CONDITIONAL` Mathlib bridge steps, and formalizes the finite algebraic transport and conditional `AbstractP7Certificate -> ¬(P_W ≡ 0)` implication (taking `short_distance_lb`, `unique_heat_collapse`, and `line_trace_constant` as explicit hypothesis fields) in standalone zero-Mathlib Lean `4.34.1`.
2. **The Early-Scale Coarse Large-Field Crossover (`OPEN-H1c-LF-2`):** proving why a literal stretched-exponential large-field allowance $\exp(-\mathrm{monitor}(m)^{1/5})$ ($\alpha = 1/5$) paired with an $O(\ln \hat{\beta})$ Haar-volume treasury creates a hard algebraic barrier above $\hat{\beta} > \exp(e^5) \approx 10^{64.4550}$ (reaching $10^{1073.58}$ at $D_{\mathrm{tile}}^4 = 81$, $c_{\log} = 1$, $10^{3474.77}$ for literal $SU(2)$ $c_{\log} = 16$, and $10^{4715.45}$ for literal $SU(3)$ $c_{\log} = 36$), and proving how restoring the physical plaquette action exponent $\beta \cdot \mathrm{threshold}(m)^2 = \mathrm{monitor}(m)^2$ ($\alpha = 2$) together with matched small-field Gaussian determinant cancellation collapses the crossover by more than $1,070$ to $4,710$ orders of magnitude down to $\hat{\beta} = 409.34$ ($D^4 = 81, c = 1$), $5,885.59$ ($SU(2), c = 16$), $15,004.58$ ($SU(3), c = 36$), and $63.84$ ($D = 1$, matched Gaussian, 4D animal entropy $1/20$), meeting direct fixed-threshold ($\tau = 0.50$) 4D $SU(2)$ Osterwalder–Seiler reflection-positivity (RP) Chessboard bounds ($55.5068$ 1-orientation, $43.2177$ $2^4$-block).
3. **Quenched Mixed-Background Conditional Collars and the Frustrated $SU(2)$ $S^2$ Obstruction (`OPEN-H1c-LF-1`):** proving conditional Kotecký–Preiss mixed-boundary dominance, exact chemical-distance subadditivity, disjoint-island smooth-collar Markov factorization, the 4D inward-pocket curvature threshold $\kappa_{\mathrm{crit}}(n_{\mathrm{bad}}) = \max(0, 2 n_{\mathrm{bad}} - 6)$, and an exact non-Abelian zero-mode manifold on frustrated 2-link $SU(2)$ shared rough plaquettes where the global minimum set $\{u_1 + u_2 = \kappa I\}$ forms the two-dimensional $S^2$ orbit of the global conjugation symmetry $(u_1, u_2) \mapsto (g u_1 g^\dagger, g u_2 g^\dagger)$ with exact global minimum energy $E_{\min}(\kappa) = 2\kappa - \kappa^2/2$ and two exact Hessian zero modes throughout $0 < \kappa < 2$ before collapsing to a unique strictly convex smooth minimum at $(I, I)$ for $\kappa > 2$.

This work stands directly on foundational lattice gauge theory, constructive quantum field theory, cluster-expansion, and spectral-geometry scholarship by Combes and Thomas (1973), Wilson (1974), Osterwalder and Seiler (1978), Seiler (1982), Balaban (1983, 1989), Dobrushin and Shlosman (1985), Kotecký and Preiss (1986), Brydges (1986), Helffer and Sjöstrand (1994), Jaffe and Witten (2000), Dimock (2013), the authors and shepherding committee of the external public Lean repository `OpenAI-YM-20261028` (2026, commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`), and companion strong-coupling deposits by Sonny (2026, `10.5281/zenodo.24592592` and `10.5281/zenodo.24574537`, which remain strictly disjoint in scope and supply the cited strong-coupling lower edges $\beta_W = 0.5325$ for 4D $SU(2)$ and $\beta_W = 0.7230$ for 4D $SU(3)$).

### 1.2 Claim Taxonomy

Every result in this deposit is tagged with one of five explicit evidence labels:

| Label | Meaning |
|---|---|
| `PROVED` | Formally verified in the standalone zero-Mathlib Lean `4.34.1` kernel (`trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms) or established by a self-contained mathematical proof in this manuscript. |
| `COMPUTED` | Verified deterministically offline by `scripts/verify_bundle.py` using pure Python 3 standard-library arithmetic (`Decimal` at `95`–`180` digits, certified $LDL^T$ factorization, exact quadrature, and Jacobi spectral checks; `0` third-party packages, `0` AST `assert` statements, `0` bytes written inside the unpacked folder). |
| `CONDITIONAL` | Depends on an explicitly stated external interface assumption (specifically wiring and compiling the Mathlib-dependent `HasExcitations` adapter against a Mathlib-enabled checkout of `OpenAI-YM-20261028` and trusting its `CITED` upstream proofs of `TraceTest` and `Selection.Certificate`). |
| `CITED` | Drawn from cited published literature, companion deposits, or verbatim symbol-level inspection of the external public `OpenAI-YM-20261028` repository at commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464` (not re-compiled or audited in Mathlib inside this archive). |
| `OPEN` | Explicitly outside what is proved or verified in this archive; stated plainly in Section 1.3 and throughout Sections 2–5. |

### 1.3 Cryptographic Integrity Anchor, Formal-to-Informal Bridge, and Open Walls

**Cryptographic Integrity Anchor:** The published SHA-256 digest of the release zip archive is the **root cryptographic integrity anchor** for this deposit. Verify the downloaded archive SHA-256 against the Zenodo record before unpacking. Once unpacked, `scripts/verify_bundle.py` enforces exact file and directory manifest parity (`10` files, `3` directories, zero stray files or empty directories), `SHA256SUMS.txt` verification across all `9` sealed payload files, pinned SHA-256 verification of both JSON data certificates (`data/lf2_crossover_cert.json` SHA-256 `9e8b0d5a483a8f22bfe4dac21fc543ad1eb8183b1cd6bddc911086a9d0cb98c0`, `data/lf1_collar_and_gauge_cert.json` SHA-256 `eef793d29465ec0d340ea3a210874a7d89dc7a422c0a7a266abab6e3984f9d3f`), cross-artifact parity across `MANUSCRIPT.md`, `README.md`, and the Lean source header, `12/12` isolated `python -O -I` planted negative controls, and live standalone zero-Mathlib Lean `4.34.1` kernel replay (`trustLevel = 0`, `295` local constants, `19/19` canonical theorem type SHA-256 pins, `58/58` transitive local helper SHA-256 pins, `0 Classical.choice`, `10/10` standalone planted Lean controls refuted by kernel `decide`).

**Formal-to-Informal Bridge (`lean/YMUvInterfaceCertified.lean`, `295` local constants, `58` pinned transitive local helpers, `0 Classical.choice`):**

Without Mathlib, `lean/YMUvInterfaceCertified.lean` formally proves all `19` all-quantified algebraic, combinatorial, order-theoretic, and positive-rational cores over `Nat`, `Int`, `PosRat`, and abstract structures; continuum Hilbert-space analysis, Haar integration, measure-theoretic spectral calculus, and external Mathlib-dependent repository compilation are **not** formalized inside Lean and are labeled honestly as `COMPUTED`, `CONDITIONAL`, `CITED`, or `OPEN`. Exact live kernel axiom breakdown: `13` targets `[propext, Quot.sound]`, `3` targets `[propext]`, `3` targets `[]`.

| Lean Target (`YMUvInterfaceCertified.*`) | Exact Axioms | Formal Statement Verified at `trustLevel = 0` | Informal Bridge Role |
|---|---|---|---|
| `has_excitations_intertwiner_collapse_and_factorization` | `[propext]` | Surjective intertwiner collapse `PT = zT -> PD = zD` and 1D vacuum-line 2-point factorization `ip u v = ip u omega * ip omega v` | `HasExcitations` algebraic core (Section 2.2) |
| `has_excitations_dependent_transport_bridge` | `[]` | Dependent transport of `J_at`, surjectivity, zero preservation, and positive-projection intertwining across `baseR`, `baseC` | Casting `Almanac.J` along `baseR`/`baseC` (Section 2.2) |
| `has_excitations_complete_p7_instantiation` | `[propext, Quot.sound]` | Constructive `AbstractP7Certificate -> ¬ (∀ x, PW act x = zW act)` via explicit dyadic witness `n = amp.den * c_vac + 1` | Conditional `p7` implication (`short_distance_lb`, `unique_heat_collapse`, `line_trace_constant` as explicit fields; Section 2.1–2.2) |
| `has_excitations_finite_mass_upper_bound_witness` | `[propext, Quot.sound]` | Monotone `M : Nat -> Nat` with `2*L <= 2*M E + 1` for some `E` yields explicit cutoff `E_max` with `0 < M E` for `E >= E_max` | Toy `Nat`-valued cutoff lemma; spectral-measure link not formalized (Section 2.2) |
| `chessboard_scale_delay_honest_d4_crossover` | `[propext, Quot.sound]` | Honest `D_tile^4` chessboard excess dominance and strict understatement gap `(D_tile^4 - 1) * T_vac >= 15 * T_vac` for `D_tile >= 2` | `D^4 = 81` scale-delay correction (Section 3.1) |
| `lf2_monitor_one_fifth_algebraic_barrier` | `[propext, Quot.sound]` | `u <= 5 -> u^2 <= 5 * u` and `D_vol * c * lnB + C_add < Mon -> lnB < Mon` for `D_vol >= 1, c >= 1` | Hard `10^{64.4550}` barrier under `alpha = 1/5` (Section 3.1) |
| `lf2_tile_volume_and_sequential_1d_sweep_reduction` | `[propext, Quot.sound]` | `16*T + 65*T = 81*T`, 4D `L^4` vs 1D `L` volume reduction factor `L^3 >= 8` (`27x` at `L = 3`), and 4-sweep union bound | Tile shrinking & sequential 1D sweep reduction (Section 3.2) |
| `lf2_matched_gaussian_and_direct_action_exponent_collapse` | `[propext, Quot.sound]` | `5 * (2 u^2) = 10 u^2`, `1 <= u -> u < 2 u^2`, and positive Gaussian determinant cancellation `G_det > 0` in ratio bounds | `alpha = 2` exponent lift & Gaussian cancellation (Section 3.2) |
| `lf2_peierls_entropy_threshold_monotone_and_nogo_wall` | `[]` | `E <= rate` and `rate * k_chess <= beta * tau` force `k_chess * E <= beta * tau`, plus strict monotonicity in `E` | RP Chessboard entropy scaling & magnetic no-go walls (Section 3.3) |
| `quenched_polymer_ratio_overhead_cancel_and_cov_bound` | `[propext, Quot.sound]` | Positive extensive overhead `O > 0` cancels identically from normalized ratio bounds; bounded Markov covariance `|qfg - qf * qg| <= 2 Mf Mg` | `Density.real_push` overhead cancellation (Section 4.1) |
| `chemical_distance_subadditivity_along_polymer_chains` | `[]` | Any connected overlapping polymer chain `PolyChain Adj F x y cost` yields a lattice path `p` with `pathSfCost F p <= cost` | Chemical-distance subadditivity in rough sea (Section 4.1) |
| `unified_path_percolation_island_entropy_absorption` | `[propext, Quot.sound]` | Closed-form telescoping tail `(sDen - B * E_isl * sNum) * geomTailNum <= (B * E_isl * sNum)^R * sDen^(M+1)` uniformly in `M` | Island-exit entropy percolation `p < 1/4096` (Section 4.1) |
| `lf1_conditional_kp_mixed_boundary_dominance` | `[propext, Quot.sound]` | Uniform-in-`y` single-polymer decay + `d_sf <= sfSize` + active-sea KP bound `<= C_kp` imply `sum w(y, nbr j) <= C_kp * q2^{d_sf}` | Conditional Kotecký–Preiss mixed-boundary theorem (Section 4.1) |
| `lf1_smooth_collar_markov_factorization_and_ratio_cancel` | `[propext, Quot.sound]` | Exact zero covariance across decoupled frozen islands and exact `O_ext^2` scaling of cross-collar perturbation `D_fg` | Smooth-collar Markov factorization (Section 4.1) |
| `lf1_boundary_pocket_hessian_stability_and_halo_sufficiency` | `[propext]` | Exact 4D pocket curvature `s_eff = (6 - 2*n_bad) + kappa`: stable for `n_bad <= 2`, unstable for `n_bad >= 4` when `kappa < 2*n_bad - 6` | 4D inward-pocket instability & `Q.halo` sufficiency (Section 4.3) |
| `lf1_su2_frustrated_shared_plaquette_s2_zero_mode_identity` | `[propext, Quot.sound]` | Completing-the-square law `2(2c-k)^2 + (8kd - 2k^2) = 4(2c^2 + 2k(d-c))`, subcritical strict drop (`m < d`), supercritical smooth minimum (`2d <= k`) | Frustrated `SU(2)` $S^2$ Goldstone zero-mode identity (Section 4.4) |
| `lf1_collar_depth_geometric_decay_envelope` | `[propext]` | One-step contraction `Delta (d + 1) * q <= p * Delta d` for `d >= h` implies `Delta (h + t) * q^t <= p^t * Delta h` for all `t` | Multi-depth smooth-collar decay outside `Q.halo` (Section 4.3) |
| `open_uv1_offcenter_drake_spacing_without_fs` | `[propext, Quot.sound]` | Coarse-center separation `>= D_min + 2 * R_blk` preserves `>= D_min` for all arbitrary off-center insertions within radius `R_blk` | Off-center fine insertion spacing without `FS` (Section 5.1) |
| `open_uv2_label_free_menu_couple_finite_carry` | `[propext, Quot.sound]` | Constructive positive level-0 weight `w0` absorbs factor-of-2 fare doubling across arbitrary finite carry depth `K` | Label-free `Menu.couple` finite-carry budget (Section 5.1) |

**Explicit Non-Goals and Open Walls (`OPEN`):**

1. **Continuum 4D Yang–Mills Existence and Mass-Gap Problem (`OPEN`):** Nothing in this deposit resolves the four-dimensional continuum Yang–Mills existence and mass-gap problem (Jaffe and Witten 2000). In particular, establishing a strictly positive mass gap $m > 0$ remains strictly **`OPEN`**; Section 2 addresses only the easy direction $m < \infty$ (non-trivial spectrum) conditional on external upstream constructions.
2. **Non-Perturbative Intermediate Crossover Windows (`OPEN`):** Closing the non-perturbative coupling gaps `(0.5325, ~55)` for 4D $SU(2)$ and `(0.7230, ~106)` for 4D $SU(3)$ between strong-coupling Dobrushin/cluster bounds and high-$\beta$ reflection-positivity Chessboard bounds remains strictly **`OPEN`**. Constant-magnetic-field no-go walls (Section 3.3) prove that pure Chessboard or Peierls entropy bounds alone cannot cross those windows.
3. **In-Repository Realization of $\alpha = 2$ on the Blocked Measure $\mu_m$ (`OPEN`):** While Section 3 proves the exact algebraic collapse produced by upgrading `forcedAllowance` ($\alpha = 1/5$) to the direct physical large-field action penalty ($\alpha = 2$) with matched Gaussian normalization, realizing that bound on the renormalized blocked measure $\mu_m$ inside the external `OpenAI-YM-20261028` repository remains strictly **`OPEN`**.
4. **Full Uniform Multi-Link Conditional Polymer Bounds (`OPEN`):** Lifting the fixed-$V$ polymer pushforward (`Density.real_push` + `Gap.not_flat`) to uniform-in-$y_{\mathrm{Frozen}}$ infinite-volume 4D multi-link conditional activity bounds for arbitrary bounded local insertions $f, g$ satisfying hypotheses (H1)–(H3) of Theorem 4.1 (`lf1_conditional_kp_mixed_boundary_dominance`) remains strictly **`OPEN`**.
5. **External Mathlib Adapter Compilation, Upstream Proof Audit, and External Peer Review (`CONDITIONAL` / `OPEN`):** Compiling the Mathlib-dependent `HasExcitations` adapter against `OpenAI-YM-20261028` (commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`) and auditing `OpenAI-YM-20261028`'s own Mathlib proofs of `TraceTest` and `Selection.Certificate` are outside this standalone zero-Mathlib archive (`CONDITIONAL` / `CITED`); external specialist peer review remains `OPEN`.

---

## 2. The `HasExcitations` ($m < \infty$) Structural Instantiation Bridge

### 2.1 Pinned Upstream Audit and Exact Hypothesis Provenance (`CITED` + `CONDITIONAL`)

All file and line citations below refer to the public GitHub repository `https://github.com/yang-mills-group/OpenAI-YM-20261028` at exact git commit **`3456e5e75cf8d4cd558955a5c7638fba2d68f464`** (`Import original October 28 OpenAI Yang-Mills submission`, released in November 2026 as a formalization of pure 4D Yang–Mills existence with the positive mass gap $m > 0$ open). None of `OpenAI-YM-20261028` is bundled or re-compiled with Mathlib inside this archive; every upstream claim below is **`CITED`** from verbatim source inspection of commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

To connect `YangMills.constructed` (`Construction.lean:15-40`, consumed by `Solution.lean:4-10`) to `HasExcitations` ($P_{E > 0} \ne 0$, i.e., non-trivial spectrum $m < \infty$) via an external Mathlib bridge theorem of the form `p7_of_certificate`, eight explicit interface arguments must be supplied from `OpenAI-YM-20261028`:

| Adapter Argument | Expected Type | Verbatim Witness in `OpenAI-YM-20261028` at `3456e5e75cf8d4cd558955a5c7638fba2d68f464` (`CITED`) | Unification Mechanism |
|---|---|---|---|
| `T` | `Hierarchy (wilsonFamily C)` | `YangMills.hierarchy F Q` (`HierarchyBridge.lean:27-42`) | Definitional (`T.H.carrier = F.action.operators.H`, `T.selected = F.α.atPoint`) |
| `ht` | `T.TraceTest` | `YangMills.publicTrace F Q hg H_trace` (`TraceBridge.lean:35-44`; `Construction.lean:28, 37`) | Direct term from `YangMills.constructed` |
| `R, stress, C, hC` | Rotation, stress, OS selection & certificate | `F.sector.turns`, `F.sector.energy`, `F.α`, `F.phase.phase` (`YM/Spec/Closed.lean:28-31, 45-48, 64-73`; `YM/Phase/Mixture.lean:127-148`) | Direct structure projections |
| `τ` | `C.book.Token` | `⟨4, S.representative 4 (TraceExtension.center F)⟩` (`YM/TraceExtension/WilsonTrace.lean:48`) | Representative Wilson-trace token |
| `public_word` | `∀ r > 0, T.traceTwo r = expect (traceWord τ r)` | Quotient-to-word reading (`ChallengeSpec.lean:149`; `HierarchyBridge.lean:37`; `Table.readAt`) | Exact reading identity |
| `J` | `T.H.carrier →L[ℂ] F.α.leaps.H` | `L.J F.α.atPoint` transported via `L.baseR`, `L.baseC` (`YM/EveryPhase/Pack.lean:117-132`) | Dependent transport (Theorem 2.1) |
| `onto` | `Surjective J` | `H_comp.into_onto F.α.atPoint` transported along `L.baseR`, `L.baseC` (`YM/EveryPhase/Extension.lean:53, 77`; `YM/EveryPhase/Projection.lean:20-25`) | Transported surjectivity (Theorem 2.1) |
| `positive_projection` | Intertwining of `{p | 0 < time p}` and `aboveE` | `(L.links F.α.atPoint).projections (L.cores F.α.atPoint) aboveE aboveE_m` (`YM/Next/BOUNDARY/Core.lean:207-209`; `YM/EveryPhase/Projection.lean:31, 33`) | Definitional set equality (`rfl`): `Spacetime = E4`, `timeAxis = Fin.last 3`, `{p | 0 < time p} = aboveE` |

**Exact Provenance of the Three Analytic / Measure-Theoretic Fields in `AbstractP7Certificate`:**

Inside our standalone zero-Mathlib Lean core (`lean/YMUvInterfaceCertified.lean:308-339`), `AbstractP7Certificate` takes `short_distance_lb`, `unique_heat_collapse`, and `line_trace_constant` as explicit hypothesis fields and proves only the conditional implication `AbstractP7Certificate -> ¬ (∀ x, PW act x = zW act)`. None of those three continuum/measure-theoretic properties is proved inside our zero-Mathlib Lean file; their exact upstream provenance at commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464` and remaining `CONDITIONAL` wiring boundary are:

| `AbstractP7Certificate` Field | Exact Upstream Supply in `OpenAI-YM-20261028` (`3456e5e7...`, `CITED`) | What Requires Mathlib / Remains `CONDITIONAL` |
|---|---|---|
| `short_distance_lb` (`A · 2^{8n+2} ≤ (n+1)^2 · traceTwo n`) | `ChallengeSpec.lean:168-174` (`Hierarchy.TraceTest.shortDistance` & `.amplitudePositive`) states `Tendsto (fun r => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) (𝓝[>] 0) (𝓝 (3 * dim(g) / π^4))` with positive limit for the **constructed continuum two-point function** `T.traceTwo` (whose leading asymptotic coefficient equals the 1-loop/free constant `3 dim(g)/π^4` via `TraceBridge.lean:24-33`). Discharged upstream by `YangMills.publicTrace` (`TraceBridge.lean:35-44`) from `Headline.TraceExclusions.shortDistance` (`YM/Nonperturbative/HeadlineSpec.lean:92-95`; `YM/Nonperturbative/Headlines.lean:33-34`; `Construction.lean:28, 37`). | Upstream proof of `TraceExclusions.shortDistance` is `CITED` only (not re-verified or compiled here). Converting the continuous `Tendsto` limit directly to non-constancy (`¬ T.traceTwo =ᶠ[𝓝[>] 0] (fun _ => c)`) is elementary real analysis in Mathlib (`CONDITIONAL`). For the discrete dyadic field in `AbstractP7Certificate`, upstream `Tendsto` supplies the dyadic lower bound only eventually (for $n \ge N$), so populating the $\forall n$ field `short_distance_lb` additionally covers the finitely many early points $n < N$ (e.g., via positivity $\mathrm{traceTwo}(n) > 0$ absorbed by shrinking $A$); because the Lean proof evaluates the bound only at a single sufficiently large witness $n$, weakening `short_distance_lb` to $\exists N,\, \forall n \ge N$ is a clean interface simplification left for a future revision. |
| `unique_heat_collapse` (`(∀ y, PC ch y = zC ch) → VacuumLine`) | `YM/Phase/Mixture.lean:148` (`Selection.Certificate.heat : C.leaps.UniqueHeat`, projected via `F.phase.phase.heat`), non-negative energy (`flow.bright`), OS semigroup Laplace representation `YM/EveryPhase/Projection.lean:44-50` (`boltzmann`), and `YM/EveryPhase/Projection.lean:77-86` (`reflection_projection`). | Combining `P_{E>0} = 0` on `C.leaps` with `flow.bright`, `boltzmann`, and `UniqueHeat` to force `E s = id` and hence `VacuumLine` (`∀ x, ∃ c, x = c • Ω`) requires Mathlib measure/Hilbert integration (`CONDITIONAL`). |
| `line_trace_constant` (`VacuumLine → ∀ n, wordExpect n = c_vac`) | `YM/Phase/Mixture.lean:141` (`Selection.Certificate.states : ∀ i, (C.ensemble i).Hierarchy`, projected at `F.α.atPoint`), supplying OS GNS reflection-positivity inner product (`OS.nil_norm`, `D.GNS.measure`) and Euclidean translation invariance (`OS.invariance`). | Algebraic 1D factorization is `PROVED` in `has_excitations_intertwiner_collapse_and_factorization`, but wiring `VacuumLine` through the Mathlib OS GNS space and `OS.invariance` to constant `expect (traceWord τ r)` requires Mathlib (`CONDITIONAL`). |

In short: conditional on trusting `OpenAI-YM-20261028`'s `CITED` proofs of `TraceTest`, `Selection.Certificate`, and `EveryPhase.Completed`, no new non-perturbative Yang–Mills PDE estimate is needed to deduce $m < \infty$, but wiring and compiling the full Mathlib adapter against commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464` remains **`CONDITIONAL`** on Mathlib, and `OpenAI-YM-20261028`'s own proofs are **`CITED`**, not independently re-checked inside this archive.

### 2.2 Standalone Zero-Mathlib Formalization and Short-Distance Constants (`PROVED` + `COMPUTED`)

**Theorem 2.1 (Dependent Transport, Conditional `p7` Implication, and Toy Cutoff Lemma, `PROVED`).**
Inside `lean/YMUvInterfaceCertified.lean` (Theorems 1–4, zero `Classical.choice`, `trustLevel = 0`):

1. *Intertwiner Collapse and 1D Vacuum Factorization (`has_excitations_intertwiner_collapse_and_factorization`, `[propext]`):* Any surjective zero-preserving intertwiner $J : H_T \to H_D$ carries $P_T = 0$ to $P_D = 0$; on a one-dimensional vacuum line, every bilinear pairing factorizes identically as $\langle u, v \rangle = \langle u, \Omega \rangle \langle \Omega, v \rangle$.
2. *Dependent Transport Bridge (`has_excitations_dependent_transport_bridge`, `[]`):* Transporting $J_{\mathrm{at}} : H_W(\mathrm{actors}(\mathrm{atPoint})) \to H_C(\mathrm{chambers}(\mathrm{atPoint}))$ along `baseR : actors atPoint = act` and `baseC : chambers atPoint = ch` yields $J_0 : H_W(\mathrm{act}) \to H_C(\mathrm{ch})$ preserving surjectivity, zero, and positive-energy projection intertwining.
3. *Conditional `p7` Implication (`has_excitations_complete_p7_instantiation`, `[propext, Quot.sound]`):* Given any `AbstractP7Certificate` supplying `short_distance_lb` ($A \cdot 2^{8n+2} \le (n + 1)^2\,\mathrm{traceTwo}(n)$ with $A > 0$), `unique_heat_collapse`, `public_word`, and `line_trace_constant`, assuming $P_W \equiv 0$ collapses $\mathrm{traceTwo}(n) \equiv c_{\mathrm{vac}}$, which is constructively contradicted at the explicit dyadic witness $n = A_{\mathrm{den}} \cdot c_{\mathrm{vac}} + 1$ using $(n+1)^2 \le 2^{n+2}$ and $K < 2^{7n}$. Hence $\neg (\forall x, P_W(x) = 0)$.
4. *Toy $\mathbb{N}$-Valued Cutoff Lemma (`has_excitations_finite_mass_upper_bound_witness`, `[propext, Quot.sound]`):* Any monotone function $M : \mathbb{N} \to \mathbb{N}$ satisfying $2L \le 2 M(E_0) + 1$ for some $L > 0$ and $E_0$ satisfies $0 < M(E)$ for every $E \ge E_0$. The measure-theoretic identification of $M$ with a continuous spectral measure on $(0, \infty)$ is **not** formalized in the zero-Mathlib Lean core.

**Quantitative Asymptotic Coefficient Evaluation (`COMPUTED`, `data/lf2_crossover_cert.json`):** Replayed to 95-digit `Decimal` precision, the leading short-distance asymptotic coefficient `YM.Trace.Verse.award = 3 dim(g) / pi^4` (`TraceBridge.lean:24-33`, equal to the 1-loop/tree-level value by asymptotic freedom) evaluates to `0.09239384` for $SU(2)$, `0.24638357` for $SU(3)$, and `0.46196920` for $SU(4)$, while the dyadic weight $r_8^8 (\ln(1/r_8))^2$ at $r_8 = 2^{-8}$ drops to `1.66690624e-18`.

---

## 3. Large-Field Crossover Barrier ($\alpha = 1/5$) and Direct-Action Collapse ($\alpha = 2$)

### 3.1 Honest $D_{\mathrm{tile}}^4 = 81$ Crossover and the Hard $\alpha = 1/5$ Algebraic Floor (`PROVED` + `COMPUTED`)

In the multiscale Chessboard scale-delay inequality (`YM/MergeProof/South/Block.lean:73-76`, `YM/Vac/Treasury.lean:29-44, 111-116`, `YM/RG/History.lean:79-85` in `OpenAI-YM-20261028` at commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `CITED`), coarse large-field domination at running coupling $\hat{\beta}$ requires
$$c_{\mathrm{act}}\,\exp\bigl(\alpha\,u^2\bigr) \;>\; D_{\mathrm{vol}}\,\bigl(c_{\log}\,e^u + C_0\bigr) + 5 + M_{\mathrm{shift}}\ln\left(\frac{1}{p_{\mathrm{crit}}}\right), \qquad u := \ln\ln\hat{\beta}.$$
Under literal `forcedAllowance` ($\alpha = 1/5$, $c_{\mathrm{act}} = 1$, $M_{\mathrm{shift}} = 16$), 4D tile volume $D_{\mathrm{vol}} = D_{\mathrm{tile}}^4 = 3^4 = 81$, and `Vac.treasury` log slope $c_{\log} = 2\,\mathrm{finrank}_{\mathbb{R}}(G.\mathrm{Mat})$ ($c_{\log} = 16$ for $SU(2)$, $c_{\log} = 36$ for $SU(3)$, baseline $c_{\log} = 1$):

**Theorem 3.1 (Honest $D_{\mathrm{tile}}^4$ Gap and Hard $\alpha = 1/5$ Floor, `PROVED`).**
1. (`chessboard_scale_delay_honest_d4_crossover`) Omitting $D_{\mathrm{tile}}^4$ for any $D_{\mathrm{tile}} \ge 2$ and $T_{\mathrm{vac}} > 0$ strictly understates the threshold by at least $15\,T_{\mathrm{vac}}$ ($80\,T_{\mathrm{vac}}$ at $D_{\mathrm{tile}} = 3$).
2. (`lf2_monitor_one_fifth_algebraic_barrier`) For every $u \le 5$, $u^2 \le 5u$, so $\exp(u^2/5) \le e^u \le D_{\mathrm{vol}}\,c_{\log}\,e^u + C_{\mathrm{add}}$ for all $D_{\mathrm{vol}} \ge 1$, $c_{\log} \ge 1$, $C_{\mathrm{add}} \ge 0$. Hence **no tile shrinking or Peierls entropy tightening alone can lower any literal $\alpha = 1/5, c_{\log} \ge 1$ Chessboard bound below the algebraic floor $\hat{\beta}_{\mathrm{floor}} = \exp(e^5) = 10^{64.4550}$**.

**Regime A Pure-`Decimal` Evaluation (`95`-digit precision, `max_abs_residual < 1e-65`, `COMPUTED`):**

| Regime A Configuration ($\alpha = 1/5$, $p_{\mathrm{crit}} = 1/4096$) | $D_{\mathrm{vol}}$ | $c_{\log}$ | $M_{\mathrm{shift}}$ | Exact $u^*$ | Exact $\log_{10}(\hat{\beta})$ |
|---|---:|---:|---:|---:|---:|
| Algebraic floor ($u = 5$, $\exp(u^2/5) = e^u$) | `1` | `1` | `0` | `5.00000` | `64.4550` |
| Direct scale-$m$ RP ($D_{\mathrm{tile}} = 1$) | `1` | `1` | `16` | `5.43406` | `99.49` |
| Sequential 1D $L = 2$ sweep ($2^1$) | `2` | `1` | `2` | `5.64691` | `123.09` |
| Sequential 1D $L = 3$ sweep ($3^1$, 2-shift / 16-shift) | `3` | `1` | `2` / `16` | `5.94050` / `6.00443` | `165.09` / `175.98` |
| 4D $L = 2$ tile ($2^4$) | `16` | `1` | `16` | `6.98916` | `471.13` |
| 4D $L = 3$ tile ($3^4$, baseline $c_{\log} = 1$) | `81` | `1` | `16` | `7.81279` | `1073.58` |
| Literal $SU(2)$ `Vac.treasury` ($c_{\log} = 16$, $D^4 = 81$) | `81` | `16` | `16` | `8.98732` | `3474.77` |
| Literal $SU(3)$ `Vac.treasury` ($c_{\log} = 36$, $D^4 = 81$) | `81` | `36` | `16` | `9.29263` | `4715.45` |

Under $\alpha = 1/5$ at $D_{\mathrm{vol}} = 81, c_{\log} = 1$, sweeping $p_{\mathrm{crit}}$ across five orders of magnitude (`1/559,872` Method B $R = 1$ through `1/4096`, `1/256`, `1/20`, `1/4`) shifts $\log_{10}(\hat{\beta})$ by only `0.4779` (`1073.7774` to `1073.2995`), because $16\ln(1/p_{\mathrm{crit}})$ is additive against $81\ln\hat{\beta}$.

### 3.2 Three Exact Collapse Mechanisms (`PROVED` + `COMPUTED`)

**Theorem 3.2 (Tile Reduction, Matched Gaussian Cancellation, and $\alpha = 2$ Exponent Lift, `PROVED`).**
1. *Tile-Volume Reduction (`lf2_tile_volume_and_sequential_1d_sweep_reduction`):* Shrinking $3^4 = 81$ to $2^4 = 16$ saves exact $65 T$ ($1073.58 \to 471.13$); factoring a 4D $L^4$ blocking step into four sequential 1D axis sweeps cuts per-sweep tile volume by $L^3 \ge 8$ ($27\times$ at $L = 3$, $1073.58 \to 175.98 / 165.09$).
2. *Matched Small-Field Gaussian Determinant Cancellation (`lf2_matched_gaussian_and_direct_action_exponent_collapse`, Part 2):* Cancelling the positive Gaussian normalization determinant $G_{\det} = \det(\beta H)^{-1/2} > 0$ between numerator and denominator replaces $c_{\log}\ln\hat{\beta}$ by an $O(1)$ per-site constant $C_0$, breaking the $u > 5$ barrier: even at $\alpha = 1/5$, $D_{\mathrm{vol}} = 81, C_0 = 5$ drops by $955$ orders (`1073.58 -> 118.78`), and $D_{\mathrm{vol}} = 1, C_0 = 5$ reaches `63.2852 < 64.4550`.
3. *Direct Physical Plaquette Action Penalty $\alpha = 2$ (`lf2_matched_gaussian_and_direct_action_exponent_collapse`, Part 1):* Because $\mathrm{threshold}(m) = \hat{\beta}^{-1/2}\,\mathrm{monitor}(m)$, a flagged plaquette carries physical action penalty $\beta\cdot\mathrm{threshold}(m)^2 = \mathrm{monitor}(m)^2 = \exp(2 u^2)$ ($\alpha = 2$), multiplying the exponent by exact $10\times$ relative to $\alpha = 1/5$ and collapsing the strict-dominance threshold from $u > 5$ down to $u \ge 1$ ($u < 2u^2$ for all $u \ge 1$).

**Regime C Pure-`Decimal` Collapse Table (`95`-digit precision, `max_abs_residual < 1e-65`, `COMPUTED`):**

| Regime C Configuration ($p_{\mathrm{crit}} = 1/4096$ unless noted) | $\alpha$ | $c_{\mathrm{act}}$ | $D_{\mathrm{vol}}$ | $c_{\log}$ | $C_0$ | Exact $u^*$ | Exact $\log_{10}(\hat{\beta})$ | Exact $\hat{\beta}^*$ | 1-Loop $L = 3$ RG Steps |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Baseline (`forcedAllowance`) | `1/5` | `1` | `81` | `1` | `0` | `7.81279` | `1073.579` | `10^{1073.58}` | `~10^{1074}` |
| Intermediate $\alpha = 1/2$ | `1/2` | `1` | `81` | `1` | `0` | `4.13729` | `27.201` | `1.59e27` | `~3.9e27` |
| Intermediate $\alpha = 1$ | `1` | `1` | `81` | `1` | `0` | `2.68058` | `6.338` | `2.18e6` | `~5.3e6` |
| Direct $\mathrm{monitor}^2$, $D^4 = 81, c = 1$ | `2` | `1` | `81` | `1` | `0` | `1.79418` | `2.612` | `409.34` | `838` ($SU(2)$ from `67.51`) |
| Direct $\mathrm{monitor}^2$, $c_{\mathrm{act}} = 1/4$ | `2` | `1/4` | `81` | `1` | `0` | `1.99838` | `3.204` | `1,598.90` | `3,753` ($SU(2)$ from `67.51`) |
| Direct $\mathrm{monitor}^2$, literal $SU(2)$ $c = 16$, $D^4 = 81$ | `2` | `1` | `81` | `16` | `0` | `2.16105` | `3.770` | `5,885.59` | `14,255` ($SU(2)$ from `67.51`) |
| Direct $\mathrm{monitor}^2$, literal $SU(3)$ $c = 36$, $D^4 = 81$ | `2` | `1` | `81` | `36` | `0` | `2.26344` | `4.176` | `15,004.58` | `16,224` ($SU(3)$ from `106.0`) |
| Direct $\mathrm{monitor}^2$, $D^4 = 81$ + matched $C_0 = 5$ | `2` | `1` | `81` | `0` | `5` | `1.77444` | `2.561` | `363.93` | `727` ($SU(2)$ from `67.51`) |
| Direct $\mathrm{monitor}^2$, $D = 1, c = 1$ | `2` | `1` | `1` | `1` | `0` | `1.57516` | `2.098` | `125.40` | `142` ($SU(2)$ from `67.51`) |
| Direct $\mathrm{monitor}^2$, $D = 1$ + matched $C_0 = 5$, $p = 1/20$ | `2` | `1` | `1` | `0` | `5` | `1.42465` | `1.805` | `63.84` | `0` (meets RP `67.76` directly) |

Realizing the $\alpha = 2$ direct-action bound on the blocked measure $\mu_m$ inside the external `OpenAI-YM-20261028` repository remains strictly **`OPEN`**.

### 3.3 Direct Fixed-Threshold ($\tau = 0.50$) 4D $SU(2)$ RP Chessboard and No-Go Walls (`PROVED` + `COMPUTED` + `OPEN`)

In the direct fixed-threshold ($\tau = 0.50$, $\phi_\tau = \pi/3$) 4D $SU(2)$ Osterwalder–Seiler reflection-positivity Chessboard bound (Osterwalder and Seiler 1978), we explicitly define the certified decay-rate lower bound $\mathrm{rate}_{\mathrm{lb}}^{(k)}(\beta)$ as follows. Let
$$I_{\mathrm{bad}}(\beta) = \frac{2}{\pi}\int_{\pi/3}^{\pi} e^{-\beta(1 - \cos\theta)} \sin^2\theta\,d\theta \;\le\; I_{\mathrm{bad}}^{\mathrm{ub}}(\beta), \qquad I_{\mathrm{full}}(\beta) = \frac{2}{\pi}\int_{0}^{\pi} e^{-\beta(1 - \cos\theta)} \sin^2\theta\,d\theta = \frac{2 e^{-\beta} I_1(\beta)}{\beta},$$
where $I_{\mathrm{bad}}^{\mathrm{ub}}(\beta)$ is the rigorous 512-subinterval upper Riemann sum on $[\pi/3, \pi]$ (taking $\max_{\theta \in [a_j, b_j]} \sin^2\theta$ and the left-endpoint maximum $e^{-\beta(1 - \cos a_j)}$ on each subinterval $[a_j, b_j]$ in 95-digit `Decimal`, while $I_1(\beta)$ is evaluated by exact power series). Against the axial-gauge 4D $SU(2)$ Jensen/Gibbs variational free-energy lower bound per site with variational link parameter $\alpha > 0$,
$$z_1(\alpha) = \frac{2 I_1(\alpha)}{\alpha}, \qquad m(\alpha) = \frac{I_2(\alpha)}{I_1(\alpha)}, \qquad f_{\mathrm{lb}}(\beta, \alpha) = 3\bigl(\ln z_1(\alpha) - \alpha m(\alpha)\bigr) - 3\beta\bigl(1 - m(\alpha)^4\bigr) - 3\beta\bigl(1 - m(\alpha)^2\bigr),$$
the 4D RP Chessboard bad-event weight upper bound per axial cell (one bad plaquette orientation plus two complementary orientations normalized by $f_{\mathrm{lb}}$) is $\ln \rho_{\mathrm{ub}}(\beta, \alpha) = \ln I_{\mathrm{bad}}^{\mathrm{ub}}(\beta) + 2\ln I_{\mathrm{full}}(\beta) - f_{\mathrm{lb}}(\beta, \alpha)$, giving the certified per-plaquette rate lower bounds
$$\mathrm{rate}_{\mathrm{lb}}^{(k)}(\beta, \alpha) = -\frac{\ln \rho_{\mathrm{ub}}(\beta, \alpha)}{k}, \qquad k = 6 \text{ (1-orientation)}, \quad k = 4 \text{ (}2^4\text{-block)}.$$
Using the optimal variational parameter $\alpha_{\mathrm{opt}}$ stored in `data/lf2_crossover_cert.json` and outward-rounding each $\beta_{\mathrm{cert}}$ upward to 4 decimal places so $\mathrm{rate}_{\mathrm{lb}}^{(k)}(\beta_{\mathrm{cert}}, \alpha_{\mathrm{opt}}) > \ln(1/p)$ holds strictly (while $\mathrm{rate}_{\mathrm{lb}}^{(k)}(\beta_{\mathrm{cert}} - 0.005, \alpha_{\mathrm{opt}}) < \ln(1/p)$), tighter 4D Peierls entropy yields a `2.169x` threshold reduction (`120.3884 -> 55.5068` 1-orientation, `86.6683 -> 43.2177` $2^4$-block), bounded below by constant-magnetic-field no-go walls $k \ln(1/p)/\tau$ (`lf2_peierls_entropy_threshold_monotone_and_nogo_wall`, `axioms = []`):

| Entropy Model ($\tau = 0.50$, 4D $SU(2)$) | Entropy $\ln(1/p)$ | Certified 1-Orient $\beta$ ($\|C\|/6$) | 1-Orient No-Go Wall | Certified $2^4$-Block $\beta$ ($\|C\|/4$) | $2^4$-Block No-Go Wall | Ideal $L \to \infty$ No-Go Wall |
|---|---:|---:|---:|---:|---:|---:|
| Island-entropy (`p = 1/4096`) | `8.3178` | `120.3884` | `99.8132` | `86.6683` | `66.5421` | `16.6355` |
| Path percolation (`p = 1/256`) | `5.5452` | `86.6683` | `66.5421` | `64.0990` | `44.3614` | `11.0904` |
| 4D plaquette-animal KP (`1/(20e)`) | `3.9957` | `67.7565` | `47.9488` | `51.4298` | `31.9659` | `7.9915` |
| 4D plaquette-animal bare (`1/20`) | `2.9957` | `55.5068` | `35.9488` | `43.2177` | `23.9659` | `5.9915` |

Because the constant-magnetic-field no-go walls (`5.9915 / 23.9659 / 35.9488` at $\tau = 0.50$) sit well above the strong-coupling edges (`0.5325` for 4D $SU(2)$, `0.7230` for 4D $SU(3)$), the intermediate crossover windows `(0.5325, ~55)` ($SU(2)$) and `(0.7230, ~106)` ($SU(3)$) remain strictly **`OPEN`**.

---

## 4. Quenched Mixed-Background Collars, Axial-Tree Gauge Fixing, and the Frustrated $SU(2)$ $S^2$ Obstruction

### 4.1 Conditional Kotecký–Preiss Dominance, Subadditivity, and Markov Factorization (`PROVED`)

**Theorem 4.1 (Quenched Mixed-Background Structural Spine, `PROVED`).**
Inside `lean/YMUvInterfaceCertified.lean` (Theorems 10–14):

1. *Overhead Cancellation and Markov Covariance (`quenched_polymer_ratio_overhead_cancel_and_cov_bound`):* Any strictly positive extensive background overhead $O > 0$ cancels identically in normalized polymer ratios, and bounded conditional expectations satisfy $|Q_m(fg) - Q_m(f)Q_m(g)| \le 2 M_f M_g$.
2. *Chemical-Distance Subadditivity (`chemical_distance_subadditivity_along_polymer_chains`, `axioms = []`):* Along any connected overlapping polymer chain in the presence of frozen rough defects $F$, the accumulated small-field cardinality dominates the small-field traversal cost of a connecting lattice path: $d_{\mathrm{sf}}(x, y; F) \le \sum_{\gamma} |\gamma \setminus F|$.
3. *Island-Exit Entropy Percolation (`unified_path_percolation_island_entropy_absorption`):* Absorbing 4D large-field island boundary exit entropy $E_{\mathrm{isl}} = 8$ into branching $B = 8$ gives the sharp uniform threshold $p < 1/(B E_{\mathrm{isl}})^2 = 1/4096$ with closed-form telescoping tail domination uniformly in horizon $M$.
4. *Conditional Kotecký–Preiss Dominance (`lf1_conditional_kp_mixed_boundary_dominance`):* If conditional activities obey (H1) uniform-in-$y \in Y_{\mathrm{frz}}$ decay $w(y, \gamma) \le B (q_1 q_2)^{|\gamma \setminus F|}$ ($q_2 \le 1$), (H2) chemical-distance floor $d_{\mathrm{sf}} \le |\gamma \setminus F|$, and (H3) active-sea tilted KP sum $\sum B q_1^{|\gamma \setminus F|} \le C_{\mathrm{kp}}$, then uniformly for every rough boundary state $y \in Y_{\mathrm{frz}}$, $\sum w(y, \gamma) \le C_{\mathrm{kp}}\,q_2^{d_{\mathrm{sf}}}$.
5. *Smooth-Collar Disjoint-Island Factorization (`lf1_smooth_collar_markov_factorization_and_ratio_cancel`):* Decoupled frozen islands have exact zero covariance, and cross-collar coupling $D_{fg}$ scales with exact factor $O_{\mathrm{ext}}^2$, cancelling identically against $(O_{\mathrm{ext}} Z_1 Z_2)^2$.

### 4.2 2D $U(1)$ Axial Spanning-Tree Gauge-Fixing Hessian and Nonlinear Cosine Response (`COMPUTED`)

On a genuine 2D $U(1)$ lattice gauge torus of size $M \times M$ ($M = 3 N_{\mathrm{blk}}$ for $N_{\mathrm{blk}} \in \{2, 3, 4\}$, action $\frac{1}{2}\|C A\|^2 + \frac{\kappa}{2}\|P A\|^2$ with gauge-covariant straight-line coarse block averages $P$ and $\kappa = 1$), the unfixed Hessian $H_{\mathrm{unfixed}} = C^T C + \kappa P^T P$ possesses exact fine-vertex gauge zero modes (`32/72` on `6 x 6`, `72/162` on `9 x 9`, `128/288` on `12 x 12`). Imposing exact axial spanning-tree gauge fixing inside every $3 \times 3$ block ($L^2 - 1 = 8$ tree links per block, mirroring `Forest S.ratio`) eliminates all local gauge zero modes (`0` zero modes at every size) and yields a volume-uniform strictly positive spectral floor certified by pure-Python $LDL^T$ factorization of $H_{\mathrm{fixed}} - \mu_{\mathrm{lo}} I$ (`ldlt_residual_inf < 1e-12`):

| Torus ($L_{\mathrm{blk}} = 3$) | Fine Links | Tree Links | Free Links | Unfixed Zero Modes | Fixed Zero Modes | Certified $LDL^T$ LB $\mu_{\mathrm{lo}}$ | Computed $\lambda_{\min}(H_{\mathrm{fixed}})$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `6 x 6` (`N_blk = 2`) | `72` | `32` | `40` | `32` | `0` | `0.11215` | `0.112158` |
| `9 x 9` (`N_blk = 3`) | `162` | `72` | `90` | `72` | `0` | `0.11580` | `0.115804` |
| `12 x 12` (`N_blk = 4`) | `288` | `128` | `160` | `128` | `0` | `0.11215` | `0.112158` |

Complementing the linear Hessian check, a genuinely nonlinear 2-link cosine block-averaged action $S_\beta(\theta_1, \theta_2; v_1, v_2) = -\beta[\cos(\theta_1 - v_1) + \cos(\theta_2 - v_2) + \frac{1}{2}\cos(\theta_1 - \theta_2)]$ replayed by 128-point periodic trapezoidal quadrature confirms a strictly nonzero $O(1/\beta)$ finite-$\beta$ anharmonic correction converging smoothly to the Gaussian limit `0.25`: $R(2) = 0.177306$ ($\beta(0.25 - R) = 0.14539$), $R(10) = 0.238666$ ($0.11334$), $R(50) = 0.247798$ ($0.11011$), and $R(100) = 0.248903$ ($0.10974$).

### 4.3 Exact Finite-Group Collars (`Z_2`, `Q_8`) and 4D Inward-Pocket Instability (`PROVED` + `COMPUTED`)

Replaying exact transfer-matrix collar chains of depth $d = 1\dots 5$ in 180-digit pure-Python `Decimal` (eliminating float64 underflow down to `2.12e-139` at $\beta = 16, \kappa = 2.0, d = 5$) confirms monotone exponential collar decay matching the exact transfer-matrix spectral gap across all $\kappa \in \{0.5, 1.0, 2.0\}$ and $\beta \in \{1, 2, 4, 8, 16\}$ for both Abelian $\mathbb{Z}_2$ and non-Abelian $Q_8$ (where worst-case single-link frustration sits at $-1$, while two-staple non-commuting frustration $(+i, +j)$ at $\beta = 8, \kappa = 1$ cuts $d = 1$ sensitivity by `1,490x`, `6.71e-4` vs `1.0003`, decaying to `8.54e-18` vs `1.91e-14` at $d = 5$):

| Group ($\kappa = 1.0$) | $\beta = 1$ (`gap` / `d5`) | $\beta = 2$ (`gap` / `d5`) | $\beta = 4$ (`gap` / `d5`) | $\beta = 8$ (`gap` / `d5`) | $\beta = 16$ (`gap` / `d5`) |
|---|---|---|---|---|---|
| `Z_2` (Abelian) | `2.0242` / `6.99e-5` | `4.0003` / `4.04e-9` | `8.0000` / `8.49e-18` | `16.0000` / `3.61e-35` | `32.0000` / `6.51e-70` |
| `Q_8` (Non-Abelian, worst `-1`) | `1.2000` / `3.82e-3` | `1.6576` / `5.60e-4` | `3.9309` / `1.49e-8` | `7.9987` / `2.56e-17` | `16.0000` / `1.08e-34` |

**Theorem 4.2 (4D Rough-Boundary Pocket Instability & Geometric Collar Decay, `PROVED`).**
1. (`lf1_boundary_pocket_hessian_stability_and_halo_sufficiency`, `[propext]`) For a 4D active collar link touching $n_{\mathrm{bad}} \le 6$ worst-case anti-aligned rough plaquettes and $6 - n_{\mathrm{bad}}$ smooth plaquettes plus block penalty $\kappa \ge 0$, the effective Hessian eigenvalue $s_{\mathrm{eff}} = (6 - 2 n_{\mathrm{bad}}) + \kappa$ is strictly positive on exposed flat faces and edges ($n_{\mathrm{bad}} \le 2$, $s_{\mathrm{eff}} \ge 2 + \kappa$) and strictly negative inside unbuffered inward pockets ($n_{\mathrm{bad}} \ge 4$) whenever $\kappa < \kappa_{\mathrm{crit}}(n_{\mathrm{bad}}) = \max(0, 2 n_{\mathrm{bad}} - 6)$.
2. (`lf1_collar_depth_geometric_decay_envelope`, `[propext]`) One-step smooth-collar contraction outside a halo buffer of thickness $h$ propagates geometrically across every depth $h + t$.

Direct `3 x 3` Lie-algebra Hessians agree with $s_{\mathrm{eff}}$ across all `42` pairs $(n_{\mathrm{bad}} \in \{0\dots 6\}, \kappa \in \{0, 0.5, 1, 2, 3, 4.5\})$ to `< 1e-6`, and 256-point/64-point continuous quadrature confirms that an unbuffered $n_{\mathrm{bad}} = 4, \kappa = 0.5$ pocket flips the $d = 1$ link completely into the rough sector ($E[\cos] = -0.9458$, $\Delta(d_1) = 1.927$ for $SU(2)$ at $\beta = 16$), while absorbing $d = 1$ pockets into `Frozen` via a `Q.halo` dilation collar immediately restores uniform exponential decay $\alpha(2 \to 5) = 1.9939$ across $d = 2\dots 5$ (matching the flat-face $SU(2)$ collar rate `1.7296 -> 1.9962` across $\beta = 2\dots 16$).

### 4.4 The Frustrated 2-Link $SU(2)$ $S^2$ Goldstone Zero-Mode Obstruction (`PROVED` + `COMPUTED`)

Consider two active collar links $(u_1, u_2) \in SU(2) \times SU(2)$ sharing a single anti-aligned rough plaquette (Model B), with classical energy
$$E(u_1, u_2; \kappa) = \left(1 + \frac{1}{2}\operatorname{Re}\operatorname{Tr}(u_1 u_2^\dagger)\right) + \kappa\left(2 - \frac{1}{2}\operatorname{Re}\operatorname{Tr}(u_1) - \frac{1}{2}\operatorname{Re}\operatorname{Tr}(u_2)\right).$$
Writing $s = u_1 + u_2$ as a quaternion sum ($|s|^2 = 2 + \operatorname{Re}\operatorname{Tr}(u_1 u_2^\dagger)$ and $s_0 = \frac{1}{2}\operatorname{Re}\operatorname{Tr}(u_1 + u_2)$) yields the global identity on all of $SU(2) \times SU(2)$:
$$E(u_1, u_2; \kappa) = \frac{1}{2}|s|^2 - \kappa s_0 + 2\kappa = \frac{1}{2}\bigl((s_0 - \kappa)^2 + |\mathbf{s}|^2\bigr) + \left(2\kappa - \frac{\kappa^2}{2}\right).$$
Hence for $0 \le \kappa < 2$, the **global** minimum on $SU(2) \times SU(2)$ equals $E_{\min}(\kappa) = 2\kappa - \kappa^2/2$ and is attained precisely on the set $\{u_1 + u_2 = \kappa I\}$, parameterized by $u_1 = \exp(i\theta\,\mathbf{n}\cdot\boldsymbol{\sigma})$, $u_2 = \exp(-i\theta\,\mathbf{n}\cdot\boldsymbol{\sigma})$ with $\cos\theta = \kappa/2$ and arbitrary unit axis $\mathbf{n} \in S^2$, where
$$E(\theta, \mathbf{n}; \kappa) = 2\left(\cos\theta - \frac{\kappa}{2}\right)^2 + \left(2\kappa - \frac{\kappa^2}{2}\right).$$

**Theorem 4.3 (Frustrated $SU(2)$ $S^2$ Goldstone Identity, `PROVED`).**
`lf1_su2_frustrated_shared_plaquette_s2_zero_mode_identity` proves the exact cleared-denominator completing-the-square law $2(2c - k)^2 + (8kd - 2k^2) = 4(2c^2 + 2k(d - c))$, strict energy drop below the smooth vacuum $2d^2$ whenever $0 < \kappa < 2$ ($m < d$), and global optimality of the smooth vacuum $c = d$ whenever $\kappa \ge 2$ ($2d \le k$).

Direct `6 x 6` Lie-algebra Hessian replay (`data/lf1_collar_and_gauge_cert.json`, verified across 6 axes $\mathbf{n} \in S^2$ to `< 1e-14`) establishes the sharp non-Abelian zero-mode signature:

| $\kappa$ | Exact $E_{\min}$ | Exact Zero Modes at Min | $\lambda_{\min}$ at Min | $\lambda_{\min}$ at $(I, I)$ | Geometric Regime |
|---:|---:|---:|---:|---:|---|
| `0.0` | `0.0000` | `3` | `0.0000` | `-2.0000` | Full $SU(2) \cong S^3$ anti-aligned manifold ($u_1 = -u_2$) |
| `0.5` | `0.8750` | `2` | `0.0000` | `-1.5000` | Continuous $S^2$ Goldstone zero-mode manifold ($\cos\theta = 1/4$) |
| `1.0` | `1.5000` | `2` | `0.0000` | `-1.0000` | Continuous $S^2$ Goldstone zero-mode manifold ($\cos\theta = 1/2$) |
| `2.0` | `2.0000` | `3` | `0.0000` | `0.0000` | Critical quartic transition at $(I, I)$ |
| `4.0` | `2.0000` | `0` | `+2.0000` | `+2.0000` | Unique strictly convex smooth minimum $(I, I)$ |

Because $E(u_1, u_2; \kappa)$ depends only on traces, the minimizer manifold $\{u_1 + u_2 = \kappa I\}$ ($0 < \kappa < 2$) is precisely the orbit of the residual global conjugation symmetry $(u_1, u_2) \mapsto (g u_1 g^\dagger, g u_2 g^\dagger)$ of this 2-link reduction, so its two Hessian zero modes are exact Goldstone symmetry directions. (In a full 4D collar with fixed non-commuting staples from distinct neighboring rough plaquettes, global conjugation is generically broken — as illustrated by Model A below — whereas it is exact on this isolated 2-link shared-plaquette reduction.) Unlike Abelian $U(1)$, which has only a discrete two-point well $u_1 = e^{\pm i\theta}, u_2 = e^{\mp i\theta}$ with zero continuous zero modes, naive unfixed Gaussian perturbation theory around a single point on the $SU(2)$ minimizer manifold encounters two exact zero modes throughout $0 < \kappa < 2$. Consequently, absorbing shared rough plaquettes into `Frozen` via a `Q.halo` dilation collar (or imposing $\kappa > 2$) is **one sufficient remedy** to restore strict local convexity around $(I, I)$; collective-coordinate integration or gauge-orbit fixing of the $S^2$ symmetry orbit is a standard alternative. (For completeness, Model A with non-commuting $Q_8$ staples $B_1 = \{i, j, -1\}$, $B_2 = \{j, k, -1\}$ is also replayed in `data/lf1_collar_and_gauge_cert.json`, confirming non-commuting minimizers with $\|[u_1, u_2]\|_F \in [0.841, 1.200]$ and strictly positive curvature $\lambda_{\min} \ge 1.255$ for $\kappa \le 1$, and smooth stabilization at $\kappa > 1$.) Full infinite-volume 4D multi-link conditional bounds on `Density.real_push` remain strictly **`OPEN`**.

---

## 5. Standalone UV Interface Algebra and Offline Verification Methodology

### 5.1 Off-Center `Drake` Spacing Without `FS` and Label-Free `Menu.couple` Carry (`PROVED`)

Two additional standalone algebraic obstructions on the direct UV path (`OPEN-UV-1` and `OPEN-UV-2`) are closed in Group 4 of `lean/YMUvInterfaceCertified.lean`:

1. **`open_uv1_offcenter_drake_spacing_without_fs` (`[propext, Quot.sound]`):** In any discrete metric `(α, sep)`, coarse block centers separated by $D_{\min} + 2 R_{\mathrm{blk}}$ guarantee pairwise separation $\ge D_{\min}$ for arbitrary off-center fine insertions inside each block of radius $R_{\mathrm{blk}}$, removing the finest-shell coincidence restriction `FS`.
2. **`open_uv2_label_free_menu_couple_finite_carry` (`[propext, Quot.sound]`):** Across any finite carry depth $K$, the explicit strictly positive rational level-0 weight `menuCarryWeight0 phi s t wTop K` satisfies both the top cap $w_K \le w_{\mathrm{top}}$ and every doubled fare cap $4 w_{m+1} s_m \le 1$, $2 w_{m+1} t_m \le 1$ for $0 \le m < K$.

### 5.2 Offline Verification Architecture (`COMPUTED`)

`scripts/verify_bundle.py` uses **pure Python 3 standard library only** (`0` third-party installs, `0` AST `assert` statements, `0` bytes written inside the unpacked bundle) and executes six stages:

- **Stage 0 (Integrity):** AST `assert == 0`, exact disk manifest (`10` files, `3` directories, zero stray files or empty directories), `SHA256SUMS.txt` (`9/9`), and pinned SHA-256 of both JSON data certificates.
- **Stage 1 (LF-2 Pure-`Decimal` Replay):** Recomputes all `34` crossover roots to `residual < 1e-65`, certifies all `8` fixed-$\tau = 0.50$ 4D $SU(2)$ RP Chessboard thresholds (using the exact $\mathrm{rate}_{\mathrm{lb}}^{(k)}(\beta, \alpha)$ formula of Section 3.3 with 512-subinterval upper Riemann sums and Bessel series), checks all no-go walls, `RG` absorption steps, and `HasExcitations` short-distance constants.
- **Stage 2 (LF-1 & Gauge-Hessian Replay):** Rebuilds the 2D $U(1)$ gauge Hessians (`6 x 6`, `9 x 9`, `12 x 12`), verifies exact integer fine-gauge nullspaces (`32, 72, 128`) and certified $LDL^T$ lower bounds (`0` fixed zero modes, `lam_min >= 0.11215`), replays the 128-point nonlinear cosine response, replays all 180-digit `Decimal` `Z_2` and `Q_8` collars, replays all `42` 4D pocket Hessians and continuous `U(1)`/`SU(2)` multi-depth collars, and replays Model A and Model B (`S^2` Goldstone manifold, `6`-axis invariance, `[3, 2, 2, 3, 0]` exact zero modes).
- **Stage 3 (Cross-Artifact Parity):** Verifies exact headline constants, hashes, pinned upstream commit SHA `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, H1 title parity, `19/19` Bridge axiom declarations, and Lean header axiom breakdown.
- **Stage 4 (Planted Python Controls):** Spawns `12/12` isolated `python -O -I` negative controls (all rejected with `exit = 1`).
- **Stage 5 (Lean `4.34.1` Kernel Replay & B3+/B4+ Pinning):** Verifies `lean --version` (`4.34.1`) with fail-closed `--lean`/`LEAN_BIN` handling and stripped-`PATH` `PATH`-prepending, compiles `lean/YMUvInterfaceCertified.lean` inside a temporary directory with `-DwarningAsError=true` (`0` errors, `0` warnings), runs `lean/CheckReplay.lean --emit-canonical` at `trustLevel = 0` (`295` constants, `19/19` theorem type hashes, `58/58` transitive local helper hashes independently re-hashed in Python, `0 Classical.choice`, `19/19` live Bridge & Lean-header axiom cross-check), and confirms `10/10` standalone planted Lean controls in `lean/YMUvInterfaceCertified_planted_fail.lean` are individually refuted by kernel `decide`.

---

## 6. References (`CITED`)

- [1] J. M. Combes and L. Thomas (1973), *Asymptotic behaviour of eigenfunctions for multiparticle Schrödinger operators*, Commun. Math. Phys. 34, 251–270.
- [2] K. G. Wilson (1974), *Confinement of quarks*, Phys. Rev. D 10, 2445–2459.
- [3] K. Osterwalder and E. Seiler (1978), *Gauge field theories on a lattice*, Ann. Phys. 110, 440–471.
- [4] E. Seiler (1982), *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics 159, Springer.
- [5] T. Balaban (1983), *(Higgs)$_{2,3}$ quantum fields in a finite volume I–III*, Commun. Math. Phys. 85–88; and T. Balaban (1989), *Large field renormalization II. Localization, exponentiation, and bounds for the $R$ operation*, Commun. Math. Phys. 122, 355–392.
- [6] R. L. Dobrushin and S. B. Shlosman (1985), *Constructive criterion for the uniqueness of Gibbs field*, in Statistical Physics and Dynamical Systems, Birkhäuser, 347–370.
- [7] R. Kotecký and D. Preiss (1986), *Cluster expansion for abstract polymer models*, Commun. Math. Phys. 103, 491–498.
- [8] D. Brydges (1986), *A short course on cluster expansions*, in Phénomènes Critiques, Systèmes Aléatoires, Théories de Jauge (Les Houches 1984), North-Holland, 129–183.
- [9] B. Helffer and J. Sjöstrand (1994), *On the correlation for Kac-like models in the convex case*, J. Stat. Phys. 74, 349–409.
- [10] A. Jaffe and E. Witten (2000), *Quantum Yang–Mills theory*, Clay Mathematics Institute Millennium Prize Problem Statement.
- [11] J. Dimock (2013), *The renormalization group according to Balaban I–III*, Rev. Math. Phys. 25–26.
- [12] `OpenAI-YM-20261028` (2026), public Lean 4 Yang–Mills existence formalization repository (`https://github.com/yang-mills-group/OpenAI-YM-20261028`, pinned git commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, November 2026 release describing existence of pure 4D Yang–Mills with the positive mass gap $m > 0$ open; cited strictly as an external public repository — not bundled and not re-compiled or audited in Mathlib inside this archive).
- [13] Sonny (2026), *Unconditional Four-Dimensional Lattice Yang–Mills Strong-Coupling Correlation Decay and Unrestricted $L^2$ Langevin Spectral Gaps* (`gcy-p67-ym-su3-07230-v1`, Zenodo DOI `10.5281/zenodo.24592592`, and `gcy-p66-ym-su3-06800-strong-end-v1`, Zenodo DOI `10.5281/zenodo.24574537`, separate strong-coupling companion deposits).
