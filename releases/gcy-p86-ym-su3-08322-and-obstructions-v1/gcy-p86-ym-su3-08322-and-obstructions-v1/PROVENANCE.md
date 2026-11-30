# Provenance Ledger and Attribution (Shoulders of Giants)

- **Deposit ID:** `gcy-p86-ym-su3-08322-and-obstructions-v1` (The GCY Standard)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **Archival Study Predictions Log (`data/study_predictions_archive.json`):**
  - `external_timestamp_authority: false` (hypotheses were logged locally in two study workspaces at `2026-11-29T08:33:22Z` for `YM-C7` and `2026-11-29T13:11:02Z` for `YM-C8` prior to execution; no third-party external timestamp authority was used; archived alongside final outcomes).
  - **Candid Negative & Unreached Outcomes Recorded:** Branch A (`1`-step conditional-Poincaré) is marked **`CONFIRMED_KILL_OF_BRANCH_A`**, the `4D SU(2)` $L^2$ `B_3` lift (`0.324213 << 0.5325`) is marked **`KILLED`**, the optimistic `YM-C7` stretch window `[0.8350, 0.8800]` is marked **`UNREACHED_AND_SU2_L2_KILLED`** (local ceiling near `0.8322` due to $e^{2\mathrm{osc}} \approx 1.0343$), and the two-sided single-cell Tomboulis ratio bridge (`YM-C8`) is marked **`TOMBOULIS_TWO_SIDED_WINDOW_KILLED`**.

---

## 1. Archive Data Lineage, Precision Provenance, and Verification Architecture

1. **Multi-Link `2B3` Certification Data (`data/ym_c7_*.json`):**
   - `data/ym_c7_phase0_dual_litmus_and_bianchi.json`: `d = 3, 4, 5` ($r = 2, 4, 8$) `D_4 o P_r` Creutz scaling, 5D unstable bulk transition fixed-point brackets, scale-$L$ saturation vs. 1-loop 4D Yang-Mills mismatches (`L = 2, 3, 4, 8, 16`), exact $2^4$ / $2^5$ axial-tree incidence/BCH energies and magnetic 1-loop paramagnetic shifts, and exact `2^4 -> 1^4` Tomboulis denominator ceiling `2^43 / (3^4 * 5^12 * 7^4)`.
   - `data/ym_c7_phase1a_conditional_poincare.json`: Exact open-cell `[0,2]^d` ($d = 4, 5$) conditional Hessians (`U(1)` and `SU(2)`, flat and frustrated boundaries) plus empirical 2-scale conditional Monte Carlo diagnostics on $4^4$ and $4^3 \times 2^2$ (`RECORDED-MC`, diagnostic only).
   - `data/ym_c7_phase1b_block_lift_and_litmus.json`: `S_8` vs `2B3` single-link saturation scan, mandatory `4D U(1)` ($\beta = 1.01$) and `5D SU(2)` ($\beta_W = 2.25$) litmus checks, and the `4D SU(2)` $L^2$ Haar cap `0.324213 << 0.5325`.
   - `data/ym_c7_2b3_su3_08322_cert.json`: Certified Clebsch-Gordan / Peter-Weyl error ceilings (`<= 5.602e-76`), Stage A/B/C/D rational-and-Arb certificate tables across `m2b3_08250`, `m2b3_08321`, and `m2b3_08322` (`4.4384x` SZZ, `alpha_2B3 <= 0.999685`), plus `cleanroom_checks_headline` (`80k` Haar-$SU(3)$ variance check, `10k` shifted-domain sample check, unsymmetrized central FD commutator check).
   - **Replay Boundary Transparency:** `scripts/verify_bundle.py` (in both default pure-stdlib mode and `--exact-stdlib`) replays from scratch: all Stage D equations (including exact rational all-orders envelope `expUpperEnv 3` and 60-digit outward `-ln(alpha)/2`), Stage B quadrature weights and `osc_ub` identity, Stage C exact 4D domain containment inside $\Omega(x_{\max})$ (`u0 in [0,1]`, `b2_x in [-x_max, 0]`, non-crossing of `t = 1/2` with sign switch on `a2_x`), pairwise disjointness, and volume `x_max^2` and $M \ge 3$ floors and outward $c_1$ bounds, star-shaped `0.8321 in 0.8322` inclusion, scale-$L$ mismatches, Ito-Seiler rational and log deficit, axial-tree `2^4`/`2^5` BCH and magnetic shifts, Phase 1A open-cell Hessians (`7, 9, 21, 27` variables), Phase 1B dual litmus and `SU(2)` cap, and `d = 3, 4, 5` `SU(2)` Heat-Kernel shifts at $\beta = 10$. The full multi-leaf 256-bit `flint.arb` Stage A (`334`–`353` active leaves), Stage B (`2,269` 3D Weyl bins), and Stage C (`18,010 + 16,663` Degree-2 `TM4` + Rump Hermitian Cholesky leaves) branch-and-bound covers were generated upstream in `python-flint 0.9.0` (`256`-bit `arb`, Johansson 2017 [19]; Rump 2006 [15]) and are labeled explicitly as **`UPSTREAM-ARB256-CERTIFIED`** (audited here and optionally spot-checked under `--with-arb`, not re-executed leaf-by-leaf in pure stdlib).

2. **Twisted-Vortex Ratio & Unprojected `2x` Character Flow Data (`data/ym_c8_*.json`):**
   - `data/ym_c8_phase0_character_flow.json`: `4D SU(2)` HK & unprojected Wilson ($K = [0, 2, 4, 7, 10, 18, 37, 77]$ to $\beta \le 0.5325$), `4D SU(3)` HK ($K = [0, 0, 1, 3, 4, 7, 16, 34]$ to $\beta \le 0.8350$), `4D U(1)` and `5D SU(2)` controls (`UPSTREAM-ARB256-CERTIFIED` at 256/1024-bit Arb), plus `1.5891408458` 1-step Wilson crossover and Ito-Seiler exact fraction.
   - `data/ym_c8_phase1_twisted_ratios.json`: `2^4`, `2^5`, `4^4` thermodynamic-integration and bridge Monte Carlo twisted-to-periodic ratios (`RECORDED-MC`, diagnostic only) plus exact `U(1)` $2^4$ saddle action factor `16*(1 - cos(pi/4))`.
   - `data/ym_c8_phase1b_seam_and_hessian.json`: `192 x 192` periodic vs toron 1-loop Hessian mode counts and determinants (replayed from scratch in `scripts/verify_bundle.py`), `fine_beta_flip_scan`, `(4,4,2,2)` finite-size scaling (`RECORDED-MC`), and `arb256_alpha_obstruction` table (with 1-step Wilson crossover bracket and $\alpha_{\max}^W(\beta)$ across `[2.25, 20.0]` replayed from scratch via 60-digit pure-stdlib outward interval Bessel arithmetic).

3. **Standalone Zero-Mathlib Lean `4.34.1` Formal Cores (`lean/`):**
   - `lean/YMC7Certified.lean` (`397` constants, `15/15` targets `[propext, Quot.sound]`, `109` helper pins) + `lean/YMC7Certified_planted_fail.lean` (`16` controls).
   - `lean/YMC8Certified.lean` (`187` constants, `12/12` targets [`11` `[propext, Quot.sound]`, `1` `[]`], `55` helper pins) + `lean/YMC8Certified_planted_fail.lean` (`12` controls).
   - `lean/CheckReplay.lean` replays both compiled `.olean` modules using `Lean.Kernel.Environment.replay` at **`trustLevel = 0`** with `0 Classical.choice`, `0 sorry`, `0 admit`, `0 native_decide`, `0 unsafe`, and `-DwarningAsError=true`; `scripts/verify_bundle.py` additionally invokes `--emit-pins` into a temporary file to independently hash-check all `27` target theorem signatures and all `164` transitive local helper definitions in Python against embedded constants.

---

## 2. Companion Deposit Lineage (`Go Check Yourself`)

This deposit builds directly on five verified published deposits in the Go Check Yourself lattice Yang-Mills series:

- **`gcy-p54-v2`** (`10.5281/zenodo.24570349`, 2026) — Lean-certified 2nd-order strong-coupling adjoint hopping suppression (`[]` axioms) and spin-network diagonalization [21].
- **`gcy-p66-ym-su3-06800-strong-end-v1`** (`10.5281/zenodo.24574537`, Concept `10.5281/zenodo.24574536`, 2026) — 4D strong-coupling block contractions to $\beta_W = 0.6800$ ($SU(3)$) and $0.5073$ ($SU(2)$), $c(13)=0, c(14)=1316$, and `FP > KP` [22].
- **`gcy-p67-ym-su3-07230-v1`** (`10.5281/zenodo.24592592`, Concept `10.5281/zenodo.24592591`, 2026) — unconditional 4D strong-coupling (H2) and unrestricted $L^2$ Langevin gaps to $\beta_W = 0.7230$ ($SU(3)$) and $0.5325$ ($SU(2)$), `c(15)-c(20)`, and $(2 \times 2) \times \infty$ $SU(2)$ transfer-matrix gaps [23].
- **`gcy-p67-ym-c21-and-obstructions-v1`** (`10.5281/zenodo.24633414`, Concept `10.5281/zenodo.24633413`, 2026) — Adjoint-Isometry Equivalence, rooted complex count $c(21) = 796,719$, and four `KILLED` multi-link walls around `0.7230` [24].
- **`gcy-p73-ym-uv-interface-v1`** (`10.5281/zenodo.24633620`, Concept `10.5281/zenodo.24633619`, 2026) — continuum-UV seams (`HasExcitations` structural bridge explicitly noting $m < \infty$ vs $m > 0$, $\alpha = 2$ crossover collapse, and frustrated $SU(2)$ $S^2$ collar zero modes) [25].

---

## 3. Attribution (Shoulders of Giants)

1-to-1 aligned with the References (`[1]`–`[25]`) in `MANUSCRIPT.md` Section 9 and checked programmatically in `scripts/verify_bundle.py`:

- **[1] K. G. Wilson (1974):** Lattice gauge formulation of quark confinement and plaquette action.
- **[2] K. Osterwalder and E. Seiler (1978)** & **[6] E. Seiler (1982):** Reflection positivity and constructive strong-coupling mass-gap foundations.
- **[3] M. Creutz (1979)** & **[4] M. Creutz (1980):** Critical spacetime dimensionality ($d = 5$ bulk deconfining transition) and Monte Carlo $SU(2)$ lattice gauge theory.
- **[5] A. H. Guth (1980)** & **[7] J. Fröhlich and T. Spencer (1982):** Nonconfining massless Coulomb phase in 4D compact $U(1)$ (mandatory negative control).
- **[8] E. Witten (1982):** Supersymmetric Hodge/Witten Laplacian operator geometry.
- **[9] E. T. Tomboulis (1983)** & **[17] E. T. Tomboulis (2007):** Reflection-positive multi-scale plaquette blocking and interpolating ratio bounds.
- **[10] R. L. Dobrushin and S. B. Shlosman (1985):** Multi-site uniqueness and contraction criteria.
- **[11] R. Kotecký and D. Preiss (1986)** & **[16] R. Fernández and A. Procacci (2007):** Polymer cluster-expansion criteria.
- **[12] R. Holley and D. W. Stroock (1987):** Bounded-perturbation variance and Poincaré transfer inequality.
- **[13] T. Balaban (1989):** Rigorous ultraviolet renormalization group for 4D lattice Yang-Mills at weak coupling.
- **[14] A. Jaffe and E. Witten (2000/2006):** Clay Millennium Prize problem statement for 4D quantum Yang-Mills existence and mass gap.
- **[15] S. M. Rump (2006):** Certified Cholesky positive-definiteness test for interval Hermitian matrices.
- **[18] K. R. Ito and E. Seiler (2007, 2008):** Exact analysis of denominator normalization gaps in Tomboulis' approach.
- **[19] F. Johansson (2017):** Arbitrary-precision ball arithmetic in FLINT/Arb.
- **[20] H. Shen, R. Zhu, and X. Zhu (2023):** Strong-coupling stochastic quantization / Langevin spectral gap baseline (`SZZ`, $\beta_W = 0.1875$ on $SU(3)$).
- **[21]–[25] Sonny (2026):** Companion Go Check Yourself deposits (`gcy-p54-v2`, `gcy-p66`, `gcy-p67`, `gcy-p67-ym-c21`, `gcy-p73`).
