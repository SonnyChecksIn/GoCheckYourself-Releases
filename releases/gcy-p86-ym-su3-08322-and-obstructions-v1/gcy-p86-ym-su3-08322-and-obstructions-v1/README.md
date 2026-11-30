# Four-Dimensional SU(3) Multi-Link 2B3 Lattice Yang-Mills Mass Gap Past 0.8320 to beta_W = 0.8322 (4.4384x SZZ) and Non-Abelian Multiscale RG Obstruction Theorems

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p86-ym-su3-08322-and-obstructions-v1`
- **Companion Deposits:** Continues `gcy-p73-ym-uv-interface-v1` (`10.5281/zenodo.24633620`, Concept `10.5281/zenodo.24633619`), `gcy-p67-ym-c21-and-obstructions-v1` (`10.5281/zenodo.24633414`, Concept `10.5281/zenodo.24633413`), `gcy-p67-ym-su3-07230-v1` (`10.5281/zenodo.24592592`, Concept `10.5281/zenodo.24592591`), `gcy-p66-ym-su3-06800-strong-end-v1` (`10.5281/zenodo.24574537`, Concept `10.5281/zenodo.24574536`), and `gcy-p54-v2` (`10.5281/zenodo.24570349`)
- **Standard:** The GCY Standard (`https://gocheckyourself.org/standard/`, Gates G1–G11)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p86-ym-su3-08322-and-obstructions-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `81T25`, `81T13` (Primary); `82B20`, `81T08`, `03B35` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p86-ym-su3-08322-and-obstructions-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`25` sealed files including `MANIFEST.json`, plus `SHA256SUMS.txt` itself = `26` files total across `data/`, `lean/`, and `scripts/`) and verified offline by `scripts/verify_bundle.py`.

## Lead Results and Strict Evidence Separation

Under the standard lattice Wilson normalization $-S_W(U) = \beta_W \sum_p \frac{1}{N}\operatorname{Re}\operatorname{Tr}(U_p)$ ($\gamma_W = \beta_W/3$ on $SU(3)$, $\cos\phi_p$ on $SU(2)$, $\cos\theta_p$ on $U(1)$), previous single-link decimation pushed unconditional 4D $SU(3)$ mass-gap and unrestricted $L^2$ Langevin spectral-gap bounds to $\beta_W = 0.7230$ (`gcy-p67`) and encountered a realizable single-link $S_8$ saturation wall at $\beta_W = 0.8320$ (`diag(6, 0, 0)`). This deposit closes two complementary results and explicitly walls off every obstruction and remaining open seam:

1. **Unconditional Multi-Link `2B3` 4D `SU(3)` Mass Gap Strictly Past `0.8320` (`PROVED` + `COMPUTED` + `UPSTREAM-ARB256-CERTIFIED`):**
   - Replacing single-link $S_8$ conditioning by a **3-block sequential Gauss–Seidel (`2B3`) decomposition** ($B_3^{(0)} = \{e_a, e_c, e_{-c}\}$, $B_3^{(1)} = \{e_{-b}, e_d, e_{-d}\}$, $\{e_{-a}\}$) with zero dropped cross-block commutators, sharp $\mathbb{Z}_3$-invariant $SU(3)$ Deltoid sum-of-squares ($y_0^2 - 3 x_0^2 \le 9/16$), 16-piece $t$-split quadrature, star-shaped $m$-space inclusion, and Holley–Stroock transfer certifies unconditional physical mass gaps $m_{\mathrm{phys}} > 0$ and unrestricted $L^2(\mu_W)$ Langevin spectral gaps $\rho_{\mathrm{unr}} > 0$ (uniform in all even $L \ge 4$ and in the $\mathbb{Z}^4$ thermodynamic limit) across three milestones strictly past `0.7230` (`gcy-p67`) and past `0.8320`:
     - **`m2b3_08250`** ($\beta_W = 33/40 = 0.8250$, `4.4000x` Shen–Zhu–Zhu baseline `0.1875`): $\alpha_{2B3} \le 0.996316$, $m_{\mathrm{phys}} \ge 0.0018456$, $\rho_{\mathrm{unr}} \ge 0.0035483$;
     - **`m2b3_08321`** ($\beta_W = 8321/10000 = 0.8321 > 0.8320$, `4.4379x` SZZ): $\alpha_{2B3} \le 0.999681$, $m_{\mathrm{phys}} \ge 0.0001596$, $\rho_{\mathrm{unr}} \ge 0.0003122$;
     - **`m2b3_08322`** ($\beta_W = 4161/5000 = 0.8322 > 0.8320$, **`4.4384x` SZZ**): $\alpha_{2B3} \le 0.999685$, $m_{\mathrm{phys}} \ge 0.0001576$, $\rho_{\mathrm{unr}} \ge 0.0003083$.
   - Mandatory dual-litmus separation holds strictly: both `4D U(1)` at $\beta = 1.01$ ($c_1 = 0.714178 \gg 0.090230$, $S_6$ denominator $-4.202834 < 0$) and `5D SU(2)` at $\beta_W = 2.25$ ($(8 c_1^{\mathrm{Haar}})^2 = 27 > 1$) fail contraction cleanly.

2. **Three Proved Multiscale RG & Operator Obstruction Results (`PROVED` + `KILLED` + `COMPUTED`):**
   - **Branch A (`1`-Step `2x` Interior Conditional-Poincaré) `KILLED` (`PROVED`):** Flat open-cell fiber Hessians match `4D U(1)` up to the `su(2)` half-angle normalization (`0.20943058 * 4 ≈ 0.83772233`), `5D SU(2)` is strictly stiffer than `4D SU(2)` on both flat (`0.21922359 * 4 ≈ 0.87689437 > 0.83772233`) and frustrated (`0.15010369 * 4 ≈ 0.60041476 > 0.11520846 * 4 ≈ 0.46083385`) boundaries, and `2`-scale `4^4` `SU(2)` Monte Carlo exhibits `79.07%`–`94.03%` coarse Polyakov variance leakage at $\beta_W = 3.0, 5.0$.
   - **`4D SU(2)` $L^2$ `B_3` Lift Past `0.5325` `KILLED` (`PROVED`):** Algebraically capped at Haar limit `0.324213 << 0.5325`.
   - **Scale-$L$ Saturation & Three-Part Tomboulis Two-Sided Ratio Obstruction (`PROVED`):** Scalar $D_{L^2} \circ P_{L^2}$ saturation diverges from 1-loop 4D Yang–Mills (`2.92%` at $L=2 \to 27.40\%$ at $L=3 \to 67.77\%$ at $L=16$). Although **unprojected** full-character $2\times$ $D_4 \circ P_4$ flow starting from `4D SU(2)` Wilson relaxes to the Heat-Kernel trajectory and reaches $\le 0.5325$ in finite steps $K = [0, 2, 4, 7, 10, 18, 37, 77]$ across $[0.5, 20.0]$ (`UPSTREAM-ARB256-CERTIFIED`), **any simultaneous two-sided single-cell `2^4 -> 1^4` Tomboulis ratio bridge (`KILLED`)** hits: (A) $\alpha_{\max}^W < 1 = \alpha_{\min}^{\mathrm{RP}}$ above $\beta_{\mathrm{cross}}^{(W)} = 1.5891408458$, (B) exact `2^4 -> 1^4` vortex-ratio sign inversion above $\beta \approx 2.75$ (proved by exact `192 x 192` 1-loop Hessian mode split: periodic `57` zero / `135` quadratic vs toron `48` zero / `144` quadratic, asymptotic $3\ln\beta$ vs $\frac{9}{4}\ln\beta$), and (C) the `2^4 -> 1^4` Ito–Seiler bulk deficit `2^43 / (3^4 * 5^12 * 7^4) = 0.185256 < 1/5` (`+1.686016` nats).

3. **Two Standalone Zero-Mathlib Lean `4.34.1` Cores (`PROVED`, `trustLevel = 0`, `0 Classical.choice`):**
   - `lean/YMC7Certified.lean` (`397` constants, `15/15` targets `[propext, Quot.sound]`, `109` helper pins, `16/16` planted Lean controls refuted).
   - `lean/YMC8Certified.lean` (`187` constants, `12/12` targets [`11` `[propext, Quot.sound]`, `1` `[]`], `55` helper pins, `12/12` planted Lean controls refuted).
   - Together: **`27/27` target theorems**, **`164/164` transitive local helper definitions**, **`584` kernel constants**, and **`28/28` planted Lean false controls refuted individually under `-DwarningAsError=true`**.

4. **Strict Separation of Replayed vs. Upstream Certificates & Strictly `OPEN` Walls:**
   - **`PROVED`:** Analytic derivations in `MANUSCRIPT.md` plus all `27` Lean `4.34.1` theorems (Theorem 11 & Theorem 15 prove all-orders partial-sum bounds $\forall M \in \mathbb{N},\; \alpha_{2B3} S_M(2m_{\mathrm{phys}}) \le 1$ via geometric-tail upper envelope $U_3$, implying $m_{\mathrm{phys}} \le -\frac{1}{2}\ln\alpha_{2B3}$, conditional on Stage A/B/C numerical inputs for Theorem 15).
   - **`COMPUTED` (replayed from scratch in pure Python 3 stdlib by `scripts/verify_bundle.py`, both default and `--exact-stdlib`):** Exact `Fraction` + 60-digit outward integer-scaled interval replay of all Stage D `2B3` algebra (including `U_3` envelope & outward `-ln(alpha)/2`), Stage B quadrature weights & `osc_ub`, Stage C exact 4D domain containment inside $\Omega(x_{\max})$ (`u0 in [0,1]`, `b2_x in [-x_max, 0]`, non-crossing of `t = 1/2` with sign switch on `a2_x`) & pairwise disjointness & volume `x_max^2` & $M \ge 3$ floors & outward $c_1$, star-shaped `0.8321 in 0.8322`, Phase 0 scale-$L$ / Ito–Seiler / axial-tree `2^4`/`2^5` BCH & magnetic shifts / `d=3,4,5` `SU(2)` HK at `beta=10`, Phase 1A open-cell Hessians (`7, 9, 21, 27`), Phase 1B dual litmus & `SU(2)` cap, `4D U(1)` Wilson expansion & `4.6862` classical factor, `4D SU(2)` crossover bracket & bisected $\alpha_{\max}^W(\beta)$ across `[2.25, 20.0]`, and `2^4` `192 x 192` periodic/toron 1-loop Hessians (`~0.33s`), plus `19/19` isolated planted Python negative controls rejected.
   - **`UPSTREAM-ARB256-CERTIFIED` (audited from stored certificates, optionally spot-checked via `--with-arb`, not re-executed end-to-end across all adaptive subdivision leaves in pure stdlib):** Full 256-bit FLINT/Arb branch-and-bound leaf covers in Stage A (`566/594/586` leaves), Stage B (`2,269` active 3D Weyl bins), Stage C (`18,010 + 16,663` `TM4`/Rump Cholesky leaves), and `YM-C8` 1024-bit unprojected trajectories & `SU(3)` Weyl grids.
   - **`RECORDED-MC` (empirical diagnostics only, never used in any `PROVED` bound):** `80k` clean-room Haar-$SU(3)$ variance audit, `10k` shifted-domain audit, 2-scale `4^4` / `4^3 x 2^2` MC, and `2^4` / `2^5` / `4^4` / `(4,4,2,2)` twisted-ratio TI/bridge MC.
   - **Strictly `OPEN`:** Both remaining non-perturbative crossover windows **`(0.8322, ~106)`** (`4D SU(3)`) and **`(0.5325, ~55)`** (`4D SU(2)`), multi-scale operator bridges avoiding the $e^{2\mathrm{osc}}$ Holley–Stroock wall and the $2^4 \to 1^4$ Tomboulis seam, and the **Clay Millennium Prize 4D Continuum Yang–Mills Existence and Mass Gap problem** ($a \to 0$) remain strictly **`OPEN`**.

## Bundle Contents (26 Files, 3 Directories)

- `MANUSCRIPT.md`: Specialist manuscript (`Sections 1–9`), 5-tier claim taxonomy, Formal-to-Informal Bridge covering all `27` Lean targets, explicit non-goals, full tables for `YM-C7` and `YM-C8`, and `25` verified references.
- `EXPLAINER_EVERYONE.md` & `EXPLAINER_KIDS.md`: Plain-English guides preserving all scope and `OPEN`/`KILLED` distinctions.
- `PROVENANCE.md`: Study workspace archive (`external_timestamp_authority: false`), solver/Arb provenance, companion DOI lineage, and Shoulders of Giants attribution (`[1]–[25]`).
- `LICENSE-CC-BY-4.0.txt`, `CITATION.cff`, `MANIFEST.json`, `SHA256SUMS.txt`: CC-BY-4.0 license, software citation metadata, and 1-to-1 cryptographic digests.
- `data/`: `study_predictions_archive.json` plus `7` curated sanitized certificate/diagnostic JSON files (`ym_c7_*` and `ym_c8_*`).
- `lean/`: `YMC7Certified.lean`, `YMC8Certified.lean`, `CheckReplay.lean`, `b3_expr_pins_ymc7.json`, `b3_expr_pins_ymc8.json`, `lean-toolchain`, `YMC7Certified_planted_fail.lean` (`16` controls), and `YMC8Certified_planted_fail.lean` (`12` controls).
- `scripts/verify_bundle.py`: Zero-`assert`, zero-write offline verifier (`Stages 0–6`, pure Python 3 stdlib in default and `--exact-stdlib`, optional `--with-arb`, `--skip-lean`, `--only-lean`, fail-closed `--lean`).

## Offline Verification Commands

From inside the unpacked `gcy-p86-ym-su3-08322-and-obstructions-v1/` directory (`0` bytes written inside the unpacked folder):

```bash
# Pure Python 3 stdlib verification (Stages 0-5; zero third-party packages; skipping Lean):
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-5 (pure Python 3 stdlib) + Stage 6 (Lean 4.34.1 B3+/B4+):
python -B -O -I scripts/verify_bundle.py

# Pure-Python verification (Stages 0-5), skipping Lean:
python -B -O -I scripts/verify_bundle.py --skip-lean

# Optional 256-bit FLINT/Arb + 55-digit mpmath.iv live spot checks + Lean:
python -B -O -I scripts/verify_bundle.py --with-arb

# Lean 4.34.1 B3+/B4+ verification only (strictly fail-closed on --lean and LEAN_BIN):
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
