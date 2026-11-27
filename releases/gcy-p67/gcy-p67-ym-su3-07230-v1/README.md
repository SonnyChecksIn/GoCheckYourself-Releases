# Unconditional Strong-Coupling Correlation-Decay and Unrestricted $L^2$ Langevin Spectral-Gap Bounds for Four-Dimensional Lattice Yang–Mills Theory ($SU(3)$ to $\beta_W = 0.7230$, $SU(2)$ to $\beta_W = 0.5325$), Exact Rooted Minimum-Edge-Degree-2 Plaquette-Complex Counts $c(15)$–$c(20)$ with Fernández–Procacci Cluster Bounds, and Finite-Volume $(2 \times 2) \times \infty$ $SU(2)$ Transfer-Matrix Gaps

- **Author:** Sonny
- **Archive ID & Version:** `gcy-p67-ym-su3-07230-v1` (Version `1.0.0`, `2026-11-27`, `GCY-2` Standard)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)
- **Published Baseline Extended:** `gcy-p66-ym-su3-06800-strong-end-v1` (`10.5281/zenodo.24574537`)

## Evidence Boundary Summary

- **`PROVED` (paper) + Lean-checked integer/algebraic core (`30/30` quantified targets over `Int`/`Nat`/`List` at `trustLevel = 0`, `362` constants, `0 Classical.choice`, `9/9` planted Lean controls refuted):** Complete closure in `MANUSCRIPT.md` §§2–5 of every analytical block-to-global bridge left conditional in `gcy-p66` §2.4 (overlapping-block Glauber–Poisson `(H2)` decay with explicit $e^{\eta\,\mathrm{diam}(B)}$ prefactor uniformly for all even $L > 2\operatorname{diam}(B_\alpha)$ and in the infinite-volume limit, `SC_Lip` lift, $2^k$-Cauchy–Schwarz transfer, M-matrix weighted-Glauber block Poincaré, Two-Scale Variance with explicit $\Lambda_{AB}^{SU(3)} = 2\sqrt{3}\beta_W$ and $\Lambda_{AB}^{SU(2)} = 4\sqrt{3}\beta_W$), self-contained modulo the five unconditional elementary lemmas of `gcy-p66` (`10.5281/zenodo.24574537` — $U_*$ decimation, $SU(2)$ constants $c_W, c_{\mathrm{rel}}$ & Barta $C_\sharp \le 1/4$, `SC_Lip` polymer setup, $\times 3$ rooting factor, and Fernández–Procacci right-hand side $W_0 - 1$), all outside `gcy-p66`'s conditional §2.4 and concisely re-derived in §§2–4. Without Mathlib, Lean formally checks the `30` abstract integer counting, linear-algebraic, and algebraic core identities (all `30` stated over `Int`/`Nat`/`List` with real/analytic inequalities in the hypotheses, matching `MANUSCRIPT.md` §6.1 verbatim), while §§2–5 carry the Haar-measure, Riemannian, and Bakry–Émery manifold analysis and the concrete $B_2$ orbit decomposition and Rust DFS (`c(6)..c(20)`) are strictly `COMPUTED`. Because Osterwalder–Seiler (1978) already establishes a qualitative strong-coupling mass gap, our contribution is strictly quantitative. **Zero** main results carry `CONDITIONAL` status.
- **`COMPUTED` (256-bit FLINT Arb / exact `fmpq_mat` / zero-RAM Rust DFS / 16-digit finite-$m$-sum / clean-room Haar Monte Carlo):**
  - 4D $SU(3)$ unconditional strong-coupling bounds (under $\beta_W = N^2 \beta_{\mathrm{SZZ}}$, 4D SZZ threshold $9/48 = 3/16$): exact $6 \times 6$ `S-P_1 @ 0.6720` (all even $L \ge 6$ and $L \to \infty$, $\Gamma_0 \le 0.999518$, $\rho_{\mathrm{unr}} \ge 1.520 \times 10^{-6}$), isotropic `S-P_{150} @ 0.7110` (all even $L \ge 306$ and $L \to \infty$, $\Gamma_0 \le 0.988938$, $\rho_{\mathrm{unr}} \ge 2.677 \times 10^{-6}$), weighted-PF `SC_Lip(1/1000, 1/1000, \log 4)` at **`0.7200`** ($L \ge 306$ and $L \to \infty$, $\Gamma_\eta(w) \le 0.993708$, $\rho_{\mathrm{unr}} \ge 1.815 \times 10^{-6}$), and headline pure `(H2)` (for all even $L \ge 306$ and $L \to \infty$, with $m_{\mathrm{phys}} \ge \eta$ for any $\eta < -\ln\Gamma_{\mathrm{PF}}/R_B \approx 3.79 \times 10^{-5}$) + full unrestricted $L^2$ Langevin gap at **`0.7230`** (`(9/48) x 3.8560`, `S-P_{150}` $\Gamma_{\mathrm{PF}} \le 0.994211$, $s_{\max}^{\mathrm{full}} \le 5.2727$, $\rho_{\mathrm{GI}} \ge 7.495 \times 10^{-7}$, $\rho_{\mathrm{unr}} \ge 2.684 \times 10^{-7}$; `0.7240` FAIL `1.002203`).
  - 4D $SU(2)$ unconditional strong-coupling bounds (4D SZZ threshold $4/48 = 1/12$, all even $L \ge 308$ and $L \to \infty$): weighted-PF `SC_Lip` at **`0.5305`** (`SE-P_{150}` $\Gamma_\eta(w) \le 0.989455$, $\rho_{\mathrm{unr}} \ge 1.388 \times 10^{-5}$) and headline pure `(H2)` ($m_{\mathrm{phys}} \ge \eta$ for any $\eta < -\ln\Gamma_{\mathrm{PF}}/R_B \approx 3.19 \times 10^{-5}$) + full unrestricted $L^2$ Langevin gap at **`0.5325`** (`(4/48) x 6.3900`, `SE-P_{150}` $\Gamma_{\mathrm{PF}} \le 0.995158$, $s_{\max}^{\mathrm{full}} \le 16.9795$, $\rho_{\mathrm{GI}} \ge 1.714 \times 10^{-4}$, $\rho_{\mathrm{unr}} \ge 2.337 \times 10^{-6}$ via M-matrix certification replacing the degenerate Holley–Stroock fallback; `0.5330` FAIL `1.000559`).
  - 4D rooted connected minimum-edge-degree-2 plaquette-complex exact counts (no degree-1 boundary edges; valid Haar-orthogonality superset for $U(1), SU(2), SU(3), SU(4)$, with odd areas arising via degree-3 junctions unlike mod-2 closed surfaces; `c(11) = 66` is two 3-cubes sharing one face with the shared face retained): **`c(15) = 2,520`**, **`c(16) = 12,552`**, **`c(17) = 12,580`**, **`c(18) = 63,216`**, **`c(19) = 88,426`**, **`c(20) = 456,960`** (`< 60 MB` RAM in `src/dfs_c20.rs`, concrete $B_2$ orbit decomposition and Rust DFS cross-checked across all three pivot orders `min`, `sym-b2`, `mrv`). Certified `c(20)` cluster thresholds ($\beta_W$): `KP` passes at $\beta_{\mathrm{KP}}$ (**`U(1) 0.1716`**, **`SU(2) 0.2475`**, **`SU(3) 0.4829`**, **`SU(4) 0.7288`**) via explicit rational witnesses and fails at the certified `FP` witness at $\beta_{\mathrm{FP}}$ (**`U(1) 0.1717`**, **`SU(2) 0.2477`**, **`SU(3) 0.4833`**, **`SU(4) 0.7292`**), showing our certified `FP` threshold exceeds our best-found `KP` threshold across all four gauge groups.
  - Finite-volume $(2 \times 2) \times \infty$ $SU(2)$ 16-subsector transfer-matrix gaps across $\beta \in \{1/2, 1, 3/2, 2\}$: exact $m_{10} = m_{01}$ (zero $L=1$ toron collapse), $0^{++}/U(1) \ge 5.61\times \text{ to } 6.18\times$ ($\beta \le 3/2$) and $\ge 2.57\times$ ($\beta = 2$), global all-16 gap $\ge 0.4195$ at $\beta = 2$.
- **`CITED`:** `28` primary-source references in `MANUSCRIPT.md` §7.2 (including Drouffe–Zuber, Münster–Weisz, and Münster).
- **`OPEN`:** Intermediate-coupling crossover ($\beta_W > 0.7230$ for 4D $SU(3)$, $\beta_W > 0.5325$ for 4D $SU(2)$), thermodynamic-limit transfer matrices ($L_s \to \infty$), and the four-dimensional continuum Yang–Mills existence and mass-gap problem.

## One-Command Offline Verification

Requires Python 3 (`python-flint`, `numpy`, `scipy`) and standalone zero-Mathlib Lean `4.34.1` (plus `rustc` only when running `--run-rust-c20`). All checks write **zero files** into the unpacked folder and execute identically under `python -I` and `python -O -I` (`0` Python `assert` statements). From inside the unpacked `gcy-p67-ym-su3-07230-v1/` folder:

### Default Offline Certificate Replay (`~290 s` / `~4.8 min`)

```bash
python -O -I scripts/verify_bundle.py
```

Verifies exact `13`-file manifest (zero extra files or stray directories) and `SHA256SUMS.txt`, title/prose/table outward-rounded parity (`MANUSCRIPT.md <-> data/*.json <-> live Arb`), live 256-bit Arb PF/M-matrix/`SC_Lip` replays for all $SU(3)$ and $SU(2)$ milestones (plus `TM4` corner cross-check and live `SU(2)` coupling replay), live exhaustive 4D DFS $c(6)\text{--}c(12)$ + live `c(18)` class `576` topological audit + all `12` live 256-bit Arb `KP@beta_kp` PASS and `FP@beta_fp` PASS / `KP@FP_wit` FAIL certificates (`c(18..20)`), live `10/10` 16-digit `8-6j == finite-m-sum` + `T_x, T_y, R_{xy}` symmetries + live 16-subsector $(2 \times 2) \times \infty$ Arb Sylvester $LDL^T$ at $\beta = 1/2$, live clean-room Haar MC cross-check, **`16/16` isolated `python -B -O -I` planted Python controls**, AND pinned Lean `4.34.1` compilation (`-DwarningAsError=true`, exact semantic version regex parsing + canonical binary path and SHA-256 printout), `trustLevel = 0` kernel replay (`30/30` targets, `362` constants, `0 Classical.choice` across all `362` local declarations, **exact axiom-set matching**, **pinned canonical kernel `Expr` SHA-256 digests on all `30/30` theorem statements AND all `62/62` local helper definitions/values**), and `9/9` planted Lean controls. Measured wall-clock time on the reference workstation: `~290 s` (`~4.8 min`) full default (`~285–290 s` with `--skip-lean`; `~27–30 s` with `--only-lean`).

**Integrity Note:** The **published archive SHA-256** is the root cryptographic integrity anchor (since anyone editing a local copy could also edit `scripts/verify_bundle.py`); the internal `SHA256SUMS.txt`, table parity, and pinned Lean statement-type & helper-definition checks guard against accidental bundle drift and counterfeit weakening.

### Optional Upstream Box-Generation & Compiled Rust `c(20)` Replay (`~30 min`)

```bash
python -O -I scripts/verify_bundle.py --recompute-boxes --run-rust-c20
```

Additional flags:
- `--only-lean` — runs Gate 0 integrity + pinned Lean `4.34.1` compile, `trustLevel = 0` replay (`30/30` pinned statements + `62/62` pinned local helpers), and `9/9` planted Lean controls (`~27–30 s`).
- `--skip-lean` — runs all Python/Arb/DFS/parity/`16/16`-planted checks without invoking Lean `4.34.1` (`~285–290 s`).
- `--recompute-boxes` — additionally re-derives from scratch the raw parallel 4D `TM4` box subdivisions (`SU(3)` `0.6720`, `0.7110`, `0.7200`, `0.7230`, `0.7240`), all raw fine-grid `SU(2)` couplings, and all `4` $(2 \times 2) \times \infty$ couplings $\beta \in \{1/2, 1, 3/2, 2\}$.
- `--run-rust-c20` — compiles `src/dfs_c20.rs` via `rustc -O` inside a temporary OS directory and replays live 3-way `c(6..17)` (`mrv == min == sym-b2`) plus live `sym-b2` `c(18) = 63,216`, `c(19) = 88,426`, and `c(20) = 456,960` (`< 60 MB` RAM, `~25 s` on 12 threads).
- `--mc-samples N` — sets the number of clean-room Haar-$SU(3)$ and Haar-$S^3$ Monte Carlo samples per benchmark (default `200000`; pass `--mc-samples 2500000` to match the 2.5M-sample baseline).
- `--lean /path/to/lean` (or `LEAN_BIN`) — specifies the Lean `4.34.1` binary explicitly (both fail closed if nonexistent or if the parsed semantic version token is not exactly `4.34.1`, print canonical binary path and SHA-256, and prepend the binary's parent directory to subprocess `PATH` so `Lean.findSysroot` works even when `lean` is not on `PATH`).

### Independent Rust Reproduction of `c(6)..c(20)`

```bash
rustc -O src/dfs_c20.rs -o /tmp/dfs_c20
/tmp/dfs_c20 --mode sym-b2 --max-np 20
/tmp/dfs_c20 --mode mrv --max-np 20 --detail 20
```

## Bundle Contents (`13` Files)

- `MANUSCRIPT.md` — Complete mathematical manuscript (`Theorems 1–5`, Claim Taxonomy, Four-Stage Progression Table, 30-Theorem Formal-to-Informal Bridge & Non-Goals Table, strictly outward-rounded tables, and `28` primary-source references; self-contained modulo the five unconditional elementary lemmas of `gcy-p66`, concisely re-derived in §§2–4).
- `README.md` — This overview and offline verification guide.
- `LICENSE-CC-BY-4.0.txt` — Creative Commons Attribution 4.0 International license text.
- `data/su3_weighted_pf_cert.json` — Certified 4D $SU(3)$ rational single-link bounds, 48-element rational Perron–Frobenius weights, and contraction/gap values (`0.6720`–`0.7240`).
- `data/su2_weighted_pf_cert.json` — Certified 4D $SU(2)$ rational couplings, 48-element rational Perron–Frobenius weights, and full-block M-matrix values (`0.5085`–`0.5330`).
- `data/cluster_c18_c20_cert.json` — Exact MRV topological class breakdowns for `c(18)` (`22` classes), `c(19)` (`23` classes), and `c(20)` (`54` classes), concrete 18-plaquette representative of self-pinched `c(18)` class `576`, and 256-bit Arb rational `KP` (`wit_kp` at $\beta_{\mathrm{KP}}$) and `FP` (`wit_fp` at $\beta_{\mathrm{FP}}$) witnesses.
- `data/transfer_2x2_cert.json` — Complete 16-subsector $(2 \times 2) \times \infty$ $SU(2)$ transfer-matrix eigenvalue and mass-gap brackets across $\beta \in \{1/2, 1, 3/2, 2\}$.
- `lean/YMWaveKCertified.lean` — Standalone zero-Mathlib Lean `4.34.1` module (`362` constants, `30/30` all-quantified abstract `Int`/`Nat`/`List` core theorems at `trustLevel = 0`, `0 Classical.choice`, `0` warnings).
- `lean/YMWaveKCertified_planted_fail.lean` — Nine planted false Lean propositions importing `YMWaveKCertified` (`9/9` genuinely refuted by kernel `decide`).
- `lean/CheckReplay.lean` — Zero-Mathlib `trustLevel = 0` kernel-replay verifier.
- `src/dfs_c20.rs` — Zero-RAM (`< 60 MB`) multi-threaded Rust 4D rooted minimum-edge-degree-2 plaquette-complex DFS (`mrv`, `min`, and order-8 $B_2$ `sym-b2` modes through $n_P = 20$).
- `scripts/verify_bundle.py` — Hardened zero-`assert`, zero-write standalone offline verifier (`16/16` planted Python controls + pinned Lean `4.34.1` + live 256-bit Arb + parity checks).
- `SHA256SUMS.txt` — Exact SHA-256 digests of the `12` sealed payload files above.
