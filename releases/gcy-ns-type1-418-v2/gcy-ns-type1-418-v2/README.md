# Explicit-Constant Finite-Time Type I Blowup Exclusion for 3D Navier–Stokes Beyond Uniform L^3 Bounds (209/50 = 4.1800) and Sharp 256-Bit Arb Structural Ceilings on Isotropic Quadratic Curl Multipliers

- **Author:** Sonny
- **Bundle:** `gcy-ns-type1-418-v2` (GCY-2 Verification Standard)
- **Version:** 2.0.0 (new version of `gcy-ns-type1-418-v1`, DOI `10.5281/zenodo.24593291`; see `MANUSCRIPT.md` Section 8, Changes in v2)
- **License:** CC-BY-4.0 (`LICENSE-CC-BY-4.0.txt`)

> **Root Cryptographic Integrity Anchor:** The published archive SHA-256 digest is the root cryptographic integrity anchor; internal `SHA256SUMS.txt` and verifier parity checks catch unintentional drift across local files.

## Master Result and Scope Summary

- **Explicit `OPEN` Wall:** Unconditional 3D Navier–Stokes global regularity, arbitrary-constant non-axisymmetric Type I blowup exclusion, and localized large-constant Type I exclusion remain strictly **`OPEN`**.
- **Zero NRS / Tsai / ESS Overlap (`CITED`):** Steady, rotating steady, periodic pulsing, and discretely self-similar Leray profiles in $H^2_\sigma(\mathbb{R}^3) \subset L^3(\mathbb{R}^3)$ — and steady profiles obeying $|U(y)| \le M_1/(1+|y|)$ — are already unconditionally excluded for every $M_1 < \infty$ by Nečas–Růžička–Šverák (1996), Tsai (1998, 1999), and Escauriaza–Seregin–Šverák (2003). Zero non-existence claim is made on those profile classes.
- **Theorem A (`PROVED` — Physical-Space Non-ESS Finite-Time Blowup Exclusion):** Any general (non-axisymmetric, non-self-similar, non-periodic) smooth finite-energy 3D Navier–Stokes solution $u \in C([0, T); H^1_\sigma(\mathbb{R}^3))$ without assuming a uniform-in-$t$ $L^3(\mathbb{R}^3)$ bound obeying $|u(x, t)| \le \frac{209/50}{\sqrt{T-t} + |x - x_0|}$ (`209/50 = 4.1800`) on $\mathbb{R}^3 \times [t_0, T)$ satisfies $\frac{1}{2}(T-t)\frac{d}{dt} E_{\mathrm{mod}}(t) \le -\frac{1}{10000}(D(s) + E(s)) \le -\frac{1}{14000} E_{\mathrm{mod}}(t)$, giving $u \in L^4([t_0, T]; L^6(\mathbb{R}^3))$ (`-3499/3500 > -1`) and smooth extension past $t = T$ via Leray (1934) and Ladyzhenskaya–Prodi–Serrin (no CKN needed). Escapes Escauriaza–Seregin–Šverák (2003) via an explicit smooth solenoidal $\mathcal{S}(\mathbb{R}^3)$ counterexample family whose $L^2$ energy stays uniformly bounded ($\le 62.952029$) while global (`5173.78` at $\varepsilon = 10^{-8}$) and local (`4719.02` on $B_{0.1}(0)$) $L^3$ cubes diverge logarithmically. Trades localization (global-in-space envelope vs. local small-constant weak-$L^3$ criteria) for an explicit $O(1)$ certified constant.
- **Proposition B (`PROVED` — Certified Linear Spectral Calibration; NOT a Leray Non-Existence Threshold):** On $\mathcal{D}(G_{\mathrm{lin}}) := \{U \in H^2_\sigma(\mathbb{R}^3) : y\cdot\nabla U \in L^2(\mathbb{R}^3)\}$, the unweighted linear drift-diffusion operator $G_{\mathrm{lin}}$ satisfies a certified coercive spectral inequality at **`22/5 = 4.4000`**, calibrating the separate linear spectral bracket `4.4000 <= C_max(G_lin) <= 4.487782` (`98.04%` floor of Theorem C.3's wall, gap `< 1.96%`). Proposition B makes no Leray non-existence claim and is not stronger than Theorem A.
- **Theorem C (`PROVED`, Zero-Quadrature 256-Bit Arb Structural Ceilings):** Exact rational partial-fraction witnesses in $C^\infty(\mathbb{R}^3) \cap \mathcal{D}(G_{\mathrm{lin}})$ prove:
  - **C.1 (Nonlinear baseline cap):** Prior single-weight $W_{w,\psi}$ baseline (`413/100 = 4.1300`) is capped at $\le \mathbf{4.162875}$ (strict separation $\ge +0.017125$ below Theorem A).
  - **C.2 (Theorem A tightness cap):** Theorem A's $W_{\mathrm{mod}}$ is capped at $\le \mathbf{4.209634}$ (`99.29%` tightness floor).
  - **C.3 (Linear $G_{\mathrm{lin}}$ all-$\theta$ wall):** Every unweighted ($\eta \equiv 1$) isotropic-operator-norm quadratic multiplier on $G_{\mathrm{lin}}$ across all $\theta \in [0, 1]$ is capped at $\le \mathbf{4.484883}$ (Pareto Branch I+II) and $\le \mathbf{4.487782}$ (all feasible $(a, b)$).
- **Formal-to-Informal Scope (`r : Int` vs. $r \in \mathbb{R}$):** `lean/NSType1Cert418.lean` proves all polynomial positivity and Matrix-SOS theorems over `r : Int` (`0 <= r`) without Mathlib; lifting exact $\mathbb{Z}[r]$ polynomial identities and all-nonnegative polynomials to all real $r \ge 0 \in \mathbb{R}$ is a 1-line paper step (Section 1.3 of `MANUSCRIPT.md`). Every one of the 17 polynomial matrices $M_{\mathrm{int}}(r)$ is rebuilt symbolically from scratch from the 3D PDE parameters $(M, \theta, \eta, w_k, \psi_k, F_k, \ell)$ in pure `fractions.Fraction` arithmetic inside `scripts/verify_bundle.py` and matched bit-for-bit against both JSON and Lean literals.
- **Not Formally Machine-Proved (`COMPUTED` cross-check only):** The Section 3.2 sphere identities and the reduction of the energy identity to the channel matrices are paper derivations, independently re-derived and matched (`COMPUTED`; `MANUSCRIPT.md` Section 6.4, exact rational matches at sampled radii). The `r : Int` to real lift remains a 1-line paper step.
- **v2 Repairs:** Section 3.4 boundary terms now use a uniform-in-$\ell$ argument needing only $H^2_\sigma$ (Lemma A.1); Section 3.2 sign convention for $\mathbf{T}_{\ell,m}$ corrected. No certified constant, certificate or Lean file changes.

## Verification

Unpack into a clean directory and run from inside `gcy-ns-type1-418-v2/` (writes `0` bytes inside the unpacked directory; `0` Python AST `assert` statements):

```bash
# Full offline replay: exact Q[r] symbolic matrix rebuild + 256-bit Arb + Lean 4.34.1
python -O -I scripts/verify_bundle.py

# Pass explicit Lean 4.34.1 binary (fail-closed, exact semver == 4.34.1, automatic PATH & LEAN_SYSROOT)
python -O -I scripts/verify_bundle.py --lean /path/to/lean

# Full symbolic rebuild + 256-bit Arb + parity + 13 planted Python controls (incl. M=4.19 NC-13) without Lean
python -O -I scripts/verify_bundle.py --skip-lean

# Zero third-party Python dependencies (pure Python 3 stdlib exact Q[r] rebuild + 280-bit dyadic intervals)
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Optional (v2): add the independent re-derivation stage (requires numpy + scipy; several minutes)
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean --rederive
```

**Measured Reference Runtimes:** `~11s` for `--skip-lean`, `~13s` for `--exact-stdlib --skip-lean` (zero third-party packages), and `~8.5 min` full replay including standalone Lean 4.34.1 compile, `trustLevel = 0` `B3+` kernel replay, and `5/5` planted Lean refutations.

## Contents (20 Files, 4 Directories)

- `MANUSCRIPT.md` — Complete paper (Sections 1–8, Section 8: Changes in v2) including NRS/Tsai/ESS subsumption proof, non-ESS solenoidal family, complete step-by-step 3D PDE-to-matrix energy identity (Sections 3.4 and 4.2), physical-time differentiation, Prodi–Serrin blowup closure (`-3499/3500 > -1`), Formal-to-Informal Bridge & Non-Goals table (`r : Int` vs. $r \in \mathbb{R}$), Proposition B domain counterexample, Theorem C ceilings, and 24 primary references (including B. Pineau & V. Vicol 2026, `arXiv:2607.09619`).
- `README.md` — Summary and offline verification commands.
- `LICENSE-CC-BY-4.0.txt` — CC-BY-4.0 license text.
- `certs/cert_theorem_A_Wmod.json` — Theorem A exact rational weights, exact Chebyshev radial fluxes, 9-block exact big-integer Matrix-SOS certificate (`209/50 = 4.1800`), honest Prodi–Serrin exponents, and 2,000-interval 256-bit Arb ellipticity bounds.
- `certs/cert_proposition_B_Glin.json` — Proposition B exact Chebyshev radial fluxes and 8-block exact big-integer Matrix-SOS spectral calibration certificate (`22/5 = 4.4000`).
- `certs/cert_theorem_C_witnesses.json` — Exact $\mathbb{Q}[r]$ partial-fraction decompositions and outward-rounded 256-bit Arb bounds for all four Theorem C witnesses.
- `lean/NSType1Cert418.lean` — Standalone zero-Mathlib Lean 4.34.1 formal core (`300` constants, `43/43` target theorems over `r : Int`, `0 Classical.choice`).
- `lean/NSType1Cert418_planted_fail.lean` — 5 planted Lean negative controls refuted by kernel `decide`.
- `lean/CheckReplay.lean` — Zero-Mathlib `trustLevel = 0` kernel-replay and `B3+` canonical `Expr` type + transitive helper value SHA-256 pinning verifier (`43/43` target types, `69/69` helper/matrix definitions).
- `scripts/verify_bundle.py` — Standalone zero-assert offline verifier (exact `fractions.Fraction` symbolic matrix rebuild against JSON + Lean literals + `python-flint` default + `--exact-stdlib` pure-Python option + `B4+` fail-closed exact-semver Lean runner + 13 isolated planted Python negative controls including `NC-13` at `M = 419/100`).
- `scripts/independent_rederivation/` — Optional re-derivation stage (`run_all.py` plus 8 modules: `jets.py`, `fields.py`, `check_a.py`, `check_b.py`, `exact_b.py`, `exact_scale.py`, `negctrl.py`, `check_step2.py`); see `MANUSCRIPT.md` Section 6.4.
- `SHA256SUMS.txt` — Exact SHA-256 digests of all 19 sealed payload files.

## Citation

Sonny, *Explicit-Constant Finite-Time Type I Blowup Exclusion for 3D Navier–Stokes Beyond Uniform L^3 Bounds (209/50 = 4.1800) and Sharp 256-Bit Arb Structural Ceilings on Isotropic Quadratic Curl Multipliers*, `gcy-ns-type1-418-v2`, version 2.0.0, Zenodo, 2026. Version 1: doi:10.5281/zenodo.24593291.
