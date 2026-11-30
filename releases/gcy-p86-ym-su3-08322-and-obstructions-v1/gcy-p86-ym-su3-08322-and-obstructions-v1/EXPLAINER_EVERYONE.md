# Plain-English Guide: Breaking Past the Single-Link Wall in 4D Quantum Gauge Theory — And Finding Where Renormalization Stops

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p86-ym-su3-08322-and-obstructions-v1`
- **Companion Deposits:** `gcy-p54-v2` (`10.5281/zenodo.24570349`), `gcy-p66` (`10.5281/zenodo.24574537`), `gcy-p67` (`10.5281/zenodo.24592592`), `gcy-p67-ym-c21` (`10.5281/zenodo.24633414`), `gcy-p73` (`10.5281/zenodo.24633620`)

---

## What Question Is This About?

In fundamental physics, the **Yang-Mills mass gap** explains why gluons — the force carriers inside protons and neutrons — cannot roam freely as massless waves, even though the underlying theory starts without a mass parameter. Making that phenomenon mathematically rigorous in four-dimensional spacetime ($d = 4$) is one of the seven Clay Millennium Prize Problems and remains strictly **`OPEN`**.

On a finite-spacing 4D hypercubic lattice ($\mathbb{Z}^4$) at strong bare coupling (small inverse coupling $\beta_W$), rigorous proofs can establish a positive mass gap $m_{\mathrm{phys}} > 0$ uniformly across arbitrarily large lattices. Earlier published work (`gcy-p67`) pushed unconditional 4D $SU(3)$ bounds to $\beta_W = 0.7230$, and follow-up single-link analysis encountered a strict algebraic ceiling at **$\beta_W = 0.8320$** — meaning no single-link estimate can go past `0.8320`.

This deposit answers two connected questions:
1. **Can we beat the `0.8320` single-link barrier unconditionally on 4D $SU(3)$?**
2. **And can current one-step renormalization-group shortcuts bridge the rest of the way across the intermediate-coupling crossover into weak coupling?**

---

## What This Deposit Establishes (With Clear Boundaries)

### 1. Breaking Past `0.8320` on 4D `SU(3)` via Multi-Link `2B3` Conditioning (`PROVED`)

Instead of conditioning one gauge link at a time on six frozen neighbor staples, we group links around each 8-link star into a **three-block (`2B3`) sequence**: two 3-link T-junctions plus one antipodal link. Integrating out two arms of each T-junction shrinks the effective staple norm from `6.0` down to roughly `4.584`, while keeping every non-commuting derivative term intact (**zero commutator drop**).

- **Result (`PROVED` in Lean `4.34.1` + audited 256-bit Arb certificates):** Unconditional mass gaps $m_{\mathrm{phys}} > 0$ and unrestricted Langevin spectral gaps $\rho_{\mathrm{unr}} > 0$ hold past `0.8320` at **`0.8321`** (`4.4379x` the Shen-Zhu-Zhu baseline) and **`0.8322`** (**`4.4384x` SZZ**), alongside intermediate `0.8250`.
- **Mandatory Negative Controls Pass:** Any valid 4D non-Abelian mass-gap proof method must fail on massless 4D compact electrodynamics (`4D U(1)` above $\beta \approx 1.01$) and non-asymptotically-free `5D SU(2)` weak coupling. Our method rejects both cleanly (`KILLED` on both controls as intended).

### 2. Why Three Candidate Shortcuts Do Not Close the Full Crossover (`KILLED` / `PROVED`)

Equally important as positive progress is proving clearly when a route hits an actual mathematical wall:

- **One-step interior conditional-Poincaré (`KILLED`):** Fixing the coarse boundary on a single `2x` block forces all three theories (`4D SU(2)`, `4D U(1)`, `5D SU(2)`) to stay gapped locally, with `5D SU(2)` actually stiffer than `4D SU(2)`, while long-range coarse loops leak `79%`–`94%` of variance in weak-coupling 4D Monte Carlo.
- **`4D SU(2)` $L^2$ `B_3` lift past `0.5325` (`KILLED`):** Algebraically capped at `0.324213 << 0.5325`.
- **Standard two-sided `2^4 -> 1^4` Tomboulis ratio bridge (`KILLED`):** Even though **unprojected** full-character $2\times$ blocking tracks the contracting Heat-Kernel manifold into the strong-coupling basin in finite steps, **simultaneous two-sided `2^4 -> 1^4` reflection-positivity ratio inequalities** fail above $\beta \approx 1.5891 / 2.75$ for three proved reasons:
  1. Wilson's 1-step contraction ceiling $\alpha_{\max}^W < 1$ falls below the reflection-positivity floor $\alpha_{\min}^{\mathrm{RP}} = 1$ above `1.589141`;
  2. The exact `2^4` twisted-to-periodic ratio $R(2^4)/R_{\mathrm{MK}}(1^4)$ flips sign above $\beta \approx 2.75$ because the flat `SU(2)` toron saddle has `48` zero modes and `144` quadratic modes versus `57` zero modes, `135` quadratic modes, and `6` quartic Polyakov modes around the periodic vacuum (`3 ln beta` vs `9/4 ln beta`);
  3. The Ito-Seiler `2^4 -> 1^4` bulk normalization factor `2^43 / (3^4 * 5^12 * 7^4) = 0.185256 < 1/5` imposes a `+1.6860` nat deficit per step.

### 3. Honest Predictions Outcome & What Stays `OPEN`

Our local study hypotheses (`data/study_predictions_archive.json`, **`external_timestamp_authority: false`**) recorded both confirmed bounds and **candid limits**: the optimistic upper stretch target `[0.8350, 0.8800]` on `2B3` was **not reached** because the Holley-Stroock remainder factor $e^{2\mathrm{osc}} \approx 1.0343$ caps the local method near `0.8322`, and the candidate Branch A and Tomboulis two-sided bridges were **`KILLED`**.

**Strictly `OPEN`:** Both remaining intermediate-coupling windows — `(0.8322, ~106)` for `4D SU(3)` and `(0.5325, ~55)` for `4D SU(2)` — and the **Clay Millennium continuum 4D Yang-Mills Existence and Mass Gap problem** ($a \to 0$) remain strictly **`OPEN`**.

---

## Check Everything Offline Yourself

Every claim above is backed by `27` kernel-replayed theorems in standalone zero-Mathlib Lean `4.34.1` (`584` constants, `164` pinned helpers, `0 Classical.choice`, `28` planted false Lean theorems individually rejected) plus a zero-`assert`, zero-write pure Python 3 standard-library verifier (`19` planted Python errors rejected). Run from inside the unpacked `gcy-p86-ym-su3-08322-and-obstructions-v1/` folder:

```bash
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
python -B -O -I scripts/verify_bundle.py
```
