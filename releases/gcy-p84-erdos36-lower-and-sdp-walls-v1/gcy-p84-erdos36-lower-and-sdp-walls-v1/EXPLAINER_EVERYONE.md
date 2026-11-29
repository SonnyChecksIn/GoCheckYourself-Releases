# Plain-English Guide: Raising the Erdős #36 Lower Bound and Analyzing Why Standard SDP Shortcuts Hit Three Exact Walls

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Deposit ID:** `gcy-p84-erdos36-lower-and-sdp-walls-v1`
- **Predecessor:** `gcy-p41-erdos36-v2` (`10.5281/zenodo.24592093`, Concept DOI `10.5281/zenodo.24565494`)

---

## What Problem Is This About?

In `1955`, Paul Erdős posed the **Minimum Overlap Problem**: split the integers $\{1, \dots, 2n\}$ into two equal sets $A$ and $B$ of size $n$ and try to minimize $\max_k |\{a \in A : a + k \in B\}|/n$. By a theorem of Swinnerton-Dyer recorded in Haugland (`1996`) and refined by White (`2022`), the asymptotic limit $c^*$ equals the continuous minimax overlap of $f : [-1, 1] \to [0, 1]$ ($\int_{-1}^1 f = 1$) and $g(x) := 1 - f(x)$ on $[-1, 1]$ (with both $f$ and $g$ extended by zero outside $[-1, 1]$):
$$c^* = \inf_{f : [-1, 1] \to [0, 1],\; \int_{-1}^1 f = 1} \sup_{t \in [-2, 2]} \int_{-1}^1 f(x)\,g(x + t)\,dx.$$

Between classical lower bounds (Moser `1959` at `0.356393`, White `2022` at `0.379005`, Kim–Pilanci `2026` at `0.37912`) and computational upper-bound constructions (Haugland `2016` at `0.380926` down to recent constructions near `0.38085563543`), the gap shrank to **`~0.000224`**, yet standard convex relaxations stalled below `0.3806435`.

This deposit contributes on both fronts:
1. It raises the unconditional continuum lower bound to **`c* >= 0.38063177492070689062`** (`+0.0016268` over White `2022`, `+8.37e-6` over `gcy-p41-erdos36-v2`, `+2.5445e-6` over J. P. Samar's open `PR #443` `0.380629230443`, and strictly above the computed discrete Clarabel `EvenDisc(256)` primal UB diagnostic `0.3806309530`).
2. It characterizes **three concrete SDP obstruction mechanisms** explaining why linear-epigraph, odd-partitioned, and low-mode frequency-truncated degree-4 SDP hierarchies stall below `0.3806434808813632`.

---

## Key Results in Plain Language

### 1. New Continuum Lower-Bound Record: `c* >= 0.38063177492070689062` (`PROVED` Matrix/Cover + `PAPER PROOF (UNREFEREED)`)

Partitioning the signed degree-1 odd Legendre moment $h_1(f) \in [0, 1]$ into `17` gap-free intervals and tightening the limiting origin leaf (`h_1 in [0, 0.0015]`, `n = 240`) with interior, wrapped-boundary $(z_0 \pm z_n)$ cut-polytope triangles, and boundary-$u$ RLT cuts pushes the certified global floor to **`0.38063177492070689062`**. Every leaf matrix is certified positive definite with **zero diagonal shift** (`diag_shift = 0`) using exact zero-float integer Cholesky–Gershgorin arithmetic (`Leaf 0 rel_margin >= 0.9999991`, global minimum per-leaf **`rel_margin >= 0.9988658`** across all `17` leaves at `Leaf 2`). Discrete Clarabel SDP diagnostics up to `n = 256` (`COMPUTED`, `AlmostSolved`, non-monotone `n`-ladder) sit at `0.3806309530`, strictly below our floor, while whether `EvenDisc(256)` yields a rigorous continuum Level-1 Shor bound stays **`OPEN`**.

### 2. Three SDP Obstruction Results (`PROVED` + `COMPUTED` + `HEURISTIC`)

- **Wall 1 — Purely-Even Linear-Epigraph Ceiling (`< 0.3806434808813632`, `PROVED`):** An explicit `91`-atom purely-even (`z_odd === 0`) rational mixture on `n = 192` bins has average overlap supremum strictly below **`0.3806434808813632`**, blocking **`94.70%`** of `[E36-JF2B, E36-EXACT]` (`94.77%` of `[L_cert, DG-1(18,816)]`) against **every** linear-epigraph SDP. Matching 3D/4D champion even moments still caps mixtures below `0.38078584` (`31.16%`) and `0.38078166` (`33.02%`), while the mixture's discrete/same-offset **Self-Weighted $L^2/L^1$ Rayleigh** ratio $\mathbb{E}_\nu[M^2]/\mathbb{E}_\nu[M]$ surges above `0.4010` (`0.4104` in 4D) — a mixture atom-dispersion diagnostic rather than an achieved continuum `SD-2` lower-bound crossing (valid continuum quadratic lifting requires independent two-replica offsets).
- **Wall 2 — Odd-Partitioning Collapse (`n = 20`, `PROVED` Lemma + `COMPUTED` Scans):** Branching on `5` odd functionals beats the discrete even ceiling $D^*$ at `n = 12` (`5 / 5` scans) and partly at `n = 16` (`2 / 5` scans), then fails across **`0 / 5`** tested functionals by `n = 20` (`COMPUTED`). Lean `theorem7` proves the conditional Origin-Leaf lemma: whenever a purely-even mixture zeroes every odd functional, the origin-leaf linear bound collapses below the mixture supremum.
- **Wall 3 — Shift-Mollified Fourier Degree-4 Frequency-Escape (`PROVED` Identity + `COMPUTED` Instance + `HEURISTIC` Fit):** Splitting $\widetilde{M}_f(t) = M_{\mathrm{low}}(t) - \mathrm{tail}(t)$ permits an algebraic affine choice $\mathrm{tail}_{\mathrm{esc}}(a, t) = \mathbb{E}[\mathrm{tail}(t)] + (M_{\mathrm{low}}(a, t) - \mathbb{E}[M_{\mathrm{low}}(t)])$ that forces `Var === 0` (`PROVED`); a concrete `91`-atom (`K = 12, M_moll = 128, delta = 0.32`) witness stays strictly below `0.3806434807923163` (`COMPUTED`). Meanwhile, the worst-case a-priori truncation-plus-smoothing error bound at $M \le 32, \delta = 0.50$ exceeds `4.523e-4` (`> 2x` global gap, `PROVED`), and fixed-grid Poincaré `F4` (`105/105` checks `COMPUTED`) scales heuristically as `n >= 997` (`HEURISTIC`).

### 3. Zero-Float Cubic-Bernstein & Step Upper Witnesses (`PROVED` + `COMPUTED`)

On the upper-bound side, `data/cert_upper_dg1_18816_D1e20.json` verifies an exact **discontinuous piecewise-linear** `DG-1(18,816)` witness **`<= 0.380855635430006903288049384773`** using 6-prime exact NTT + CRT and **integer cubic Bernstein polynomials requiring `0 / 37,632` dyadic splits** (`3,402 / 18,815` continuous joins), alongside `Step(75,264)` **`<= 0.380855635430006887066760609530`**. External open `PR #429 N = 75,264` sits slightly lower at `0.3808556354299993` (`-7.6e-15`), which we report explicitly alongside all prior bounds.

---

## What Remains Strictly `OPEN`

- Deciding continuum Level-1 Shor feasibility of `EvenDisc(256)` and crossing **`0.3806434808813632`** unconditionally on the continuum lower bound (conjectured/`HEURISTIC` to require full-dimensional degree-4 moment matrices `dim >= 529..1176` or non-SDP duality).
- Surpassing open `PR #429 N = 75,264` (`< 0.3808556354299993`) and determining the exact constant $c^*$.
- Lean mechanization of continuous $L^1$/Bessel/Fourier integrals and external specialist peer review.

---

## How Anyone Can Check Everything Offline

Run from inside the unpacked `gcy-p84-erdos36-lower-and-sdp-walls-v1/` folder (pure Python 3 standard library only, zero writes inside the folder):

```bash
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
```

With Lean `4.34.1` installed, run complete verification including `trustLevel = 0` kernel replay (`73` SHA-256 kernel pins and `15 / 15` planted Lean refutations):

```bash
python -B -O -I scripts/verify_bundle.py
```
