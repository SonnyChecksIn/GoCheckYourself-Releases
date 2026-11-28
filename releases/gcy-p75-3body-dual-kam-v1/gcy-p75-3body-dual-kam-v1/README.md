# Dual-Coordinate Validated $C^3$ KAM Certification of Nine Planar Three-Body Periodic Orbits and 768-Bit Closure of the 35-Orbit Catalogue

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p75-3body-dual-kam-v1`
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p75-3body-dual-kam-v1/`
- **Base Deposit Supplemented:** `gcy-3body-orbits-v1` (`DOI: 10.5281/zenodo.24593127`, archive SHA-256 `2a22912a12f38541daf3d56bdfce6cd6c6549768430132ed5274ba30512e0ea2`)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** Primary `70F07`; Secondary `37J40`, `70H08`, `65G20`, `03B35`

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p75-3body-dual-kam-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`10` sealed payload files plus `SHA256SUMS.txt` itself, `11` total files across `3` directories `data/`, `lean/`, `scripts/`) and independently verified by `scripts/verify_bundle.py`.

## Scope and Explicit Evidence Boundaries

This deposit closes the remaining stability and Morse-index gaps of the `35`-orbit planar Newtonian three-body periodic-orbit catalogue (`gcy-3body-orbits-v1`, `DOI: 10.5281/zenodo.24593127`) and certifies the finite $C^3$ KAM hypotheses (ellipticity, order-4 non-resonance, and non-zero Birkhoff twist determinant) across **`9 / 9`** targeted periodic orbits via **two independent coordinate/ODE engines (Hardened Whittaker Arb and Cartesian Jacobi-Darboux Arb) plus an independent-arithmetic (640-bit `mpmath.iv`) replay of Engine 1's downstream normal-form algebra**, backed by a standalone zero-Mathlib Lean `4.34.1` algebraic and rational-interval core:

1. **Full `35 / 35` Catalogue Closure via `#10 butterfly-IV` at 768-Bit and `#15/#16 yin-yang-II` at 512-Bit (`COMPUTED` validated 512/768-bit Arb Levi-Civita enclosures + `PROVED` Lean `4.34.1` algebraic stability criteria and exact dyadic/literal arithmetic checks):**
   - Using exact planar Levi-Civita binary regularization (`r_switch = 0.05`, `148` hybrid segments = `49` LC + `99` Cartesian, `dim = 1179`, `order = 66`) at **768-bit** Arb precision, `#10 butterfly-IV` (`m_3 = 1`, $T \approx 79.4749539$) achieves strict Krawczyk contraction (`theta = 2.123e-58`, `r_box = 4.688e-89`), continuous collision clearance (`r_ij(t) > 2.7757e-5 > 0`, `COMPUTED`), and resolves the near-parabolic gap $1 - c_1$ to **36 exact significant digits**:
     $$1 - c_1 \in [3.76699834457081891136985519134516478105 \times 10^{-23},\; 3.76699834457081891136985519134516478282 \times 10^{-23}]$$
     (width `1.7651e-59 < 2e-59`, separated from `0` by **`2.1342e+36`** interval widths, with $c_2 \approx +0.6883932882477313$), establishing `#10 butterfly-IV` as strictly linearly elliptic (**`stable`**).
   - Sign-branch-exact Levi-Civita broken-geodesic assembly (`N = 501` segments, `dim = 2003`, `max_wirtinger_ratio = 0.819975 < 1`) and band-aware Rump Sylvester congruence (`plus_rump_residual = 6.72e-58 < 1`, `minus_rump_residual = 1.08e-36 < 1`) certify `#10 butterfly-IV`'s regularized Morse index as **`121 = 60 + 61`** (`COMPUTED` in Arb; Lean performs arithmetic consistency checks on the archived literals and proves elementary scalar/arithmetic implication lemmas).
   - Combined with 512-bit Levi-Civita stability closure of `#15/#16 yin-yang-II-3a/3b` (`stable`, $1 - c_1 \approx 2.3011220514824813 \times 10^{-9}$, width `<= 2.86e-27`) and the `34`-orbit base deposit `gcy-3body-orbits-v1`, the full catalogue reaches **`35 / 35` certified periodic boxes** (`33` pairwise distinct periodic orbits = `30` equal-mass + `3` unequal-mass), **`35 / 35` certified linear stabilities** (`16` stable boxes / `15` distinct; `19` unstable boxes / `18` distinct), and **`35 / 35` certified exact Morse indices** (`COMPUTED`; Lean checks arithmetic consistency of the archived ledger counts).
2. **Dual-Coordinate Validated $C^3$ KAM Certification of All `9 / 9` Targeted Orbits (`PROVED` algebraic/rational overlap core; `COMPUTED` validated 256-384-bit Arb ODE/jets & 640-bit `mpmath.iv` downstream replay; `PAPER PROOF (UNREFEREED)` prose bridge; `CONDITIONAL` invariant tori via `CITED` classical KAM):**
   - **Control (`1`):** `figure-eight` (`#1`, $m_3 = 1$, $K = 3$, negative twist strictly inside Kapela–Simó 2017 `[-15.373, -15.372]`, `arXiv:1105.3235v1` Section 5.2 p. 14, verified via strict `qLt` in Lean).
   - **Unequal-Mass Tier 1 (`2 / 2` = 100% of elliptic unequal-mass catalogue orbits):** `masses-1-1-97-80` (`#46`, $m_3 = 97/80$, $K = 8$, negative twist) and `masses-1-1-31-16` (`#45`, $m_3 = 31/16$, $K = 7$, negative twist). The third unequal-mass catalogue orbit, `masses-1-1-3-2` (`#44`, $m_3 = 3/2$), is certified linearly `unstable` and is ineligible for elliptic KAM.
   - **Equal-Mass Non-Eight Tier 2 (`6 / 6` of named targets):** `moth-I` (`#5`, $K = 8$, negative), `moth-II` (`#6`, $K = 14$, negative), `butterfly-III` (`#7`, $K = 12$, **positive** `+96.929619`), `hristov-9` (`#20`, $K = 24$, negative), `hristov-10` (`#22`, $K = 24$, negative), and `bumblebee` (`#4`, $K = 33$, **positive** `+54279.976796`).
   - Every orbit passes **two completely independent coordinate/ODE engines** sharing zero coordinate, ODE, jet, or normal-form code — Engine 1 Hardened Whittaker Arb (`ACCEPT`, `8/8` gates) and Engine 2 Cartesian Jacobi-Darboux Arb (`kam_certified = True`, all `4` diagnostic zero-containment flags `True`) — plus an **independent-arithmetic 640-bit `mpmath.iv` replay** (`check2.py`, `all_hold = True`) of Engine 1's validated section jets and downstream normal-form algebra, yielding **non-empty exact rational triple intersections strictly bounded away from `0`**, `40 / 40` signed order-4 resonance divisors `> 1e-10` (`20` independent conditions up to sign), and `112 / 112` non-structural cubic divisors `> 1e-10` (`8 / 8` structural enclosing `0`).
3. **Exact Algebraic Anti-Wrapping Methodology (`PROVED` in Lean `4.34.1` for abstract monoids and univariate $\mathcal{J}_3^0(R)$; `PAPER PROOF / CITED` for 4D multivariate associativity; `COMPUTED` exact 4D $\mathbb{Q}[x]/(x^4)$ replay on $K = 3, 4, 8$):**
   - Exact midpoint-jet conjugation $\widehat{F}_K \circ_3 \Delta_{K-1} \circ_3 \dots \circ_3 \Delta_0 = P_{K-1} \circ_3 \dots \circ_3 P_0$ eliminates $K$-fold interval wrapping by up to **`2.27e+40x`** (`hristov-10`, $K = 24$) and converts `bumblebee` ($K = 33$) from linearly undecided (`D_stab = +/- 5.49e+10`) to a 10-digit twist certificate, while the cancellation-free cubic normal-form identity $f_3 + \sum_j (\partial_j f_2) Q_j$ removes `200x` interval cancellation wrapping on near-parabolic `butterfly-III`.
4. **Standalone Zero-Mathlib Lean `4.34.1` Core (`PROVED`, `trustLevel = 0`, `0 Classical.choice`):**
   - `lean/ThreeBodyDualKamCertified.lean` compiles under `-DwarningAsError=true` (`0` errors, `0` warnings) and replays via `lean/CheckReplay.lean` at `trustLevel = 0`: `340` kernel constants, **`43`** pinned target theorems (`21 []`, `6 [propext]`, `16 [propext, Quot.sound]`, `0 Classical.choice`, `0 sorry`, `0 native_decide`), **`100`** pinned transitive local helpers (`143` B3+ canonical `Expr` SHA-256 pins verified in Python), and **`10 / 10`** planted false Lean controls in `lean/ThreeBodyDualKamCertified_planted_fail.lean` individually refuted by `decide`.

### Strictly `OPEN` Walls

- Persistence of invariant 2-tori of the reduced (zero angular momentum, fixed energy) 4D Poincaré map near its elliptic fixed point — equivalently invariant 3-tori of the reduced flow near each of the `9 / 9` dual-certified periodic orbits — is explicitly **`CONDITIONAL`** on the classical KAM / Arnold isoenergetic theorem (`CITED`: Kolmogorov 1954, Moser 1962, Arnold 1963, Rüssmann 2001, Féjoz 2004, Kapela–Simó 2007, 2017) and soundness of FLINT/Arb and `mpmath.iv`.
- The prose bridge in `MANUSCRIPT.md` linking the validated Arb/`mpmath.iv` ODE/jet enclosures to the finite $C^3$ KAM hypotheses is labeled **`PAPER PROOF (UNREFEREED)`** and awaits external specialist peer review.
- Quantitative lower bounds on invariant-torus radii and stability neighborhoods, Nekhoroshev stability times, and Arnold diffusion rates remain strictly **`OPEN`**.
- Dual-coordinate validated $C^3$ KAM certification of the remaining **`6`** distinct linearly stable equal-mass catalogue orbits (`butterfly-IV`, `yin-yang-II`, `hristov-5`, `hristov-29`, `hristov-67`, `hristov-87`) remains strictly **`OPEN`**.
- Formalizing continuous ODE Picard–Lindelöf integration, Levi-Civita flow regularity, 4D multivariate jet-ring associativity, and the classical KAM theorem inside Lean remains strictly **`OPEN`**.

## Bundle Contents (`11` Files, `3` Directories)

- `MANUSCRIPT.md`: Complete technical manuscript (Sections 1-6), Evidence Taxonomy, Root Integrity Anchor, Formal-to-Informal Bridge and Non-Goals, all tables, algebraic proofs, and `18` references.
- `README.md`: Overview, integrity anchor notice, scope boundaries, and offline verification commands.
- `LICENSE-CC-BY-4.0.txt`: Creative Commons Attribution 4.0 International license text.
- `SHA256SUMS.txt`: Exact SHA-256 digests of the `10` sealed payload files.
- `data/butterfly4_768bit_cert.json`: Exact 768-bit dyadic Arb stability (`c_1`, `c_2`, `1 - c_1`, with `common_radius_note`) and regularized Morse (`121 = 60 + 61`) certificate for `#10 butterfly-IV` (plus 512-bit comparison diagnostic).
- `data/dual_kam_9_orbits_cert.json`: Complete dual-coordinate validated $C^3$ KAM certificates for all `9 / 9` orbits (Whittaker Arb exact dyadic balls, `check2.py` 640-bit `mpmath.iv` downstream replay intervals, Cartesian Jacobi-Darboux Arb exact dyadic balls, exact rational triple intersections, non-resonance margins, and anti-wrapping conjugation benchmarks).
- `data/catalogue_35_orbits_closure_summary.json`: Complete `35`-box (`33` distinct orbits) closure ledger integrating `gcy-3body-orbits-v1`, 512-bit `#15/#16 yin-yang-II`, 768-bit `#10 butterfly-IV`, and `9 / 9` dual-coordinate KAM status.
- `lean/ThreeBodyDualKamCertified.lean`: Standalone zero-Mathlib Lean `4.34.1` core (`340` constants, `43` pinned theorems, `100` pinned transitive local helpers, `0 Classical.choice`).
- `lean/CheckReplay.lean`: Anti-spoofing `trustLevel = 0` kernel replay and canonical `Expr` serializer (`B3+`).
- `lean/ThreeBodyDualKamCertified_planted_fail.lean`: `10` planted false Lean negative controls (all `10 / 10` refuted by kernel `decide`).
- `scripts/verify_bundle.py`: Zero-assert, zero-dependency pure-Python 3 standard library + Lean `4.34.1` offline verifier (Stages 0-7; writes `0` bytes inside unpacked directory).

## Offline Verification Commands

From inside the unpacked `gcy-p75-3body-dual-kam-v1/` directory (zero third-party Python packages required; zero bytes written inside the unpacked directory):

```bash
# Pure-Python stdlib exact rational certificate + 4D Q[x]/(x^4) conjugation replay + 12 planted Python controls (fast, skips Lean)
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete verification including standalone Lean 4.34.1 compile, trustLevel=0 replay, 143 B3+ pins, and 10 planted Lean controls
python -O -I scripts/verify_bundle.py

# Lean 4.34.1 stages only (or pass an explicit Lean binary path; fails closed if invalid)
python -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
