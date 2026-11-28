# Certified Lower and Upper Bounds and Potential-Theoretic Obstructions for the Essential Minimum of the Zhang-Zagier Height

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p77-zhang-zagier-82a-v1`
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p77-zhang-zagier-82a-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `11R06` (Primary); `11G50`, `31A15`, `65G20`, `03B35` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p77-zhang-zagier-82a-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` and independently checked by `scripts/verify_bundle.py`.

## Scope and Explicit Evidence Boundaries

This deposit targets the essential minimum $C_{82a}$ (also denoted $C_{82}$) of the Zhang-Zagier height $h_Z(\alpha) = h(\alpha) + h(1 - \alpha)$ over $\alpha \in \overline{\mathbb{Q}}$, matching constant `82a` in `teorth/optimizationproblems`. Every mathematical and computational statement carries an explicit evidence tag separating machine-checked Lean statements, outward-rounded 256-bit FLINT/Arb interval computations, unrefereed written analytic arguments, cited prior work, and open walls:

1. **Certified Lower Bound (`PROVED` structural/arithmetic guard core in Lean `4.34.1`; `COMPUTED (256-bit FLINT/Arb)` global bound; `CONDITIONAL` on `PAPER PROOF (UNREFEREED)` + `CITED` [Zha95, Zag93, S80, Smyth 1984, Doc01a]):**
   $$C_{82a} \;\ge\; \frac{999{,}329}{4{,}000{,}000} \;=\; 0.24983225.$$
   - Built from five primitive integer polynomials in $w = z(1-z)$ paired with a degree-$1600$ signed trigonometric reference measure $\nu$ on $\mathbb{T} \cup (1-\mathbb{T})$ (`data/lower_record_K1600.cert`, `data/lower_certificate.json`, exact leading-coefficient budget $B = 5{,}102{,}044{,}669{,}424{,}564 / 10^{16} < 1$).
   - 256-bit FLINT/Arb global circle minimum lower endpoint: `0.24983225070409895... > 0.24983225` across `98,323` gap-free panels covering $[0, \pi]$ (`max_depth_used = 1`) together with an exact analytical large-$|z|$ tail covering $z = \infty$ and all $|z| \ge R = 8$ ($\ge +1.836215$). As an independent numerical sanity check (redundant given the superharmonic minimum principle on $[0, \pi]$ plus the $R = 8$ tail), `35` off-circle 2D complex points inside $|z| \le 8$ also evaluate $\ge +0.261692$. Domain edge cases $z \in \{0, 1\}$ and the finitely many roots of $Q_1 \circ T, \dots, Q_5 \circ T$ (at most `34` algebraic numbers total, where $F(z) = +\infty$), as well as rationals ($d = 1$) of bounded height, are excluded explicitly via the definition of the *essential* minimum $C_{82a}$.
   - Improves over the merged `teorth/optimizationproblems` record of Flammang (2018, `[F18]`, `0.24874`, `CITED`) by `+0.00109225`, over Giraudin (2026, `0.2497815`, `CITED`) and Tomar (2026, `0.24982933`, `CITED`), and over live open PR `#440` (`willk30`, `19518/78125 = 0.2498304*`, `CITED`) by `+0.00000185`, capturing approximately `81%` of the remaining gap between PR `#440` and the continuous $K = \infty$ five-polynomial supremum (`~0.24983269`, `COMPUTED`).

2. **Independent PR-#330-Free Certified Upper Bound (`PROVED` transcribed structural guard core in Lean `4.34.1`; `COMPUTED (256-bit FLINT/Arb)` global bound; `CONDITIONAL` on `PAPER PROOF (UNREFEREED)` + `CITED` [Doc01b]):**
   $$C_{82a} \;\le\; 0.25338275952096373 \;<\; \frac{253{,}383}{1{,}000{,}000} \;=\; 0.253383.$$
   - Built strictly from published `[Pin26]` factors (Doche / Grinsztajn / Épi / Pinho) plus newly generated monic denominators up to degree `112` via unimodular $Q_5$-preconditioned ideal LLL-basis descent (`data/upper_certificate.json`, zero PR `#330` or PR `#280` factors used).
   - Exact denominator degree $D = 99{,}999{,}964$, exact numerator degree $\deg A = 97{,}104{,}926{,}568{,}715 / 1{,}048{,}576 < D$, exact coprimality $\gcd(S_i, R_j) = 1$ for all $19 \times 10 = 190$ pairs (verified in pure Python stdlib AND FLINT), outward-upper Mahler measure `0.25336539956890003...`, and outward-upper integral `1.735995206372047e-5` across `5,229` dyadic panels (`sing_panels = 0`, `max_depth = 16`).
   - **Multiprecision Replay Note:** The degree-100 and degree-112 denominator factors in `data/upper_certificate.json` have integer coefficients up to approximately `2e24`. Independent Mahler-measure replays therefore require exact integer or multiprecision arithmetic (such as FLINT/Arb or exact Graeffe iteration) rather than plain `float64` root finders (`numpy.roots`).
   - Improves over the merged `teorth/optimizationproblems` upper bound of Pinho (2026, `[Pin26]`, `0.2534449`, `CITED`) by `-0.00006214` (target margin `-619/10000000`).
   - **Transparent comparison with open PR `#330`:** Live open PR `#330` (Pinho merging V. Patankar PR `#280`, candidate `0.2519694759*`, `CITED`) remains strictly tighter on the upper side than our independent PR-#330-free certificate (`0.2533827595...`).

3. **Potential-Theoretic Diagnosis on the `1/4 = 0.25` Barrier (`PAPER PROOF (UNREFEREED)` + `COMPUTED`):**
   - **Proposition 4.1 (Conditional 2D Off-Circle Support Reduction):** Conditional on (a) existence of a primal optimal measure $\mu^*$, (b) strong duality with optimal dual reference measure equal to $\mu^*$, (c) complementary slackness $\operatorname{supp}(\mu^*) \subseteq \operatorname{argmin} F^*$, and $L^* > 0$, superharmonicity of $F^*(z)$ outside $\mathbb{T} \cup (1-\mathbb{T})$ implies $\operatorname{supp}(\mu^*) \subseteq \mathbb{T} \cup (1-\mathbb{T})$, so off-circle signed reference measures do not raise that dual value (corroborated numerically with `24` symmetric disjoint off-circle disks: change $\le 4 \times 10^{-9}$).
   - **Theorem 4.2 (Quantitative Asymptotic Univariate Obstruction):** For any compactly supported probability measure $\mu^*$ with $|\mu^*|(B(z, r)) \le C r$ and logarithmic energy $I(\mu^*) \ge 0$, every squarefree primitive $Q \in \mathbb{Z}[w]$ of degree $d \ge 1$ with $Q(1/4) \neq 0$ satisfies $d^{-1} \int \log|Q(T(z))|\,d\mu^*(z) \ge I(\mu^*) - (\log(2d) + 2C)/(2d)$. This is an asymptotic statement with uncomputed $C$ (it does not exclude low-degree factors such as $Q_5$ at degree `8`, integral `-0.08627`). Separately, targeted numerical probes across finite named polynomial pools (Flammang's `20` remaining, `[Pin26]`'s `38`, PR `#330`'s `44`, `53,120` coprime $U \pm W$ products up to degree `18`) plus 80-digit residue-class CVP probes through degree `40` found `0` violating integer polynomials outside $\{Q_1, \dots, Q_5\}$. Positioned alongside Smyth (`1980`, `1984`), Aguirre and Peral (`2008`, with an appendix by J.-P. Serre), A. Smith (`2021`, `arXiv:2111.12660`), and Burgos Gil, Menares, Qu, and Sombra (`[BMQS]`, `2026`, `arXiv:2601.18978`, proving LP strong duality and computability in the growing-basis limit), whether `1/4 = 0.25` can be crossed from below and the exact value of $C_{82a}$ remain strictly `OPEN`.

4. **Standalone Zero-Mathlib Lean `4.34.1` Structural & Arithmetic Guard Core (`PROVED`):**
   - `lean/ZhangZagier82aCertified.lean` compiles with `-DwarningAsError=true` (`0` errors, `0` warnings) and replays via `lean/CheckReplay.lean` at `trustLevel = 0` (`184` kernel constants, `16/16` pinned target theorem types, `119/119` pinned local definitions, `0 Classical.choice`, exact target axioms `5 []`, `5 [propext]`, `6 [Quot.sound, propext]`, `0 sorry`, `0 native_decide`). It verifies exact scaled-complex symmetries, finite certificate structural/budget/bracket checks (on full lower-bound coefficients and hand-transcribed upper-bound `deg`/`mult`/`lc` metadata, cross-checked against `data/` by Python Stage 2), and elementary arithmetic guard lemmas ($r \neq 0 \Rightarrow 1 \le |r|$, $B < D \Rightarrow 0 < 2(D-B)$, rational bookkeeping, plus the standalone auxiliary ring identity `lucas_norm_identity`).
   - All `8/8` planted Lean negative controls in `lean/ZhangZagier82aCertified_planted_fail.lean` are individually refuted by Lean kernel `decide`.

### Strictly `OPEN` Walls

- Crossing the landmark threshold `1/4 = 0.25` from below for $C_{82a}$, and determining whether higher-degree or cumulative small cuts in the `[BMQS]` limit cross `0.25`, remain strictly `OPEN`.
- Determining the exact numerical or closed-form value of $C_{82a}$ remains strictly `OPEN`.
- Improving the upper bound below live open PR `#330` (`0.2519694759*`) remains `OPEN`.
- Mechanizing inside Lean the full 256-bit FLINT/Arb interval arithmetic, the analytic potential-theoretic inequalities (Fuglede non-positivity, superharmonic minimum principle, Doche limit-point convergence), and Proposition 4.1 / Theorem 4.2, as well as independent specialist journal peer review, all remain `OPEN`.

## Bundle Contents (12 Files, 3 Directories)

- `MANUSCRIPT.md`: Complete technical manuscript (Sections 1–7) with Evidence Taxonomy, Root Cryptographic Integrity Anchor, Formal-to-Informal Bridge and Non-Goals, analytic proofs, computational summaries, and 19 references.
- `README.md`: Overview, integrity anchor notice, scope boundaries, and offline verification instructions.
- `LICENSE-CC-BY-4.0.txt`: Creative Commons Attribution 4.0 International license text.
- `SHA256SUMS.txt`: Exact SHA-256 digests of the 11 sealed payload files.
- `data/lower_record_K1600.cert`: Exact C82F1 rational lower-bound certificate ($K = 1600$, 5 polynomials, $D = 10^{16}$, target `999329/4000000 = 0.24983225`).
- `data/lower_certificate.json`: Structured JSON mirror of the exact integer lower-bound certificate.
- `data/upper_certificate.json`: Exact rational PR-#330-free Doche limit-point upper-bound certificate ($D = 99{,}999{,}964$, 10 monic denominators up to degree `112`, 19 coprime numerators, target `253383/1000000 = 0.253383`).
- `data/arb_certification_receipt.json`: Outward-rounded 256-bit FLINT/Arb certification receipt for the bundled lower and upper certificates (plus cited external calibration summary metadata).
- `lean/ZhangZagier82aCertified.lean`: Standalone zero-Mathlib Lean `4.34.1` module (`184` constants, `16` pinned target theorems, `119` pinned local definitions, `0 Classical.choice`).
- `lean/CheckReplay.lean`: `trustLevel = 0` kernel-replay and canonical `(levelParams, Expr)` serializer.
- `lean/ZhangZagier82aCertified_planted_fail.lean`: `8` planted Lean negative controls individually refuted by kernel `decide`.
- `scripts/verify_bundle.py`: Zero-assert offline verifier supporting zero-install pure-Python stdlib mode (`--exact-stdlib`), full 256-bit FLINT/Arb global certification mode, and standalone Lean `4.34.1` B3+/B4+ replay mode (writes `0` bytes inside unpacked directory).

## Offline Verification Commands

From inside the unpacked `gcy-p77-zhang-zagier-82a-v1/` directory (writes `0` bytes inside the unpacked directory):

```bash
# Zero-install pure-Python 3 stdlib replay: manifest, SHA256SUMS, exact integer/rational lower & upper checks,
# exact 190-pair coprimality gcd(S_i, R_j) = 1, Lean-to-data & prose parity, and 10 isolated planted Python controls
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-4 stdlib + Stage 5 full 256-bit FLINT/Arb global lower & upper certification
# (with 2 extra Arb planted numerical controls -> 12/12 planted Python) + Stage 6 standalone Lean 4.34.1 B3+/B4+ replay & 8/8 planted Lean
python -B -O -I scripts/verify_bundle.py

# Full Python + 256-bit FLINT/Arb verification (skipping Lean)
python -B -O -I scripts/verify_bundle.py --skip-lean

# Lean 4.34.1 B3+/B4+ stages only (or pass an explicit Lean binary path; fails closed if invalid)
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
