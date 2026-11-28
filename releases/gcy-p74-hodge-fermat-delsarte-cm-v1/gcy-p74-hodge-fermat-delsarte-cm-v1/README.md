# Exact Unimodular Reductions, Parametric Obstructions, Delsarte Domination, and Abelian CM Degeneracy for the Hodge Conjecture on Fermat and Related Varieties

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p74-hodge-fermat-delsarte-cm-v1`
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p74-hodge-fermat-delsarte-cm-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `14C30` (Primary); `14J70`, `14K22`, `11G15`, `03B35` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p74-hodge-fermat-delsarte-cm-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` and independently checked by `scripts/verify_bundle.py`.

## Scope and Explicit Evidence Boundaries

This deposit provides exact pure-Python standard-library certificates and four standalone zero-Mathlib Lean `4.34.1` proof modules covering:

1. **Machine-Checked Unimodular Fermat Re-Derivations (`PROVED` algebraic certificates; `PAPER PROOF (UNREFEREED)` isomorphism corollary; `CONDITIONAL` geometric Hodge Conjecture on cited base theorems):**
   - Lean-proved all-$m \ge 3$ $t = 1$ row parity identities (`shioda_t1_parity_identity`, `shioda_even/odd_*`, `shioda_half_annihilates`) together with the short `PAPER PROOF (UNREFEREED)` corollary yielding $\mathfrak{B}_m^{\mathrm{even}} / \mathfrak{D}_m \cong \ker_{\mathbb{Z}}(M_m^{\mathrm{half}})$ (zero $m/2$ parity obstruction, cross-checked against the ambient $(m-1)$-coordinate quotient on `31` degrees up to $m = 84$).
   - Under the full prior-art classifier from Shioda (1979), Ran (1980/1981), Aoki (1983, 1987), and Miranda-Movasati-Rufino-Villaflor (`arXiv:2609.27301`, Section 4 & Cor. 4.2), `56 / 86` degrees in `[65, 150]` are covered by prior art and **`30 / 86`** remain genuinely `OPEN`.
   - All `17` composite degrees in `[65, 150]` certified over $\mathbb{Z}$ here (`Z_idx = 1`, plus the `m = 35 -> 70` calibration lift) are **explicit, independently machine-checked zero-Mathlib Lean `4.34.1` re-derivations**, establishing the sharper structural split:
     - **`7` Pure Lefschetz `(1,1)` re-derivations (`maxLen = 4`, zero reliance on Su-Jeong Kang 2016):** `66, 72, 78, 84, 96, 108, 144` (conditional solely on Lefschetz 1924, Shioda 1979, and Aoki 1983).
     - **`10` Kang (2016) fourfold re-derivations (`maxLen = 6`):** `70, 75, 80, 90, 100, 110, 114, 120, 135, 150` (conditional on Shioda 1979, Aoki 1983, and Su-Jeong Kang 2016).
2. **All-Primes Parametric Obstructions (`PROVED` arithmetic cores + `PAPER PROOF (UNREFEREED)` + `COMPUTED`):**
   - Lean-proved all-odd-$p$ $\chi_4$/$\chi_3$ distribution annihilation & evaluation, mod-$4$ length-$6$ parity wall, factor-of-2 cancellation lemmas, 6-tuple odd-$p$ impossibility lemmas, and $k = 3, 4$ / `dyadic3` / proper-divisor pullback laws, paired with the `PAPER PROOF (UNREFEREED)` kernel-to-pair-orbit/Stickelberger step and shorter-tuple padding (`48 / 48` exact sharpness computed across all `24` primes $5 \le p \le 101$).
3. **Smooth Non-Fermat Delsarte and Klein Hypersurfaces (`PROVED` smoothness & domination + `CONDITIONAL` via Shioda 1986):**
   - End-to-end Kreuzer-Skarke Thom-Sebastiani smoothness ($d \ge 3$, distinct roots, non-self in-degree $\le 1$) and Shioda (1986) monomial domination certificates (`A * B = m * I + r * 11^T`) for **`10 / 16`** irreducible smooth ordinary projective $\mathbb{P}^{n+1}$ Delsarte/Klein families with $m_{\min} \in [65, 150]$ (`72, 80 [x3], 90, 96, 108, 110, 120, 150`, all machine-checked re-derivations of prior-art-covered degrees, with `72, 96, 108` relying only on Lefschetz `(1,1)` + Shioda 1979/1986), plus `2` additional prior-art blocks (`99, 126`), **`4 / 16` genuinely `OPEN` blocks (`65, 129, 132, 143`)**, certified Klein-65 domination, and weighted Delsarte fourfolds at `{44, 51, 52}`.
4. **Obstruction Wall and Codimension-2 Reduction for `{44, 51, 52}` (`PROVED` + `COMPUTED` + `KILLED` + `OPEN`):**
   - Complete `k = 1..6` lift wall (`18 / 18` base and lift levels keep `uncov_Q = 1` with `0` breaking length-$\le 6$ tuples; `k = 4` HNF-basis dual certificates at `M = 176` and `M = 208` verified in Lean).
   - Exhaustive length-8 audit on $X_{44}^6$ and $X_{52}^6$ isolating all `6` and `7` breaking Galois orbits, ruling out (`KILLED`) even $(4,2)/(2,2,2)$ splits, proper-divisor pullbacks, Aoki $p$-distribution progressions, and low-dimensional ($\dim \le 6$) Weil fourfold transfers, while proving exact `4+4` quadranomial splits into $X_m^2 \times X_m^2$ and non-divisorial codimension-2 reductions in $J(C_m)^4$ (minimal CM product dimensions `31` and `38`).
5. **Non-Fermat Abelian CM Varieties (`6 <= 2g <= 24`) and Fermat Curve Jacobians (`3 <= m <= 60`) (`PROVED` + `COMPUTED` + `CONDITIONAL`):**
   - Complete classification of all **`25`** finite abelian CM Galois pairs $(G, c)$ with $6 \le 2g \le 24$ (`1,021` primitive orbits; explicit non-cyclotomic Kronecker-Weber realizations $K = \mathbb{Q}(\zeta_N)^H$ for all `25` pairs): **`15`** pairs unconditionally stably non-degenerate (including all `4` degree-8 abelian pairs and $(\mathbb{Z}/2)^4$ via the Boolean-cube anti-period theorem, yielding the Hodge Conjecture for all powers $A^r$ via Pohlmann 1968, Hazama 1989, and Abdulali 1994), **`10`** degeneracy-admitting pairs (`229` degenerate orbits: `127` pure Weil, `30` mixed, **`72` strictly non-Weil**), led by codimension-2 strictly non-Weil simple eightfolds for $\mathbb{Z}/4 \times \mathbb{Z}/4$ (conductor `80`, zero imaginary quadratic subfields) and $\mathbb{Z}/2 \times \mathbb{Z}/8$ (conductor `51`), plus concrete degenerate fourfolds in both regimes (`4A` non-simple abelian $E \times B_3$ with $B_3$ attached to $K = \mathbb{Q}(\zeta_{19})^{\langle 7 \rangle}$; `4B` simple non-abelian $\mathbb{Z}/2 \times A_4$ and $\mathbb{Z}/2 \times S_4$).
   - Complete `58`-degree Fermat curve Jacobian census ($3 \le m \le 60$): exact stably non-degenerate set $\{3, 4, 5, 6, 8, 10, 12\}$ paired with a Lean-verified 5-smooth arithmetic barrier theorem (`{9, 15, 16, 20, 24, 25}`), and `94` primitive degenerate simple factors (`63` pure Weil, `24` mixed, `7` strictly non-Weil; `16` codimension-2).

### Strictly `OPEN` Walls

- The general Hodge Conjecture for arbitrary smooth projective varieties remains strictly `OPEN`.
- Fermat degrees `{44, 51, 52}`, the **`30 / 86`** genuinely open composite degrees in `[65, 150]`, and the **`4 / 16`** genuinely open smooth ordinary $\mathbb{P}^{n+1}$ Delsarte/Klein blocks (`65, 129, 132, 143`) remain `OPEN`.
- Constructing algebraic cycles for the strictly non-Weil codimension-2 Hodge classes on simple CM eightfolds ($\mathbb{Z}/4 \times \mathbb{Z}/4$ conductor `80`, $\mathbb{Z}/2 \times \mathbb{Z}/8$ conductor `51`), for higher-dimensional Weil varieties or powers outside Markman (2025) and Floccari-Fu (2026), and for the codimension-2 reductions on $X_{44}^2 \times X_{44}^2$ and $X_{52}^2 \times X_{52}^2$ remains `OPEN`.
- Mechanizing the unformalized `PAPER PROOF (UNREFEREED)` links and the cited geometric base theorems (Lefschetz 1924, Shioda 1979/1986, Su-Jeong Kang 2016, Pohlmann 1968, Hazama 1989, Abdulali 1994) inside Lean, together with external specialist peer review, remains `OPEN`.

## Bundle Contents (15 Files, 3 Directories)

- `MANUSCRIPT.md`: Complete technical manuscript (Sections 1-7), Evidence Taxonomy, Integrity Anchor, Formal-to-Informal Bridge and Non-Goals, all tables, proofs, and 23 references.
- `README.md`: Overview, integrity anchor notice, scope boundaries, and offline verification instructions.
- `LICENSE-CC-BY-4.0.txt`: Creative Commons Attribution 4.0 International license text.
- `SHA256SUMS.txt`: Exact SHA-256 digests of the 14 sealed payload files.
- `data/fermat_unimodular_certs.json`: All `18` unimodular Fermat re-derivation certificates (`m = 35 -> 70` + `17` composite degrees in `[65, 150]`), rebuilt `[65, 150]` prior-art partition (`56` prior-art + `30` open), and all-primes `4p`/`3p` divisibility summary (`5 <= p <= 101`).
- `data/delsarte_domination_certs.json`: All `10` machine-checked smooth ordinary $\mathbb{P}^{n+1}$ Delsarte/Klein certificates, `2` additional prior-art blocks (`99, 126`), `4` genuinely open blocks (`65, 129, 132, 143`) + Klein-65 matrix, and `3` weighted Delsarte fourfolds at `{44, 51, 52}`.
- `data/exceptions_44_51_52_obstructions.json`: Minimal missing tuples, `18`-pair `k = 1..6` lift wall table, `k = 4` HNF-basis dual certificates (`M = 176, 208`), and exhaustive length-8 quadranomial / $J(C_m)^4$ codimension-2 reductions.
- `data/cm_abelian_and_jacobians_certs.json`: All `25` non-Fermat abelian CM Galois pairs with Kronecker-Weber realizations, all `24` Lean-matched CM Pohlmann-Ribet matrix certificates (`20` Turn-2A + `4` Turn-1) + `1` non-Lean simple non-abelian $\mathbb{Z}/2 \times S_4$ fourfold replay, and the `58`-degree Fermat Jacobian $J(C_m)$ census (`3 <= m <= 60`).
- `lean/HodgeFermatPhase01.lean`: Standalone zero-Mathlib Lean `4.34.1` module (`234` constants, `23` public theorems, `0 Classical.choice`).
- `lean/HodgeAllFermatLane.lean`: Standalone zero-Mathlib Lean `4.34.1` module (`208` constants, `35` public theorems, `0 Classical.choice`).
- `lean/HodgeTurn2ACM.lean`: Standalone zero-Mathlib Lean `4.34.1` module (`177` constants, `41` public theorems, `0 Classical.choice`).
- `lean/HodgeTurn2BDelsarte.lean`: Standalone zero-Mathlib Lean `4.34.1` module (`326` constants, `27` public theorems, `0 Classical.choice`).
- `lean/CheckReplay.lean`: Unified `trustLevel = 0` anti-spoofing kernel replay and canonical `Expr` serializer (`4` modules, `945` constants, `126` target theorems, `360` transitive local helpers, `0 Classical.choice`).
- `lean/HodgeCorpus_planted_fail.lean`: `13` planted Lean negative controls spanning all `4` modules (including singular branching cubic $y_0^3 + y_0 y_1^2 + y_0 y_2^2$; all `13/13` refuted by kernel `decide`).
- `scripts/verify_bundle.py`: Zero-assert, zero-dependency pure-Python 3 standard library + Lean `4.34.1` offline verifier (Stages 0-7; writes `0` bytes inside unpacked folder).

## Offline Verification Commands

From inside the unpacked `gcy-p74-hodge-fermat-delsarte-cm-v1/` directory (zero external Python packages required; zero bytes written inside the unpacked directory):

```bash
# Pure-Python stdlib exact certificate replay + 13 planted Python controls (fast, skips Lean)
python -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete verification including standalone Lean 4.34.1 compile, trustLevel=0 replay, B3+ pins, and 13 planted Lean controls
python -O -I scripts/verify_bundle.py

# Lean 4.34.1 stages only (or pass an explicit Lean binary path; fails closed if invalid)
python -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
