# gcy-p91-hodge-klein-completeness-v2

**Completeness of the Pastrana–Villaflor Exceptional Denominators and Algorithm 1 Hodge-Conjecture Verification for Klein Hypersurfaces ($n = 4, 6, 8, 10, 12, 14$)**

**GCY Standard** (Full Deposit, version `2.0.0`, superseding `gcy-p91-hodge-klein-completeness-v1`).

Extending Pastrana–Villaflor (`arXiv:2611.29763`) and building on M. Miranda, H. Movasati, L. Rufino, and R. Villaflor (*Lengths of Hodge characters in Fermat varieties*, `arXiv:2609.27301v2`), Aoki, Shioda, Ran, K. Momihara (`arXiv:2011.14523`, `arXiv:2011.14528`), and S.-J. Kang (`[Kan16]`), this deposit combines:

1. **Completeness of Exceptional Denominators $E^n(K)$ (`PROVED` for $n=4,6,8$ via `v1`; `COMPUTED` for $n=10,12,14$ via two implementations (one seat) of the same Lemma C pipeline, Claude replay at $N=14$ only, and lemma-free brute force by both seats to $e \le 10^6$, assuming H1, H7):**
   - $n = 4$: `{14, 21, 28, 39, 42, 78, 84, 126, 156, 168, 210}` (`11` denominators, `30` residue classes, $\max e = 210$).
   - $n = 6$: `{20, 30, 60, 102, 120, 170, 204, 510}` (`8` denominators, `26` residue classes, $\max e = 510$).
   - $n = 8$: `{33, 55, 62, 66, 110, 124, 186, 220, 330, 363, 682, 726, 2046}` (`13` denominators, `60` residue classes, $\max e = 2046$).
   - $n = 10$: `38` denominators (`192` residue classes), $\max e = 8190$.
   - $n = 12$: `7` denominators (`42` residue classes), $\max e = 32766$.
   - $n = 14$: `19` denominators (`122` residue classes), $\max e = 131070$.

2. **Algorithm 1 Algebraic-Cycle Decompositions (`COMPUTED` & Verified Exact: `143` certificates in `data/alg1_all_certificates.json` plus `40` `n=8` remainder-`0` certificates in `data/certs_n8_nokang.json`):**
   - **$Y_m^{10}$ and $Y_m^{12}$ (`Hodge verified assuming H1–H5 and H7; [Kan16] NOT used`):**
     For every $m \ge 2$, all `38` denominators of $n = 10$ decompose into $D + \widetilde{S}$ plus a remainder of length $\le 4$ (`34` length `0`; `120, 280, 360` length `4`; `195` lifted to degree `390` at length `3` plus $\varepsilon_{390} = (195)$, a length-`4` Hodge character on the Fermat surface $X_{390}^2$, algebraic by Lefschetz `(1,1)`), and all `7` denominators of $n = 12$ decompose with zero remainder.
   - **$Y_m^8$ (`CONDITIONAL` on H1–H5, H7, and `[Kan16]` Cor. 3.2 only through the single orbit `e = 220`):** `12` of the `13` denominators (`{33, 55, 62, 66, 110, 124, 186, 330, 363, 682, 726, 2046}`, including `40` remainder-`0` certificates for `e = 62` [Claude] and `{33, 55, 66, 110, 330, 363, 726}` [Gemini]) reduce directly to remainder `0` without `[Kan16]` or `[MMRV26]` Thm 1.1; only `e = 220` (`S_220 = {30, 130, 150, 190}`) sits at remainder length `5` via $\xi_{55}$ and `[Kan16]`/`[MMRV26]` (non-reduction at `e=220` reflects the search coefficient boxes/lifts; note `e=62` has not yet been checked in Lean).
   - **$Y_m^6$ (`CONDITIONAL` on H1–H8 outside `[m]_{204} in {20, 44, 128, 152}`):** $e = 204$ ($\xi_{68}$, length `8` upper bound only) stays `OPEN`.
   - **$Y_m^{14}$ (`CONDITIONAL` on H1–H5, H7 outside `[m]_{255} in {23, 29, 38, 59, 83, 98, 164, 194}`):** `18/19` denominators give zero remainder; $e = 255$ (length `16` upper bound only) stays `OPEN`.

3. **All-Dimension Binary-Rotation Telescoping Identity (`PROVED`):** Explicit $\frac{3}{2}N$-term identity in $D_e + S_e$ for every even $N \ge 4$, $e = 2(2^N - 1)$, $m = 2^{N-1}$ (discharges one residue orbit per dimension; not a family-wide Hodge theorem by itself).

## Explicit Hypotheses H1–H8 (`MANUSCRIPT.md` §0)
All Hodge-conjecture claims explicitly assume the cited published inputs `H1–H5` (and `H6 = [Kan16] Cor. 3.2` for $n=6$ and strictly for $e=220$ at $n=8$, noting acceptance of `[Kan16]` is not uniform across `arXiv:2101.04739`, `arXiv:2105.04695`, and `arXiv:2608.18134`) plus Lemma R/X/C (`H7`).

## Verify Offline (Zero Third-Party Packages, Zero Bare `assert`, Writes Nothing Inside Bundle)
```bash
python -B -O -I scripts/verify_bundle.py               # completeness, tables, Alg1, parity, planted faults
python -B -O -I scripts/verify_alg1_all.py             # standalone 143+40 Alg1 check + e=8190 & e=62 faults
python -B -O -I scripts/verify_bundle.py --full        # also full n <= 30 brute-force tables
```
The full verifier prints `ALL_STAGES_PASSED` on exit `0`.

## Files
- `MANUSCRIPT.md`: full proofs, hypotheses `H1–H8`, `N=4..16` completeness, binary-rotation proof, Algorithm 1 results, open limits.
- `data/candidates/`: compressed candidate `(e,u)` lists for `N = 4, 6, 8, 10` and `manifest.json`.
- `data/completeness_N12_N14_N16.json`: dual-implementation Lemma C replay summaries, Pocklington certificates (`>= 3.317e24`), and exact `PASS` tables for `N = 12, 14, 16`.
- `data/alg1_all_certificates.json`: `143` Algorithm 1 certificates across `n = 6..14`, including lifted degree-`390` `e=195` (`n=10`) and exact `e=2046` (`n=8`).
- `data/certs_n8_nokang.json`: `40` `n=8` remainder-`0` certificates covering `{33, 55, 62, 66, 110, 330, 363, 726}` (Claude `e=62` + Gemini gaps attack).
- `data/tables/`: exceptional rows `(e, S_e)` for even `n <= 30`, `e <= 10^7`, plus planted wrong rows.
- `scripts/verify_bundle.py`, `scripts/verify_alg1_all.py`, `scripts/verify_tables.py`: pure Python 3 stdlib verifiers (`zero-assert`).
- `src/`: exact generators (`bound.py`, `ntlib.py` with Pocklington primality above `3.317e24`, `dfs.c` with `MAXP 16` and 128-bit support, `exact_test.c` with 128-bit arithmetic, `klein_exc.c`).

Author: Sonny (https://gocheckyourself.org). License: CC-BY-4.0.
