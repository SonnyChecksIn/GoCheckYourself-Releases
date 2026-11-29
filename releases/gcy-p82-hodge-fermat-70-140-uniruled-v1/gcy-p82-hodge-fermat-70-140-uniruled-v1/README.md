# Twisted-Cubic Uniruledness Closure of Fermat Fourfolds X_70^4 and X_140^4 (72/74 Without Kang 2016) and Four-Mechanism Obstructions on X_110^4 and X_114^4

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p82-hodge-fermat-70-140-uniruled-v1`
- **Companion Deposits:** Continues `gcy-p80-hodge-even-fermat-v1` (`https://doi.org/10.5281/zenodo.24641541`) and `gcy-p74-hodge-fermat-delsarte-cm-v1` (`https://doi.org/10.5281/zenodo.24626067`)
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p82-hodge-fermat-70-140-uniruled-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `14C30` (Primary); `14E08`, `14J70`, `14M25`, `11G15`, `03B35` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p82-hodge-fermat-70-140-uniruled-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`15` sealed payload files including `MANIFEST.json`, plus `SHA256SUMS.txt` itself = `16` files total across `3` directories `data/`, `lean/`, `scripts/`) and verified offline by `scripts/verify_bundle.py`.

## Lead Results and Explicit Evidence Boundaries

Continuing `gcy-p80-hodge-even-fermat-v1` (`10.5281/zenodo.24641541`, which closed `70 / 74` even-degree Fermat fourfolds $X_m^4$ in `[4, 150]` without invoking Su-Jeong Kang 2016) and `gcy-p74-hodge-fermat-delsarte-cm-v1` (`10.5281/zenodo.24626067`), this deposit targets the `4` remaining even degrees `{70, 110, 114, 140}` across four orthogonal mechanisms (`M1` non-diagonal Delsarte matrices and twisted quotients, `M2` higher-prime and composite Aoki distributions plus level-lifts, `M3` $X_m^2 \times X_m^2$ K3/hyperkähler and $X_m^1 \times X_m^3$ / Shioda–Katsura CM trees, and `M4` explicit projective surface cycles).

1. **Closure of `m = 70` and `m = 140` (`70 / 74` $\to$ `72 / 74` Without Kang 2016) (`PROVED` Core + `PAPER PROOF (UNREFEREED)` + `CONDITIONAL`):**
   - On the twisted cyclic quotient fourfold $Y_{W_{70}} = X_{70}^4 / H_{W_{70}}$, the primitive Hodge diamond drops to `[0, 4, 40, 4, 0]` (`h^{4,0} = 0`) and $K_{Y_{W_{70}}} = \psi^* \mathcal{O}_{\mathbb{P}^4}(4/7)$.
   - An explicit covering family of degree-`3` twisted cubics $C \subset \mathbb{P}^4$ meets $\operatorname{Sing}(Y_{W_{70}})$ only along the Hirzebruch–Jung plane $\Pi_{25}$ ($\frac{1}{35}(1, 3)$, minimal ray $v_A = (1, 3)$, discrepancy `-31/35`) and the codimension-`3` line $\ell_{024}$ (covolume-`140` lattice $L_{024}$, ray $v_B = (3, 2, 3)$ in explicit unimodular 3D cone `det = 140`, discrepancy `-31/35`), lifting to `2` degree-`35` curve components $\widetilde{C}_\pm$ on a projective toroidal resolution $\rho : \widetilde{Y_{W_{70}}} \to Y_{W_{70}}$ (star-subdividing at $v_A, v_B$ initially followed by regular refinement) with exact canonical intersection $K_{\widetilde{Y_{W_{70}}}} \cdot \widetilde{C}_\pm = -2 < 0$ (all needed pairwise-coprime transversality conditions sealed by exact $\mathbb{Z}[t]$ Bézout identities in Lean `4.34.1`).
   - Combining these certificates with Miyaoka–Mori (1986) uniruledness, Conte–Murre (1978) fourfold Hodge algebraicity, and Deligne (1974) quotient purity ($\pi^* : H^4(Y_{W_{70}}, \mathbb{Q}) \xrightarrow{\sim} H^4(X_{70}^4, \mathbb{Q})^{H_{W_{70}}}$ and $\rho_* \rho^* = \mathrm{id}$, pulling algebraic cycles back along $\pi^* \circ \rho_*$) closes **`m = 70`** and **`m = 140`** (`92 / 92` primitive orbits already closed, `2 * W_70` pulls back from `70`), bringing `[4, 150]` to **`72 / 74`** without Kang (2016).
   - **Bonus closures:** Closes the `W_70` gap class at **`m = 210`** (`[2, 9, 129, 142, 168, 180]`) via `[46, 72, 116, 186]` (`2 / 8` Bucket-4 gap classes removed from `gcy-p80`) and removes Kang (2016) from **all even dimensions** of $X_{70}^{2r}$ and $X_{35}^{2r}$ via `gcy-p74`'s Lean-certified `hodge_cert_m70_len6_verified` (`Z_idx = 1`).
2. **Certified Four-Mechanism Obstructions on `m = 110` and `m = 114` (`PROVED` + `COMPUTED` + `KILLED` + `OPEN`):**
   - **M1:** `0` linear Delsarte columns (`0 / 7`), `0` degree $d \in \{2, 3, 4\}$ nonsingular Delsarte matrices (and `0` deg-`3` at `210, 330`), and **$h^{4,0}(Y_\alpha) = 1 \ge 1$** on all `5` primitive wall orbits (`W_110_2` has primitive diamond `[1, 6, 41, 6, 1]` with ample canonical class $K_Y = \psi^* \mathcal{O}_{\mathbb{P}^4}(5/11)$ and $h^{4,0} = 1$), unconditionally blocking uniruledness and rationality birationally.
   - **M2:** `gap_Q = 0`, yet exact `Z_idx = 2` and `N = 2` across all four `{70, 110, 114, 140}`, certified by sparse mod-`2` parity functionals annihilating all `6,806` live Hodge `(1,1)` quadruples and all prime $p$-distributions, explicit `2 * v(W_m)` decompositions, and `0 / 4` new level-lifts (`350, 420, 440, 456`; `0 / 11` combined with `gcy-p80`).
   - **M3:** `W_110, W_114` have $\min p_g = 2$ on all `60 / 60` surface splits (while `W_70` has `3` `[1, 22, 1]` splits blocked by transcendental rank `24 > 23` and quotient $p_g = 2$); `105 / 105` curve-threefold splits are level-`1` IJ; and all `7 * 105` SK trees have $d_{\min} \ge 29 \gg 4$ (`40..60` on `110, 114`).
   - **M4:** `0 / 7` hits across linear $\mathbb{P}^2$, monomial/toric/scroll surfaces (`partition_6_parts_ge_2_classification`), curve products, and Aoki `5+1` complete intersections.

### Trust Boundary and Strictly `OPEN` Walls

- **`PROVED` (Standalone Zero-Mathlib Lean `4.34.1`):** `lean/HodgeDSCovered.lean` (`115` constants, `22 / 22` pinned `DECL_TYPE` theorems [`11 []`, `8 [propext]`, `3 [propext, Quot.sound]`; noting that `cert_bookkeeping_even_4_150_excluding_110_114` checks summary-list subtraction bookkeeping only and not geometric closure], `65 / 65` pinned `LOCAL_DECL` helpers = `87` kernel pins, `trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 native_decide`, `12 / 12` planted Lean false controls refuted by kernel `decide`).
- **`COMPUTED` (100% Pure Python 3 Stdlib):** `scripts/verify_bundle.py` uses Python 3 standard library exclusively (`0` third-party imports, `0` AST `assert`s, safe under `python -B -O -I`, `zero_write = True`, `14 / 14` planted Python negative controls rejected).
- **`PAPER PROOF (UNREFEREED)` + `CONDITIONAL` on `CITED`:** Geometric uniruledness and quotient pullback proofs in `MANUSCRIPT.md` Section 4.2 and explicit cycle-family partition deduction in Section 5.3 combine with Miyaoka–Mori (1986), Conte–Murre (1978), Deligne (1974), KKMSD (1973), Lefschetz (1924), Shioda–Katsura (1979), Aoki (1987), and `gcy-p74` (`10.5281/zenodo.24626067`).
- **Strictly `OPEN`:** Degrees **`m = 110`** and **`m = 114`** without Kang (2016) (`2 / 74` in `[4, 150]`; `6 / 8` Bucket-4 gap classes remaining), the general Clay Millennium Hodge Conjecture for arbitrary smooth projective complex varieties, Lean mechanization of the written geometric steps and cited theorems, and external specialist peer review all remain strictly **`OPEN`**.

## Bundle Contents (16 Files, 3 Directories)

- `MANUSCRIPT.md`: Specialist manuscript (`Sections 1–8`) with Abstract, Evidence Taxonomy, Root Cryptographic Integrity Anchor, Formal-to-Informal Bridge, Theorem 4.1 uniruledness proof, M1–M4 obstructions, prediction accounting, and `33` verified references.
- `README.md`: Overview, lead results, trust boundaries, scope walls, and offline verification commands.
- `EXPLAINER_EVERYONE.md` & `EXPLAINER_KIDS.md`: Plain-English guides for general readers and young explorers.
- `PROVENANCE.md`: Pre-registration SHA-256 (`bb39203936c7392821941f5029621db10c625b20a97f1ca36dda0a01bdaf1b63`), companion deposit lineage, and Shoulders of Giants attribution.
- `LICENSE-CC-BY-4.0.txt`, `CITATION.cff`, `MANIFEST.json`, `SHA256SUMS.txt`: CC-BY-4.0 license, software citation metadata, and 1-to-1 cryptographic manifests.
- `data/hodge_ds_certificates.json`: Master exact integer/combinatorial certificate archive (`Phase 0`, `M1`, `M2`, `M3`, `M4`, `72 / 74` partition).
- `lean/HodgeDSCovered.lean`, `lean/CheckReplay.lean`, `lean/HodgeDSCovered_planted_fail.lean`, `lean/b3_expr_pins.json`, `lean/lean-toolchain`: Standalone zero-Mathlib Lean `4.34.1` `B3+` formal core (`115` constants, `87` pins, `12` planted controls).
- `scripts/verify_bundle.py`: Zero-assert pure-Python 3 stdlib + Lean `4.34.1` offline verifier (Stages `0`–`6`, supporting `--exact-stdlib`, `--skip-lean`, `--only-lean`, `--lean`).

## Offline Verification Commands

From inside the unpacked `gcy-p82-hodge-fermat-70-140-uniruled-v1/` directory (writes `0` bytes inside the unpacked directory; requires zero third-party Python packages):

```bash
# Zero-install pure-Python 3 stdlib replay (Stages 0-5; zero third-party packages):
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-5 (pure Python stdlib) + Stage 6 (Lean 4.34.1 B3+/B4+):
python -B -O -I scripts/verify_bundle.py

# Pure-Python verification (Stages 0-5), skipping Lean:
python -B -O -I scripts/verify_bundle.py --skip-lean

# Lean 4.34.1 B3+/B4+ verification only (strictly fail-closed on invalid --lean path):
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
