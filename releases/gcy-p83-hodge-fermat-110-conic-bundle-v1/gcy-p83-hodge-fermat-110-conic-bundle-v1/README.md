# Non-Abelian Conic-Bundle Closure of Fermat Fourfold X_110^4 (73/74 Without Kang 2016) and All-Subgroup Automorphism Obstruction on X_114^4

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p83-hodge-fermat-110-conic-bundle-v1`
- **Companion Deposits:** Continues `gcy-p82-hodge-fermat-70-140-uniruled-v1` (`https://doi.org/10.5281/zenodo.24653022`, Concept DOI `10.5281/zenodo.24653021`), `gcy-p80-hodge-even-fermat-v1` (`https://doi.org/10.5281/zenodo.24641541`), and `gcy-p74-hodge-fermat-delsarte-cm-v1` (`https://doi.org/10.5281/zenodo.24626067`)
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p83-hodge-fermat-110-conic-bundle-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `14C30` (Primary); `14E08`, `14J70`, `14M25`, `11G15`, `03B35` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p83-hodge-fermat-110-conic-bundle-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`15` sealed payload files including `MANIFEST.json`, plus `SHA256SUMS.txt` itself = `16` files total across `3` directories `data/`, `lean/`, `scripts/`) and verified offline by `scripts/verify_bundle.py`.

## Lead Results and Explicit Evidence Boundaries

Continuing `gcy-p80-hodge-even-fermat-v1` (`10.5281/zenodo.24641541`, which closed `70 / 74` even-degree Fermat fourfolds $X_m^4$ in `[4, 150]` without invoking Su-Jeong Kang 2016), `gcy-p74-hodge-fermat-delsarte-cm-v1` (`10.5281/zenodo.24626067`), and `gcy-p82-hodge-fermat-70-140-uniruled-v1` (`10.5281/zenodo.24653022`, Concept DOI `10.5281/zenodo.24653021`, which closed `m = 70` and `m = 140` to reach `72 / 74`), this deposit resolves the full non-abelian automorphism group $\operatorname{Aut}(X_m^4) = G_m \rtimes S_6$ on the remaining two even degrees `m = 110` (`W_110_1`, `W_110_2`) and `m = 114` (`W_114_1`, `W_114_2`, `W_114_3`).

1. **Conic-Bundle Closure of `m = 110` (`72 / 74` $\to$ `73 / 74` Without Kang 2016) (`PROVED` Core + `PAPER PROOF (UNREFEREED)` + `CONDITIONAL`):**
   - On `W_110_2 = [1, 31, 55, 71, 81, 91]`, the normalizer in $S_6 \times (\mathbb{Z}/110\mathbb{Z})^\times$ has exact order `5` ($\sigma = (0\;1\;4\;5\;3)$, $u = 31$), and the twisted order-`5` quotient $Z_{110,2}$ (`r = 2`) drops $h^{4,0}$ to `0` (`[0, 1, 9, 1, 0]`, `dim M^G = 8`), yet is **`KILLED`** for uniruledness because its `5` isolated smooth fixed points over $P_2$ carry Reid–Tai age `11/5 > 1` (minimum `8/5 > 1` across powers), leaving $P_5(\widetilde{Z_{110,2}}) \ge 1$.
   - Dropping the containment constraint $G \supseteq H_{\alpha_2}$, the **intermediate** non-abelian subgroup $G'' = H_W \rtimes S_{\{0,1,3,4,5\}}$ (`|H_W| = 110,000`, `|G''| = 13,200,000`) gives $Z'' = X_{110}^4 / G''$ with primitive Hodge diamond `[0, 27, 156, 27, 0]` (`h^{4,0} = 0`), birational to the degree-`12` weighted hypersurface $Z''_{\mathrm{mod}} = \{q^2 = u \cdot \Phi_{11}(e_1, e_2, e_3, e_4, u^5)\} \subset \mathbb{P}(1, 2, 3, 4, 1, 6)$ ($\Phi_{11} = -p_{11}$, `37` terms).
   - Since $\deg_{e_4}(\Phi_{11}) = 2$ with $C_2 = 11(3 e_1 e_2 - 2 e_1^3 - e_3)$, $Z''_{\mathrm{mod}}$ is a **conic bundle** over $\mathbb{P}(1, 2, 3, 1)$ (generic smooth conic fiber — verified at `(1, -3, -3, -1)` with $\Delta = 266,937$ — plus explicit degree-`2` rational parametrization $\Psi : Y \times \mathbb{P}^1_t \dashrightarrow Z''_{\mathrm{mod}}$, `conic_bundle_parametrization_identity` in Lean `4.34.1`), proving any smooth resolution $\widetilde{Z''}$ is **uniruled**.
   - Via Conte–Murre (1978), Deligne (1974), zero-leak `8`-block $S_5$-descent (`checkMordW110bS5Descent`, `115` outside conjugates per `120`-element block), and $\mathbb{Q}[\sigma_0]$-irreducibility of $M_{\mathrm{ord}}(W_{110,2}) \cong \mathbb{Q}(\zeta_{110})$, all `40` dimensions of `W_110_2` become algebraic on $X_{110}^4$. The Lefschetz `(1,1)` quadruple `[24, 55, 62, 79]` closes `W_110_1`, all `5` proper divisors `{5, 10, 11, 22, 55}` have `0` open primitive walls, advancing even $4 \le m \le 150$ without Kang (2016) to **`73 / 74`** (`open = {114}`).
   - **Downstream closures:** Direct two-pair link `[1, 110, 111, 218]` closes the `m = 220` Bucket-4 gap `W_110_m220` via `2 * W_110_2` (`5 / 8` `gcy-p80` Bucket-4 gap classes now closed; only the `3` `W_114` classes remain), and pairing `Z_idx(len <= 6) = 1` in $H_{110}$ (`dim = 34`) with the length-$\le 6$ reduction of Miranda–Movasati–Rufino–Villaflor (`arXiv:2609.27301`, Prop. 4.3, which previously settled degree `55` with Kang 2016) removes Kang (2016) from **all even dimensions** $X_{110}^{2r}$ and $X_{55}^{2r}$ (`55` newly Kang-free).
2. **All-Subgroup $\operatorname{Aut}(X_{114k}^4)$ Obstruction on `m = 114` (`PROVED` + `COMPUTED` + `OPEN`):**
   - For **every** subgroup $G \subset \operatorname{Aut}(X_{114k}^4) = G_{114k} \rtimes S_6$ ($k \ge 1$) whose $G$-invariant cohomology projects non-trivially onto $M_{\mathrm{ord}}(k\alpha)$ for $\alpha \in \{W_{114,1}, W_{114,2}, W_{114,3}\}$, $A^\perp \supseteq L_W(k\alpha)$ contains an explicit $(4,0)$-character with `6` pairwise distinct entries (`k[3, 21, 6, 9, 30, 45]`, `k[9, 3, 45, 40, 15, 2]`, `k[9, 3, 45, 36, 6, 15]`). Lean `4.34.1` theorems `distinct_6_perm_fixes_only_id` and `distinct_6_nonzero_group_sum` enforce $\langle P_G(\omega_\gamma), \omega_\gamma \rangle > 0$, forcing **$h^{4,0}(X_{114k}^4 / G) \ge 1$**.
   - Exhaustive audits across all `45` (`2+4`) threefold splits and `60` (`3+3`) surface factors on `W_114_1/2/3` confirm `0` unblocked quotients (`9` threefold and `2` surface free-orbit survivors all blocked by odd-$k$ parity via `odd_k_tau_parity_obstruction`).

### Trust Boundary and Strictly `OPEN` Walls

- **`PROVED` (Standalone Zero-Mathlib Lean `4.34.1`):** `lean/HodgeNonabelian.lean` (`104` kernel constants, `12 / 12` pinned `DECL_TYPE` target theorems [`4 []`, `2 [propext]`, `6 [propext, Quot.sound]`], `51 / 51` pinned `LOCAL_DECL` helpers = `63` kernel pins, `trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 native_decide`, `10 / 10` planted Lean false controls refuted by kernel `decide`). Note `cert_even_4_150_73_closed_1_open` is arithmetic bookkeeping on the `[4, 150]` list (`74` evens minus `{114}` = `73`).
- **`COMPUTED` (100% Pure Python 3 Stdlib):** `scripts/verify_bundle.py` uses Python 3 standard library exclusively (`0` third-party imports, `0` AST `assert`s, safe under `python -B -O -I`, `zero_write = True`, `12 / 12` planted Python negative controls rejected).
- **`PAPER PROOF (UNREFEREED)` + `CONDITIONAL` on `CITED`:** Written algebraic-geometry deductions in `MANUSCRIPT.md` Sections 2–4 combine with Conte–Murre (1978), Deligne (1974), Hironaka (1964), Lefschetz (1924), Miyaoka–Mori (1986), Shioda–Katsura (1979), Shioda (1979, 1982), Ran (1980/1981), Aoki (1983, 1987, 1991), Yanai (1985), Miranda–Movasati–Rufino–Villaflor (`arXiv:2609.27301`), Reid (1980), Tai (1982), `gcy-p74` (`10.5281/zenodo.24626067`), `gcy-p80` (`10.5281/zenodo.24641541`), and `gcy-p82` (`10.5281/zenodo.24653022`).
- **Strictly `OPEN`:** Degree **`m = 114`** without Kang (2016) (`1 / 74` in `[4, 150]`; `3 / 8` Bucket-4 gap classes remaining; companion exchange-wall cross-check noted for Jumagulov), the general Clay Millennium Hodge Conjecture for arbitrary smooth projective complex varieties, Lean mechanization of the written geometric steps and cited theorems, and external specialist peer review all remain strictly **`OPEN`**.

## Bundle Contents (16 Files, 3 Directories)

- `MANUSCRIPT.md`: Specialist manuscript (`Sections 1–8`) with Abstract, Evidence Taxonomy, Root Cryptographic Integrity Anchor, Formal-to-Informal Bridge, non-abelian conic-bundle proof, `m = 114` obstruction proof, prediction accounting, and `21` verified references.
- `README.md`: Overview, lead results, trust boundaries, scope walls, and offline verification commands.
- `EXPLAINER_EVERYONE.md` & `EXPLAINER_KIDS.md`: Plain-English guides for general readers and young explorers.
- `PROVENANCE.md`: Pre-registration SHA-256 (`42f9233eed3a0cd63e030e2a54dd430d2988b0ff522b0d9a6b78738e6bec7e47`), companion deposit lineage, and Shoulders of Giants attribution.
- `LICENSE-CC-BY-4.0.txt`, `CITATION.cff`, `MANIFEST.json`, `SHA256SUMS.txt`: CC-BY-4.0 license, software citation metadata, and 1-to-1 cryptographic manifests.
- `data/hodge_nonabelian_certificates.json`: Master exact integer/polynomial/HNF certificate archive.
- `lean/HodgeNonabelian.lean`, `lean/CheckReplay.lean`, `lean/HodgeNonabelian_planted_fail.lean`, `lean/b3_expr_pins.json`, `lean/lean-toolchain`: Standalone zero-Mathlib Lean `4.34.1` `B3+` formal core (`104` constants, `63` pins, `10` planted controls).
- `scripts/verify_bundle.py`: Zero-assert pure-Python 3 stdlib + Lean `4.34.1` offline verifier (Stages `0`–`6`, supporting `--exact-stdlib`, `--skip-lean`, `--only-lean`, `--lean`).

## Offline Verification Commands

From inside the unpacked `gcy-p83-hodge-fermat-110-conic-bundle-v1/` directory (writes `0` bytes inside the unpacked directory; requires zero third-party Python packages):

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
