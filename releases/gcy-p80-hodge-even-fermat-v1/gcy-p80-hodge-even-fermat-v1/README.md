# Even-Degree Fermat Fourfold Closures, All-r Parametric Two-Pair Reductions, and Exhaustive Shioda-Katsura CM Routing Obstructions for the Hodge Conjecture

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p80-hodge-even-fermat-v1`
- **Companion Deposit:** Continues `gcy-p74-hodge-fermat-delsarte-cm-v1` (`https://doi.org/10.5281/zenodo.24633821`)
- **Standard:** `GCY-2` (`https://gocheckyourself.org/standard/`)
- **Companion Report:** `https://gocheckyourself.org/reports/gcy-p80-hodge-even-fermat-v1/`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE-CC-BY-4.0.txt`)
- **AMS / MSC Classification:** `14C30` (Primary); `14K22`, `14J70`, `11G15`, `03B35` (Secondary)

## Integrity Anchor Notice

The published archive SHA-256 digest of `gcy-p80-hodge-even-fermat-v1.zip` is the **root cryptographic integrity anchor** for this verification deposit. Every payload file inside the unpacked directory is sealed 1-to-1 in `SHA256SUMS.txt` (`8` sealed payload files plus `SHA256SUMS.txt`, `9` files total across `3` directories `data/`, `lean/`, `scripts/`) and verified offline by `scripts/verify_bundle.py`.

## Lead Results and Explicit Evidence Boundaries

This companion Algebraic Geometry paper extends `gcy-p74-hodge-fermat-delsarte-cm-v1` (`10.5281/zenodo.24633821`) by reconciling the odd-degree Fermat fourfold census of Rifat Jumagulov (`arXiv:2608.18134`) with `gcy-p74`, closing **`70 / 74`** even-degree Fermat fourfolds $X_m^4$ in `[4, 150]` without invoking Su-Jeong Kang (2016) (including all `15 / 15` target degrees `{44, 52}` and all `13 / 13` previously open even degrees in `[65, 150]`), establishing an infinite all-$r$ parametric `4r` two-pair closure family, sharpening `gcy-p74`'s sixfold dimensions on $X_{44}^6, X_{52}^6$ under full $(\mathbb{Z}/m\mathbb{Z})^\times$-conjugation isogeny, and mapping all `840` Shioda-Katsura trees and sparse dual obstructions for all `8` certified even-degree gap classes in `W_70, W_110, W_114`.

Our two **lead results** are:

1. **Odd-Degree Litmus Reconciliation, Complete Even-Degree Fermat Fourfold Closure (`70 / 74` in `[4, 150]`), and Infinite All-$r$ `4r` Family (`MANUSCRIPT.md` Sections 2-3; `PROVED` + `COMPUTED` + `PAPER PROOF (UNREFEREED)` + `CONDITIONAL`):**
   - Exact `0`-discrepancy reproduction of Jumagulov's (`arXiv:2608.18134`) `89`-level odd census (`73,818` primitive + `4,481` imprimitive = **`78,299`** orbits; `13` special orbits = `6` `*`-split + `7` gap), explicit verification of `m = 33 -> 66` level-lift (independent of Favero-Kelly `arXiv:2609.12759`) and `m = 51` dimension separation ($X_{51}^4$ quasi-decomposable vs. `gcy-p74`'s length-10 eightfold $X_{51}^8$).
   - Closes **`70 / 74`** even-degree Fermat fourfolds $X_m^4$ in `[4, 150]` without relying on Su-Jeong Kang (2016) — including **`15 / 15`** target degrees (`{44, 52}` plus all `13 / 13` `gcy-p74`-open even degrees in `[65, 150]`: `68, 76, 88, 92, 102, 104, 116, 124, 130, 132, 136, 138, 148`; `798` live-enumerated primitive indecomposable orbits = `708` quasi + `1` 5-dist + `89` two-pair [`83` direct + `6` chained], with **`14 / 15`** using pure Lefschetz `(1,1)` + Shioda-Katsura alone), leaving only `{70, 110, 114, 140}` `OPEN` in `[4, 150]`.
   - Establishes the **Infinite All-$r$ Parametric `4r` Two-Pair Closure Family** ($r \ge 5$, `[1, r+1, 2r+1, 2r+4, 3r+1, 4r-8]`, Lean-proved `mod4r_shift2r_pair_sum`, `parametric_4r_gamma4_hodge_sum`, and `parametric_4r_two_pair_weight_identity` plus `PAPER PROOF (UNREFEREED)` for $q_1, q_2, \alpha$ and `5 <= r <= 50` exact replay). Note: $\alpha(4r)$ is already decomposable at $r \in \{5, 7\}$ and already quasi-decomposable at $r \in \{6, 9, 10, 15, 21\}$; the two-pair exchange route is genuinely needed for `189 / 196` values in `5 <= r <= 200` ($r \in \{8, 11\text{-}14, 16\text{-}20\}$ and $22 \le r \le 200$, including all `11` concrete $4r$ targets), and non-quasi-decomposability for general $r$ is `COMPUTED` (for $r \le 200$), not `PROVED`.
   - Sharpens `gcy-p74`'s sixfold $J(C_m)^4$ reductions under full $(\mathbb{Z}/m\mathbb{Z})^\times$ isogeny equivalence: $X_{44}^6$ lowers `31 -> 21` (`[1, 10, 10]`, `0 / 755` with $\dim \le 6$) and $X_{52}^6$ lowers `38 -> 18` (`[6, 12]`, `0 / 691` with $\dim \le 6$; sixfolds remain `OPEN`).
2. **Exhaustive `840`-Tree Shioda-Katsura Routing & Sparse Dual Obstructions for All `8` Even-Degree Gap Classes (`MANUSCRIPT.md` Section 4; `PROVED` + `COMPUTED` + `KILLED` + `OPEN`):**
   - Proves the **Zero-Repetition Lemma** in Lean `4.34.1` (`zero_repetition_of_nondivisorial_four_signs`) and routes all `8` certified gap classes (`W_70` at `70, 210`; `W_110` at `110[x2], 220`; `W_114` at `114[x3]`) across all `8 * 105 = 840` Shioda-Katsura trees: **`0 / 840`** reach Bucket 0 (divisorial), Bucket 1 (Ramón Marí 2008, dims $\le 2$), Bucket 2 (Moonen-Zarhin 1999 + Markman 2025 `arXiv:2502.03415`, `arXiv:2509.23403` + Floccari-Fu 2026: $\dim \le 3$, all fourfolds, non-exceptional fivefolds, or disc-$-1$ sixfold; global $\min d_{\min} = 29 \gg 6$, so nothing depends on the $\dim \le 5$ boundary), or Bucket 3 (Floccari-Fu 2026 `arXiv:2504.13607`, *J. Math. Pures Appl.* 210, 103876; cf. Ningyi Li 2026 `arXiv:2609.27916`, withdrawn Oct 2026, powers of CM abelian fourfolds — `0 / 840` trees are supported on dimension-$4$ factors, as every tree has $d_{\min} \ge 29$ and simple factors $\ge 12$). All **`8 / 8`** sit strictly in **Bucket 4 (`OPEN`)**, with `W_70` (`m = 70`) strictly non-Weil at minimal dimension `d_min = 29` (`iq = 0`, min Weil tree `36`) and the remaining `7` higher-dimensional Weil ($d_{\min} \in \{36, 40, 42, 54, 60\}$).
   - Proves exact sparse dual obstructions $\varphi_{70}, \varphi_{110}, \varphi_{114}$ (`3`, `6`, `6` terms) in Lean `4.34.1` (`two_pair_step_preserves_weight`, `obstruction_blocks_reach`, basis quads of exact $\mathbb{Q}$-ranks `17, 27, 37`, and all Aoki 5-distributions) plus live Python exhaustion over all `700 + 1,648 + 1,799 = 4,147` Hodge $(1,1)$ quadruples (`0 / 7` tested higher level-lifts close). Adjoining the full $(\mathbb{Z}/m\mathbb{Z})^\times$ unit orbit of each wall closes the formal module $H_m$ to ranks `22, 34, 38` (single canonical representatives yield `21, 33, 38`).

### Trust Boundary Summary

- **`PROVED` (Standalone Zero-Mathlib Lean `4.34.1`):** `lean/HodgeEvenFermatCertified.lean` (`140` kernel constants, `30 / 30` pinned `DECL_TYPE` target theorems [`8 []`, `17 [propext]`, `5 [propext, Quot.sound]`], `50 / 50` pinned transitive `LOCAL_DECL` helpers, `trustLevel = 0`, `0 Classical.choice`, `0 sorry`, `0 native_decide`, `10 / 10` planted Lean controls refuted by kernel `decide`). Concrete character, dual-basis, and SK-triple data inside Lean are matched verbatim against `data/hodge_even_certificates.json` by Stage 4 of `scripts/verify_bundle.py`.
- **`COMPUTED` (100% Pure Python 3 Stdlib — Zero Third-Party Packages):** `scripts/verify_bundle.py` uses Python 3 standard library exclusively for BOTH default and `--exact-stdlib` modes (`0` AST `assert` statements, `python -B -O -I` safe, `zero_write=True`). Live-replays all `78,299` odd orbits, `{33, 39, 45, 51}`, all `798` primitive indecomposable orbits and `89 / 89` two-pair witnesses across the `15` closed target even degrees, `5 <= r <= 50` parametric `4r` plus `5 <= r <= 200` non-triviality classification, all `840` Shioda-Katsura trees, all `4,147` live Hodge $(1,1)$ quadruples and exact $\mathbb{Q}$-ranks (`17, 27, 37`; single reps `21, 33, 38`; full wall unit orbits `22, 34, 38`), sharpened sixfold isogenies, verbatim Lean-to-JSON, RC1 `B1` regression guard, and 1-to-1 `[1]`-`[27]` citation parity, and `12 / 12` isolated planted Python controls.
- **`PAPER PROOF (UNREFEREED)` + `CONDITIONAL` on `CITED`:** Written proofs of the $q_1(4r), q_2(4r), \alpha(4r)$ specializations in Theorem 3.1(4) and the distinct-eigencharacter pullback-and-eigenprojector step from $A_{\min}$ along $\mu$ in Theorem 4.1(2); geometric Hodge Conjecture consequences remain `CONDITIONAL` on cited theorems (Lefschetz, Pohlmann, Koblitz-Rohrlich, Shioda-Katsura, Shioda, Ran, Ribet, Aoki, Dodson, Hazama, Abdulali, Moonen-Zarhin, Ramón Marí, Markman, Floccari-Fu).
- **Strictly `OPEN` Walls:** Closing `{70, 110, 114, 140}` fourfolds and all `8` Bucket-4 gap classes without Kang (2016), closing sixfolds $X_{44}^6, X_{52}^6$ and eightfold $X_{51}^8$, the general Hodge Conjecture, Lean mechanization of written links and geometric base theorems, and external specialist peer review all remain strictly `OPEN`.

## Bundle Contents (9 Files, 3 Directories)

- `MANUSCRIPT.md`: Complete specialist manuscript (Sections 1-7) with Evidence Taxonomy, Root Cryptographic Integrity Anchor, Formal-to-Informal Bridge, Theorems 3.1, 4.1, 4.2, prediction accounting, verification architecture, and `27` verified references.
- `README.md`: Overview, lead results, trust boundary summary, scope walls, and offline verification commands.
- `LICENSE-CC-BY-4.0.txt`: Creative Commons Attribution 4.0 International license text.
- `SHA256SUMS.txt`: Exact SHA-256 digests of the `8` sealed payload files.
- `data/hodge_even_certificates.json`: Master exact integer/combinatorial certificate archive (odd `89`-level census, `74`-level even `[4, 150]` partition, all `15` focus closed even fourfolds with `89` two-pair witnesses, all `8` gap classes with `105`-tree spectra, `7` level-lift tests, sparse dual obstructions + basis quads, and sharpened `{44, 52}` sixfold reductions).
- `lean/HodgeEvenFermatCertified.lean`: Standalone zero-Mathlib Lean `4.34.1` module (`140` constants, `30` pinned targets, `50` pinned local helpers, `0 Classical.choice`).
- `lean/CheckReplay.lean`: `trustLevel = 0` kernel-replay and canonical `(levelParams, Expr)` serializer.
- `lean/HodgeEvenFermatCertified_planted_fail.lean`: `10` planted false Lean controls individually refuted by kernel `decide` (non-zero exit code).
- `scripts/verify_bundle.py`: Zero-assert, zero-dependency pure-Python 3 stdlib + Lean `4.34.1` offline verifier (Stages `0`-`6`, supporting `--exact-stdlib`, `--skip-lean`, `--only-lean`, `--lean`; writes `0` bytes inside unpacked directory).

## Offline Verification Commands

From inside the unpacked `gcy-p80-hodge-even-fermat-v1/` directory (writes `0` bytes inside the unpacked directory; works on read-only permissions; requires zero third-party Python packages):

```bash
# Zero-install pure-Python 3 stdlib replay (Stages 0-5; NO third-party packages required):
# Manifest & SHA256SUMS, odd 89-level litmus (78,299 exact), live enumeration of all 15 closed
# target even fourfolds (798 orbits, 89/89 two-pair witnesses) + {70, 110, 114}, all 840
# Shioda-Katsura trees, all 4,147 live Hodge quadruples & Q-ranks (17, 27, 37), sharpened
# sixfold isogenies, verbatim Lean-JSON & 1-to-1 citation parity, and 12/12 planted Python controls
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# Complete default verification: Stages 0-5 (100% pure Python stdlib) + Stage 6
# (standalone Lean 4.34.1 B3+/B4+ kernel replay: 140 constants, 30+50 pins, 10/10 planted Lean refuted)
python -B -O -I scripts/verify_bundle.py

# Pure-Python verification (Stages 0-5), skipping Lean
python -B -O -I scripts/verify_bundle.py --skip-lean

# Lean 4.34.1 B3+/B4+ stages only (fails closed on invalid --lean path)
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```
