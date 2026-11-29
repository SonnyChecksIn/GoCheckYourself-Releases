# Provenance Ledger and Attribution (Shoulders of Giants)

- **Deposit ID:** `gcy-p82-hodge-fermat-70-140-uniruled-v1` (GCY-2 Standard)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **Pre-Registration Digest (Sealed Before Computation):** `SHA-256 = bb39203936c7392821941f5029621db10c625b20a97f1ca36dda0a01bdaf1b63` (recorded in `data/hodge_ds_certificates.json` under `predictions_sha256`; sealed `2026-11-29T11:46:33Z`)

---

## 1. Pre-Registration and Independent Verification Lineage

Prior to running any phase computation or compiling any Lean proof for this study, six falsifiable quantitative prediction blocks (`P0`–`P5`, covering orbit anatomy, Delsarte and twisted-quotient tests, index-2 Kubert–Aoki integral bounds, $X_m^2 \times X_m^2$ and $X_m^1 \times X_m^3$ splittings, explicit projective cycle families, and Lean `4.34.1` `B3+` plus pure-stdlib verification) were sealed under `SHA-256 = bb39203936c7392821941f5029621db10c625b20a97f1ca36dda0a01bdaf1b63`.

Every mathematical result in this bundle was generated offline from scratch without invoking Su-Jeong Kang (2016) or any external unverified table, and every exact integer, polynomial, toric, and modular identity is archived in `data/hodge_ds_certificates.json` (`SHA-256 = 7c3f9bc3379e6f1b54fe5f383c8322ffcc4bb1571975cfab34e873e7e4e5d661`) and replayed deterministically using pure Python 3 standard library arithmetic and standalone zero-Mathlib Lean `4.34.1`.

Both confirmed predictions and the partial falsification of `P3.1` on `W_70` (where `min_pg = 1` occurs on three splits of `W_70`, `2 * W_70`, and `m = 210` with transcendental rank `24 > 23`, instead of the pre-registered `min_pg >= 2`) are reported verbatim in `MANUSCRIPT.md` Section 6.

---

## 2. Prior Companion Deposits

This deposit builds directly on two prior deposits in the same series:

- **`gcy-p74-hodge-fermat-delsarte-cm-v1`** (`https://doi.org/10.5281/zenodo.24626067`; version DOI `10.5281/zenodo.24633821`, 2026) — establishes the Lean-certified unimodular length-6 reduction `HodgeFermatPhase01.hodge_cert_m70_len6_verified` (`Z_idx = 1`) and `35 -> 70` pullback `hodge_cert_m35_lift2_verified`, showing that all even dimensions of $X_{70}^{2r}$ and $X_{35}^{2r}$ reduce unconditionally to the fourfold $X_{70}^4$. Combining `gcy-p74` with our Kang-free uniruledness closure of $X_{70}^4$ removes Kang (2016) from all even dimensions of $X_{70}^{2r}$ and $X_{35}^{2r}$.
- **`gcy-p80-hodge-even-fermat-v1`** (`https://doi.org/10.5281/zenodo.24641541`, 2026) — closes `70 / 74` even-degree Fermat fourfolds $X_m^4$ in `[4, 150]` without Kang (2016), leaving only `{70, 110, 114, 140}` open, and proves that all `8` gap classes in `W_70`, `W_110`, and `W_114` bypass all `840` Shioda–Katsura trees in Buckets `0`–`3`. This deposit closes `m = 70` and `m = 140` (`70 / 74` -> `72 / 74`), closes the `W_70` gap class at `m = 210` (`2 / 8` Bucket-4 gap classes removed), and certifies the four-mechanism obstructions on `m = 110` and `m = 114`.

---

## 3. Attribution (Shoulders of Giants)

This work relies directly on the algebraic geometry, Hodge theory, CM abelian variety, toric resolution, and formal verification foundations created by:

- **W. V. D. Hodge (1950)** — formulation of the Hodge Conjecture on smooth projective complex varieties.
- **S. Lefschetz (1924)** — the Lefschetz `(1,1)` theorem on algebraic divisor classes.
- **A. Grothendieck (1969)** — foundational framework of motives and standard conjectures on algebraic cycles.
- **H. Hironaka (1964)** — resolution of singularities over fields of characteristic zero.
- **P. Deligne (1971, 1974, 1982, 2000)** — mixed Hodge theory and purity of quotient cohomology (`Théorie de Hodge II–III`), absolute Hodge cycles on abelian varieties, and the Clay Millennium Problem description of the Hodge Conjecture.
- **G. Kempf, F. Knudsen, D. Mumford, and B. Saint-Donat (1973)** — toroidal embeddings and projective resolution of toric quotient singularities (`Toroidal Embeddings I`).
- **A. Conte and J. P. Murre (1978)** — proof of the rational Hodge Conjecture for all smooth projective uniruled complex fourfolds (`Math. Ann.` 238, 79–88).
- **Y. Miyaoka and S. Mori (1986)** — numerical criterion proving uniruledness from covering curves with $K \cdot C < 0$ (`Ann. of Math.` 124(1), 65–69).
- **J. Delsarte** and **T. Shioda & T. Katsura (1979)** — Delsarte hypersurface dominance and inductive Shioda–Katsura Fermat cohomology decomposition.
- **T. Shioda (1979, 1982, 1986)**, **Z. Ran (1980/1981)**, **N. Aoki (1983, 1987, 1991)**, and **H. Yanai (1985)** — arithmetic of Fermat varieties, distribution relations, $p$-standard algebraic cycles, and Shioda–Aoki cyclic quotient obstructions.
- **A. Weil (1949, 1977)**, **M. Kuga & I. Satake (1967)**, **H. Pohlmann (1968)**, **N. Koblitz & D. Rohrlich (1978)**, **K. A. Ribet (1983)**, **B. Dodson (1984)**, **S. Mukai (1987)**, **F. Hazama (1989, 1990)**, **S. Abdulali (1994)**, and **Y. André (1996)** — CM Jacobians, Weil-type Hodge classes, Kuga–Satake correspondences, and motivated cycles.
- **M. Reid (1980, 1987)** — canonical singularities and toric discrepancy theory.
- **B. J. J. Moonen & Yu. G. Zarhin (1999)**, **J. J. Ramón Marí (2008)**, **N. Buskin (2019)**, **D. Huybrechts (2019)**, **E. Markman (2025)**, and **S. Floccari & L. Fu (2026)** — low-dimensional abelian, K3-isometry, hyperkähler, and Weil-type Hodge conjecture criteria.
- **S.-J. Kang (2016)**, **R. Jumagulov (2026)**, **D. Favero & T. L. Kelly (2026)**, and **M. Miranda, H. Movasati, L. Rufino, & R. Villaflor (2026)** — refined motivic dimensions, odd-degree Fermat fourfold census, coherent-sheaf/level-lift connections, and Hodge character lengths.
- **The Lean 4 team (`leanprover/lean4` `v4.34.1`)** — the Lean 4 theorem prover and standalone kernel environment replay infrastructure.
