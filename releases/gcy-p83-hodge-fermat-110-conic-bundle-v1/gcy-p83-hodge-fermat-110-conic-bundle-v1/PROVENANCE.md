# Provenance Ledger and Attribution (Shoulders of Giants)

- **Deposit ID:** `gcy-p83-hodge-fermat-110-conic-bundle-v1` (GCY-2 Standard)
- **Author:** Sonny (`https://gocheckyourself.org`)
- **Pre-Registration Digest (Sealed Before Computation):** `SHA-256 = 42f9233eed3a0cd63e030e2a54dd430d2988b0ff522b0d9a6b78738e6bec7e47` (recorded in `data/hodge_nonabelian_certificates.json` under `predictions_sha256`; sealed `2026-11-29T12:36:10Z`)

---

## 1. Pre-Registration and Independent Verification Lineage

Prior to executing any probe calculation or compiling any Lean proof for this study, four falsifiable quantitative prediction blocks (`P1`–`P4`, covering exact normalizers in $S_6 \times (\mathbb{Z}/m\mathbb{Z})^\times$, full $\operatorname{Aut}(X_m^4)$ subgroup obstructions, plurigenera and Reid–Tai age obstructions on $Z_{110,2}$, intermediate quotients and $X_m^2 \times X_m^2$ / $X_m^1 \times X_m^3$ splits, and Lean `4.34.1` `B3+` plus pure-stdlib verification) were sealed under `SHA-256 = 42f9233eed3a0cd63e030e2a54dd430d2988b0ff522b0d9a6b78738e6bec7e47`.

Every mathematical result in this bundle was generated offline from scratch without invoking Su-Jeong Kang (2016) or any external unverified table. Every exact integer, polynomial, HNF lattice, and finite-group certificate is archived in `data/hodge_nonabelian_certificates.json` (`SHA-256 = 1e8f97794ac0b4af01e43f23cc8db01a40cd376a0a3a8c05e6573a4a1eb66f15`) and replayed deterministically using pure Python 3 standard library arithmetic and standalone zero-Mathlib Lean `4.34.1`.

Both confirmed predictions (`P1.1`, `P1.2b`, `P2.1`, `P3.1` on `W_114`, `P4.1–P4.2`) and the refutation of `P1.2a` on `W_110_1` alongside the decisive closure of `m = 110` via the intermediate $S_5$ conic-bundle quotient $Z''$ (`hurwitz_surplus/r = -50`) are reported verbatim in `MANUSCRIPT.md` Section 6.

---

## 2. Companion Deposit Lineage

This deposit continues three published deposits in the same series:

- **`gcy-p74-hodge-fermat-delsarte-cm-v1`** (`https://doi.org/10.5281/zenodo.24626067`; version DOI `10.5281/zenodo.24633821`, 2026) — establishes the framework of Lean-certified unimodular length-6 Hodge reductions (`Z_idx = 1`) reducing all even dimensions $X_m^{2r}$ to the fourfold $X_m^4$.
- **`gcy-p80-hodge-even-fermat-v1`** (`https://doi.org/10.5281/zenodo.24641541`, 2026) — closes `70 / 74` even-degree Fermat fourfolds $X_m^4$ in `[4, 150]` without Kang (2016), leaving `{70, 110, 114, 140}` open, and proves that all `8` Bucket-4 gap classes in `W_70`, `W_110`, and `W_114` (extending through `m = 210` and `m = 220`) bypass all `840` Shioda–Katsura trees in Buckets `0`–`3`.
- **`gcy-p82-hodge-fermat-70-140-uniruled-v1`** (`https://doi.org/10.5281/zenodo.24653022`, Concept DOI `10.5281/zenodo.24653021`, 2026) — closes `m = 70` and `m = 140` via twisted-cubic uniruledness on $Y_{W_{70}}$ (`70 / 74` to `72 / 74`, plus `m = 210` `W_70`), and certifies abelian and diagonal four-mechanism obstructions on `m = 110` and `m = 114`. The present deposit takes over from that `72 / 74` baseline, attacks `m = 110` and `m = 114` across the full non-abelian automorphism group $\operatorname{Aut}(X_m^4)$, closes `m = 110` (`72 / 74` to `73 / 74`) plus `m = 220` and (pairing with Miranda–Movasati–Rufino–Villaflor `arXiv:2609.27301` without Kang 2016) all even dimensions $X_{110}^{2r}, X_{55}^{2r}$, and proves the all-subgroup $h^{4,0} \ge 1$ obstruction on `m = 114`.

---

## 3. Attribution (Shoulders of Giants)

This work relies directly on the algebraic geometry, Hodge theory, singularity theory, finite-group representation theory, and formal verification foundations created by:

- **W. V. D. Hodge (1950)** — formulation of the Hodge Conjecture on smooth projective complex varieties.
- **S. Lefschetz (1924)** — the Lefschetz `(1,1)` theorem on algebraic divisor classes.
- **A. Grothendieck (1969)** — foundational framework of motives and standard conjectures on algebraic cycles.
- **H. Hironaka (1964)** — resolution of singularities in characteristic zero.
- **P. Deligne (1971, 1974, 1982, 2000)** — mixed Hodge theory and purity of quotient cohomology (`Théorie de Hodge II–III`), absolute Hodge cycles on abelian varieties, and the Clay Millennium Problem description of the Hodge Conjecture.
- **A. Conte and J. P. Murre (1978)** — proof of the rational Hodge Conjecture for all smooth projective uniruled complex fourfolds (`Math. Ann.` 238, 79–88).
- **Y. Miyaoka and S. Mori (1986)** — numerical criterion proving uniruledness from covering curves with $K \cdot C < 0$ (`Ann. of Math.` 124(1), 65–69).
- **J. Delsarte** and **T. Shioda & T. Katsura (1979)** — Delsarte hypersurface correspondences and inductive Shioda–Katsura Fermat cohomology decomposition.
- **T. Shioda (1979, 1982, 1986)**, **Z. Ran (1980/1981)**, and **N. Aoki (1983, 1987, 1991)** — arithmetic of Fermat varieties, distribution relations, $p$-standard algebraic cycles, and Shioda–Aoki cyclic quotient obstructions.
- **H. Yanai (1985)** — rank of CM-type (`Nagoya Math. J.` 97, 169–172).
- **M. Reid (1980, 1987)** and **Y.-S. Tai (1982)** — canonical and terminal quotient singularities and the Reid–Tai age criterion for holomorphic extension of pluricanonical forms.
- **S.-J. Kang (2016)**, **M. Miranda, H. Movasati, L. Rufino (L. Martelotte), & R. Villaflor (`arXiv:2609.27301`, 2026)**, **E. Markman (2025)**, **S. Floccari & L. Fu (2026)**, and **R. Jumagulov (2026)** — refined motivic dimensions, length-$\le 6$ Hodge character reductions (settling degree `55` in all even dimensions with Kang 2016), Weil-type algebraic cycles on abelian and hyperkähler varieties, and Fermat fourfold Hodge census bounds (note also Jumagulov's companion manuscript on even-degree exchange walls, whose full text remains to be compared for independent overlap on `m = 110/114`).
- **The Lean 4 team (`leanprover/lean4` `v4.34.1`)** — the Lean 4 theorem prover and standalone kernel environment replay infrastructure.
