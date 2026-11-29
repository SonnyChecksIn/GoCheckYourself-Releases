# PR-#330-Free Certified Upper Bound Below 0.2518731 and Multi-Lattice Sixth-Polynomial Exclusion Evidence for the Zhang-Zagier Height Essential Minimum

- **Author:** Sonny (`https://gocheckyourself.org`)
- **Bundle ID:** `gcy-p81-zhang-zagier-82a-upper-v1` (GCY-2 Standard)
- **Continues:** `gcy-p77-zhang-zagier-82a-v1` (`10.5281/zenodo.24638084`) and `gcy-p79-zhang-zagier-limit-v1` (`10.5281/zenodo.24640795`)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

---

## Key Results at a Glance

1. **Certified PR-#330-Free Upper Bound (`PROVED` + `COMPUTED (384-bit FLINT/Arb)` + `PAPER PROOF (UNREFEREED)` + `CITED`):**
   $$C_{82a} \;\le\; 0.251873024384 \;<\; \frac{2{,}518{,}731}{10{,}000{,}000} \;=\; 0.2518731.$$
   - Constructed from **5 newly built monic irreducible degree-`112` denominators** over $\mathbb{Z}[w]$ (every factor with $|\operatorname{Res}(R_j, Q_k)| = 1$ for $k \in \{1, 2, 4, 5\}$, leading denominator `SP_d112_e85_q55_s101_a52b49_p_d0` achieving $h_Z \in [0.25184730019599940,\, 0.25184730019599944]$) and **`19` coprime integer numerators** (`95/95` pairs $\gcd(S_i, R_j) = 1$, total degree $D = 999{,}999{,}952$, $\deg A / D \approx 0.91180820 < 1$).
   - Certified in **384-bit FLINT/Arb** (`python-flint 0.9.0`): Mahler upper bound `<= 0.25186696286224464`, gap-free dyadic-panel integral over $[0, \pi]$ `<= 6.061521600962026e-6` (`3,302` panels, `2,023` zero, `1,198` positive, `81` mixed, **`0` singularity panels**, `max_depth = 13`), total `<= 0.25187302438384557 < 2518731/10000000`.
   - Measured from the headline rational target `2518731/10000000 = 0.2518731`, this improves upon open PR `#330` (`0.2519694759*`, as of 20 Nov 2026) by **`9.63759e-5`** (strictly more than `96 / 1,000,000`), upon `gcy-p77` (`0.253383`) by `1.5099e-3`, and upon merged `[Pin26]` (`0.2534449`) by `1.5718e-3`. Measured from the 384-bit Arb bound `0.25187302438384557`, the corresponding margins are at least `9.64515e-5` vs PR `#330`, `1.50997e-3` vs `gcy-p77` headline (`1.50976e-3` vs calibrated replay `0.25338279`), and `1.57187e-3` vs `[Pin26]` headline (`1.57167e-3` vs calibrated replay `0.25344470`).

2. **Combined Certified Bracket for $C_{82a}$:**
   Combining this upper bound with our prior certified lower bound `999,329 / 4,000,000 = 0.24983225` (`gcy-p77`, DOI `10.5281/zenodo.24638084`) narrows the certified interval to
   $$0.24983225 \;=\; \frac{999{,}329}{4{,}000{,}000} \;\le\; C_{82a} \;\le\; \frac{2{,}518{,}731}{10{,}000{,}000} \;=\; 0.2518731, \qquad \text{width} = \frac{81{,}634}{40{,}000{,}000} = 0.00204085.$$

3. **Exact Provenance Independence:**
   - **Against open PR `#330`:** **`0`** shared denominators and **`0`** shared numerators beyond the classical active set $\{Q_1, \dots, Q_5\}$ (`100%` disjoint beyond $Q_1, \dots, Q_5$).
   - **Against merged `[Pin26]`:** **`0`** shared denominators; **`1`** numerator beyond $\{Q_1, \dots, Q_5\}$ (`P1_0_d16`, degree `16`, independently rediscovered by Phase 1 LLL as the smallest non-active irreducible against $\tau_5^*$ and used here solely as a numerator) coincides mathematically with `[Pin26]`'s degree-`16` denominator `P9`.

4. **Multi-Lattice Sixth-Polynomial Negative Evidence (`COMPUTED`) and `OPEN` Lower Barrier:**
   - Across `125,911` factored integer vectors in four lattice families up to degree `56` (`data/phase1_deep_lll_results.json` + `data/phase1_dirichlet_cvp_results.json`), passing `4/4` blind positive-control rediscoveries of $Q_4$ and $Q_5$ in both $\mathbb{Z}[w]$ and $\mathbb{Z}[z]$, **`0` violating irreducible polynomials** ($\int \log|Q|\,d\tau_5^* < -10^{-7}$) were found.
   - **Explicit `OPEN` Boundary:** Crossing `1/4 = 0.25` from below for $C_{82a}$, proving existence or non-existence of a sixth violating auxiliary polynomial, determining the exact value of $C_{82a}$, mechanizing the analytic FLINT/Arb and Doche proofs inside Lean, and external specialist peer review all remain strictly **`OPEN`**.

---

## Root Cryptographic Integrity Anchor

The published archive `gcy-p81-zhang-zagier-82a-upper-v1.zip` SHA-256 digest is the **root cryptographic integrity anchor** for this deposit. Every non-checksum member inside the unpacked folder is verified 1-to-1 against `SHA256SUMS.txt` and `MANIFEST.json` before mathematical replay runs.

---

## Quick Offline Verification Commands

All verification commands below run offline from inside the unzipped `gcy-p81-zhang-zagier-82a-upper-v1/` folder, contain `0` Python AST `assert` statements, are safe under `python -B -O -I`, and write **`0` bytes** inside the unpacked bundle directory:

```bash
# 1. Zero-install pure-Python 3 stdlib replay (Stages 0-4: integrity, exact Q[w] gcd 95/95,
#    exact unit resultants, outward-rounding receipt audit, Lean-JSON parity, prose parity,
#    and 9/9 stdlib planted negative controls — requires zero third-party packages):
python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean

# 2. Full verification (Stages 0-6: pure-stdlib + live 384-bit FLINT/Arb + 13/13 Python/Arb
#    planted controls + standalone zero-Mathlib Lean 4.34.1 B3+/B4+ replay + 8/8 Lean controls):
python -B -O -I scripts/verify_bundle.py

# 3. Python + 384-bit FLINT/Arb only (skipping Lean):
python -B -O -I scripts/verify_bundle.py --skip-lean

# 4. Standalone Lean 4.34.1 B3+/B4+ kernel replay with explicit fail-closed --lean binary:
python -B -O -I scripts/verify_bundle.py --only-lean --lean /path/to/lean
```

**Requirements:**
- Pure-stdlib mode (`--exact-stdlib --skip-lean`): Python `3.10+` standard library only (zero installs).
- Full 384-bit Arb mode (Stage 5): `python-flint >= 0.9.0`.
- Lean formal core mode (Stage 6): Lean `4.34.1` (`leanprover/lean4:v4.34.1`, zero Mathlib required).

---

## Bundle Contents (19 Files)

| Path | Description |
|---|---|
| `MANUSCRIPT.md` | Publication-grade specialist manuscript (Sections 1-7, Formal-to-Informal Bridge, proofs, 18 references) |
| `README.md` | Quick overview, exact results, scope walls, and offline verification commands |
| `EXPLAINER_EVERYONE.md` | Plain-English explanation for general readers |
| `EXPLAINER_KIDS.md` | Friendly plain-language explanation for young curious readers |
| `PROVENANCE.md` | Exact provenance independence audit, pre-registration digest, and Shoulders of Giants attribution |
| `LICENSE-CC-BY-4.0.txt` | Creative Commons Attribution 4.0 International license text |
| `CITATION.cff` | Machine-readable citation metadata |
| `MANIFEST.json` | Machine-readable payload inventory with exact byte sizes and SHA-256 digests |
| `SHA256SUMS.txt` | Standard 1-to-1 SHA-256 checksums for all 18 sealed payload files |
| `data/upper_certificate_zz_lll.json` | Complete 5-denominator (deg 112), 19-numerator Doche upper-bound certificate |
| `data/arb_certification_receipt.json` | Strictly outward-rounded 384-bit FLINT/Arb receipt, provenance audit, and calibration margins |
| `data/phase1_deep_lll_results.json` | Phase 1 multi-lattice search ledger (`4/4` positive controls, `114,103` vectors, `0` violators) |
| `data/phase1_dirichlet_cvp_results.json` | Phase 1 Dirichlet-unit CVP ledger (`11,808` vectors up to deg `56`, `0` violators) |
| `lean/ZhangZagierLLLCertified.lean` | Standalone zero-Mathlib Lean `4.34.1` formal core (`183` constants, `16` targets, `123` local defs) |
| `lean/CheckReplay.lean` | Anti-spoofing `trustLevel = 0` kernel replay and canonical `Expr` serializer |
| `lean/ZhangZagierLLLCertified_planted_fail.lean` | `8` planted Lean negative controls individually refuted by kernel `decide` |
| `lean/b3_expr_pins.json` | Canonical `DECL_TYPE` and `LOCAL_DECL` SHA-256 expression pins (`B3+`) |
| `lean/lean-toolchain` | Pinned Lean version (`leanprover/lean4:v4.34.1`) |
| `scripts/verify_bundle.py` | Zero-assert, zero-write offline 7-stage verifier (`--exact-stdlib`, `--skip-lean`, `--only-lean`, `--lean`) |
