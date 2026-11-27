# Computer-Assisted Arb Certification of 34 Planar Three-Body Periodic Orbits, Exact Broken-Geodesic Morse Indices, and Conditional KAM Twist Diagnostics

- **Author:** Sonny
- **Archive ID & Version:** `gcy-3body-orbits-v1` (Version `1.0.0`, `2026-11-27`, `GCY-2` Standard)
- **AMS / MSC Classification:** `70F07`, `37J40`, `65G20`
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

## Headline Verified Summary

- **Periodic orbit existence & distinctness (`PROVED`, 256/384-bit Arb):** `34/35` planar Newtonian three-body orbit boxes pass multiple-shooting Krawczyk contraction with $(v_x, v_y, T)$ boxes strictly contained inside their published rational boxes (`31/32` equal-mass + `3/3` unequal-mass with $m_3 \in \{3/2, 31/16, 97/80\}$), proving **at least 32 pairwise distinct certified orbits** (**at least 29** equal-mass via Proposition 33 disjoint $Q = T^2|H|^3$ intervals across `465` pairs with minimum disjoint gap $> 0.04615$, plus `3` unequal-mass; `yin-yang-I` and `yin-yang-II` duplicate pairs overlap).
- **Exact broken-geodesic Morse indices (`PROVED`, 256/384-bit Arb):** **`34/34`** certified via Wirtinger-safe segment grouping and Rump global congruence [11] (`15/15` exact archival baseline matches in both `plus` and `minus` sectors + **`19` new**, including unequal-mass `3/2`: `10 = 5 + 5`, `31/16`: `9 = 4 + 5`, and **`97/80` `moth I`: `10 = 5 + 5`**).
- **Linear stability & order-4 non-resonance (`PROVED`, 256/384-bit Arb):** **`32/34`** rigorously decided (`23/23` baseline agreements, `0` conflicts, `9/9` newly certified in Arb relative to our internal baseline: `#29, #67, #87` from Hristov–Hristova–Tanikawa's 971-orbit numerical stability study certified **`stable`** at 384-bit; `#27–#32` from Hristov et al. 2023 and Hristov–Hristova 2024 certified **`unstable`**). All `34` certified orbits satisfy $0 \in M(B)^T \Omega M(B) - \Omega$, $1 \in \det M(B)$, midpoint symplecticity $\le 7.53 \times 10^{-35}$, and $|\det M_{\mathrm{mid}} - 1| \le 4.53 \times 10^{-36}$. Order-4 linear non-resonance is **`PROVED`** directly from rigorous Arb monodromy cosine boxes (`figure-eight` $\ge 0.052915$, `moth I` $\ge 0.093224$, `97/80` $\ge 0.0930635$).
- **Independent Cartesian Darboux KAM twist cross-check (`COMPUTED` jet / `CONDITIONAL` tori / `OPEN` torus size & Arnold diffusion):** Exact Newtonian Kepler homogeneity scaling ($\alpha = 1.0045285301760982$) maps `figure-eight` SD $\det D/(2\pi)^2 = -15.303079316589$ to `-15.372380` inside Kapela–Simó (2017, p. 14) `[-15.373, -15.372]`; equal-mass `moth I` gives `-1230.088593134349` and `97/80` `moth I` gives `-232948.9002299600` (`112/112` non-structural divisors $> 10^{-10}$). Because the point-polished Darboux jet has no $C^3$ Picard jet remainder balls (`symplectic_contains_zero`, `quadratic_removed_contains_zero`, and `det_D_imag_contains_zero` are `False` on `figure-eight` and `97/80`, and `twist_symmetry_d01_eq_d10` is `False` on `figure-eight`), the Darboux twist boxes are disclosed as **`COMPUTED`** numerical cross-checks (NOT rigorous symplectic enclosures). Invariant 2-tori existence stays `CONDITIONAL` on classical KAM; torus size and Arnold diffusion stay strictly `OPEN`.
- **Two honest limits (`FAIL` and `UNDETERMINED`):**
  1. `#10 butterfly-IV` ($r_{\min} = 2.869 \times 10^{-5}$) is `FAIL` under unregularized Cartesian Krawczyk contraction ($\theta = 7.88 \times 10^{16}$) and requires Levi-Civita / Sundman regularization.
  2. `yin-yang-II` (`#15`/`#16`) certified existence, clearance ($> 1.895 \times 10^{-4}$), and exact Morse index `53 = 26 + 27`, while linear stability remained `UNDETERMINED` at 384-bit (`3a`: `c1_mid = 0.9999999972`, $1 - c_1 \approx 2.84 \times 10^{-9}$, box `[0.999999496, 1.000000498]`; `3b`: `c1_mid = 0.9999999944`, $1 - c_1 \approx 5.64 \times 10^{-9}$, box `[0.99994617, 1.0000538]`; not converged at $10^{-9}$).
- **Standalone zero-Mathlib Lean `4.34.1` core:** `PROVED (paper + 256/384-bit Arb) + Lean-checked algebraic/symplectic/index core` — `40/40` pinned canonical `Expr` theorem types (including integer Krawczyk analogues, rational-$m_3$ conservation & energy cancellation, and stated archival twist-bound sign checks) and `29/29` pinned local helper definitions across `322` local constants (`trustLevel = 0`, `-DwarningAsError=true`, `0 Classical.choice`, `0 sorry`, `0 native_decide`; `3` `axioms = []`, `3` `[propext]`, `34` `[Quot.sound, propext]`), plus `6/6` planted Lean fails refuted by kernel `decide`.

## Cryptographic Integrity Anchor

The **published archive SHA-256** (published with the Zenodo deposit and binding `SHA256SUMS.txt` of the sealed release) is the root cryptographic integrity anchor: anyone modifying a local unpacked copy can also edit `scripts/verify_bundle.py`. Stage 3 parity checks catch unintentional drift across local files, while `lean/CheckReplay.lean` enforces `trustLevel = 0` kernel replay with cryptographically pinned theorem types (`40/40`) and transitive local helper definitions (`29/29`).

## One-Command Offline Verification

Requires Python 3 with `python-flint` (Arb) and standalone zero-Mathlib Lean `4.34.1`. Writes `0` bytes inside the unpacked directory; contains `0` Python AST `assert` statements. From inside the unpacked `gcy-3body-orbits-v1/` directory, run:

```bash
python -O -I scripts/verify_bundle.py
```

Default run scope: Stage 0 (manifest & SHA-256), Stage 1 (complete 35-orbit + Prop 33 + monodromy order-4 non-resonance + 3-KAM + 4-flag diagnostics + Kepler scaling + unified `NC01`–`NC12` audit), Stage 2 (live 256-bit Arb single-shooting `M=1, ord=32` Krawczyk + Morse replay on `figure-eight` plus live $C^1$ monodromy replays on `masses-1-1-97-80`, `moth-I`, and `masses-1-1-3-2`), Stage 3 (full parity), Stage 4 (unified `12/12` live planted Python/Arb controls), and Stage 5 (exact semantic `version 4.34.1` check + binary SHA-256 print + `trustLevel = 0` Lean replay + `6/6` planted Lean refutations).

Additional modes:
- `python -I scripts/verify_bundle.py` — full verification without `-O`.
- `python -O -I scripts/verify_bundle.py --skip-lean` — full Python/Arb verification (Stages 0–4 including unified `12/12` planted controls) without invoking Lean.
- `python -O -I scripts/verify_bundle.py --lean /path/to/lean` (or `LEAN_BIN=/path/to/lean`) — pins the exact Lean `4.34.1` binary explicitly, prepends its directory to subprocess `PATH`, sets `LEAN_SYSROOT`, verifies exact semantic `version 4.34.1`, and fails closed (exit `1`, no fallback) if invalid.
- `--orbit <slug>` / `--recertify-all-orbits` / `--recertify-kam` — optional from-scratch re-certification modes using the bundled self-contained `scripts/three_body_arb_engine.py` (e.g., `--orbit figure-eight` replays the full stored `M=4, ord=36` certificate).

**Measured reference runtimes (full mode, 0 bytes written inside unpacked folder):** full Arb + Lean `4.34.1` (`python -O -I scripts/verify_bundle.py`) `213.99 s` (Stage 0: 0.13s, Stage 1: 0.01s, Stage 2: 61.89s, Stage 3: 0.02s, Stage 4: 66.99s, Stage 5: 84.12s); `python -I scripts/verify_bundle.py` `156.72 s`; `--skip-lean` `78.77 s`; B4+ stripped-`PATH` `--lean <path>` (full mode, no `--skip-controls`) `178.19 s`; bogus `--lean` fail-closed `0.43 s` (`exit 1`).

## Bundle Contents (`11` Files)

- `MANUSCRIPT.md` — Complete Celestial Mechanics manuscript with Claim Taxonomy, Honest Limits, 35-orbit Arb table, 3-orbit Cartesian Darboux KAM + 4-flag diagnostic tables, Formal-to-Informal Bridge (`40/40` Lean theorems), unified `NC01`–`NC12` controls, and `21` references.
- `README.md` — This overview, integrity anchor note, and offline verification instructions.
- `LICENSE-CC-BY-4.0.txt` — Creative Commons Attribution 4.0 International license text.
- `data/orbit_catalog_35.json` — Exact rational baseline boxes and prior-credit metadata for all `35` orbit candidates.
- `data/three_body_arb_certificates.json` — Complete RFC-8259-strict 256/384-bit Arb certificate bundle (`35` orbits with 45-digit certified boxes, Proposition 33 distinctness, `3` KAM checks with exact Kepler scaling and 4 diagnostic flags, unified `NC01`–`NC12` controls).
- `lean/ThreeBodyCertified.lean` — Standalone zero-Mathlib Lean `4.34.1` module (`322` constants, `40/40` pinned targets, `0 Classical.choice`).
- `lean/ThreeBodyCertified_planted_fail.lean` — `6` planted Lean negative controls exercising `ThreeBodyCertified`, all refuted by kernel `decide`.
- `lean/CheckReplay.lean` — Zero-Mathlib `trustLevel = 0` kernel-replay and canonical `Expr` type-and-helper SHA-256 pinning verifier (`40/40` targets, `29/29` helpers).
- `scripts/three_body_arb_engine.py` — Self-contained release copy of the 256/384-bit Arb validated Taylor + Picard–Lindelöf + Lohner QR + Krawczyk + Morse + Cartesian Darboux KAM engine (`0` AST `assert`s).
- `scripts/verify_bundle.py` — Standalone zero-`assert` offline verifier (`Stages 0–5`, B3+/B4+).
- `SHA256SUMS.txt` — Exact SHA-256 digests of the `10` sealed payload files above.
