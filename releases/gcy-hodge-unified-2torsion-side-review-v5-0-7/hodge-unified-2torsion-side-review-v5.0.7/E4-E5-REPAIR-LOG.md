# Historical Hodge v4 Technical Repair Log (Archived in `v5.0.7`) — Arithmetic Multiplicity Lattice E1/E2 Cyclicity, E4 Exact HNF, E5 Exact $P_{660}$, and Verifier Hygiene

> **Historical Archival Notice (`v5.0.7`, `HODGE-R15-07` / `HODGE-R16-02` / `HODGE-R17-B12-5` / `HODGE-R18-01`):** This document is preserved as the historical `v4` technical repair record (`2026-12-07T18:28Z`). The `side-review-pack-v4/` file digests in §1 and the direct script commands in §§2–3 (`verify_side_review.py --stdlib-only`, `verify_e1_e5_exact.py`) are **historical `v4` provenance records only**. In `v5.0.7`, every subordinate Python file refuses direct `__main__` execution with exit code 2 (`B13-R10.1`); active verification runs through the sole supported root entrypoint `python3 -B -O -I -S verify.py` (default certificate replay) and `python3 -B -O -I -S verify.py --replay-binary` (optional fast pure-stdlib binary-rank completeness replay). Startup hooks (`.pth`, `sitecustomize.py`, `usercustomize.py`) are only excluded when `-S` is given (with `-I`); missing `-I` or `-S` exits with code `3` and prints `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`. Preregistration chronology in `PREREG-EXTINCTION-PREDICTIONS.md` is author-recorded (no external timestamp). Current bundle digests are in `SHA256SUMS.txt` and `verify.py` (`PINNED_FILE_SHA256`).

- **Historical Date (UTC):** `2026-12-07T18:28Z`
- **Historical Directory:** `/home/sonny/gcy/horizon-work/2026-12-07-bridges/side-review-pack-v4/`
- **Historical Arithmetic Engine:** Exact integer arithmetic via `python-flint 0.9.0` (`/home/sonny/gcy/.venv/bin/python`) and pure-Python stdlib (`/usr/bin/python3`). Zero floating-point arithmetic, zero `assert` statements (`require()` throughout).
- **Sealed Preregistration Anchor (untouched, verified pre-run and post-run; chronology author-recorded, no external timestamp):**
  - `PREREG-EXTINCTION-PREDICTIONS.md` SHA-256 = `f64cce688f8ef26fdeb3fc975aaf37bcd1b8d39a22ceff31471c7e4bdaba81b2` (`OK` before and after every script run).

---

## 1. File Manifest & SHA-256 Digests (`side-review-pack-v4/`)

| File | Origin | SHA-256 |
|---|---|---|
| `PREREG-EXTINCTION-PREDICTIONS.md` | Verbatim copy from `side-review-pack-v2/` | `f64cce688f8ef26fdeb3fc975aaf37bcd1b8d39a22ceff31471c7e4bdaba81b2` |
| `PREREG-EXTINCTION-PREDICTIONS.sha256` | Verbatim copy from `side-review-pack-v2/` | `1780c672ba587b0800bcbdee9abe9128ec07ec912493634cfee3a896e32695af` |
| `cert_2w110_in_S110.json` | Verbatim copy from `side-review-pack-v2/` | `1ef9e62b05bfadf89da9425d021494c7585946d890ed306db00f020b3de61201` |
| `dual_f2_certificates.json` | Verbatim copy from `side-review-pack-v2/` | `1f223bf4fa91cf37ff8a81b8d7df9002774c1e26dc3253de5c8e234a8b0825ef` |
| `verify_side_review.py` | Upgraded v4 verifier | `a40f17898b8121ca8055eaf390782653772476cc6e1d8500684edeeed7b1d5b1` |
| `verify_e1_e5_exact.py` | New exact FLINT HNF/SNF E1–E5 verifier | `44490ab90ee35b50c3d57a692956fdfdc993ff49a71cd95f0789e256ea4e4e31` |
| `p660_exact_certificates.json` | Generated exact E5/$P_{660}$ certificate bundle (`117,266` bytes) | `1b5744f36d89238481e01a5bf27e090f52dfe0043522feb9ba2a303b77a23ca7` |

---

## 2. Verifier Hygiene & `verify_side_review.py` Replay (`COMPUTED`)

Upgrades over v2/v3:
1. Replaced every `assert` statement with `require(cond, msg)` (safe under `-O` optimization). AST audit confirms `0` `ast.Assert` nodes, `0` float literals, and `0` hardcoded `/home/` paths in both `verify_side_review.py` and `verify_e1_e5_exact.py`.
2. Resolved all file paths via `Path(__file__).resolve().parent`.
3. Pinned all 11 entries in `dual_f2_certificates.json` explicitly by key, degree, and exact tuple against:
   - `W_70 = (1, 20, 24, 42, 61, 62)` at `d = 70, 140, 210`
   - `W_110 = (1, 31, 55, 71, 81, 91)` at `d = 110, 220, 330, 440, 550, 660`
   - `W_114 = (1, 7, 78, 79, 86, 91)` at `d = 114, 228`
   and pinned `cert_2w110_in_S110.json` directly against `W_110` at `d = 110`.
4. Added explicit `d = 2, 3` triviality checks (`T(L_2) = T(L_3) = {}`), source cyclicity checks on `d in {35, 44, 55, 57, 76}`, pre-run and post-run `PREREG-EXTINCTION-PREDICTIONS.md` SHA-256 verification, and pure-stdlib verification of all upper (`2v in L_q`, `2u_prim in L_660`) and lower ($\mathbb{F}_2$ dual) certificates in `p660_exact_certificates.json`.

Historical `v4` replay commands & outcomes (superseded in `v5.0.7` by `python3 -B -O -I -S verify.py` and `python3 -B -O -I -S verify.py --replay-binary`; direct subordinate execution is refused with exit 2):
- *(Historical v4)* `/usr/bin/python3 -B -O -I verify_side_review.py --stdlib-only` -> **EXIT 0 (`ALL_SIDE_REVIEW_V4_CHECKS_PASS`)**: verified PREREG pre/post SHA-256, 33-term `2*W_110 in S_tilde_110`, all 11 pinned duals, and all 4 source basis lifts + `u_prim` upper/lower certs in `p660_exact_certificates.json`.
- *(Historical v4)* `/home/sonny/gcy/.venv/bin/python -B -O verify_side_review.py` -> **EXIT 0 (`ALL_SIDE_REVIEW_V4_CHECKS_PASS`)**: all stdlib checks plus planted 3-torsion/4-torsion/integral/non-$\mathbb{Q}$ controls, `d = 2, 3` triviality, exhaustive `d = 4..120 + {140, 210, 220, 228}` scan (`0` odd/4-torsion, `0` composite OLD-vs-FIXED diffs, `28` odd-prime diffs), `d = 140` elimination, `33->66` and `39->78` non-injectivity, and all named wall equivalences & lifts.

---

## 3. Historical Exact `verify_e1_e5_exact.py` Results & Timings (`COMPUTED`, Archived Receipt)

Historical `v4` command (direct execution refused with exit 2 in `v5.0.7`; archived receipt in `verify_e1_e5_exact.out`): `/home/sonny/gcy/.venv/bin/python -B -O verify_e1_e5_exact.py`
Result: **EXIT 0 (`ALL_E1_E5_EXACT_V4_CHECKS_PASS`)**, total elapsed **`296.360s`** *(replayed receipt `verify_e1_e5_exact.out`: `394.559s`)*.

### E1 — Doubling Survival for $3p$ (`3.774s`, HIT)
Explicit source cyclicity (`T(L_d) == {2: 1}` and `rk(S_d) == rk(L_d)`) verified before testing doubling via exact FLINT HNF membership (`H_aug == H`) and verifying `2*J_2(w) in L_{2d}`:
- Prior/observed: `33 -> 66` (`p=11`) and `39 -> 78` (`p=13`): `T(L_{2d}) = {}`, `HNF-extinguished = True`.
- Prior/observed: `51 -> 102` (`p=17`) and `57 -> 114` (`p=19`): `T(L_{2d}) = {2: 1}`, `HNF-extinguished = False`.
- **Preregistered ($p \in \{23, 29, 31, 37\}$):** `69 -> 138`, `87 -> 174`, `93 -> 186`, `111 -> 222` all have `T(L_d) = T(L_{2d}) = {2: 1}` and `HNF-extinguished = False` (**4/4 HIT**).

### E2 — Doubling Survival for $4p$ (`0.677s`, HIT)
Explicit source cyclicity (`T(L_d) == {2: 1}`) verified before exact HNF doubling test:
- **Preregistered ($p \in \{11, 13, 17, 19\}$):** `44 -> 88`, `52 -> 104`, `68 -> 136`, `76 -> 152` all have `T(L_d) = T(L_{2d}) = {2: 1}` and `HNF-extinguished = False` (**4/4 HIT**).

### E3 — Exhaustive Scan $d \in [121, 200]$ (`23.152s`, HIT)
- `80/80` degrees verified by exact FLINT SNF: `0` Kubert–Sinnott mismatches, `0` rank mismatches (`rk(S_d) == rk(L_d)`), `0` odd-prime or $4$-torsion.
- Torsion distribution across `[121, 200]`: `{}` (`42` degrees), `{2: 1}` (`36` degrees), `{2: 2}` (`2` degrees).

### E4 — Exact FLINT HNF Extinction Membership (`117.867s`, HIT on both restricted test & full preregistered scope)
Every `(d, k)` test uses **exact FLINT HNF membership** (`HNF(H_D + [J_k(w)]) == H_D`) and verifies `2*J_k(w) in L_D` (zero uncertified $\mathbb{F}_2$ shortcuts; immune to $4$-torsion false positives):
- **Restricted falsification test ($d \in [33, 60]$, $k \in \{2, 3, 4, 5, 6\}$):**
  - `8` surviving degrees (`33, 35, 39, 44, 51, 52, 55, 57`), all cyclic `T(L_d) == {2: 1}`.
  - `d = 33, 39`: HNF-extinguished at `k in {2, 4, 6}`.
  - `d = 35, 44, 51, 52, 55, 57`: HNF-extinguished at `k = {}` (survive all `k = 2..6`).
  - Composite-only extinctions (`4` without `2`, or `6` without `2, 3`): **`0`**.
- **Full preregistered scope ($d \in [33, 95]$, $k \in \{2, 3, 4, 5\}$, up to $D = 475$):**
  - `21` surviving degrees (`33, 35, 39, 44, 51, 52, 55, 57, 65, 68, 69, 70, 76, 77, 85, 87, 88, 91, 92, 93, 95`), **all 21 cyclic** `T(L_d) == {2: 1}` (`0` non-cyclic degrees in `[33, 95]`).
  - `d = 33, 39`: HNF-extinguished at `k in {2, 4}`.
  - All other `19` surviving degrees (`35, 44, 51, 52, 55, 57, 65, 68, 69, 70, 76, 77, 85, 87, 88, 91, 92, 93, 95`): HNF-extinguished at `k = {}` (survive every `k in {2, 3, 4, 5}`).
  - Composite-only extinctions (`4` without `2`): **`0`**.

### E5 — Exact Primitive Quotient $P_{660}$ via All Four Maximal Proper Divisors (`150.888s`, MISS preserved & certified)
Every proper divisor $q \mid 660$ ($2 \le q < 660$) divides at least one maximal proper divisor in $\{60, 132, 220, 330\}$, so by functoriality $J_{660/q} = J_{660/m} \circ J_{m/q}$ it suffices to sum the images of full torsion bases from $\{60, 132, 220, 330\}$ (with triviality at $d = 2, 3$ certified explicitly).

1. **Small-degree triviality:**
   - `d = 2`: `rk(S_2) = rk(L_2) = 1`, `T(L_2) = {}`.
   - `d = 3`: `rk(S_3) = rk(L_3) = 1`, `T(L_3) = {}`.
2. **Full certified torsion bases on all four maximal proper divisors of `660`:**
   - `q = 60` (`mult = 11`, `0.004s`): `rk(L_60) = 51`, `T(L_60) = {}` (`0` basis vectors).
   - `q = 132` (`mult = 5`, `0.089s`): `rk(L_132) = 111`, `T(L_132) = {2: 1}` -> adjoining `1` basis vector collapses `T -> {}`; upper cert `2v in L_132` (`53` terms, `max |c| = 4`), lower $\mathbb{F}_2$ dual (`12` ones).
   - `q = 220` (`mult = 3`, `1.817s`): `rk(L_220) = 179`, `T(L_220) = {2: 2}` -> adjoining `2` basis vectors collapses `T -> {}`; upper certs (`109` terms `max |c| = 18`; `103` terms `max |c| = 10`), dual-basis $\mathbb{F}_2$ functionals (`20` and `46` ones).
   - `q = 330` (`mult = 2`, `9.345s`): `rk(L_330) = 289`, `T(L_330) = {2: 1}` -> adjoining `1` basis vector collapses `T -> {}`; upper cert (`121` terms, `max |c| = 4`), lower $\mathbb{F}_2$ dual (`98` ones).
3. **Target $L_{660}$ & exact quotient $P_{660}$:**
   - Exact FLINT HNF/SNF of $S_{660}$ and $L_{660}$ (`120.018s`): `rk(S_660) = rk(L_660) = 579`, `T(S_660) = {2: 7}`, `T(L_660) = {2: 3}`.
   - All `4` lifted source basis vectors (`132[0]`, `220[0]`, `220[1]`, `330[0]`) satisfy `2*lv in L_660` and `lv not in L_660` (each individually survives at `660`).
   - Exact FLINT HNF/SNF of $L_{660}^{\text{inh}} := L_{660} + \sum_{q \in \{60, 132, 220, 330\}} J_{660/q}(\text{basis}(T(L_q)))$ (`6.025s`): **`rk = 579`**, exact SNF torsion **`P_{660} = T(L_{660}^{\text{inh}}) = {2: 1}`**.
   - Therefore (`COMPUTED` + exact SNF): the inherited proper-divisor image has exact $\mathbb{F}_2$-dimension `2`, and the quotient $P_{660} = T(L_{660}) / \sum_{q \mid 660, q < 660} \operatorname{im}\overline{J}_{660/q} \cong \mathbb{Z}/2\mathbb{Z}$ has exact $\mathbb{F}_2$-dimension **`1`** (confirming the preregistered **E5 MISS** unconditionally; note "primitive" means nonzero in this algebraic quotient, with no canonical splitting and no geometric cohomology claim implied).
4. **Explicit $P_{660}$ representative & dual certificate (`p660_exact_certificates.json`, `7.950s`):**
   - `u_prim` (`55` nonzero entries in $\mathbb{Z}^{659}$): adjoining `u_prim` to $L_{660}^{\text{inh}}$ gives `rk = 579, T = {}` (complete saturation).
   - Upper certificate: `2 * u_prim` expressed as an exact integer combination of `342` generators of $L_{660}$ (`max |c| = 16`), verified in both FLINT and `--stdlib-only` modes.
   - Lower certificate: $\mathbb{F}_2$ dual functional `phi_prim` supported on `16` 1-based coordinates `[1, 89, 109, 131, 199, 221, 241, 329, 331, 419, 439, 461, 529, 551, 571, 659]`, vanishing mod 2 on ALL generators of $L_{660}$ AND on ALL `4` lifted maximal-proper-divisor torsion basis vectors, and evaluating to `1` on `u_prim`, verified in `v5.0.7` via `python3 -B -O -I -S verify.py` (historical `v4` invocation was `verify_side_review.py --stdlib-only`).
