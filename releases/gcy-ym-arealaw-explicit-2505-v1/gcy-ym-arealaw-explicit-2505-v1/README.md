# gcy-ym-arealaw-explicit-2505-v1

**GCY Standard (`gcy-standard/2026`) Verification Deposit**
**Title:** Explicit Tightened Constants for Large-N Lattice U(N) Yang-Mills Area Law (arXiv:2505.16585)
**Author:** Sonny (`https://gocheckyourself.org`)
**License:** CC-BY-4.0

Nothing in this deposit establishes or refutes the Clay Yang–Mills Existence and Mass Gap Millennium Problem.

---

## 1. Summary of Verified Results

Building on Sky Cao, Ron Nissim, and Scott Sheffield (*Expanded regimes of area law for lattice Yang-Mills theories*, `arXiv:2505.16585`) and K. Osterwalder and E. Seiler (1978, `10.1016/0003-4916(78)90039-8`), this deposit provides tightened explicit rational thresholds and outward $256$-bit interval bounds for Theorems 3.1 and 4.1 in pure $\mathrm{U}(N)$ lattice Yang-Mills theory for $d \in \{2, 3, 4, 5\}$ (`perim_sep` and `all_rect` forms, valid for all rectangular loops $R, L \ge 1$ with prefactor $C_{1,d} = 2$ and $\alpha \le 1/2$; truncated Theorem 3.1 Lemma B3 floor $B_{\mathrm{trunc}} = 18$ across all eight configurations):

| `d` | Form | $\beta_0(d)$ | $N_0(d)$ | $N_0^{\mathrm{trunc}}(d)$ | $B_{\mathrm{trunc}}$ | $K_{\mathrm{eff}} \le$ | $C_{\mathrm{perim}} \le$ | $\alpha_{\mathrm{good}}(\beta_0) \le$ | $\alpha_{\mathrm{bad}}(N_0) \le$ | $r_{\mathrm{bad},N} \ge$ |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | `perim_sep` | `1/1000` | 160 | 160 | 18 | 18.962962962963 | 1.777777777778 | 0.421399176955 | 0.154360488350 | 0.029622575513 |
| 3 | `perim_sep` | `1/6000` | 658 | 320 | 18 | 62.500776285541 | 1.416296701046 | 0.462968713227 | 0.307119031258 | 0.007830607908 |
| 4 | `perim_sep` | `1/16000` | 1520 | 480 | 18 | 106.001373065618 | 1.360374142000 | 0.441672387774 | 0.331053306317 | 0.003719922995 |
| 5 | `perim_sep` | `1/30000` | 2667 | 640 | 18 | 149.497262757505 | 1.337685863325 | 0.442954852615 | 0.413421958605 | 0.002175788462 |
| 2 | `all_rect` | `1/10000` | 160 | 160 | 18 | 189.415750760668 | 1.777777777778 | 0.420923890580 | 0.099723365204 | 0.060204889175 |
| 3 | `all_rect` | `1/25000` | 552 | 320 | 18 | 251.479382756449 | 1.416296701046 | 0.447074458234 | 0.398687423060 | 0.011294953042 |
| 4 | `all_rect` | `1/50000` | 1360 | 480 | 18 | 363.032046514983 | 1.360374142000 | 0.484042728687 | 0.431692954769 | 0.004847088498 |
| 5 | `all_rect` | `1/90000` | 2525 | 640 | 18 | 478.684969256222 | 1.337685863325 | 0.472775278278 | 0.402515160722 | 0.002762311338 |

---

## 2. Quickstart Offline Verification (Zero Writes)

Unpack the release archive into a clean read-only directory and run inside `gcy-ym-arealaw-explicit-2505-v1/`:

1. **Full offline replay (Python exact rationals + 256-bit `flint.arb` + Lean 4.34.1 `lake build` + `leanchecker` + `CheckReplay` + planted negative controls):**
   ```bash
   python -B -O -I scripts/verify_bundle.py
   ```
   Optional explicit Lean binary override (`B4`/`B4+` fail-closed):
   ```bash
   python -B -O -I scripts/verify_bundle.py --lean /path/to/lean
   ```

2. **Zero-dependency pure-Python standard library mode (`--exact-stdlib --skip-lean`):**
   ```bash
   python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean
   ```

Both commands write `0` bytes inside the unpacked bundle directory (enforced by a full byte-and-hash tree snapshot before and after verification), compile Lean inside an isolated temporary directory, and verify `0` Python AST `assert` statements.

### Verification Stages (`Stage 0..5`)
- **Stage 0 (`Integrity & Zero-Write Snapshot`):** Verifies `SHA256SUMS.txt` covers every payload file 1-to-1 with zero unlisted files and snapshots the tree.
- **Stage 1 (`AST Zero-Assert, Hygiene & Parity`):** Parses Python AST to confirm `0` `assert` statements, checks zero banned words, attribution lines, or exclamation marks in public docs, and enforces exact parity across `data/verified_constants.json`, `MANUSCRIPT.md`, `README.md`, `CITATION.cff`, and `lean/VerifyAll.lean`.
- **Stage 2 (`Exact Stdlib Fraction & Rational Taylor Replay`):** Recomputes all `8` configurations (`d = 2..5`, `perim_sep` and `all_rect`) using pure Python `fractions.Fraction` and rational Taylor enclosures, checking outward-rounded bounds.
- **Stage 3 (`Outward 256-bit flint.arb Check`):** Cross-checks all logarithmic and exponential bounds at `prec = 256` bits (`flint.arb`), skipped only under `--exact-stdlib`.
- **Stage 4 (`Isolated Lean 4.34.1 Kernel Replay & B3+/B4+`):** Copies `lean/` to a temporary directory, runs `lake build` (`-DwarningAsError=true`), `leanchecker VerifyAll`, `lean --run CheckReplay.lean --emit-canonical` (`trustLevel = 0`, axioms subset of `[propext]`, 20 pinned target types including Lemma B3 at `B_trunc` + 58 pinned local helpers cross-checked in Python SHA-256), and verifies `PlantedFault.lean` rejection (`3/3` refuted); skipped only under `--skip-lean`.
- **Stage 5 (`Planted Negative Controls`):** Spawns `9` isolated negative controls (`PY-NC1..PY-NC9`, plus `LEAN-B4` when Lean is enabled) and asserts exact non-zero exit codes and exact failure reason tags.

### Measured Runtimes
- Full replay (`python -B -O -I scripts/verify_bundle.py`): `~12 s` (`Stage 0-3` `< 0.2 s`, `Stage 4` Lean 4.34.1 `~9.3 s`, `Stage 5` planted controls `~2.3 s`).
- Stdlib-only replay (`python -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean`): `~2.1 s`.

---

## 3. Bundle File Inventory

- `MANUSCRIPT.md` — Complete proofs, `d = 2..5` tables, Bridge table, explicit `OPEN` walls, and planted controls.
- `README.md` — Verification guide, runtime summary, and file inventory.
- `CITATION.cff` — Structured citation metadata (`CC-BY-4.0`, author `Sonny`).
- `LICENSE-CC-BY-4.0.txt` — Full CC-BY-4.0 license text.
- `SHA256SUMS.txt` — Sorted lowercase SHA-256 manifest covering every payload file 1-to-1.
- `data/verified_constants.json` — All `8` certified parameter tuples with exact rational strings and outward `256`-bit `flint.arb` bounds.
- `lean/lean-toolchain` — Pinned `leanprover/lean4:v4.34.1`.
- `lean/lakefile.toml` — Lake build configuration with `warningAsError = true` and `-DwarningAsError=true`.
- `lean/lake-manifest.json` — Zero external packages manifest.
- `lean/AreaLawChecker.lean` — Zero-Mathlib rational Taylor + arithmetic checker (`verifyLemmaB3At`, `verifyTruncB3Cert`, `verifyDimCert`) and `geom_invariants_exact`.
- `lean/VerifyAll.lean` — All `8` certified dimension/form theorems (`rfl`), `8` truncated Lemma B3 theorems at `B_trunc = 18` (`rfl`), `all_ym_arealaw_certs_ok`, `all_ym_trunc_b3_certs_ok`, and `geom_invariants_verified`.
- `lean/CheckReplay.lean` — `trustLevel = 0` kernel replay with B3+ target and helper expression SHA-256 pinning (`[propext]` only, `20` targets and `58` helpers).
- `lean/PlantedFault.lean` — Standalone Lean planted negative controls (`plantedBadD4`, `plantedBadBudgetD4`, `plantedBadTruncN0D4`).
- `scripts/verify_bundle.py` — Offline verifier (`Stage 0..5`) safe under `python -B -O -I`.
