# Erdős #128 (`253/10000`) Phase 2/3 Technical Audit Report (`gcy-erdos128-phase3-v1-rc10`)

- **Author:** Sonny (`Go Check Yourself`, `https://gocheckyourself.org`)
- **Date (UTC):** `2026-12-08T01:26:13Z` (`gcy-erdos128-phase3-v1-rc10`, version `1.0.0-rc10`, `DRAFT`)
- **Primary Result (`PROVED`):** Formal Lean `v4.36.0` verification of `Erdos128.phase3_certificate_valid : Host410CertNegHyp cert0253` and the unconditional zero-Mathlib theorem `Erdos128.erdos_128_sparse_half_253_10000`, establishing `e(G[S]) <= (253/10000) * n^2 = 0.0253 * n^2` (`10000 * orderedAdjPairs <= 506 * n * n`) for a `floor(n/2)`-vertex subset `S` in any finite triangle-free simple graph on `n` vertices — below the accepted `27/1024 = 0.0263671875` (Razborov 2022), while the sharp Erdős–Rousseau conjecture `1/50 = 0.0200` remains strictly **`OPEN`**.
- **Lean Source Tree (`COMPUTED`):** `lean_phase3/` (`156` files total: `154` `.lean` files + `lakefile.toml` + `lean-toolchain`; byte-identical to the `gcy-z13` verified snapshot pinned in `data/z13_source_sha256.txt`), `Init`-only (zero Mathlib, zero external Lake packages), `-DwarningAsError=true`, `module` header on line `1` across `154/154` `.lean` files (`@[expose] public section` on `153/153` non-root modules), computed offline metrics `91,056` total lines (`56,923,522` bytes) matching recorded totals in `multi_kernel_receipts.json`, max computed file length `4,455` lines (`lean_phase3/Erdos128/FastEval.lean`, `<= 10,000`), `0` occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or `Lean.ofReduceBool` outside comments/strings.

---

## 1. Phase 1 & Phase 2 Byte-Parity & Manifest Receipt (`COMPUTED`)

All `6` Phase 1 files and all `20` Phase 2 files (`19` `.lean` files + `lean-toolchain`) remain **100% byte-identical** inside `lean_phase3/` (both `sha256_p1 == sha256_p3` and `sha256_p2 == sha256_p3` parity, byte sizes, and live file digests verified). Exact byte counts and SHA-256 pairs are recorded in `data/byte_parity_receipt.json` and checked offline by `scripts/verify_phase3_offline.py` (`Stage 1a: 6/6`, `Stage 1b: 20/20`).

---

## 2. Mathematical & Engineering Architecture (`PROVED` & `COMPUTED`)

1. **Exact Integer-Scaled Certificate (`Cert0253.lean`, `CertFlagFams.lean`, `CertSquares0..7.lean`) (`PROVED`):**
   - Encoded from upstream flag-algebra certificate `cert_full_0253.json` (`48` blocks, `15` constraint multiplier groups, `13` localisers; `SCALE_D = 10^12`, `SCALE_V = 10^12`, `W_BLOCK = 20000`, `W_CONS = 10^24`, `W_LOC = 1`).
   - `Erdos128.cert0253_valid : CertDataValid cert0253` (`lean_phase3/Erdos128/Cert0253.lean`) is checked in-kernel with axioms `[propext, Quot.sound]`.
2. **`S_8` Sum Distinction & Algebraic Equivalence (`PROVED`):**
   - `cert0253` holds **`76` unpermuted certificate terms** (`48` blocks, `15` cons, `13` locs). Naive evaluation of `hostTotal8S8` sums each term across `8! = 40,320` permutations (`sumS8`, `3,064,320` permuted evaluations per host).
   - `FastEval.lean`, `CertQ*.lean`, `CertQAvg*.lean`, `FastEval2*.lean`, and `FastEval2EquivK.lean` factor out unused `(8 - m)!` slots, precompute verified `QMat` tries (`CertQ`) and host `(i, j, y)` tables, and prune `k = 4, 6` block buckets by degree sequence and edge count, proving exact algebraic equality:
     - `Erdos128.evalHostFast4_eq` (`FastEval2EquivK.lean`): `evalHostFast4 code = hostTotal8S8 cert0253 (hostAdj8 code)`
     - `Erdos128.hostTotal8S8_neg_of_evalHostFast4` (`FastEval2EquivK.lean`)
3. **Pure-Python Reference Audit (`data/step1_audit.json`) (`COMPUTED`):**
   - Upstream pre-certificate evaluation recorded `hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0` strictly for all `410/410` canonical hosts (`0..409`), alongside kernel negativity across all `410/410` hosts verified via `HostShard00..40.lean`:
     - **Upstream-recorded tightest extremum margin (not independently recomputed; negativity across all `410` hosts suffices for soundness):** `idx = 61`, `code = 14712832`, `hostTotal8S8 = -17467285841280182342287693270161726336` (`124`-bit magnitude; rational `-15162574515000158283235844852570943 / 700000000000000000000000000000000000000000`).
     - **Upstream-recorded most negative:** `idx = 380`, `code = 218271960`, `hostTotal8S8 = -114913513892029287957642281795589266039168` (`137`-bit max magnitude).
4. **Census Coverage Proof vs Uniqueness (`PROVED` / `COMPUTED`):**
   - `canonHost8 (idx : Fin 410)` is defined via `canonCodes8.getD 0 idx.val` (`CensusCodes.lean`), so `Fin 410` indexing alone does not prove exhaustive coverage. Complete `8`-vertex triangle-free graph coverage (`∀ g8, IsIrrefl 8 g8 → IsSymm 8 g8 → IsTriFree 8 g8 → ∃ idx σ, ...`) is **`PROVED`** in full by `Erdos128.exists_iso_canonHost8` (`Census.lean`) paired with `Erdos128.hostTotal8S8_iso_invariant` (`HostIso.lean`) inside `Erdos128`.
   - Pairwise non-isomorphism (uniqueness) of `canonCodes8[0..409]` is **`COMPUTED`** in pure Python (`scripts/verify_phase3_offline.py` and `data/census_manifest.json`) and is not required for soundness. Binary-trie injectivity of `StepTree`/`MaskTree` ensures distinct leaves have unique `(row_acc, mask)` coordinates at every diverging branch bit `depth`.
5. **Reusable Finite-Host Transfer & `41`-Shard Discharge (`Phase2Wrapper.lean`, `HostShard00..40.lean`, `Phase3Wrapper.lean`) (`PROVED`):**
   - `Erdos128.hostTotal8S8_all_neg_of_410` lifts any `∀ idx : Fin 410, hostTotal8S8 cert (hostAdj8 (canonHost8 idx)) < 0` proof across all finite `8`-vertex triangle-free graphs (`g8`) by combining `exists_iso_canonHost8` and `hostTotal8S8_iso_invariant`.
   - `HostShard00.lean`..`HostShard40.lean` (`10` canonical hosts per shard, `410/410` total) discharge `host_code_<i>` and `host_neg_<i>` via kernel `decide` on `evalHostFast4`.
   - `Phase3Wrapper.lean` proves `host410_all_neg`, `phase3_certificate_valid : Host410CertNegHyp cert0253`, and `Erdos128.erdos_128_sparse_half_253_10000`.

---

## 3. Multi-Kernel Verification & Receipts (`gcy-z13`, `COMPUTED`)

Machine-readable receipts live under `receipts/` and external reproduction commands live as non-executable plain text in `REPRODUCE.md` (explicitly distinguishing full `154`-file source inventory from each checker's transitive or exported-cone coverage):
- `REPRODUCE.md`: external reproduction guide (non-executable plain text, `0` `.sh` scripts shipped) documenting isolated external-workspace copy, `lake build`, `#print axioms`, `4` planted controls (exact `rc == 1` + diagnostic checks), deterministic regeneration and SHA-256 check for the excluded `202,926,745`-byte `lean4export` NDJSON (`c9a262824267c20a11c1f4bf00216d7798eccbbdc81bf533b2d03acc27fefac2`, `3,997,924` lines; `0` matches for `sorryAx`), dynamic `EXPORT_FILE` digest-authenticated `nanoda_config`, and `5`-checker commands.
- `receipts/multi_kernel_receipts.json`, `receipts/axioms_receipt.txt`, `receipts/planted_controls_receipts.json`, and `receipts/nanoda_config.json`.

| Checker & Configuration | Expected Exit | Actual Exit | Wall Time | User CPU (s) | Max RSS (KB) | Scope / Declarations Verified |
|---|---:|---:|---:|---:|---:|---|
| `lake build Erdos128.HostShard00..40` + `lake build Erdos128 Erdos128Phase3` | `0` | `0` | `1:42`–`2:08`/batch + `0.83 s` | `—` | `6,629,068` / `503,320` | Full `154`-file source inventory (`41` shards + `Phase3Wrapper`, `-DwarningAsError=true`) |
| `lake env leanchecker --fresh Erdos128.Phase3Wrapper` | `0` | `0` | `1:29:04` | `5,281.91` | `2,888,560` | Full transitive `.olean` replay (`Phase3Wrapper`) |
| `lake env lean4lean --fresh Erdos128.Phase3Wrapper` | `0` | `0` | `1:46:13` | `6,305.67` | `2,910,400` | `checked 89464 declarations` (transitive env) |
| `nanoda_bin` (dynamic runtime config for `EXPORT_FILE`) | `0` | `0` | `13:16.84` | `6,070.08` | `8,644,880` | `Checked 25351 declarations` (exported cone `c9a26282...`) |
| `con-leche --verified --jobs=6` | `0` | `0` | `30:10.67` | `10,729.53` | `14,705,288` | `accepted 24885 declarations (--verified)` (exported cone) |
| `con-ron --verified --jobs=6` | `0` | `0` | `28:36.22` | `9,923.45` | `20,810,344` | `accepted 24885 declarations (--verified)` (exported cone) |

**Planted Lean Negative Controls (`4/4` `EXIT=1`):** `PlantedDropHost409` (`9.57 s`, `961,392` KB; expected `tactic 'decide' proved that`), `PlantedBadPerm` (`0.23 s`, `308,736` KB; expected `tactic 'decide' proved that`), `PlantedBadBound252` (`0.44 s`, `462,468` KB; expected `Type mismatch`), and `PlantedDropHost61` (`0.84 s`, `491,032` KB; expected `Missing cases`). **The 252 mutation strengthens the bound; its failure proves neither optimality nor impossibility.**

---

## 4. Bibliographic Credits, Sealed Scope Context & Exact Framing (`CITED` / `OPEN`)

Zero priority or record claims are made. Secondary reports not checked against primary sources are omitted.

- **Razborov (2022) (`CITED`):** A. A. Razborov, "More about sparse halves in triangle-free graphs", *Sb. Math.* **213** (2022) 109–128, DOI `10.1070/SM9615` (`27/1024 = 0.0263671875`). `253/10000 = 0.0253` stands below the accepted `27/1024` (Razborov 2022).
- **Anuta (`PALOMAR-2026-11-26-000048-v1`) (`CITED`):** formalizes `261/10000` (`522 * n * n`); `Phase1Wrapper.anuta_261_of_253` directly implies Anuta's `522 * n * n` statement.
- **Wiseman (`PALOMAR-2026-12-04-000057-v1`) (`CITED` / `OPEN`):** formalizes `1/39` (`SimpleGraph V`); arithmetic dominance `253/10000 < 1/39` (`9867 < 10000`) and `abstract_wiseman_bridge_of_sparse_half` are proved in `Phase1Wrapper.lean`, while the thin Phase-4 `Mathlib` `SimpleGraph` glue wrapper remains **`OPEN`**.
- **Erdős–Rousseau Conjecture (`1/50 = 0.0200`) (`OPEN`):** Sharp conjecture `1/50` remains strictly **`OPEN`**; this deposit does NOT resolve Erdős Problem #128.
- **Preregistered Certificate-Hierarchy Context (`data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md`, `OPEN`):** Bundled verbatim with `data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md.ots` and `data/PREDICTIONS-SEALED-ERDOS128-LEVELS.sha256` (SHA-256 `f31346cb17baf0105f985441957b4d349789e7881fcda124daf902c592151282`, OTS-stamped `2026-12-07T19:18Z`), pre-recording prospective level-8 (`0.025291`) and level-9 (`0.0245`) ceiling predictions for future `R3-D`/`R3-E` testing; `0` claims are made here for level-8 or level-9 ceilings (`OPEN`).
