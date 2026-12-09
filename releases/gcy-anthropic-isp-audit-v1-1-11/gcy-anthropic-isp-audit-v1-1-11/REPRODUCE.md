# External Reproduction Guide — `gcy-anthropic-isp-audit-v1.1.11` (`1.1.11`)

> **Non-Executable External Documentation (`ISP-R16-02` / `ISP-R16-03` / `ISP-R16-04`):** This file contains plain-text external reproduction instructions only. No executable shell script is shipped in this release archive. The sole authenticated verification command for this release archive is `python3 -B -O -I -S verify.py`.

## 1. Pre-Authentication and Workspace Isolation (`ISP-R16-03`)

Before running any external Lean replay:

1. Authenticate the outer release archive SHA-256 against the external trusted digest.
2. Unpack the archive to an isolated directory (`BUNDLE_ROOT`) and run the sole offline verifier:
   ```text
   cd "$BUNDLE_ROOT"
   sha256sum -c SHA256SUMS.txt
   python3 -B -O -I -S verify.py
   ```
   Confirm exit code `0` and the exact terminal receipt line:
   `PASS: gcy-anthropic-isp-audit-v1.1.11 verified (26/26 sealed files, 5/5 dirs, 5-page PDF)`
3. Allocate a brand-new external workspace outside `BUNDLE_ROOT` using `mktemp -d`. Never create work directories inside `BUNDLE_ROOT`, never use caller-relative `./work` paths inside the sealed package, and never execute `rm -rf` on a configurable directory variable:
   ```text
   BUNDLE_ROOT="$(pwd -P)"
   WORKDIR="$(mktemp -d)"
   AUDIT_DIR="$WORKDIR/gcy-isp-audit"
   LOG_DIR="$WORKDIR/logs"
   mkdir -p "$AUDIT_DIR/Minimal" "$LOG_DIR"
   ```

## 2. Upstream Checkout and Pre-Build Hash Verification (`ISP-R16-04`)

Clone `https://github.com/anthropics/formal-math` into `"$WORKDIR/upstream-repo"` and check out the exact pinned commit recorded in `data/INTAKE-SUMMARY.json`:

```text
git clone https://github.com/anthropics/formal-math "$WORKDIR/upstream-repo"
git -C "$WORKDIR/upstream-repo" checkout --detach 6bb031d7ecd6f25331359cd20e5d4333f389da9b
```

Verify the commit, root tree, and `isp-hilbert-spaces` subtree SHAs against `data/INTAKE-SUMMARY.json` before copying or compiling any file:

```text
(cd "$WORKDIR/upstream-repo" && test "$(git rev-parse HEAD)" = "6bb031d7ecd6f25331359cd20e5d4333f389da9b")
(cd "$WORKDIR/upstream-repo" && test "$(git rev-parse 'HEAD^{tree}')" = "2855a2c756dd3a374c3056cd2355fe550c1045d7")
(cd "$WORKDIR/upstream-repo" && test "$(git rev-parse 'HEAD:isp-hilbert-spaces')" = "44ffef49469941ade0c2606751868c3fbeee84c9")
```

Verify the SHA-256 digest and byte size of all `27` upstream files under `isp-hilbert-spaces/` against `"$BUNDLE_ROOT/data/INTAKE-SUMMARY.json"` before building:

```text
python3 -I - "$BUNDLE_ROOT/data/INTAKE-SUMMARY.json" "$WORKDIR/upstream-repo/isp-hilbert-spaces" << 'PY'
import hashlib, json, pathlib, sys

intake = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
isp_dir = pathlib.Path(sys.argv[2])
for entry in intake["files"]:
    target = isp_dir / entry["path"]
    raw = target.read_bytes()
    got_sha = hashlib.sha256(raw).hexdigest()
    if len(raw) != entry["bytes"] or got_sha != entry["sha256"]:
        raise SystemExit(f"Upstream mismatch on {entry['path']}: bytes={len(raw)} sha={got_sha}")
print(f"Verified all {len(intake['files'])} upstream files against data/INTAKE-SUMMARY.json")
PY
```

## 3. Clean-Room Project Assembly and Dependency Pinning (`ISP-R16-04`)

Copy **only** the verified Lean source files and `lean-toolchain` (never upstream `lakefile.toml`, `Challenge.lean`, or CI scripts) together with the three authenticated audit Lean files from `"$BUNDLE_ROOT/lean/"`:

```text
INCOMING_ISP="$WORKDIR/upstream-repo/isp-hilbert-spaces"
cp "$INCOMING_ISP/lean-toolchain" "$AUDIT_DIR/lean-toolchain"
cp "$INCOMING_ISP/Statement.lean" "$AUDIT_DIR/Statement.lean"
cp "$INCOMING_ISP/Solution.lean" "$AUDIT_DIR/Solution.lean"
cp "$INCOMING_ISP/Minimal.lean" "$AUDIT_DIR/Minimal.lean"
cp "$INCOMING_ISP/Minimal/"*.lean "$AUDIT_DIR/Minimal/"
tr -d '\r' < "$BUNDLE_ROOT/lean/GcyIspWrapper.lean" > "$AUDIT_DIR/GcyIspWrapper.lean"
tr -d '\r' < "$BUNDLE_ROOT/lean/GcyIspNegControl.lean" > "$AUDIT_DIR/GcyIspNegControl.lean"
tr -d '\r' < "$BUNDLE_ROOT/lean/GcyIspNonClosedNegation.lean" > "$AUDIT_DIR/GcyIspNonClosedNegation.lean"
python3 -B -O -I -S - "$AUDIT_DIR" << 'PY'
import hashlib, pathlib, sys
d = pathlib.Path(sys.argv[1])
expected = {
    "GcyIspWrapper.lean": "d6064bc4c786665c6602916fde58552bbae19f5f88134b2c6de221b103817351",
    "GcyIspNegControl.lean": "9cd37126e1465f84166b694b0f5bc878807584e6d37b893003ad62591561e844",
    "GcyIspNonClosedNegation.lean": "e7614ce0a77fb9c599ad4bd6d60473bae4ac7d83be3b901dbbed18518f132a65",
}
for fname, want in expected.items():
    got = hashlib.sha256((d / fname).read_bytes()).hexdigest()
    if got != want:
        raise SystemExit(f"LF-normalized source mismatch on {fname}: {got} != {want}")
print("Verified LF-normalized source_pins digests for all 3 audit Lean files")
PY
cp "$INCOMING_ISP/lake-manifest.json" "$AUDIT_DIR/lake-manifest.json"
```

Write the clean declarative `lakefile.toml` pinning `mathlib` to revision `d13f23b723b8a846827a245b89c10fc7d3f11612` (`leanprover/lean4:v4.34.1`, `autoImplicit = false`):

```text
cat > "$AUDIT_DIR/lakefile.toml" << 'TOML'
name = "gcy-isp-audit"
version = "0.1.0"
defaultTargets = ["Statement", "Minimal", "Solution", "GcyIspWrapper"]

[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"

[[lean_lib]]
name = "Statement"

[[lean_lib]]
name = "Minimal"
globs = ["Minimal.+"]

[[lean_lib]]
name = "Solution"

[[lean_lib]]
name = "GcyIspWrapper"
TOML
```

Before running `lake build`, fetch or populate `.lake/packages` from the pinned `lake-manifest.json` (`lake update` must **not** be run) and verify that every dependency checkout under `"$AUDIT_DIR/.lake/packages/"` has a clean working tree (`git status --porcelain` empty) and `git rev-parse HEAD` matching its `rev` in `lake-manifest.json` (including `mathlib` at `d13f23b723b8a846827a245b89c10fc7d3f11612`). Also confirm external checker pins:

- `lean --version`: `leanprover/lean4:v4.34.1`
- `nanoda_bin`: built from `https://github.com/ammkrn/nanoda_lib.git` at commit `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`
- `lean4export`: `v3.1.0`
- `lean4lean`: matching `v4.34.1` toolchain

## 4. Multi-Kernel Replay Stages (Stages 1–9)

Run every stage inside `"$AUDIT_DIR"` and check every exit code explicitly (`0` for positive stages; `1` plus exact diagnostic for negative controls):

- **Stage 1 (`lake build`, expect exit `0`, `8,941` jobs):**
  ```text
  cd "$AUDIT_DIR"
  lake build > "$LOG_DIR/lake_build.log" 2>&1
  ```
- **Stage 2 (wrapper `#print axioms` + `ConstantInfo` BFS cone census, expect exit `0`, `55,855` constants, strictly `[propext, Classical.choice, Quot.sound]`, `0` upstream axioms/opaques, `0` `sorryAx`):**
  ```text
  lake env lean GcyIspWrapper.lean > "$LOG_DIR/wrapper_census.log" 2>&1
  ```
- **Stage 3 (planted negative control omitting `IsClosed`, expect exit `1` and `error: Type mismatch`):**
  ```text
  lake env lean GcyIspNegControl.lean > "$LOG_DIR/neg_control.log" 2>&1
  # Must exit 1 and contain: error: Type mismatch
  grep -q "error: Type mismatch" "$LOG_DIR/neg_control.log"
  ```
- **Stage 4 (Kernel 1 — official C++ `leanchecker`, expect exit `0` on all three modules):**
  ```text
  lake env leanchecker Statement > "$LOG_DIR/leanchecker_Statement.log" 2>&1
  lake env leanchecker Solution > "$LOG_DIR/leanchecker_Solution.log" 2>&1
  lake env leanchecker GcyIspWrapper > "$LOG_DIR/leanchecker_GcyIspWrapper.log" 2>&1
  ```
- **Stage 5 (`lean4export`, expect exit `0`, `7,338,917` lines, `394,382,141` bytes) & Live Export Digest Verification (`ISP-R17-02`):**
  ```text
  lake env lean4export GcyIspWrapper -- Solution.onL2 Solution.not_ISP Solution.hilbert_space_form GcyAudit.gcy_onL2 GcyAudit.gcy_not_ISP GcyAudit.gcy_hilbert_space_form > "$AUDIT_DIR/gcy_isp_wrapper.export" 2> "$LOG_DIR/lean4export.log"
  sha256sum "$AUDIT_DIR/gcy_isp_wrapper.export"
  # Exact historical reproduction must match SHA-256 e1098eb87b5ae0dfd25e60d90da756dc67ecd53e1a7ae8e94adeb39a7a7ef7e3 (394,382,141 bytes, `export_artifact.sha256` in `data/STAGE-RECEIPTS.json`).
  # If a fresh export differs due to formatting/environment order, record the new digest explicitly as a fresh independent replay rather than an identical historical reproduction.
  ```
- **Stage 6 (Kernel 2 — Rust `nanoda_bin`, expect exit `0`, `Checked 56579 declarations with no errors`):**
  Write `"$AUDIT_DIR/nanoda_config.json"` pointing `export_file_path` at `"$AUDIT_DIR/gcy_isp_wrapper.export"` with `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error: true`, `nat_extension: true`, `string_extension: true`, and `pp_declars` set to the `6` target/wrapper theorems, then run:
  ```text
  nanoda_bin "$AUDIT_DIR/nanoda_config.json" > "$LOG_DIR/nanoda_clean.log" 2>&1
  ```
- **Stage 7 (`nanoda_bin` planted negative control omitting `Classical.choice`, expect exit `1` and exact diagnostic; `ISP-R17-03`):**
  Copy `"$AUDIT_DIR/nanoda_config.json"` verbatim to `"$AUDIT_DIR/nanoda_planted_config.json"` and modify **only** `"permitted_axioms"` from `["propext", "Classical.choice", "Quot.sound"]` to `["propext", "Quot.sound"]` (all other keys — `export_file_path`, `unpermitted_axiom_hard_error: true`, `nat_extension: true`, `string_extension: true`, `pp_declars` — kept byte-identical to Stage 6), then run:
  ```text
  nanoda_bin "$AUDIT_DIR/nanoda_planted_config.json" > "$LOG_DIR/nanoda_planted_control.log" 2>&1
  # Must exit 1 and contain: Error: export file declares unpermitted axiom "Classical.choice"
  grep -q 'Error: export file declares unpermitted axiom "Classical.choice"' "$LOG_DIR/nanoda_planted_control.log"
  ```
- **Stage 8 (Kernel 3 — Lean-in-Lean `lean4lean --fresh`, expect exit `0`, `checked 785092 declarations`):**
  ```text
  lake env lean4lean --fresh GcyIspWrapper > "$LOG_DIR/lean4lean_run.log" 2>&1
  ```
- **Stage 9 (standalone pure-Mathlib Baire refutation `GcyIspNonClosedNegation.lean`, expect exit `0`, strictly `[propext, Classical.choice, Quot.sound]`):**
  ```text
  lake env lean "$AUDIT_DIR/GcyIspNonClosedNegation.lean" > "$LOG_DIR/nonclosed_negation.log" 2>&1
  ```

## 5. Cleanup

After inspecting logs in `"$LOG_DIR"` and comparing receipts against `"$BUNDLE_ROOT/data/STAGE-RECEIPTS.json"` and `"$BUNDLE_ROOT/logs/"`, remove `"$WORKDIR"` manually if no longer needed.
