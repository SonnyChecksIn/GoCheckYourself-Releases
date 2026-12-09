# External Lean Build & Multi-Kernel Reproduction Guide (`gcy-erdos128-phase3-v1-rc10`)

> **EXTERNAL REPRODUCTION ONLY (NON-EXECUTABLE PLAIN TEXT).**
> Per `E128-R16-02` and `B13-R10`, this release ships **zero** executable `.sh` files. The offline verifier (`python3 -B -O -I -S scripts/verify_phase3_offline.py`) does **not** invoke Lean or any external command. Run the commands below **only** in a separate external workspace **after** authenticating the outer archive SHA-256 and observing exit code `0` plus the exact final receipt line `VERDICT: PASS (gcy-erdos128-phase3-v1-rc10 1.0.0-rc10)`.

## 1. Authenticate Archive & Prepare Isolated External Workspace

Never run `lake build` or write export files inside the sealed extracted archive directory. Copy `lean_phase3/` to a fresh temporary workspace outside the package root:

```bash
# Step 0: Authenticate outer archive SHA-256 externally, then run the offline verifier inside the extracted archive root:
sha256sum -c SHA256SUMS.txt
python3 -B -O -I -S scripts/verify_phase3_offline.py
# Success requires EXIT=0 AND exact final line: VERDICT: PASS (gcy-erdos128-phase3-v1-rc10 1.0.0-rc10)

# Step 1: Copy lean_phase3/ into a fresh external workspace (never modify the sealed archive tree)
WORK_DIR="$(mktemp -d)"
cp -a lean_phase3 "$WORK_DIR/lean_phase3"
cd "$WORK_DIR/lean_phase3"

EXPECTED_EXPORT_SHA256="c9a262824267c20a11c1f4bf00216d7798eccbbdc81bf533b2d03acc27fefac2"
EXPECTED_EXPORT_BYTES="202926745"

# E128-R17-02: Enforce strict prefix containment inside $WORK_DIR and refuse to overwrite an existing file
WORK_REAL="$(realpath -m "$WORK_DIR")"
EXPORT_FILE="$(realpath -m "${1:-$WORK_DIR/phase3_export.ndjson}")"
case "$EXPORT_FILE" in
  "$WORK_REAL"/*) ;;
  *)
    echo "ERROR: export target escapes WORK_DIR ($WORK_REAL): $EXPORT_FILE" >&2
    exit 1
    ;;
esac
if [ -e "$EXPORT_FILE" ]; then
  echo "ERROR: refusing to overwrite existing export file: $EXPORT_FILE" >&2
  exit 1
fi
```

## 2. Lean `v4.36.0` Build & `#print axioms` Check

`lean_phase3/` depends solely on Lean core `Init` (zero Mathlib, zero external Lake packages; `-DwarningAsError=true` enforced in `lean_phase3/lakefile.toml`):

```bash
# Build all 41 host shards and main targets
lake build Erdos128 Erdos128Phase3

# Exact #print axioms check for all 10 audited Phase 1/2/3 declarations
lake env lean --stdin <<'EOF'
import Erdos128.Phase3Wrapper
#print axioms Erdos128.erdos_128_sparse_half_253_10000
#print axioms Erdos128.phase3_certificate_valid
#print axioms Erdos128.host410_all_neg
#print axioms Erdos128.cert0253_valid
#print axioms Erdos128.evalHostFast4_eq
#print axioms Erdos128.hostTotal8S8_neg_of_evalHostFast4
#print axioms Erdos128.hostTotal8S8_all_neg_of_410
#print axioms Erdos128.exists_iso_canonHost8
#print axioms Erdos128.hostTotal8S8_iso_invariant
#print axioms Erdos128.canonHost8_all_triFree
EOF
```

## 3. Four Planted Lean Negative Controls (`EXIT=1`)

Each planted control must exit with code `1` and emit its expected diagnostic (`E128-R12-04`):

```bash
run_planted_control() {
  local ctrl="$1"
  local diag="$2"
  local ctrl_log
  ctrl_log="$(mktemp)"
  set +e
  lake build "$ctrl" > "$ctrl_log" 2>&1
  local rc=$?
  set -e
  if [ "$rc" -ne 1 ]; then
    echo "ERROR: planted negative control $ctrl exited $rc instead of 1" >&2
    cat "$ctrl_log" >&2
    rm -f "$ctrl_log"
    exit 1
  fi
  if ! grep -q "$diag" "$ctrl_log"; then
    echo "ERROR: planted negative control $ctrl exited 1 without expected diagnostic '$diag'" >&2
    cat "$ctrl_log" >&2
    rm -f "$ctrl_log"
    exit 1
  fi
  rm -f "$ctrl_log"
  echo "OK: $ctrl failed closed as expected (EXIT=1, diagnostic='$diag')"
}

run_planted_control "PlantedDropHost409" "tactic 'decide' proved that"
run_planted_control "PlantedBadPerm" "tactic 'decide' proved that"
run_planted_control "PlantedBadBound252" "Type mismatch"
run_planted_control "PlantedDropHost61" "Missing cases"
```

## 4. Transitive Replay (`leanchecker`, `lean4lean`) & `lean4export` Regeneration

The monolithic `3,997,924`-line (`202,926,745`-byte) `lean4export` NDJSON is excluded from the compact release zip and regenerated deterministically into `$EXPORT_FILE` inside `$WORK_DIR`:

```bash
# Checkers 1 & 2: fresh official Lean kernel + lean4lean
lake env leanchecker --fresh Erdos128.Phase3Wrapper
lake env lean4lean --fresh Erdos128.Phase3Wrapper

# Regenerate monolithic NDJSON export (expected: 3,997,924 lines, 202,926,745 bytes,
# SHA-256 c9a262824267c20a11c1f4bf00216d7798eccbbdc81bf533b2d03acc27fefac2).
# Tool-name note (E128-R18-01): `lake env leanexport` invokes the `lean4export` 3.1.0
# exporter CLI binary (receipt key "lean4export" in receipts/multi_kernel_receipts.json,
# SHA-256 8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d).
lake env leanexport Erdos128.Phase3Wrapper -- \
  Erdos128.erdos_128_sparse_half_253_10000 \
  Erdos128.phase3_certificate_valid \
  Erdos128.host410_all_neg > "$EXPORT_FILE"

verify_export_digest() {
  local actual_bytes actual_sha
  actual_bytes=$(wc -c < "$EXPORT_FILE" | tr -d '[:space:]')
  actual_sha=$(sha256sum "$EXPORT_FILE" | awk '{print $1}')
  if [ "$actual_bytes" != "$EXPECTED_EXPORT_BYTES" ] || [ "$actual_sha" != "$EXPECTED_EXPORT_SHA256" ]; then
    echo "ERROR: export digest/size mismatch for $EXPORT_FILE: bytes=$actual_bytes sha256=$actual_sha" >&2
    exit 1
  fi
}
```

## 5. Independent Exported-Cone Checkers (`nanoda_bin`, `con-leche`, `con-ron`)

Generate a temporary runtime `nanoda_config` pointing to the resolved `$EXPORT_FILE` and authenticate the export digest before each checker (`E128-R12-05`):

```bash
NANODA_CFG="$(mktemp --suffix=.json)"
trap 'rm -f "$NANODA_CFG"' EXIT
cat > "$NANODA_CFG" << JSON
{
  "export_file_path": "$EXPORT_FILE",
  "num_threads": 8,
  "stack_size_bytes": 67108864,
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true
}
JSON

verify_export_digest
nanoda_bin "$NANODA_CFG"
verify_export_digest
con-leche --verified --jobs=6 "$EXPORT_FILE"
verify_export_digest
con-ron --verified --jobs=6 "$EXPORT_FILE"
```

## 6. Checker Binary Identities, Versions & Historical vs Independent Replay (`E128-R17-03`, `E128-R18-01`, `E128-R18-02`)

Record each live binary's resolved path (`$BIN_PATH`), version string, and `sha256sum "$BIN_PATH"` digest and compare against the pinned historical `receipts/multi_kernel_receipts.json` identities (`Lean v4.36.0` commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, `lean4export 3.1.0 (format 3.1.0)` invoked via `lake env leanexport`, `lean4lean@23fd0341e823a332ce5df21a1897c8afcbf34471`):
- **Exact historical reproduction:** live `sha256sum "$BIN_PATH"` digests match the archived `receipts/multi_kernel_receipts.json` entries (`lake`: `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`, `leanchecker`: `2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798`, `lean4lean`: `acbcb1573597b5b14adcd1c61ac77f7e58dde750de5a684768b426260f1509fb`, `leanexport` CLI / `lean4export 3.1.0`: `8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d`, `nanoda_bin`: `7260a0e8147db607bbc65ded87151c93959c4b7be3686fdbcd934592c62b5a4f`, `con-leche`: `a6380d68b4fb364189821dd4692569c11536de0a1e3aaefea06028c0d67bb193`, `con-ron`: `4e5616d94374cae37324dad2594f6230c2bb2297240249fc78ff508f3bc5acef`).
- **Fresh independent replay:** independently compiled binaries are valid independent verification when their live paths (`$BIN_PATH`), version strings, and `sha256sum "$BIN_PATH"` digests are recorded explicitly alongside `EXIT=0`, without claiming binary-identical historical reproduction.

```bash
lean --version
for bin in lake lean leanchecker lean4lean leanexport nanoda_bin con-leche con-ron; do
  BIN_PATH="$(command -v "$bin" || lake env which "$bin")"
  printf '%s -> %s\n' "$bin" "$BIN_PATH"
  sha256sum "$BIN_PATH"
done
```
