#!/usr/bin/env bash
set -euo pipefail

BUNDLE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/gcy_qnpa_chk.XXXXXX")"
cleanup() {
  rm -rf "$WORK_DIR"
}
trap cleanup EXIT

cp -a "$BUNDLE_DIR/." "$WORK_DIR/bundle/"
cd "$WORK_DIR/bundle"

sha256sum -c SHA256SUMS.txt > /dev/null
awk '{print $2}' SHA256SUMS.txt | LC_ALL=C sort > "$WORK_DIR/listed.txt"
find . -type f ! -name "SHA256SUMS.txt" | sed 's|^\./||' | LC_ALL=C sort > "$WORK_DIR/present.txt"
diff -u "$WORK_DIR/listed.txt" "$WORK_DIR/present.txt"

TREE_HASH_BEFORE="$(sha256sum SHA256SUMS.txt | awk '{print $1}')"

python3 -B -O -I scripts/verify_bundle.py --check-manifest --self-test

if command -v lean >/dev/null 2>&1 || [ -x "$HOME/.elan/bin/lean" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
  cp -a lean "$WORK_DIR/lean_run"
  (
    cd "$WORK_DIR/lean_run"
    lake build
    lake env leanchecker VerifyAll
    if lake env lean PlantedFault.lean >/dev/null 2>&1; then
      echo "ERROR: PlantedFault.lean unexpectedly succeeded" >&2
      exit 1
    fi
    echo "LEAN_VERIFIED=1 PlantedFault_rejected=1"
  )
else
  echo "LEAN_SKIPPED=1"
fi

sha256sum -c SHA256SUMS.txt > /dev/null
find . -type f ! -name "SHA256SUMS.txt" | sed 's|^\./||' | LC_ALL=C sort > "$WORK_DIR/present_after.txt"
diff -u "$WORK_DIR/listed.txt" "$WORK_DIR/present_after.txt"
TREE_HASH_AFTER="$(sha256sum SHA256SUMS.txt | awk '{print $1}')"
if [ "$TREE_HASH_BEFORE" != "$TREE_HASH_AFTER" ]; then
  echo "ERROR: bundle mutated during verification" >&2
  exit 1
fi
echo "ZERO_WRITE=1 TREE_SHA=$TREE_HASH_AFTER"
echo "VERDICT: PASS_GCY_QUANTUM_INFO_SDP_CERT_V2"
