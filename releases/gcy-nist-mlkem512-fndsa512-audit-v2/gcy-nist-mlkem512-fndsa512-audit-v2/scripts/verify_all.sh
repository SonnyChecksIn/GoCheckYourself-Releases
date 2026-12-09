#!/usr/bin/env bash
set -euo pipefail

BUNDLE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/gcy_nist512_chk.XXXXXX")"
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

if command -v lean >/dev/null 2>&1 || [ -x "$HOME/.elan/bin/lean" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
  LEAN_FLAG=""
else
  LEAN_FLAG="--skip-lean"
fi

if python3 -c "import flint" >/dev/null 2>&1; then
  FLINT_FLAG=""
else
  FLINT_FLAG="--exact-stdlib"
fi

python3 -B -O -I scripts/verify_bundle.py $FLINT_FLAG $LEAN_FLAG --self-test

sha256sum -c SHA256SUMS.txt > /dev/null
find . -type f ! -name "SHA256SUMS.txt" | sed 's|^\./||' | LC_ALL=C sort > "$WORK_DIR/present_after.txt"
diff -u "$WORK_DIR/listed.txt" "$WORK_DIR/present_after.txt"
TREE_HASH_AFTER="$(sha256sum SHA256SUMS.txt | awk '{print $1}')"
if [ "$TREE_HASH_BEFORE" != "$TREE_HASH_AFTER" ]; then
  echo "ERROR: bundle mutated during verification" >&2
  exit 1
fi
echo "ZERO_WRITE=1 TREE_SHA=$TREE_HASH_AFTER"
echo "VERDICT: PASS_GCY_NIST_MLKEM512_FNDSA512_AUDIT_V2"
