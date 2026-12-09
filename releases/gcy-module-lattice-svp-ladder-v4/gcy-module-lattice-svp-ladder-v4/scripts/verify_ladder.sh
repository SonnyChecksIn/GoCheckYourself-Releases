#!/usr/bin/env bash
# Zero-write standalone replay of GCY Certified Module-Lattice SVP Ladder v4.
# Usage: bash scripts/verify_ladder.sh [threads] [--require-lean]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
THREADS="${1:-12}"
REQ_LEAN="${2:-}"
case "${THREADS}" in
  ''|*[!0-9]*) echo "FAIL_BAD_THREADS threads must be integer"; exit 2 ;;
esac
if [ "${THREADS}" -lt 1 ]; then echo "FAIL_BAD_THREADS"; exit 2; fi
if [ "${THREADS}" -gt 12 ]; then THREADS=12; fi

tree_sha() {
  (cd "$1" && find . -type f ! -path '*/__pycache__/*' ! -path '*/.lake/*' | LC_ALL=C sort | xargs sha256sum | sha256sum | awk '{print $1}')
}

# Reject symlinks or special files in bundle root before doing anything
if [ -n "$(cd "${ROOT}" && find . ! -type f ! -type d -print -quit)" ]; then
  echo "FAIL_NON_REGULAR_ENTRY (symlink or special file in bundle)"
  exit 1
fi

BEFORE_TREE="$(tree_sha "${ROOT}")"
TMP="$(mktemp -d -t gcy_ladder_v3_XXXXXX)"
trap 'rm -rf "${TMP}"' EXIT

# Guard against noexec TMPDIR mounts
printf '#!/usr/bin/env sh\nexit 0\n' > "${TMP}/exec_probe.sh"
chmod +x "${TMP}/exec_probe.sh"
if ! "${TMP}/exec_probe.sh" >/dev/null 2>&1; then
  echo "FAIL_TMP_NOEXEC (TMPDIR=${TMPDIR:-/tmp} is mounted noexec; set TMPDIR to an executable directory)"
  exit 2
fi
rm -f "${TMP}/exec_probe.sh"

echo "=== 1. Copy bundle to clean temp directory and verify SHA256SUMS.txt 1-to-1 ==="
cp -R "${ROOT}" "${TMP}/bundle"
B="${TMP}/bundle"
if [ -n "$(cd "${B}" && find . ! -type f ! -type d -print -quit)" ]; then
  echo "FAIL_NON_REGULAR_ENTRY (symlink or special file in copy)"
  exit 1
fi
(cd "${B}" && sha256sum -c --quiet SHA256SUMS.txt)
LISTED="$(cd "${B}" && awk '{print $2}' SHA256SUMS.txt | sed 's|^\./||' | LC_ALL=C sort)"
PRESENT="$(cd "${B}" && find . -type f ! -name SHA256SUMS.txt ! -path '*/__pycache__/*' ! -path '*/.lake/*' | sed 's|^\./||' | LC_ALL=C sort)"
if [ "${LISTED}" != "${PRESENT}" ]; then
  echo "FAIL_MANIFEST_NOT_1_TO_1"
  exit 1
fi
echo "MANIFEST_OK files=$(echo "${LISTED}" | wc -l)"

echo "=== 2. Compile standalone C++17+GMP+OpenMP verifier ==="
g++ -O3 -std=c++17 -fopenmp -Wall -Wextra "${B}/src/ladder_verify.cpp" -lgmpxx -lgmp -o "${TMP}/ladder_verify"

echo "=== 3. Verify full 65-instance certificate (threads=${THREADS}) ==="
SPEC_SHA="$(sha256sum "${B}/data/ladder_spec.tsv" | awk '{print $1}')"
"${TMP}/ladder_verify" \
  --cert "${B}/data/ladder_cert.bin" \
  --spec "${B}/data/ladder_spec.tsv" \
  --pin-spec-sha256 "${SPEC_SHA}" \
  --threads "${THREADS}"

echo "=== 4. Run independent pure-Python second-language cross-checker (65/65 Bareiss + Lean + JSON parity) ==="
PYTHONDONTWRITEBYTECODE=1 python3 -B -I "${B}/scripts/cross_check_ladder.py" \
  --cert "${B}/data/ladder_cert.bin" \
  --spec "${B}/data/ladder_spec.tsv" \
  --lean-certs "${B}/lean/LadderCerts.lean" \
  --audit-json "${B}/data/ladder_audit_summary.json"

echo "=== 5. Run 12 planted-fault negative controls + GMP fallback + thread invariance ==="
PYTHONDONTWRITEBYTECODE=1 python3 -B -I "${B}/scripts/test_ladder_faults.py" \
  --verifier "${TMP}/ladder_verify" \
  --cert "${B}/data/ladder_cert.bin" \
  --spec "${B}/data/ladder_spec.tsv" \
  --bundle-root "${B}" \
  --threads "${THREADS}"

echo "=== 6. Zero-Mathlib Lean 4.34.1 soundness checker ==="
export PATH="${HOME}/.elan/bin:${PATH}"
if command -v lake >/dev/null 2>&1 && command -v leanchecker >/dev/null 2>&1; then
  (
    cd "${B}/lean"
    lake build -- -DwarningAsError=true
    VA_OUT="$(lake env lean -DwarningAsError=true VerifyAll.lean)"
    echo "${VA_OUT}"
    if echo "${VA_OUT}" | grep -qE 'sorryAx|ofReduceBool|Classical\.choice|Quot\.sound'; then
      echo "FAIL_DISALLOWED_LEAN_AXIOM"
      exit 1
    fi
    lake env leanchecker VerifyAll
    echo "LEANCHECKER_VERIFYALL_EXIT_0"
    set +e
    PF_OUT="$(lake env lean PlantedFault.lean 2>&1)"
    PF_RC=$?
    set -e
    if [ "${PF_RC}" -eq 0 ]; then
      echo "FAIL_LEAN_PLANTED_FAULT_ACCEPTED"
      exit 1
    fi
    if ! echo "${PF_OUT}" | grep -qE "Tactic .decide. proved that the proposition|tactic 'decide' failed|evaluated to false"; then
      echo "FAIL_LEAN_PLANTED_FAULT_UNEXPECTED_ERROR rc=${PF_RC}"
      echo "${PF_OUT}"
      exit 1
    fi
    echo "LEAN_PLANTED_FAULT_REJECTED rc=${PF_RC} reason=decide_kernel_failure"
    echo "LEAN_PLANTED_FAULT_RAW_BEGIN"
    echo "${PF_OUT}"
    echo "LEAN_PLANTED_FAULT_RAW_END"
  )
else
  if [ "${REQ_LEAN}" = "--require-lean" ]; then
    echo "FAIL_LEAN_REQUIRED_BUT_MISSING"
    exit 1
  fi
  echo "LEAN_SKIPPED (elan/lake not installed in this distro)"
fi

echo "=== 7. Supplementary statistical, Burnside, ML-KEM-512 & T4 short-set replay ==="
PYTHONDONTWRITEBYTECODE=1 python3 -B -I "${B}/scripts/verify_supplementary_stats.py" \
  --verifier "${TMP}/ladder_verify" \
  --cert "${B}/data/ladder_cert.bin" \
  --spec "${B}/data/ladder_spec.tsv" \
  --audit-json "${B}/data/ladder_audit_summary.json"

AFTER_TREE="$(tree_sha "${ROOT}")"
if [ "${BEFORE_TREE}" != "${AFTER_TREE}" ]; then
  echo "FAIL_ZERO_WRITE before=${BEFORE_TREE} after=${AFTER_TREE}"
  exit 1
fi
echo "ZERO_WRITE=1 tree_sha=${AFTER_TREE}"
echo "VERDICT: PASS_GCY_MODULE_LATTICE_SVP_LADDER_V4"
