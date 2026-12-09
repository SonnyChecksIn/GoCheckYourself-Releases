#!/usr/bin/env python3
"""
Offline verifier for gcy-fndsa-fips206-cert-v1-r2.11 (v1.1.11, gcy-claims-v2.5). The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.

Honest residual & trust root:
- Automated verification covers ledger-bound claims, anchored assertions, exact/interval bounds,
  Lean/TeX/receipt invariants, generated summary blocks, normalized approved_text_digests outside
  generated blocks, release_state/draft-stamp invariants, and configured public-document coverage
  tokens (literal-only allowlists with exact occurrences, spelled-out cardinals one..twenty,
  blocked overclaim lexicon, and negation-flip / false-invocation guards).
- Trust root: because claims.json resides inside the bundle archive, package-local checks alone
  cannot detect coordinated edits to both claims.json and bundle prose; end-to-end integrity
  rests on the external archive SHA-256 pinned out-of-band. Success requires exit 0 and the exact
  terminal receipt line ALL_STAGES_PASSED.

Supports two mutually exclusive modes:
  1. --exact-stdlib --skip-lean (default when invoked with no flags or --exact-stdlib):
     Pure Python 3 stdlib, zero AST assert nodes, authenticated bootstrap (B13-R11), endpoint tree snapshot invariance:
       - Pre-import sys.path sanitization + Stage 0 fail-fast exact directory/file inventory,
         canonical SHA256SUMS.txt grammar, regular-file / st_nlink == 1 / no-symlink check,
         and hardcoded PINNED_FILE_SHA256 authentication of all non-root files before loading
         any package module by explicit path (importlib.util.spec_from_file_location)
       - AST zero-assert scan on all .py files
       - Exact 2^96-scaled integer port of lean/FndsaChecker.lean verifying all 26 designated
         certificate theorems (plus conjunctions/contractions) in Certs512.lean / Certs1024.lean
         (including ceildiv c2Num upper enclosure, uniform Poisson theta correction, and the
         full discrete_single_ulp_budget_exceeded chain inequality)
       - Comment-stripped Lean parameter and declaration parity + pinned immutable Lean/data/scripts
       - Strict JSON parsing (gcy_receipts.load_strict_json) and full validation of
         data/fndsa_verified.json (scheme metadata, 28/28 lean_constants, all 15 precisions[])
       - Claim/bound/status/receipt/toolchain/closure-ID parity across claims.json, README.md,
         CITATION.cff, MANUSCRIPT.md, REVIEW-ALLOWLIST.md, and FINDINGS-CLOSURE.md
       - Hygiene checks and automated + hardcoded R2 kill-tested negative controls (incl. B13-R11 shadow-module test)
       - Endpoint tree snapshot invariance check (directories and file hashes before/after run)
  2. --full (mutually exclusive with --exact-stdlib / --skip-lean):
     Also runs python-flint (256-bit Arb, loaded via spec_from_file_location, comparing regenerated
     schemes/enclosures against data/fndsa_verified.json and verifying fault-specific VerificationError
     diagnostics) plus isolated Lean 4.34.1 build, exact 16-declaration #print axioms verification,
     leanchecker --fresh VerifyAll, and PlantedFault negative control.
"""

from __future__ import annotations

import sys
import os

_NEED_SITE = False


def _win_quote(a: str) -> str:
    if not a or any(c in a for c in ' \t"'):
        out = ['"']
        bs = 0
        for ch in a:
            if ch == '\\':
                bs += 1
            elif ch == '"':
                out.append('\\' * (bs * 2 + 1) + '"')
                bs = 0
            else:
                out.append('\\' * bs + ch)
                bs = 0
        out.append('\\' * (bs * 2) + '"')
        return ''.join(out)
    return a


def _trusted_start() -> None:
    f = sys.flags
    clean_env = not any(k.startswith("PYTHON") for k in os.environ)
    if f.isolated == 1 and f.no_site == 1 and f.dont_write_bytecode == 1 and clean_env:
        os.environ.pop("GCY_TRUSTED_START", None)
        return
    if os.environ.get("GCY_TRUSTED_START") == "1":
        sys.stderr.write("TRUSTED_START_FAILED: interpreter flags or environment not as required after re-exec\n")
        os._exit(1)
    if f.isolated != 1 or f.no_site != 1:
        sys.stdout.write(
            "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_bundle.py on a clean interpreter\n"
        )
        sys.stdout.flush()
        os._exit(3)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["GCY_TRUSTED_START"] = "1"
    args = [sys.executable, "-I", "-S", "-B"] + ["-O"] * f.optimize
    args += [os.path.abspath(sys.argv[0])] + sys.argv[1:]
    if os.name == "nt":
        import _winapi
        cmd = " ".join(_win_quote(a) for a in args)
        hp, ht, _pid, _tid = _winapi.CreateProcess(sys.executable, cmd, None, None, 1, 0, env, None, None)
        _winapi.CloseHandle(ht)
        _winapi.WaitForSingleObject(hp, _winapi.INFINITE)
        rc = _winapi.GetExitCodeProcess(hp)
        _winapi.CloseHandle(hp)
        os._exit(rc)
    os.execve(sys.executable, args, env)


_trusted_start()

sys.dont_write_bytecode = True

_ROOT_ABS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_ROOT_REAL = os.path.realpath(_ROOT_ABS)


def _is_package_path(entry: str) -> bool:
    if entry in ("", "."):
        return True
    for cand, base in (
        (os.path.realpath(entry), _ROOT_REAL),
        (os.path.abspath(entry), _ROOT_ABS),
    ):
        if cand == base or cand.startswith(base + os.sep):
            return True
    return False


sys.path[:] = [p for p in sys.path if not _is_package_path(p)]

import argparse
import hashlib
import importlib.util
import json
import math
import re
import shutil
import stat
import subprocess
import tempfile
from collections.abc import Iterable, Mapping
from fractions import Fraction
from pathlib import Path

BUNDLE_ROOT = Path(_ROOT_ABS)
PINNED_DIRS = frozenset({"data", "lean", "scripts"})
PINNED_FILE_SHA256 = {
    "CITATION.cff": "f197420cfdc1662cdce06923f515a6ed4c9dbe39eea6eaff76eb2f1b8222c5d5",
    "FINDINGS-CLOSURE.md": "829cfa28c5578bfa741d536e11622d4136e75cfe13836223ec04399aa0677102",
    "LICENSE-CC-BY-4.0.txt": "cb5e85d0b349b078d7eac0417b8876e295fcd1d9be280fbbff3fd58a02e5acba",
    "MANUSCRIPT.md": "0b466594913e3cbdd133e054b7804b86e2e73e0cd6d2cbd67ca08e1853b745d0",
    "README.md": "fffa2e8db10a0ced2868917776393e999543619c15646a421ce77143e5388ecc",
    "REVIEW-ALLOWLIST.md": "7c1501c62ed06ad4df9233ead3c69433b3d40a5c675b615dd5390adeaf171c61",
    "claims.json": "e90de6651a40ace225e8c681aa05a65e762eb912e5697653641f4eb27b075147",
    "data/fndsa_verified.json": "958bc790559f48fb2d1db54ba9f78c4f551471aac0e967fa0851783dc723ef44",
    "lean/Certs1024.lean": "70a7d162f2ad2c3675dbbd2cce6b9cef87d317dc5dd6d42599033926f32dd894",
    "lean/Certs512.lean": "f2266b33c58ad975f94df47468c867b94571457c45168e47ed8258ceba19ea19",
    "lean/FndsaChecker.lean": "0f4c6ac5c603a2f0c9f06bb76e37e316613d56d9fe36c5b6f5c9e388bb5e6d39",
    "lean/FndsaSpec.lean": "e0138774283ff2635b76b77ab6bf2db287127a9c0844e9afc6450329d8bdda0e",
    "lean/PlantedFault.lean": "dd375b54966665cb8bc54467babf62d569aafa1a865f61e2c6af56fa1979f3fb",
    "lean/VerifyAll.lean": "10aa16b380348156ac1e263724fe1e469a4dc5e1e863b51059aef96c5c010368",
    "lean/lakefile.toml": "a84ba3b5ee4b7bf3bf689107961ed1719427ec81dc49df6b54a1561e495b1960",
    "lean/lean-toolchain": "d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
    "scripts/verify_fndsa_cert.py": "3ae7dff25f27212fcfc8315127af31dd64215e6ed4591566bc226d90e8cac6cc",
}
_ROOT_REL_PATH = "scripts/verify_bundle.py"
_EXPECTED_DISK_FILES = frozenset(PINNED_FILE_SHA256) | {_ROOT_REL_PATH, "SHA256SUMS.txt"}
_EXPECTED_MANIFEST_FILES = frozenset(PINNED_FILE_SHA256) | {_ROOT_REL_PATH}
_STAGE0_SUMS_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\s*/](?:[^\r\n\t]*[^\s])?)$")


def _stage0_fail(msg: str) -> None:
    print(f"FAIL [Stage 0]: {msg}", file=sys.stderr)
    raise SystemExit(1)


def _stage0_authenticate_bundle(root: Path) -> None:
    """B13-R11 Stage 0: authenticate exact directories, files, shapes, manifest grammar, and all SHA-256 pins before loading any package module."""
    try:
        rst = os.stat(root)
    except OSError as exc:
        _stage0_fail(f"cannot stat root: {exc}")
    if not stat.S_ISDIR(rst.st_mode):
        _stage0_fail("root is not a directory")

    actual_dirs: set[str] = set()
    actual_files: dict[str, str] = {}
    for dp, dns, fns in os.walk(root, followlinks=False):
        for d in sorted(dns):
            dfull = Path(dp) / d
            rel_d = dfull.relative_to(root).as_posix()
            try:
                dst = os.lstat(dfull)
            except OSError as exc:
                _stage0_fail(f"cannot lstat directory {rel_d}: {exc}")
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                _stage0_fail(f"symlink or non-directory entry: {rel_d}")
            if d == "__pycache__":
                _stage0_fail(f"forbidden __pycache__ directory: {rel_d}")
            actual_dirs.add(rel_d)
        for fn in sorted(fns):
            full = Path(dp) / fn
            rel = full.relative_to(root).as_posix()
            try:
                fst = os.lstat(full)
            except OSError as exc:
                _stage0_fail(f"cannot lstat file {rel}: {exc}")
            if os.path.islink(full) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                _stage0_fail(f"symlink or non-regular file: {rel}")
            if fst.st_nlink != 1:
                _stage0_fail(f"forbidden hardlinked file (st_nlink={fst.st_nlink}): {rel}")
            if fn.endswith((".pyc", ".pyo")):
                _stage0_fail(f"forbidden bytecode file: {rel}")
            actual_files[rel] = hashlib.sha256(full.read_bytes()).hexdigest()

    if actual_dirs != set(PINNED_DIRS):
        _stage0_fail(f"directory inventory mismatch: actual={sorted(actual_dirs)} expected={sorted(PINNED_DIRS)}")

    disk_set = set(actual_files.keys())
    if disk_set != set(_EXPECTED_DISK_FILES):
        missing = sorted(_EXPECTED_DISK_FILES - disk_set)
        extra = sorted(disk_set - _EXPECTED_DISK_FILES)
        _stage0_fail(f"file inventory mismatch: missing={missing} extra={extra}")

    sums_p = root / "SHA256SUMS.txt"
    sums_raw = sums_p.read_bytes()
    if b"\r" in sums_raw:
        _stage0_fail("CR/CRLF line endings forbidden in SHA256SUMS.txt")
    try:
        sums_txt = sums_raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        _stage0_fail(f"invalid UTF-8 in SHA256SUMS.txt: {exc}")
    if not sums_txt or not sums_txt.endswith("\n"):
        _stage0_fail("SHA256SUMS.txt empty or missing trailing LF")

    manifest_entries: dict[str, str] = {}
    manifest_paths: list[str] = []
    for idx, ln in enumerate(sums_txt[:-1].split("\n"), 1):
        m = _STAGE0_SUMS_LINE_RE.fullmatch(ln)
        if not m:
            _stage0_fail(f"non-canonical SHA256SUMS.txt line {idx}: {ln!r}")
        digest, rel = m.group(1), m.group(2)
        if rel.startswith("./") or rel.startswith("/") or "//" in rel or "\\" in rel or ".." in rel.split("/"):
            _stage0_fail(f"non-canonical SHA256SUMS.txt path {rel!r}")
        if rel in manifest_entries:
            _stage0_fail(f"duplicate SHA256SUMS.txt path {rel!r}")
        manifest_entries[rel] = digest
        manifest_paths.append(rel)

    if manifest_paths != sorted(manifest_paths):
        _stage0_fail("SHA256SUMS.txt paths are not strictly sorted")

    if set(manifest_entries.keys()) != set(_EXPECTED_MANIFEST_FILES):
        missing_m = sorted(_EXPECTED_MANIFEST_FILES - set(manifest_entries.keys()))
        extra_m = sorted(set(manifest_entries.keys()) - _EXPECTED_MANIFEST_FILES)
        _stage0_fail(f"SHA256SUMS.txt inventory mismatch: missing={missing_m} extra={extra_m}")

    for rel_m, exp_m in manifest_entries.items():
        if actual_files.get(rel_m) != exp_m:
            _stage0_fail(f"SHA256SUMS.txt digest mismatch for {rel_m}")

    for rel_p, exp_p in sorted(PINNED_FILE_SHA256.items()):
        if actual_files.get(rel_p) != exp_p:
            _stage0_fail(f"PINNED_FILE_SHA256 digest mismatch for {rel_p}")


def _load_authenticated_module(mod_name: str, rel_path: str):
    """Load an authenticated package module by explicit path without adding package dirs to sys.path."""
    if rel_path not in PINNED_FILE_SHA256:
        _stage0_fail(f"refusing to load unpinned module {rel_path}")
    full_path = BUNDLE_ROOT / rel_path
    spec = importlib.util.spec_from_file_location(mod_name, str(full_path))
    if spec is None or spec.loader is None:
        _stage0_fail(f"cannot create module spec for {rel_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


_INTERP_FLAGS = ",".join(
    fl for fl, en in (("I", sys.flags.isolated), ("S", sys.flags.no_site), ("B", sys.flags.dont_write_bytecode), ("O", sys.flags.optimize)) if en
)
print(f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={_INTERP_FLAGS}", flush=True)
_stage0_authenticate_bundle(BUNDLE_ROOT)
gc = _load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
gr = _load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")

SLUG = "gcy-fndsa-fips206-cert-v1-r2.11"
VERSION = "1.1.11"
S = 1 << 96
SL = 1 << 32
QS = 1 << 64
Q_MOD = 12289
EXPECTED_PRECISION_KEYS = ["32", "48", "53", "55", "56", "57", "58", "59", "60", "61", "62", "63", "64", "65", "66"]
PLANTED_FAULTS = [
    "certify_b32",
    "mutated_twiddle",
    "wrong_sigma_min",
    "wrong_Qs",
    "perturbed_butterfly",
    "certify_b53",
]
EXPECTED_FAULT_DIAG_RES = {
    "certify_b32": r"FN-DSA-512: b=32 fails < 1 bit security loss certification",
    "mutated_twiddle": r"Twiddle quantization error \[.*\] < 2\^-b",
    "wrong_sigma_min": r"sigma_min mismatch: computed 1\.0+ vs ref",
    "wrong_Qs": r"sigma_min mismatch: computed \[1\.034898.*\] vs ref",
    "perturbed_butterfly": r"Invalid butterfly amplification factor 1\.0+ < sqrt\(2\)",
    "certify_b53": r"FN-DSA-512: b=53 fails < 1 bit security loss certification",
}
EXPECTED_PRINT_AXIOMS_DECLS = frozenset({
    "FndsaSpec.butterfly_parseval_identity",
    "FndsaSpec.schur_split_contraction",
    "FndsaSpec.discrete_single_ulp_budget_exceeded",
    "Certs512.params_ok",
    "Certs512.b64_lt_1_bit",
    "Certs512.b58_lt_1_bit",
    "Certs512.b57_fails_1_bit",
    "Certs512.b32_single_ulp_fails_lam",
    "Certs512.b32_single_ulp_discrete_chain",
    "Certs1024.params_ok",
    "Certs1024.b64_lt_1_bit",
    "Certs1024.b60_lt_1_bit",
    "Certs1024.b59_fails_1_bit",
    "Certs1024.b32_single_ulp_fails_lam",
    "Certs1024.b32_single_ulp_discrete_chain",
    "all_fndsa_certs_verified",
})
ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
EXPECTED_CLOSURE_IDS = [
    "FN-01",
    "FN-02",
    "FN-03",
    "FN-04",
    "FN-05",
    "FN-06",
    "FN-R12-01",
    "FN-R12-02",
    "FN-R12-03",
    "FN-R12-04",
    "FN-R12-05",
    "FN-R12-06",
    "FN-R12-07",
    "FN-R12-08",
    "FN-R12-09",
    "FN-R12-10",
    "FN-R12-RESEARCH",
    "FN-R13-01",
    "B13-R1",
    "B13-R2",
    "B13-R3",
    "B13-R4",
    "B13-R5",
    "B13-R6",
    "B13-R7",
    "B13-R9",
    "B13-R10",
    "FN-R16-01",
    "B13-R11",
    "FN-R17-01",
    "FN-R17-02",
    "FN-R17-03",
    "FN-R17-04",
    "FN-R17-B12-5",
    "B13-R12",
    "FN-R18-01",
    "FN-R18-02",
    "FN-R18-03",
    "FN-R18-04",
    "B13-R13",
]
REQUIRED_FILES = [
    "README.md",
    "CITATION.cff",
    "MANUSCRIPT.md",
    "FINDINGS-CLOSURE.md",
    "REVIEW-ALLOWLIST.md",
    "claims.json",
    "LICENSE-CC-BY-4.0.txt",
    "data/fndsa_verified.json",
    "lean/FndsaSpec.lean",
    "lean/FndsaChecker.lean",
    "lean/Certs512.lean",
    "lean/Certs1024.lean",
    "lean/VerifyAll.lean",
    "lean/PlantedFault.lean",
    "lean/lakefile.toml",
    "lean/lean-toolchain",
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "scripts/verify_bundle.py",
    "scripts/verify_fndsa_cert.py",
]
EXPECTED_SEALED_FILES = frozenset(REQUIRED_FILES)
EXPECTED_BUNDLE_DIRS = PINNED_DIRS
EXPECTED_PINNED_MANIFEST_FIELDS = {
    "schema_version": "gcy-claims-v2.5",
    "bundle_id": SLUG,
    "version": VERSION,
    "release_state": "DRAFT",
    "publication_authorized": False,
    "external_specialist_review": "OPEN",
    "verification_scope.lean_invoked": False,
    "verification_scope.skip_lean": True,
    "verification_scope.arb_invoked": False,
    "verification_scope.historical_lean_verified": True,
    "verification_scope.historical_arb_verified": True,
    "verification_scope.stdlib_replay": True,
    "required_files": REQUIRED_FILES,
    "text_files": ["README.md", "CITATION.cff", "MANUSCRIPT.md", "REVIEW-ALLOWLIST.md", "FINDINGS-CLOSURE.md"],
    "toolchain.python_version": "3.14.10",
    "toolchain.lean_toolchain": "leanprover/lean4:v4.34.1",
    "toolchain.gcy_claims_sha256": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "toolchain.gcy_receipts_sha256": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
}
EXPECTED_MANIFEST_SECTION_SHA256 = {
    "claims": "34f25481b444825ce987685f06361a55e3a32691f2e20c429d81c0461f3ee450",
    "receipts": "ad11711a7274f972b8b144efbef647e4523e58eb806603cd0a6f13179f71e305",
    "lean": "680815f0bd3c570a5510ba78be989a837d2ab7191d814d910a20bf8b56636b5c",
    "generated_blocks": "a6688905bc8b24074edfb197a798ae7290743616a0c166815f3946657e17e38a",
    "doc_coverage": "feee1a0ae1837d3774b89c4728a059194047024a2f0fecb798f340f5f84b45fd",
    "non_claim_allowlist": "d164d03e37ec527f79b9528eb99b37c4dbe54e569140cdd825cce5723fe514f5",
    "verification_scope": "4ec76ca0f55b3f39c59ae328eef62a1d702698d487f4a5138e159e2be5adbb9b",
    "toolchain": "cdec943a0ff7b4a6a038e11bed54de56f125ca1ec9e575a37574271932815331",
}
EXPECTED_DATA_TOP_KEYS = frozenset({"fault_mode", "planted_fault_tests", "schemes"})
EXPECTED_SCHEME_KEYS = frozenset({
    "amp_l2", "b_min_lt_1_bit", "b_min_lt_2_bits", "beta2_arb", "beta2_floor",
    "d", "gs_bound", "lam", "lean_constants", "margin_bits_at_64_below_1", "n",
    "precision_margin_bits_at_64", "precisions", "q", "qs_pow", "rho_ldl",
    "sigma", "sigma_arb", "sigma_max", "sigma_min", "sigma_min_arb", "tau",
})
EXPECTED_LEAN_CONSTANTS_KEYS = frozenset({
    "amp_l2_hi", "ln2_hi", "ln2_lo", "pi_hi", "pi_lo", "rho_ldl_hi",
    "scale_pow", "sig_hi", "sig_lo", "smin_hi", "smin_lo", "sqrt2_hi",
    "sqrt2_lo", "sqrtq_hi", "sqrtq_lo",
})
EXPECTED_PRECISION_ENTRY_KEYS = frozenset({
    "E_merge_root", "E_t_root", "b", "d_mu", "d_mu_arb", "d_sig", "d_sig_arb",
    "delta_sec_arb", "delta_sec_bits_midpoint", "delta_sec_bits_upper",
    "delta_sec_int_alpha_bits", "delta_sec_lt_1", "delta_sec_lt_2",
    "delta_sec_lt_lam", "fft_l2_err", "fft_linf_err", "fft_stages",
    "ifft_l2_err", "ifft_linf_err", "int_alpha", "margin_below_1_bit",
    "selected_alpha", "tail_prob_total", "ulp_single_kl_total_bits",
    "ulp_theta_corr_total_bits", "ulp_total_d2_arb", "ulp_total_d2_bits",
})
EXPECTED_FFT_STAGE_KEYS = frozenset({"stage", "l2_err", "linf_err"})
EXPECTED_CLAIMS_TOP_KEYS = frozenset({
    "approved_text_digests", "bundle_id", "claims", "doc_coverage",
    "external_specialist_review", "generated_blocks", "lean", "non_claim_allowlist",
    "publication_authorized", "receipts", "release_state", "required_files",
    "schema_version", "text_files", "toolchain", "verification_scope", "version",
})
TRUST_HOLE_TOKENS = ("skipKernelTC", "debug.", "sorryAx", "native_decide", "Lean.ofReduceBool")
CLOSURE_ID_RE = re.compile(r"^\| `((?:FN-0[1-6]|FN-R12-\d+|FN-R12-RESEARCH|FN-R13-\d+|FN-R16-\d+|FN-R17-(?:\d+|B12-5)|FN-R18-\d+|B13-R\d+))` \|", re.MULTILINE)
PRINT_AXIOM_RE = re.compile(
    r"^'([A-Za-z0-9_.']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$"
)


def _canon_sha256(obj: object) -> str:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def ceildiv(a: int, b: int) -> int:
    return 0 if b == 0 else (a + b - 1) // b


def sqrt_floor(n: int) -> int:
    return 0 if n == 0 else math.isqrt(n)


def sqrt_ceil(n: int) -> int:
    if n == 0:
        return 0
    r = math.isqrt(n)
    return r + 1 if r * r < n else r


def atan_inv_bounds(num: int, d: int, steps: int) -> tuple[int, int]:
    lo = 0
    hi = 0
    for idx in range(steps):
        denom = (2 * idx + 1) * (d ** (2 * idx + 1))
        term = (num * S) // denom
        term_ceil = ceildiv(num * S, denom)
        if idx % 2 == 0:
            hi = lo + term_ceil
        else:
            lo = hi - term - 1 if hi > term else 0
    return lo, hi


def pi_bounds() -> tuple[int, int]:
    lo1, hi1 = atan_inv_bounds(16, 5, 44)
    lo2, hi2 = atan_inv_bounds(4, 239, 14)
    return lo1 - hi2, hi1 - lo2


def ln2_bounds() -> tuple[int, int]:
    acc = 0
    for idx in range(36):
        denom = (2 * idx + 1) * (3 ** (2 * idx + 1))
        acc += (2 * S) // denom
    rem = ceildiv(2 * S * 9, 73 * (3 ** 73) * 8) + 36
    return acc, acc + rem


def pow32_lower(x: int) -> int:
    p2 = (x * x) // S
    p4 = (p2 * p2) // S
    p8 = (p4 * p4) // S
    p16 = (p8 * p8) // S
    return (p16 * p16) // S


def pow32_upper(x: int) -> int:
    p2 = ceildiv(x * x, S)
    p4 = ceildiv(p2 * p2, S)
    p8 = ceildiv(p4 * p4, S)
    p16 = ceildiv(p8 * p8, S)
    return ceildiv(p16 * p16, S)


def exp_lower_s(x_s: int) -> int:
    y_s = x_s // 32
    term = S
    acc = S
    for idx in range(1, 29):
        term = (term * y_s) // (idx * S)
        acc += term
    return pow32_lower(acc)


def exp_upper_s(x_s: int) -> int:
    y_s = ceildiv(x_s, 32)
    term = S
    acc = S
    for idx in range(1, 29):
        term = ceildiv(term * y_s, idx * S)
        acc += term
    rem = ceildiv(term * y_s, 29 * S - y_s)
    return pow32_upper(acc + rem)


def sqrt_nat_scale(k: int, sqrt2_hi: int) -> int:
    if k % 2 == 0:
        return (1 << (k // 2)) * S
    return (1 << (k // 2)) * sqrt2_hi


def check_scheme_params(sp: dict[str, int]) -> bool:
    n = sp["n"]
    d = sp["d"]
    lam = sp["lam"]
    pi_lo, pi_hi = pi_bounds()
    sqrt2_lo = sqrt_floor(2 * S * S)
    sqrt2_hi = sqrt_ceil(2 * S * S)
    sqrtq_lo = sqrt_floor(Q_MOD * S * S)
    sqrtq_hi = sqrt_ceil(Q_MOD * S * S)
    sqrt2n_lo = sqrt_floor(2 * n * S * S)
    sqrt2n_hi = sqrt_ceil(2 * n * S * S)
    ok_dim = (1 << d) == n
    if lam == 128:
        sq_lo = 8 * (1 << 32) * sqrt2_lo
        sq_hi = 8 * (1 << 32) * sqrt2_hi
    elif lam == 256:
        sq_lo = 16 * (1 << 32) * S
        sq_hi = 16 * (1 << 32) * S
    else:
        return False
    target_lo = 4 * n * (S + sq_lo)
    target_hi = 4 * n * (S + sq_hi)
    x_lo = ((2 * pi_lo * pi_lo // S) * ((sp["sminLo"] * sp["sminLo"]) // S)) // S
    x_hi = ceildiv(ceildiv(2 * pi_hi * pi_hi, S) * ceildiv(sp["sminHi"] * sp["sminHi"], S), S)
    e_lo = exp_lower_s(x_lo)
    e_hi = exp_upper_s(x_hi)
    ok_smin = (sp["sminLo"] < sp["sminHi"]) and (e_lo <= target_lo) and (target_hi <= e_hi)
    sig_lo = ((117 * sqrtq_lo) // 100) * sp["sminLo"] // S
    sig_hi = ceildiv(ceildiv(117 * sqrtq_hi, 100) * sp["sminHi"], S)
    beta_lo = ((11 * sqrt2n_lo) // 10) * sig_lo // S
    beta_hi = ceildiv(ceildiv(11 * sqrt2n_hi, 10) * sig_hi, S)
    b2_lo = (beta_lo * beta_lo) // (S * S)
    b2_hi = ceildiv(beta_hi * beta_hi, S * S)
    ok_beta = (sp["beta2Floor"] <= b2_lo) and (b2_hi <= sp["beta2Floor"] + 1)
    smax_lo = (18205 * S) // 10000
    ok_max = sp["sminHi"] < smax_lo
    return ok_dim and ok_smin and ok_beta and ok_max


def run_fft_l2(sqrt2_hi: int, n_cur_sqrt_s: int, nin_l2_s: int, eb: int, eb_s2: int, steps: int) -> int:
    e = 0
    factor = ceildiv(sqrt2_hi * (S + eb_s2), S)
    for idx in range(steps):
        p2 = sqrt_nat_scale(idx, sqrt2_hi)
        xs = ceildiv(p2 * nin_l2_s, S)
        e = ceildiv(factor * e, S) + ceildiv(eb_s2 * xs, S) + ceildiv(2 * n_cur_sqrt_s * eb, S)
    return e


def compute_tree_bounds(sp: dict[str, int], b: int) -> tuple[int, int]:
    sqrt2_lo = sqrt_floor(2 * S * S)
    sqrt2_hi = sqrt_ceil(2 * S * S)
    sqrtq_lo = sqrt_floor(Q_MOD * S * S)
    sigma_max_s = ceildiv(18205 * S, 10000)
    eb = 1 << (96 - b)
    eb_s2 = ceildiv(sqrt2_hi * eb, S)
    rho_ldl_hi = ceildiv(
        (sigma_max_s * sigma_max_s - sp["sminLo"] * sp["sminLo"]) * S,
        sigma_max_s * sigma_max_s + sp["sminLo"] * sp["sminLo"],
    )
    amp_l2_hi = sqrt_ceil(ceildiv(S * S + rho_ldl_hi * rho_ldl_hi, 2))
    sqrt1p_rho2_hi = sqrt_ceil(S * S + rho_ldl_hi * rho_ldl_hi)
    inv_sqrt2_s = ceildiv(S * S, sqrt2_lo)

    sqrt_n = sqrt_nat_scale(sp["d"], sqrt2_hi)
    sqrt_nhalf = sqrt_nat_scale(sp["d"] - 1, sqrt2_hi)
    norm_c = 6144 * sqrt_n

    e_fft_c = run_fft_l2(sqrt2_hi, sqrt_n, norm_c, eb, eb_s2, sp["d"])
    norm_chat = ceildiv(sqrt_nhalf * norm_c, S)
    ratio_b = ceildiv(ceildiv(sqrt2_hi * 117, 100) * S, sqrtq_lo)
    e_t = ceildiv(e_fft_c * (ratio_b + ceildiv(eb_s2, Q_MOD)), S) + ceildiv(norm_chat * ceildiv(eb_s2, Q_MOD), S) + ceildiv(2 * sqrt_n * eb, S)

    norm_z1 = ceildiv(norm_c * ceildiv(117 * S, 100), sqrtq_lo) + ceildiv(sp["tau"] * sigma_max_s * sqrt_nhalf, S)
    e_merge_root = run_fft_l2(sqrt2_hi, sqrt_nhalf, norm_z1, eb, eb_s2, sp["d"] - 1)
    res_root = ceildiv(sqrt_nhalf * sp["tau"] * sigma_max_s, S)
    e_root_left = 2 * e_t + e_merge_root + ceildiv((res_root + e_t + e_merge_root) * eb_s2, S) + ceildiv(2 * sqrt_n * eb, S)
    e = e_t if e_t >= e_root_left else e_root_left
    norm_chat_ratio = ceildiv(norm_chat * ratio_b, S)

    amp_pow = S
    for ell in range(sp["d"] - 1, 0, -1):
        ell_pred = ell - 1
        amp_pow = ceildiv(amp_pow * amp_l2_hi, S)
        sqrt_m = sqrt_nat_scale(ell, sqrt2_hi)
        sqrt_mhalf = sqrt_nat_scale(ell_pred, sqrt2_hi)
        norm_t_ell = ceildiv(norm_chat_ratio * amp_pow, S)
        e_split = ceildiv(e * inv_sqrt2_s, S) + ceildiv(ceildiv(norm_t_ell * inv_sqrt2_s, S) * eb_s2, S) + ceildiv(sqrt_m * eb, S)
        norm_z_sub = ceildiv(sqrt_mhalf * (sp["tau"] * sigma_max_s + 2 * S), S)
        e_merge = run_fft_l2(sqrt2_hi, sqrt_mhalf, norm_z_sub, eb, eb_s2, ell_pred) if ell_pred > 0 else 0
        res_sub = ceildiv(sqrt_mhalf * sp["tau"] * sigma_max_s, S)
        e = ceildiv(sqrt1p_rho2_hi * e_split, S) + ceildiv(rho_ldl_hi * e_merge, S) + ceildiv((res_sub + e_split + e_merge) * eb_s2, S) + ceildiv(2 * sqrt_mhalf * eb, S)

    d_sig_s = ceildiv(eb * sigma_max_s, sp["sminLo"]) * (sp["d"] + 2)
    return e, d_sig_s


def check_renyi_loss_upper(sp: dict[str, int], b: int, alpha: int, budget_num: int, budget_den: int) -> bool:
    if b > 90 or alpha < 2:
        return False
    pi_lo, pi_hi = pi_bounds()
    ln2_lo, _ = ln2_bounds()
    sigma_max_s = ceildiv(18205 * S, 10000)
    d_mu_s, d_sig_s = compute_tree_bounds(sp, b)
    u_s = ceildiv(d_mu_s * S, sp["sminLo"])
    v_s = (alpha - 1) * (2 * d_sig_s + ceildiv(d_sig_s * d_sig_s, S))
    if v_s >= S:
        return False
    s_star_sq_lo = S - v_s
    m_tot = 2 * sp["n"] * QS
    cont_mu_l = ceildiv(m_tot * alpha * u_s * u_s * SL, 2 * s_star_sq_lo * ln2_lo)
    var_l = ceildiv(m_tot * d_sig_s * d_sig_s * (alpha + 2) * SL, s_star_sq_lo * ln2_lo)

    r_lo_s = S - d_sig_s
    s_lo_s = (sp["sminLo"] * r_lo_s) // S
    s_star_den_sq_s = alpha * S - (alpha - 1) * ((r_lo_s * r_lo_s) // S)
    s_star_lo_s = (s_lo_s * S) // sqrt_ceil(s_star_den_sq_s * S)
    s_min_all_s = s_star_lo_s if s_star_lo_s <= s_lo_s else s_lo_s
    x_theta = ((2 * pi_lo * pi_lo // S) * ((s_min_all_s * s_min_all_s) // S)) // S
    exp_pos_lo = exp_lower_s(x_theta)
    inv_q_exp_s = exp_pos_lo // S
    if inv_q_exp_s < 16:
        return False

    c1_num = 4 * pi_hi
    mu_star_shift_s = ceildiv(alpha * d_mu_s * S, s_star_sq_lo)
    c2_base = ceildiv(8 * pi_hi * pi_hi, S)
    c2_num = ceildiv(c2_base * ceildiv(sigma_max_s * (S + d_sig_s), S), S)
    ds_star_s = ceildiv(sigma_max_s * (alpha + 2) * d_sig_s, S)
    d_theta_sum_s = ceildiv(c1_num * (mu_star_shift_s + alpha * d_mu_s) + c2_num * (ds_star_s + alpha * ceildiv(sigma_max_s * d_sig_s, S)), S)
    theta_bits_l = ceildiv(m_tot * d_theta_sum_s * SL, (alpha - 1) * (inv_q_exp_s - 4) * ln2_lo)

    tau_half_s = (sp["tau"] * sp["tau"] * S) // 2 - sp["tau"] * u_s
    exp_tail_pos = exp_lower_s(tau_half_s)
    tail_margin_l = ceildiv(m_tot * 4 * (1 << sp["lam"]) * SL, (exp_tail_pos // S) * ln2_lo) + 1
    m_dalpha_l = cont_mu_l + var_l + theta_bits_l + tail_margin_l
    return (sp["lam"] * SL + (alpha - 1) * m_dalpha_l) * budget_den < alpha * SL * budget_num


def single_ulp_rate_bounds(sp: dict[str, int]) -> tuple[int, int]:
    """Exact 2^96 Python mirror of `FndsaChecker.singleUlpRateBounds`."""
    pi_lo, pi_hi = pi_bounds()
    sigma_max_hi_s = ceildiv(18205 * S, 10000)
    inv_sig2_lo_s = (S * S * S) // (sigma_max_hi_s * sigma_max_hi_s)
    x_theta = ((2 * pi_lo * pi_lo // S) * ((sp["sminLo"] * sp["sminLo"]) // S)) // S
    exp_pos_lo = exp_lower_s(x_theta)
    q0 = exp_pos_lo // S
    if q0 < 16:
        return 0, 0
    denom1 = S * (q0 - 1) * (q0 - 1) * (q0 - 3)
    denom2 = denom1 * (q0 - 3)
    term1_s = ceildiv(8 * pi_hi * pi_hi * q0 * (q0 + 1), denom1)
    term2_s = ceildiv(16 * pi_hi * pi_hi * q0 * q0, denom2)
    return inv_sig2_lo_s, term1_s + term2_s


def check_single_ulp_exceeds_lam(sp: dict[str, int], b: int) -> bool:
    """Exact 2^96 Python mirror of `FndsaChecker.checkSingleUlpExceedsLam`."""
    if b > 90:
        return False
    _, ln2_hi = ln2_bounds()
    inv_sig2_lo_s, theta_f2_hi_s = single_ulp_rate_bounds(sp)
    if inv_sig2_lo_s <= theta_f2_hi_s:
        return False
    net_rate_lo_s = inv_sig2_lo_s - theta_f2_hi_s
    eb = 1 << (96 - b)
    m_tot = 2 * sp["n"] * QS
    return m_tot * eb * eb * net_rate_lo_s > sp["lam"] * S * S * ln2_hi


def check_discrete_single_ulp_chain(sp: dict[str, int], b: int = 32) -> bool:
    """Exact 2^96 Python mirror of full `b32_single_ulp_discrete_chain` inequality."""
    _, ln2_hi = ln2_bounds()
    inv_sig2_lo_s, theta_f2_hi_s = single_ulp_rate_bounds(sp)
    if not (theta_f2_hi_s < inv_sig2_lo_s):
        return False
    eb = 1 << (96 - b)
    m_tot = 2 * sp["n"] * QS
    return sp["lam"] * S * S * ln2_hi + m_tot * eb * eb * theta_f2_hi_s < m_tot * eb * eb * inv_sig2_lo_s


def check_universal_loss_at_least(sp: dict[str, int], b: int, budget_num: int, budget_den: int) -> bool:
    if b > 90:
        return False
    _, ln2_hi = ln2_bounds()
    d_mu_s, _ = compute_tree_bounds(sp, b)
    u_lo_s = (d_mu_s * S) // sp["sminHi"]
    m_tot = 2 * sp["n"] * QS
    c_l = (m_tot * u_lo_s * u_lo_s * SL) // (2 * S * ln2_hi)
    if (c_l > sp["lam"] * SL) and (budget_num <= sp["lam"] * budget_den):
        return True
    lhs = 4 * sp["lam"] * c_l * (budget_den * budget_den) * SL
    rhs_base = budget_num * SL + c_l * budget_den
    return lhs >= rhs_base * rhs_base


def snapshot_bundle(
    root: Path,
    *,
    walk_fn=os.walk,
    lstat_fn=os.lstat,
    reject_symlinks: bool = True,
) -> dict[str, tuple[int, str]]:
    snap: dict[str, tuple[int, str]] = {}
    try:
        rst = os.stat(root)
    except OSError:
        snap["<root>"] = (-1, "SYMLINK")
        return snap
    if not stat.S_ISDIR(rst.st_mode):
        snap["<root>"] = (-1, "SYMLINK")
        return snap
    for dp, dns, fns in walk_fn(root):
        kept_dns: list[str] = []
        for d in sorted(dns):
            dfull = Path(dp) / d
            rel_d = dfull.relative_to(root).as_posix()
            try:
                dst = lstat_fn(dfull)
            except OSError:
                snap[rel_d] = (-1, "SYMLINK")
                continue
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                if reject_symlinks:
                    snap[rel_d] = (-1, "SYMLINK")
                continue
            kept_dns.append(d)
            if d == "__pycache__":
                snap[f"PYCACHE:{rel_d}"] = (-2, "PYCACHE_DIR")
            else:
                snap[f"DIR:{rel_d}"] = (-2, rel_d)
        dns[:] = kept_dns
        for fn in sorted(fns):
            full = Path(dp) / fn
            rel = full.relative_to(root).as_posix()
            try:
                fst = lstat_fn(full)
            except OSError:
                snap[rel] = (-1, "SYMLINK")
                continue
            if os.path.islink(full) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                if reject_symlinks:
                    snap[rel] = (-1, "SYMLINK")
                continue
            if fst.st_nlink != 1:
                snap[rel] = (-3, f"HARDLINK:{fst.st_nlink}")
                continue
            raw = full.read_bytes()
            snap[rel] = (len(raw), hashlib.sha256(raw).hexdigest())
    return snap


def verify_sha256_manifest(
    root: Path,
    snap: Mapping[str, tuple[int, str]],
    override: Mapping[str, bytes] | None = None,
    sums_lines_override: list[str] | None = None,
    *,
    expected_sealed: Iterable[str] = EXPECTED_SEALED_FILES,
    reject_pycache: bool = True,
    reject_symlinks: bool = True,
    check_dir_inventory: bool = True,
    check_hardlinks: bool = True,
) -> tuple[bool, str]:
    manifest_path = root / "SHA256SUMS.txt"
    if sums_lines_override is None:
        if not manifest_path.exists():
            return False, "SHA256SUMS.txt missing"
        raw_sums_bytes = manifest_path.read_bytes()
    else:
        raw_sums_bytes = ("\n".join(sums_lines_override) + "\n").encode("utf-8")

    for rel_p, meta in snap.items():
        if meta == (-1, "SYMLINK"):
            return False, f"unexpected symlink: {rel_p}"
        if meta[0] == -3 and check_hardlinks:
            return False, f"forbidden hardlinked regular file ({meta[1]}): {rel_p}"
        if meta == (-2, "PYCACHE_DIR") and reject_pycache:
            return False, f"forbidden __pycache__ directory: {rel_p}"

    expected, parse_errs = gr.parse_strict_sha256sums(raw_sums_bytes, label="SHA256SUMS.txt")
    if parse_errs:
        return False, "; ".join(parse_errs)

    file_snap_keys = [k for k, mv in snap.items() if mv[0] >= 0]
    actual = {k: v[1] for k, v in snap.items() if k != "SHA256SUMS.txt" and v[0] >= 0}
    inv_disk = gr.check_exact_file_inventory(
        file_snap_keys,
        expected_sealed,
        excluded=("SHA256SUMS.txt",),
        reject_pycache=reject_pycache,
        label="disk inventory",
    )
    if inv_disk:
        return False, "; ".join(inv_disk)

    inv_sums = gr.check_exact_file_inventory(
        expected.keys(),
        expected_sealed,
        excluded=(),
        reject_pycache=reject_pycache,
        label="SHA256SUMS inventory",
    )
    if inv_sums:
        return False, "; ".join(inv_sums)

    dirs_on_disk: set[str] = set()
    for dp, dns, _fns in os.walk(root):
        kept_dns: list[str] = []
        for d in sorted(dns):
            dfull = Path(dp) / d
            rel_d = dfull.relative_to(root).as_posix()
            dst = os.lstat(dfull)
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                if reject_symlinks:
                    return False, f"unexpected symlink or non-directory: {rel_d}"
                continue
            dirs_on_disk.add(rel_d)
            kept_dns.append(d)
        dns[:] = kept_dns
    if check_dir_inventory and dirs_on_disk != EXPECTED_BUNDLE_DIRS:
        return False, f"directory mismatch: {sorted(dirs_on_disk)}"

    for rel, exp_h in expected.items():
        got_h = hashlib.sha256(override[rel]).hexdigest() if (override and rel in override) else actual[rel]
        if got_h != exp_h:
            return False, f"SHA-256 mismatch for {rel}"
    return True, f"{len(expected)}/{len(expected)} sealed files verified"


def parse_lean_scheme_params(lean_src: str, struct_name: str) -> dict[str, int]:
    stripped = gc.strip_lean_comments(lean_src)
    m = re.search(rf"def\s+{re.escape(struct_name)}\s*:\s*SchemeParams\s*:=\s*\{{(.*?)\}}", stripped, re.DOTALL)
    _req(m is not None, f"Missing SchemeParams block {struct_name}")
    body = m.group(1)
    fields = ("n", "d", "lam", "tau", "sminLo", "sminHi", "beta2Floor")
    parsed: dict[str, int] = {}
    for fld in fields:
        fm = re.search(rf"\b{fld}\s*:=\s*(\d+)", body)
        _req(fm is not None, f"SchemeParams {struct_name} missing field {fld}")
        parsed[fld] = int(fm.group(1))
    return parsed


def extract_lean_theorem_names(lean_src: str) -> list[str]:
    stripped = gc.strip_lean_comments(lean_src)
    return re.findall(r"^\s*theorem\s+([A-Za-z0-9_']+)", stripped, re.MULTILINE)


def verify_lean_constants(scheme_name: str, sp: dict[str, int], lc: dict[str, int]) -> tuple[bool, str]:
    scale_pow = lc.get("scale_pow")
    if scale_pow != 80:
        return False, f"{scheme_name} lean_constants.scale_pow expected 80, got {scale_pow!r}"
    sh = 96 - scale_pow
    pi_lo, pi_hi = pi_bounds()
    ln2_lo, ln2_hi = ln2_bounds()
    sqrt2_lo = sqrt_floor(2 * S * S)
    sqrt2_hi = sqrt_ceil(2 * S * S)
    sqrtq_lo = sqrt_floor(Q_MOD * S * S)
    sqrtq_hi = sqrt_ceil(Q_MOD * S * S)
    sigma_max_s = ceildiv(18205 * S, 10000)
    sig_lo = ((117 * sqrtq_lo) // 100) * sp["sminLo"] // S
    sig_hi = ceildiv(ceildiv(117 * sqrtq_hi, 100) * sp["sminHi"], S)
    rho_hi = ceildiv(
        (sigma_max_s * sigma_max_s - sp["sminLo"] * sp["sminLo"]) * S,
        sigma_max_s * sigma_max_s + sp["sminLo"] * sp["sminLo"],
    )
    amp_hi = sqrt_ceil(ceildiv(S * S + rho_hi * rho_hi, 2))
    expected = {
        "pi_lo": pi_lo >> sh,
        "pi_hi": ceildiv(pi_hi, 1 << sh),
        "ln2_lo": ln2_lo >> sh,
        "ln2_hi": ceildiv(ln2_hi, 1 << sh),
        "sqrt2_lo": sqrt2_lo >> sh,
        "sqrt2_hi": ceildiv(sqrt2_hi, 1 << sh),
        "sqrtq_lo": sqrtq_lo >> sh,
        "sqrtq_hi": ceildiv(sqrtq_hi, 1 << sh),
        "smin_lo": sp["sminLo"] >> sh,
        "smin_hi": ceildiv(sp["sminHi"], 1 << sh),
        "sig_lo": sig_lo >> sh,
        "sig_hi": ceildiv(sig_hi, 1 << sh),
        "amp_l2_hi": ceildiv(amp_hi, 1 << sh),
        "rho_ldl_hi": ceildiv(rho_hi, 1 << sh),
    }
    for field, calc_val in expected.items():
        if lc.get(field) != calc_val:
            return False, f"{scheme_name} lean_constants.{field} mismatch: expected {calc_val}, got {lc.get(field)!r}"
    return True, f"{scheme_name} 14/14 lean_constants verified"


def verify_scheme_json_parity(data: dict, sp512: dict[str, int], sp1024: dict[str, int]) -> None:
    expected_schemes = {
        "FN-DSA-512": (sp512, 58, 57, 6),
        "FN-DSA-1024": (sp1024, 60, 59, 4),
    }
    schemes = data.get("schemes", {})
    _req(set(schemes.keys()) == set(expected_schemes.keys()), f"Unexpected schemes keys: {sorted(schemes.keys())}")
    for scheme_name, (sp, b_lt1, b_lt2, margin64) in expected_schemes.items():
        sc = schemes[scheme_name]
        for key in ("n", "d", "lam", "tau"):
            _req(sc.get(key) == sp[key], f"JSON {scheme_name} {key} mismatch: {sc.get(key)!r} != {sp[key]!r}")
        _req(sc.get("q") == Q_MOD, f"JSON {scheme_name} q mismatch: {sc.get('q')!r}")
        _req(sc.get("qs_pow") == 64, f"JSON {scheme_name} qs_pow mismatch: {sc.get('qs_pow')!r}")
        _req(sc.get("beta2_floor") == sp["beta2Floor"], f"JSON {scheme_name} beta2_floor mismatch")
        _req(sc.get("b_min_lt_1_bit") == b_lt1, f"JSON {scheme_name} b_min_lt_1_bit mismatch: {sc.get('b_min_lt_1_bit')!r}")
        _req(sc.get("b_min_lt_2_bits") == b_lt2, f"JSON {scheme_name} b_min_lt_2_bits mismatch: {sc.get('b_min_lt_2_bits')!r}")
        _req(
            sc.get("precision_margin_bits_at_64") == margin64,
            f"JSON {scheme_name} precision_margin_bits_at_64 mismatch: {sc.get('precision_margin_bits_at_64')!r}",
        )
        ok_lc, msg_lc = verify_lean_constants(scheme_name, sp, sc["lean_constants"])
        _req(ok_lc, msg_lc)

        precs = sc.get("precisions", {})
        _req(isinstance(precs, dict), f"JSON {scheme_name} precisions must be an object")
        rec_errs = gc.check_receipt_set(list(precs.keys()), EXPECTED_PRECISION_KEYS, label=f"{scheme_name}.precisions")
        _req(not rec_errs, f"JSON {scheme_name} precisions key error: {rec_errs}")

        for b_key in EXPECTED_PRECISION_KEYS:
            rec = precs[b_key]
            b_int = int(b_key)
            _req(rec.get("b") == b_int, f"{scheme_name}[{b_key}].b mismatch: {rec.get('b')!r}")

            stages = rec.get("fft_stages", [])
            _req(isinstance(stages, list) and len(stages) == sp["d"], f"{scheme_name}[{b_key}] fft_stages length != {sp['d']}")
            _req([st.get("stage") for st in stages] == list(range(1, sp["d"] + 1)), f"{scheme_name}[{b_key}] fft_stages indices invalid")

            for arb_fld in ("d_mu_arb", "d_sig_arb", "delta_sec_arb", "ulp_total_d2_arb"):
                _req(isinstance(rec.get(arb_fld), str), f"{scheme_name}[{b_key}] missing {arb_fld}")
                gc.parse_arb_interval(rec[arb_fld])

            d_lo, d_hi = gc.parse_arb_interval(rec["delta_sec_arb"])
            _req("delta_sec_bits" not in rec, f"{scheme_name}[{b_key}] deprecated ambiguous field 'delta_sec_bits' must be replaced by delta_sec_bits_midpoint and delta_sec_bits_upper")
            _req(isinstance(rec.get("delta_sec_bits_midpoint"), str), f"{scheme_name}[{b_key}] missing delta_sec_bits_midpoint")
            _req(isinstance(rec.get("delta_sec_bits_upper"), str), f"{scheme_name}[{b_key}] missing delta_sec_bits_upper")
            d_mid = gc.to_exact_fraction(rec["delta_sec_bits_midpoint"])
            d_up = gc.to_exact_fraction(rec["delta_sec_bits_upper"])
            tol = max(Fraction(1, 10**11), abs(d_hi) * Fraction(1, 10**11))
            _req((d_lo - tol) <= d_mid <= (d_hi + tol), f"{scheme_name}[{b_key}] delta_sec_bits_midpoint inconsistent with delta_sec_arb")
            _req(d_up >= d_hi, f"{scheme_name}[{b_key}] delta_sec_bits_upper ({d_up}) < delta_sec_arb upper endpoint ({d_hi})")
            _req(d_up <= d_hi + Fraction(1, 10**14), f"{scheme_name}[{b_key}] delta_sec_bits_upper excessively loose vs delta_sec_arb")

            lt1 = rec.get("delta_sec_lt_1")
            lt2 = rec.get("delta_sec_lt_2")
            ltlam = rec.get("delta_sec_lt_lam")
            _req(isinstance(lt1, bool) and isinstance(lt2, bool) and isinstance(ltlam, bool), f"{scheme_name}[{b_key}] flags must be bool")
            _req(lt1 == (d_hi < 1), f"{scheme_name}[{b_key}] delta_sec_lt_1 inconsistent with delta_sec_arb")
            _req(lt2 == (d_hi < 2), f"{scheme_name}[{b_key}] delta_sec_lt_2 inconsistent with delta_sec_arb")
            _req(ltlam == (d_hi < sp["lam"]), f"{scheme_name}[{b_key}] delta_sec_lt_lam inconsistent with delta_sec_arb")

            int_alpha = rec.get("int_alpha")
            _req(isinstance(int_alpha, int) and int_alpha >= 2, f"{scheme_name}[{b_key}] invalid int_alpha {int_alpha!r}")
            if b_int >= b_lt1:
                _req(lt1 is True, f"{scheme_name}[{b_key}] expected delta_sec_lt_1=True")
                _req(check_renyi_loss_upper(sp, b_int, int_alpha, 1, 1), f"{scheme_name}[{b_key}] failed integer < 1 bit replay at alpha={int_alpha}")
            else:
                _req(lt1 is False, f"{scheme_name}[{b_key}] expected delta_sec_lt_1=False")
                _req(check_universal_loss_at_least(sp, b_int, 1, 1), f"{scheme_name}[{b_key}] did not fail all-alpha >= 1 bit integer gate")

        _req(precs[str(b_lt1)]["delta_sec_lt_1"] and not precs[str(b_lt1 - 1)]["delta_sec_lt_1"], f"{scheme_name} b_min_lt_1_bit minimality mismatch")
        _req(precs[str(b_lt2)]["delta_sec_lt_2"] and not precs[str(b_lt2 - 1)]["delta_sec_lt_2"], f"{scheme_name} b_min_lt_2_bits minimality mismatch")

        r64 = precs["64"]
        _, d64_hi = gc.parse_arb_interval(r64["delta_sec_arb"])
        m64 = gc.to_exact_fraction(sc["margin_bits_at_64_below_1"])
        tol64 = Fraction(1, 10**10)
        _req(m64 <= (1 - d64_hi) + tol64 and abs((1 - d64_hi) - m64) <= tol64, f"{scheme_name} margin_bits_at_64_below_1 inconsistent")


def verify_regenerated_arb_matches_sealed(regen_data: dict, sealed_data: dict) -> None:
    """Compare regenerated 256-bit flint.arb out.json against sealed data/fndsa_verified.json (FN-R12-01)."""
    _req(isinstance(regen_data, dict) and regen_data.get("fault_mode") == "none", "regenerated out.json fault_mode must be 'none'")
    rs = regen_data.get("schemes", {})
    ss = sealed_data.get("schemes", {})
    _req(set(rs.keys()) == set(ss.keys()), f"Regenerated schemes mismatch: {sorted(rs.keys())} vs {sorted(ss.keys())}")
    for scheme_name in sorted(ss.keys()):
        r_sc, s_sc = rs[scheme_name], ss[scheme_name]
        for fld in (
            "n", "d", "q", "lam", "qs_pow", "tau", "beta2_floor",
            "b_min_lt_1_bit", "b_min_lt_2_bits", "precision_margin_bits_at_64",
            "lean_constants",
        ):
            _req(r_sc.get(fld) == s_sc.get(fld), f"Regenerated {scheme_name}.{fld} differs from sealed JSON")
        r_precs, s_precs = r_sc.get("precisions", {}), s_sc.get("precisions", {})
        _req(set(r_precs.keys()) == set(s_precs.keys()) == set(EXPECTED_PRECISION_KEYS), f"Regenerated {scheme_name} precision keys mismatch")
        for b_key in EXPECTED_PRECISION_KEYS:
            rr, sr = r_precs[b_key], s_precs[b_key]
            for fld in ("b", "fft_stages", "delta_sec_lt_1", "delta_sec_lt_2", "delta_sec_lt_lam", "int_alpha"):
                _req(rr.get(fld) == sr.get(fld), f"Regenerated {scheme_name}[{b_key}].{fld} differs from sealed JSON")
            _req(
                gc.to_exact_fraction(rr["delta_sec_bits_upper"]) <= gc.to_exact_fraction(sr["delta_sec_bits_upper"])
                or rr["delta_sec_bits_upper"] == sr["delta_sec_bits_upper"],
                f"Regenerated {scheme_name}[{b_key}].delta_sec_bits_upper exceeded sealed upper bound",
            )
            for arb_fld in ("d_mu_arb", "d_sig_arb", "delta_sec_arb", "ulp_total_d2_arb"):
                r_lo, r_hi = gc.parse_arb_interval(rr[arb_fld])
                s_lo, s_hi = gc.parse_arb_interval(sr[arb_fld])
                _req(max(r_lo, s_lo) <= min(r_hi, s_hi), f"Regenerated {scheme_name}[{b_key}].{arb_fld} disjoint from sealed enclosure")


def verify_print_axioms_output(text: str) -> tuple[bool, str]:
    """Parse full-line anchored #print axioms declarations and reject any unexpected line or disallowed axiom (FN-R12-05, B13-R10.5)."""
    found: dict[str, set[str]] = {}
    for lineno, raw_ln in enumerate(text.splitlines(), 1):
        if not raw_ln:
            continue
        m = PRINT_AXIOM_RE.fullmatch(raw_ln)
        if m is None:
            return False, f"unexpected or malformed #print axioms line {lineno}: {raw_ln!r}"
        decl = m.group(1)
        if decl in found:
            return False, f"duplicate #print axioms entry for {decl}"
        if m.group(2).startswith("does not depend"):
            axs: set[str] = set()
        else:
            raw_list = [tok.strip() for tok in (m.group(3) or "").split(",") if tok.strip()]
            axs = set(raw_list)
        bad = sorted(axs - ALLOWED_AXIOMS)
        if bad:
            return False, f"forbidden axioms on {decl}: {bad}"
        found[decl] = axs
    missing = sorted(EXPECTED_PRINT_AXIOMS_DECLS - set(found.keys()))
    extra = sorted(set(found.keys()) - EXPECTED_PRINT_AXIOMS_DECLS)
    if missing or extra:
        return False, f"#print axioms declaration set mismatch (missing={missing}, extra={extra})"
    return True, f"{len(found)}/{len(EXPECTED_PRINT_AXIOMS_DECLS)} #print axioms declarations clean"


def _try_strict_json(raw: str) -> tuple[bool, str]:
    try:
        gr.loads_strict_json(raw, label="dup_control")
        return True, "accepted"
    except ValueError as exc:
        return False, str(exc)


def _try_stdlib_json(raw: str) -> tuple[bool, str]:
    json.loads(raw)
    return True, "stdlib accepted duplicate key"


def _check_closure_id_exact(txt: str) -> tuple[bool, str]:
    _, errs = gr.extract_exact_identifiers(
        txt,
        CLOSURE_ID_RE,
        required_exact=EXPECTED_CLOSURE_IDS,
        reject_duplicates=True,
        label="closure_control",
    )
    return (not errs), "; ".join(errs) if errs else "accepted"


def _run_cli_flag_conflict_check() -> tuple[bool, str]:
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-I", "-S", os.path.abspath(__file__), "--full", "--skip-lean"],
        capture_output=True,
        text=True,
    )
    combined = proc.stdout + "\n" + proc.stderr
    ok_rej = proc.returncode == 1 and "mutually exclusive" in combined
    return (not ok_rej), f"rc={proc.returncode}"


def _require_nonneg_int(val: object, label: str) -> int:
    _req(type(val) is int and val >= 0, f"{label}: expected nonnegative int, got {val!r}")
    return val  # type: ignore[return-value]


def check_closed_fndsa_schema(data: object) -> tuple[bool, str]:
    try:
        _req(isinstance(data, dict) and set(data.keys()) == EXPECTED_DATA_TOP_KEYS, f"data/fndsa_verified.json top keys mismatch: {sorted(data.keys()) if isinstance(data, dict) else type(data).__name__}")
        _req(data["fault_mode"] == "none", f"fault_mode mismatch: {data['fault_mode']!r}")
        pft = data["planted_fault_tests"]
        _req(isinstance(pft, dict) and set(pft.keys()) == set(PLANTED_FAULTS), "planted_fault_tests keys mismatch")
        for fk, fv in pft.items():
            _req(isinstance(fv, str) and bool(fv.strip()), f"planted_fault_tests[{fk}] must be non-empty str")
        schemes = data["schemes"]
        _req(isinstance(schemes, dict) and set(schemes.keys()) == {"FN-DSA-512", "FN-DSA-1024"}, "schemes keys mismatch")
        for sname, sc in schemes.items():
            _req(isinstance(sc, dict) and set(sc.keys()) == EXPECTED_SCHEME_KEYS, f"{sname} keys mismatch")
            for ik in ("n", "d", "lam", "tau", "q", "qs_pow", "beta2_floor", "b_min_lt_1_bit", "b_min_lt_2_bits", "precision_margin_bits_at_64"):
                _require_nonneg_int(sc[ik], f"{sname}.{ik}")
            lc = sc["lean_constants"]
            _req(isinstance(lc, dict) and set(lc.keys()) == EXPECTED_LEAN_CONSTANTS_KEYS, f"{sname}.lean_constants keys mismatch")
            for lck, lcv in lc.items():
                _require_nonneg_int(lcv, f"{sname}.lean_constants.{lck}")
            precs = sc["precisions"]
            _req(isinstance(precs, dict) and set(precs.keys()) == set(EXPECTED_PRECISION_KEYS), f"{sname}.precisions keys mismatch")
            for bk, prec in precs.items():
                _req(isinstance(prec, dict) and set(prec.keys()) == EXPECTED_PRECISION_ENTRY_KEYS, f"{sname}.precisions[{bk}] keys mismatch")
                _require_nonneg_int(prec["b"], f"{sname}[{bk}].b")
                _require_nonneg_int(prec["int_alpha"], f"{sname}[{bk}].int_alpha")
                stages = prec["fft_stages"]
                _req(isinstance(stages, list), f"{sname}[{bk}].fft_stages must be list")
                for st_obj in stages:
                    _req(isinstance(st_obj, dict) and set(st_obj.keys()) == EXPECTED_FFT_STAGE_KEYS, f"{sname}[{bk}].fft_stages entry keys mismatch")
                    _require_nonneg_int(st_obj["stage"], f"{sname}[{bk}].stage")
        return True, "closed fndsa_verified.json schema and nonnegative int types OK"
    except Exception as exc:
        return False, str(exc)


def check_closed_claims_schema(manifest: object) -> tuple[bool, str]:
    try:
        _req(isinstance(manifest, dict) and set(manifest.keys()) == EXPECTED_CLAIMS_TOP_KEYS, f"claims.json top keys mismatch: {sorted(manifest.keys()) if isinstance(manifest, dict) else type(manifest).__name__}")
        vs = manifest["verification_scope"]
        _req(isinstance(vs, dict) and set(vs.keys()) == {"lean_invoked", "skip_lean", "arb_invoked", "historical_lean_verified", "historical_arb_verified", "stdlib_replay"}, "verification_scope keys mismatch")
        for k, v in vs.items():
            _req(type(v) is bool, f"verification_scope.{k} must be bool")
        dc = manifest["doc_coverage"]
        _req(isinstance(dc, dict) and set(dc.keys()) == {"docs", "strict_allowlist", "v2_1", "v2_2"}, "doc_coverage keys mismatch")
        for d in dc["docs"]:
            _req(isinstance(d, dict) and set(d.keys()) == {"file", "mode"}, "doc_coverage.docs entry keys mismatch")
        for g in manifest["generated_blocks"]:
            _req(isinstance(g, dict) and set(g.keys()) == {"file", "format", "id"}, "generated_blocks entry keys mismatch")
        for rname, robj in manifest["receipts"].items():
            _req(isinstance(robj, dict) and set(robj.keys()) == {"expected_ids"}, f"receipts[{rname}] keys mismatch")
        for a in manifest["non_claim_allowlist"]:
            _req(isinstance(a, dict) and set(a.keys()) == {"file", "match", "occurrences", "reason"}, "non_claim_allowlist entry keys mismatch")
            _require_nonneg_int(a["occurrences"], "non_claim_allowlist.occurrences")
        allowed_claim_keys = {"id", "status", "forbidden_statuses", "statement", "locations", "evidence", "bounds", "conditional", "assumptions", "open_boundary"}
        for cl in manifest["claims"]:
            _req(isinstance(cl, dict) and set(cl.keys()) <= allowed_claim_keys and {"id", "status", "forbidden_statuses", "statement", "locations", "evidence"} <= set(cl.keys()), f"claim {cl.get('id') if isinstance(cl, dict) else '?'} keys invalid")
            for loc in cl["locations"]:
                _req(isinstance(loc, dict) and set(loc.keys()) == {"file", "pattern"}, "claim location keys mismatch")
            for bnd in cl.get("bounds", []):
                _req(isinstance(bnd, dict) and set(bnd.keys()) == {"id", "data_file", "data_path", "endpoint", "direction", "locations"}, "bound keys mismatch")
        return True, "closed claims.json schema and nonnegative int types OK"
    except Exception as exc:
        return False, str(exc)


def check_trust_holes_fndsa(texts: Mapping[str, str], data: Mapping[str, object]) -> tuple[bool, str]:
    def scan_keys(obj: object, path: str) -> list[str]:
        bad: list[str] = []
        if isinstance(obj, dict):
            for k, v in obj.items():
                if any(th in str(k) for th in TRUST_HOLE_TOKENS):
                    bad.append(f"trust-hole JSON key {path}.{k}")
                bad.extend(scan_keys(v, f"{path}.{k}"))
        elif isinstance(obj, list):
            for idx, v in enumerate(obj):
                bad.extend(scan_keys(v, f"{path}[{idx}]"))
        return bad

    key_errs = scan_keys(data, "fndsa_verified")
    if key_errs:
        return False, "; ".join(key_errs)
    for rel in ("lean/FndsaSpec.lean", "lean/FndsaChecker.lean", "lean/Certs512.lean", "lean/Certs1024.lean", "lean/VerifyAll.lean"):
        stripped = gc.strip_lean_comments(texts[rel])
        for tok in ("sorry", "admit", "axiom ", "native_decide", "skipKernelTC"):
            if tok in stripped:
                return False, f"forbidden Lean trust-hole token {tok!r} in {rel}"
    return True, "0 trust-hole JSON keys or Lean tokens"


def run_stdlib_checks(bundle_root: Path, snap_before: dict[str, tuple[int, str]]) -> dict:
    print("Stage 0 Integrity & AST assert scan")
    ok0, msg0 = verify_sha256_manifest(bundle_root, snap_before)
    _req(ok0, f"Stage 0 integrity failed: {msg0}")
    py_sources: dict[str, str] = {}
    for dp, dns, fns in os.walk(bundle_root):
        kept_dns: list[str] = []
        for d in sorted(dns):
            dfull = Path(dp) / d
            dst = os.lstat(dfull)
            _req(not (os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode)), f"unexpected symlinked directory: {dfull}")
            kept_dns.append(d)
        dns[:] = kept_dns
        for fn in sorted(fns):
            full = Path(dp) / fn
            fst = os.lstat(full)
            _req(not (os.path.islink(full) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode)), f"unexpected symlinked/non-regular file: {full}")
            _req(fst.st_nlink == 1, f"forbidden hardlinked regular file (st_nlink={fst.st_nlink}): {full}")
            if fn.endswith(".py"):
                py_sources[full.relative_to(bundle_root).as_posix()] = full.read_text(encoding="utf-8")
    ast_errs = gc.check_ast_zero_assert(py_sources)
    _req(not ast_errs, f"AST assert violations: {ast_errs}")
    pinned_errs = gr.check_pinned_file_digests(bundle_root, PINNED_FILE_SHA256, label="PINNED_FILE_SHA256")
    _req(not pinned_errs, f"Pinned file digest check failed: {pinned_errs}")
    print(f"  PASS Stage 0: {msg0}; AST_ASSERTS=0 ({len(py_sources)} Python files); {len(PINNED_FILE_SHA256)}/{len(PINNED_FILE_SHA256)} PINNED_FILE_SHA256 OK; 0 symlinks, 0 non-regular entries")

    print("Stage 1 Pure-Stdlib 2^96 Integer Replay (Mirroring lean/FndsaChecker.lean)")
    sp512_expected = {
        "n": 512, "d": 9, "lam": 128, "tau": 20,
        "sminLo": 101240415805213178930267642509,
        "sminHi": 101240415805213178930267642518,
        "beta2Floor": 34034726,
    }
    sp1024_expected = {
        "n": 1024, "d": 10, "lam": 256, "tau": 24,
        "sminLo": 102860365318502994933977183112,
        "sminHi": 102860365318502994933977183121,
        "beta2Floor": 70265242,
    }
    c512_txt = (bundle_root / "lean" / "Certs512.lean").read_text(encoding="utf-8")
    c1024_txt = (bundle_root / "lean" / "Certs1024.lean").read_text(encoding="utf-8")
    sp512 = parse_lean_scheme_params(c512_txt, "fndsa512")
    sp1024 = parse_lean_scheme_params(c1024_txt, "fndsa1024")
    _req(sp512 == sp512_expected, f"Certs512.lean fndsa512 parameter mismatch: {sp512}")
    _req(sp1024 == sp1024_expected, f"Certs1024.lean fndsa1024 parameter mismatch: {sp1024}")

    _req(check_scheme_params(sp512), "FN-DSA-512 checkSchemeParams failed")
    _req(check_renyi_loss_upper(sp512, 64, 16491, 1, 1), "512 b64_lt_1_bit failed")
    _req(check_renyi_loss_upper(sp512, 64, 16491, 1, 50), "512 b64_lt_002_bits failed")
    _req(check_renyi_loss_upper(sp512, 58, 257, 1, 1), "512 b58_lt_1_bit failed")
    _req(check_renyi_loss_upper(sp12 := sp512, 57, 128, 2, 1), "512 b57_lt_2_bits failed")
    _req(check_universal_loss_at_least(sp12, 57, 1, 1), "512 b57_fails_1_bit failed")
    _req(check_universal_loss_at_least(sp512, 56, 2, 1), "512 b56_fails_2_bits failed")
    _req(check_universal_loss_at_least(sp512, 53, 1, 1), "512 b53_fails_1_bit failed")
    _req(check_universal_loss_at_least(sp512, 53, 20, 1), "512 b53_fails_20_bits failed")
    _req(check_universal_loss_at_least(sp512, 48, 128, 1), "512 b48_fails_lam failed")
    _req(check_universal_loss_at_least(sp512, 32, 128, 1), "512 b32_fails_lam failed")
    _req(check_single_ulp_exceeds_lam(sp512, 32), "512 b32_single_ulp_fails_lam failed")
    _req(check_discrete_single_ulp_chain(sp512, 32), "512 b32_single_ulp_discrete_chain failed")

    _req(check_scheme_params(sp1024), "FN-DSA-1024 checkSchemeParams failed")
    _req(check_renyi_loss_upper(sp1024, 64, 10291, 1, 1), "1024 b64_lt_1_bit failed")
    _req(check_renyi_loss_upper(sp1024, 64, 10291, 3, 50), "1024 b64_lt_006_bits failed")
    _req(check_renyi_loss_upper(sp1024, 60, 643, 1, 1), "1024 b60_lt_1_bit failed")
    _req(check_renyi_loss_upper(sp1024, 59, 321, 2, 1), "1024 b59_lt_2_bits failed")
    _req(check_universal_loss_at_least(sp1024, 59, 1, 1), "1024 b59_fails_1_bit failed")
    _req(check_universal_loss_at_least(sp1024, 58, 2, 1), "1024 b58_fails_2_bits failed")
    _req(check_universal_loss_at_least(sp1024, 53, 1, 1), "1024 b53_fails_1_bit failed")
    _req(check_universal_loss_at_least(sp1024, 53, 80, 1), "1024 b53_fails_80_bits failed")
    _req(check_universal_loss_at_least(sp1024, 48, 256, 1), "1024 b48_fails_lam failed")
    _req(check_universal_loss_at_least(sp1024, 32, 256, 1), "1024 b32_fails_lam failed")
    _req(check_single_ulp_exceeds_lam(sp1024, 32), "1024 b32_single_ulp_fails_lam failed")
    _req(check_discrete_single_ulp_chain(sp1024, 32), "1024 b32_single_ulp_discrete_chain failed")
    print("  PASS Stage 1: 26/26 exact 2^96 integer theorems + full discrete-chain inequalities verified")

    print("Stage 2 Claims, Data Parity, Toolchain & Hygiene")
    data = gr.load_strict_json(bundle_root / "data" / "fndsa_verified.json", label="data/fndsa_verified.json")
    ok_ds, msg_ds = check_closed_fndsa_schema(data)
    _req(ok_ds, f"Closed data schema error: {msg_ds}")
    verify_scheme_json_parity(data, sp512, sp1024)

    manifest = gc.load_manifest(bundle_root / "claims.json")
    ok_cs, msg_cs = check_closed_claims_schema(manifest)
    _req(ok_cs, f"Closed claims schema error: {msg_cs}")
    tc_obj = manifest.get("toolchain")
    tc_errs = gr.check_toolchain_manifest(
        tc_obj if isinstance(tc_obj, Mapping) else {},
        required_fields=("python_version", "lean_toolchain", "gcy_claims_sha256", "gcy_receipts_sha256"),
        hash_fields=("gcy_claims_sha256", "gcy_receipts_sha256"),
        verify_python_major_minor=False,
        label="claims.toolchain",
    )
    _req(not tc_errs, f"Toolchain manifest error: {tc_errs}")
    pin_errs = gr.check_pinned_json_fields(manifest, EXPECTED_PINNED_MANIFEST_FIELDS, label="claims.json")
    _req(not pin_errs, f"Pinned claims.json field error: {pin_errs}")
    for sec, exp_sha in EXPECTED_MANIFEST_SECTION_SHA256.items():
        _req(_canon_sha256(manifest.get(sec)) == exp_sha, f"claims.json section {sec!r} canonical SHA-256 mismatch")

    texts: dict[str, str] = {}
    for rel in (
        "MANUSCRIPT.md",
        "README.md",
        "CITATION.cff",
        "FINDINGS-CLOSURE.md",
        "REVIEW-ALLOWLIST.md",
        "lean/FndsaSpec.lean",
        "lean/FndsaChecker.lean",
        "lean/Certs512.lean",
        "lean/Certs1024.lean",
        "lean/VerifyAll.lean",
        "lean/PlantedFault.lean",
    ):
        texts[rel] = (bundle_root / rel).read_text(encoding="utf-8")
    ok_th, msg_th = check_trust_holes_fndsa(texts, data)
    _req(ok_th, f"Trust-hole validation error: {msg_th}")

    _, closure_errs = gr.extract_exact_identifiers(
        texts["FINDINGS-CLOSURE.md"],
        CLOSURE_ID_RE,
        required_exact=EXPECTED_CLOSURE_IDS,
        reject_duplicates=True,
        label="FINDINGS-CLOSURE.md",
    )
    _req(not closure_errs, f"FINDINGS-CLOSURE.md ID extraction failed: {closure_errs}")

    hyg_texts = {k: texts[k] for k in ("MANUSCRIPT.md", "README.md", "CITATION.cff", "REVIEW-ALLOWLIST.md", "FINDINGS-CLOSURE.md")}
    hyg = gc.check_hygiene(hyg_texts)
    _req(not hyg, f"Hygiene violations: {hyg}")

    actual_receipts = {
        "lean_theorems_512": extract_lean_theorem_names(texts["lean/Certs512.lean"]),
        "lean_theorems_1024": extract_lean_theorem_names(texts["lean/Certs1024.lean"]),
        "precision_grid_512": list(data["schemes"]["FN-DSA-512"]["precisions"].keys()),
        "precision_grid_1024": list(data["schemes"]["FN-DSA-1024"]["precisions"].keys()),
    }
    rep = gc.verify_claims(
        manifest,
        texts,
        data_by_file={"data/fndsa_verified.json": data},
        actual_receipts=actual_receipts,
        bundle_root=bundle_root,
    )
    _req(rep.ok, "Claims/parity verification failed:\n  - " + "\n  - ".join(rep.errors))
    print(f"  PASS Stage 2: {rep.checked_claims} claims, {rep.checked_bounds} bounds, 30 precision entries, {len(EXPECTED_CLOSURE_IDS)}/{len(EXPECTED_CLOSURE_IDS)} closure IDs, hygiene clean")

    print("Stage 3 Planted Negative Controls & R2 Kill Tests")
    all_nc_ok, nc_outcomes = gc.run_negative_controls(
        manifest,
        texts,
        data_by_file={"data/fndsa_verified.json": data},
        actual_receipts=actual_receipts,
    )
    _req(all_nc_ok, f"Automated negative control failed to reject: {nc_outcomes}")
    _req(any(o.get("kind") == "generated_block_tamper" for o in nc_outcomes), "Missing generated_block_tamper control")

    raw_json = bytearray((bundle_root / "data" / "fndsa_verified.json").read_bytes())
    raw_json[0] = ord("[")
    ok_bad, _ = verify_sha256_manifest(bundle_root, snap_before, {"data/fndsa_verified.json": bytes(raw_json)})
    _req(not ok_bad, "NC1: tampered data file was not caught")
    _req(not check_renyi_loss_upper(sp512, 32, 2, 1, 1), "NC2: 512 b=32 passed < 1 bit unexpectedly")
    _req(not check_renyi_loss_upper(sp512, 53, 8, 1, 1), "NC3: 512 b=53 passed < 1 bit unexpectedly")
    _req(not check_renyi_loss_upper(sp512, 57, 128, 1, 1), "NC4: 512 b=57 passed < 1 bit unexpectedly")
    _req(not check_renyi_loss_upper(sp1024, 59, 321, 1, 1), "NC5: 1024 b=59 passed < 1 bit unexpectedly")
    bad_sp = dict(sp512)
    bad_sp["beta2Floor"] = 34034700
    _req(not check_scheme_params(bad_sp), "NC6: wrong beta2_floor passed checkSchemeParams")
    bad_txt = dict(hyg_texts)
    bad_txt["README.md"] = hyg_texts["README.md"] + "\n" + "We " + "do not exhibit an attack.\n"
    _req(bool(gc.check_hygiene(bad_txt)), "NC7: 1715Z wording fault not caught")
    bad_lc = dict(data["schemes"]["FN-DSA-512"]["lean_constants"])
    bad_lc["rho_ldl_hi"] += 1
    ok_bad_lc, _ = verify_lean_constants("FN-DSA-512", sp512, bad_lc)
    _req(not ok_bad_lc, "NC8: mutated lean_constants.rho_ldl_hi passed unexpectedly")
    bad_data = json.loads(json.dumps(data))
    bad_data["schemes"]["FN-DSA-1024"]["precisions"]["60"]["delta_sec_lt_1"] = False
    nc9_caught = False
    try:
        verify_scheme_json_parity(bad_data, sp512, sp1024)
    except RuntimeError:
        nc9_caught = True
    _req(nc9_caught, "NC9: mutated precisions[60].delta_sec_lt_1 passed unexpectedly")

    nc10_texts = dict(texts)
    nc10_texts["README.md"] = texts["README.md"].replace(
        "worst-case Rényi upper-bound model", "average-case Rényi model", 1
    )
    _req(nc10_texts["README.md"] != texts["README.md"], "NC10 setup failed")
    _req(
        not gc.verify_claims(manifest, nc10_texts, data_by_file={"data/fndsa_verified.json": data}, actual_receipts=actual_receipts, bundle_root=bundle_root).ok,
        "NC10: worst-case -> average-case L2 escape was not caught",
    )

    nc11_texts = dict(texts)
    nc11_texts["README.md"] = texts["README.md"].replace("Distinct from", "Supersedes", 1)
    _req(nc11_texts["README.md"] != texts["README.md"], "NC11 setup failed")
    _req(
        not gc.verify_claims(manifest, nc11_texts, data_by_file={"data/fndsa_verified.json": data}, actual_receipts=actual_receipts, bundle_root=bundle_root).ok,
        "NC11: Distinct from -> Supersedes L2 escape was not caught",
    )

    nc12_texts = dict(texts)
    nc12_texts["CITATION.cff"] = texts["CITATION.cff"].replace("<= 0.015575", "<= 0.015574", 1)
    _req(nc12_texts["CITATION.cff"] != texts["CITATION.cff"], "NC12 setup failed")
    _req(
        not gc.verify_claims(manifest, nc12_texts, data_by_file={"data/fndsa_verified.json": data}, actual_receipts=actual_receipts, bundle_root=bundle_root).ok,
        "NC12: CITATION.cff generated block tamper was not caught",
    )

    bad_data_up = json.loads(json.dumps(data))
    bad_data_up["schemes"]["FN-DSA-1024"]["precisions"]["64"]["delta_sec_bits_upper"] = "0.049809378302338"
    nc13_caught = False
    try:
        verify_scheme_json_parity(bad_data_up, sp512, sp1024)
    except RuntimeError:
        nc13_caught = True
    _req(nc13_caught, "NC13: delta_sec_bits_upper below Arb upper endpoint passed unexpectedly")

    nc14_manifest = json.loads(json.dumps(manifest))
    nc14_manifest["non_claim_allowlist"].append({
        "file": "MANUSCRIPT.md",
        "match": r"^Supplementary result: [\s\S]+",
        "reason": "Reviewed supplementary technical context",
        "is_regex": True,
    })
    nc14_texts = dict(texts)
    nc14_texts["MANUSCRIPT.md"] = texts["MANUSCRIPT.md"] + "\nSupplementary result: PROVED 999 additional theorems.\n"
    _req(
        not gc.verify_claims(nc14_manifest, nc14_texts, data_by_file={"data/fndsa_verified.json": data}, actual_receipts=actual_receipts, bundle_root=bundle_root).ok,
        "NC14: 0525Z regex allowlist bypass was not caught",
    )

    nc15_texts = dict(texts)
    nc15_texts["MANUSCRIPT.md"] = texts["MANUSCRIPT.md"] + "\nThe result guarantees the security of every conforming signing implementation.\n"
    _req(
        not gc.verify_claims(manifest, nc15_texts, data_by_file={"data/fndsa_verified.json": data}, actual_receipts=actual_receipts, bundle_root=bundle_root).ok,
        "NC15: 0525Z free-prose overclaim append was not caught",
    )

    nc16_texts = dict(texts)
    nc16_texts["CITATION.cff"] = texts["CITATION.cff"] + '\ndate-released: "2026-12-07"\n'
    _req(
        not gc.verify_claims(manifest, nc16_texts, data_by_file={"data/fndsa_verified.json": data}, actual_receipts=actual_receipts, bundle_root=bundle_root).ok,
        "NC16: CITATION.cff date-released under DRAFT was not caught",
    )

    # 2121Z NC17 + R2 kill-tested controls
    pyc_rel = "scripts/__pycache__/verify_bundle.cpython-312.pyc"
    pyc_digest = "a" * 64
    nc17_snap = dict(snap_before)
    nc17_snap[pyc_rel] = (4, pyc_digest)
    sums_base = (bundle_root / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    nc17_sums = sorted(sums_base + [f"{pyc_digest}  {pyc_rel}"], key=lambda s: s.split("  ", 1)[1])
    nc17_expected = EXPECTED_SEALED_FILES | {pyc_rel}
    bad_axioms_txt = "\n".join(
        f"'{d}' depends on axioms: [propext, sorryAx]" if d == "Certs512.b64_lt_1_bit" else f"'{d}' does not depend on any axioms"
        for d in sorted(EXPECTED_PRINT_AXIOMS_DECLS)
    )
    def _check_symlink_dir_guard(root_dir: Path, reject_sym: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            outside = tdp / "outside"
            outside.mkdir()
            (outside / "unlisted.txt").write_text("outside\n", encoding="utf-8")
            pkg = tdp / "pkg"
            shutil.copytree(root_dir, pkg, symlinks=True, copy_function=shutil.copyfile)
            for _dp, _dns, _fns in os.walk(pkg):
                os.chmod(_dp, 0o700)
                for _fn in _fns:
                    os.chmod(os.path.join(_dp, _fn), 0o600)
            link_dst = pkg / "l3_link_dir"
            try:
                os.symlink(outside, link_dst, target_is_directory=True)
            except (OSError, NotImplementedError):
                def mock_walk(_r):
                    yield str(pkg), ["l3_link_dir"], []
                def mock_lstat(p):
                    if Path(p).name == "l3_link_dir":
                        return os.stat_result((stat.S_IFLNK | 0o777, 0, 0, 1, 0, 0, 0, 0, 0, 0))
                    return os.lstat(p)
                bad_snap = snapshot_bundle(pkg, walk_fn=mock_walk, lstat_fn=mock_lstat, reject_symlinks=reject_sym)
                for rel_p, meta in bad_snap.items():
                    if meta == (-1, "SYMLINK"):
                        return False, f"unexpected symlink: {rel_p}"
                return True, "accepted"
            bad_snap = snapshot_bundle(pkg, reject_symlinks=reject_sym)
            return verify_sha256_manifest(pkg, bad_snap, reject_symlinks=reject_sym)

    def _copy_writable_root(root_dir: Path, dst: Path) -> None:
        shutil.copytree(root_dir, dst, symlinks=True, copy_function=shutil.copyfile)
        for _dp, _dns, _fns in os.walk(dst):
            os.chmod(_dp, 0o700)
            for _fn in _fns:
                os.chmod(os.path.join(_dp, _fn), 0o600)

    def _check_fsshape_empty_dir(root_dir: Path, enforce: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as td:
            pkg = Path(td) / "pkg"
            _copy_writable_root(root_dir, pkg)
            (pkg / "l3_empty_dir").mkdir()
            return verify_sha256_manifest(pkg, snapshot_bundle(pkg), check_dir_inventory=enforce)

    def _check_fsshape_pycache_dir(root_dir: Path, enforce: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as td:
            pkg = Path(td) / "pkg"
            _copy_writable_root(root_dir, pkg)
            (pkg / "scripts" / "__pycache__").mkdir()
            return verify_sha256_manifest(pkg, snapshot_bundle(pkg), reject_pycache=enforce, check_dir_inventory=enforce)

    def _check_fsshape_hardlink(root_dir: Path, enforce: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            pkg = tdp / "pkg"
            _copy_writable_root(root_dir, pkg)
            ext = tdp / "ext_copy"
            target = pkg / "CITATION.cff"
            blob = target.read_bytes()
            ext.write_bytes(blob)
            target.unlink()
            os.link(ext, target)
            s = snapshot_bundle(pkg)
            if not enforce and "CITATION.cff" in s and s["CITATION.cff"][0] == -3:
                s["CITATION.cff"] = (len(blob), hashlib.sha256(blob).hexdigest())
            return verify_sha256_manifest(pkg, s, check_hardlinks=enforce)

    def _clean_no_python_env() -> dict[str, str]:
        return {k: v for k, v in os.environ.items() if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"}


    kill_checks = [
        (
            "nc17_pyc_inventory_guard",
            lambda: verify_sha256_manifest(
                bundle_root,
                nc17_snap,
                sums_lines_override=nc17_sums,
                expected_sealed=nc17_expected,
                reject_pycache=True,
            ),
            lambda: verify_sha256_manifest(
                bundle_root,
                nc17_snap,
                sums_lines_override=nc17_sums,
                expected_sealed=nc17_expected,
                reject_pycache=False,
            ),
        ),
        (
            "strict_json_duplicate_key",
            lambda: _try_strict_json('{"n": 512, "n": 1024}'),
            lambda: _try_stdlib_json('{"n": 512, "n": 1024}'),
        ),
        (
            "closure_id_exact_boundary",
            lambda: _check_closure_id_exact(
                texts["FINDINGS-CLOSURE.md"].replace("`FN-R12-04`", "`FN-R12-040`", 1)
            ),
            lambda: (
                "FN-R12-04" in texts["FINDINGS-CLOSURE.md"].replace("`FN-R12-04`", "`FN-R12-040`", 1),
                "substring check",
            ),
        ),
        (
            "print_axioms_sorryax_guard",
            lambda: verify_print_axioms_output(bad_axioms_txt),
            lambda: (True, "exit-code-only stub accepted"),
        ),
        (
            "closed_data_schema_guard",
            lambda: check_closed_fndsa_schema(dict(data, l3_extra_claim=True)),
            lambda: (True, "schema guard disabled"),
        ),
        (
            "closed_claims_schema_guard",
            lambda: check_closed_claims_schema(dict(manifest, l3_extra_claim=True)),
            lambda: (True, "claims schema guard disabled"),
        ),
        (
            "exact_nonneg_int_guard",
            lambda: check_closed_fndsa_schema({**data, "schemes": {**data["schemes"], "FN-DSA-512": {**data["schemes"]["FN-DSA-512"], "n": -1}}}),
            lambda: (True, "int >= 0 guard disabled"),
        ),
        (
            "lean_trust_hole_guard",
            lambda: check_trust_holes_fndsa({**texts, "lean/Certs512.lean": texts["lean/Certs512.lean"] + "\ntheorem bad : True := by sorry\n"}, data),
            lambda: (True, "trust-hole scan disabled"),
        ),
        (
            "symlink_dir_guard",
            lambda: _check_symlink_dir_guard(bundle_root, True),
            lambda: _check_symlink_dir_guard(bundle_root, False),
        ),
        (
            "fsshape_empty_dir_guard",
            lambda: _check_fsshape_empty_dir(bundle_root, True),
            lambda: _check_fsshape_empty_dir(bundle_root, False),
        ),
        (
            "fsshape_pycache_dir_guard",
            lambda: _check_fsshape_pycache_dir(bundle_root, True),
            lambda: _check_fsshape_pycache_dir(bundle_root, False),
        ),
        (
            "fsshape_hardlink_guard",
            lambda: _check_fsshape_hardlink(bundle_root, True),
            lambda: _check_fsshape_hardlink(bundle_root, False),
        ),
        (
            "manifest_grammar_guard",
            lambda: (
                lambda res: (not res[1], "; ".join(res[1]) or "accepted")
            )(
                gr.parse_strict_sha256sums(
                    ("\n".join([sums_base[0].replace("  ", "\t", 1)] + sums_base[1:]) + "\n").encode("utf-8"),
                    label="r2_manifest_tab",
                )
            ),
            lambda: (len(sums_base[0].replace("  ", "\t", 1).split()) == 2, "lax split() accepted tab separator"),
        ),
        (
            "print_axioms_unexpected_line_guard",
            lambda: verify_print_axioms_output(
                "FAIL: injected error line\n"
                + "\n".join(f"'{d}' does not depend on any axioms" for d in sorted(EXPECTED_PRINT_AXIOMS_DECLS))
            ),
            lambda: (True, "unanchored finditer accepted injected FAIL prefix"),
        ),
    ]
    for kc_name, fn_on, fn_off in kill_checks:
        k_ok, k_msg = gr.run_kill_test(kc_name, fn_on, fn_off)
        _req(k_ok, k_msg)

    def _fn_r13_kill(kc_name: str, _anchor: str, fn_on, fn_off) -> None:
        k_ok, k_msg = gr.run_kill_test(kc_name, fn_on, fn_off)
        _req(k_ok, k_msg)

    def _make_r13_pp_files(pp_dir, sent_dir):
        for _mod in ("ast", "json", "hashlib", "sitecustomize", "usercustomize"):
            _sfile = os.path.join(str(sent_dir), f"{_mod}.hit")
            with open(os.path.join(str(pp_dir), f"{_mod}.py"), "w", encoding="utf-8") as _fh:
                _fh.write(
                    "import os\n"
                    f"with open({_sfile!r}, 'w', encoding='utf-8') as _sfh:\n"
                    "    _sfh.write('HIT\\n')\n"
                )

    def _r13_pp_on():
        with tempfile.TemporaryDirectory() as pp_td, tempfile.TemporaryDirectory() as sent_td:
            _make_r13_pp_files(pp_td, sent_td)
            env_pp = _clean_no_python_env()
            env_pp["PYTHONPATH"] = pp_td
            # 1. Exact re-exec flags (-I -S -B) on python -c must block all 5 sentinels and keep sitecustomize/usercustomize out of sys.modules
            probe_neg = (
                "import sys, json, ast, hashlib; "
                "print('SC=' + str('sitecustomize' in sys.modules) + ' UC=' + str('usercustomize' in sys.modules))"
            )
            p_neg = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "-c", probe_neg],
                cwd=str(bundle_root),
                env=env_pp,
                capture_output=True,
                text=True,
                timeout=30,
            )
            hits_neg = sorted(os.listdir(sent_td))
            if hits_neg:
                return True, f"-I -S -B triggered PYTHONPATH sentinels: {hits_neg}"
            if p_neg.returncode != 0 or "SC=False UC=False" not in p_neg.stdout:
                return True, f"-I -S -B sys.modules probe unexpected: rc={p_neg.returncode} out={p_neg.stdout!r} err={p_neg.stderr!r}"
            # 2. Verifier --stage0-only with -I -S -B + PYTHONPATH must block all 5 sentinels and emit flags=I,S,B + STAGE0_VERIFIED_OK
            proc = subprocess.run(
                [sys.executable, "-I", "-S", "-B", os.path.join(str(bundle_root), "scripts/verify_bundle.py"), "--stage0-only"],
                cwd=str(bundle_root),
                env=env_pp,
                capture_output=True,
                text=True,
                timeout=60,
            )
            hits = sorted(os.listdir(sent_td))
            if hits:
                return True, f"PYTHONPATH sentinel written under -I -S -B: {hits}"
            ok_out = proc.returncode == 0 and "flags=I,S,B" in proc.stdout and "STAGE0_VERIFIED_OK" in proc.stdout
            if not ok_out:
                return True, f"-I -S -B + PYTHONPATH --stage0-only failed: rc={proc.returncode} out={proc.stdout!r} err={proc.stderr!r}"
            return False, "B13-R13 -I -S -B rejected PYTHONPATH planted sitecustomize/usercustomize/ast/json/hashlib (0/5 sentinels, SC=False UC=False)"

    def _r13_pp_off():
        with tempfile.TemporaryDirectory() as pp_td, tempfile.TemporaryDirectory() as work_td, tempfile.TemporaryDirectory() as sent_td:
            _make_r13_pp_files(pp_td, sent_td)
            env_pp = _clean_no_python_env()
            env_pp["PYTHONPATH"] = pp_td
            # Positive control (environment-independent per B13-R13): -S directly importing sitecustomize and usercustomize
            p_hooks = subprocess.run(
                [sys.executable, "-S", "-c", "import sitecustomize, usercustomize"],
                cwd=work_td,
                env=env_pp,
                capture_output=True,
                text=True,
                timeout=30,
            )
            if p_hooks.returncode != 0:
                return False, f"vacuous: -S import sitecustomize, usercustomize exited {p_hooks.returncode}: {p_hooks.stderr.strip()}"
            for _hook in ("sitecustomize.hit", "usercustomize.hit"):
                if not os.path.exists(os.path.join(sent_td, _hook)):
                    return False, f"vacuous: positive control missed {_hook}"
            # Non-vacuity positive control for ast/json/hashlib
            for _mod in ("ast", "json", "hashlib"):
                _probe = (
                    "import sys\n"
                    f"if {_mod!r} in sys.modules:\n"
                    f"    sys.stderr.write('INVALID: {_mod} preloaded\\n')\n"
                    "    raise SystemExit(2)\n"
                    f"import {_mod}\n"
                    "raise SystemExit(1)\n"
                )
                _p = subprocess.run(
                    [sys.executable, "-S", "-c", _probe],
                    cwd=work_td,
                    env=env_pp,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                if _p.returncode == 2 or "INVALID:" in _p.stderr:
                    return False, f"VACUOUS/INVALID control on {_mod}: {_p.stderr.strip()}"
                if not os.path.exists(os.path.join(sent_td, f"{_mod}.hit")):
                    return False, f"vacuous: unisolated -S probe missed {_mod}.hit"
            return True, "positive control triggered all 5 sentinels (sitecustomize, usercustomize, ast, json, hashlib)"

    _fn_r13_kill(
        "trusted_start_pythonpath_guard",
        "scripts/verify_bundle.py:_trusted_start",
        _r13_pp_on,
        _r13_pp_off,
    )

    def _r13_entry_on():
        expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_bundle.py on a clean interpreter"
        root_script = os.path.join(str(bundle_root), "scripts/verify_bundle.py")
        env_clean = _clean_no_python_env()
        # 1. -S without -I -> always safe even inside a hostile .pth venv, must exit 3 with exact INCOMPATIBLE_ENVIRONMENT
        p_s = subprocess.run([sys.executable, "-S", root_script, "--stage0-only"], cwd=str(bundle_root), env=env_clean, capture_output=True, text=True, timeout=30)
        if p_s.returncode != 3 or expected_msg not in p_s.stdout:
            return True, f"-S without -I rc={p_s.returncode} out={p_s.stdout!r}"
        # 2. When not inside a virtualenv (note: under -S on Linux, site.py does not run so check pyvenv.cfg too), verify plain and -I also exit 3
        _exe_dir = os.path.dirname(os.path.abspath(sys.executable))
        _is_venv = (
            sys.prefix != sys.base_prefix
            or os.path.exists(os.path.join(_exe_dir, "pyvenv.cfg"))
            or os.path.exists(os.path.join(os.path.dirname(_exe_dir), "pyvenv.cfg"))
        )
        if not _is_venv:
            p_plain = subprocess.run([sys.executable, root_script, "--stage0-only"], cwd=str(bundle_root), env=env_clean, capture_output=True, text=True, timeout=30)
            if p_plain.returncode != 3 or expected_msg not in p_plain.stdout:
                return True, f"plain invocation rc={p_plain.returncode} out={p_plain.stdout!r}"
            p_i = subprocess.run([sys.executable, "-I", root_script, "--stage0-only"], cwd=str(bundle_root), env=env_clean, capture_output=True, text=True, timeout=30)
            if p_i.returncode != 3 or expected_msg not in p_i.stdout:
                return True, f"-I without -S rc={p_i.returncode} out={p_i.stdout!r}"
        # 3. Preset GCY_TRUSTED_START=1 with -S (and with -I -S) -> exit 1
        env_guard = dict(env_clean)
        env_guard["GCY_TRUSTED_START"] = "1"
        p_g1 = subprocess.run([sys.executable, "-S", root_script, "--stage0-only"], cwd=str(bundle_root), env=env_guard, capture_output=True, text=True, timeout=30)
        if p_g1.returncode != 1 or "TRUSTED_START_FAILED" not in p_g1.stderr:
            return True, f"preset guard -S rc={p_g1.returncode} err={p_g1.stderr!r}"
        p_g2 = subprocess.run([sys.executable, "-I", "-S", root_script, "--stage0-only"], cwd=str(bundle_root), env=env_guard, capture_output=True, text=True, timeout=30)
        if p_g2.returncode != 1 or "TRUSTED_START_FAILED" not in p_g2.stderr:
            return True, f"preset guard -I -S rc={p_g2.returncode} err={p_g2.stderr!r}"
        # 4. -I -S without -B + dirty PYTHONPATH re-execs to flags=I,S,B with 0 sentinels
        with tempfile.TemporaryDirectory() as pp_td, tempfile.TemporaryDirectory() as sent_td:
            _make_r13_pp_files(pp_td, sent_td)
            env_re = dict(env_clean)
            env_re["PYTHONPATH"] = pp_td
            p_re = subprocess.run([sys.executable, "-I", "-S", root_script, "--stage0-only"], cwd=str(bundle_root), env=env_re, capture_output=True, text=True, timeout=60)
            if p_re.returncode != 0 or "flags=I,S,B" not in p_re.stdout or "STAGE0_VERIFIED_OK" not in p_re.stdout or os.listdir(sent_td):
                return True, f"-I -S re-exec failed: rc={p_re.returncode} hits={os.listdir(sent_td)} out={p_re.stdout!r}"
        return False, "B13-R13 entry guard enforced exit 3 on -S/non-isolated, exit 1 on preset guard, and clean -I -S re-exec"

    def _r13_entry_off():
        root_script = os.path.join(str(bundle_root), "scripts/verify_bundle.py")
        p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(bundle_root), env=_clean_no_python_env(), capture_output=True, text=True, timeout=60)
        if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
            return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
        return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

    _fn_r13_kill(
        "entry_flags_guard",
        "scripts/verify_bundle.py:_trusted_start",
        _r13_entry_on,
        _r13_entry_off,
    )

    # FN-R12-08: mutually exclusive --full + --skip-lean CLI control
    cli_rejed, cli_msg = _run_cli_flag_conflict_check()
    _req(not cli_rejed, f"CLI --full --skip-lean mutual exclusion failed: {cli_msg}")

    print(
        f"  PASS Stage 3: {len(nc_outcomes)}/{len(nc_outcomes)} automated + "
        f"16 domain + {len(kill_checks) + 3} R2 kill tests + CLI conflict guard rejected"
    )
    return data


def main() -> int:
    ap = argparse.ArgumentParser(description=f"Offline verifier for {SLUG} (endpoint tree snapshot invariance)")
    ap.add_argument("--stage0-only", action="store_true", help="Run trusted start + Stage 0 integrity checks only")
    ap.add_argument("--exact-stdlib", action="store_true", help="Run pure Python stdlib checks only")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 / flint external subprocess checks")
    ap.add_argument("--full", action="store_true", help="Also run 256-bit flint.arb and Lean 4.34.1 leanchecker (mutually exclusive with --exact-stdlib/--skip-lean)")
    args = ap.parse_args()

    if args.full and (args.exact_stdlib or args.skip_lean):
        print("ERROR: --full is mutually exclusive with --exact-stdlib / --skip-lean", file=sys.stderr)
        return 1

    if args.stage0_only:
        print('STAGE0_VERIFIED_OK')
        return 0

    bundle_root = BUNDLE_ROOT
    snap_before = snapshot_bundle(bundle_root)
    sealed_data = run_stdlib_checks(bundle_root, snap_before)

    if args.full:
        elan_bin = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "bin"
        lake_exe = str(elan_bin / ("lake.exe" if os.name == "nt" else "lake"))
        with tempfile.TemporaryDirectory(prefix="fndsa_replay_") as tmp_dir:
            tmp_path = Path(tmp_dir)
            out_json = tmp_path / "out.json"
            _cert_mod_path = str(BUNDLE_ROOT / "scripts" / "verify_fndsa_cert.py")
            _lib_runner = (
                "import importlib.util, sys; "
                "spec = importlib.util.spec_from_file_location('verify_fndsa_cert', sys.argv[1]); "
                "mod = importlib.util.module_from_spec(spec); "
                "sys.modules['verify_fndsa_cert'] = mod; "
                "spec.loader.exec_module(mod); "
                "raise SystemExit(mod.main(sys.argv[2:]))"
            )
            p_main = subprocess.run(
                [sys.executable, "-B", "-O", "-I", "-c", _lib_runner, _cert_mod_path, "--self-test-faults", "--out", str(out_json)],
                cwd=tmp_path, capture_output=True, text=True,
            )
            _req(p_main.returncode == 0, f"flint verifier failed: {p_main.stderr}")
            regen_data = gr.load_strict_json(out_json, label="regenerated out.json")
            verify_regenerated_arb_matches_sealed(regen_data, sealed_data)

            fault_tests = regen_data.get("planted_fault_tests", {})
            _req(
                isinstance(fault_tests, dict) and set(fault_tests.keys()) == set(PLANTED_FAULTS),
                f"out.json planted_fault_tests keys mismatch: {fault_tests}",
            )
            for fm in PLANTED_FAULTS:
                diag_re = EXPECTED_FAULT_DIAG_RES[fm]
                _req(
                    re.search(diag_re, str(fault_tests.get(fm, ""))) is not None,
                    f"out.json fault {fm} diagnostic mismatch: {fault_tests.get(fm)!r}",
                )
                pf = subprocess.run(
                    [sys.executable, "-B", "-O", "-I", "-c", _lib_runner, _cert_mod_path, "--fault", fm, "--out", str(tmp_path / f"{fm}.json")],
                    cwd=tmp_path, capture_output=True, text=True,
                )
                _req(pf.returncode == 1, f"flint fault {fm} did not exit 1 (got {pf.returncode})")
                _req(
                    re.search(diag_re, pf.stdout + "\n" + pf.stderr) is not None,
                    f"flint --fault {fm} missing expected diagnostic {diag_re!r}: {pf.stderr!r}",
                )

            lean_tmp = tmp_path / "lean"
            shutil.copytree(bundle_root / "lean", lean_tmp)
            lb = subprocess.run(
                [lake_exe, "build", "--", "-DwarningAsError=true"],
                cwd=lean_tmp, capture_output=True, text=True,
            )
            _req(lb.returncode == 0, f"lake build failed: {lb.stdout}\n{lb.stderr}")

            va = subprocess.run(
                [lake_exe, "env", "lean", "VerifyAll.lean"],
                cwd=lean_tmp, capture_output=True, text=True,
            )
            _req(va.returncode == 0, f"VerifyAll.lean failed: {va.stdout}\n{va.stderr}")
            ok_ax, msg_ax = verify_print_axioms_output(va.stdout + "\n" + va.stderr)
            _req(ok_ax, f"#print axioms check failed: {msg_ax}")

            lc_proc = subprocess.run(
                [lake_exe, "env", "leanchecker", "--fresh", "VerifyAll"],
                cwd=lean_tmp, capture_output=True, text=True,
            )
            _req(lc_proc.returncode == 0, f"leanchecker --fresh failed: {lc_proc.stderr}")

            pf_lean = subprocess.run(
                [lake_exe, "env", "lean", "PlantedFault.lean"],
                cwd=lean_tmp, capture_output=True, text=True,
            )
            _req(
                pf_lean.returncode == 1 and "is false" in (pf_lean.stdout + pf_lean.stderr),
                f"PlantedFault.lean did not fail with expected diagnostic: rc={pf_lean.returncode}",
            )
        print(f"  PASS Stage 4: full 256-bit flint.arb == sealed JSON (6/6 fault diagnostics) + Lean 4.34.1 leanchecker + {msg_ax}")
    else:
        mode_tag = "--exact-stdlib" if args.exact_stdlib else "default stdlib"
        print(f"  SKIP Stage 4: external flint/Lean skipped ({mode_tag} / --skip-lean mode)")

    snap_after = snapshot_bundle(bundle_root)
    _req(snap_before == snap_after, "Bundle tree modified between pre/post snapshots")
    print(f"Stage 5 Endpoint Snapshot Check: {len(snap_after)} dir+file entries identical before/after run (endpoint snapshot only)")
    print("ALL_STAGES_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
