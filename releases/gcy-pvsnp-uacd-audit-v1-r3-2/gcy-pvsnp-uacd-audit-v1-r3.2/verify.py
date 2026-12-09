#!/usr/bin/env python3
"""Pure-stdlib offline verifier for gcy-pvsnp-uacd-audit-v1-r3.2 (version 1.0.13).

External trust root (PNP-R16-02 / B13-R11.5 / B13-R12 / B13-R13):
- In scope: a clean Python 3 (>= 3.10) interpreter invoked with `-I -S` (supported commands:
  `python3 -B -O -I -S verify.py` and `python3 -B -O -I -S verify.py --extended-n36`), paired with
  the archive SHA-256 digest obtained from a trusted channel (Zenodo record or sidecar) and verified
  out-of-band BEFORE running verify.py, because the root script cannot authenticate itself (not
  SHA256SUMS.txt or in-package pins).
- Out of scope: invocation without `-I` and `-S`, and a modified interpreter. Startup hooks
  (including `.pth` files, `sitecustomize.py`, and `usercustomize.py`) are only excluded when `-S`
  is given (with `-I`). At entry, exit `3` means a wrong interpreter or flags and names the retry
  (`INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`).
- `_trusted_start()` (`-I -S -B`, `PYTHON*`-free env, refusing preset `GCY_TRUSTED_START=1` with
  exit `1` and `TRUSTED_START_FAILED`) is retained as defense in depth. Verification succeeds when
  the command exits 0 AND prints the exact terminal receipt line
  `PASS: gcy-pvsnp-uacd-audit-v1-r3.2 (version 1.0.13)`
  (or `PASS: gcy-pvsnp-uacd-audit-v1-r3.2 (version 1.0.13) --extended-n36` for `--extended-n36`),
  preceded by the `INTERPRETER:` line.

Honest residual:
- Automated verification covers B13-R13 entry-flag enforcement (`-I` and `-S`, exit 3), B13-R12
  `_trusted_start()` defense-in-depth re-exec (-I -S -B and PYTHON*-free env), B13-R11 bootstrap
  sys.path sanitization, fail-fast Stage 0 exact directory and file inventory + hardcoded non-root
  SHA-256 pinning + strict canonical SHA256SUMS.txt grammar before explicit-path loading of any
  package module, closed JSON schemas, strict log grammar, ISO-8601 UTC timestamp validation, PDF
  structure / exact page count / extracted text version-and-hygiene checks, ledger-bound claims,
  anchored assertions, exact/interval bounds, Lean/TeX/receipt invariants, generated summary blocks,
  and configured public-document coverage tokens; visual PDF rendering and free prose outside
  ledger-bound anchors and generated summary blocks are human-reviewed and locked by
  `approved_text_digests` / `PINNED_FILE_SHA256`.

Zero AST assert statements. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
Checks:
  Trusted start: Import ONLY sys and os, enforce sys.flags.isolated == 1 and sys.flags.no_site == 1
             at entry (exit 3 with INCOMPATIBLE_ENVIRONMENT otherwise), retain B13-R12 _trusted_start()
             re-exec (-I -S -B, PYTHON*-free environment) as defense in depth, then strip '', '.',
             and any path inside realpath(ROOT) from sys.path BEFORE importing any other stdlib
             module (B13-R13 / B13-R12.1 / B13-R11.1). Print INTERPRETER: before Stage 0 and record
             it in the receipt preamble.
  Stage 0:   Fail-fast authentication BEFORE loading any package module: os.stat(ROOT), downward
             os.lstat walk (regular files, st_nlink == 1, no symlinks, no __pycache__), exact
             PINNED_DIRS directory inventory, exact file inventory (PINNED_FILE_SHA256 + verify.py +
             SHA256SUMS.txt), strict canonical SHA256SUMS.txt grammar, and SHA-256 of EVERY non-root
             file against hardcoded PINNED_FILE_SHA256 (plus verify.py vs SHA256SUMS.txt). Package
             modules are then loaded by explicit path via importlib.util.spec_from_file_location
             without ever adding scripts/ or ROOT to sys.path.
  Stage 0b:  gcy_receipts.check_exact_file_inventory cross-check, AST zero-assert & B13-R10.1 non-root
             refusal-guard & B13-R12/R11 bootstrap check across all .py files, and run_uacd_suite.py
             preflight AST audit.
  Stage 1:   Exact 9-point GF(3) encoding equivalence (y_v = x_{v,1} + 2 x_{v,2}) & field law y^3 = y
             plus symbolic degree-2 reduction modulo <B, M>.
  Stage 2:   Tseitin 4-regular parity unsatisfiability (mod-2 odd-charge invariant on all 3 cases
             plus exhaustive 2^16 = 65,536 assignment check on K4,4).
  Stage 3:   Closed JSON schema, strict int/non-negative checks, pinned counts, strict ISO-8601 UTC
             timestamp check, exact DSATUR 3-colourability across ALL 21 non-Tseitin UNSAT records
             (20 distinct graphs: 4reg n=10..34, Brinkmann n=21 degree-4 girth-5, 5reg n=12..48,
             FPHP(3->2) n=36, FPHP(4->3) n=99, extended n=36) & domain-checked SAT witnesses on all 4
             SAT records + closed-form combinatorial spot check M_4(n) <= 5(n+1)^4 for 0 <= n <= 40
             (not an offline replay of Lean's Closure4.monosUpTo).
  Stage 4:   Closed claims.json schema (gcy-claims-v2.5), pinned scope metadata, CITATION.cff singleton
             check, strict line-by-line log grammar across lean_audit_log.txt, lean_decls_print.txt,
             and uacd_demo_log.txt, PDF structure / exact page count / extracted-text version & hygiene
             checks, row-by-row Tseitin table parity, hygiene checks, and gcy_claims.verify_claims
             across all docs including FINDINGS-CLOSURE.md.
  Stage 5:   Twenty-two deterministic domain planted faults with separated setup vs. fault-specific
             diagnostics, 22 gcy_receipts.run_kill_test non-vacuity checks (covering fault_20..22,
             B13-R7/R9/R10/R11 checks, and PNP-R17-02 live-verdict-mismatch rejection), cache-independent
             B13-R12.3 subprocess shadow-module controls with external sentinels, environment-independent
             B13-R13/R12-4 `-I -S` PYTHONPATH/sitecustomize.py/usercustomize.py control, B13-R13
             entry-flag exit-3 control, plus automated gcy_claims negative controls.

Usage:
  python3 -B -O -I -S verify.py
  python3 -B -O -I -S verify.py --stage0-only
  python3 -B -O -I -S verify.py --extended-n36 [--upstream-experiments-dir DIR]
  python3 -B -O -I -S verify.py --fault fault_1_bad_gf3_map
"""

import sys, os
if sys.flags.isolated != 1 or sys.flags.no_site != 1:
    sys.stdout.write("INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter\n")
    sys.stdout.flush()
    os._exit(3)
_NEED_SITE = False
def _trusted_start():
    f = sys.flags
    clean_env = not any(k.startswith("PYTHON") for k in os.environ)
    ok = f.isolated and f.dont_write_bytecode and (f.no_site or _NEED_SITE) and clean_env
    if ok:
        return
    if os.environ.get("GCY_TRUSTED_START") == "1":
        sys.stderr.write("TRUSTED_START_FAILED: interpreter flags or environment not as required after re-exec\n")
        os._exit(1)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["GCY_TRUSTED_START"] = "1"
    args = [sys.executable, "-I", "-B"] + ["-O"] * f.optimize + ([] if _NEED_SITE else ["-S"])
    args += [os.path.abspath(sys.argv[0])] + sys.argv[1:]
    if os.name == "nt":
        os._exit(os.spawnve(os.P_WAIT, sys.executable, args, env))
    os.execve(sys.executable, args, env)
_trusted_start()


def sanitize_sys_path_entries(
    entries: list[str],
    root_real: str,
    cwd_real: str,
    *,
    enabled: bool = True,
) -> list[str]:
    """Remove '', '.', and any path inside realpath(ROOT) from sys.path (B13-R11.1)."""
    if not enabled:
        return list(entries)
    cleaned: list[str] = []
    root_prefix = root_real + os.sep
    for entry in entries:
        if entry in ("", "."):
            continue
        try:
            er = os.path.realpath(entry)
        except OSError:
            continue
        if er == root_real or er.startswith(root_prefix):
            continue
        if er == cwd_real and (cwd_real == root_real or cwd_real.startswith(root_prefix)):
            continue
        cleaned.append(entry)
    return cleaned


def _bootstrap_sanitize_sys_path() -> str:
    sys.dont_write_bytecode = True
    root_abs = os.path.dirname(os.path.abspath(__file__))
    root_real = os.path.realpath(root_abs)
    cwd_real = os.path.realpath(os.getcwd())
    sys.path[:] = sanitize_sys_path_entries(list(sys.path), root_real, cwd_real, enabled=True)
    return root_abs


_ROOT_ABS = _bootstrap_sanitize_sys_path()

import ast
import copy
import datetime
import hashlib
import importlib.util
import json
import math
import random
import re
import shutil
import stat
import subprocess
import tempfile
import zlib
from pathlib import Path
from types import SimpleNamespace
from typing import Any

ROOT = Path(_ROOT_ABS)
SCRIPTS_DIR = ROOT / "scripts"

BUNDLE_ID = "gcy-pvsnp-uacd-audit-v1-r3.2"
BUNDLE_VERSION = "1.0.13"
PASS_RECEIPT = f"PASS: {BUNDLE_ID} (version {BUNDLE_VERSION})"
PASS_EXTENDED_RECEIPT = f"PASS: {BUNDLE_ID} (version {BUNDLE_VERSION}) --extended-n36"
STAGE0_RECEIPT = f"STAGE0_OK: {BUNDLE_ID} (version {BUNDLE_VERSION}) --stage0-only"
INCOMPATIBLE_ENV_MSG = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"
EXPECTED_PDF_PAGES = 3


def _interpreter_line() -> str:
    f = sys.flags
    flags: list[str] = []
    if f.isolated:
        flags.append("I")
    if f.no_site:
        flags.append("S")
    if f.dont_write_bytecode:
        flags.append("B")
    if f.optimize:
        flags.append("O" * f.optimize if f.optimize > 1 else "O")
    return f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={','.join(flags)}"

EXPECTED_QBS_SHA256 = "1578d59de98e1a333021ae3750e4aeda86f9b4302914d97518244acabfea1e25"
EXPECTED_QB_SHA256 = "db164cda29360a58381112a98353a88eaae1f02ec53b05ba94e6452674a7834b"
EXPECTED_EXTENDED_UTC = "2026-12-05T22:38:51Z"

PINNED_DIRS: frozenset[str] = frozenset({"data", "logs", "paper", "scripts"})

# B13-R7 Trust Root: every sealed file in the package EXCEPT verify.py and SHA256SUMS.txt.
PINNED_FILE_SHA256: dict[str, str] = {
    "CITATION.cff": "bf787e82c7d240e517b0a3b13b46d150244775d88717be32aea0dcbc705f6acc",
    "FINDINGS-CLOSURE.md": "b633db52baa3146961d63dfeccb220b0dd5645a3c4494d9268df113f8ae212e8",
    "LICENSE-CC-BY-4.0.txt": "f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27",
    "NOTICE.md": "af3526afb9538ca9afe6922047afc860594e00898649b582798143f3bff6b6c3",
    "README.md": "73e2b09e12140e4f0b56ddc68acff2ab518152c7ef42daa28f01cbe2ee96cf9f",
    "REPORT.md": "a166a2bb6679e5fb92706dfbaa1e8640c052206d51f4490f6ab817f274473b34",
    "REVIEW-ALLOWLIST.md": "67d68c80528b6665901eac585e720ec0b439dc50475793ffef800e25dae3f2ce",
    "claims.json": "e197330897fc4036a61f1da923a6b14e47da446318b3f7f2e729331aa2f1b9fd",
    "data/uacd_demo_results.json": "d6b71078d729d1fb26f353a85a8f65b99808d6c23df6e55bafd6c9adbbc685fd",
    "logs/lean_audit_log.txt": "d5be9f21f3b7ed17f9d60cd42d24168587433de82b316029698cf2986c4ae367",
    "logs/lean_decls_print.txt": "6932b79eddb2c8059ed401de3275ff6417e49cadf292cf64e86634a264174037",
    "logs/uacd_demo_log.txt": "4949bda6fc14527a25f1b3d43b6f12d8fc8995035aca77b0a4e90ef276e06ef1",
    "paper/gcy-pvsnp-uacd-audit-v1.pdf": "9324327a479f0091ba53f566007751775d752edd2f6f2c6bc5b4978d9145dd9f",
    "paper/gcy-pvsnp-uacd-audit-v1.tex": "749fca35ad679abced2f64a5dee4e43d8a3f7b8aa0b641fb3b2768f1c8051960",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
    "scripts/run_uacd_suite.py": "4ca36283b4e6226ced3f3011002776ecd87686510c9ae2e724c41129103a30b2",
}

EXPECTED_SEALED_FILES = set(PINNED_FILE_SHA256.keys()) | {"verify.py"}

FORBIDDEN_JSON_KEYS = frozenset({
    "is_regex",
    "skip_checks",
    "allow_unsafe",
    "disable_verify",
    "trust_compiler",
    "ignore_errors",
    "bypass",
    "l3_extra_claim",
    "allow_sorry",
    "skip_lean",
})

PINNED_DEMO_RECORD_INTS: dict[int, dict[str, int]] = {
    0: {"n": 10, "m": 20, "seed": 60003, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 1740, "backtracks": 0},
    1: {"n": 14, "m": 28, "seed": 64013, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 3475, "backtracks": 0},
    2: {"n": 18, "m": 36, "seed": 68066, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 9511, "backtracks": 0},
    3: {"n": 22, "m": 44, "seed": 72009, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 19184, "backtracks": 0},
    4: {"n": 26, "m": 52, "seed": 77222, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 30544, "backtracks": 0},
    5: {"n": 30, "m": 60, "seed": 80574, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 49424, "backtracks": 0},
    6: {"n": 34, "m": 68, "seed": 84543, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 63402, "backtracks": 0},
    7: {"n": 21, "m": 42, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 28427, "backtracks": 0},
    8: {"n": 12, "m": 30, "seed": 92005, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 2010, "backtracks": 0},
    9: {"n": 16, "m": 40, "seed": 96004, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 7462, "backtracks": 0},
    10: {"n": 20, "m": 50, "seed": 100001, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 18323, "backtracks": 0},
    11: {"n": 24, "m": 60, "seed": 104000, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 30379, "backtracks": 0},
    12: {"n": 28, "m": 70, "seed": 328000, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 49273, "backtracks": 0},
    13: {"n": 32, "m": 80, "seed": 332004, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 79668, "backtracks": 0},
    14: {"n": 36, "m": 90, "seed": 336002},
    15: {"n": 40, "m": 100, "seed": 340000},
    16: {"n": 44, "m": 110, "seed": 344004},
    17: {"n": 48, "m": 120, "seed": 348000},
    18: {"n": 14, "m": 28, "seed": 701401, "degree": 4, "probes": 26, "closure_calls": 27, "multiplications": 9313, "backtracks": 0},
    19: {"n": 18, "m": 36, "seed": 701800, "degree": 4, "probes": 36, "closure_calls": 37, "multiplications": 23601, "backtracks": 0},
    20: {"n": 22, "m": 44, "seed": 702200, "degree": 4, "probes": 44, "closure_calls": 45, "multiplications": 50101, "backtracks": 0},
    21: {"pigeons": 2, "holes": 2, "n": 21, "m": 41, "degree": 4, "probes": 36, "closure_calls": 37, "multiplications": 42044, "backtracks": 0},
    22: {"pigeons": 3, "holes": 2, "n": 36, "m": 75, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 88460, "backtracks": 0},
    23: {"pigeons": 4, "holes": 3, "n": 99, "m": 217},
    24: {"nv": 8, "n_vars": 16, "closure_rank": 4124, "closure_cols": 4573, "degree": 4, "probes": 2, "closure_calls": 3, "multiplications": 20204, "backtracks": 0},
    25: {"nv": 10, "n_vars": 20, "closure_rank": 8405, "closure_cols": 10206, "degree": 4, "probes": 2, "closure_calls": 3, "multiplications": 31592, "backtracks": 0},
    26: {"nv": 12, "n_vars": 24, "closure_rank": 14946, "closure_cols": 19875, "degree": 4, "probes": 3, "closure_calls": 4, "multiplications": 64774, "backtracks": 0},
    27: {"timeout_cap_s": 300, "n": 36, "m": 90, "seed": 336002, "degree": 4, "probes": 0, "closure_calls": 1, "multiplications": 194506, "backtracks": 0},
}

ISO_UTC_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")


class VerificationError(ValueError):
    """Raised when a domain, receipt, or semantic verification invariant fails."""


class FaultSetupError(RuntimeError):
    """Raised when test/fault setup or baseline preconditions fail (never counted as rejection)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def require_setup(cond: bool, msg: str) -> None:
    if not cond:
        raise FaultSetupError(msg)


def inspect_tree_walk_entries_with_dirs(
    walk_iter: Any,
    lstat_fn: Any,
    islink_fn: Any,
    root_str: str,
    *,
    check_symlinks_and_specials: bool = True,
    check_hardlinks: bool = True,
    check_pycache_dirs: bool = True,
) -> tuple[list[str], list[str]]:
    """Inspect BOTH dirnames and filenames via os.lstat downward (B13-R9: exact dirs, symlinks, non-regular, st_nlink==1)."""
    regular_dirs: list[str] = []
    regular_files: list[str] = []
    for dirpath, dirnames, filenames in walk_iter:
        dirnames.sort()
        filenames.sort()
        for dn in list(dirnames):
            full = os.path.join(dirpath, dn)
            rel = os.path.relpath(full, root_str).replace(os.sep, "/")
            st = lstat_fn(full)
            if stat.S_ISLNK(st.st_mode) or islink_fn(full):
                if check_symlinks_and_specials:
                    raise VerificationError(f"bundle_tree: forbidden symlinked directory {rel!r}")
                dirnames.remove(dn)
                continue
            if not stat.S_ISDIR(st.st_mode):
                if check_symlinks_and_specials:
                    raise VerificationError(f"bundle_tree: forbidden non-directory entry in dirnames {rel!r}")
                dirnames.remove(dn)
                continue
            if check_pycache_dirs and dn == "__pycache__":
                raise VerificationError(f"bundle_tree: forbidden __pycache__ directory {rel!r}")
            regular_dirs.append(rel)
        for fn in filenames:
            full = os.path.join(dirpath, fn)
            rel = os.path.relpath(full, root_str).replace(os.sep, "/")
            st = lstat_fn(full)
            if stat.S_ISLNK(st.st_mode) or islink_fn(full):
                if check_symlinks_and_specials:
                    raise VerificationError(f"bundle_tree: forbidden symlinked file {rel!r}")
                continue
            if not stat.S_ISREG(st.st_mode):
                if check_symlinks_and_specials:
                    raise VerificationError(f"bundle_tree: forbidden non-regular file (FIFO/device/socket) {rel!r}")
                continue
            nlink = getattr(st, "st_nlink", 1)
            if check_hardlinks and nlink != 1:
                raise VerificationError(f"bundle_tree: forbidden multiply-linked regular file (st_nlink={nlink}) {rel!r}")
            regular_files.append(rel)
    return sorted(regular_dirs), sorted(regular_files)


def inspect_tree_walk_entries(
    walk_iter: Any,
    lstat_fn: Any,
    islink_fn: Any,
    root_str: str,
    *,
    check_symlinks_and_specials: bool = True,
    check_hardlinks: bool = True,
    check_pycache_dirs: bool = True,
) -> list[str]:
    """Compatibility wrapper returning sorted regular files."""
    _, files = inspect_tree_walk_entries_with_dirs(
        walk_iter,
        lstat_fn,
        islink_fn,
        root_str,
        check_symlinks_and_specials=check_symlinks_and_specials,
        check_hardlinks=check_hardlinks,
        check_pycache_dirs=check_pycache_dirs,
    )
    return files


def walk_bundle_tree(
    root: Path,
    *,
    check_symlinks_and_specials: bool = True,
    check_hardlinks: bool = True,
    check_pycache_dirs: bool = True,
) -> tuple[list[str], list[str]]:
    """Walk bundle tree with followlinks=False, inspecting both dirnames and filenames via os.lstat downward."""
    root_str = str(root)
    return inspect_tree_walk_entries_with_dirs(
        os.walk(root_str, followlinks=False),
        os.lstat,
        os.path.islink,
        root_str,
        check_symlinks_and_specials=check_symlinks_and_specials,
        check_hardlinks=check_hardlinks,
        check_pycache_dirs=check_pycache_dirs,
    )


def walk_bundle_regular_files(
    root: Path,
    *,
    check_symlinks_and_specials: bool = True,
) -> list[str]:
    """Walk bundle tree returning sorted regular files."""
    _, files = walk_bundle_tree(
        root,
        check_symlinks_and_specials=check_symlinks_and_specials,
        check_hardlinks=True,
        check_pycache_dirs=True,
    )
    return files


def check_exact_dir_inventory(
    actual_dirs: set[str],
    expected_dirs: frozenset[str] = PINNED_DIRS,
    *,
    enabled: bool = True,
) -> None:
    if not enabled:
        return
    missing = sorted(set(expected_dirs) - actual_dirs)
    extra = sorted(actual_dirs - set(expected_dirs))
    require(
        not missing and not extra,
        f"bundle_tree: directory inventory mismatch missing={missing} extra={extra}",
    )


def validate_sha256sums_bytes(
    raw_bytes: bytes,
    *,
    strict_grammar: bool = True,
) -> list[tuple[str, str]]:
    """Enforce exact canonical SHA256SUMS.txt grammar (B13-R10.3 / PNP-R15-05)."""
    if strict_grammar:
        require(b"\r" not in raw_bytes, "SHA256SUMS.txt: forbidden CR / CRLF line endings")
        require(raw_bytes.endswith(b"\n"), "SHA256SUMS.txt: must end with LF newline")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError(f"SHA256SUMS.txt: invalid UTF-8: {exc}") from exc

    entries: list[tuple[str, str]] = []
    seen_rels: set[str] = set()
    if strict_grammar:
        lines = text[:-1].split("\n")
        require(bool(lines), "SHA256SUMS.txt: empty manifest")
        for lineno, line in enumerate(lines, 1):
            require(line != "", f"SHA256SUMS.txt:{lineno}: blank line forbidden")
            require("\t" not in line, f"SHA256SUMS.txt:{lineno}: tab separator forbidden")
            m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
            require(
                m is not None,
                f"SHA256SUMS.txt:{lineno}: non-canonical line format (must match ^[0-9a-f]{{64}}  <path>$): {line!r}",
            )
            digest, rel = m.group(1), m.group(2)
            require(
                rel == rel.strip() and not rel[0].isspace() and not rel[-1].isspace(),
                f"SHA256SUMS.txt:{lineno}: leading or trailing whitespace in path {rel!r}",
            )
            require(not rel.startswith("*"), f"SHA256SUMS.txt:{lineno}: binary-mode '*' prefix forbidden: {rel!r}")
            require(
                not rel.startswith("./") and not rel.startswith("/") and "\\" not in rel and "//" not in rel and ".." not in rel.split("/"),
                f"SHA256SUMS.txt:{lineno}: non-canonical path {rel!r}",
            )
            require(rel not in seen_rels, f"SHA256SUMS.txt:{lineno}: duplicate entry {rel!r}")
            seen_rels.add(rel)
            entries.append((digest, rel))
        rels = [r for _, r in entries]
        require(rels == sorted(rels), "SHA256SUMS.txt: entries are not sorted in canonical lexicographical path order")
    else:
        for lineno, line in enumerate(text.splitlines(), 1):
            if not line.strip():
                continue
            parts = line.split(None, 1)
            require(len(parts) == 2, f"SHA256SUMS.txt:{lineno}: malformed line {line!r}")
            digest, rel = parts[0].strip().lower(), parts[1].strip()
            require(bool(re.fullmatch(r"[0-9a-f]{64}", digest)), f"SHA256SUMS.txt:{lineno}: malformed sha256 {digest!r}")
            require(rel not in seen_rels, f"Duplicate SHA256SUMS entry: {rel}")
            seen_rels.add(rel)
            entries.append((digest, rel))
    return entries


def check_stage0_file_inventory(
    actual_files: set[str],
    expected_all_files: set[str],
    listed_files: set[str],
    expected_sealed_files: set[str],
    *,
    enforce_exact_inventory: bool = True,
) -> None:
    """Stage 0 exact file & manifest inventory gate (B13-R11.2): rejects any extra/shadow file, listed or unlisted."""
    if not enforce_exact_inventory:
        return
    missing_disk = sorted(expected_all_files - actual_files)
    extra_disk = sorted(actual_files - expected_all_files)
    require(
        not missing_disk and not extra_disk,
        f"Stage 0: file inventory mismatch missing={missing_disk} extra={extra_disk}",
    )
    missing_manifest = sorted(expected_sealed_files - listed_files)
    extra_manifest = sorted(listed_files - expected_sealed_files)
    require(
        not missing_manifest and not extra_manifest,
        f"Stage 0: SHA256SUMS.txt inventory mismatch missing={missing_manifest} extra={extra_manifest}",
    )


def check_stage0_sys_path_clean(
    entries: list[str],
    root_real: str,
    *,
    enabled: bool = True,
) -> None:
    """Reject any '', '.', or package-root path in sys.path during Stage 0 (B13-R11.1)."""
    if not enabled:
        return
    root_prefix = root_real + os.sep
    for entry in entries:
        require(entry not in ("", "."), f"Stage 0: unsanitized sys.path entry {entry!r}")
        try:
            er = os.path.realpath(entry)
        except OSError:
            continue
        require(
            er != root_real and not er.startswith(root_prefix),
            f"Stage 0: package path present in sys.path: {entry!r}",
        )


def preflight_verify_pinned_digests(
    root: Path,
    expected_digests: dict[str, str],
    *,
    enabled: bool = True,
) -> int:
    """Fail-fast Stage 0 authentication of exact dirs, exact files, manifest grammar & non-root SHA-256 BEFORE any package load (B13-R11)."""
    if not enabled:
        return len(expected_digests) + 1
    try:
        root_st = os.stat(root)
    except OSError as exc:
        raise VerificationError(f"Stage 0: cannot stat bundle root: {exc}") from exc
    require(stat.S_ISDIR(root_st.st_mode), "Stage 0: bundle root is not a directory")

    check_stage0_sys_path_clean(list(sys.path), os.path.realpath(str(root)), enabled=True)

    # Reject symlinked dirs/files, non-regular objects, hardlinks, extra/empty dirs, and __pycache__ BEFORE loading anything
    all_dirs, all_regular = walk_bundle_tree(
        root, check_symlinks_and_specials=True, check_hardlinks=True, check_pycache_dirs=True,
    )
    check_exact_dir_inventory(set(all_dirs), PINNED_DIRS, enabled=True)
    bad_pyc = sorted(
        rel
        for rel in all_regular
        if rel.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/")
    )
    require(not bad_pyc, f"Stage 0: forbidden bytecode/pycache file(s) present: {bad_pyc}")

    sums_path = root / "SHA256SUMS.txt"
    try:
        sums_st = os.lstat(sums_path)
    except OSError as exc:
        raise VerificationError(f"Stage 0: missing SHA256SUMS.txt: {exc}") from exc
    require(
        not stat.S_ISLNK(sums_st.st_mode) and not os.path.islink(sums_path) and stat.S_ISREG(sums_st.st_mode) and sums_st.st_nlink == 1,
        "Stage 0: SHA256SUMS.txt must be a single-link regular non-symlink file",
    )
    entries = validate_sha256sums_bytes(sums_path.read_bytes(), strict_grammar=True)
    listed_map = {rel: digest for digest, rel in entries}

    expected_sealed = set(expected_digests.keys()) | {"verify.py"}
    expected_all = expected_sealed | {"SHA256SUMS.txt"}
    check_stage0_file_inventory(
        set(all_regular),
        expected_all,
        set(listed_map.keys()),
        expected_sealed,
        enforce_exact_inventory=True,
    )

    for rel, exp in sorted(expected_digests.items()):
        fp = root / rel
        try:
            st = os.lstat(fp)
        except OSError as exc:
            raise VerificationError(f"Stage 0: missing pinned file {rel!r}: {exc}") from exc
        require(
            not stat.S_ISLNK(st.st_mode) and not os.path.islink(fp) and stat.S_ISREG(st.st_mode) and st.st_nlink == 1,
            f"Stage 0: non-regular, symlinked, or multiply-linked pinned file {rel!r}",
        )
        got = hashlib.sha256(fp.read_bytes()).hexdigest()
        require(
            got == exp,
            f"Stage 0: pinned SHA-256 mismatch on {rel!r} (got {got}, expected {exp})",
        )
        require(
            listed_map.get(rel) == exp,
            f"Stage 0: SHA256SUMS.txt digest mismatch against pin on {rel!r}",
        )

    vpath = root / "verify.py"
    try:
        vst = os.lstat(vpath)
    except OSError as exc:
        raise VerificationError(f"Stage 0: missing verify.py: {exc}") from exc
    require(
        not stat.S_ISLNK(vst.st_mode) and not os.path.islink(vpath) and stat.S_ISREG(vst.st_mode) and vst.st_nlink == 1,
        "Stage 0: verify.py must be a single-link regular non-symlink file",
    )
    got_v = hashlib.sha256(vpath.read_bytes()).hexdigest()
    require(
        got_v == listed_map.get("verify.py"),
        "Stage 0: SHA-256 mismatch on 'verify.py' against SHA256SUMS.txt",
    )
    return len(entries)


def load_authenticated_module(mod_name: str, rel_path: str) -> Any:
    """Load a Stage-0-authenticated package module by explicit path without touching sys.path (B13-R11.3)."""
    full_path = ROOT / rel_path
    try:
        st = os.lstat(full_path)
    except OSError as exc:
        raise VerificationError(f"Stage 0: missing module {rel_path!r}: {exc}") from exc
    require(
        not stat.S_ISLNK(st.st_mode) and not os.path.islink(full_path) and stat.S_ISREG(st.st_mode) and st.st_nlink == 1,
        f"Stage 0: refusing to load non-regular/symlink/hardlinked module {rel_path!r}",
    )
    exp_sha = PINNED_FILE_SHA256.get(rel_path)
    require(exp_sha is not None, f"Stage 0: unpinned module path {rel_path!r}")
    got_sha = hashlib.sha256(full_path.read_bytes()).hexdigest()
    require(got_sha == exp_sha, f"Stage 0: module SHA-256 mismatch before load on {rel_path!r}")
    spec = importlib.util.spec_from_file_location(mod_name, str(full_path))
    require(spec is not None and spec.loader is not None, f"Stage 0: cannot build import spec for {rel_path!r}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def load_authenticated_modules() -> tuple[Any, Any, int]:
    """Run Stage 0 authentication first, then load gcy_claims and gcy_receipts by explicit path (B13-R11)."""
    n_sealed = preflight_verify_pinned_digests(ROOT, PINNED_FILE_SHA256, enabled=True)
    gc_mod = load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
    gr_mod = load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")
    return gc_mod, gr_mod, n_sealed


def snapshot_bundle() -> dict[str, tuple[int, str]]:
    """Safe zero-follow snapshot of bundle tree (inspects both dirnames and filenames via os.lstat)."""
    snap: dict[str, tuple[int, str]] = {}
    root_str = str(ROOT)
    for dirpath, dirnames, filenames in os.walk(root_str, followlinks=False):
        dirnames.sort()
        filenames.sort()
        for dn in list(dirnames):
            full = os.path.join(dirpath, dn)
            rel = os.path.relpath(full, root_str).replace(os.sep, "/")
            st = os.lstat(full)
            if stat.S_ISLNK(st.st_mode) or os.path.islink(full):
                snap[f"DIRLINK:{rel}"] = (st.st_mode, os.readlink(full))
                dirnames.remove(dn)
            elif not stat.S_ISDIR(st.st_mode):
                snap[f"DIRSPEC:{rel}"] = (st.st_mode, "non-dir")
                dirnames.remove(dn)
            else:
                snap[f"DIR:{rel}"] = (0, "dir")
        for fn in filenames:
            full = os.path.join(dirpath, fn)
            rel = os.path.relpath(full, root_str).replace(os.sep, "/")
            st = os.lstat(full)
            if stat.S_ISLNK(st.st_mode) or os.path.islink(full):
                snap[f"LINK:{rel}"] = (st.st_mode, os.readlink(full))
            elif stat.S_ISREG(st.st_mode):
                raw = Path(full).read_bytes()
                snap[rel] = (len(raw), hashlib.sha256(raw).hexdigest())
            else:
                snap[f"SPEC:{rel}"] = (st.st_mode, "non-reg")
    return snap


def check_manifest_inventory(
    gr: Any,
    listed_files: set[str],
    actual_files: set[str],
    expected_files: set[str],
    *,
    check_pycache: bool = True,
) -> None:
    """Enforce exact file inventory via gcy_receipts.check_exact_file_inventory (supports isolated fault_20 fixture)."""
    inv_errs = gr.check_exact_file_inventory(
        actual_files,
        expected_files,
        excluded=("SHA256SUMS.txt",),
        reject_pycache=check_pycache,
        label="bundle_inventory",
    )
    require(not inv_errs, "; ".join(inv_errs))
    if check_pycache:
        bad_listed = sorted(
            rel for rel in listed_files
            if rel.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/")
        )
        require(not bad_listed, f"bundle_inventory: forbidden bytecode/pycache in manifest: {bad_listed}")
    require(listed_files == expected_files, f"Sealed file set mismatch: {sorted(listed_files ^ expected_files)}")
    require(actual_files == listed_files, f"Unlisted or missing files on disk: {sorted(actual_files ^ listed_files)}")


def verify_sha256sums(gr: Any) -> int:
    sums_path = ROOT / "SHA256SUMS.txt"
    try:
        sums_st = os.lstat(sums_path)
    except OSError as exc:
        raise VerificationError(f"Missing SHA256SUMS.txt: {exc}") from exc
    require(not stat.S_ISLNK(sums_st.st_mode) and stat.S_ISREG(sums_st.st_mode) and sums_st.st_nlink == 1, "SHA256SUMS.txt must be a single-link regular non-symlink file")
    entries = validate_sha256sums_bytes(sums_path.read_bytes(), strict_grammar=True)
    listed: set[str] = set()
    count = 0
    for expected, rel in entries:
        listed.add(rel)
        target = ROOT / rel
        try:
            tgt_st = os.lstat(target)
        except OSError as exc:
            raise VerificationError(f"Missing sealed file: {rel}") from exc
        require(
            not stat.S_ISLNK(tgt_st.st_mode) and not os.path.islink(target) and stat.S_ISREG(tgt_st.st_mode) and tgt_st.st_nlink == 1,
            f"Non-regular, symlinked, or multiply-linked sealed file: {rel}",
        )
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        require(actual == expected, f"SHA-256 mismatch on {rel}")
        count += 1
    actual_files = {
        rel
        for rel in walk_bundle_regular_files(ROOT, check_symlinks_and_specials=True)
        if rel != "SHA256SUMS.txt"
    }
    check_manifest_inventory(gr, listed, actual_files, EXPECTED_SEALED_FILES, check_pycache=True)
    pin_errs = gr.check_pinned_file_digests(ROOT, PINNED_FILE_SHA256, label="pinned_digests")
    require(not pin_errs, "; ".join(pin_errs))
    return count


def verify_ast_and_suite_preflight(gc: Any) -> None:
    py_sources = {
        rel: (ROOT / rel).read_text(encoding="utf-8")
        for rel in walk_bundle_regular_files(ROOT, check_symlinks_and_specials=True)
        if rel.endswith(".py")
    }
    errs = gc.check_ast_zero_assert(py_sources)
    require(not errs, f"Python AST assert violation(s): {errs}")

    # B13-R10.1: Every non-root .py module must refuse direct execution as its first executable statement before any import
    for rel, src in sorted(py_sources.items()):
        if rel == "verify.py":
            continue
        mod_tree = ast.parse(src, filename=rel)
        stmts = [
            node for node in mod_tree.body
            if not (isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str))
            and not (isinstance(node, ast.ImportFrom) and node.module == "__future__")
        ]
        require(bool(stmts) and isinstance(stmts[0], ast.If), f"B13-R10.1 violation: {rel} missing top-level __main__ refusal guard before imports")
        test_src = ast.unparse(stmts[0].test)
        require(
            test_src in ("__name__ == '__main__'", "'__main__' == __name__"),
            f"B13-R10.1 violation: {rel} first executable statement is not __main__ refusal guard ({test_src!r})",
        )
        has_exit2 = any(
            isinstance(n, ast.Raise) and isinstance(n.exc, ast.Call) and isinstance(n.exc.func, ast.Name) and n.exc.func.id == "SystemExit"
            for n in ast.walk(stmts[0])
        )
        require(has_exit2, f"B13-R10.1 violation: {rel} __main__ guard does not raise SystemExit")

    # B13-R12.1 / B13-R11.1 / B13-R11.3: AST-verify verify.py only imports os/sys before _trusted_start()
    # and _bootstrap_sanitize_sys_path(), calls _trusted_start() first, and never calls sys.path.insert/append
    root_tree = ast.parse(py_sources["verify.py"], filename="verify.py")
    trusted_seen = False
    sanitized_seen = False
    for node in root_tree.body:
        if (
            isinstance(node, ast.Expr)
            and isinstance(node.value, ast.Call)
            and isinstance(node.value.func, ast.Name)
            and node.value.func.id == "_trusted_start"
        ):
            require(not sanitized_seen, "B13-R12.1 violation: _trusted_start() must run before _bootstrap_sanitize_sys_path()")
            trusted_seen = True
            continue
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "_ROOT_ABS" for t in node.targets):
            require(trusted_seen, "B13-R12.1 violation: _bootstrap_sanitize_sys_path() ran before _trusted_start()")
            sanitized_seen = True
            continue
        if not sanitized_seen:
            if isinstance(node, ast.Import):
                for alias in node.names:
                    require(
                        alias.name in ("os", "sys"),
                        f"B13-R12.1/R11.1 violation: verify.py imports {alias.name!r} before trusted start / sys.path sanitization",
                    )
            elif isinstance(node, ast.ImportFrom):
                raise VerificationError(
                    f"B13-R12.1 violation: verify.py from-imports {node.module!r} before _trusted_start()"
                )
    require(trusted_seen, "B13-R12.1 violation: verify.py missing _trusted_start() call")
    require(sanitized_seen, "B13-R11.1 violation: verify.py missing _ROOT_ABS = _bootstrap_sanitize_sys_path()")
    for node in ast.walk(root_tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr in ("insert", "append"):
            val = node.func.value
            if isinstance(val, ast.Attribute) and isinstance(val.value, ast.Name) and val.value.id == "sys" and val.attr == "path":
                raise VerificationError(f"B13-R11.3 violation: verify.py calls sys.path.{node.func.attr}()")

    # PNP-R12-02: AST-verify scripts/run_uacd_suite.py does not import quartic_bridge_SAT at top level
    suite_src = py_sources["scripts/run_uacd_suite.py"]
    tree = ast.parse(suite_src, filename="scripts/run_uacd_suite.py")
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                require(
                    alias.name not in ("quartic_bridge_SAT", "quartic_bridge"),
                    f"PNP-R12-02 violation: top-level import of {alias.name} in run_uacd_suite.py",
                )
        elif isinstance(node, ast.ImportFrom):
            require(
                node.module not in ("quartic_bridge_SAT", "quartic_bridge"),
                f"PNP-R12-02 violation: top-level from-import of {node.module} in run_uacd_suite.py",
            )
    require(
        f'EXPECTED_QBS_SHA256 = "{EXPECTED_QBS_SHA256}"' in suite_src
        and f'EXPECTED_QB_SHA256 = "{EXPECTED_QB_SHA256}"' in suite_src
        and "def authenticate_upstream_files(" in suite_src,
        "PNP-R12-02 violation: run_uacd_suite.py missing pinned preflight hash authentication",
    )


def _poly_reduce_bm_gf3(terms: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    """Reduce multivariate polynomial over GF(3) modulo B_{w,c}=x^2-x and M_{w,c,c'}=x_{w,c}x_{w,c'}."""
    out: dict[tuple[int, ...], int] = {}
    for mon, c in terms.items():
        c_mod = c % 3
        if c_mod == 0:
            continue
        uniq = tuple(sorted(set(mon)))
        u_vars = [v for v in uniq if v < 3]
        v_vars = [v for v in uniq if v >= 3]
        if len(u_vars) > 1 or len(v_vars) > 1:
            continue
        out[uniq] = (out.get(uniq, 0) + c_mod) % 3
        if out[uniq] == 0:
            del out[uniq]
    return out


def _poly_add(a: dict[tuple[int, ...], int], b: dict[tuple[int, ...], int], scale_b: int = 1) -> dict[tuple[int, ...], int]:
    out = dict(a)
    for m, c in b.items():
        val = (out.get(m, 0) + scale_b * c) % 3
        if val:
            out[m] = val
        elif m in out:
            del out[m]
    return out


def _poly_mul(a: dict[tuple[int, ...], int], b: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(sorted(m1 + m2))
            out[m] = (out.get(m, 0) + c1 * c2) % 3
    return {k: v for k, v in out.items() if v}


def verify_gf3_equivalence(bad_coeff: bool = False, bad_deg2_ideal: bool = False) -> None:
    coeff = 1 if bad_coeff else 2
    for y in (0, 1, 2):
        require((y**3 - y) % 3 == 0, "GF(3) field axiom failed")
        x0 = (1 - y * y) % 3
        x1 = (2 * y * y + 2 * y) % 3
        x2 = (2 * y * y + y) % 3
        vec = (x0, x1, x2)
        require(sum(vec) % 3 == 1 and sorted(vec) == [0, 0, 1], f"Lagrange inverse failed for y={y}")
        require((x1 + 2 * x2) % 3 == y, f"Linear map failed for y={y}")

    for cu in range(3):
        for cv in range(3):
            xu = [1 if i == cu else 0 for i in range(3)]
            xv = [1 if i == cv else 0 for i in range(3)]
            yu = (xu[1] + coeff * xu[2]) % 3
            yv = (xv[1] + coeff * xv[2]) % 3
            e_uacd = ((yu - yv) ** 2 - 1) % 3
            e_ind = (-(xu[0] * xv[0] + xu[1] * xv[1] + xu[2] * xv[2])) % 3
            require(e_uacd == e_ind, f"GF(3) equivalence mismatch at ({cu},{cv}): {e_uacd} != {e_ind}")

    ONE = {(): 1}
    xu0, xu1, xu2, xv0, xv1, xv2 = ({(i,): 1} for i in range(6))
    yu_p = _poly_add(xu1, xu2, coeff)
    yv_p = _poly_add(xv1, xv2, coeff)
    diff_y = _poly_add(yu_p, yv_p, -1)
    E_p = _poly_add(_poly_mul(diff_y, diff_y), ONE, -1)
    Su_p = _poly_add(_poly_add(xu0, xu1), xu2)
    Sv_p = _poly_add(_poly_add(xv0, xv1), xv2)
    Iu_p = _poly_add(Su_p, ONE, -1)
    Iv_p = _poly_add(Sv_p, ONE, -1)
    Sdot_p = _poly_add(_poly_add(_poly_mul(xu0, xv0), _poly_mul(xu1, xv1)), _poly_mul(xu2, xv2))

    lhs_id = _poly_add(_poly_mul(Su_p, Sv_p), ONE, -1)
    rhs_id = _poly_add(_poly_mul(Iu_p, Sv_p), Iv_p)
    require(lhs_id == rhs_id, "S_u S_v - 1 != I_u S_v + I_v")

    if bad_deg2_ideal:
        W_p = _poly_add(
            _poly_add(_poly_mul(_poly_add(Iu_p, xu0, -1), _poly_add(Iv_p, xv0, -1)), _poly_mul(Iu_p, xv0)),
            _poly_mul(Iv_p, xu0),
        )
        W_p = {m: (-c) % 3 for m, c in W_p.items() if (-c) % 3}
    else:
        W_via_S = _poly_add(
            _poly_add(lhs_id, _poly_mul(Iu_p, _poly_add(xv1, xv2)), -1),
            _poly_mul(Iv_p, _poly_add(xu1, xu2)),
            -1,
        )
        W_p = _poly_add(_poly_add(_poly_mul(Iu_p, xv0), _poly_mul(Iv_p, xu0)), _poly_mul(Iu_p, Iv_p), -1)
        require(W_via_S == W_p, "Degree-2 witness equivalence failed")

    rem = _poly_reduce_bm_gf3(_poly_add(_poly_add(E_p, W_p, -1), Sdot_p))
    require(not rem, f"Symbolic GF(3)/<B,M> edge derivation mismatch: non-zero remainder {rem}")


def verify_tseitin_k44_exhaustive(charges: list[int], *, check_exhaustive: bool = True) -> None:
    """Exhaustive 2^16 = 65,536 assignment check on K4,4 (separated from odd-charge precondition for PNP-R12-05)."""
    nv = 8
    edges = [(i, 4 + j) for i in range(4) for j in range(4)]
    require_setup(len(charges) == nv, f"K4,4 charges length must be {nv}")
    inc: list[list[int]] = [[] for _ in range(nv)]
    for idx, (u, v) in enumerate(edges):
        inc[u].append(idx)
        inc[v].append(idx)
    m = len(edges)
    require(m == 16, "Tseitin_K44 must have 16 edge variables")
    if not check_exhaustive:
        return
    for assign in range(1 << m):
        ok = True
        for v in range(nv):
            if sum((assign >> idx) & 1 for idx in inc[v]) % 2 != charges[v]:
                ok = False
                break
        require(not ok, f"Tseitin_K44 unexpectedly satisfiable (witness assign={assign})")


def verify_tseitin_instances(even_charge: bool = False) -> None:
    cases = [
        ("Tseitin_K44", 8, [(i, 4 + j) for i in range(4) for j in range(4)]),
        ("Tseitin_K55_minus_M", 10, [(i, 5 + j) for i in range(5) for j in range(5) if i != j]),
        ("Tseitin_Bip66_4reg", 12, sorted(set((i, 6 + (i + s) % 6) for i in range(6) for s in (0, 1, 2, 4)))),
    ]
    for name, nv, edges in cases:
        deg = [0] * nv
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
        require(all(d == 4 for d in deg), f"{name} not 4-regular")
        charges = [0 for _ in range(nv)] if even_charge else [1 if v == 0 else 0 for v in range(nv)]
        require(sum(charges) % 2 == 1, f"{name} mod-2 parity charge sum is even (satisfiable)")
        if name == "Tseitin_K44":
            verify_tseitin_k44_exhaustive(charges, check_exhaustive=True)


def dsatur_3col(n: int, edges: list[tuple[int, int]]) -> bool:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    def go(left: int, c0: int, c1: int, c2: int) -> bool:
        if not left:
            return True
        cs = (c0, c1, c2)
        best, vb, opts = -1, 0, 0
        z = left
        while z:
            b = z & -z
            z ^= b
            v = b.bit_length() - 1
            used = sum(1 << i for i, c in enumerate(cs) if adj[v] & c)
            avail = 7 ^ used
            if not avail:
                return False
            score = used.bit_count() * n + adj[v].bit_count()
            if score > best:
                best, vb, opts = score, b, avail
        for i, c in enumerate(cs):
            if opts & (1 << i):
                if go(left ^ vb, c0 | vb if i == 0 else c0, c1 | vb if i == 1 else c1, c2 | vb if i == 2 else c2):
                    return True
                if not c:
                    break
        return False

    return go((1 << n) - 1, 0, 0, 0)


def rand_k_regular(n: int, k: int, seed: int) -> list[tuple[int, int]] | None:
    rng = random.Random(seed)
    for _ in range(500):
        stubs = [v for v in range(n) for _ in range(k)]
        rng.shuffle(stubs)
        edges: set[tuple[int, int]] = set()
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v:
                ok = False
                break
            e = (u, v) if u < v else (v, u)
            if e in edges:
                ok = False
                break
            edges.add(e)
        if ok:
            return sorted(edges)
    return None


def has_k4(n: int, edges: list[tuple[int, int]]) -> bool:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for u, v in edges:
        common = adj[u] & adj[v]
        if common.bit_count() >= 2:
            vs = [w for w in range(n) if (common >> w) & 1]
            for i in range(len(vs)):
                a = vs[i]
                for j in range(i + 1, len(vs)):
                    if (adj[a] >> vs[j]) & 1:
                        return True
    return False


def brinkmann_graph() -> tuple[int, list[tuple[int, int]]]:
    """Construct the 21-vertex, 42-edge, 4-regular, girth-5 Brinkmann graph."""
    edges: set[tuple[int, int]] = set()
    for i in range(7):
        for a, b in (
            (i, (i + 2) % 7),
            (7 + i, 7 + (i + 1) % 7),
            (14 + i, i),
            (14 + i, (i + 1) % 7),
            (14 + i, 7 + i),
            (14 + i, 7 + (i + 3) % 7),
        ):
            edges.add((a, b) if a < b else (b, a))
    return 21, sorted(edges)


def graph_has_cycle_le4(n: int, edges: list[tuple[int, int]]) -> bool:
    """Check whether a simple graph contains any 3-cycle or 4-cycle."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for u, v in edges:
        if adj[u] & adj[v]:
            return True
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] & adj[v]).bit_count() >= 2:
                return True
    return False


def build_fphp_3col(pigeons: int, holes: int) -> tuple[int, list[tuple[int, int]]]:
    edges = [(0, 1), (0, 2), (1, 2)]
    nxt = 3
    x: dict[tuple[int, int], int] = {}
    for p in range(pigeons):
        for h in range(holes):
            x[(p, h)] = nxt
            edges.append((nxt, 2))
            nxt += 1

    def add_not_both_true(u: int, v: int) -> None:
        nonlocal nxt
        a, b = nxt, nxt + 1
        nxt += 2
        edges.extend([(u, a), (v, b), (a, b), (a, 2), (b, 2)])

    def add_at_least_one(lits: list[int]) -> None:
        nonlocal nxt
        cur = lits[0]
        for l in lits[1:]:
            p, q, r = nxt, nxt + 1, nxt + 2
            nxt += 3
            edges.extend([(cur, p), (l, q), (p, q), (p, r), (q, r), (r, 2)])
            cur = r
        edges.append((cur, 1))

    for p in range(pigeons):
        add_at_least_one([x[(p, h)] for h in range(holes)])
    for p in range(pigeons):
        for h1 in range(holes):
            for h2 in range(h1 + 1, holes):
                add_not_both_true(x[(p, h1)], x[(p, h2)])
    for h in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                add_not_both_true(x[(p1, h)], x[(p2, h)])
    return nxt, sorted(set(tuple(sorted(e)) for e in edges))


def record_key(rec: dict[str, Any]) -> str:
    suite = rec["suite"]
    if suite in ("4reg_k4free_unsat", "5reg_k4free_unsat", "4reg_sat", "5reg_k4free_unsat_extended_300s"):
        return f"{suite}:{rec['n']}:{rec['seed']}"
    if suite == "brinkmann_girth5":
        return f"{suite}:{rec['n']}"
    if suite == "fphp_3col":
        return f"{suite}:{rec['pigeons']}:{rec['holes']}:{rec['n']}"
    if suite == "tseitin_4reg_ilp":
        return f"{suite}:{rec['name']}"
    raise VerificationError(f"Unknown suite {suite!r}")


def _scan_forbidden_keys(obj: Any, path: str, label: str) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            require(k not in FORBIDDEN_JSON_KEYS, f"{label}: forbidden key {k!r} at {path}")
            _scan_forbidden_keys(v, f"{path}.{k}" if path else str(k), label)
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _scan_forbidden_keys(v, f"{path}[{i}]", label)


def _check_closed_keys(obj: Any, expected: set[str], label: str) -> None:
    require(isinstance(obj, dict), f"{label}: expected JSON object")
    actual = set(obj.keys())
    extra = sorted(actual - expected)
    missing = sorted(expected - actual)
    require(not extra and not missing, f"{label}: closed schema mismatch (extra={extra}, missing={missing})")


def _check_nonneg_int(val: Any, label: str) -> None:
    require(type(val) is int and val >= 0, f"{label}: expected non-negative int, got {type(val).__name__}({val!r})")


def _check_iso_utc(val: Any, expected: str, label: str) -> None:
    require(isinstance(val, str), f"{label}: expected ISO-8601 UTC string, got {val!r}")
    require(bool(ISO_UTC_RE.fullmatch(val)), f"{label}: malformed ISO-8601 UTC timestamp {val!r}")
    try:
        datetime.datetime.strptime(val, "%Y-%m-%dT%H:%M:%SZ")
    except ValueError as exc:
        raise VerificationError(f"{label}: impossible ISO-8601 UTC timestamp {val!r}: {exc}") from exc
    require(val == expected, f"{label}: timestamp {val!r} != pinned {expected!r}")


def validate_demo_results_schema(
    data: Any,
    *,
    check_closed_keys: bool = True,
    check_int_types: bool = True,
    check_timestamps: bool = True,
    check_forbidden_keys: bool = True,
    check_pinned_counts: bool = True,
) -> None:
    """Explicit B13-R7 semantic validation of data/uacd_demo_results.json."""
    require(isinstance(data, dict), "uacd_demo_results.json: root must be a JSON object")
    if check_forbidden_keys:
        _scan_forbidden_keys(data, "", "uacd_demo_results.json")
    if check_closed_keys:
        _check_closed_keys(data, {"quartic_bridge_SAT_sha256", "quartic_bridge_sha256", "records"}, "uacd_demo_results.json")

    recs = data.get("records")
    require(isinstance(recs, list) and len(recs) == 28, f"Expected 28 demo records, got {len(recs) if isinstance(recs, list) else type(recs).__name__}")

    graph_full_keys = {
        "suite", "n", "m", "seed", "truth", "dsatur_s", "verdict", "witness",
        "reason", "degree", "probes", "closure_calls", "multiplications",
        "seconds", "backtracks", "cli_wall_s",
    }
    graph_timeout_keys = {"suite", "n", "m", "seed", "truth", "dsatur_s", "verdict", "reason", "cli_wall_s"}
    fphp_full_keys = {
        "suite", "pigeons", "holes", "n", "m", "truth", "dsatur_s", "verdict", "witness",
        "reason", "degree", "probes", "closure_calls", "multiplications",
        "seconds", "backtracks", "cli_wall_s",
    }
    fphp_timeout_keys = {"suite", "pigeons", "holes", "n", "m", "truth", "dsatur_s", "verdict", "reason", "cli_wall_s"}
    tseitin_keys = {
        "suite", "name", "nv", "n_vars", "truth", "closure_refuted", "closure_rank",
        "closure_cols", "verify_closed", "verdict", "witness", "reason", "degree",
        "probes", "closure_calls", "multiplications", "seconds", "backtracks", "cli_wall_s",
    }
    ext300_keys = graph_full_keys | {"timeout_cap_s", "utc_recorded"}

    int_fields = (
        "n", "m", "seed", "pigeons", "holes", "nv", "n_vars", "degree",
        "probes", "closure_calls", "multiplications", "backtracks",
        "closure_rank", "closure_cols", "timeout_cap_s",
    )
    float_fields = ("dsatur_s", "seconds", "cli_wall_s")

    for idx, rec in enumerate(recs):
        lbl = f"uacd_demo_results.json:records[{idx}]"
        require(isinstance(rec, dict), f"{lbl}: must be object")
        suite = rec.get("suite")
        verdict = rec.get("verdict")
        if check_closed_keys:
            if suite in ("4reg_k4free_unsat", "brinkmann_girth5", "4reg_sat"):
                exp_k = graph_full_keys
            elif suite == "5reg_k4free_unsat":
                exp_k = graph_timeout_keys if verdict == "TIMEOUT" else graph_full_keys
            elif suite == "fphp_3col":
                exp_k = fphp_timeout_keys if verdict == "TIMEOUT" else fphp_full_keys
            elif suite == "tseitin_4reg_ilp":
                exp_k = tseitin_keys
            elif suite == "5reg_k4free_unsat_extended_300s":
                exp_k = ext300_keys
            else:
                raise VerificationError(f"{lbl}: unknown suite {suite!r}")
            _check_closed_keys(rec, exp_k, lbl)

        if check_int_types:
            for fld in int_fields:
                if fld in rec:
                    if fld == "seed" and suite == "brinkmann_girth5" and rec[fld] is None:
                        continue
                    _check_nonneg_int(rec[fld], f"{lbl}.{fld}")
            for fld in float_fields:
                if fld in rec:
                    v = rec[fld]
                    require(
                        type(v) in (int, float) and math.isfinite(float(v)) and float(v) >= 0.0,
                        f"{lbl}.{fld}: expected non-negative finite number, got {v!r}",
                    )
            if "probes" in rec and "closure_calls" in rec:
                require(rec["closure_calls"] == rec["probes"] + 1, f"{lbl}: closure_calls != probes + 1")
            if "degree" in rec:
                require(rec["degree"] == 4, f"{lbl}: degree != 4")
            if "backtracks" in rec:
                require(rec["backtracks"] == 0, f"{lbl}: backtracks != 0")
            if suite == "tseitin_4reg_ilp":
                require(type(rec.get("closure_refuted")) is bool, f"{lbl}: closure_refuted must be bool")
                require(type(rec.get("verify_closed")) is bool, f"{lbl}: verify_closed must be bool")
                require(rec["closure_rank"] < rec["closure_cols"], f"{lbl}: closure_rank must be < closure_cols")

        if check_timestamps and suite == "5reg_k4free_unsat_extended_300s":
            _check_iso_utc(rec.get("utc_recorded"), EXPECTED_EXTENDED_UTC, f"{lbl}.utc_recorded")

        if check_pinned_counts:
            exp_ints = PINNED_DEMO_RECORD_INTS[idx]
            for fld, exp_val in exp_ints.items():
                got_val = rec.get(fld)
                require(
                    type(got_val) is int and got_val == exp_val,
                    f"{lbl}.{fld}: pinned count mismatch (got {got_val!r}, expected {exp_val!r})",
                )


def validate_claims_schema_and_pins(
    gr: Any,
    manifest: Any,
    *,
    check_closed_keys: bool = True,
    check_pinned_scope: bool = True,
    check_forbidden_keys: bool = True,
) -> None:
    """Explicit B13-R7 closed-schema, forbidden-key, and pinned-scope checks on claims.json."""
    require(isinstance(manifest, dict), "claims.json: root must be a JSON object")
    if check_forbidden_keys:
        _scan_forbidden_keys(manifest, "", "claims.json")

    if check_closed_keys:
        _check_closed_keys(
            manifest,
            {
                "schema_version", "bundle_id", "version", "generated_blocks", "doc_coverage",
                "required_files", "receipts", "claims", "non_claim_allowlist", "release_state",
                "publication_authorized", "external_specialist_review", "verification_scope",
                "lean", "allowed_free_prose", "approved_text_digests",
            },
            "claims.json",
        )
        for i, gb in enumerate(manifest["generated_blocks"]):
            _check_closed_keys(gb, {"id", "file", "format"}, f"claims.json:generated_blocks[{i}]")
        _check_closed_keys(manifest["doc_coverage"], {"docs", "strict_allowlist", "v2_1", "v2_2"}, "claims.json:doc_coverage")
        for i, dc in enumerate(manifest["doc_coverage"]["docs"]):
            _check_closed_keys(dc, {"file", "mode"}, f"claims.json:doc_coverage.docs[{i}]")
        _check_closed_keys(manifest["receipts"], {"lean_audited_decls_60", "demo_records_28", "lean_decls_print"}, "claims.json:receipts")
        for rname, rspec in manifest["receipts"].items():
            _check_closed_keys(rspec, {"expected_ids"}, f"claims.json:receipts.{rname}")
        for i, cl in enumerate(manifest["claims"]):
            allowed_cl_keys = {"id", "status", "forbidden_statuses", "statement", "locations", "evidence"}
            if "bounds" in cl:
                allowed_cl_keys.add("bounds")
            _check_closed_keys(cl, allowed_cl_keys, f"claims.json:claims[{i}]")
            for j, loc in enumerate(cl["locations"]):
                _check_closed_keys(loc, {"file", "pattern"}, f"claims.json:claims[{i}].locations[{j}]")
            for j, bd in enumerate(cl.get("bounds", [])):
                _check_closed_keys(bd, {"id", "direction", "endpoint", "locations"}, f"claims.json:claims[{i}].bounds[{j}]")
                for k, bloc in enumerate(bd["locations"]):
                    _check_closed_keys(bloc, {"file", "pattern"}, f"claims.json:claims[{i}].bounds[{j}].locations[{k}]")
            ev = cl["evidence"]
            require(isinstance(ev, dict) and set(ev.keys()).issubset({"data_file", "data_checks", "lean_audit_log", "lean_decls_print", "references", "written_proof"}), f"claims.json:claims[{i}].evidence: unexpected key(s)")
            for j, dchk in enumerate(ev.get("data_checks", [])):
                _check_closed_keys(dchk, {"path", "equals"}, f"claims.json:claims[{i}].evidence.data_checks[{j}]")
        for i, al in enumerate(manifest["non_claim_allowlist"]):
            _check_closed_keys(al, {"file", "match", "reason", "occurrences"}, f"claims.json:non_claim_allowlist[{i}]")
            _check_nonneg_int(al["occurrences"], f"claims.json:non_claim_allowlist[{i}].occurrences")
            require(al["occurrences"] >= 1, f"claims.json:non_claim_allowlist[{i}].occurrences must be >= 1")
        _check_closed_keys(manifest["verification_scope"], {"lean_invoked"}, "claims.json:verification_scope")
        _check_closed_keys(manifest["lean"], {"logs"}, "claims.json:lean")
        _check_closed_keys(manifest["lean"]["logs"], {"lean_audit_log"}, "claims.json:lean.logs")
        _check_closed_keys(manifest["lean"]["logs"]["lean_audit_log"], {"allowed_axioms", "require_leanchecker_pass"}, "claims.json:lean.logs.lean_audit_log")
        _check_closed_keys(
            manifest["approved_text_digests"],
            {"README.md", "CITATION.cff", "REPORT.md", "paper/gcy-pvsnp-uacd-audit-v1.tex", "NOTICE.md", "REVIEW-ALLOWLIST.md", "FINDINGS-CLOSURE.md"},
            "claims.json:approved_text_digests",
        )

    if check_pinned_scope:
        pin_errs = gr.check_pinned_json_fields(
            manifest,
            {
                "schema_version": "gcy-claims-v2.5",
                "bundle_id": BUNDLE_ID,
                "version": BUNDLE_VERSION,
                "release_state": "DRAFT",
                "publication_authorized": False,
                "external_specialist_review": "OPEN",
                "verification_scope.lean_invoked": True,
                "lean.logs.lean_audit_log.require_leanchecker_pass": False,
                "doc_coverage.strict_allowlist": True,
                "doc_coverage.v2_1": True,
                "doc_coverage.v2_2": True,
                "allowed_free_prose": [],
            },
            label="claims.json",
        )
        require(not pin_errs, "; ".join(pin_errs))


def verify_solver_records_and_bounds(
    gr: Any,
    bad_witness: bool = False,
    claim_tseitin_unsat: bool = False,
    bad_sha: bool = False,
    flip_unsat_to_sat: bool = False,
    flip_timeout_to_unsat: bool = False,
    fphp_vertex_index_witness: bool = False,
    wrong_unsat_count: bool = False,
) -> tuple[dict[str, dict[str, int]], dict[str, dict[str, Any]]]:
    data = gr.load_strict_json(ROOT / "data" / "uacd_demo_results.json", label="data/uacd_demo_results.json")
    validate_demo_results_schema(data)

    expected_qbs = "0" * 64 if bad_sha else EXPECTED_QBS_SHA256
    require(data["quartic_bridge_SAT_sha256"] == expected_qbs, "quartic_bridge_SAT.py SHA-256 mismatch")
    require(data["quartic_bridge_sha256"] == EXPECTED_QB_SHA256, "quartic_bridge.py SHA-256 mismatch")

    recs = copy.deepcopy(data["records"])
    require(len(recs) == 28, f"Expected 28 demo records, got {len(recs)}")
    if flip_unsat_to_sat:
        flipped = False
        for rec in recs:
            if rec.get("suite") == "4reg_k4free_unsat" and rec.get("verdict") == "UNSAT":
                rec["verdict"] = "SAT"
                flipped = True
                break
        require_setup(flipped, "Internal fault setup failed: no 4reg_k4free_unsat UNSAT record")
    if flip_timeout_to_unsat:
        flipped = False
        for rec in recs:
            if rec.get("suite") == "5reg_k4free_unsat" and rec.get("n") == 36 and rec.get("verdict") == "TIMEOUT":
                rec["verdict"] = "UNSAT"
                flipped = True
                break
        require_setup(flipped, "Internal fault setup failed: no 5reg_k4free_unsat n=36 TIMEOUT record")

    # Closed-form combinatorial spot check: M_4(n) <= C(n+4, 4) <= (n+1)^4 <= 5*(n+1)^4 for 0 <= n <= 40
    # (counts distinct normal-form monomials with per-variable exponent <= 2 and total degree <= 4;
    #  NOT an offline replay of Lean's Closure4.monosUpTo list construction — PNP-R12-01 / PNP-R12-06).
    for n in range(0, 41):
        if n == 0:
            m4_n = 1
        else:
            c1 = n
            c2 = n * (n - 1) // 2 + n
            c3 = n * (n - 1) * (n - 2) // 6 + n * (n - 1)
            c4 = math.comb(n, 4) + n * math.comb(n - 1, 2) + math.comb(n, 2)
            m4_n = 1 + c1 + c2 + c3 + c4
        require(m4_n <= math.comb(n + 4, 4) <= ((n + 1) ** 4) <= 5 * ((n + 1) ** 4), f"M_4({n}) exceeded bound")

    sat_checked = 0
    unsat_checked = 0
    tseitin_checked = 0
    distinct_unsat_graphs: set[tuple[int, tuple[tuple[int, int], ...]]] = set()
    tallies: dict[str, dict[str, int]] = {}
    records_by_key: dict[str, dict[str, Any]] = {}
    five_reg_refuted_n: list[int] = []
    five_reg_timeout_n: list[int] = []

    for rec in recs:
        key = record_key(rec)
        require(key not in records_by_key, f"Duplicate record key in JSON: {key}")
        records_by_key[key] = rec

        suite = rec["suite"]
        truth = rec.get("truth")
        require(truth in {"SAT", "UNSAT"}, f"Invalid truth {truth!r} for {suite}")
        verdict = "UNSAT" if (claim_tseitin_unsat and suite == "tseitin_4reg_ilp") else rec.get("verdict")
        require(
            verdict in {truth, "TIMEOUT", "UNDECIDED"},
            f"Solver verdict {verdict!r} contradicts truth {truth!r} on {suite} ({rec.get('name', rec.get('n'))})",
        )
        suite_counts = tallies.setdefault(suite, {})
        suite_counts[verdict] = suite_counts.get(verdict, 0) + 1

        if suite == "4reg_sat":
            require(truth == "SAT", f"4reg_sat truth must be SAT, got {truth!r}")
            es = rand_k_regular(rec["n"], 4, rec["seed"])
            require(es is not None and len(es) == rec["m"], f"Graph regen failed for {rec}")
            wit = list(rec["witness"])
            if bad_witness and rec["n"] == 14:
                u0, v0 = es[0]
                wit[u0] = wit[v0]
            require(
                len(wit) == rec["n"] and all(type(c) is int and c in (0, 1, 2) for c in wit),
                f"Invalid 4reg_sat witness domain/length for n={rec['n']}",
            )
            require(all(wit[u] != wit[v] for u, v in es), f"Invalid 3-colouring witness for n={rec['n']}")
            sat_checked += 1
        elif suite == "fphp_3col":
            n_g, es = build_fphp_3col(rec["pigeons"], rec["holes"])
            require(n_g == rec["n"] and len(es) == rec["m"], "FPHP regen mismatch")
            if rec["pigeons"] == 2:
                require(truth == "SAT", f"FPHP(2->2) truth must be SAT, got {truth!r}")
                wit = list(range(rec["n"])) if fphp_vertex_index_witness else list(rec["witness"])
                require(
                    len(wit) == rec["n"] and all(type(c) is int and c in (0, 1, 2) for c in wit),
                    "Invalid FPHP SAT witness domain/length",
                )
                require(all(wit[u] != wit[v] for u, v in es), "Invalid FPHP SAT witness")
                sat_checked += 1
            else:
                require(truth == "UNSAT", f"FPHP({rec['pigeons']}->{rec['holes']}) truth must be UNSAT, got {truth!r}")
                require(not dsatur_3col(n_g, es), f"FPHP({rec['pigeons']}->{rec['holes']}) unexpectedly SAT")
                unsat_checked += 1
                distinct_unsat_graphs.add((n_g, tuple(es)))
        elif suite == "4reg_k4free_unsat":
            require(truth == "UNSAT", f"4reg_k4free_unsat truth must be UNSAT, got {truth!r}")
            es = rand_k_regular(rec["n"], 4, rec["seed"])
            require(es is not None and len(es) == rec["m"] and not has_k4(rec["n"], es), f"4reg n={rec['n']} regen/K4 check failed")
            require(not dsatur_3col(rec["n"], es), f"4reg n={rec['n']} unexpectedly SAT")
            unsat_checked += 1
            distinct_unsat_graphs.add((rec["n"], tuple(es)))
        elif suite == "brinkmann_girth5":
            require(truth == "UNSAT", f"brinkmann_girth5 truth must be UNSAT, got {truth!r}")
            n_b, es = brinkmann_graph()
            require(n_b == rec["n"] == 21 and len(es) == rec["m"] == 42, "Brinkmann graph size mismatch")
            deg = [0] * n_b
            for u, v in es:
                deg[u] += 1
                deg[v] += 1
            require(all(d == 4 for d in deg), "Brinkmann graph is not 4-regular")
            require(not graph_has_cycle_le4(n_b, es), "Brinkmann graph girth < 5")
            require(not dsatur_3col(n_b, es), "Brinkmann graph unexpectedly SAT")
            unsat_checked += 1
            distinct_unsat_graphs.add((n_b, tuple(es)))
        elif suite == "5reg_k4free_unsat":
            require(truth == "UNSAT", f"5reg_k4free_unsat truth must be UNSAT, got {truth!r}")
            es = rand_k_regular(rec["n"], 5, rec["seed"])
            require(es is not None and len(es) == rec["m"] and not has_k4(rec["n"], es), f"5reg n={rec['n']} regen/K4 check failed")
            require(not dsatur_3col(rec["n"], es), f"5reg n={rec['n']} unexpectedly SAT")
            unsat_checked += 1
            distinct_unsat_graphs.add((rec["n"], tuple(es)))
            if verdict == "UNSAT":
                five_reg_refuted_n.append(rec["n"])
            elif verdict == "TIMEOUT":
                five_reg_timeout_n.append(rec["n"])
        elif suite == "5reg_k4free_unsat_extended_300s":
            require(truth == "UNSAT", f"5reg_k4free_unsat_extended_300s truth must be UNSAT, got {truth!r}")
            es = rand_k_regular(rec["n"], 5, rec["seed"])
            require(es is not None and len(es) == rec["m"] and not has_k4(rec["n"], es), f"5reg extended n={rec['n']} regen/K4 check failed")
            require(not dsatur_3col(rec["n"], es), f"5reg extended n={rec['n']} unexpectedly SAT")
            unsat_checked += 1
            distinct_unsat_graphs.add((rec["n"], tuple(es)))
        elif suite == "tseitin_4reg_ilp":
            require(truth == "UNSAT", "Tseitin truth must be UNSAT")
            require(rec["closure_refuted"] is False and rec["verify_closed"] is True, "Tseitin closure must stabilize")
            require(verdict == "UNDECIDED", f"Expected UNDECIDED for {rec['name']}, got {verdict}")
            tseitin_checked += 1

    expected_unsat_execs = 22 if wrong_unsat_count else 21
    require(
        sat_checked == 4 and tseitin_checked == 3 and unsat_checked == expected_unsat_execs and len(distinct_unsat_graphs) == 20,
        f"Unexpected executed record counts: sat={sat_checked}, tseitin={tseitin_checked}, unsat_dsatur={unsat_checked} (expected {expected_unsat_execs}), distinct_unsat={len(distinct_unsat_graphs)} (expected 20)",
    )
    expected_tallies = {
        "4reg_k4free_unsat": {"UNSAT": 7},
        "brinkmann_girth5": {"UNSAT": 1},
        "5reg_k4free_unsat": {"UNSAT": 6, "TIMEOUT": 4},
        "4reg_sat": {"SAT": 3},
        "fphp_3col": {"SAT": 1, "UNSAT": 1, "TIMEOUT": 1},
        "tseitin_4reg_ilp": {"UNDECIDED": 3},
        "5reg_k4free_unsat_extended_300s": {"UNSAT": 1},
    }
    require(tallies == expected_tallies, f"Per-suite verdict tallies mismatch: got {tallies!r}")
    require(five_reg_refuted_n == [12, 16, 20, 24, 28, 32], f"5reg refuted n mismatch: {five_reg_refuted_n}")
    require(five_reg_timeout_n == [36, 40, 44, 48], f"5reg TIMEOUT n mismatch: {five_reg_timeout_n}")
    return tallies, records_by_key


def parse_and_verify_demo_log(
    gc: Any,
    demo_log: str,
    records_by_key: dict[str, dict[str, Any]],
    *,
    check_strict_grammar: bool = True,
    check_timestamps: bool = True,
) -> None:
    """Parse EVERY non-blank line of uacd_demo_log.txt with strict grammar & per-instance JSON parity (B13-R7)."""
    if check_strict_grammar:
        require(
            not re.search(r"^\s*(?:error|warning)\s*:|\bsorryAx\b|\bsorry\b", demo_log, flags=re.IGNORECASE | re.MULTILINE),
            "uacd_demo_log.txt: forbidden error/warning/sorry diagnostic line detected",
        )

    expected_headers = {
        f"quartic_bridge_SAT.py sha256: {EXPECTED_QBS_SHA256}",
        f"quartic_bridge.py     sha256: {EXPECTED_QB_SHA256}",
    }
    expected_footer = "Saved uacd_demo_results.json (archived at data/uacd_demo_results.json)"
    seen_headers: list[str] = []
    seen_footer = 0

    section_map = {
        "=== Suite A1: Non-3-colourable 4-regular K4-free graphs ===": "4reg_k4free_unsat",
        "=== Suite A2: Non-3-colourable 5-regular K4-free graphs ===": "5reg_k4free_unsat",
        "=== Suite A3: 3-colourable 4-regular graphs (SAT) ===": "4reg_sat",
        "=== Suite B: FPHP-to-3COL gadget instances ===": "fphp_3col",
        "=== Suite C: Tseitin parity on 4-regular graphs (ILP mode: UNSAT -> UNDECIDED) ===": "tseitin_4reg_ilp",
    }
    cur_suite: str | None = None
    seen_keys: list[str] = []
    seen_ext_header = 0

    for lineno, raw in enumerate(demo_log.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        if line in expected_headers:
            seen_headers.append(line)
            continue
        if line == expected_footer:
            seen_footer += 1
            continue
        if line in section_map:
            cur_suite = section_map[line]
            continue
        if line.startswith("=== Extended 300s-Capped Run "):
            m_ext = re.fullmatch(
                r"=== Extended 300s-Capped Run \(recorded utc=([^,]+), timeout_cap=300s; reproducible via run_uacd_suite\.py --extended-n36, flag added after 22:38:51Z; requires PVSNP_EXPERIMENTS_DIR and prints 28th record to stdout without regenerating data/uacd_demo_results\.json\) ===",
                line,
            )
            require(m_ext is not None, f"uacd_demo_log.txt:{lineno}: malformed Extended 300s header")
            if check_timestamps:
                _check_iso_utc(m_ext.group(1), EXPECTED_EXTENDED_UTC, f"uacd_demo_log.txt:{lineno}")
            cur_suite = "5reg_k4free_unsat_extended_300s"
            seen_ext_header += 1
            continue

        if cur_suite is None or "uacd=" not in line:
            if check_strict_grammar:
                raise VerificationError(f"uacd_demo_log.txt:{lineno}: unexpected unrecognized line {line!r}")
            continue

        if cur_suite in ("4reg_k4free_unsat", "5reg_k4free_unsat", "5reg_k4free_unsat_extended_300s"):
            mb = re.fullmatch(
                r"Brinkmann\s+n=(\d+)\s+m=(\d+)\s+truth=(UNSAT|SAT)\s+dsatur=([0-9.]+)s\s*\|\s*"
                r"uacd=(UNSAT|SAT|TIMEOUT|UNDECIDED)\s+wall=([0-9.]+)s\s+mult=(\d+|None)",
                line,
            )
            if mb and cur_suite == "4reg_k4free_unsat":
                n_v, m_v = int(mb.group(1)), int(mb.group(2))
                key = f"brinkmann_girth5:{n_v}"
                parsed: dict[str, Any] = {
                    "n": n_v, "m": m_v, "truth": mb.group(3), "dsatur_s": float(mb.group(4)),
                    "verdict": mb.group(5), "cli_wall_s": float(mb.group(6)),
                    "mult": None if mb.group(7) == "None" else int(mb.group(7)),
                }
            else:
                mg = re.fullmatch(
                    r"n=\s*(\d+)\s+m=\s*(\d+)\s+seed=(\d+)\s+truth=(UNSAT|SAT)\s+dsatur=([0-9.]+)s\s*\|\s*"
                    r"uacd=(UNSAT|SAT|TIMEOUT|UNDECIDED)\s+wall=([0-9.]+)s\s+mult=(\d+|None)",
                    line,
                )
                require(mg is not None, f"Malformed log line in {cur_suite}: {line!r}")
                n_v, m_v, seed_v = int(mg.group(1)), int(mg.group(2)), int(mg.group(3))
                key = f"{cur_suite}:{n_v}:{seed_v}"
                parsed = {
                    "n": n_v, "m": m_v, "seed": seed_v, "truth": mg.group(4),
                    "dsatur_s": float(mg.group(5)), "verdict": mg.group(6),
                    "cli_wall_s": float(mg.group(7)),
                    "mult": None if mg.group(8) == "None" else int(mg.group(8)),
                }
        elif cur_suite == "4reg_sat":
            m3 = re.fullmatch(
                r"n=\s*(\d+)\s+m=\s*(\d+)\s+seed=(\d+)\s+truth=(UNSAT|SAT)\s+dsatur=([0-9.]+)s\s*\|\s*"
                r"uacd=(UNSAT|SAT|TIMEOUT|UNDECIDED)\s+wall=([0-9.]+)s\s+probes=(\d+)",
                line,
            )
            require(m3 is not None, f"Malformed 4reg_sat log line: {line!r}")
            n_v, m_v, seed_v = int(m3.group(1)), int(m3.group(2)), int(m3.group(3))
            key = f"4reg_sat:{n_v}:{seed_v}"
            parsed = {
                "n": n_v, "m": m_v, "seed": seed_v, "truth": m3.group(4),
                "dsatur_s": float(m3.group(5)), "verdict": m3.group(6),
                "cli_wall_s": float(m3.group(7)), "probes": int(m3.group(8)),
            }
        elif cur_suite == "fphp_3col":
            mf = re.fullmatch(
                r"FPHP\((\d+)->(\d+)\)\s+n=\s*(\d+)\s+m=\s*(\d+)\s+truth=(UNSAT|SAT)\s+dsatur=([0-9.]+)s\s*\|\s*"
                r"uacd=(UNSAT|SAT|TIMEOUT|UNDECIDED)\s+wall=([0-9.]+)s",
                line,
            )
            require(mf is not None, f"Malformed fphp_3col log line: {line!r}")
            p_v, h_v, n_v, m_v = int(mf.group(1)), int(mf.group(2)), int(mf.group(3)), int(mf.group(4))
            key = f"fphp_3col:{p_v}:{h_v}:{n_v}"
            parsed = {
                "pigeons": p_v, "holes": h_v, "n": n_v, "m": m_v,
                "truth": mf.group(5), "dsatur_s": float(mf.group(6)),
                "verdict": mf.group(7), "cli_wall_s": float(mf.group(8)),
            }
        elif cur_suite == "tseitin_4reg_ilp":
            mt = re.fullmatch(
                r"(\S+)\s+nv=\s*(\d+)\s+vars=\s*(\d+)\s+truth=(UNSAT|SAT)\s+"
                r"closed_rank=(\d+)/(\d+)\s+verify_closed=(True|False)\s*\|\s*"
                r"uacd=(UNSAT|SAT|TIMEOUT|UNDECIDED)\s+wall=([0-9.]+)s",
                line,
            )
            require(mt is not None, f"Malformed tseitin_4reg_ilp log line: {line!r}")
            name_v = mt.group(1)
            key = f"tseitin_4reg_ilp:{name_v}"
            parsed = {
                "nv": int(mt.group(2)), "n_vars": int(mt.group(3)),
                "truth": mt.group(4), "closure_rank": int(mt.group(5)),
                "closure_cols": int(mt.group(6)),
                "verify_closed": (mt.group(7) == "True"),
                "verdict": mt.group(8), "cli_wall_s": float(mt.group(9)),
            }
        else:
            raise VerificationError(f"Unhandled suite in log parser: {cur_suite}")

        seen_keys.append(key)
        require(key in records_by_key, f"Log line key {key!r} absent from JSON records")
        rec = records_by_key[key]
        for fld in ("n", "m", "seed", "pigeons", "holes", "nv", "n_vars", "truth", "verdict", "probes", "closure_rank", "closure_cols", "verify_closed"):
            if fld in parsed:
                require(rec.get(fld) == parsed[fld], f"Log/JSON {key} mismatch on {fld}: log={parsed[fld]!r} != json={rec.get(fld)!r}")
        if "mult" in parsed:
            require(rec.get("multiplications") == parsed["mult"], f"Log/JSON {key} mult mismatch: log={parsed['mult']!r} != json={rec.get('multiplications')!r}")
        if "dsatur_s" in parsed:
            require(abs(float(rec["dsatur_s"]) - parsed["dsatur_s"]) <= 0.00015, f"Log/JSON {key} dsatur_s mismatch")
        require(abs(float(rec["cli_wall_s"]) - parsed["cli_wall_s"]) <= 0.0015, f"Log/JSON {key} cli_wall_s mismatch")

    require(len(seen_headers) == 2 and set(seen_headers) == expected_headers, "uacd_demo_log.txt: missing or duplicate SHA-256 headers")
    require(seen_footer == 1, f"uacd_demo_log.txt: expected singleton footer, got {seen_footer}")
    require(seen_ext_header == 1, f"uacd_demo_log.txt: expected singleton Extended 300s header, got {seen_ext_header}")
    set_errs = gc.check_receipt_set(seen_keys, list(records_by_key.keys()), label="uacd_demo_log_records")
    require(not set_errs, f"Demo log record set parity error: {set_errs}")


def verify_pdf_structure(
    pdf_bytes: bytes,
    expected_pages: int = EXPECTED_PDF_PAGES,
    *,
    check_structure: bool = True,
) -> None:
    """Pure-stdlib PDF structural and exact page count check (handles PDF 1.5 FlateDecode object streams)."""
    if not check_structure:
        return
    require(len(pdf_bytes) > 1024, f"PDF too small ({len(pdf_bytes)} bytes)")
    require(pdf_bytes.startswith(b"%PDF-"), "PDF missing %PDF- header")
    require(pdf_bytes.rstrip().endswith(b"%%EOF"), "PDF missing %%EOF trailer")
    require(b"startxref" in pdf_bytes, "PDF missing startxref marker")

    chunks = [pdf_bytes]
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", pdf_bytes, re.DOTALL):
        try:
            chunks.append(zlib.decompress(m.group(1)))
        except zlib.error:
            continue
    combined = b"\n".join(chunks)

    pages_counts = [int(x) for x in re.findall(rb"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", combined)]
    require(
        bool(pages_counts) and max(pages_counts) == expected_pages,
        f"PDF /Pages /Count mismatch: found {pages_counts}, expected {expected_pages}",
    )
    leaf_pages = len(re.findall(rb"/Type\s*/Page(?![A-Za-z])", combined))
    require(
        leaf_pages == expected_pages,
        f"PDF /Type /Page count mismatch: found {leaf_pages}, expected {expected_pages}",
    )


def verify_pdf_extracted_text(
    gc: Any,
    pdf_bytes: bytes,
    *,
    check_text: bool = True,
) -> None:
    """Verify current version, qualified completeness wording, and absence of stale/ZERO_WRITE strings in PDF text (B13-R10.4 / PNP-R15-04)."""
    if not check_text:
        return
    raw_text = gc.extract_pdf_text(pdf_bytes)
    norm = re.sub(r"\s+", " ", raw_text)
    require(len(norm) > 1000, f"PDF extracted text unexpectedly short ({len(norm)} chars)")
    for required_tok in (
        BUNDLE_ID,
        BUNDLE_VERSION,
        "Historical Lean 4.31.0 Kernel Acceptance",
        "Archived computational counterexamples",
        "B13-R13",
        "B13-R12",
        "B13-R11",
        "python3 -B -O -I -S verify.py",
        INCOMPATIBLE_ENV_MSG,
        "Startup hooks",
        "only excluded when -S is given",
        "trusted channel",
        "inspected solver implementation",
        "20 distinct graphs",
        "--extended-n36",
    ):
        require(required_tok in norm, f"PDF extracted text missing required current token {required_tok!r}")
    norm_lower = norm.lower()
    for forbidden_tok in (
        "r2.6",
        "r2.7",
        "r2.8",
        "r2.9",
        "r3.0",
        "r3.1",
        "1.0.7",
        "1.0.8",
        "1.0.9",
        "1.0.10",
        "1.0.11",
        "1.0.12",
        "equally protected",
        "also protected",
        "zero_write",
        "zero write",
        "zero disk",
        "refutes completeness of degree-4",
        "refuting completeness of degree-4",
        "run_uacd_suite.py",
    ):
        require(forbidden_tok not in norm_lower, f"PDF extracted text contains forbidden stale/unqualified token {forbidden_tok!r}")


def verify_citation_cff_singletons(cff_text: str) -> None:
    """Reject duplicate top-level keys and pin cff-version & version in CITATION.cff."""
    top_counts: dict[str, list[str]] = {}
    for raw in cff_text.splitlines():
        if not raw or raw[0].isspace() or raw.startswith("#"):
            continue
        m = re.match(r"^([A-Za-z0-9_-]+):\s*(.*)$", raw)
        if m:
            top_counts.setdefault(m.group(1), []).append(m.group(2).strip())
    for k, vals in top_counts.items():
        require(len(vals) == 1, f"CITATION.cff: duplicate top-level key {k!r} ({vals})")
    require(top_counts.get("cff-version") == ["1.2.0"], f"CITATION.cff: cff-version mismatch ({top_counts.get('cff-version')})")
    require(top_counts.get("version") == [f'"{BUNDLE_VERSION}"'], f"CITATION.cff: version mismatch ({top_counts.get('version')})")
    require("date-released" not in top_counts, "CITATION.cff: date-released forbidden while release_state is DRAFT")


def verify_lean_logs_and_docs(
    gc: Any,
    gr: Any,
    bad_axioms: bool = False,
    records_by_key: dict[str, dict[str, Any]] | None = None,
    flip_tseitin_row: bool = False,
    tamper_demo_log_mult: bool = False,
    contradictory_lean_census: bool = False,
) -> None:
    manifest = gr.load_strict_json(ROOT / "claims.json", label="claims.json")
    validate_claims_schema_and_pins(gr, manifest)
    expected_60 = manifest["receipts"]["lean_audited_decls_60"]["expected_ids"]

    log = (ROOT / "logs" / "lean_audit_log.txt").read_text(encoding="utf-8")
    decls_print = (ROOT / "logs" / "lean_decls_print.txt").read_text(encoding="utf-8")
    rep = (ROOT / "REPORT.md").read_text(encoding="utf-8")
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    tex = (ROOT / "paper" / "gcy-pvsnp-uacd-audit-v1.tex").read_text(encoding="utf-8")
    notice = (ROOT / "NOTICE.md").read_text(encoding="utf-8")
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    review_al = (ROOT / "REVIEW-ALLOWLIST.md").read_text(encoding="utf-8")
    findings_closure = (ROOT / "FINDINGS-CLOSURE.md").read_text(encoding="utf-8")
    demo_log = (ROOT / "logs" / "uacd_demo_log.txt").read_text(encoding="utf-8")
    data = gr.load_strict_json(ROOT / "data" / "uacd_demo_results.json", label="data/uacd_demo_results.json")

    if bad_axioms:
        log_mut = log.replace("Declarations with non-standard axioms: 0", "Declarations with non-standard axioms: 1", 1)
        require_setup(log_mut != log, "Fault setup failed: could not mutate non-standard axioms count")
        log = log_mut
    if contradictory_lean_census:
        log = log.rstrip() + "\nDeclarations with non-standard axioms: 1 (1 nonstandard axiom, sorryAx = 1)\n"
        rep_mut = rep.replace(
            "`0` non-standard axioms (only subsets of `[propext, Classical.choice, Quot.sound]`).",
            "`0` non-standard axioms (only subsets of `[propext, Classical.choice, Quot.sound]`). Contradictory injection: 1 nonstandard axiom (`sorryAx = 1`).",
            1,
        )
        require_setup(rep_mut != rep, "Fault setup failed: could not inject contradictory Lean census")
        rep = rep_mut
    if flip_tseitin_row:
        rep_mut = rep.replace(
            "| `Tseitin_K44` | 8 | 16 | `UNSAT` | `4,124 / 4,573` (`True`) | **`UNDECIDED`**",
            "| `Tseitin_K44` | 8 | 16 | `UNSAT` | `4,124 / 4,573` (`True`) | **`UNSAT`**",
            1,
        )
        require_setup(rep_mut != rep, "Fault setup failed: could not flip Tseitin_K44 row")
        rep = rep_mut
    if tamper_demo_log_mult:
        dl_mut = demo_log.replace("mult=1740", "mult=9999", 1)
        require_setup(dl_mut != demo_log, "Fault setup failed: could not tamper mult=1740")
        demo_log = dl_mut

    # 1. Strict line-by-line & contradiction-free Lean audit log verification
    require("=== lake env lean GcyAuditCheck.lean ===" in log and "=== lake env lean GcyAuditFullScan.lean ===" in log, "Missing Lean log section headers")
    seen_axiom_decls: list[str] = []
    for raw_ln in log.splitlines():
        s = raw_ln.strip()
        m_ax = re.fullmatch(r"'(.+?)'\s+depends on axioms:\s*\[([^\]]*)\]", s)
        if m_ax:
            dname = m_ax.group(1)
            axs = [a.strip() for a in m_ax.group(2).split(",") if a.strip()]
            require(all(a in {"propext", "Classical.choice", "Quot.sound"} for a in axs), f"Disallowed axiom in {dname}: {axs}")
            seen_axiom_decls.append(dname)
            continue
        if s.startswith("'") and "does not depend on any axioms" in s:
            m_no = re.fullmatch(r"'(.+?)'\s+does not depend on any axioms\.?", s)
            require(m_no is not None, f"Malformed no-axiom line: {s!r}")
            seen_axiom_decls.append(m_no.group(1))
            continue
        if s.startswith("Checked declarations:"):
            require(s == "Checked declarations: 2757", f"Unexpected Checked declarations line: {s!r}")
        elif s.startswith("Unsafe declarations:"):
            require(s == "Unsafe declarations: 0 []", f"Unexpected Unsafe declarations line: {s!r}")
        elif s.startswith("Declarations with non-standard axioms:"):
            require(s == "Declarations with non-standard axioms: 0", f"Contradictory/nonzero non-standard axioms line: {s!r}")
        elif s in ("=== lake env lean GcyAuditCheck.lean ===", "=== lake env lean GcyAuditFullScan.lean ===", ""):
            continue
        else:
            raise VerificationError(f"Unexpected or contradictory line in lean_audit_log.txt: {s!r}")

    require(log.count("Checked declarations: 2757") == 1, "Missing or duplicated Checked declarations: 2757")
    require(log.count("Unsafe declarations: 0 []") == 1, "Missing or duplicated Unsafe declarations: 0 []")
    require(log.count("Declarations with non-standard axioms: 0") == 1, "Missing or duplicated Declarations with non-standard axioms: 0")
    require(
        not re.search(r"\b(?:sorryAx|sorry|nonstandard|ofReduceBool|trustCompiler)\b|^\s*(?:error|warning)\s*:", log, flags=re.IGNORECASE | re.MULTILINE),
        "Forbidden sorry/nonstandard/diagnostic token in lean_audit_log.txt",
    )
    ax_errs = gc.check_receipt_set(seen_axiom_decls, expected_60, label="lean_audited_decls_60")
    require(not ax_errs, f"Lean audit log declaration set error: {ax_errs}")

    # 2. Verify hash-pinned #print output of central upstream Lean declarations
    require(decls_print.startswith("# Command: lake env lean --stdin"), "logs/lean_decls_print.txt missing exact command header")
    require(
        not re.search(r"\berror\(|\bsorry\b|\bsorryAx\b|^\s*(?:error|warning)\s*:", decls_print, flags=re.IGNORECASE | re.MULTILINE),
        "Error/warning or sorry in logs/lean_decls_print.txt",
    )
    require(
        hashlib.sha256(decls_print.encode("utf-8")).hexdigest() == PINNED_FILE_SHA256["logs/lean_decls_print.txt"],
        "logs/lean_decls_print.txt canonical transcript digest mismatch",
    )
    printed_decls = re.findall(r"^(?:def|theorem|inductive)\s+(\S+)\s*:", decls_print, re.MULTILINE)
    expected_print_decls = manifest["receipts"]["lean_decls_print"]["expected_ids"]
    pr_errs = gc.check_receipt_set(printed_decls, expected_print_decls, label="lean_decls_print")
    require(not pr_errs, f"logs/lean_decls_print.txt declaration set error: {pr_errs}")
    for key_sig in (
        "theorem Closure4.buildClosure_length_le : ∀ {es : PCTight.Edges} {d : Nat} (hd : 2 ≤ d) (n : Nat),",
        "theorem Closure4.buildClosure_cost_le : ∀ (n : Nat),",
        "theorem PCHajosBudget.builtM1_refuted : ∀ {es : PCTight.Edges},",
        "theorem PCHajosThm.refuted_some_degree : ∀ (G : Integrator.Graph),",
    ):
        require(key_sig in decls_print, f"Missing expected theorem signature in lean_decls_print.txt: {key_sig}")

    # 3. Contradiction-free Lean census checks across REPORT.md, README.md, .tex, FINDINGS-CLOSURE.md
    for dname, dtxt in (
        ("REPORT.md", rep),
        ("README.md", readme),
        ("paper/gcy-pvsnp-uacd-audit-v1.tex", tex),
        ("FINDINGS-CLOSURE.md", findings_closure),
    ):
        require(
            not re.search(r"(?:[1-9]\d*\s+non-?standard\s+axiom|sorryAx\s*=\s*[1-9]|Contradictory\s+injection)", dtxt, re.I),
            f"Contradictory Lean census / sorryAx claim in {dname}",
        )

    # 4. CITATION.cff singletons + PDF structure, exact page count, and extracted-text check
    verify_citation_cff_singletons(cff)
    pdf_bytes = (ROOT / "paper" / "gcy-pvsnp-uacd-audit-v1.pdf").read_bytes()
    verify_pdf_structure(pdf_bytes, expected_pages=EXPECTED_PDF_PAGES, check_structure=True)
    verify_pdf_extracted_text(gc, pdf_bytes, check_text=True)
    require("outside `verify.py`'s automated semantic verification boundary" in readme and "outside `verify.py`'s automated semantic verification boundary" in rep, "Missing PDF boundary disclosure")

    # 5. Row-by-row Tseitin table parity in REPORT.md and paper/*.tex
    require_setup(records_by_key is not None, "Internal error: missing records_by_key")
    sec4a_idx = rep.find("### A. Headline Counterexamples")
    sec4b_idx = rep.find("### B. Scaling & Gadget Runs")
    require(sec4a_idx != -1 and sec4b_idx != -1 and sec4a_idx < sec4b_idx, "Missing Section 4A/4B headings in REPORT.md")
    sec4a = rep[sec4a_idx:sec4b_idx]
    tbl_lines = [ln.strip() for ln in sec4a.splitlines() if ln.strip().startswith("|")]
    require(len(tbl_lines) == 5, f"Expected 5 lines (header+sep+3 rows) in Section 4A table, got {len(tbl_lines)}")
    tseitin_rows = tbl_lines[2:]
    seen_tseitin: list[str] = []
    for row_ln in tseitin_rows:
        cells = [c.strip() for c in row_ln.strip("|").split("|")]
        require(len(cells) == 8, f"Expected 8 columns in Section 4A table row: {row_ln!r}")
        m_inst = re.fullmatch(r"`([^`]+)`", cells[0])
        require(m_inst is not None, f"Invalid instance cell in Section 4A: {cells[0]!r}")
        inst = m_inst.group(1)
        seen_tseitin.append(inst)
        rec = records_by_key[f"tseitin_4reg_ilp:{inst}"]
        require(int(cells[1]) == rec["nv"] and int(cells[2]) == rec["n_vars"], f"Section 4A nv/vars mismatch for {inst}")
        require(cells[3] == f"`{rec['truth']}`", f"Section 4A truth mismatch for {inst}: {cells[3]!r}")
        m_ec = re.fullmatch(r"`([\d,]+)\s*/\s*([\d,]+)`\s*\(`(True|False)`\)", cells[4])
        require(m_ec is not None, f"Malformed EquationClosure cell for {inst}: {cells[4]!r}")
        require(
            int(m_ec.group(1).replace(",", "")) == rec["closure_rank"]
            and int(m_ec.group(2).replace(",", "")) == rec["closure_cols"]
            and (m_ec.group(3) == "True") == rec["verify_closed"],
            f"Section 4A EquationClosure mismatch for {inst}",
        )
        m_cli = re.fullmatch(r"\*\*`([A-Z]+)`\*\*\s*\(`(\d+)`\s*/\s*`(\d+)`\s*/\s*`([\d,]+)`\)", cells[5])
        require(m_cli is not None, f"Malformed CLI verdict cell for {inst}: {cells[5]!r}")
        require(
            m_cli.group(1) == rec["verdict"]
            and int(m_cli.group(2)) == rec["probes"]
            and int(m_cli.group(3)) == rec["closure_calls"]
            and int(m_cli.group(4).replace(",", "")) == rec["multiplications"],
            f"Section 4A CLI verdict/counts mismatch for {inst}: {cells[5]!r}",
        )
        require(cells[6] == f"`{rec['reason']}`", f"Section 4A reason mismatch for {inst}")
        require(cells[7] == f"`{rec['cli_wall_s']:.3f}s`", f"Section 4A wall time mismatch for {inst}")
    t_errs = gc.check_receipt_set(seen_tseitin, ["Tseitin_K44", "Tseitin_K55_minus_M", "Tseitin_Bip66_4reg"], label="REPORT_4A_rows")
    require(not t_errs, f"REPORT.md Section 4A Tseitin row set error: {t_errs}")

    tex_rows = re.findall(
        r"\\code\{(Tseitin_[^}]+)\}\s*&\s*(\d+)\s*&\s*(\d+)\s*&\s*\$([\d,{}]+)\s*/\s*([\d,{}]+)\$\s*\(\\code\{(True|False)\}\)\s*&\s*\\code\{([A-Z]+)\}\s*\(\$(\d+)\$\s*/\s*\$([\d,{}]+)\$\)\s*&\s*\$([0-9.]+)\\,\\mathrm\{s\}\$",
        tex.replace(r"\_", "_"),
    )
    require(len(tex_rows) == 3, f"Expected 3 Tseitin rows in .tex table, got {len(tex_rows)}")
    for inst, nv_s, vars_s, rk_s, cl_s, vc_s, verd_s, pr_s, mu_s, wall_s in tex_rows:
        rec = records_by_key[f"tseitin_4reg_ilp:{inst}"]
        require(int(nv_s) == rec["nv"] and int(vars_s) == rec["n_vars"], f".tex nv/vars mismatch for {inst}")
        require(int(rk_s.replace("{", "").replace("}", "").replace(",", "")) == rec["closure_rank"], f".tex rank mismatch for {inst}")
        require(int(cl_s.replace("{", "").replace("}", "").replace(",", "")) == rec["closure_cols"], f".tex cols mismatch for {inst}")
        require((vc_s == "True") == rec["verify_closed"] and verd_s == rec["verdict"], f".tex verdict mismatch for {inst}")
        require(int(pr_s) == rec["probes"] and int(mu_s.replace("{", "").replace("}", "").replace(",", "")) == rec["multiplications"], f".tex probes/mults mismatch for {inst}")
        require(wall_s == f"{rec['cli_wall_s']:.3f}", f".tex wall mismatch for {inst}")

    # 6. Exposition anchors, FINDINGS-CLOSURE.md check, strict demo log parity, hygiene, and gcy_claims.verify_claims
    require("Evidence Separation (Independently Re-established vs. Archived Solver Outcomes)" in rep, "Missing evidence separation in REPORT.md")
    require(r"\binom{n+4}{4}" in rep and "spot-check" in rep.lower(), "Missing M_4(n) bound / spot-check wording in REPORT.md")
    require("Theorem 4.1" in rep and "Theorems 1.1" in rep and "Theorem 3.3" in rep and "(x_{v,1} + 2 x_{v,2})^3" in rep, "Missing theorem numbers or degree-3 derivation in REPORT.md")
    for fid in (f"PNP-{i:02d}" for i in range(1, 8)):
        require(fid in findings_closure, f"FINDINGS-CLOSURE.md missing prior-round {fid}")
    for fid in (f"PNP-R12-{i:02d}" for i in range(1, 11)):
        require(fid in findings_closure, f"FINDINGS-CLOSURE.md missing {fid}")
    for fid in (f"PNP-R14-{i:02d}" for i in range(1, 7)):
        require(fid in findings_closure, f"FINDINGS-CLOSURE.md missing {fid}")
    for fid in (f"PNP-R15-{i:02d}" for i in range(1, 7)):
        require(fid in findings_closure, f"FINDINGS-CLOSURE.md missing {fid}")
    for fid in (f"PNP-R16-{i:02d}" for i in range(1, 4)):
        require(fid in findings_closure, f"FINDINGS-CLOSURE.md missing {fid}")
    for fid in (f"PNP-R17-{i:02d}" for i in range(1, 4)):
        require(fid in findings_closure, f"FINDINGS-CLOSURE.md missing {fid}")
    require("PNP-R17-B12-5" in findings_closure and "FIXED (documentation)" in findings_closure, "FINDINGS-CLOSURE.md missing PNP-R17-B12-5 FIXED (documentation) closure")
    require("PNP-R18-01" in findings_closure and "B13-R13" in findings_closure, "FINDINGS-CLOSURE.md missing PNP-R18-01 / B13-R13 closure")
    require("B13-R10" in findings_closure and "B13-R11" in findings_closure and "B13-R12" in findings_closure and "B13-R12-5" in findings_closure and "B13-R13" in findings_closure, "FINDINGS-CLOSURE.md missing B13-R10..B13-R13 record")
    require("## 3. Historical Lean 4.31.0 Kernel Acceptance Record (`COMPUTED` / `REVIEWED`)" in rep, "REPORT.md §3 heading missing immediate historical kernel acceptance framing (PNP-R18-01)")
    require("**Threat model (`B13-R12` / `B13-R13`):**" in readme, "README.md missing B13-R12/B13-R13 threat-model paragraph (R12-2 / R13)")
    require(INCOMPATIBLE_ENV_MSG in readme and INCOMPATIBLE_ENV_MSG in rep, "README.md/REPORT.md missing exact B13-R13 INCOMPATIBLE_ENVIRONMENT retry message")
    require("only excluded when `-S` is given" in readme and "only excluded when `-S` is given" in rep, "README.md/REPORT.md missing B13-R13 -S startup-hook boundary")
    require("trusted channel" in readme and "cannot authenticate itself" in readme and "trusted channel" in rep and "cannot authenticate itself" in rep, "README.md/REPORT.md missing B13-R13 trusted-channel digest requirement")
    require(
        "Archived computational counterexamples to the inspected degree-4 solver's decision claim, together with a separately scoped syntactic Polynomial Calculus analysis." in rep
        and "Archived computational counterexamples to the inspected degree-4 solver's decision claim, together with a separately scoped syntactic Polynomial Calculus analysis." in readme,
        "Missing PNP-R16-01 qualified opening framing in REPORT.md/README.md",
    )
    require(
        PASS_RECEIPT in readme and PASS_RECEIPT in rep,
        f"Missing exact terminal receipt line {PASS_RECEIPT!r} in README.md/REPORT.md (B13-R11.5)",
    )
    require(
        "authenticate the release archive's SHA-256 digest externally" in rep,
        "Missing PNP-R16-02 external archive SHA-256 authentication reminder in REPORT.md §5",
    )
    require("historically labelled `ZERO_WRITE=1`" in findings_closure, "FINDINGS-CLOSURE.md missing historical ZERO_WRITE qualification (PNP-R15-06)")
    require("DEFERRED: post-MJOLNIR research queue" in findings_closure, "FINDINGS-CLOSURE.md missing PNP-R12-10 deferral record")

    parse_and_verify_demo_log(gc, demo_log, records_by_key, check_strict_grammar=True, check_timestamps=True)

    texts_by_file = {
        "README.md": readme,
        "REPORT.md": rep,
        "NOTICE.md": notice,
        "CITATION.cff": cff,
        "REVIEW-ALLOWLIST.md": review_al,
        "FINDINGS-CLOSURE.md": findings_closure,
        "paper/gcy-pvsnp-uacd-audit-v1.tex": tex,
        "logs/lean_audit_log.txt": log,
        "logs/lean_decls_print.txt": decls_print,
        "logs/uacd_demo_log.txt": demo_log,
    }
    hyg = gc.check_hygiene({
        "README.md": readme,
        "REPORT.md": rep,
        "NOTICE.md": notice,
        "CITATION.cff": cff,
        "REVIEW-ALLOWLIST.md": review_al,
        "FINDINGS-CLOSURE.md": findings_closure,
        "paper/gcy-pvsnp-uacd-audit-v1.tex": tex,
    })
    require(not hyg, f"Hygiene check failed: {hyg}")

    actual_receipts = {
        "lean_audited_decls_60": seen_axiom_decls,
        "demo_records_28": list(records_by_key.keys()),
        "lean_decls_print": printed_decls,
    }
    claim_rep = gc.verify_claims(
        manifest,
        texts_by_file,
        data_by_file={"data/uacd_demo_results.json": data},
        actual_receipts=actual_receipts,
        bundle_root=ROOT,
    )
    require(claim_rep.ok, "gcy_claims verification failed: " + "; ".join(claim_rep.errors))


# PNP-R12-03: Every planted fault requires a fault-specific diagnostic pattern.
FAULT_SPECS: dict[str, str] = {
    "fault_1_bad_gf3_map": r"GF\(3\) equivalence mismatch",
    "fault_2_tseitin_even_charge": r"mod-2 parity charge sum is even",
    "fault_3_bad_sat_witness": r"Invalid 3-colouring witness for n=14",
    "fault_4_unsat_claim_on_tseitin": r"Expected UNDECIDED for Tseitin_",
    "fault_5_bad_axiom_count": r"Contradictory/nonzero non-standard axioms line",
    "fault_6_bad_sha256": r"quartic_bridge_SAT\.py SHA-256 mismatch",
    "fault_7_unsat_to_sat_flip": r"Solver verdict 'SAT' contradicts truth 'UNSAT'",
    "fault_8_timeout_to_unsat_flip": r"Per-suite verdict tallies mismatch",
    "fault_9_fphp_vertex_index_witness": r"Invalid FPHP SAT witness domain/length",
    "fault_10_tseitin_row_flip": r"Section 4A CLI verdict/counts mismatch for Tseitin_K44",
    "fault_11_demo_log_mult_tamper": r"Log/JSON 4reg_k4free_unsat:10:60003 mult mismatch",
    "fault_12_contradictory_lean_census": r"Contradictory/nonzero non-standard axioms line",
    "fault_13_unsat_counter_mismatch": r"Unexpected executed record counts: .*unsat_dsatur=21 \(expected 22\)",
    "fault_14_scope_claims_to_refute": r"unbound scope token 'claims to refute'",
    "fault_15_generated_block_tamper": r"generated block 'citation_abs' byte mismatch",
    "fault_16_bad_deg2_ideal_poly": r"Symbolic GF\(3\)/<B,M> edge derivation mismatch",
    "fault_17_regex_allowlist_bypass": r"is_regex|regex",
    "fault_18_appended_prose_escape": r"approved_text_digests mismatch|overclaim|proves",
    "fault_19_draft_citation_date_released": r"date-released",
    "fault_20_pycache_rejected": r"forbidden bytecode/pycache file\(s\)",
    "fault_21_tseitin_k44_all_zero_sat": r"Tseitin_K44 unexpectedly satisfiable \(witness assign=0\)",
    "fault_22_dir_symlink_rejected": r"bundle_tree: forbidden symlinked directory 'ext_link_dir'",
}

FAULTS = list(FAULT_SPECS.keys())


def _load_clean_claim_inputs(gr: Any, recs_by_key: dict[str, dict[str, Any]]) -> tuple[dict[str, Any], dict[str, Any], dict[str, str], dict[str, list[str]]]:
    manifest = gr.load_strict_json(ROOT / "claims.json", label="claims.json")
    data = gr.load_strict_json(ROOT / "data" / "uacd_demo_results.json", label="data/uacd_demo_results.json")
    texts_by_file = {
        "README.md": (ROOT / "README.md").read_text(encoding="utf-8"),
        "REPORT.md": (ROOT / "REPORT.md").read_text(encoding="utf-8"),
        "NOTICE.md": (ROOT / "NOTICE.md").read_text(encoding="utf-8"),
        "CITATION.cff": (ROOT / "CITATION.cff").read_text(encoding="utf-8"),
        "REVIEW-ALLOWLIST.md": (ROOT / "REVIEW-ALLOWLIST.md").read_text(encoding="utf-8"),
        "FINDINGS-CLOSURE.md": (ROOT / "FINDINGS-CLOSURE.md").read_text(encoding="utf-8"),
        "paper/gcy-pvsnp-uacd-audit-v1.tex": (ROOT / "paper" / "gcy-pvsnp-uacd-audit-v1.tex").read_text(encoding="utf-8"),
        "logs/lean_audit_log.txt": (ROOT / "logs" / "lean_audit_log.txt").read_text(encoding="utf-8"),
        "logs/lean_decls_print.txt": (ROOT / "logs" / "lean_decls_print.txt").read_text(encoding="utf-8"),
        "logs/uacd_demo_log.txt": (ROOT / "logs" / "uacd_demo_log.txt").read_text(encoding="utf-8"),
    }
    actual_receipts = {
        "lean_audited_decls_60": manifest["receipts"]["lean_audited_decls_60"]["expected_ids"],
        "demo_records_28": list(recs_by_key.keys()),
        "lean_decls_print": manifest["receipts"]["lean_decls_print"]["expected_ids"],
    }
    return manifest, data, texts_by_file, actual_receipts


def run_fault(name: str, gc: Any, gr: Any, recs_by_key: dict[str, dict[str, Any]]) -> None:
    require_setup(name in FAULT_SPECS, f"Unknown fault {name!r}")
    if name == "fault_1_bad_gf3_map":
        verify_gf3_equivalence(bad_coeff=True)
    elif name == "fault_2_tseitin_even_charge":
        verify_tseitin_instances(even_charge=True)
    elif name == "fault_3_bad_sat_witness":
        verify_solver_records_and_bounds(gr, bad_witness=True)
    elif name == "fault_4_unsat_claim_on_tseitin":
        verify_solver_records_and_bounds(gr, claim_tseitin_unsat=True)
    elif name == "fault_5_bad_axiom_count":
        verify_lean_logs_and_docs(gc, gr, bad_axioms=True, records_by_key=recs_by_key)
    elif name == "fault_6_bad_sha256":
        verify_solver_records_and_bounds(gr, bad_sha=True)
    elif name == "fault_7_unsat_to_sat_flip":
        verify_solver_records_and_bounds(gr, flip_unsat_to_sat=True)
    elif name == "fault_8_timeout_to_unsat_flip":
        verify_solver_records_and_bounds(gr, flip_timeout_to_unsat=True)
    elif name == "fault_9_fphp_vertex_index_witness":
        verify_solver_records_and_bounds(gr, fphp_vertex_index_witness=True)
    elif name == "fault_10_tseitin_row_flip":
        verify_lean_logs_and_docs(gc, gr, records_by_key=recs_by_key, flip_tseitin_row=True)
    elif name == "fault_11_demo_log_mult_tamper":
        verify_lean_logs_and_docs(gc, gr, records_by_key=recs_by_key, tamper_demo_log_mult=True)
    elif name == "fault_12_contradictory_lean_census":
        verify_lean_logs_and_docs(gc, gr, records_by_key=recs_by_key, contradictory_lean_census=True)
    elif name == "fault_13_unsat_counter_mismatch":
        verify_solver_records_and_bounds(gr, wrong_unsat_count=True)
    elif name == "fault_16_bad_deg2_ideal_poly":
        verify_gf3_equivalence(bad_deg2_ideal=True)
    elif name == "fault_20_pycache_rejected":
        # PNP-R12-04: otherwise-valid matching-manifest fixture (listed == actual == expected)
        pyc_rel = "scripts/__pycache__/gcy_claims.cpython-312.pyc"
        fixture_files = set(EXPECTED_SEALED_FILES) | {pyc_rel}
        check_manifest_inventory(gr, fixture_files, fixture_files, fixture_files, check_pycache=True)
    elif name == "fault_21_tseitin_k44_all_zero_sat":
        # PNP-R12-05: skip odd-charge precondition and exercise exhaustive loop on all-zero charges
        verify_tseitin_k44_exhaustive([0] * 8, check_exhaustive=True)
    elif name == "fault_22_dir_symlink_rejected":
        # Tools v3 symlink gate: isolated in-memory fixture with a symlinked directory pointing outside
        _run_dir_symlink_fixture(check_symlinks_and_specials=True)
    elif name in (
        "fault_14_scope_claims_to_refute",
        "fault_15_generated_block_tamper",
        "fault_17_regex_allowlist_bypass",
        "fault_18_appended_prose_escape",
        "fault_19_draft_citation_date_released",
    ):
        manifest, data, texts_by_file, actual_receipts = _load_clean_claim_inputs(gr, recs_by_key)
        if name == "fault_14_scope_claims_to_refute":
            old_tok = "**Scope:** This deposit does not claim to establish or refute"
            new_tok = "**Scope:** This deposit claims to refute"
            require_setup(old_tok in texts_by_file["README.md"], "Fault setup failed: missing scope phrase")
            texts_by_file["README.md"] = texts_by_file["README.md"].replace(old_tok, new_tok, 1)
        elif name == "fault_15_generated_block_tamper":
            old_tok = "65,536"
            require_setup(old_tok in texts_by_file["CITATION.cff"], "Fault setup failed: missing CITATION.cff generated token")
            texts_by_file["CITATION.cff"] = texts_by_file["CITATION.cff"].replace(old_tok, "65,534", 1)
        elif name == "fault_17_regex_allowlist_bypass":
            manifest = copy.deepcopy(manifest)
            manifest["non_claim_allowlist"].append({
                "file": "README.md",
                "match": r"audit.*findings.*",
                "is_regex": True,
                "reason": "Tampered regex allowlist entry",
                "occurrences": 1,
            })
        elif name == "fault_18_appended_prose_escape":
            texts_by_file["README.md"] += "\nThis appended free-prose line proves P = NP without checks.\n"
        elif name == "fault_19_draft_citation_date_released":
            ver_line = f'version: "{BUNDLE_VERSION}"\n'
            require_setup(ver_line in texts_by_file["CITATION.cff"], "Fault setup failed: missing CITATION.cff version line")
            texts_by_file["CITATION.cff"] = texts_by_file["CITATION.cff"].replace(
                ver_line,
                ver_line + 'date-released: "2026-12-07"\n',
                1,
            )
        rep = gc.verify_claims(
            manifest,
            texts_by_file,
            data_by_file={"data/uacd_demo_results.json": data},
            actual_receipts=actual_receipts,
            bundle_root=ROOT,
        )
        require(rep.ok, "; ".join(rep.errors))


def _run_dir_symlink_fixture(*, check_symlinks_and_specials: bool = True) -> list[str]:
    """Isolated zero-write tree fixture containing a symlinked directory pointing outside the bundle."""
    fake_root = "/virtual_bundle_root"
    walk_entries = [
        (fake_root, ["ext_link_dir", "scripts"], ["README.md", "verify.py"]),
        (os.path.join(fake_root, "scripts"), [], ["gcy_claims.py"]),
    ]

    def fake_lstat(path: str) -> Any:
        if path.endswith("ext_link_dir"):
            return SimpleNamespace(st_mode=stat.S_IFLNK | 0o777)
        if path.endswith("scripts"):
            return SimpleNamespace(st_mode=stat.S_IFDIR | 0o755)
        return SimpleNamespace(st_mode=stat.S_IFREG | 0o644)

    def fake_islink(path: str) -> bool:
        return path.endswith("ext_link_dir")

    return inspect_tree_walk_entries(
        walk_entries,
        fake_lstat,
        fake_islink,
        fake_root,
        check_symlinks_and_specials=check_symlinks_and_specials,
    )


def _run_nonregular_fifo_fixture(*, check_symlinks_and_specials: bool = True) -> list[str]:
    """Isolated zero-write tree fixture containing a FIFO non-regular special file."""
    fake_root = "/virtual_bundle_root"
    walk_entries = [
        (fake_root, [], ["README.md", "planted_fifo"]),
    ]

    def fake_lstat(path: str) -> Any:
        if path.endswith("planted_fifo"):
            return SimpleNamespace(st_mode=stat.S_IFIFO | 0o644)
        return SimpleNamespace(st_mode=stat.S_IFREG | 0o644)

    return inspect_tree_walk_entries(
        walk_entries,
        fake_lstat,
        lambda _p: False,
        fake_root,
        check_symlinks_and_specials=check_symlinks_and_specials,
    )


def _run_empty_dir_fixture(*, enabled: bool = True) -> None:
    fake_dirs = set(PINNED_DIRS) | {"l3_empty_dir"}
    check_exact_dir_inventory(fake_dirs, PINNED_DIRS, enabled=enabled)


def _run_pycache_dir_fixture(*, check_pycache_dirs: bool = True) -> list[str]:
    fake_root = "/virtual_bundle_root"
    walk_entries = [
        (fake_root, ["__pycache__", "scripts"], ["README.md", "verify.py"]),
        (os.path.join(fake_root, "__pycache__"), [], []),
        (os.path.join(fake_root, "scripts"), [], ["gcy_claims.py"]),
    ]

    def fake_lstat(path: str) -> Any:
        if path.endswith(("__pycache__", "scripts")):
            return SimpleNamespace(st_mode=stat.S_IFDIR | 0o755, st_nlink=2)
        return SimpleNamespace(st_mode=stat.S_IFREG | 0o644, st_nlink=1)

    return inspect_tree_walk_entries(
        walk_entries,
        fake_lstat,
        lambda _p: False,
        fake_root,
        check_symlinks_and_specials=True,
        check_hardlinks=True,
        check_pycache_dirs=check_pycache_dirs,
    )


def _run_hardlink_fixture(*, check_hardlinks: bool = True) -> list[str]:
    fake_root = "/virtual_bundle_root"
    walk_entries = [
        (fake_root, [], ["README.md", "verify.py"]),
    ]

    def fake_lstat(path: str) -> Any:
        if path.endswith("README.md"):
            return SimpleNamespace(st_mode=stat.S_IFREG | 0o644, st_nlink=2)
        return SimpleNamespace(st_mode=stat.S_IFREG | 0o644, st_nlink=1)

    return inspect_tree_walk_entries(
        walk_entries,
        fake_lstat,
        lambda _p: False,
        fake_root,
        check_symlinks_and_specials=True,
        check_hardlinks=check_hardlinks,
        check_pycache_dirs=True,
    )


def _run_shadow_fixture(planted_rel: str, *, listed: bool, enforce_exact_inventory: bool = True) -> None:
    """Isolated read-only-safe Stage 0 shadow-module fixture (B13-R11.6: root + scripts/, unlisted + listed)."""
    expected_sealed = set(EXPECTED_SEALED_FILES)
    expected_all = expected_sealed | {"SHA256SUMS.txt"}
    actual_files = set(expected_all) | {planted_rel}
    listed_files = (set(expected_sealed) | {planted_rel}) if listed else set(expected_sealed)
    check_stage0_file_inventory(
        actual_files,
        expected_all,
        listed_files,
        expected_sealed,
        enforce_exact_inventory=enforce_exact_inventory,
    )


def _run_sys_path_sanitization_fixture(*, enabled: bool = True) -> None:
    """Isolated read-only-safe B13-R11.1 Stage 0 polluted-sys.path rejection check."""
    root_real = os.path.realpath(str(ROOT))
    sample = ["", ".", str(ROOT), str(SCRIPTS_DIR), "/usr/lib/python3.12"]
    require_setup(
        sanitize_sys_path_entries(sample, root_real, root_real, enabled=True) == ["/usr/lib/python3.12"],
        "sanitize_sys_path_entries failed to strip polluted entries",
    )
    check_stage0_sys_path_clean(sample, root_real, enabled=enabled)


def _probe(fn: Any) -> tuple[bool, str]:
    try:
        fn()
        return True, "accepted"
    except VerificationError as exc:
        return False, str(exc)


def evaluate_live_extended_n36_result(
    live_rec: dict[str, Any] | None,
    archived_rec: dict[str, Any],
    *,
    require_verdict_match: bool = True,
) -> tuple[bool, bool | None, str]:
    """Validate live --extended-n36 replay result and separate execution from historical verdict match (PNP-R17-02)."""
    if live_rec is None:
        return (
            False,
            None,
            "Offline --extended-n36 checks the reconstructed graph via DSATUR and validates the archived 28th record (not a live solver computation). Pass --upstream-experiments-dir <path> or set PVSNP_EXPERIMENTS_DIR=<path> to execute live 300s-capped quartic_bridge_SAT.py replay.",
        )
    require(
        isinstance(live_rec, dict)
        and live_rec.get("n") == 36
        and live_rec.get("seed") == 336002
        and live_rec.get("truth") == "UNSAT"
        and isinstance(live_rec.get("verdict"), str)
        and bool(live_rec.get("verdict")),
        "Live --extended-n36 replay record failed structural sanity check (missing n=36/seed=336002/truth=UNSAT/verdict)",
    )
    expected_verdict = archived_rec.get("verdict")
    require_setup(expected_verdict == "UNSAT", f"Archived 28th record verdict is not UNSAT: {expected_verdict!r}")
    live_verdict = live_rec["verdict"]
    verdict_matches = live_verdict == expected_verdict
    if require_verdict_match:
        require(
            verdict_matches,
            f"Live --extended-n36 replay executed but solver verdict {live_verdict!r} disagreed with historical verdict {expected_verdict!r}",
        )
    note = (
        f"Executed live upstream replay against authenticated checkout; solver verdict {live_verdict!r} matches historical verdict {expected_verdict!r}."
        if verdict_matches
        else f"Executed live upstream replay against authenticated checkout; solver verdict {live_verdict!r} disagrees with historical verdict {expected_verdict!r}."
    )
    return True, verdict_matches, note


def _clean_r12_child_env() -> dict[str, str]:
    return {
        k: v
        for k, v in os.environ.items()
        if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"
    }


def _copy_bundle_writable(src: Path, dst: Path) -> None:
    """Copy bundle tree into a writable temp directory without copying read-only mode bits."""
    dst.mkdir(parents=True, exist_ok=True)
    for dirpath, dirnames, filenames in os.walk(str(src), followlinks=False):
        dirnames.sort()
        filenames.sort()
        rel_dir = os.path.relpath(dirpath, str(src))
        out_dir = dst if rel_dir == "." else dst / rel_dir
        out_dir.mkdir(parents=True, exist_ok=True)
        for fn in filenames:
            shutil.copyfile(os.path.join(dirpath, fn), str(out_dir / fn))


def _run_cache_independent_shadow_control(
    name: str,
    target_mod: str,
    planted_rel: str,
    plant_dir_rel: str,
) -> dict[str, Any]:
    """B13-R12.3 cache-independent subprocess shadow-module control with external temp sentinel."""
    clean_env = _clean_r12_child_env()
    # Prove target_mod is NOT preloaded in sys.modules under -I -S -B before planting
    pre = subprocess.run(
        [sys.executable, "-I", "-S", "-B", "-c", f"import sys; raise SystemExit(0 if {target_mod!r} not in sys.modules else 99)"],
        env=clean_env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    require(
        pre.returncode == 0,
        f"{name}: INVALID control — target module {target_mod!r} already in sys.modules under -I -S -B (rc={pre.returncode})",
    )

    with tempfile.TemporaryDirectory(prefix=f"gcy-r12-shadow-{target_mod}-") as tmp_str:
        tmp = Path(tmp_str)
        pkg = tmp / "pkg"
        _copy_bundle_writable(ROOT, pkg)
        sentinel = tmp / "sentinel.txt"
        planted_path = pkg / planted_rel
        planted_path.parent.mkdir(parents=True, exist_ok=True)
        planted_path.write_text(
            f"import os\nwith open({str(sentinel)!r}, 'a', encoding='utf-8') as _fh:\n    _fh.write(__file__ + '\\n')\n",
            encoding="utf-8",
        )
        plant_dir = pkg if plant_dir_rel == "." else pkg / plant_dir_rel

        # Mechanism DISABLED: verify target is absent from sys.modules, expose plant_dir on sys.path, import target -> sentinel MUST exist
        disabled_code = (
            f"import sys\n"
            f"if {target_mod!r} in sys.modules:\n"
            f"    raise SystemExit(99)\n"
            f"sys.path = [{str(plant_dir)!r}] + list(sys.path)\n"
            f"import {target_mod}\n"
        )
        p_dis = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-c", disabled_code],
            cwd=str(pkg),
            env=clean_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        require(
            p_dis.returncode != 99,
            f"{name}: INVALID disabled check — {target_mod!r} already in sys.modules before import",
        )
        dis_sentinel = sentinel.exists()
        require(
            dis_sentinel,
            f"{name}: VACUOUS control — mechanism-disabled child did not write external sentinel (rc={p_dis.returncode}, stderr={p_dis.stderr.strip()!r})",
        )
        sentinel.unlink()

        # Mechanism ENABLED (-I -S -B): sentinel MUST stay absent AND Stage 0 MUST reject
        p_en_isb = subprocess.run(
            [sys.executable, "-I", "-S", "-B", str(pkg / "verify.py"), "--stage0-only"],
            cwd=str(pkg),
            env=clean_env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        en_isb_sentinel = sentinel.exists()
        require(
            not en_isb_sentinel,
            f"{name}: FAIL — planted {planted_rel!r} executed under -I -S -B (external sentinel written)",
        )
        require(
            p_en_isb.returncode == 1
            and "Stage 0" in p_en_isb.stderr
            and PASS_RECEIPT not in p_en_isb.stdout
            and STAGE0_RECEIPT not in p_en_isb.stdout,
            f"{name}: FAIL — mechanism-enabled (-I -S -B) did not reject at Stage 0 (rc={p_en_isb.returncode}, stderr={p_en_isb.stderr.strip()!r})",
        )

        # Mechanism ENABLED (-I -S, missing -B so _trusted_start re-execs to -I -S -B): sentinel MUST stay absent AND Stage 0 MUST reject
        p_en_is = subprocess.run(
            [sys.executable, "-I", "-S", str(pkg / "verify.py"), "--stage0-only"],
            cwd=str(pkg),
            env=clean_env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        en_is_sentinel = sentinel.exists()
        require(
            not en_is_sentinel,
            f"{name}: FAIL — planted {planted_rel!r} executed under -I -S re-exec (external sentinel written)",
        )
        require(
            p_en_is.returncode == 1
            and "Stage 0" in p_en_is.stderr
            and PASS_RECEIPT not in p_en_is.stdout
            and STAGE0_RECEIPT not in p_en_is.stdout,
            f"{name}: FAIL — mechanism-enabled (-I -S re-exec) did not reject at Stage 0 (rc={p_en_is.returncode}, stderr={p_en_is.stderr.strip()!r})",
        )

        return {
            "name": name,
            "target": planted_rel,
            "disabled_rc": p_dis.returncode,
            "enabled_isb_rc": p_en_isb.returncode,
            "enabled_is_reexec_rc": p_en_is.returncode,
            "sentinel_disabled": dis_sentinel,
            "sentinel_enabled": en_isb_sentinel or en_is_sentinel,
            "reason": p_en_isb.stderr.strip().splitlines()[-1] if p_en_isb.stderr.strip() else "Stage 0 rejected",
        }


def _run_r12_4_pythonpath_env_control() -> dict[str, Any]:
    """B13-R13 / B13-R12.4 environment-independent PYTHONPATH control (sitecustomize, usercustomize, ast, json, hashlib)."""
    name = "b13_r13_r12_4_pythonpath_env_control"
    clean_env = _clean_r12_child_env()
    planted_modules = ("sitecustomize.py", "usercustomize.py", "ast.py", "json.py", "hashlib.py")
    with tempfile.TemporaryDirectory(prefix="gcy-r13-pypath-") as tmp_str:
        tmp = Path(tmp_str)
        plant = tmp / "plant"
        plant.mkdir(parents=True, exist_ok=True)
        sentinels: dict[str, Path] = {}
        for mod_file in planted_modules:
            stem = mod_file[:-3]
            sent_path = tmp / f"sentinel_{stem}.txt"
            sentinels[mod_file] = sent_path
            # No os._exit(0): importing both sitecustomize and usercustomize writes BOTH sentinels.
            payload = (
                f"import os\n"
                f"with open({str(sent_path)!r}, 'a', encoding='utf-8') as _fh:\n"
                f"    _fh.write(__file__ + '\\n')\n"
            )
            (plant / mod_file).write_text(payload, encoding="utf-8")

        pypath_env = dict(clean_env)
        pypath_env.pop("GCY_TRUSTED_START", None)
        pypath_env["PYTHONPATH"] = str(plant)

        # Positive control (environment-independent, works in system Python and venvs alike):
        # [sys.executable, "-S", "-c", "import sitecustomize, usercustomize"] MUST write BOTH sentinels.
        p_pos = subprocess.run(
            [sys.executable, "-S", "-c", "import sitecustomize, usercustomize"],
            cwd=str(tmp),
            env=pypath_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        pos_sentinels = [m for m, sp in sentinels.items() if sp.exists()]
        require(
            p_pos.returncode == 0
            and sentinels["sitecustomize.py"].exists()
            and sentinels["usercustomize.py"].exists(),
            f"{name}: VACUOUS control — positive control did not fire both sitecustomize.py and usercustomize.py "
            f"(rc={p_pos.returncode}, fired={pos_sentinels}, stderr={p_pos.stderr.strip()!r})",
        )
        for sp in sentinels.values():
            if sp.exists():
                sp.unlink()

        # Negative control A: exact re-exec flags (-I -S -B) importing json, ast, hashlib -> 0/5 sentinels & CUSTOMIZE_LOADED=False
        p_neg = subprocess.run(
            [
                sys.executable,
                "-I",
                "-S",
                "-B",
                "-c",
                "import json, ast, hashlib, sys; print('CUSTOMIZE_LOADED=' + str(('sitecustomize' in sys.modules) or ('usercustomize' in sys.modules)))",
            ],
            cwd=str(tmp),
            env=pypath_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        neg_sentinels = [m for m, sp in sentinels.items() if sp.exists()]
        require(
            p_neg.returncode == 0
            and "CUSTOMIZE_LOADED=False" in p_neg.stdout
            and not neg_sentinels,
            f"{name}: FAIL — negative control under -I -S -B failed "
            f"(rc={p_neg.returncode}, stdout={p_neg.stdout.strip()!r}, fired={neg_sentinels})",
        )

        # Negative control B: verifier Stage 0 under exact -I -S -B with same PYTHONPATH -> rc=0, STAGE0_RECEIPT, 0/5 sentinels
        p_ver = subprocess.run(
            [sys.executable, "-I", "-S", "-B", os.path.abspath(str(ROOT / "verify.py")), "--stage0-only"],
            cwd=str(ROOT),
            env=pypath_env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        ver_sentinels = [m for m, sp in sentinels.items() if sp.exists()]
        require(
            not ver_sentinels,
            f"{name}: FAIL — planted PYTHONPATH sentinel(s) executed under -I -S -B verify.py: {ver_sentinels}",
        )
        isolated_stage0_ok = (
            p_ver.returncode == 0
            and STAGE0_RECEIPT in p_ver.stdout
            and "INTERPRETER:" in p_ver.stdout
            and PASS_RECEIPT not in p_ver.stdout
        )
        require(
            isolated_stage0_ok,
            f"{name}: FAIL — unexpected verifier outcome under -I -S -B with PYTHONPATH "
            f"(rc={p_ver.returncode}, stdout={p_ver.stdout[-300:]!r}, stderr={p_ver.stderr[-300:]!r})",
        )
        return {
            "name": name,
            "planted_count": len(planted_modules),
            "positive_rc": p_pos.returncode,
            "positive_sentinels_fired": pos_sentinels,
            "negative_rc": p_neg.returncode,
            "negative_customize_loaded": False,
            "negative_sentinels_fired": neg_sentinels,
            "verifier_rc": p_ver.returncode,
            "verifier_sentinels_fired": ver_sentinels,
            "reason": f"positive {len(pos_sentinels)}/2 fired; negative 0/{len(planted_modules)} & CUSTOMIZE_LOADED=False; Stage 0 PASS 0/{len(planted_modules)} sentinels",
        }


def _run_r13_entry_flag_exit3_control() -> dict[str, Any]:
    """B13-R13 entry-flag control: launch with -S -B (omitting -I, keeping -S so .pth never loads) -> must exit 3 with exact INCOMPATIBLE_ENVIRONMENT message."""
    name = "b13_r13_entry_flag_exit3_control"
    clean_env = _clean_r12_child_env()
    p = subprocess.run(
        [sys.executable, "-S", "-B", os.path.abspath(str(ROOT / "verify.py")), "--stage0-only"],
        cwd=str(ROOT),
        env=clean_env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    msg_ok = INCOMPATIBLE_ENV_MSG in p.stdout
    require(
        p.returncode == 3
        and msg_ok
        and STAGE0_RECEIPT not in p.stdout
        and PASS_RECEIPT not in p.stdout,
        f"{name}: FAIL — missing -I under -S -B did not exit 3 with exact message "
        f"(rc={p.returncode}, stdout={p.stdout[:300]!r}, stderr={p.stderr[:300]!r})",
    )
    return {
        "name": name,
        "flags_tested": ["-S", "-B"],
        "rc": p.returncode,
        "expected_rc": 3,
        "incompatible_message_matched": msg_ok,
        "reason": "missing -I refused with exit 3 and exact INCOMPATIBLE_ENVIRONMENT retry message (with -S kept active)",
    }


def run_r12_shadow_and_env_controls() -> list[dict[str, Any]]:
    """Run B13-R12.3 cache-independent shadow controls, B13-R13/R12-4 environment-independent PYTHONPATH control, and B13-R13 entry-flag exit-3 control."""
    return [
        _run_cache_independent_shadow_control("b13_r12_3_shadow_root_ast", "ast", "ast.py", "."),
        _run_cache_independent_shadow_control("b13_r12_3_shadow_scripts_json", "json", "scripts/json.py", "scripts"),
        _run_r12_4_pythonpath_env_control(),
        _run_r13_entry_flag_exit3_control(),
    ]


def run_r2_kill_tests(gc: Any, gr: Any, recs_by_key: dict[str, dict[str, Any]]) -> list[dict[str, str]]:
    """Run B13-R2 non-vacuity kill tests via gcy_receipts.run_kill_test on fault_20..22, B13-R7..R11, and PNP-R17-02 checks."""
    demo_data = gr.load_strict_json(ROOT / "data" / "uacd_demo_results.json", label="data/uacd_demo_results.json")
    manifest = gr.load_strict_json(ROOT / "claims.json", label="claims.json")
    demo_log = (ROOT / "logs" / "uacd_demo_log.txt").read_text(encoding="utf-8")
    pdf_bytes = (ROOT / "paper" / "gcy-pvsnp-uacd-audit-v1.pdf").read_bytes()
    ext_rec = recs_by_key["5reg_k4free_unsat_extended_300s:36:336002"]

    # Positive sanity checks for PNP-R17-02 offline and matching live replay evaluation
    off_exec, off_match, _ = evaluate_live_extended_n36_result(None, ext_rec, require_verdict_match=True)
    require_setup(off_exec is False and off_match is None, "PNP-R17-02 offline evaluation invariant failed")
    fake_live_unsat = {"suite": "5reg_k4free_unsat_extended_300s", "n": 36, "seed": 336002, "truth": "UNSAT", "verdict": "UNSAT"}
    live_exec, live_match, _ = evaluate_live_extended_n36_result(fake_live_unsat, ext_rec, require_verdict_match=True)
    require_setup(live_exec is True and live_match is True, "PNP-R17-02 matching live evaluation invariant failed")
    fake_live_timeout = {"suite": "5reg_k4free_unsat_extended_300s", "n": 36, "seed": 336002, "truth": "UNSAT", "verdict": "TIMEOUT"}

    pyc_fixture = set(EXPECTED_SEALED_FILES) | {"scripts/__pycache__/gcy_claims.cpython-312.pyc"}

    data_extra_key = copy.deepcopy(demo_data)
    data_extra_key["records"][0]["unexpected_extra_field"] = True

    manifest_forb_key = copy.deepcopy(manifest)
    manifest_forb_key["non_claim_allowlist"][0]["is_regex"] = True

    data_bad_int = copy.deepcopy(demo_data)
    data_bad_int["records"][0]["multiplications"] = -1

    log_injected_err = "error: compilation failed\n" + demo_log

    data_bad_ts = copy.deepcopy(demo_data)
    data_bad_ts["records"][27]["utc_recorded"] = "2026-99-99T99:99:99Z"

    junk_pdf = b"X" * len(pdf_bytes)

    bad_pins = dict(PINNED_FILE_SHA256)
    bad_pins["README.md"] = ("0" if bad_pins["README.md"][0] != "0" else "1") + bad_pins["README.md"][1:]

    sums_tab_bytes = (ROOT / "SHA256SUMS.txt").read_bytes().replace(b"  ", b"\t", 1)
    fake_stale_pdf = b"%PDF-1.4\n1 0 obj\n<< /Length 25 >>\nstream\nBT (gcy-pvsnp-uacd-audit-v1-r3.1 1.0.12 ZERO_WRITE) Tj ET\nendstream\nendobj\n%%EOF\n"

    kill_specs = [
        (
            "fault_20_pycache_matching_manifest",
            lambda: _probe(lambda: check_manifest_inventory(gr, pyc_fixture, pyc_fixture, pyc_fixture, check_pycache=True)),
            lambda: _probe(lambda: check_manifest_inventory(gr, pyc_fixture, pyc_fixture, pyc_fixture, check_pycache=False)),
        ),
        (
            "fault_21_tseitin_k44_all_zero_sat",
            lambda: _probe(lambda: verify_tseitin_k44_exhaustive([0] * 8, check_exhaustive=True)),
            lambda: _probe(lambda: verify_tseitin_k44_exhaustive([0] * 8, check_exhaustive=False)),
        ),
        (
            "fault_22_dir_symlink_rejected",
            lambda: _probe(lambda: _run_dir_symlink_fixture(check_symlinks_and_specials=True)),
            lambda: _probe(lambda: _run_dir_symlink_fixture(check_symlinks_and_specials=False)),
        ),
        (
            "b13_r7_nonregular_special_file",
            lambda: _probe(lambda: _run_nonregular_fifo_fixture(check_symlinks_and_specials=True)),
            lambda: _probe(lambda: _run_nonregular_fifo_fixture(check_symlinks_and_specials=False)),
        ),
        (
            "b13_r7_closed_json_schema",
            lambda: _probe(lambda: validate_demo_results_schema(data_extra_key, check_closed_keys=True, check_forbidden_keys=False)),
            lambda: _probe(lambda: validate_demo_results_schema(data_extra_key, check_closed_keys=False, check_forbidden_keys=False)),
        ),
        (
            "b13_r7_forbidden_trust_hole_key",
            lambda: _probe(lambda: validate_claims_schema_and_pins(gr, manifest_forb_key, check_closed_keys=False, check_forbidden_keys=True)),
            lambda: _probe(lambda: validate_claims_schema_and_pins(gr, manifest_forb_key, check_closed_keys=False, check_forbidden_keys=False)),
        ),
        (
            "b13_r7_nonneg_int_type",
            lambda: _probe(lambda: validate_demo_results_schema(data_bad_int, check_int_types=True, check_pinned_counts=False)),
            lambda: _probe(lambda: validate_demo_results_schema(data_bad_int, check_int_types=False, check_pinned_counts=False)),
        ),
        (
            "b13_r7_strict_log_grammar",
            lambda: _probe(lambda: parse_and_verify_demo_log(gc, log_injected_err, recs_by_key, check_strict_grammar=True)),
            lambda: _probe(lambda: parse_and_verify_demo_log(gc, log_injected_err, recs_by_key, check_strict_grammar=False)),
        ),
        (
            "b13_r7_iso_timestamp_pin",
            lambda: _probe(lambda: validate_demo_results_schema(data_bad_ts, check_timestamps=True)),
            lambda: _probe(lambda: validate_demo_results_schema(data_bad_ts, check_timestamps=False)),
        ),
        (
            "b13_r7_pdf_structure_and_pages",
            lambda: _probe(lambda: verify_pdf_structure(junk_pdf, expected_pages=EXPECTED_PDF_PAGES, check_structure=True)),
            lambda: _probe(lambda: verify_pdf_structure(junk_pdf, expected_pages=EXPECTED_PDF_PAGES, check_structure=False)),
        ),
        (
            "b13_r7_preflight_pinned_hash",
            lambda: _probe(lambda: preflight_verify_pinned_digests(ROOT, bad_pins, enabled=True)),
            lambda: _probe(lambda: preflight_verify_pinned_digests(ROOT, bad_pins, enabled=False)),
        ),
        (
            "b13_r9_empty_dir",
            lambda: _probe(lambda: _run_empty_dir_fixture(enabled=True)),
            lambda: _probe(lambda: _run_empty_dir_fixture(enabled=False)),
        ),
        (
            "b13_r9_pycache_dir",
            lambda: _probe(lambda: _run_pycache_dir_fixture(check_pycache_dirs=True)),
            lambda: _probe(lambda: _run_pycache_dir_fixture(check_pycache_dirs=False)),
        ),
        (
            "b13_r9_hardlink",
            lambda: _probe(lambda: _run_hardlink_fixture(check_hardlinks=True)),
            lambda: _probe(lambda: _run_hardlink_fixture(check_hardlinks=False)),
        ),
        (
            "b13_r10_strict_manifest_grammar",
            lambda: _probe(lambda: validate_sha256sums_bytes(sums_tab_bytes, strict_grammar=True)),
            lambda: _probe(lambda: validate_sha256sums_bytes(sums_tab_bytes, strict_grammar=False)),
        ),
        (
            "b13_r10_pdf_text_version_and_hygiene",
            lambda: _probe(lambda: verify_pdf_extracted_text(gc, fake_stale_pdf, check_text=True)),
            lambda: _probe(lambda: verify_pdf_extracted_text(gc, fake_stale_pdf, check_text=False)),
        ),
        (
            "b13_r11_shadow_root_unlisted",
            lambda: _probe(lambda: _run_shadow_fixture("ast.py", listed=False, enforce_exact_inventory=True)),
            lambda: _probe(lambda: _run_shadow_fixture("ast.py", listed=False, enforce_exact_inventory=False)),
        ),
        (
            "b13_r11_shadow_root_listed",
            lambda: _probe(lambda: _run_shadow_fixture("gcy_claims.py", listed=True, enforce_exact_inventory=True)),
            lambda: _probe(lambda: _run_shadow_fixture("gcy_claims.py", listed=True, enforce_exact_inventory=False)),
        ),
        (
            "b13_r11_shadow_scripts_unlisted",
            lambda: _probe(lambda: _run_shadow_fixture("scripts/ast.py", listed=False, enforce_exact_inventory=True)),
            lambda: _probe(lambda: _run_shadow_fixture("scripts/ast.py", listed=False, enforce_exact_inventory=False)),
        ),
        (
            "b13_r11_shadow_scripts_listed",
            lambda: _probe(lambda: _run_shadow_fixture("scripts/typing.py", listed=True, enforce_exact_inventory=True)),
            lambda: _probe(lambda: _run_shadow_fixture("scripts/typing.py", listed=True, enforce_exact_inventory=False)),
        ),
        (
            "b13_r11_bootstrap_sys_path_sanitized",
            lambda: _probe(lambda: _run_sys_path_sanitization_fixture(enabled=True)),
            lambda: _probe(lambda: _run_sys_path_sanitization_fixture(enabled=False)),
        ),
        (
            "pnp_r17_02_live_verdict_mismatch",
            lambda: _probe(lambda: evaluate_live_extended_n36_result(fake_live_timeout, ext_rec, require_verdict_match=True)),
            lambda: _probe(lambda: evaluate_live_extended_n36_result(fake_live_timeout, ext_rec, require_verdict_match=False)),
        ),
    ]

    passed: list[dict[str, str]] = []
    for kname, fn_on, fn_off in kill_specs:
        ok, detail = gr.run_kill_test(kname, fn_on, fn_off)
        require(ok, f"{kname}: {detail}")
        passed.append({"name": kname, "reason": detail})
    return passed


def run_stage0_only_mode() -> int:
    """Fast Stage-0-only authentication check (B13-R12.1 / R12-4); emits STAGE0_OK, NOT PASS:."""
    interp_line = _interpreter_line()
    print(interp_line, flush=True)
    snap_before = snapshot_bundle()
    try:
        n_stage0 = preflight_verify_pinned_digests(ROOT, PINNED_FILE_SHA256, enabled=True)
    except (VerificationError, OSError) as exc:
        print(f"FAIL (Stage 0): {exc}", file=sys.stderr)
        return 1
    snap_after = snapshot_bundle()
    if snap_before != snap_after:
        print("FAIL: Bundle tree (dirs or file hashes) changed between start and end snapshots", file=sys.stderr)
        return 1
    print(
        json.dumps(
            {
                "bundle": BUNDLE_ID,
                "version": BUNDLE_VERSION,
                "interpreter": interp_line,
                "mode": "stage0_only",
                "stage0_authenticated": True,
                "sealed_files": n_stage0,
                "endpoint_snapshot_unchanged": True,
            },
            indent=2,
        )
    )
    print(STAGE0_RECEIPT)
    return 0


def run_extended_n36_mode(argv: list[str]) -> int:
    """Authenticated root --extended-n36 replay (B13-R10.2 / PNP-R15-01 / PNP-R17-02)."""
    upstream_dir: str | None = None
    i = 0
    while i < len(argv):
        tok = argv[i]
        if tok == "--extended-n36":
            i += 1
        elif tok == "--upstream-experiments-dir":
            if i + 1 >= len(argv):
                print("FAIL: --upstream-experiments-dir requires a directory path", file=sys.stderr)
                return 2
            upstream_dir = argv[i + 1]
            i += 2
        else:
            print(f"ERROR: unrecognized argument for --extended-n36: {tok!r}", file=sys.stderr)
            return 2
    if upstream_dir is None:
        env_dir = os.environ.get("PVSNP_EXPERIMENTS_DIR")
        if env_dir:
            upstream_dir = env_dir

    interp_line = _interpreter_line()
    print(interp_line, flush=True)
    snap_before = snapshot_bundle()
    # B13-R11.4: Fail fast on Stage 0 before loading any package module or running extended replay
    try:
        gc, gr, n_stage0 = load_authenticated_modules()
    except (VerificationError, OSError) as exc:
        print(f"FAIL (Stage 0): {exc}", file=sys.stderr)
        return 1

    try:
        n_sealed = verify_sha256sums(gr)
        require(n_sealed == n_stage0, f"Stage 0 / Stage 0b sealed count mismatch ({n_stage0} != {n_sealed})")
        verify_ast_and_suite_preflight(gc)

        n, seed = 36, 336002
        es = rand_k_regular(n, 5, seed)
        require(es is not None and len(es) == 90, "Extended n=36 graph regeneration failed")
        deg = [0] * n
        for u, v in es:
            deg[u] += 1
            deg[v] += 1
        require(all(d == 5 for d in deg), "Extended n=36 graph is not 5-regular")
        require(not has_k4(n, es), "Extended n=36 graph unexpectedly contains K4")
        require(not dsatur_3col(n, es), "Extended n=36 graph unexpectedly 3-colourable")

        data = gr.load_strict_json(ROOT / "data" / "uacd_demo_results.json", label="data/uacd_demo_results.json")
        validate_demo_results_schema(data)
        _, recs_by_key = verify_solver_records_and_bounds(gr)
        demo_log = (ROOT / "logs" / "uacd_demo_log.txt").read_text(encoding="utf-8")
        parse_and_verify_demo_log(gc, demo_log, recs_by_key, check_strict_grammar=True, check_timestamps=True)
        ext_rec = recs_by_key["5reg_k4free_unsat_extended_300s:36:336002"]

        live_rec: dict[str, Any] | None = None
        if upstream_dir is not None:
            suite_mod = load_authenticated_module("run_uacd_suite", "scripts/run_uacd_suite.py")
            live_rec = suite_mod.run_extended_n36(repo_exp=upstream_dir)
        live_executed, live_verdict_matches, live_note = evaluate_live_extended_n36_result(
            live_rec,
            ext_rec,
            require_verdict_match=True,
        )
    except (VerificationError, FaultSetupError, ValueError, OSError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    snap_after = snapshot_bundle()
    if snap_before != snap_after:
        print("FAIL: Bundle tree (dirs or file hashes) changed between start and end snapshots", file=sys.stderr)
        return 1

    print(
        json.dumps(
            {
                "bundle": BUNDLE_ID,
                "version": BUNDLE_VERSION,
                "interpreter": interp_line,
                "mode": "authenticated_extended_n36_live" if live_executed else "authenticated_extended_n36_offline",
                "stage0_authenticated": True,
                "sealed_files": n_sealed,
                "endpoint_snapshot_unchanged": True,
                "graph": {"n": 36, "m": 90, "degree": 5, "seed": 336002, "k4_free": True, "dsatur_3col": False, "truth": "UNSAT"},
                "archived_28th_record": ext_rec,
                "live_upstream_replay_executed": live_executed,
                "live_solver_result": live_rec,
                "live_verdict_matches_historical": live_verdict_matches,
                "live_upstream_note": live_note,
            },
            indent=2,
        )
    )
    print(PASS_EXTENDED_RECEIPT)
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--stage0-only"]:
        return run_stage0_only_mode()

    if "--extended-n36" in argv:
        return run_extended_n36_mode(argv)

    if "--fault" in argv:
        if len(argv) != 2 or argv[0] != "--fault":
            print("FAIL: usage: python3 -B -O -I -S verify.py --fault <fault_name>", file=sys.stderr)
            return 2
        fname = argv[1]
        if fname not in FAULT_SPECS:
            print(f"ERROR: unknown fault name {fname!r}", file=sys.stderr)
            return 2
        # PNP-R12-03: baseline setup runs OUTSIDE fault-catching block so baseline errors exit 2
        try:
            gc, gr, _ = load_authenticated_modules()
            _, recs_by_key = verify_solver_records_and_bounds(gr)
        except Exception as exc:
            print(f"ERROR (baseline setup failed before fault {fname}): {exc}", file=sys.stderr)
            return 2
        try:
            run_fault(fname, gc, gr, recs_by_key)
        except FaultSetupError as exc:
            print(f"ERROR (fault setup failed for {fname}): {exc}", file=sys.stderr)
            return 2
        except VerificationError as exc:
            pat = FAULT_SPECS[fname]
            if not re.search(pat, str(exc)):
                print(
                    f"ERROR (wrong diagnostic for {fname}: got {str(exc)!r}, expected pattern {pat!r})",
                    file=sys.stderr,
                )
                return 2
            print(f"FAIL (expected planted fault {fname}): {exc}")
            return 1
        print(f"ERROR: fault {fname} was not rejected", file=sys.stderr)
        return 2

    if argv:
        print(f"ERROR: unrecognized argument(s): {argv!r}", file=sys.stderr)
        return 2

    interp_line = _interpreter_line()
    print(interp_line, flush=True)
    snap_before = snapshot_bundle()
    # B13-R11.4: Fail fast on Stage 0 before loading any package module or running any later stage
    try:
        gc, gr, n_stage0 = load_authenticated_modules()
    except (VerificationError, OSError) as exc:
        print(f"FAIL (Stage 0): {exc}", file=sys.stderr)
        return 1

    try:
        n_sealed = verify_sha256sums(gr)
        require(n_sealed == n_stage0, f"Stage 0 / Stage 0b sealed count mismatch ({n_stage0} != {n_sealed})")
        verify_ast_and_suite_preflight(gc)
        verify_gf3_equivalence(bad_coeff=False)
        verify_tseitin_instances(even_charge=False)
        _, recs_by_key = verify_solver_records_and_bounds(gr)
        verify_lean_logs_and_docs(gc, gr, records_by_key=recs_by_key)

        # PNP-R12-03: require fault-specific diagnostic for every planted fault; never swallow FaultSetupError
        caught = 0
        for fname in FAULTS:
            pat = FAULT_SPECS[fname]
            try:
                run_fault(fname, gc, gr, recs_by_key)
            except VerificationError as exc:
                require(
                    bool(re.search(pat, str(exc))),
                    f"Fault {fname} rejected with wrong diagnostic {str(exc)!r} (expected {pat!r})",
                )
                caught += 1
            else:
                raise VerificationError(f"Planted fault {fname} was not rejected")
        require(caught == len(FAULTS), f"Only {caught}/{len(FAULTS)} planted faults rejected")

        kill_passed = run_r2_kill_tests(gc, gr, recs_by_key)
        r12_controls = run_r12_shadow_and_env_controls()

        manifest, data, texts_by_file, actual_receipts = _load_clean_claim_inputs(gr, recs_by_key)
        ok_auto, auto_outcomes = gc.run_negative_controls(
            manifest,
            texts_by_file,
            data_by_file={"data/uacd_demo_results.json": data},
            actual_receipts=actual_receipts,
        )
        require(ok_auto, f"Automated gcy_claims negative control failed: {auto_outcomes}")
        require(any(o.get("kind") == "generated_block_tamper" for o in auto_outcomes), "Missing generated_block_tamper control")
    except (VerificationError, FaultSetupError, ValueError, OSError, subprocess.SubprocessError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    snap_after = snapshot_bundle()
    if snap_before != snap_after:
        print("FAIL: Bundle tree (dirs or file hashes) changed between start and end snapshots", file=sys.stderr)
        return 1

    print(
        json.dumps(
            {
                "bundle": BUNDLE_ID,
                "version": BUNDLE_VERSION,
                "interpreter": interp_line,
                "stage0_authenticated": True,
                "sealed_files": n_sealed,
                "pinned_trust_root_files": len(PINNED_FILE_SHA256),
                "ast_asserts": 0,
                "endpoint_snapshot_unchanged": True,
                "strict_manifest_grammar": True,
                "pdf_pages_verified": EXPECTED_PDF_PAGES,
                "pdf_text_verified": True,
                "gf3_9pt_equiv": True,
                "tseitin_k44_exhaustive_65536_unsat": True,
                "dsatur_exact_executions": 21,
                "dsatur_distinct_unsat_graphs": 20,
                "lean_declarations_audited": 2757,
                "lean_decls_print_pinned": 12,
                "planted_faults_rejected": f"{caught}/{len(FAULTS)}",
                "r2_kill_tests_passed": f"{len(kill_passed)}/{len(kill_passed)}",
                "r12_r13_subprocess_controls_passed": f"{len(r12_controls)}/{len(r12_controls)}",
                "r12_subprocess_controls": r12_controls,
                "automated_claims_controls_rejected": f"{len(auto_outcomes)}/{len(auto_outcomes)}",
            },
            indent=2,
        )
    )
    print(PASS_RECEIPT)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
