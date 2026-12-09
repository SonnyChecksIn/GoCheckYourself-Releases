#!/usr/bin/env python3
"""Sole authenticated pure-stdlib offline trust-root verifier for hodge-unified-2torsion-side-review-v5.0.7 (v5.0.7, B13-R7 + B13-R9 + B13-R10 + B13-R11 + B13-R12 + B13-R12-5 + B13-R13 + HODGE-R16-01..03 + HODGE-R17-01..02 + HODGE-R17-B12-5 + HODGE-R18-01).

Pure Python 3 standard library, zero third-party dependencies, zero AST assert statements.
The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.

Startup hooks (.pth, sitecustomize.py, usercustomize.py) are only excluded when -S is given (with -I).
Missing -I or -S exits with code 3 and prints INCOMPATIBLE_ENVIRONMENT with the exact retry command.

Supported invocations:
  python3 -B -O -I -S verify.py
      Entry flag check, trusted start, full preflight, recursive closed JSON schemas, pure-stdlib certificate replay,
      strict archived .out log grammar & JSON parity, R2/R15/R11/R12/R13 kill & env tests, and endpoint snapshot.
  python3 -B -O -I -S verify.py --replay-binary
      All of the above PLUS fast pure-stdlib meet-in-the-middle binary-rank completeness
      replay at d in {60, 132, 220, 330, 660} (depends on Lemma P1 + Lemma P2; does not run
      archived FLINT HNF/SNF or large-prime passes; observed workstation runtime ~0.6s, environment-dependent).
  python3 -B -O -I -S verify.py --stage0-only
      Entry flag check, trusted start, and Stage 0 trust-root preflight only (prints Stage-0-only receipt, not full pass receipt).
"""
from __future__ import annotations

import sys, os
_INCOMPATIBLE_ENV_MSG = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"
if sys.flags.isolated != 1 or sys.flags.no_site != 1:
    sys.stdout.write(_INCOMPATIBLE_ENV_MSG + "\n")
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
        sys.stderr.flush()
        os._exit(1)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["GCY_TRUSTED_START"] = "1"
    args = [sys.executable, "-I", "-B"] + ["-O"] * f.optimize + ([] if _NEED_SITE else ["-S"])
    args += [os.path.abspath(sys.argv[0])] + sys.argv[1:]
    if os.name == "nt":
        os._exit(os.spawnve(os.P_WAIT, sys.executable, args, env))
    os.execve(sys.executable, args, env)
_trusted_start()

sys.dont_write_bytecode = True

_BOOTSTRAP_DIR = os.path.dirname(os.path.abspath(__file__))
_BOOTSTRAP_ROOT_NORM = os.path.normcase(os.path.normpath(_BOOTSTRAP_DIR))
_BOOTSTRAP_ROOT_REAL = os.path.normcase(os.path.realpath(_BOOTSTRAP_DIR))


def _bootstrap_is_pkg_path(entry: str) -> bool:
    if not entry or entry in (".", "./"):
        return True
    norm = os.path.normcase(os.path.normpath(os.path.abspath(entry)))
    real = os.path.normcase(os.path.realpath(entry))
    for base, cand in ((_BOOTSTRAP_ROOT_NORM, norm), (_BOOTSTRAP_ROOT_REAL, real)):
        if cand == base or cand.startswith(base + os.sep):
            return True
    return False


sys.path[:] = [p for p in sys.path if not _bootstrap_is_pkg_path(p)]

import argparse
import ast
import copy
import hashlib
import importlib.util
import json
import math
import re
import shutil
import stat
import subprocess
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(_BOOTSTRAP_DIR)
SLUG = "hodge-unified-2torsion-side-review-v5.0.7"
VERSION = "5.0.7"
STAGE0_RECEIPT = "HODGE_V507_STAGE0_ONLY_PASS"
FINAL_RECEIPT = "ALL_HODGE_V507_CHECKS_PASS"
PREREG_EXPECTED_SHA256 = "f64cce688f8ef26fdeb3fc975aaf37bcd1b8d39a22ceff31471c7e4bdaba81b2"
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
MANIFEST_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\r\n]+)$")
BAD_DIAG_RE = re.compile(r"(?i)(?:^|\b)(?:error:|traceback|VERIFICATION_FAILED|FAIL\b|warning:.*sorry)")

FORBIDDEN_TRUST_KEYS = frozenset({
    "is_regex", "skip_checks", "allow_unsafe", "disable_verify",
    "trust_compiler", "ignore_errors", "bypass", "l3_extra_claim",
    "allow_sorry", "skip_lean",
})

W_70 = [1, 20, 24, 42, 61, 62]
W_110 = [1, 31, 55, 71, 81, 91]
W_114 = [1, 7, 78, 79, 86, 91]

EXPECTED_DUAL_TARGETS: dict[str, tuple[int, list[int]]] = {
    "W_70_d70": (70, [1 * x for x in W_70]),
    "W_70_d140": (140, [2 * x for x in W_70]),
    "W_70_d210": (210, [3 * x for x in W_70]),
    "W_110_d110": (110, [1 * x for x in W_110]),
    "W_110_d220": (220, [2 * x for x in W_110]),
    "W_110_d330": (330, [3 * x for x in W_110]),
    "W_110_d440": (440, [4 * x for x in W_110]),
    "W_110_d550": (550, [5 * x for x in W_110]),
    "W_110_d660": (660, [6 * x for x in W_110]),
    "W_114_d114": (114, [1 * x for x in W_114]),
    "W_114_d228": (228, [2 * x for x in W_114]),
}

EXPECTED_DIMS: dict[str, tuple[int, int, int, int]] = {
    "60": (51, 51, 0, 844),
    "132": (111, 110, 1, 1120),
    "220": (179, 177, 2, 1694),
    "330": (289, 288, 1, 3566),
    "660": (579, 576, 3, 8758),
}

EXPECTED_LIFTS: list[tuple[int, int, int, bool]] = [
    (132, 0, 5, False),
    (220, 0, 3, False),
    (220, 1, 3, False),
    (330, 0, 2, False),
]

# B13-R9.1 exact directory inventory (flat bundle: zero subdirectories permitted)
PINNED_DIRS: frozenset[str] = frozenset()

# B13-R7 trust-root byte pins for EVERY file except verify.py and SHA256SUMS.txt
PINNED_FILE_SHA256: dict[str, str] = {
    'B2-SYMMETRY-AND-EXTINCTION.md': '5672f1270f6fa6f669cf47eb5e274ad96879320971df2a738d0e3cd96ca5e89f',
    'E4-E5-REPAIR-LOG.md': 'fc046e7fd0c5eab44e48883164501edcb8b9bd7c22af1f4b5a3b1bdbdde40f4d',
    'FINDINGS-CLOSURE.md': '30ed2c4f3a67f7d7396fce19b0c62e1e2e754b6299b169d3498a8b6e115d654a',
    'LICENSE-CC-BY-4.0.txt': 'f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27',
    'P2-PROOF-v0.md': 'e6cc4072a8619ac1fc6621263d83b64b0e6c1100a46241839fe95364704dde93',
    'PREREG-EXTINCTION-PREDICTIONS.md': 'f64cce688f8ef26fdeb3fc975aaf37bcd1b8d39a22ceff31471c7e4bdaba81b2',
    'PREREG-EXTINCTION-PREDICTIONS.sha256': '1780c672ba587b0800bcbdee9abe9128ec07ec912493634cfee3a896e32695af',
    'README.md': 'b1ffa30526e83dfe82d54d066cc97fe8bed3303d8d6991ebdf0a78f63308a146',
    'UNIFIED-THEOREM-SIDE-REVIEW.md': '655a74e1ebed94ee6c93b348259b7c190ea3a2ca9fddba120e8308e57c65ea9a',
    'binrank_result.json': '8041106caf83a4568aa6cd6ae7c27d8ced21359fc2d2b2ecc253f4edc12ae887',
    'binrank_verify.out': 'b5d6642534e3ed18fb6c86d7fc657114ccacdfb9747a843829ef6b8a4eabb131',
    'binrank_verify.py': '8c27c66c37ebf83d0f7590af8fd5fbce52d7113fb66acf6a22031b51d9debdec',
    'cert_2w110_in_S110.json': '1ef9e62b05bfadf89da9425d021494c7585946d890ed306db00f020b3de61201',
    'dual_f2_certificates.json': '1f223bf4fa91cf37ff8a81b8d7df9002774c1e26dc3253de5c8e234a8b0825ef',
    'handcheck_lib.py': '5d3118ebd0557574d09abd04b620f5f29023c488023725062bc637e89e68a05c',
    'p2_controls.out': 'e83dd37342c47640c0b2da28c7bc61b7bc503ba42b580dabb269ee063cf92d1f',
    'p2_controls.py': 'e178334e6f8a2d6368c76a4e3327a309a669cea77fb843d5e5f1e0ff4045e434',
    'p2_dims.py': 'edc6f4e95e21d2e6ec2699bd869d38a50cc2604702847b518f4f55189065a950',
    'p2_dims_3_60.out': '10400823734734ac9011498c177e8c783a09415e2c26a0d9d95f60277b9d0fa5',
    'p2_dims_61_130.out': '113ecd192c236a5f63e7d446da4a1af17c36e68bed2949449eacf1008eb2fad0',
    'p660_exact_certificates.json': '1b5744f36d89238481e01a5bf27e090f52dfe0043522feb9ba2a303b77a23ca7',
    'verify_e1_e5_exact.out': '1b40176443249a17483b79a6f4257c04ae631e1c4fd002871ab851121e665882',
    'verify_e1_e5_exact.py': 'a9920b40e3677f608a263e0d71b38422f1738d5945cc5821de35ed6cc286e638',
    'verify_side_review.py': 'bc29dba950f13f598e80b6388a71492c39741610fa4fc40ed706fadcdefbe5a7',
}

EXPECTED_SEALED_FILES: frozenset[str] = frozenset(PINNED_FILE_SHA256.keys()) | {"verify.py"}


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def _euler_phi(n: int) -> int:
    return sum(1 for t in range(1, n + 1) if math.gcd(t, n) == 1)


def walk_regular_tree(
    root: Path,
    *,
    reject_symlinks: bool = True,
    reject_nonregular: bool = True,
    reject_hardlinks: bool = True,
    reject_pycache_dirs: bool = True,
) -> tuple[bool, list[str], list[str], str]:
    """Walk root via os.walk(followlinks=False) + os.lstat downward (B13-R9)."""
    root_str = str(root)
    try:
        st_root = os.stat(root_str)
    except OSError as exc:
        return False, [], [], f"GCY-CTRL-NONREGULAR: cannot stat bundle root: {exc}"
    if not stat.S_ISDIR(st_root.st_mode):
        return False, [], [], "GCY-CTRL-NONREGULAR: bundle root is not a directory"

    rel_dirs: list[str] = []
    rel_files: list[str] = []
    for dirpath, dns, fns in os.walk(root_str, followlinks=False):
        dns.sort()
        fns.sort()
        keep_dirs: list[str] = []
        for dname in dns:
            dp = os.path.join(dirpath, dname)
            rel = os.path.relpath(dp, root_str).replace(os.sep, "/")
            st = os.lstat(dp)
            if stat.S_ISLNK(st.st_mode) or os.path.islink(dp):
                if reject_symlinks:
                    return False, [], [], f"GCY-CTRL-SYMLINK: symlinked directory rejected: {rel}"
                continue
            if not stat.S_ISDIR(st.st_mode):
                if reject_nonregular:
                    return False, [], [], f"GCY-CTRL-NONREGULAR: non-directory entry rejected: {rel}"
                continue
            if reject_pycache_dirs and dname == "__pycache__":
                return False, [], [], f"GCY-CTRL-FSSHAPE: forbidden __pycache__ directory rejected: {rel}"
            rel_dirs.append(rel)
            keep_dirs.append(dname)
        dns[:] = keep_dirs

        for fname in fns:
            fp = os.path.join(dirpath, fname)
            rel = os.path.relpath(fp, root_str).replace(os.sep, "/")
            st = os.lstat(fp)
            if stat.S_ISLNK(st.st_mode) or os.path.islink(fp):
                if reject_symlinks:
                    return False, [], [], f"GCY-CTRL-SYMLINK: symlinked file rejected: {rel}"
                continue
            if not stat.S_ISREG(st.st_mode):
                if reject_nonregular:
                    return False, [], [], f"GCY-CTRL-NONREGULAR: non-regular file rejected: {rel}"
                continue
            if reject_hardlinks and st.st_nlink != 1:
                return False, [], [], f"GCY-CTRL-HARDLINK: multiply-linked regular file (st_nlink={st.st_nlink}) rejected: {rel}"
            rel_files.append(rel)

    return True, sorted(rel_dirs), sorted(rel_files), "ok"


def snapshot_tree(root: Path) -> tuple[tuple[str, ...], dict[str, tuple[int, str]]]:
    ok_w, rel_dirs, rel_files, err_w = walk_regular_tree(root)
    require(ok_w, f"Snapshot tree walk failed: {err_w}")
    files_snap: dict[str, tuple[int, str]] = {}
    for rel in rel_files:
        raw = (root / rel).read_bytes()
        files_snap[rel] = (len(raw), hashlib.sha256(raw).hexdigest())
    return (tuple(rel_dirs), files_snap)


def parse_sha256sums_strict(raw_bytes: bytes, *, strict_manifest: bool = True) -> tuple[bool, dict[str, str], str]:
    """Parse SHA256SUMS.txt enforcing B13-R10.3 canonical manifest grammar."""
    if strict_manifest:
        if b"\r" in raw_bytes:
            return False, {}, "GCY-CTRL-MANIFEST: CR/CRLF prohibited in SHA256SUMS.txt"
        if not raw_bytes or not raw_bytes.endswith(b"\n"):
            return False, {}, "GCY-CTRL-MANIFEST: SHA256SUMS.txt must be non-empty and LF-terminated"
        try:
            text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            return False, {}, f"GCY-CTRL-MANIFEST: invalid UTF-8 in SHA256SUMS.txt: {exc}"
        raw_lines = text[:-1].split("\n")
        listed: dict[str, str] = {}
        order: list[str] = []
        for lineno, raw_line in enumerate(raw_lines, 1):
            if not raw_line:
                return False, {}, f"GCY-CTRL-MANIFEST: SHA256SUMS.txt:{lineno}: blank line prohibited"
            if "\t" in raw_line:
                return False, {}, f"GCY-CTRL-MANIFEST: SHA256SUMS.txt:{lineno}: tab character prohibited"
            m = MANIFEST_LINE_RE.fullmatch(raw_line)
            if not m:
                return False, {}, f"GCY-CTRL-MANIFEST: SHA256SUMS.txt:{lineno}: must match '^[0-9a-f]{{64}}  <path>$'"
            h, rel = m.group(1), m.group(2)
            if rel != rel.strip() or rel.startswith((" ", "*", "./", "/")) or rel.endswith((" ", "\t")):
                return False, {}, f"GCY-CTRL-MANIFEST: SHA256SUMS.txt:{lineno}: non-canonical path {rel!r}"
            if ".." in rel.split("/") or "\\" in rel or "//" in rel:
                return False, {}, f"GCY-CTRL-MANIFEST: SHA256SUMS.txt:{lineno}: invalid path segment {rel!r}"
            if rel == "SHA256SUMS.txt":
                return False, {}, f"GCY-CTRL-MANIFEST: SHA256SUMS.txt:{lineno}: must not list itself"
            if rel in listed:
                return False, {}, f"GCY-CTRL-MANIFEST: SHA256SUMS.txt:{lineno}: duplicate entry {rel!r}"
            listed[rel] = h
            order.append(rel)
        if order != sorted(order):
            return False, {}, "GCY-CTRL-MANIFEST: SHA256SUMS.txt entries are not strictly sorted"
        return True, listed, "ok"

    # Non-strict parser used ONLY by isolated R2 kill-test OFF branch
    listed_loose: dict[str, str] = {}
    for lineno, raw_line in enumerate(raw_bytes.decode("utf-8").splitlines(), 1):
        s = raw_line.strip()
        if not s:
            return False, {}, f"SHA256SUMS.txt:{lineno}: blank line"
        parts = s.split(None, 1)
        if len(parts) != 2:
            return False, {}, f"SHA256SUMS.txt:{lineno}: malformed line"
        h, rel = parts[0].lower(), parts[1].strip().lstrip("*")
        if rel.startswith("./"):
            rel = rel[2:]
        if not HEX64_RE.fullmatch(h):
            return False, {}, f"SHA256SUMS.txt:{lineno}: invalid hex"
        listed_loose[rel] = h
    return True, listed_loose, "ok"


def verify_trust_root(
    root: Path,
    *,
    expected_digests: dict[str, str] = PINNED_FILE_SHA256,
    expected_dirs: frozenset[str] = PINNED_DIRS,
    enforce_pins: bool = True,
    check_inventory: bool = True,
    check_dirs: bool = True,
    reject_symlinks: bool = True,
    reject_nonregular: bool = True,
    reject_hardlinks: bool = True,
    strict_manifest: bool = True,
) -> tuple[bool, str]:
    ok_w, rel_dirs, rel_files, err_w = walk_regular_tree(
        root,
        reject_symlinks=reject_symlinks,
        reject_nonregular=reject_nonregular,
        reject_hardlinks=reject_hardlinks,
        reject_pycache_dirs=check_dirs,
    )
    if not ok_w:
        return False, err_w

    if check_dirs:
        actual_dirs = set(rel_dirs)
        exp_d = set(expected_dirs)
        if actual_dirs != exp_d:
            return False, f"GCY-CTRL-FSSHAPE: directory inventory mismatch missing={sorted(exp_d - actual_dirs)} extra={sorted(actual_dirs - exp_d)}"

    for rel in rel_files:
        if rel.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/"):
            return False, f"GCY-CTRL-BYTECODE: forbidden bytecode/cache artifact: {rel}"

    actual_non_meta = {r for r in rel_files if r not in ("verify.py", "SHA256SUMS.txt")}
    exp_set = set(expected_digests.keys())
    if check_inventory and actual_non_meta != exp_set:
        return False, f"GCY-CTRL-INVENTORY: file inventory mismatch missing={sorted(exp_set - actual_non_meta)} extra={sorted(actual_non_meta - exp_set)}"

    if enforce_pins:
        for rel, exp_sha in sorted(expected_digests.items()):
            got_sha = hashlib.sha256((root / rel).read_bytes()).hexdigest()
            if got_sha != exp_sha:
                return False, f"GCY-CTRL-BYTE-PIN: SHA-256 mismatch on {rel} (got {got_sha}, expected {exp_sha})"

    sums_p = root / "SHA256SUMS.txt"
    if not sums_p.is_file():
        return False, "SHA256SUMS.txt missing"
    ok_m, listed, err_m = parse_sha256sums_strict(sums_p.read_bytes(), strict_manifest=strict_manifest)
    if not ok_m:
        return False, err_m

    if check_inventory and set(listed.keys()) != EXPECTED_SEALED_FILES:
        return False, (
            f"SHA256SUMS.txt inventory mismatch missing={sorted(EXPECTED_SEALED_FILES - set(listed))} "
            f"extra={sorted(set(listed) - EXPECTED_SEALED_FILES)}"
        )
    if enforce_pins:
        for rel, exp_h in sorted(listed.items()):
            got_h = hashlib.sha256((root / rel).read_bytes()).hexdigest()
            if got_h != exp_h:
                return False, f"SHA256SUMS.txt hash mismatch on {rel}"

    return True, f"{len(expected_digests)}/{len(expected_digests)} trust-root byte pins, {len(listed)}/{len(listed)} SHA256SUMS, {len(expected_dirs)} dirs verified"


def check_ast_zero_assert(root: Path) -> int:
    count = 0
    for p in sorted(root.iterdir()):
        if p.is_file() and p.suffix == ".py":
            tree = ast.parse(p.read_text(encoding="utf-8"), filename=p.name)
            bad_lines = sorted(node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert))
            require(not bad_lines, f"AST assert found in {p.name} at lines {bad_lines}")
            count += 1
    return count


def loads_strict_json(raw_text: str, *, label: str, reject_duplicates: bool = True) -> Any:
    def _no_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise VerificationError(f"{label}: duplicate JSON key {k!r}")
            out[k] = v
        return out

    def _no_const(tok: str) -> Any:
        raise VerificationError(f"{label}: non-standard JSON constant {tok!r}")

    if reject_duplicates:
        return json.loads(raw_text, object_pairs_hook=_no_dups, parse_constant=_no_const)
    return json.loads(raw_text, parse_constant=_no_const)


def _check_forbidden_keys(node: Any, label: str) -> None:
    if isinstance(node, dict):
        for k, v in node.items():
            if k in FORBIDDEN_TRUST_KEYS:
                raise VerificationError(f"{label}: forbidden trust-hole key {k!r}")
            _check_forbidden_keys(v, label)
    elif isinstance(node, list):
        for item in node:
            _check_forbidden_keys(item, label)


def _req_exact_keys(obj: Any, expected: set[str], label: str) -> None:
    require(isinstance(obj, dict), f"{label}: expected JSON object")
    actual = set(obj.keys())
    require(actual == expected, f"{label}: key mismatch missing={sorted(expected - actual)} extra={sorted(actual - expected)}")


def _req_int(val: Any, label: str, *, nonneg: bool = False, min_val: int | None = None, max_val: int | None = None) -> None:
    require(type(val) is int, f"{label}: expected exact int, got {type(val).__name__}({val!r})")
    if nonneg:
        require(val >= 0, f"{label}: expected non-negative int, got {val}")
    if min_val is not None:
        require(val >= min_val, f"{label}: expected >= {min_val}, got {val}")
    if max_val is not None:
        require(val <= max_val, f"{label}: expected <= {max_val}, got {val}")


def _req_int_list(val: Any, label: str, *, exact_len: int | None = None, min_val: int | None = None, max_val: int | None = None, strictly_inc: bool = False) -> None:
    require(isinstance(val, list), f"{label}: expected list")
    if exact_len is not None:
        require(len(val) == exact_len, f"{label}: expected length {exact_len}, got {len(val)}")
    prev: int | None = None
    for idx, x in enumerate(val):
        _req_int(x, f"{label}[{idx}]", min_val=min_val, max_val=max_val)
        if strictly_inc and prev is not None:
            require(x > prev, f"{label}[{idx}]: not strictly increasing ({prev} -> {x})")
        prev = x


def _req_cert_terms(terms: Any, d: int, label: str, *, expected_len: int, expected_max_abs: int) -> None:
    require(isinstance(terms, list) and len(terms) == expected_len and expected_len > 0, f"{label}: bad terms length")
    max_abs = 0
    for idx, item in enumerate(terms):
        require(isinstance(item, list) and len(item) == 2, f"{label}[{idx}]: expected [coeff, tuple]")
        coeff, tup = item
        _req_int(coeff, f"{label}[{idx}][0]")
        require(coeff != 0, f"{label}[{idx}][0]: zero coefficient prohibited")
        if abs(coeff) > max_abs:
            max_abs = abs(coeff)
        require(isinstance(tup, list) and len(tup) >= 1, f"{label}[{idx}][1]: expected non-empty residue list")
        _req_int_list(tup, f"{label}[{idx}][1]", min_val=1, max_val=d - 1)
    require(max_abs == expected_max_abs, f"{label}: max_abs_coeff {max_abs} != {expected_max_abs}")


def _req_inv_factors(obj: Any, expected: dict[str, int], label: str, *, enforce_closed: bool, enforce_types: bool) -> None:
    if enforce_closed:
        _req_exact_keys(obj, set(expected.keys()), label)
    if enforce_types:
        require(isinstance(obj, dict), f"{label}: expected dict")
        for k, exp_v in expected.items():
            require(k in obj, f"{label}: missing key {k!r}")
            _req_int(obj[k], f"{label}[{k}]", min_val=1)
            require(obj[k] == exp_v, f"{label}[{k}] == {obj[k]} != {exp_v}")


def validate_json_schemas(
    binrank: Any,
    cert2w: Any,
    duals: Any,
    p660: Any,
    *,
    enforce_closed: bool = True,
    enforce_types: bool = True,
) -> list[str]:
    errs: list[str] = []
    try:
        for obj, lbl in (
            (binrank, "binrank_result.json"),
            (cert2w, "cert_2w110_in_S110.json"),
            (duals, "dual_f2_certificates.json"),
            (p660, "p660_exact_certificates.json"),
        ):
            _check_forbidden_keys(obj, lbl)

        # 1. binrank_result.json
        if enforce_closed:
            _req_exact_keys(binrank, {"dims", "rank_aug", "inherited_dim", "primitive_dim", "rank_after_u", "planted_caught"}, "binrank_result.json")
            _req_exact_keys(binrank["dims"], set(EXPECTED_DIMS.keys()), "binrank_result.json.dims")
            for k, rec in binrank["dims"].items():
                _req_exact_keys(rec, {"rQ", "r2", "dimT", "ngens"}, f"binrank_result.json.dims[{k}]")
        if enforce_types:
            for k, (rq, r2, dt, ng) in EXPECTED_DIMS.items():
                rec = binrank["dims"][k]
                for fld, expv in (("rQ", rq), ("r2", r2), ("dimT", dt), ("ngens", ng)):
                    _req_int(rec[fld], f"binrank_result.json.dims[{k}].{fld}", nonneg=True)
                    require(rec[fld] == expv, f"binrank_result.json.dims[{k}].{fld} != {expv}")
                require(rec["rQ"] - rec["r2"] == rec["dimT"], f"binrank_result.json.dims[{k}]: rQ - r2 != dimT")
            for fld, expv in (("rank_aug", 578), ("inherited_dim", 2), ("primitive_dim", 1), ("rank_after_u", 579)):
                _req_int(binrank[fld], f"binrank_result.json.{fld}", nonneg=True)
                require(binrank[fld] == expv, f"binrank_result.json.{fld} != {expv}")
            require(
                type(binrank["planted_caught"]) is str and binrank["planted_caught"] == "5/5",
                "binrank_result.json planted_caught != '5/5'",
            )

        # 2. cert_2w110_in_S110.json
        if enforce_closed:
            _req_exact_keys(cert2w, {"d", "target", "multiplier", "num_terms", "max_abs_coeff", "terms"}, "cert_2w110_in_S110.json")
        if enforce_types:
            _req_int(cert2w["d"], "cert_2w110_in_S110.json.d", min_val=110, max_val=110)
            _req_int(cert2w["multiplier"], "cert_2w110_in_S110.json.multiplier", min_val=2, max_val=2)
            _req_int(cert2w["num_terms"], "cert_2w110_in_S110.json.num_terms", min_val=33, max_val=33)
            _req_int(cert2w["max_abs_coeff"], "cert_2w110_in_S110.json.max_abs_coeff", min_val=2, max_val=2)
            _req_int_list(cert2w["target"], "cert_2w110_in_S110.json.target", exact_len=6, min_val=1, max_val=109)
            require(cert2w["target"] == W_110, f"cert_2w110_in_S110.json.target != {W_110}")
            _req_cert_terms(
                cert2w["terms"], 110, "cert_2w110_in_S110.json.terms",
                expected_len=cert2w["num_terms"], expected_max_abs=cert2w["max_abs_coeff"],
            )

        # 3. dual_f2_certificates.json
        if enforce_closed:
            _req_exact_keys(duals, set(EXPECTED_DUAL_TARGETS.keys()), "dual_f2_certificates.json")
            for name, rec in duals.items():
                _req_exact_keys(rec, {"d", "target", "phi_1based_ones", "num_ones", "dual_dim", "f2_rank"}, f"dual_f2_certificates.json[{name}]")
        if enforce_types:
            for name, (exp_d, exp_tgt) in EXPECTED_DUAL_TARGETS.items():
                rec = duals[name]
                _req_int(rec["d"], f"dual_f2_certificates.json[{name}].d", min_val=exp_d, max_val=exp_d)
                _req_int(rec["num_ones"], f"dual_f2_certificates.json[{name}].num_ones", min_val=1)
                _req_int(rec["dual_dim"], f"dual_f2_certificates.json[{name}].dual_dim", min_val=1)
                _req_int(rec["f2_rank"], f"dual_f2_certificates.json[{name}].f2_rank", min_val=1)
                require(
                    rec["f2_rank"] + rec["dual_dim"] == exp_d - 1,
                    f"dual_f2_certificates.json[{name}]: f2_rank + dual_dim != {exp_d - 1}",
                )
                _req_int_list(rec["target"], f"dual_f2_certificates.json[{name}].target", exact_len=len(exp_tgt), min_val=1, max_val=exp_d - 1)
                require(rec["target"] == exp_tgt, f"dual_f2_certificates.json[{name}].target != {exp_tgt}")
                _req_int_list(
                    rec["phi_1based_ones"],
                    f"dual_f2_certificates.json[{name}].phi_1based_ones",
                    exact_len=rec["num_ones"],
                    min_val=1,
                    max_val=exp_d - 1,
                    strictly_inc=True,
                )

        # 4. p660_exact_certificates.json (fully recursive closed nested schema)
        if enforce_closed:
            _req_exact_keys(
                p660,
                {
                    "schema_version", "target_d", "maximal_proper_divisors",
                    "small_degree_triviality", "target_L660", "sources",
                    "lift_audit_in_L660", "primitive_class_P660",
                },
                "p660_exact_certificates.json",
            )
            _req_exact_keys(p660["small_degree_triviality"], {"2", "3"}, "p660.small_degree_triviality")
            for sd in ("2", "3"):
                _req_exact_keys(p660["small_degree_triviality"][sd], {"rk_S", "rk_L", "T_L"}, f"p660.small_degree_triviality[{sd}]")
            _req_exact_keys(p660["sources"], {"60", "132", "220", "330"}, "p660.sources")
            for sk in ("60", "132", "220", "330"):
                srec = p660["sources"][sk]
                _req_exact_keys(
                    srec,
                    {
                        "d", "lift_multiplier", "rk_S", "rk_L", "T_L_invariant_factors",
                        "torsion_dim_f2", "post_adjoin_rk", "post_adjoin_T", "torsion_basis",
                    },
                    f"p660.sources[{sk}]",
                )
                require(isinstance(srec["torsion_basis"], list), f"p660.sources[{sk}].torsion_basis: expected list")
                for bidx, entry in enumerate(srec["torsion_basis"]):
                    _req_exact_keys(
                        entry,
                        {
                            "index", "vector", "upper_cert_2v_in_Lq", "upper_cert_num_terms",
                            "upper_cert_max_abs_coeff", "lower_cert_f2_dual_1based_ones", "lower_cert_num_ones",
                        },
                        f"p660.sources[{sk}].torsion_basis[{bidx}]",
                    )
            require(isinstance(p660["lift_audit_in_L660"], list), "p660.lift_audit_in_L660: expected list")
            for lidx, lrec in enumerate(p660["lift_audit_in_L660"]):
                _req_exact_keys(
                    lrec,
                    {"source_q", "source_basis_index", "multiplier", "extinguished_in_L660"},
                    f"p660.lift_audit_in_L660[{lidx}]",
                )
            _req_exact_keys(
                p660["target_L660"],
                {
                    "rk_S", "T_S_invariant_factors", "rk_L", "T_L_invariant_factors",
                    "rk_after_proper_divisor_lifts", "T_after_proper_divisor_lifts_P660",
                    "inherited_subspace_dim_f2", "primitive_quotient_P660_dim_f2",
                    "rk_after_adjoining_u_prim", "T_after_adjoining_u_prim",
                },
                "p660.target_L660",
            )
            _req_exact_keys(
                p660["primitive_class_P660"],
                {
                    "u_prim_vector", "u_prim_nonzero_entries", "upper_cert_2u_in_L660",
                    "upper_cert_num_terms", "upper_cert_max_abs_coeff",
                    "lower_cert_f2_dual_1based_ones", "lower_cert_num_ones",
                },
                "p660.primitive_class_P660",
            )

        if enforce_types:
            require(
                type(p660["schema_version"]) is str and p660["schema_version"] == "hodge-v4-p660-exact-1",
                f"p660.schema_version unexpected: {p660['schema_version']!r}",
            )
            _req_int(p660["target_d"], "p660.target_d", min_val=660, max_val=660)
            _req_int_list(p660["maximal_proper_divisors"], "p660.maximal_proper_divisors", exact_len=4, min_val=2, max_val=659, strictly_inc=True)
            require(p660["maximal_proper_divisors"] == [60, 132, 220, 330], "p660.maximal_proper_divisors != [60, 132, 220, 330]")

            for sd in ("2", "3"):
                tr = p660["small_degree_triviality"][sd]
                _req_int(tr["rk_S"], f"p660.small_degree_triviality[{sd}].rk_S", min_val=1, max_val=1)
                _req_int(tr["rk_L"], f"p660.small_degree_triviality[{sd}].rk_L", min_val=1, max_val=1)
                _req_inv_factors(tr["T_L"], {}, f"p660.small_degree_triviality[{sd}].T_L", enforce_closed=enforce_closed, enforce_types=True)

            for sk in ("60", "132", "220", "330"):
                q = int(sk)
                exp_rq, _, exp_dt, _ = EXPECTED_DIMS[sk]
                srec = p660["sources"][sk]
                _req_int(srec["d"], f"p660.sources[{sk}].d", min_val=q, max_val=q)
                _req_int(srec["lift_multiplier"], f"p660.sources[{sk}].lift_multiplier", min_val=660 // q, max_val=660 // q)
                _req_int(srec["rk_S"], f"p660.sources[{sk}].rk_S", min_val=exp_rq, max_val=exp_rq)
                _req_int(srec["rk_L"], f"p660.sources[{sk}].rk_L", min_val=exp_rq, max_val=exp_rq)
                _req_int(srec["post_adjoin_rk"], f"p660.sources[{sk}].post_adjoin_rk", min_val=exp_rq, max_val=exp_rq)
                _req_int(srec["torsion_dim_f2"], f"p660.sources[{sk}].torsion_dim_f2", min_val=exp_dt, max_val=exp_dt)
                exp_inv = {"2": exp_dt} if exp_dt > 0 else {}
                _req_inv_factors(srec["T_L_invariant_factors"], exp_inv, f"p660.sources[{sk}].T_L_invariant_factors", enforce_closed=enforce_closed, enforce_types=True)
                _req_inv_factors(srec["post_adjoin_T"], {}, f"p660.sources[{sk}].post_adjoin_T", enforce_closed=enforce_closed, enforce_types=True)
                basis = srec["torsion_basis"]
                require(isinstance(basis, list) and len(basis) == exp_dt, f"p660.sources[{sk}].torsion_basis length != {exp_dt}")
                for bidx, entry in enumerate(basis):
                    blbl = f"p660.sources[{sk}].torsion_basis[{bidx}]"
                    _req_int(entry["index"], f"{blbl}.index", min_val=bidx, max_val=bidx)
                    _req_int_list(entry["vector"], f"{blbl}.vector", exact_len=q - 1)
                    _req_int(entry["upper_cert_num_terms"], f"{blbl}.upper_cert_num_terms", min_val=1)
                    _req_int(entry["upper_cert_max_abs_coeff"], f"{blbl}.upper_cert_max_abs_coeff", min_val=1)
                    _req_cert_terms(
                        entry["upper_cert_2v_in_Lq"], q, f"{blbl}.upper_cert_2v_in_Lq",
                        expected_len=entry["upper_cert_num_terms"], expected_max_abs=entry["upper_cert_max_abs_coeff"],
                    )
                    _req_int(entry["lower_cert_num_ones"], f"{blbl}.lower_cert_num_ones", min_val=1)
                    _req_int_list(
                        entry["lower_cert_f2_dual_1based_ones"],
                        f"{blbl}.lower_cert_f2_dual_1based_ones",
                        exact_len=entry["lower_cert_num_ones"],
                        min_val=1,
                        max_val=q - 1,
                        strictly_inc=True,
                    )

            lifts = p660["lift_audit_in_L660"]
            require(isinstance(lifts, list) and len(lifts) == len(EXPECTED_LIFTS), "p660.lift_audit_in_L660 length != 4")
            for lidx, (eq, eidx, emult, eext) in enumerate(EXPECTED_LIFTS):
                lrec = lifts[lidx]
                llbl = f"p660.lift_audit_in_L660[{lidx}]"
                _req_int(lrec["source_q"], f"{llbl}.source_q", min_val=eq, max_val=eq)
                _req_int(lrec["source_basis_index"], f"{llbl}.source_basis_index", min_val=eidx, max_val=eidx)
                _req_int(lrec["multiplier"], f"{llbl}.multiplier", min_val=emult, max_val=emult)
                require(
                    type(lrec["extinguished_in_L660"]) is bool and lrec["extinguished_in_L660"] is eext,
                    f"{llbl}.extinguished_in_L660 != {eext!r}",
                )

            tl = p660["target_L660"]
            for fld in ("rk_S", "rk_L", "rk_after_proper_divisor_lifts", "rk_after_adjoining_u_prim"):
                _req_int(tl[fld], f"p660.target_L660.{fld}", min_val=579, max_val=579)
            _req_int(tl["inherited_subspace_dim_f2"], "p660.target_L660.inherited_subspace_dim_f2", min_val=2, max_val=2)
            _req_int(tl["primitive_quotient_P660_dim_f2"], "p660.target_L660.primitive_quotient_P660_dim_f2", min_val=1, max_val=1)
            _req_inv_factors(tl["T_S_invariant_factors"], {"2": 7}, "p660.target_L660.T_S_invariant_factors", enforce_closed=enforce_closed, enforce_types=True)
            _req_inv_factors(tl["T_L_invariant_factors"], {"2": 3}, "p660.target_L660.T_L_invariant_factors", enforce_closed=enforce_closed, enforce_types=True)
            _req_inv_factors(tl["T_after_proper_divisor_lifts_P660"], {"2": 1}, "p660.target_L660.T_after_proper_divisor_lifts_P660", enforce_closed=enforce_closed, enforce_types=True)
            _req_inv_factors(tl["T_after_adjoining_u_prim"], {}, "p660.target_L660.T_after_adjoining_u_prim", enforce_closed=enforce_closed, enforce_types=True)

            prim = p660["primitive_class_P660"]
            _req_int_list(prim["u_prim_vector"], "p660.primitive_class_P660.u_prim_vector", exact_len=659)
            nz_entries = prim["u_prim_nonzero_entries"]
            require(isinstance(nz_entries, list), "p660.primitive_class_P660.u_prim_nonzero_entries: expected list")
            for nidx, pair in enumerate(nz_entries):
                require(isinstance(pair, list) and len(pair) == 2, f"p660.u_prim_nonzero_entries[{nidx}]: expected [pos, val]")
                _req_int(pair[0], f"p660.u_prim_nonzero_entries[{nidx}][0]", min_val=1, max_val=659)
                _req_int(pair[1], f"p660.u_prim_nonzero_entries[{nidx}][1]")
                require(pair[1] != 0, f"p660.u_prim_nonzero_entries[{nidx}][1]: zero entry")
            expected_nz = [[j + 1, c] for j, c in enumerate(prim["u_prim_vector"]) if c != 0]
            require(nz_entries == expected_nz, "p660.primitive_class_P660.u_prim_nonzero_entries does not match u_prim_vector")
            _req_int(prim["upper_cert_num_terms"], "p660.primitive_class_P660.upper_cert_num_terms", min_val=342, max_val=342)
            _req_int(prim["upper_cert_max_abs_coeff"], "p660.primitive_class_P660.upper_cert_max_abs_coeff", min_val=16, max_val=16)
            _req_cert_terms(
                prim["upper_cert_2u_in_L660"], 660, "p660.primitive_class_P660.upper_cert_2u_in_L660",
                expected_len=prim["upper_cert_num_terms"], expected_max_abs=prim["upper_cert_max_abs_coeff"],
            )
            _req_int(prim["lower_cert_num_ones"], "p660.primitive_class_P660.lower_cert_num_ones", min_val=16, max_val=16)
            _req_int_list(
                prim["lower_cert_f2_dual_1based_ones"],
                "p660.primitive_class_P660.lower_cert_f2_dual_1based_ones",
                exact_len=prim["lower_cert_num_ones"],
                min_val=1,
                max_val=659,
                strictly_inc=True,
            )
    except VerificationError as exc:
        errs.append(str(exc))
    return errs


def _match_line(pattern: str, line: str, label: str) -> re.Match[str]:
    m = re.fullmatch(pattern, line)
    if not m:
        raise VerificationError(f"{label}: line failed strict anchored grammar: {line!r}")
    return m


def _format_inv_dict(inv: dict[str, int]) -> str:
    if not inv:
        return "{}"
    return "{" + ", ".join(f"{int(k)}: {v}" for k, v in sorted(inv.items(), key=lambda kv: int(kv[0]))) + "}"


def validate_out_logs(
    logs: dict[str, str],
    binrank: dict[str, Any],
    p660: dict[str, Any],
    *,
    p660_bytes: int | None = None,
    enforce: bool = True,
) -> list[str]:
    """Full-line anchored archived .out log grammar & field-by-field JSON parity (HODGE-R15-02, B13-R10.5)."""
    if not enforce:
        return []
    errs: list[str] = []

    expected_files = ("binrank_verify.out", "p2_controls.out", "p2_dims_3_60.out", "p2_dims_61_130.out", "verify_e1_e5_exact.out")
    for fn in expected_files:
        if fn not in logs:
            errs.append(f"Missing archived log: {fn}")
            return errs
        if "\r" in logs[fn]:
            errs.append(f"{fn}: CR/CRLF line endings prohibited")
        for idx, ln in enumerate(logs[fn].split("\n"), 1):
            if BAD_DIAG_RE.search(ln):
                errs.append(f"{fn}:{idx}: forbidden diagnostic pattern in {ln!r}")

    try:
        # 1. binrank_verify.out (17 lines, full-line anchored + parity with binrank_result.json & p660)
        b_lines = logs["binrank_verify.out"].splitlines()
        require(len(b_lines) == 17, f"binrank_verify.out: line count {len(b_lines)} != 17")
        for idx, d in enumerate((60, 132, 220, 330, 660)):
            m = _match_line(
                r"\[d=(\d+)\] gens=(\d+) rQ=(\d+) \(P2; big-prime ranks agree\) r2=(\d+) dimT=(\d+)",
                b_lines[idx],
                f"binrank_verify.out:{idx + 1}",
            )
            ld, lgens, lrq, lr2, ldt = (int(m.group(i)) for i in range(1, 6))
            require(ld == d, f"binrank_verify.out:{idx + 1}: d={ld} != {d}")
            jrec = binrank["dims"][str(d)]
            require(
                (lgens, lrq, lr2, ldt) == (jrec["ngens"], jrec["rQ"], jrec["r2"], jrec["dimT"]),
                f"binrank_verify.out:{idx + 1}: fields {(lgens, lrq, lr2, ldt)} != JSON {(jrec['ngens'], jrec['rQ'], jrec['r2'], jrec['dimT'])}",
            )
            require(lrq - lr2 == ldt, f"binrank_verify.out:{idx + 1}: rQ - r2 != dimT")
        for idx, q in enumerate((60, 132, 220, 330)):
            m = _match_line(
                r"\[q=(\d+)\] listed basis (\d+) vectors: in L\^sat, independent mod L, complete \(rank_F2 (\d+) = rQ\)",
                b_lines[5 + idx],
                f"binrank_verify.out:{6 + idx}",
            )
            lq, lnb, lrf2 = int(m.group(1)), int(m.group(2)), int(m.group(3))
            require(lq == q, f"binrank_verify.out:{6 + idx}: q={lq} != {q}")
            require(lnb == len(p660["sources"][str(q)]["torsion_basis"]) == binrank["dims"][str(q)]["dimT"], f"binrank_verify.out:{6 + idx}: basis count mismatch")
            require(lrf2 == binrank["dims"][str(q)]["rQ"] == p660["sources"][str(q)]["rk_L"], f"binrank_verify.out:{6 + idx}: rank_F2 != rQ")
        m10 = _match_line(
            r"\[660\] rank_F2\(L660 \+ all (\d+) source lifts\) = (\d+); inherited dim = (\d+); primitive dim = (\d+)",
            b_lines[9],
            "binrank_verify.out:10",
        )
        require(int(m10.group(1)) == len(p660["lift_audit_in_L660"]), "binrank_verify.out:10: lift count mismatch")
        require(int(m10.group(2)) == binrank["rank_aug"], "binrank_verify.out:10: rank_aug mismatch vs JSON")
        require(int(m10.group(3)) == binrank["inherited_dim"] == p660["target_L660"]["inherited_subspace_dim_f2"], "binrank_verify.out:10: inherited_dim mismatch")
        require(int(m10.group(4)) == binrank["primitive_dim"] == p660["target_L660"]["primitive_quotient_P660_dim_f2"], "binrank_verify.out:10: primitive_dim mismatch")
        m11 = _match_line(
            r"\[660\] u_prim in L\^sat, independent of L660\+all lifts, and exhausts the quotient \(rank (\d+) = rQ\)",
            b_lines[10],
            "binrank_verify.out:11",
        )
        require(int(m11.group(1)) == binrank["rank_after_u"] == binrank["dims"]["660"]["rQ"] == p660["target_L660"]["rk_after_adjoining_u_prim"], "binrank_verify.out:11: rank_after_u mismatch")
        plant_patterns = (
            r"\[PLANT\] drop one q=220 basis vector -> incompleteness caught",
            r"\[PLANT\] perturb u_prim\[0\] -> leaves Q\.L caught",
            r"\[PLANT\] replace u_prim by 2\*u_prim -> no longer primitive caught",
            r"\[PLANT\] false claim dimT\(660\)=4 -> rejected",
            r"\[PLANT\] drop generators touching 110/220 -> rank change caught",
        )
        for pidx, pat in enumerate(plant_patterns):
            _match_line(pat, b_lines[11 + pidx], f"binrank_verify.out:{12 + pidx}")
        require(binrank["planted_caught"] == "5/5", "binrank_verify.out: planted_caught mismatch")
        _match_line(r"ALL_BINRANK_CHECKS_PASS", b_lines[16], "binrank_verify.out:17")

        # 2. p2_controls.out (6 lines)
        c_lines = logs["p2_controls.out"].splitlines()
        require(len(c_lines) == 6, f"p2_controls.out: line count {len(c_lines)} != 6")
        for idx, d in enumerate((35, 55, 110)):
            m = _match_line(
                r"C1 d=(\d+): non-weight tuple \(\d+, \d+, \d+, \d+\) leaves Q\.S~: True",
                c_lines[idx],
                f"p2_controls.out:{idx + 1}",
            )
            require(int(m.group(1)) == d, f"p2_controls.out:{idx + 1}: expected d={d}")
        _match_line(r"C2 d=14: g in Ann\(S~\) True, g in twist span True", c_lines[3], "p2_controls.out:4")
        _match_line(r"C3 d=35: perturbed generator detected by a twist functional: True", c_lines[4], "p2_controls.out:5")
        _match_line(r"planted controls caught: 5/5", c_lines[5], "p2_controls.out:6")

        # 3 & 4. p2_dims_3_60.out (7 lines) and p2_dims_61_130.out (8 lines)
        for fn, exp_ds in (
            ("p2_dims_3_60.out", (10, 20, 30, 40, 50, 60)),
            ("p2_dims_61_130.out", (70, 80, 90, 100, 110, 120, 130)),
        ):
            d_lines = logs[fn].splitlines()
            require(len(d_lines) == len(exp_ds) + 1, f"{fn}: line count {len(d_lines)} != {len(exp_ds) + 1}")
            for idx, exp_d in enumerate(exp_ds):
                m = _match_line(
                    r"d=\s*(\d+) ann=\s*(\d+) phi/2=\s*(\d+) twistrank=\s*(\d+) twists_kill_S\+B=True P2=True #B2=(\d+)",
                    d_lines[idx],
                    f"{fn}:{idx + 1}",
                )
                ld, lann, lphi2, ltrk, lb2 = (int(m.group(i)) for i in range(1, 6))
                exp_phi2 = _euler_phi(exp_d) // 2
                require(
                    ld == exp_d and lann == exp_phi2 and lphi2 == exp_phi2 and ltrk == exp_phi2 and lb2 > 0,
                    f"{fn}:{idx + 1}: arithmetic mismatch d={ld} ann={lann} phi/2={lphi2} twistrank={ltrk} exp_phi/2={exp_phi2}",
                )
            _match_line(r"mismatches: 0", d_lines[-1], f"{fn}:{len(d_lines)}")

        # 5. verify_e1_e5_exact.out (66 lines, full-line anchored + parity with p660 & binrank)
        e_lines = logs["verify_e1_e5_exact.out"].splitlines()
        require(len(e_lines) == 66, f"verify_e1_e5_exact.out: line count {len(e_lines)} != 66")
        m_pre = _match_line(r"\[PASS\] PREREG SHA-256 verified \(pre-run\): ([0-9a-f]{64})", e_lines[0], "verify_e1_e5_exact.out:1")
        require(m_pre.group(1) == PREREG_EXPECTED_SHA256, "verify_e1_e5_exact.out:1: pre-run PREREG digest mismatch")
        require(e_lines[1] == "", "verify_e1_e5_exact.out:2: expected blank line")
        _match_line(r"=== TEST E1: DOUBLING SURVIVAL FOR 3p \(EXACT HNF \+ CYCLICITY CHECK\) ===", e_lines[2], "verify_e1_e5_exact.out:3")
        e1_spec = (
            (11, "{}", "True"), (13, "{}", "True"),
            (17, "{2: 1}", "False"), (19, "{2: 1}", "False"),
            (23, "{2: 1}", "False"), (29, "{2: 1}", "False"),
            (31, "{2: 1}", "False"), (37, "{2: 1}", "False"),
        )
        for idx, (p, t2d, ext) in enumerate(e1_spec):
            m = _match_line(
                r"  p=(\d+) \(\s*(\d+) ->\s*(\d+)\): T\(L_d\)=\{2: 1\} \(cyclic\) T\(L_2d\)=(\{.*?\}) \| HNF-extinguished=(True|False)",
                e_lines[3 + idx],
                f"verify_e1_e5_exact.out:{4 + idx}",
            )
            require(
                (int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4), m.group(5)) == (p, 3 * p, 6 * p, t2d, ext),
                f"verify_e1_e5_exact.out:{4 + idx}: E1 mismatch",
            )
        _match_line(r"\[PASS\] E1 verified in \d+\.\d{3}s \(all 4 preregistered p in \{23,29,31,37\} survive\)", e_lines[11], "verify_e1_e5_exact.out:12")
        require(e_lines[12] == "", "verify_e1_e5_exact.out:13: expected blank line")
        _match_line(r"=== TEST E2: DOUBLING SURVIVAL FOR 4p \(EXACT HNF \+ CYCLICITY CHECK\) ===", e_lines[13], "verify_e1_e5_exact.out:14")
        for idx, p in enumerate((11, 13, 17, 19)):
            m = _match_line(
                r"  p=(\d+) \(\s*(\d+) ->\s*(\d+)\): T\(L_d\)=\{2: 1\} \(cyclic\) T\(L_2d\)=\{2: 1\} \| HNF-extinguished=False",
                e_lines[14 + idx],
                f"verify_e1_e5_exact.out:{15 + idx}",
            )
            require((int(m.group(1)), int(m.group(2)), int(m.group(3))) == (p, 4 * p, 8 * p), f"verify_e1_e5_exact.out:{15 + idx}: E2 mismatch")
        _match_line(r"\[PASS\] E2 verified in \d+\.\d{3}s \(all 4 preregistered p in \{11,13,17,19\} survive\)", e_lines[18], "verify_e1_e5_exact.out:19")
        require(e_lines[19] == "", "verify_e1_e5_exact.out:20: expected blank line")
        _match_line(r"=== TEST E3: FULL SCAN d in \[121, 200\] ===", e_lines[20], "verify_e1_e5_exact.out:21")
        _match_line(
            r"\[PASS\] E3 d=121\.\.200 \(\d+\.\d{3}s\): KS_mismatches=0, rk_mismatches=0, non2_torsion=0 \| dist=\{\(\): 42, \(\(2, 1\),\): 36, \(\(2, 2\),\): 2\}",
            e_lines[21],
            "verify_e1_e5_exact.out:22",
        )
        require(e_lines[22] == "", "verify_e1_e5_exact.out:23: expected blank line")
        _match_line(r"=== TEST E4: EXACT HNF EXTINCTION SCAN \(RESTRICTED d=33\.\.60 k=2\.\.6 & FULL d=33\.\.95 k=2\.\.5\) ===", e_lines[23], "verify_e1_e5_exact.out:24")
        e4_spec = (
            (33, "33..60 (k=2..6)", "[2, 4, 6]"), (35, "33..60 (k=2..6)", "[]"),
            (39, "33..60 (k=2..6)", "[2, 4, 6]"), (44, "33..60 (k=2..6)", "[]"),
            (51, "33..60 (k=2..6)", "[]"), (52, "33..60 (k=2..6)", "[]"),
            (55, "33..60 (k=2..6)", "[]"), (57, "33..60 (k=2..6)", "[]"),
            (65, "61..95 (k=2..5)", "[]"), (68, "61..95 (k=2..5)", "[]"),
            (69, "61..95 (k=2..5)", "[]"), (70, "61..95 (k=2..5)", "[]"),
            (76, "61..95 (k=2..5)", "[]"), (77, "61..95 (k=2..5)", "[]"),
            (85, "61..95 (k=2..5)", "[]"), (87, "61..95 (k=2..5)", "[]"),
            (88, "61..95 (k=2..5)", "[]"), (91, "61..95 (k=2..5)", "[]"),
            (92, "61..95 (k=2..5)", "[]"), (93, "61..95 (k=2..5)", "[]"),
            (95, "61..95 (k=2..5)", "[]"),
        )
        for idx, (ed, escope, eext) in enumerate(e4_spec):
            m = _match_line(
                r"  d=(\d+) \[([^\]]+)\] T\(L_d\)=\{2: 1\} gen#0 pf=\[[0-9, ]+\]: HNF-extinguished at k=(\[[0-9, ]*\])",
                e_lines[24 + idx],
                f"verify_e1_e5_exact.out:{25 + idx}",
            )
            require((int(m.group(1)), m.group(2), m.group(3)) == (ed, escope, eext), f"verify_e1_e5_exact.out:{25 + idx}: E4 mismatch")
        _match_line(
            r"\[PASS\] E4 exact HNF verified in \d+\.\d{3}s: restricted \[33,60\] \(8 degrees, k=2\.\.6\) comp_only=\[\]; full \[33,95\] \(21 degrees, k=2\.\.5, noncyclic=\[\]\) comp_only=\[\]",
            e_lines[45],
            "verify_e1_e5_exact.out:46",
        )
        require(e_lines[46] == "", "verify_e1_e5_exact.out:47: expected blank line")
        _match_line(r"=== TEST E5: EXACT P_660 VIA MAXIMAL PROPER DIVISORS \{60, 132, 220, 330\} ===", e_lines[47], "verify_e1_e5_exact.out:48")
        for idx, sd in enumerate((2, 3)):
            m = _match_line(
                r"  \[PASS\] Triviality d=(\d+): rk\(S\)=(\d+), rk\(L\)=(\d+), T\(L_(\d+)\)=\{\}",
                e_lines[48 + idx],
                f"verify_e1_e5_exact.out:{49 + idx}",
            )
            jtr = p660["small_degree_triviality"][str(sd)]
            require(
                (int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4))) == (sd, jtr["rk_S"], jtr["rk_L"], sd),
                f"verify_e1_e5_exact.out:{49 + idx}: triviality mismatch vs JSON",
            )
        for idx, q in enumerate((60, 132, 220, 330)):
            m = _match_line(
                r"  \[PASS\] Source q=\s*(\d+) \(mult=\s*(\d+)\): rk=(\d+), T\(L_q\)=(\{.*?\}) -> after adjoining (\d+) basis vecs: T=\{\} \(\d+\.\d{3}s\)",
                e_lines[50 + idx],
                f"verify_e1_e5_exact.out:{51 + idx}",
            )
            jsrc = p660["sources"][str(q)]
            exp_inv_s = _format_inv_dict(jsrc["T_L_invariant_factors"])
            require(
                (int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4), int(m.group(5)))
                == (q, jsrc["lift_multiplier"], jsrc["rk_L"], exp_inv_s, jsrc["torsion_dim_f2"]),
                f"verify_e1_e5_exact.out:{51 + idx}: source q={q} mismatch vs JSON",
            )
        m_t660 = _match_line(
            r"  \[PASS\] Target d=660 exact SNF: rk\(S\)=rk\(L\)=(\d+), T\(S_660\)=\{2: (\d+)\}, T\(L_660\)=\{2: (\d+)\} \(\d+\.\d{3}s\)",
            e_lines[54],
            "verify_e1_e5_exact.out:55",
        )
        tl = p660["target_L660"]
        require(
            (int(m_t660.group(1)), int(m_t660.group(2)), int(m_t660.group(3)))
            == (tl["rk_L"], tl["T_S_invariant_factors"]["2"], tl["T_L_invariant_factors"]["2"]),
            "verify_e1_e5_exact.out:55: target d=660 SNF mismatch vs JSON",
        )
        for idx, jlift in enumerate(p660["lift_audit_in_L660"]):
            m = _match_line(
                r"    Lift q=(\d+)\[(\d+)\] via J_\s*(\d+): 2\*lv in L_660 = True, lv in L_660 \(extinguished\) = (True|False)",
                e_lines[55 + idx],
                f"verify_e1_e5_exact.out:{56 + idx}",
            )
            require(
                (int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4) == "True")
                == (jlift["source_q"], jlift["source_basis_index"], jlift["multiplier"], jlift["extinguished_in_L660"]),
                f"verify_e1_e5_exact.out:{56 + idx}: lift audit mismatch vs JSON",
            )
        m_p660 = _match_line(
            r"  \[PASS\] L_660 \+ sum_\{q in \{60,132,220,330\}\} im\(J_\{660/q\}\): rk=(\d+), exact SNF torsion P_660 = \{2: (\d+)\} \(\d+\.\d{3}s\)",
            e_lines[59],
            "verify_e1_e5_exact.out:60",
        )
        require(
            (int(m_p660.group(1)), int(m_p660.group(2)))
            == (tl["rk_after_proper_divisor_lifts"], tl["T_after_proper_divisor_lifts_P660"]["2"]),
            "verify_e1_e5_exact.out:60: P_660 quotient mismatch vs JSON",
        )
        m_u = _match_line(
            r"  \[PASS\] u_prim certified: 2\*u_prim = sum of (\d+) L_660 gens \(max \|c\|=(\d+)\), phi_prim has (\d+) ones, post-adjoin T=\{\} \(\d+\.\d{3}s\)",
            e_lines[60],
            "verify_e1_e5_exact.out:61",
        )
        jp = p660["primitive_class_P660"]
        require(
            (int(m_u.group(1)), int(m_u.group(2)), int(m_u.group(3)))
            == (jp["upper_cert_num_terms"], jp["upper_cert_max_abs_coeff"], jp["lower_cert_num_ones"]),
            "verify_e1_e5_exact.out:61: u_prim cert counts mismatch vs JSON",
        )
        m_sz = _match_line(r"\[PASS\] Wrote p660_exact_certificates\.json \((\d+) bytes\)", e_lines[61], "verify_e1_e5_exact.out:62")
        if p660_bytes is not None:
            require(int(m_sz.group(1)) == p660_bytes, f"verify_e1_e5_exact.out:62: byte size {m_sz.group(1)} != {p660_bytes}")
        _match_line(r"\[PASS\] E5 verified in \d+\.\d{3}s", e_lines[62], "verify_e1_e5_exact.out:63")
        m_post = _match_line(r"\[PASS\] PREREG SHA-256 verified \(post-run\): ([0-9a-f]{64})", e_lines[63], "verify_e1_e5_exact.out:64")
        require(m_post.group(1) == PREREG_EXPECTED_SHA256, "verify_e1_e5_exact.out:64: post-run PREREG digest mismatch")
        require(e_lines[64] == "", "verify_e1_e5_exact.out:65: expected blank line")
        _match_line(r"ALL_E1_E5_EXACT_V4_CHECKS_PASS \(total \d+\.\d{3}s\)", e_lines[65], "verify_e1_e5_exact.out:66")
    except VerificationError as exc:
        errs.append(str(exc))
    return errs


def _interpreter_line() -> str:
    f = sys.flags
    flag_parts: list[str] = []
    if f.isolated:
        flag_parts.append("I")
    if f.no_site:
        flag_parts.append("S")
    if f.dont_write_bytecode:
        flag_parts.append("B")
    if f.optimize:
        flag_parts.append("O" if f.optimize == 1 else f"O{f.optimize}")
    return f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={','.join(flag_parts)}"


def _clean_child_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"
    }
    if extra:
        env.update(extra)
    return env


def _errs_to_result(errs: list[str]) -> tuple[bool, str]:
    if errs:
        return False, errs[0]
    return True, "accepted"


def run_kill_test(name: str, fn_on: Any, fn_off: Any) -> None:
    ok_on, msg_on = fn_on()
    require(not ok_on, f"R2 kill-test {name} FAILED: guard ON did not reject ({msg_on})")
    ok_off, msg_off = fn_off()
    require(ok_off, f"R2 kill-test {name} FAILED: guard OFF did not accept ({msg_off})")
    print(f"  [CTRL] {name}: ON=REJECT(rc=1, reason={msg_on}) | OFF=ACCEPT(rc=0, reason={msg_off})")


def run_r2_kill_tests(root: Path, binrank: Any, cert2w: Any, duals: Any, p660: Any, logs: dict[str, str], p660_bytes: int) -> int:
    def _ensure_writable(top: Path) -> None:
        for dp, dns, fns in os.walk(str(top), followlinks=False):
            os.chmod(dp, 0o755)
            for fn in fns:
                fp = os.path.join(dp, fn)
                if not os.path.islink(fp) and stat.S_ISREG(os.lstat(fp).st_mode):
                    os.chmod(fp, 0o644)

    n_tests = 0
    with tempfile.TemporaryDirectory(prefix="gcy-hodge-r2-") as td:
        td_p = Path(td)
        out_dir = td_p / "outside"
        out_dir.mkdir()
        (out_dir / "unlisted.txt").write_text("outside\n", encoding="utf-8")

        def _mk_copy(tag: str) -> Path:
            dst = td_p / tag
            shutil.copytree(root, dst, symlinks=True)
            _ensure_writable(dst)
            return dst

        # 1. Empty ordinary directory (B13-R9.1)
        c_ed = _mk_copy("edir")
        (c_ed / "l3_empty_dir").mkdir()
        run_kill_test(
            "r9_empty_dir",
            lambda: verify_trust_root(c_ed, check_dirs=True),
            lambda: verify_trust_root(c_ed, check_dirs=False),
        )
        n_tests += 1

        # 2. Empty __pycache__ directory (B13-R9.1)
        c_pyc = _mk_copy("pycdir")
        (c_pyc / "__pycache__").mkdir()
        run_kill_test(
            "r9_pycache_dir",
            lambda: verify_trust_root(c_pyc, check_dirs=True),
            lambda: verify_trust_root(c_pyc, check_dirs=False),
        )
        n_tests += 1

        # 3. Hardlinked regular file (B13-R9.2)
        c_hl = _mk_copy("hardlink")
        os.link(c_hl / "README.md", td_p / "outside_hl_peer.md")
        run_kill_test(
            "r9_hardlink",
            lambda: verify_trust_root(c_hl, reject_hardlinks=True),
            lambda: verify_trust_root(c_hl, reject_hardlinks=False),
        )
        n_tests += 1

        # 4. Symlinked directory (Tools v3/v4/v5 symlink)
        c_sym = _mk_copy("symlink")
        os.symlink(out_dir, c_sym / "l3_link_dir")
        run_kill_test(
            "r7_symlink_dir",
            lambda: verify_trust_root(c_sym, reject_symlinks=True),
            lambda: verify_trust_root(c_sym, reject_symlinks=False),
        )
        n_tests += 1

        # 5. Non-regular FIFO (if supported)
        if hasattr(os, "mkfifo"):
            c_fifo = _mk_copy("fifo")
            os.mkfifo(c_fifo / "l3_fifo")
            run_kill_test(
                "r7_nonregular_fifo",
                lambda: verify_trust_root(c_fifo, reject_nonregular=True),
                lambda: verify_trust_root(c_fifo, reject_nonregular=False),
            )
            n_tests += 1

        # 6. Byte-pin mismatch (B13-R7)
        bad_pins = dict(PINNED_FILE_SHA256)
        bad_pins["README.md"] = ("0" if bad_pins["README.md"][0] != "0" else "1") + bad_pins["README.md"][1:]
        run_kill_test(
            "r7_byte_pin",
            lambda: verify_trust_root(root, expected_digests=bad_pins, enforce_pins=True),
            lambda: verify_trust_root(root, expected_digests=bad_pins, enforce_pins=False),
        )
        n_tests += 1

        # 7. Strict manifest grammar: tab separator rejected (HODGE-R15-05, B13-R10.3)
        c_mf = _mk_copy("manifest_tab")
        mf_p = c_mf / "SHA256SUMS.txt"
        mf_p.write_bytes(mf_p.read_bytes().replace(b"  ", b"\t", 1))
        run_kill_test(
            "r15_manifest_tab",
            lambda: verify_trust_root(c_mf, strict_manifest=True),
            lambda: verify_trust_root(c_mf, strict_manifest=False),
        )
        n_tests += 1

        # 8. Duplicate JSON key (HODGE-R15-06)
        dup_payload = '{"k": 1, "k": 2}'

        def _probe_dup(reject_dup: bool) -> tuple[bool, str]:
            try:
                loads_strict_json(dup_payload, label="dup_probe.json", reject_duplicates=reject_dup)
                return True, "accepted"
            except VerificationError as exc:
                return False, str(exc)

        run_kill_test("r7_dup_json_key", lambda: _probe_dup(True), lambda: _probe_dup(False))
        n_tests += 1

        # 9. Closed JSON schema top-level unknown key (B13-R7)
        bad_br = copy.deepcopy(binrank)
        bad_br["unexpected_extra_key"] = 1
        run_kill_test(
            "r7_closed_schema",
            lambda: _errs_to_result(validate_json_schemas(bad_br, cert2w, duals, p660, enforce_closed=True, enforce_types=False)),
            lambda: _errs_to_result(validate_json_schemas(bad_br, cert2w, duals, p660, enforce_closed=False, enforce_types=False)),
        )
        n_tests += 1

        # 10. Closed nested JSON schema unknown key in primitive_class_P660 (HODGE-R15-03)
        bad_p660_nested = copy.deepcopy(p660)
        bad_p660_nested["primitive_class_P660"]["rogue_nested_key"] = 1
        run_kill_test(
            "r15_nested_unknown_key",
            lambda: _errs_to_result(validate_json_schemas(binrank, cert2w, duals, bad_p660_nested, enforce_closed=True, enforce_types=False)),
            lambda: _errs_to_result(validate_json_schemas(binrank, cert2w, duals, bad_p660_nested, enforce_closed=False, enforce_types=False)),
        )
        n_tests += 1

        # 11. Bad integer type: string where int expected (B13-R7)
        bad_br_t = copy.deepcopy(binrank)
        bad_br_t["primitive_dim"] = "1"
        run_kill_test(
            "r7_int_type",
            lambda: _errs_to_result(validate_json_schemas(bad_br_t, cert2w, duals, p660, enforce_closed=False, enforce_types=True)),
            lambda: _errs_to_result(validate_json_schemas(bad_br_t, cert2w, duals, p660, enforce_closed=False, enforce_types=False)),
        )
        n_tests += 1

        # 12. Boolean entry where exact int expected (HODGE-R15-03)
        bad_cert_bool = copy.deepcopy(cert2w)
        bad_cert_bool["target"][0] = True
        run_kill_test(
            "r15_bool_as_int",
            lambda: _errs_to_result(validate_json_schemas(binrank, bad_cert_bool, duals, p660, enforce_closed=False, enforce_types=True)),
            lambda: _errs_to_result(validate_json_schemas(binrank, bad_cert_bool, duals, p660, enforce_closed=False, enforce_types=False)),
        )
        n_tests += 1

        # 13. Wrong target_d=661 (HODGE-R15-03)
        bad_p660_d = copy.deepcopy(p660)
        bad_p660_d["target_d"] = 661
        run_kill_test(
            "r15_wrong_target_d",
            lambda: _errs_to_result(validate_json_schemas(binrank, cert2w, duals, bad_p660_d, enforce_closed=False, enforce_types=True)),
            lambda: _errs_to_result(validate_json_schemas(binrank, cert2w, duals, bad_p660_d, enforce_closed=False, enforce_types=False)),
        )
        n_tests += 1

        # 14. Truncated archived .out log (B13-R7)
        bad_logs_trunc = dict(logs)
        bad_logs_trunc["binrank_verify.out"] = "\n".join(logs["binrank_verify.out"].splitlines()[:-1]) + "\n"
        run_kill_test(
            "r7_out_log_grammar",
            lambda: _errs_to_result(validate_out_logs(bad_logs_trunc, binrank, p660, p660_bytes=p660_bytes, enforce=True)),
            lambda: _errs_to_result(validate_out_logs(bad_logs_trunc, binrank, p660, p660_bytes=p660_bytes, enforce=False)),
        )
        n_tests += 1

        # 15. Contradictory rank r2=576 -> r2=575 in archived log (HODGE-R15-02)
        bad_logs_rank = dict(logs)
        bad_logs_rank["binrank_verify.out"] = logs["binrank_verify.out"].replace("r2=576", "r2=575", 1)
        run_kill_test(
            "r15_log_rank_parity",
            lambda: _errs_to_result(validate_out_logs(bad_logs_rank, binrank, p660, p660_bytes=p660_bytes, enforce=True)),
            lambda: _errs_to_result(validate_out_logs(bad_logs_rank, binrank, p660, p660_bytes=p660_bytes, enforce=False)),
        )
        n_tests += 1

        # 16. FAIL prefix on [d=660] line (HODGE-R15-02)
        bad_logs_fail = dict(logs)
        bad_logs_fail["binrank_verify.out"] = logs["binrank_verify.out"].replace("[d=660]", "FAIL [d=660]", 1)
        run_kill_test(
            "r15_log_fail_prefix",
            lambda: _errs_to_result(validate_out_logs(bad_logs_fail, binrank, p660, p660_bytes=p660_bytes, enforce=True)),
            lambda: _errs_to_result(validate_out_logs(bad_logs_fail, binrank, p660, p660_bytes=p660_bytes, enforce=False)),
        )
        n_tests += 1

        # 17. Negated terminal marker NOT ALL_BINRANK_CHECKS_PASS (HODGE-R15-02)
        bad_logs_neg = dict(logs)
        bad_logs_neg["binrank_verify.out"] = logs["binrank_verify.out"].replace("ALL_BINRANK_CHECKS_PASS", "NOT ALL_BINRANK_CHECKS_PASS", 1)
        run_kill_test(
            "r15_log_negated_marker",
            lambda: _errs_to_result(validate_out_logs(bad_logs_neg, binrank, p660, p660_bytes=p660_bytes, enforce=True)),
            lambda: _errs_to_result(validate_out_logs(bad_logs_neg, binrank, p660, p660_bytes=p660_bytes, enforce=False)),
        )
        n_tests += 1

        # 18. Cache-independent shadow stdlib module control (B13-R11 + B13-R12 R12-3)
        c_sh = _mk_copy("r11_shadow")
        sh_ext = td_p / "r12_shadow_ext"
        sh_ext.mkdir()
        sh_sentinel = sh_ext / "ast_shadow_sentinel.txt"
        sh_mod = c_sh / "ast.py"
        sh_mod.write_text(
            f"with open({str(sh_sentinel)!r}, 'a', encoding='utf-8') as _f:\n"
            f"    _f.write(__file__ + '\\n')\n",
            encoding="utf-8",
        )
        sh_hex = hashlib.sha256(sh_mod.read_bytes()).hexdigest()
        mf_sh = c_sh / "SHA256SUMS.txt"
        mf_lines = mf_sh.read_text(encoding="utf-8").splitlines()
        mf_lines.append(f"{sh_hex}  ast.py")
        mf_lines.sort(key=lambda s: s.split("  ", 1)[1])
        mf_sh.write_bytes(("\n".join(mf_lines) + "\n").encode("utf-8"))

        # R12-3 OFF (mechanism disabled): -I -S -B child with clean env proves 'ast' not in sys.modules,
        # then imports planted package ast.py and writes external sentinel outside the bundle.
        if sh_sentinel.exists():
            sh_sentinel.unlink()
        off_probe = (
            "import sys\n"
            "if 'ast' in sys.modules:\n"
            "    sys.stderr.write('INVALID: target ast already preloaded in sys.modules\\n')\n"
            "    raise SystemExit(99)\n"
            f"sys.path.insert(0, {str(c_sh)!r})\n"
            "import ast\n"
            "print('IMPORTED:' + str(getattr(ast, '__file__', '')))\n"
        )
        p_sh_off = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-c", off_probe],
            cwd=str(c_sh),
            env=_clean_child_env(),
            capture_output=True,
            text=True,
            timeout=30,
        )
        require(
            p_sh_off.returncode != 99,
            f"R12-3 control r11_shadow_module INVALID: target 'ast' preloaded in sys.modules ({p_sh_off.stderr.strip()})",
        )
        sh_off_text = sh_sentinel.read_text(encoding="utf-8") if sh_sentinel.is_file() else ""
        require(
            p_sh_off.returncode == 0 and sh_sentinel.is_file() and "ast.py" in sh_off_text,
            f"R12-3 control r11_shadow_module VACUOUS: disabled branch did not write external sentinel (rc={p_sh_off.returncode}, stderr={p_sh_off.stderr.strip()!r})",
        )
        sh_sentinel.unlink()

        # R12-3 ON (mechanism enabled): -I -S -B child with clean env runs verify.py --stage0-only on c_sh;
        # external sentinel MUST be absent AND Stage 0 MUST reject.
        p_sh_on = subprocess.run(
            [sys.executable, "-I", "-S", "-B", str(c_sh / "verify.py"), "--stage0-only"],
            cwd=str(c_sh),
            env=_clean_child_env(),
            capture_output=True,
            text=True,
            timeout=30,
        )
        sh_on_raw = (p_sh_on.stderr or p_sh_on.stdout).strip()
        sh_on_reason = sh_on_raw.splitlines()[-1] if sh_on_raw else "no_output"
        require(
            not sh_sentinel.exists(),
            f"R12-3 control r11_shadow_module FAILED: enabled branch wrote external sentinel (rc={p_sh_on.returncode})",
        )
        require(
            p_sh_on.returncode != 0
            and "GCY-CTRL-INVENTORY" in p_sh_on.stderr
            and STAGE0_RECEIPT not in p_sh_on.stdout
            and FINAL_RECEIPT not in p_sh_on.stdout,
            f"R12-3 control r11_shadow_module FAILED: Stage 0 did not reject planted shadow (rc={p_sh_on.returncode}, reason={sh_on_reason!r})",
        )
        print(
            f"  [CTRL] r11_shadow_module: ON=REJECT(rc={p_sh_on.returncode}, sentinel=absent, reason={sh_on_reason}) | "
            f"OFF=ACCEPT(rc={p_sh_off.returncode}, sentinel=written, precheck=ast_not_in_sys_modules)"
        )
        n_tests += 1

        # 19. Environment-independent PYTHONPATH planted-shadow control under -I -S -B (B13-R13 / HODGE-R18-01)
        pp_dir = td_p / "r13_pypath_plant"
        pp_dir.mkdir()
        pp_ext = td_p / "r13_pypath_ext"
        pp_ext.mkdir()
        pp_mods = ("sitecustomize", "usercustomize", "ast", "json", "hashlib")
        pp_sentinels = {m: pp_ext / f"{m}.sentinel" for m in pp_mods}
        for m, sp in pp_sentinels.items():
            (pp_dir / f"{m}.py").write_text(
                f"with open({str(sp)!r}, 'a', encoding='utf-8') as _f:\n"
                "    _f.write(__file__ + '\\n')\n",
                encoding="utf-8",
            )

        # Positive control (environment-independent): -S -c "import sitecustomize, usercustomize" with PYTHONPATH=pp_dir
        # MUST write BOTH sitecustomize and usercustomize sentinels (fail closed if either is missing).
        p_pp_pos = subprocess.run(
            [sys.executable, "-S", "-c", "import sitecustomize, usercustomize"],
            cwd=str(td_p),
            env=_clean_child_env({"PYTHONPATH": str(pp_dir)}),
            capture_output=True,
            text=True,
            timeout=30,
        )
        pos_missing = [m for m in ("sitecustomize", "usercustomize") if not pp_sentinels[m].is_file()]
        require(
            p_pp_pos.returncode == 0 and len(pos_missing) == 0,
            f"R13 control r12_pythonpath_isolated VACUOUS: positive control missing sentinels {pos_missing} (rc={p_pp_pos.returncode}, stderr={p_pp_pos.stderr.strip()!r})",
        )
        for sp in pp_sentinels.values():
            if sp.exists():
                sp.unlink()

        # Negative control A: -I -S -B importing json, ast, hashlib with same PYTHONPATH -> rc=0, CUSTOMIZE_LOADED=False, 0/5 sentinels.
        neg_probe = (
            "import json, ast, hashlib, sys; "
            "print('CUSTOMIZE_LOADED=' + str(('sitecustomize' in sys.modules) or ('usercustomize' in sys.modules)))"
        )
        p_pp_neg = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-c", neg_probe],
            cwd=str(td_p),
            env=_clean_child_env({"PYTHONPATH": str(pp_dir)}),
            capture_output=True,
            text=True,
            timeout=30,
        )
        fired_neg = [m for m, sp in pp_sentinels.items() if sp.exists()]
        require(
            len(fired_neg) == 0,
            f"R13 control r12_pythonpath_isolated FAILED: -I -S -B stdlib probe wrote sentinels: {fired_neg} (rc={p_pp_neg.returncode})",
        )
        require(
            p_pp_neg.returncode == 0 and "CUSTOMIZE_LOADED=False" in p_pp_neg.stdout.splitlines(),
            f"R13 control r12_pythonpath_isolated FAILED: expected rc=0 + CUSTOMIZE_LOADED=False, got rc={p_pp_neg.returncode}, stdout={p_pp_neg.stdout.strip()!r}, stderr={p_pp_neg.stderr.strip()!r}",
        )

        # Negative control B: -I -S -B running verify.py --stage0-only with same PYTHONPATH (GCY_TRUSTED_START popped) ->
        # rc=0, STAGE0_RECEIPT, INTERPRETER header, and 0/5 sentinels.
        script_abs = os.path.abspath(str(root / "verify.py"))
        p_pp_on = subprocess.run(
            [sys.executable, "-I", "-S", "-B", script_abs, "--stage0-only"],
            cwd=str(root),
            env=_clean_child_env({"PYTHONPATH": str(pp_dir)}),
            capture_output=True,
            text=True,
            timeout=30,
        )
        fired_on = [m for m, sp in pp_sentinels.items() if sp.exists()]
        require(
            len(fired_on) == 0,
            f"R13 control r12_pythonpath_isolated FAILED: planted PYTHONPATH sentinels written: {fired_on} (rc={p_pp_on.returncode})",
        )
        clean_isolated_ok = (
            p_pp_on.returncode == 0
            and STAGE0_RECEIPT in p_pp_on.stdout
            and "INTERPRETER:" in p_pp_on.stdout
            and FINAL_RECEIPT not in p_pp_on.stdout
        )
        require(
            clean_isolated_ok,
            f"R13 control r12_pythonpath_isolated FAILED: expected rc=0 + {STAGE0_RECEIPT}, got rc={p_pp_on.returncode}, stdout={p_pp_on.stdout.strip()!r}, stderr={p_pp_on.stderr.strip()!r}",
        )
        print(
            f"  [CTRL] r12_pythonpath_isolated: ON=PASS(rc={p_pp_on.returncode}, sentinels=0/5, CUSTOMIZE_LOADED=False, receipt={STAGE0_RECEIPT}) | "
            f"POS=FIRED(sitecustomize,usercustomize;2/2)"
        )
        n_tests += 1

        # 20. Entry flag enforcement control (B13-R13): missing -I under -S -B MUST exit 3 with exact INCOMPATIBLE_ENVIRONMENT line
        # (retains -S so hostile .pth files in a caller venv are never loaded by the child process).
        p_ent = subprocess.run(
            [sys.executable, "-S", "-B", script_abs, "--stage0-only"],
            cwd=str(root),
            env=_clean_child_env(),
            capture_output=True,
            text=True,
            timeout=30,
        )
        require(
            p_ent.returncode == 3
            and _INCOMPATIBLE_ENV_MSG in p_ent.stdout
            and STAGE0_RECEIPT not in p_ent.stdout
            and FINAL_RECEIPT not in p_ent.stdout,
            f"R13 control r13_entry_missing_isolated FAILED: expected rc=3 + {_INCOMPATIBLE_ENV_MSG!r}, got rc={p_ent.returncode}, stdout={p_ent.stdout.strip()!r}, stderr={p_ent.stderr.strip()!r}",
        )
        print(
            f"  [CTRL] r13_entry_missing_isolated: ON=REJECT(rc={p_ent.returncode}, reason={_INCOMPATIBLE_ENV_MSG}) | "
            f"OFF=ACCEPT(rc={p_pp_on.returncode}, flags=-I -S -B, receipt={STAGE0_RECEIPT})"
        )
        n_tests += 1

    return n_tests


def _load_authenticated_module(mod_name: str, file_path: Path):
    spec = importlib.util.spec_from_file_location(mod_name, str(file_path))
    require(spec is not None and spec.loader is not None, f"Failed to build module spec for {file_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="verify.py",
        description=f"Sole authenticated pure-stdlib verifier for {SLUG} ({VERSION}).",
    )
    ap.add_argument(
        "--replay-binary",
        action="store_true",
        help="Also run fast pure-stdlib meet-in-the-middle binary-rank completeness replay at d in {60,132,220,330,660}.",
    )
    ap.add_argument(
        "--stage0-only",
        action="store_true",
        help="Run trusted-start and Stage 0 trust-root preflight only (prints Stage-0-only receipt, not full pass receipt).",
    )
    args = ap.parse_args(argv)

    try:
        interp_line = _interpreter_line()
        print(interp_line)

        # Stage 0: Pre-import trust-root pins, exact dir inventory, hardlinks, symlinks, strict SHA256SUMS, AST=0
        ok_tr, msg_tr = verify_trust_root(ROOT)
        require(ok_tr, f"Trust-root preflight failed: {msg_tr}")
        snap0 = snapshot_tree(ROOT)
        n_py = check_ast_zero_assert(ROOT)
        print(f"[PASS] Stage 0 Trust Root: {msg_tr}; AST_ASSERTS=0 ({n_py} Python files)")
        if args.stage0_only:
            snap1 = snapshot_tree(ROOT)
            require(snap0 == snap1, "Bundle tree (dirs or file hashes) changed during Stage 0")
            print(f"RECEIPT_PREAMBLE: {interp_line}")
            print(STAGE0_RECEIPT)
            return 0

        # Stage 1: Strict duplicate-key-rejecting JSON parsing + recursive closed schemas + exact int types
        binrank = loads_strict_json((ROOT / "binrank_result.json").read_text(encoding="utf-8"), label="binrank_result.json")
        cert2w = loads_strict_json((ROOT / "cert_2w110_in_S110.json").read_text(encoding="utf-8"), label="cert_2w110_in_S110.json")
        duals = loads_strict_json((ROOT / "dual_f2_certificates.json").read_text(encoding="utf-8"), label="dual_f2_certificates.json")
        p660_raw = (ROOT / "p660_exact_certificates.json").read_bytes()
        p660 = loads_strict_json(p660_raw.decode("utf-8"), label="p660_exact_certificates.json")
        schema_errs = validate_json_schemas(binrank, cert2w, duals, p660)
        require(not schema_errs, "; ".join(schema_errs))
        print("[PASS] Stage 1 Strict JSON & Recursive Closed Schemas: 4/4 JSON files valid")

        # Stage 2: Load authenticated side-review module ONLY after Stage 0 passes (no sys.path mutation)
        vsr = _load_authenticated_module("verify_side_review", ROOT / "verify_side_review.py")
        vsr.verify_prereg_sha256(ROOT, "pre-run")
        vsr.run_stdlib_checks(ROOT)
        if args.replay_binary:
            vsr.run_binary_rank_replay(p660, binrank)
        vsr.verify_prereg_sha256(ROOT, "post-run")

        # Stage 3: Strict full-line archived .out log grammar & JSON parity + docs integrity
        out_names = ("binrank_verify.out", "p2_controls.out", "p2_dims_3_60.out", "p2_dims_61_130.out", "verify_e1_e5_exact.out")
        logs = {fn: (ROOT / fn).read_text(encoding="utf-8") for fn in out_names}
        log_errs = validate_out_logs(logs, binrank, p660, p660_bytes=len(p660_raw))
        require(not log_errs, "; ".join(log_errs))
        for doc in (
            "README.md",
            "FINDINGS-CLOSURE.md",
            "UNIFIED-THEOREM-SIDE-REVIEW.md",
            "B2-SYMMETRY-AND-EXTINCTION.md",
            "E4-E5-REPAIR-LOG.md",
            "P2-PROOF-v0.md",
            "LICENSE-CC-BY-4.0.txt",
        ):
            txt = (ROOT / doc).read_text(encoding="utf-8")
            require(len(txt.strip()) > 0, f"Empty documentation file: {doc}")
        print(f"[PASS] Stage 3 Strict Archived .out Logs ({len(logs)}/5, JSON parity verified) & docs verified")

        # Stage 4: Isolated R2/R15/R11/R12/R13 non-vacuity kill & environment controls
        n_kt = run_r2_kill_tests(ROOT, binrank, cert2w, duals, p660, logs, len(p660_raw))
        print(f"[PASS] Stage 4 R2/R15/R11/R12/R13 Non-Vacuity Kill & Environment Controls: {n_kt}/{n_kt} passed")

        # Stage 5: Endpoint tree snapshot invariance
        snap1 = snapshot_tree(ROOT)
        require(snap0 == snap1, "Bundle tree (dirs or file hashes) changed between start and end snapshots")
        print(f"[PASS] Stage 5 Endpoint Tree Snapshot Invariance: {len(snap1[0])} dirs, {len(snap1[1])} files identical before and after run")
        print(f"RECEIPT_PREAMBLE: {interp_line}")
        print(FINAL_RECEIPT)
        return 0
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
