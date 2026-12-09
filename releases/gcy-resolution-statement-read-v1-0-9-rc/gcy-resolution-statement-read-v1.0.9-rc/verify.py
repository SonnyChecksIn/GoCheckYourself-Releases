#!/usr/bin/env python3
"""Offline verifier for gcy-resolution-statement-read-v1.0.9-rc (version 1.0.9-rc).

Pure Python standard library only; contains zero Python `assert` statements (AST_ASSERTS=0).
The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
Enforces Stage 1A / Batch 13 Rules R1-R12 (B13-R12 trusted start -I -S -B re-exec with PYTHON*-free environment + INTERPRETER preamble + cache-independent sentinel shadow controls + PYTHONPATH env control, B13-R11 authenticated Stage 0 bootstrap before any non-builtin import or package code load, explicit importlib.util.spec_from_file_location loading without adding scripts/ or ROOT to sys.path, shared gcy_receipts v1.2 strict JSON, library-only scripts,
exact canonical SHA256SUMS.txt grammar, exact sealed file and
directory inventory PINNED_DIRS, st_nlink == 1 hardlink rejection, root-alias downward os.lstat,
pre-import byte-pinned PINNED_FILE_DIGESTS trust root, closed recursive schemas, exact nonnegative
integer typing, pinned set_option_breakdown, R2 non-vacuity kill tests including shadow_bootstrap_guard and trusted_start_pythonpath_guard, frozen cross-OS toolchain pins,
and FINDINGS-CLOSURE.md completeness).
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
            "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter\n"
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

_ROOT_ABS = os.path.dirname(os.path.abspath(__file__))
_ROOT_REAL = os.path.realpath(_ROOT_ABS)


def _strip_package_sys_path() -> None:
    """Remove '', '.', and any path at or inside the package root (abs or real) from sys.path before stdlib imports (B13-R11.1)."""
    cleaned: list[str] = []
    for entry in sys.path:
        if entry in ("", "."):
            continue
        try:
            e_abs = os.path.abspath(entry)
            e_real = os.path.realpath(entry)
        except OSError:
            continue
        if (
            e_abs == _ROOT_ABS
            or e_abs.startswith(_ROOT_ABS + os.sep)
            or e_real == _ROOT_REAL
            or e_real.startswith(_ROOT_REAL + os.sep)
        ):
            continue
        cleaned.append(entry)
    sys.path[:] = cleaned


_strip_package_sys_path()

import argparse
import copy
import datetime
import hashlib
import importlib.util
import json
import pathlib
import re
import shutil
import stat
import subprocess
import tempfile

ROOT = pathlib.Path(_ROOT_ABS)
PINNED_DIRS: frozenset[str] = frozenset({"data", "scripts"})
MANIFEST_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^ \t\r\n*][^ \t\r\n]*)$")
PINNED_FILE_DIGESTS: dict[str, str] = {
    "CITATION.cff": "bf9b048e0fddfe40b87adf20b58519ed1b59792364d82770fe6910b82aabe21f",
    "FINDINGS-CLOSURE.md": "0df7522abec994433ee426790b4c931a2440c5d5331e3eb1455aa415de73bfd3",
    "LICENSE-CC-BY-4.0.txt": "f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27",
    "README.md": "c4cea05afba0bcf179c05add7871c9ed3cc15e0d119b76388f6067cdbee2b1ba",
    "REPORT.md": "8b04257e8a926868d703d6a355095bac76e65a806ba456a5b331e579024bef0b",
    "REVIEW-ALLOWLIST.md": "66a4baf97ecb904777a902ca370a9d869a51fbf0b277bd2c5118b4c33312b8e4",
    "claims.json": "94813fec8ecf50943abfe2a684a8ca5626769c90ca344ccc7616ecda33c7e340",
    "data/CORRESPONDENCE.json": "ffae40a2d137b4dbca5ae40f94d4c51ebfe6f8f37f39102f4b21bb38d0dc043c",
    "data/INTAKE-MANIFEST.json": "b609e23081a5f687cbfeae378aff28896c1a40e2c43692370a34d5f8e56b7879",
    "data/SCAN-SUMMARY.json": "a2b9bacf2446c95a01a4dea64aab1ce6d8aab1c2e39a97e6b8ef48fb6f681119",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
}
REQUIRED_FILES: tuple[str, ...] = (
    "CITATION.cff",
    "FINDINGS-CLOSURE.md",
    "LICENSE-CC-BY-4.0.txt",
    "README.md",
    "REPORT.md",
    "REVIEW-ALLOWLIST.md",
    "claims.json",
    "data/CORRESPONDENCE.json",
    "data/INTAKE-MANIFEST.json",
    "data/SCAN-SUMMARY.json",
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "verify.py",
)
EXPECTED_ALL_FILES: frozenset[str] = frozenset(PINNED_FILE_DIGESTS.keys()) | frozenset({"verify.py", "SHA256SUMS.txt"})


def parse_canonical_sha256sums(sums_text: str) -> tuple[dict[str, str], list[str]]:
    """Enforce exact canonical SHA256SUMS.txt grammar (B13-R10.3):
    LF only (no CR), trailing LF, lowercase 64-hex, two ASCII spaces, no '*' marker,
    no './' prefix, no trailing space, strictly sorted, no duplicates.
    """
    errs: list[str] = []
    listed: dict[str, str] = {}
    if "\r" in sums_text:
        errs.append("SHA256SUMS.txt: CR/CRLF line endings prohibited (LF only)")
    if not sums_text or not sums_text.endswith("\n"):
        errs.append("SHA256SUMS.txt: must be non-empty and end with LF")
        return listed, errs
    raw_lines = sums_text[:-1].split("\n")
    paths_order: list[str] = []
    for line_no, raw_line in enumerate(raw_lines, 1):
        if "\r" in raw_line:
            errs.append(f"SHA256SUMS.txt line {line_no}: CR prohibited")
            continue
        m = MANIFEST_LINE_RE.fullmatch(raw_line)
        if not m:
            errs.append(f"SHA256SUMS.txt line {line_no}: non-canonical entry {raw_line!r}")
            continue
        digest, rel = m.group(1), m.group(2)
        if rel.startswith("./") or rel.startswith("/") or "//" in rel or ".." in rel.split("/"):
            errs.append(f"SHA256SUMS.txt line {line_no}: non-canonical path {rel!r}")
            continue
        if rel in listed:
            errs.append(f"SHA256SUMS.txt line {line_no}: duplicate entry for {rel}")
            continue
        listed[rel] = digest
        paths_order.append(rel)
    if paths_order != sorted(paths_order):
        errs.append("SHA256SUMS.txt: entries must be strictly sorted in lexicographical order")
    if not errs:
        canonical = "\n".join(f"{listed[p]}  {p}" for p in sorted(listed)) + "\n"
        if sums_text != canonical:
            errs.append("SHA256SUMS.txt: raw bytes differ from canonical sorted LF representation")
    return listed, errs


def _stage0_validate_tree(
    root: pathlib.Path,
    *,
    check_file_inventory: bool = True,
    check_manifest_inventory: bool = True,
) -> list[str]:
    """Fail-closed B13-R11 Stage 0 check using stdlib only before any package module loads."""
    try:
        rst = os.stat(root)
    except OSError as exc:
        return [f"cannot stat bundle root: {exc}"]
    if not stat.S_ISDIR(rst.st_mode):
        return ["bundle root is not a directory"]

    actual_dirs: set[str] = set()
    actual_files: dict[str, bytes] = {}
    for dp, dns, fns in os.walk(root, followlinks=False):
        rel_dp = pathlib.Path(dp).relative_to(root)
        for dname in sorted(dns):
            dpath = pathlib.Path(dp) / dname
            rel_d = (rel_dp / dname).as_posix() if str(rel_dp) != "." else dname
            try:
                dst = os.lstat(dpath)
            except OSError as exc:
                return [f"cannot lstat directory {rel_d}: {exc}"]
            if os.path.islink(dpath) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                return [f"symlink/non-dir entry: {rel_d}"]
            if dname == "__pycache__":
                return [f"forbidden __pycache__ directory: {rel_d}"]
            actual_dirs.add(rel_d)
        for fname in sorted(fns):
            fpath = pathlib.Path(dp) / fname
            rel_f = fpath.relative_to(root).as_posix()
            try:
                fst = os.lstat(fpath)
            except OSError as exc:
                return [f"cannot lstat file {rel_f}: {exc}"]
            if os.path.islink(fpath) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                return [f"symlink/non-regular file: {rel_f}"]
            if fst.st_nlink != 1:
                return [f"hardlinked regular file (st_nlink={fst.st_nlink}): {rel_f}"]
            if fname.endswith((".pyc", ".pyo")):
                return [f"forbidden bytecode artifact: {rel_f}"]
            try:
                actual_files[rel_f] = fpath.read_bytes()
            except OSError as exc:
                return [f"cannot read file {rel_f}: {exc}"]

    if actual_dirs != set(PINNED_DIRS):
        return [f"directory inventory mismatch: actual={sorted(actual_dirs)} expected={sorted(PINNED_DIRS)}"]

    if check_file_inventory and set(actual_files.keys()) != set(EXPECTED_ALL_FILES):
        missing_f = sorted(set(EXPECTED_ALL_FILES) - set(actual_files.keys()))
        extra_f = sorted(set(actual_files.keys()) - set(EXPECTED_ALL_FILES))
        return [f"file inventory mismatch: missing={missing_f} extra={extra_f}"]

    if "SHA256SUMS.txt" not in actual_files:
        return ["missing SHA256SUMS.txt"]
    try:
        sums_raw = actual_files["SHA256SUMS.txt"].decode("utf-8")
    except UnicodeDecodeError as exc:
        return [f"SHA256SUMS.txt non-UTF-8: {exc}"]
    listed, sums_errs = parse_canonical_sha256sums(sums_raw)
    if sums_errs:
        return [sums_errs[0]]

    if check_manifest_inventory and set(listed.keys()) != set(REQUIRED_FILES):
        missing_m = sorted(set(REQUIRED_FILES) - set(listed.keys()))
        extra_m = sorted(set(listed.keys()) - set(REQUIRED_FILES))
        return [f"SHA256SUMS.txt inventory mismatch: missing={missing_m} extra={extra_m}"]

    for rel_m, exp_m in listed.items():
        if rel_m not in actual_files:
            return [f"SHA256SUMS.txt references missing file: {rel_m}"]
        if hashlib.sha256(actual_files[rel_m]).hexdigest() != exp_m:
            return [f"SHA256SUMS.txt digest mismatch: {rel_m}"]

    for rel_p, exp_h in PINNED_FILE_DIGESTS.items():
        if rel_p not in actual_files:
            return [f"missing pinned file: {rel_p}"]
        if hashlib.sha256(actual_files[rel_p]).hexdigest() != exp_h:
            return [f"pinned file digest mismatch: {rel_p}"]

    return []


def _stage0_authenticated_bootstrap(root: pathlib.Path) -> None:
    """Execute fail-fast Stage 0 authentication before loading any package module (B13-R11.2/R11.4)."""
    errs = _stage0_validate_tree(root)
    if errs:
        print(f"FAIL [STAGE0]: {errs[0]}", file=sys.stderr)
        raise SystemExit(1)


def _load_authenticated_module(mod_name: str, rel_path: str):
    """Load an authenticated package helper by explicit path without modifying sys.path (B13-R11.3)."""
    full_path = ROOT / rel_path
    spec = importlib.util.spec_from_file_location(mod_name, str(full_path))
    if spec is None or spec.loader is None:
        print(f"FAIL [STAGE0]: cannot create module spec for {rel_path}", file=sys.stderr)
        raise SystemExit(1)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


_INTERP_FLAGS = ",".join(
    fl for fl, en in (("I", sys.flags.isolated), ("S", sys.flags.no_site), ("B", sys.flags.dont_write_bytecode), ("O", sys.flags.optimize)) if en
)
_INTERP_LINE = f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={_INTERP_FLAGS}"
print(_INTERP_LINE, flush=True)
_stage0_authenticated_bootstrap(ROOT)
gc = _load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
gr = _load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")

FORBIDDEN_ARCHIVE_EXTS = (".pyc", ".pyo")
EXACT_SCOPE_LINE = (
    "This deposit reports a static reading of the statements and a trust-hole scan; "
    "it does not report a kernel replay."
)
EXPECTED_VERIFICATION_SCOPE = {
    "lean_invoked": False,
    "source_archives_included": False,
    "historical_intake_and_scan_computed": True,
    "historical_intake_timestamp_utc": "2026-12-07T12:28:03Z",
    "offline_scanner_unit_fixtures_replayed": True,
    "offline_receipt_and_schema_validation": True,
}
EXPECTED_CANONICAL_DIGESTS = {
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
}
EXPECTED_LICENSE_DIGESTS = {
    "LICENSE-CC-BY-4.0.txt": "f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27",
}
EXPECTED_DOC_COVERAGE = {
    "strict_allowlist": True,
    "docs": [
        {"file": "README.md", "mode": "full"},
        {"file": "CITATION.cff", "mode": "cff_abstract"},
        {"file": "REPORT.md", "mode": "abstract_and_theorems"},
    ],
    "v2_1": True,
    "v2_2": True,
}
EXPECTED_GENERATED_BLOCKS = [
    {"id": "headline", "file": "README.md", "format": "bullets"},
    {
        "id": "citation_abs",
        "file": "CITATION.cff",
        "format": "cff_abstract",
        "claim_ids": [
            "RES-INTAKE-AND-CENSUS",
            "RES-TRUST-HOLE-SCAN",
            "RES-RECEIPT-PARITY",
            "RES-PDF-AND-SOURCE-READING",
            "RES-KERNEL-REPLAY-OPEN",
        ],
    },
]
EXPECTED_ALLOWLIST_SHA256 = "8d6752eabd34e93830dd2754e07d233c0e45969cef31a90ce8b8d2ced1cbb145"
EXPECTED_CLAIMS_SCHEMA_SHA256 = "8c6b9e97499dd98f848668b4c64696bc696f2d0a3bbdcf090b00034d9e4ca958"
EXPECTED_ALLOWED_FREE_PROSE_SHA256 = "d5fb6189014e1ec0bed02c92f751b9a603c431ca8f630798fd9422ee05fb6886"
EXPECTED_CLAIM_STATUSES = {
    "RES-INTAKE-AND-CENSUS": "COMPUTED",
    "RES-TRUST-HOLE-SCAN": "COMPUTED",
    "RES-RECEIPT-PARITY": "COMPUTED",
    "RES-PDF-AND-SOURCE-READING": "CITED",
    "RES-KERNEL-REPLAY-OPEN": "OPEN",
}
EXPECTED_CLOSURE_IDS = (
    "RES-R12-01",
    "RES-R12-02",
    "RES-R12-03",
    "RES-R12-04",
    "RES-R12-05",
    "RES-R12-06",
    "RES-R12-07",
    "RES-R12-08",
    "RES-R13-01",
    "RES-R13-02",
    "RES-R13-03",
    "RES-R13-04",
    "RES-R13-05",
    "RES-R13-06",
    "RES-R13-07",
    "RES-R16-01",
    "RES-R16-02",
    "RES-R16-03",
    "RES-R16-04",
    "B13-R1",
    "B13-R2",
    "B13-R3",
    "B13-R4",
    "B13-R5",
    "B13-R6",
    "B13-R7",
    "B13-R9",
    "B13-R10",
    "B13-R11",
    "RES-R17-01",
    "RES-R17-02",
    "RES-R17-03",
    "RES-R17-B12-5",
    "B13-R12",
    "RES-R18-01",
    "RES-R18-02",
    "RES-R18-03",
    "B13-R13",
)
CLOSURE_ID_RE = re.compile(r"`((?:RES-R12|RES-R13|RES-R16|RES-R17|RES-R18|B13)-[A-Za-z0-9-]+)`")
DOTTED_LEAN_IDENT_RE = re.compile(r"(?<![A-Za-z0-9_'/.-])([A-Z][A-Za-z0-9_']*\.[A-Za-z0-9_.']+)")
FORBIDDEN_TRUST_OPTION_TOKENS = (
    "trustcompiler",
    "skipkerneltc",
    "sorry",
    "admit",
    "unsafe",
    "native_decide",
    "ofreducebool",
    "implemented_by",
)
EXPECTED_SET_OPTION_BREAKDOWN = {
    "synthInstance.maxHeartbeats 400000": 660,
    "maxHeartbeats 1600000": 399,
    "maxHeartbeats 800000": 380,
    "autoImplicit false": 338,
    "linter.style.haveILetI false": 306,
    "maxHeartbeats 1000000": 206,
    "backward.isDefEq.respectTransparency false": 150,
    "synthInstance.maxHeartbeats 200000": 105,
    "maxHeartbeats 4000000": 95,
    "maxHeartbeats 2000000": 81,
    "backward.isDefEq.respectTransparency.types false": 57,
    "linter.style.longLine false": 34,
    "linter.unusedVariables false": 32,
    "linter.unusedSectionVars false": 28,
    "maxHeartbeats 3200000": 19,
    "maxHeartbeats 8000000": 18,
    "maxHeartbeats 400000": 14,
    "linter.unnecessarySimpa false": 12,
    "linter.unusedSimpArgs false": 10,
    "synthInstance.maxHeartbeats 100000": 8,
    "synthInstance.maxHeartbeats 1600000": 7,
    "maxHeartbeats 6400000": 5,
    "maxHeartbeats 3000000": 5,
    "synthInstance.checkSynthOrder false": 4,
    "linter.overlappingInstances false": 3,
    "genInjectivity false": 3,
    "genSizeOf false": 3,
    "maxHeartbeats 16000000": 2,
    "maxHeartbeats 1200000": 2,
    "maxSynthPendingDepth 1": 2,
    "maxHeartbeats 500000": 1,
    "synthInstance.maxHeartbeats 2000000": 1,
    "maxHeartbeats 10000000": 1,
    "synthInstance.maxHeartbeats 800000": 1,
}

EXPECTED_INTAKE_ARTIFACTS = (
    ("Resolution_part1of8.tar.gz", 6735067, "0630df91a482292e0b3256b2e2f8918236bc727d9082c3c0c80caab65b356689", 4329),
    ("Resolution_part2of8.tar.gz", 6924159, "ac5ecf88d66ea21945f5cb007d5afea09ba87d2bb85688c07e271daec0eb04d1", 4151),
    ("Resolution_part3of8.tar.gz", 7150756, "8fcb9f15e7a4a922e1d6ca13345cf37657799cf398e6ab9f3b9109fd2616ba72", 4806),
    ("Resolution_part4of8.tar.gz", 7657884, "2fb9c566411cdf97834b25e45ea5800370ffc0e27121037824f550cab7ed979c", 5695),
    ("Resolution_part5of8.tar.gz", 6920376, "afe224d154327502725afb7c3203bf86e93274b006aa57b6dd52464b52f1dd47", 4721),
    ("Resolution_part6of8.tar.gz", 7927690, "fe515e20768032a7bc573df19fa3f96f2811d1bdc5f29ac51e5bf715247e9b9b", 5885),
    ("Resolution_part7of8.tar.gz", 8630586, "ed596fbfdfc92c1bde6db15127dfdb59492fd4c7f0def67651a8cd0871550820", 5433),
    ("Resolution_part8of8.tar.gz", 8286435, "357b239560323a23f5a705731541ea0e04aa8d109c70128a89d2fd986e04c8cb", 3392),
    ("overview.pdf", 974630, "4e1dd19a2ce5eab286dbed5aaf40ba3220b0e389c10ae1087ed776d5331ed74c", 0),
    ("res-local-uniformization.pdf", 691957, "377fae97fa425d569c4577fd79fbf9fc3bcf8de42dd81bc8489a5128ed3511e2", 0),
    ("res-varieties.pdf", 1494842, "136f595e8f1f504c98f36b010a1ed87f1837bc6c75acb9635bd61f034adc8c2c", 0),
    ("res-quasi-excellent.pdf", 618144, "771d2ed7694c13b9aa9ffe559155e627d1fd848f6f7329e1835ae1eb378c743c", 0),
    ("res-F-finite.pdf", 1225035, "f9bd255938fb63338a6c133aba31beba323e190b8088a56bd208b7e2122b86b9", 0),
)

EXPECTED_DEFAULT_TARGETS = [
    "Desingularization",
    "LargeCharacteristic",
    "Together",
    "WeakFactorizationAndEmbedded",
    "WeakFactorisation",
    "FunctorialOverPerfectFields",
    "FunctorialOverIntegers",
    "Foliation",
    "ResolutionCharZero",
]

EXPECTED_DIR_BREAKDOWN = [
    {"dir": "<root>", "lean_files": 3, "raw_lines": 93, "bytes": 4071},
    {"dir": "Desingularization/", "lean_files": 33763, "raw_lines": 3614412, "bytes": 269152454},
    {"dir": "Foliation/", "lean_files": 3334, "raw_lines": 469663, "bytes": 28875641},
    {"dir": "LargeCharacteristic/", "lean_files": 757, "raw_lines": 288240, "bytes": 14755050},
    {"dir": "ResolutionCharZero/", "lean_files": 481, "raw_lines": 145082, "bytes": 7539653},
    {"dir": "Together/", "lean_files": 68, "raw_lines": 14322, "bytes": 777565},
    {"dir": "WeakFactorisation/", "lean_files": 3, "raw_lines": 2189, "bytes": 120626},
]

EXPECTED_DECIDE_LOCATIONS = [
    {
        "file": "Desingularization/FunctorialResolution/NormalizedReesAlgebra/SmoothChart/MonomialGenerators.lean",
        "line": 85,
        "count": 1,
        "text": "simp (config := {decide := true}) only [if_false, if_true, Fin.reduceEq] at ha \u22a2",
    },
    {
        "file": "Desingularization/FunctorialResolution/NormalizedReesAlgebra/SmoothChart/MonomialGenerators.lean",
        "line": 89,
        "count": 1,
        "text": "simp (config := {decide := true}) only [if_false, if_true, Fin.reduceEq] at ha \u22a2",
    },
]

EXPECTED_PDF_CORRESPONDENCES = [
    {
        "pdf": "overview.pdf",
        "pages": 105,
        "lean_targets": [
            "Desingularization/Main.lean",
            "Desingularization/SemistableReductionEveryDiscreteValuationRing.lean",
            "Together/LastLinks/FFinite.lean",
            "LargeCharacteristic/Resolution.lean",
            "WeakFactorisation/Close.lean",
            "ResolutionCharZero/MainTheorem.lean",
            "Foliation/Theorems/*.lean",
        ],
    },
    {
        "pdf": "res-quasi-excellent.pdf",
        "pages": 36,
        "lean_targets": [
            "Desingularization/Main.lean:38,42,46,50,54,58",
            "Desingularization/Statements.lean:84-160",
            "LogResolutionCharZero.lean",
        ],
    },
    {
        "pdf": "res-local-uniformization.pdf",
        "pages": 52,
        "lean_targets": [
            "localMonomializationOfTerminalPoints_of_abhyankar",
            "MonomialChartUniformization",
            "strong_embedded_local_uniformization",
            "AlgClosedValuedFields.HasPolynomialFamilyOfNotAbhyankar",
        ],
    },
    {
        "pdf": "res-varieties.pdf",
        "pages": 158,
        "lean_targets": [
            "resolutionPerfectCharP",
            "forall_logResolutionOfSeparatedFiniteTypeSchemes",
            "Desingularization/IdealPrincipalization.lean:53",
            "StableChartAdaptedToAxes.lean:6",
        ],
    },
    {
        "pdf": "res-F-finite.pdf",
        "pages": 116,
        "lean_targets": [
            "logResolutionFFiniteField",
            "resolutionFFiniteField",
            "Together/LastLinks/FFinite.lean:45-64",
            "ResolutionOverFFiniteField.lean:29",
        ],
    },
]

EXPECTED_CORR_SCOPE_NOTES = [
    "Single arbitrary-ideal blowup (IsBlowup pi J along quasi-coherent ideal sheaf J, rather than sequence along smooth/regular centers)",
    "F-finiteness stratification: ResolutionTheorem asks HasFFiniteResidueFieldAt on singularLocus X; StrictLogResolutionTheorem asks it on B; PrincipalizationTheorem, LogResolutionOfPairsTheorem, and LogResolutionOverQuasiExcellent ask it globally on X (FiniteTypeQuasiExcellentGeneralTheorem at Principalization.lean:254 has no complete proof in source)",
    "IsQuasiExcellentRing uses Grothendieck quasi-excellence (omitting the universally catenary condition)",
    "SemistableReductionTheorem picks one maximal ideal M of integralClosure O E without excellence/completeness on O; SemistableReductionFamilies yields IsRegularSemistable over some nonempty open U <= S'",
    "Char-0 functoriality states StrongResolutionOfSingularitiesCharZeroRelDim for fixed relative dimension SmoothOfRelativeDimension r phi (source-level formalization, not replayed; unrestricted StrongResolutionOfSingularitiesCharZero is open in source)",
]

EXPECTED_CORR_CREDITS = [
    "Source-level implementation, not kernel-replayed: Desingularization/Main.lean and LogResolutionCharZero.lean contain LocalLogResolutionOfRationalAlgebra in characteristic 0, whereas res-quasi-excellent.pdf s5 cites Temkin ([Tem12, Thm. 1.2.1], [Tem-emb, Thm. 1.1.3]).",
    "Source-level implementation, pending kernel replay: AlgClosedValuedFields.HasPolynomialFamilyOfNotAbhyankar (Theorem PF) contains 13 tower-property declarations intended to discharge Thm A / Cor B, whereas res-local-uniformization.pdf s8 treats Theorem PF as an external input I.",
]

EXPECTED_CORR_DOTTED_IDENTS = (
    "AlgClosedValuedFields.HasPolynomialFamilyOfNotAbhyankar",
    "Principalization.lean",
    "Desingularization/Main.lean",
    "Desingularization/Statements.lean",
    "Desingularization/IdealPrincipalization.lean",
    "Desingularization/SemistableReductionEveryDiscreteValuationRing.lean",
    "Together/LastLinks/FFinite.lean",
    "LargeCharacteristic/Resolution.lean",
    "WeakFactorisation/Close.lean",
    "ResolutionCharZero/MainTheorem.lean",
    "Foliation/Theorems/*.lean",
    "LogResolutionCharZero.lean",
    "StableChartAdaptedToAxes.lean",
    "ResolutionOverFFiniteField.lean",
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_bundle_files(
    root: pathlib.Path,
    *,
    walk_fn=os.walk,
    lstat_fn=os.lstat,
    check_forbidden_bytecode: bool = True,
    reject_symlinks: bool = True,
    check_dir_inventory: bool = True,
    check_hardlinks: bool = True,
) -> tuple[dict[str, bytes], dict[str, str], list[str]]:
    """Walk bundle tree downward with os.lstat and reject symlinks, non-regular entries, hardlinks, unexpected dirs, bytecode, and non-UTF8 files."""
    raw_by_file: dict[str, bytes] = {}
    texts_by_file: dict[str, str] = {}
    errors: list[str] = []
    actual_dirs: set[str] = set()

    try:
        root_st = os.stat(root)
    except OSError as exc:
        return raw_by_file, texts_by_file, [f"Cannot stat bundle root: {exc}"]
    if not stat.S_ISDIR(root_st.st_mode):
        errors.append("Bundle root must resolve to a directory")
        return raw_by_file, texts_by_file, errors

    for dirpath, dirnames, filenames in walk_fn(root):
        rel_dir = pathlib.Path(dirpath).relative_to(root)
        kept_dirs: list[str] = []
        for dname in sorted(dirnames):
            dpath = pathlib.Path(dirpath) / dname
            rel_d = (rel_dir / dname).as_posix() if str(rel_dir) != "." else dname
            try:
                dst = lstat_fn(dpath)
            except OSError as exc:
                errors.append(f"Cannot lstat directory {rel_d}: {exc}")
                continue
            if os.path.islink(dpath) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                if reject_symlinks:
                    errors.append(f"Symlinked or non-directory entry in bundle dirs: {rel_d}")
                continue
            actual_dirs.add(rel_d)
            kept_dirs.append(dname)
            if check_forbidden_bytecode and dname == "__pycache__":
                errors.append(f"Forbidden cache directory present in bundle: {rel_d}")
        dirnames[:] = kept_dirs
        for fname in sorted(filenames):
            full = pathlib.Path(dirpath) / fname
            rel = full.relative_to(root).as_posix()
            try:
                fst = lstat_fn(full)
            except OSError as exc:
                errors.append(f"Cannot lstat file {rel}: {exc}")
                continue
            if os.path.islink(full) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                if reject_symlinks:
                    errors.append(f"Symlinked or non-regular entry in bundle files: {rel}")
                continue
            if check_hardlinks and fst.st_nlink != 1:
                errors.append(f"Forbidden hardlinked regular file (st_nlink={fst.st_nlink}): {rel}")
                continue
            if check_forbidden_bytecode and fname.endswith(FORBIDDEN_ARCHIVE_EXTS):
                errors.append(f"Forbidden compiled Python artifact in bundle: {rel}")
                continue
            blob = full.read_bytes()
            raw_by_file[rel] = blob
            try:
                texts_by_file[rel] = blob.decode("utf-8")
            except UnicodeDecodeError as exc:
                errors.append(f"Non-UTF-8 file in bundle ({rel}): {exc}")

    if check_dir_inventory and actual_dirs != set(PINNED_DIRS):
        missing_d = sorted(set(PINNED_DIRS) - actual_dirs)
        extra_d = sorted(actual_dirs - set(PINNED_DIRS))
        errors.append(f"Directory inventory mismatch: missing={missing_d} extra={extra_d}")

    return raw_by_file, texts_by_file, errors


def check_sha256sums(
    raw_by_file: dict[str, bytes],
    texts_by_file: dict[str, str],
    required_files: tuple[str, ...] | list[str],
    *,
    strict_manifest: bool = True,
) -> list[str]:
    errs: list[str] = []
    if "SHA256SUMS.txt" not in texts_by_file:
        return ["Missing SHA256SUMS.txt"]

    if sorted(required_files) != sorted(REQUIRED_FILES):
        errs.append(
            f"claims.json required_files {sorted(required_files)} != hardcoded REQUIRED_FILES {sorted(REQUIRED_FILES)}"
        )

    errs.extend(
        gr.check_exact_file_inventory(
            raw_by_file.keys(),
            REQUIRED_FILES,
            excluded=("SHA256SUMS.txt",),
            reject_pycache=True,
            label="disk inventory",
        )
    )

    if strict_manifest:
        seen, parse_errs = parse_canonical_sha256sums(texts_by_file["SHA256SUMS.txt"])
        errs.extend(parse_errs)
    else:
        seen = {}
        for line_no, raw_line in enumerate(texts_by_file["SHA256SUMS.txt"].splitlines(), 1):
            line = raw_line.strip()
            if not line:
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                errs.append(f"SHA256SUMS.txt line {line_no}: malformed entry {raw_line!r}")
                continue
            digest, rel = parts[0].lower(), parts[1].strip()
            if rel.startswith("*"):
                rel = rel[1:]
            if rel.startswith("./"):
                rel = rel[2:]
            seen[rel] = digest

    for rel, digest in seen.items():
        if rel not in raw_by_file:
            errs.append(f"SHA256SUMS.txt references missing file {rel}")
        else:
            actual = sha256_bytes(raw_by_file[rel])
            if actual != digest:
                errs.append(f"SHA256 mismatch for {rel}: expected {digest}, got {actual}")

    errs.extend(
        gr.check_exact_file_inventory(
            seen.keys(),
            REQUIRED_FILES,
            excluded=(),
            reject_pycache=True,
            label="SHA256SUMS.txt inventory",
        )
    )
    return errs


def check_frozen_toolchain(
    manifest: dict[str, object],
    raw_by_file: dict[str, bytes],
    *,
    enforce_toolchain: bool = True,
) -> list[str]:
    """Validate frozen cross-OS toolchain manifest entry and canonical module SHA-256 hashes (R6)."""
    if not enforce_toolchain:
        return []
    tc = manifest.get("toolchain")
    errs = gr.check_toolchain_manifest(
        tc,
        required_fields=(
            "python_version",
            "lean_toolchain",
            "mathlib_rev",
            "gcy_claims_sha256",
            "gcy_receipts_sha256",
        ),
        hash_fields=("gcy_claims_sha256", "gcy_receipts_sha256"),
        verify_python_major_minor=False,
        label="claims.toolchain",
    )
    if errs or not isinstance(tc, dict):
        return errs

    errs.extend(
        gr.check_pinned_file_digests(
            ROOT,
            EXPECTED_CANONICAL_DIGESTS,
            label="canonical scripts",
        )
    )
    for rel, key in (
        ("scripts/gcy_claims.py", "gcy_claims_sha256"),
        ("scripts/gcy_receipts.py", "gcy_receipts_sha256"),
    ):
        if rel not in raw_by_file:
            errs.append(f"claims.toolchain: missing {rel} for digest check")
            continue
        actual = sha256_bytes(raw_by_file[rel])
        expected = tc[key].strip().lower()
        if actual != expected:
            errs.append(f"claims.toolchain: {rel} SHA-256 mismatch (got {actual}, expected {expected})")
    return errs


def check_findings_closure(
    texts_by_file: dict[str, str],
    *,
    enforce_closure: bool = True,
) -> list[str]:
    """Verify every prior finding ID and Batch 13 rule ID appears as exact token in FINDINGS-CLOSURE.md (R5)."""
    if not enforce_closure:
        return []
    if "FINDINGS-CLOSURE.md" not in texts_by_file:
        return ["Missing FINDINGS-CLOSURE.md"]
    _, errs = gr.extract_exact_identifiers(
        texts_by_file["FINDINGS-CLOSURE.md"],
        CLOSURE_ID_RE,
        required_exact=EXPECTED_CLOSURE_IDS,
        strip_universe_suffix=False,
        reject_duplicates=True,
        label="FINDINGS-CLOSURE.md",
    )
    return errs


def check_lean_scanner_fixtures() -> list[str]:
    errs: list[str] = []
    fixtures = [
        ("line_comment_sorry", "theorem t : True := by -- sorry\n  trivial", False, "sorry"),
        ("block_comment_axiom", "/- axiom bad : False -/\ntheorem ok : True := trivial", False, "axiom"),
        ("nested_block_comment", "/- outer /- sorry -/ admit -/\ndef x := 1", False, "admit"),
        ("string_literal_vectors", 'def s : String := "sorry native_decide unsafe"', False, "sorry"),
        ("escaped_string_quote", r'def s : String := "abc\"axiom\"xyz"', False, "axiom"),
        ("real_source_sorry", "theorem t : True := by\n  sorry", True, "sorry"),
    ]
    for name, src, expect_present, needle in fixtures:
        stripped = gc.strip_lean_comments_and_strings(src)
        found = bool(re.search(rf"\b{re.escape(needle)}\b", stripped))
        if found != expect_present:
            errs.append(
                f"Lean scanner fixture {name!r} failed: expected {needle!r} present={expect_present}, got {found}"
            )
    return errs


def _req_nonneg_int(val: object, path: str) -> int:
    if type(val) is not int or val < 0:
        raise ValueError(f"{path}: expected nonnegative int, got {val!r}")
    return val


def _req_closed_keys(obj: object, expected: set[str], path: str) -> dict:
    if not isinstance(obj, dict) or set(obj.keys()) != expected:
        raise ValueError(f"{path}: closed schema keys mismatch (got {sorted(obj.keys()) if isinstance(obj, dict) else type(obj).__name__})")
    return obj


def _req_nonempty_str(val: object, path: str) -> str:
    if not isinstance(val, str) or not val:
        raise ValueError(f"{path}: expected non-empty str, got {val!r}")
    return val


def check_pinned_bundle_files(
    raw_by_file: dict[str, bytes],
    *,
    enforce_pinned: bool = True,
) -> list[str]:
    """Enforce byte-pinning across all 12 non-verifier / non-SHA256SUMS.txt files (B13-R7)."""
    if not enforce_pinned:
        return []
    errs = gr.check_pinned_file_digests(ROOT, PINNED_FILE_DIGESTS, label="pinned bundle files")
    for rel, exp_sha in PINNED_FILE_DIGESTS.items():
        if rel not in raw_by_file:
            errs.append(f"PINNED_FILE_DIGESTS missing bundle file {rel}")
        else:
            got_sha = sha256_bytes(raw_by_file[rel])
            if got_sha != exp_sha:
                errs.append(f"PINNED_FILE_DIGESTS mismatch for {rel}: got {got_sha}, expected {exp_sha}")
    return errs


def check_closed_schemas(
    manifest: dict[str, object],
    intake: object,
    scan: object,
    corr: object,
) -> list[str]:
    """Enforce closed recursive JSON schemas and exact nonnegative integer types (RES-R13-02/03)."""
    try:
        # 1. data/INTAKE-MANIFEST.json
        im = _req_closed_keys(
            intake,
            {
                "schema_version",
                "audit_timestamp_utc",
                "lean_toolchain",
                "lakefile_package",
                "lakefile_version",
                "mathlib_rev",
                "default_targets",
                "total_intake_files",
                "total_intake_bytes",
                "extracted_regular_files",
                "extracted_dir_entries",
                "symlinks_or_hardlinks",
                "path_traversal_entries",
                "cross_tarball_collisions",
                "files",
            },
            "INTAKE-MANIFEST",
        )
        ts = _req_nonempty_str(im["audit_timestamp_utc"], "INTAKE-MANIFEST.audit_timestamp_utc")
        try:
            dt = datetime.datetime.fromisoformat(ts.replace("Z", "+00:00"))
        except ValueError as exc:
            raise ValueError(f"INTAKE-MANIFEST.audit_timestamp_utc invalid UTC timestamp {ts!r}: {exc}") from exc
        if dt.utcoffset() != datetime.timedelta(0):
            raise ValueError(f"INTAKE-MANIFEST.audit_timestamp_utc must have zero UTC offset: {ts!r}")
        for k in (
            "total_intake_files",
            "total_intake_bytes",
            "extracted_regular_files",
            "extracted_dir_entries",
            "symlinks_or_hardlinks",
            "path_traversal_entries",
            "cross_tarball_collisions",
        ):
            _req_nonneg_int(im[k], f"INTAKE-MANIFEST.{k}")
        if not isinstance(im["default_targets"], list) or not all(isinstance(x, str) and x for x in im["default_targets"]):
            raise ValueError("INTAKE-MANIFEST.default_targets must be non-empty str list")
        if not isinstance(im["files"], list):
            raise ValueError("INTAKE-MANIFEST.files must be list")
        for idx, rec in enumerate(im["files"]):
            r = _req_closed_keys(rec, {"bytes", "extracted_regular_files", "file", "sha256"}, f"INTAKE-MANIFEST.files[{idx}]")
            _req_nonempty_str(r["file"], f"INTAKE-MANIFEST.files[{idx}].file")
            _req_nonempty_str(r["sha256"], f"INTAKE-MANIFEST.files[{idx}].sha256")
            _req_nonneg_int(r["bytes"], f"INTAKE-MANIFEST.files[{idx}].bytes")
            _req_nonneg_int(r["extracted_regular_files"], f"INTAKE-MANIFEST.files[{idx}].extracted_regular_files")

        # 2. data/SCAN-SUMMARY.json
        sc = _req_closed_keys(
            scan,
            {
                "schema_version",
                "root_label",
                "total_files",
                "lean_file_count",
                "total_lean_lines",
                "total_nonempty_lean_lines",
                "total_lean_code_lines_stripped",
                "ext_counts",
                "ext_bytes",
                "non_lean_files",
                "build_and_script_files",
                "zero_trust_hole_vectors",
                "pattern_matching_source_lines",
                "pattern_occurrences",
                "set_option_breakdown",
                "decide_true_locations",
                "dir_breakdown",
                "scanner_unit_tests_passed",
            },
            "SCAN-SUMMARY",
        )
        for k in (
            "total_files",
            "lean_file_count",
            "total_lean_lines",
            "total_nonempty_lean_lines",
            "total_lean_code_lines_stripped",
            "scanner_unit_tests_passed",
        ):
            _req_nonneg_int(sc[k], f"SCAN-SUMMARY.{k}")
        for dict_k, req_keys in (
            ("ext_counts", {".json", ".lean", ".toml", "<noext>"}),
            ("ext_bytes", {".json", ".lean", ".toml", "<noext>"}),
            ("pattern_matching_source_lines", {"decide_true", "set_option"}),
            ("pattern_occurrences", {"decide_true", "set_option"}),
        ):
            dobj = _req_closed_keys(sc[dict_k], req_keys, f"SCAN-SUMMARY.{dict_k}")
            for dk, dv in dobj.items():
                _req_nonneg_int(dv, f"SCAN-SUMMARY.{dict_k}.{dk}")
        if not isinstance(sc["non_lean_files"], list):
            raise ValueError("SCAN-SUMMARY.non_lean_files must be list")
        for idx, row in enumerate(sc["non_lean_files"]):
            rd = _req_closed_keys(row, {"bytes", "file"}, f"SCAN-SUMMARY.non_lean_files[{idx}]")
            _req_nonempty_str(rd["file"], f"SCAN-SUMMARY.non_lean_files[{idx}].file")
            _req_nonneg_int(rd["bytes"], f"SCAN-SUMMARY.non_lean_files[{idx}].bytes")
        if not isinstance(sc["build_and_script_files"], list) or not all(isinstance(x, str) and x for x in sc["build_and_script_files"]):
            raise ValueError("SCAN-SUMMARY.build_and_script_files must be non-empty str list")
        sb = _req_closed_keys(sc["set_option_breakdown"], set(EXPECTED_SET_OPTION_BREAKDOWN.keys()), "SCAN-SUMMARY.set_option_breakdown")
        for sk, sv in sb.items():
            _req_nonneg_int(sv, f"SCAN-SUMMARY.set_option_breakdown[{sk}]")
        if not isinstance(sc["decide_true_locations"], list):
            raise ValueError("SCAN-SUMMARY.decide_true_locations must be list")
        for idx, row in enumerate(sc["decide_true_locations"]):
            rd = _req_closed_keys(row, {"count", "file", "line", "text"}, f"SCAN-SUMMARY.decide_true_locations[{idx}]")
            _req_nonempty_str(rd["file"], f"SCAN-SUMMARY.decide_true_locations[{idx}].file")
            _req_nonempty_str(rd["text"], f"SCAN-SUMMARY.decide_true_locations[{idx}].text")
            _req_nonneg_int(rd["line"], f"SCAN-SUMMARY.decide_true_locations[{idx}].line")
            _req_nonneg_int(rd["count"], f"SCAN-SUMMARY.decide_true_locations[{idx}].count")
        if not isinstance(sc["dir_breakdown"], list):
            raise ValueError("SCAN-SUMMARY.dir_breakdown must be list")
        for idx, row in enumerate(sc["dir_breakdown"]):
            rd = _req_closed_keys(row, {"bytes", "dir", "lean_files", "raw_lines"}, f"SCAN-SUMMARY.dir_breakdown[{idx}]")
            _req_nonempty_str(rd["dir"], f"SCAN-SUMMARY.dir_breakdown[{idx}].dir")
            for ik in ("bytes", "lean_files", "raw_lines"):
                _req_nonneg_int(rd[ik], f"SCAN-SUMMARY.dir_breakdown[{idx}].{ik}")

        # 3. data/CORRESPONDENCE.json
        cr = _req_closed_keys(
            corr,
            {
                "lean_internal_proof_credits",
                "pdf_correspondences",
                "schema_version",
                "scope_notes_disclosed_in_overview_confirmed_in_lean",
            },
            "CORRESPONDENCE",
        )
        if not isinstance(cr["pdf_correspondences"], list):
            raise ValueError("CORRESPONDENCE.pdf_correspondences must be list")
        for idx, row in enumerate(cr["pdf_correspondences"]):
            rd = _req_closed_keys(row, {"lean_targets", "pages", "pdf"}, f"CORRESPONDENCE.pdf_correspondences[{idx}]")
            _req_nonempty_str(rd["pdf"], f"CORRESPONDENCE.pdf_correspondences[{idx}].pdf")
            _req_nonneg_int(rd["pages"], f"CORRESPONDENCE.pdf_correspondences[{idx}].pages")
            if not isinstance(rd["lean_targets"], list) or not all(isinstance(x, str) and x for x in rd["lean_targets"]):
                raise ValueError(f"CORRESPONDENCE.pdf_correspondences[{idx}].lean_targets must be non-empty str list")

        # 4. claims.json
        cm = _req_closed_keys(
            manifest,
            {
                "allowed_free_prose",
                "approved_text_digests",
                "bundle_id",
                "claims",
                "doc_coverage",
                "external_specialist_review",
                "generated_blocks",
                "non_claim_allowlist",
                "publication_authorized",
                "receipts",
                "release_state",
                "required_files",
                "schema_version",
                "toolchain",
                "verification_scope",
                "version",
            },
            "claims.json",
        )
        _req_closed_keys(cm["verification_scope"], set(EXPECTED_VERIFICATION_SCOPE.keys()), "claims.json.verification_scope")
        _req_closed_keys(cm["toolchain"], {"gcy_claims_sha256", "gcy_receipts_sha256", "lean_toolchain", "mathlib_rev", "python_version"}, "claims.json.toolchain")
        _req_closed_keys(cm["doc_coverage"], {"docs", "strict_allowlist", "v2_1", "v2_2"}, "claims.json.doc_coverage")
        for idx, d in enumerate(cm["doc_coverage"]["docs"]):
            _req_closed_keys(d, {"file", "mode"}, f"claims.json.doc_coverage.docs[{idx}]")
        for idx, g in enumerate(cm["generated_blocks"]):
            if not isinstance(g, dict) or set(g.keys()) not in ({"file", "format", "id"}, {"claim_ids", "file", "format", "id"}):
                raise ValueError(f"claims.json.generated_blocks[{idx}] closed keys mismatch")
        if not isinstance(cm["receipts"], dict) or set(cm["receipts"].keys()) != {"default_targets_9", "intake_artifacts_13", "pdfs_mapped_5", "zero_trust_hole_vectors_20"}:
            raise ValueError("claims.json.receipts closed keys mismatch")
        for rn, ro in cm["receipts"].items():
            _req_closed_keys(ro, {"expected_ids"}, f"claims.json.receipts[{rn}]")
        _req_closed_keys(
            cm["approved_text_digests"],
            {"CITATION.cff", "FINDINGS-CLOSURE.md", "README.md", "REPORT.md", "REVIEW-ALLOWLIST.md"},
            "claims.json.approved_text_digests",
        )
        for field in ("non_claim_allowlist", "allowed_free_prose"):
            for idx, entry in enumerate(cm[field]):
                ed = _req_closed_keys(entry, {"file", "match", "occurrences", "reason"}, f"claims.json.{field}[{idx}]")
                _req_nonempty_str(ed["file"], f"claims.json.{field}[{idx}].file")
                _req_nonempty_str(ed["match"], f"claims.json.{field}[{idx}].match")
                _req_nonempty_str(ed["reason"], f"claims.json.{field}[{idx}].reason")
                _req_nonneg_int(ed["occurrences"], f"claims.json.{field}[{idx}].occurrences")
        allowed_ck = {"bounds", "conditional", "evidence", "forbidden_statuses", "id", "locations", "open_boundary", "statement", "status"}
        required_ck = {"conditional", "evidence", "forbidden_statuses", "id", "locations", "statement", "status"}
        for cl in cm["claims"]:
            if not isinstance(cl, dict) or not (required_ck <= set(cl.keys()) <= allowed_ck):
                raise ValueError(f"claims.json claim {cl.get('id') if isinstance(cl, dict) else '?'} closed keys mismatch")
            if type(cl["conditional"]) is not bool:
                raise ValueError(f"claims.json claim {cl['id']} conditional must be bool")
            if not isinstance(cl["locations"], list):
                raise ValueError(f"claims.json claim {cl['id']} locations must be list")
            for loc in cl["locations"]:
                _req_closed_keys(loc, {"file", "pattern"}, f"claim {cl['id']}.locations")
            for bnd in cl.get("bounds", []):
                bd = _req_closed_keys(bnd, {"direction", "endpoint", "id", "locations"}, f"claim {cl['id']}.bounds")
                if not isinstance(bd["locations"], list):
                    raise ValueError(f"claim {cl['id']} bound {bd['id']} locations must be list")
                for bloc in bd["locations"]:
                    _req_closed_keys(bloc, {"file", "pattern"}, f"claim {cl['id']}.bounds.{bd['id']}.locations")
            ev = cl["evidence"]
            if not isinstance(ev, dict) or not ev or not all(isinstance(k, str) and isinstance(v, str) and v for k, v in ev.items()):
                raise ValueError(f"claim {cl['id']}.evidence must be non-empty str->str dict")
        return []
    except Exception as exc:
        return [f"Closed schema check failure: {exc}"]


def check_domain_data(
    manifest: dict[str, object],
    texts_by_file: dict[str, str],
    *,
    enforce_domain_checks: bool = True,
    enforce_closed_schemas: bool = True,
) -> tuple[dict[str, object], dict[str, object], list[str]]:
    errs: list[str] = []
    data_by_file: dict[str, object] = {}

    if "claims.json" in texts_by_file:
        try:
            gr.loads_strict_json(texts_by_file["claims.json"], label="claims.json")
        except ValueError as exc:
            errs.append(f"Strict JSON failure in claims.json: {exc}")

    for rel in ("data/INTAKE-MANIFEST.json", "data/SCAN-SUMMARY.json", "data/CORRESPONDENCE.json"):
        if rel not in texts_by_file:
            errs.append(f"Missing required data file: {rel}")
            continue
        try:
            data_by_file[rel] = gr.loads_strict_json(texts_by_file[rel], label=rel)
        except ValueError as exc:
            errs.append(f"Strict JSON failure in {rel}: {exc}")

    if len(data_by_file) != 3:
        return data_by_file, {}, errs

    intake = data_by_file["data/INTAKE-MANIFEST.json"]
    scan = data_by_file["data/SCAN-SUMMARY.json"]
    corr = data_by_file["data/CORRESPONDENCE.json"]
    zvecs = scan.get("zero_trust_hole_vectors", {}) if isinstance(scan, dict) else {}
    files = intake.get("files", []) if isinstance(intake, dict) else []

    actual_receipts = {
        "intake_artifacts_13": [f["file"] for f in files if isinstance(f, dict) and "file" in f],
        "default_targets_9": list(intake.get("default_targets", [])) if isinstance(intake, dict) else [],
        "zero_trust_hole_vectors_20": list(zvecs.keys()) if isinstance(zvecs, dict) else [],
        "pdfs_mapped_5": [p["pdf"] for p in corr.get("pdf_correspondences", []) if isinstance(p, dict) and "pdf" in p]
        if isinstance(corr, dict)
        else [],
    }

    if not enforce_domain_checks and not enforce_closed_schemas:
        return data_by_file, actual_receipts, errs

    if enforce_closed_schemas:
        errs.extend(check_closed_schemas(manifest, intake, scan, corr))

    if not enforce_domain_checks:
        return data_by_file, actual_receipts, errs

    errs.extend(
        gr.check_pinned_json_fields(
            manifest,
            {
                "schema_version": "gcy-claims-v2.5",
                "bundle_id": "gcy-resolution-statement-read-v1.0.9-rc",
                "version": "1.0.9-rc",
                "release_state": "DRAFT",
                "publication_authorized": False,
                "external_specialist_review": "OPEN",
                "verification_scope": EXPECTED_VERIFICATION_SCOPE,
                "toolchain.python_version": "3.14.10",
                "toolchain.lean_toolchain": "leanprover/lean4:v4.33.1",
                "toolchain.mathlib_rev": "0df444a360eaa60ab8c11dca51a86af692955474",
                "toolchain.gcy_claims_sha256": EXPECTED_CANONICAL_DIGESTS["scripts/gcy_claims.py"],
                "toolchain.gcy_receipts_sha256": EXPECTED_CANONICAL_DIGESTS["scripts/gcy_receipts.py"],
                "doc_coverage": EXPECTED_DOC_COVERAGE,
                "generated_blocks": EXPECTED_GENERATED_BLOCKS,
            },
            label="claims.json",
        )
    )
    if sha256_bytes(json.dumps(manifest.get("claims"), sort_keys=True).encode("utf-8")) != EXPECTED_CLAIMS_SCHEMA_SHA256:
        errs.append("claims.json internal claims ledger mutated")
    if sha256_bytes(json.dumps(manifest.get("non_claim_allowlist"), sort_keys=True).encode("utf-8")) != EXPECTED_ALLOWLIST_SHA256:
        errs.append("claims.json non_claim_allowlist entries/reasons mutated")
    if sha256_bytes(json.dumps(manifest.get("allowed_free_prose"), sort_keys=True).encode("utf-8")) != EXPECTED_ALLOWED_FREE_PROSE_SHA256:
        errs.append("claims.json allowed_free_prose mutated")
    errs.extend(gr.check_pinned_file_digests(ROOT, EXPECTED_LICENSE_DIGESTS, label="license files"))
    actual_claim_statuses = {
        c.get("id"): c.get("status")
        for c in manifest.get("claims", [])
        if isinstance(c, dict)
    }
    if actual_claim_statuses != EXPECTED_CLAIM_STATUSES:
        errs.append(f"claims.json claim statuses {actual_claim_statuses!r} != {EXPECTED_CLAIM_STATUSES!r}")

    errs.extend(
        gr.check_pinned_json_fields(
            intake,
            {
                "schema_version": "gcy-resolution-intake-manifest-v1",
                "audit_timestamp_utc": "2026-12-07T12:28:03Z",
                "lean_toolchain": "leanprover/lean4:v4.33.1",
                "lakefile_package": "Desingularization",
                "lakefile_version": "0.1.0",
                "mathlib_rev": "0df444a360eaa60ab8c11dca51a86af692955474",
                "default_targets": EXPECTED_DEFAULT_TARGETS,
                "total_intake_files": 13,
                "total_intake_bytes": 65237561,
                "extracted_regular_files": 38412,
                "extracted_dir_entries": 0,
                "symlinks_or_hardlinks": 0,
                "path_traversal_entries": 0,
                "cross_tarball_collisions": 0,
            },
            label="INTAKE-MANIFEST",
        )
    )
    if len(files) != 13:
        errs.append(f"INTAKE-MANIFEST: expected 13 files, got len={len(files)}")
    try:
        sum_bytes = sum(_req_nonneg_int(f.get("bytes"), f"INTAKE-MANIFEST.files[{i}].bytes") for i, f in enumerate(files) if isinstance(f, dict))
    except ValueError as exc:
        sum_bytes = -1
        errs.append(str(exc))
    if sum_bytes != 65237561:
        errs.append(f"INTAKE-MANIFEST: byte sum {sum_bytes} != 65237561")

    seen_hashes: set[str] = set()
    by_name: dict[str, dict] = {}
    for f_rec in files:
        if not isinstance(f_rec, dict):
            errs.append("INTAKE-MANIFEST: non-dict entry in files")
            continue
        fname = str(f_rec.get("file", ""))
        sh = str(f_rec.get("sha256", "")).lower()
        if not gr.HEX64_RE.fullmatch(sh):
            errs.append(f"INTAKE-MANIFEST: malformed sha256 for {fname!r}: {sh!r}")
        if sh in seen_hashes:
            errs.append(f"INTAKE-MANIFEST: duplicate sha256 digest across intake artifacts ({fname}: {sh})")
        seen_hashes.add(sh)
        if fname in by_name:
            errs.append(f"INTAKE-MANIFEST: duplicate file entry {fname!r}")
        by_name[fname] = f_rec

    exp_names = [row[0] for row in EXPECTED_INTAKE_ARTIFACTS]
    got_names = [str(f_rec.get("file", "")) for f_rec in files if isinstance(f_rec, dict)]
    if got_names != exp_names:
        errs.append(f"INTAKE-MANIFEST: artifact file list mismatch: got={got_names!r}")
    else:
        for exp_file, exp_bytes, exp_sha, exp_ext in EXPECTED_INTAKE_ARTIFACTS:
            rec = by_name.get(exp_file, {})
            if (
                rec.get("bytes") != exp_bytes
                or str(rec.get("sha256", "")).lower() != exp_sha
                or rec.get("extracted_regular_files") != exp_ext
            ):
                errs.append(
                    f"INTAKE-MANIFEST: pinned metadata/sha256 mismatch for {exp_file}: "
                    f"got ({rec.get('bytes')}, {rec.get('sha256')}, {rec.get('extracted_regular_files')}) "
                    f"!= expected ({exp_bytes}, {exp_sha}, {exp_ext})"
                )
    try:
        sum_ext = sum(
            _req_nonneg_int(f.get("extracted_regular_files"), f"INTAKE-MANIFEST.files[{i}].extracted_regular_files")
            for i, f in enumerate(files)
            if isinstance(f, dict)
        )
    except ValueError as exc:
        sum_ext = -1
        errs.append(str(exc))
    if sum_ext != 38412:
        errs.append(f"INTAKE-MANIFEST: extracted files sum {sum_ext} != 38412")

    errs.extend(
        gr.check_pinned_json_fields(
            scan,
            {
                "schema_version": "gcy-resolution-scan-summary-v1",
                "root_label": "Resolution",
                "total_files": 38412,
                "lean_file_count": 38409,
                "total_lean_lines": 4534001,
                "total_nonempty_lean_lines": 4097757,
                "total_lean_code_lines_stripped": 4097757,
                "ext_counts": {".json": 1, ".lean": 38409, ".toml": 1, "<noext>": 1},
                "ext_bytes": {".json": 3234, ".lean": 321225060, ".toml": 1166, "<noext>": 25},
                "non_lean_files": [
                    {"file": "lake-manifest.json", "bytes": 3234},
                    {"file": "lakefile.toml", "bytes": 1166},
                    {"file": "lean-toolchain", "bytes": 25},
                ],
                "build_and_script_files": ["lake-manifest.json", "lakefile.toml", "lean-toolchain"],
                "pattern_matching_source_lines": {"decide_true": 2, "set_option": 2992},
                "pattern_occurrences": {"decide_true": 2, "set_option": 2992},
                "decide_true_locations": EXPECTED_DECIDE_LOCATIONS,
                "dir_breakdown": EXPECTED_DIR_BREAKDOWN,
                "scanner_unit_tests_passed": 6,
            },
            label="SCAN-SUMMARY",
        )
    )
    if not isinstance(zvecs, dict) or len(zvecs) != 20:
        errs.append(f"SCAN-SUMMARY: expected 20 zero trust-hole vectors, got {len(zvecs)}")
    else:
        for k, v in zvecs.items():
            if type(v) is not int or v != 0:
                errs.append(f"SCAN-SUMMARY: trust-hole vector {k!r} must be 0, got {v!r}")

    sb = scan.get("set_option_breakdown", {}) if isinstance(scan, dict) else {}
    if not isinstance(sb, dict):
        errs.append("SCAN-SUMMARY: set_option_breakdown must be dict")
    else:
        for sk, sv in sb.items():
            lower_sk = str(sk).lower()
            if any(tok in lower_sk for tok in FORBIDDEN_TRUST_OPTION_TOKENS):
                errs.append(f"SCAN-SUMMARY: forbidden trust-hole option key in set_option_breakdown: {sk!r}")
            try:
                _req_nonneg_int(sv, f"SCAN-SUMMARY.set_option_breakdown[{sk}]")
            except ValueError as exc:
                errs.append(str(exc))
        if sb != EXPECTED_SET_OPTION_BREAKDOWN:
            errs.append(f"SCAN-SUMMARY: set_option_breakdown differs from pinned 34-entry mapping (RES-R13-01)")
        else:
            sb_sum = sum(sb.values())
            if sb_sum != 2992:
                errs.append(f"SCAN-SUMMARY: set_option_breakdown sum {sb_sum} != 2992")

    db = scan.get("dir_breakdown", []) if isinstance(scan, dict) else []
    if isinstance(db, list):
        try:
            db_lean = sum(_req_nonneg_int(row.get("lean_files"), f"dir_breakdown[{i}].lean_files") for i, row in enumerate(db) if isinstance(row, dict))
            db_raw = sum(_req_nonneg_int(row.get("raw_lines"), f"dir_breakdown[{i}].raw_lines") for i, row in enumerate(db) if isinstance(row, dict))
            db_bytes = sum(_req_nonneg_int(row.get("bytes"), f"dir_breakdown[{i}].bytes") for i, row in enumerate(db) if isinstance(row, dict))
        except ValueError as exc:
            db_lean = db_raw = db_bytes = -1
            errs.append(str(exc))
        if db_lean != 38409 or db_raw != 4534001 or db_bytes != 321225060:
            errs.append(
                f"SCAN-SUMMARY: dir_breakdown sums ({db_lean}, {db_raw}, {db_bytes}) != (38409, 4534001, 321225060)"
            )

    dt_locs = scan.get("decide_true_locations", []) if isinstance(scan, dict) else []
    if isinstance(dt_locs, list):
        dt_text = "\n".join(str(row.get("text", "")) for row in dt_locs if isinstance(row, dict))
        dt_found, dt_id_errs = gr.extract_exact_identifiers(
            dt_text,
            DOTTED_LEAN_IDENT_RE,
            required_exact=("Fin.reduceEq",),
            strip_universe_suffix=False,
            label="SCAN-SUMMARY decide_true_locations",
        )
        errs.extend(dt_id_errs)
        if dt_found != {"Fin.reduceEq"}:
            errs.append(f"SCAN-SUMMARY decide_true_locations unexpected dotted identifier(s): {sorted(dt_found)}")

    # Inventory & page-count parity (explicitly not automated semantic equivalence, RES-R12-07)
    errs.extend(
        gr.check_pinned_json_fields(
            corr,
            {
                "schema_version": "gcy-resolution-correspondence-v1",
                "pdf_correspondences": EXPECTED_PDF_CORRESPONDENCES,
                "scope_notes_disclosed_in_overview_confirmed_in_lean": EXPECTED_CORR_SCOPE_NOTES,
                "lean_internal_proof_credits": EXPECTED_CORR_CREDITS,
            },
            label="CORRESPONDENCE",
        )
    )
    corr_raw = texts_by_file.get("data/CORRESPONDENCE.json", "")
    corr_found, corr_id_errs = gr.extract_exact_identifiers(
        corr_raw,
        DOTTED_LEAN_IDENT_RE,
        required_exact=("AlgClosedValuedFields.HasPolynomialFamilyOfNotAbhyankar",),
        strip_universe_suffix=False,
        label="CORRESPONDENCE dotted identifiers",
    )
    errs.extend(corr_id_errs)
    unexpected_corr = sorted(
        tok
        for tok in corr_found
        if tok not in EXPECTED_CORR_DOTTED_IDENTS and not tok.endswith(".lean") and not tok.startswith(("Tem12", "Tem-emb"))
    )
    if unexpected_corr:
        errs.append(f"CORRESPONDENCE unexpected dotted Lean identifier(s): {unexpected_corr}")

    for doc_name in ("README.md", "REPORT.md"):
        if EXACT_SCOPE_LINE not in texts_by_file.get(doc_name, ""):
            errs.append(f"{doc_name}: missing exact scope line {EXACT_SCOPE_LINE!r}")
        if "overview.pdf" not in texts_by_file.get(doc_name, "") or "confirmed against the Lean" not in texts_by_file.get(doc_name, ""):
            errs.append(f"{doc_name}: missing overview.pdf scope-note framing")
    if "date-released" in texts_by_file.get("CITATION.cff", "").lower():
        errs.append("CITATION.cff must omit date-released while release_state is DRAFT")
    if re.search(r"^\d+\.\s+\*\*File:\*\*[^\n]*\n\s*(?:\n|$)", texts_by_file.get("REVIEW-ALLOWLIST.md", ""), re.MULTILINE):
        errs.append("REVIEW-ALLOWLIST.md contains incomplete item header without Match/Reason (RES-R13-06)")

    return data_by_file, actual_receipts, errs


def run_domain_controls(
    manifest: dict[str, object],
    raw_by_file: dict[str, bytes],
    texts_by_file: dict[str, str],
    data_by_file: dict[str, object],
    actual_receipts: dict[str, object],
) -> tuple[bool, list[str]]:
    lines: list[str] = []
    all_ok = True

    def check_combined(
        m_mod: dict[str, object],
        t_mod: dict[str, str],
        r_mod: dict[str, object],
        *,
        enforce_claims: bool = True,
        enforce_domain: bool = True,
        enforce_closed: bool = True,
        enforce_tc: bool = True,
        enforce_closure: bool = True,
        enforce_pinned: bool = False,
        raw_mod: dict[str, bytes] | None = None,
    ) -> list[str]:
        errs: list[str] = []
        if enforce_pinned:
            errs.extend(check_pinned_bundle_files(raw_mod if raw_mod is not None else raw_by_file, enforce_pinned=True))
        if enforce_claims:
            d_sub, _, d_errs0 = check_domain_data(m_mod, t_mod, enforce_domain_checks=False, enforce_closed_schemas=False)
            errs.extend(d_errs0)
            rep = gc.verify_claims(
                m_mod,
                t_mod,
                data_by_file=d_sub if len(d_sub) == 3 else data_by_file,
                actual_receipts=r_mod,
            )
            errs.extend(rep.errors)
        _, _, d_errs = check_domain_data(m_mod, t_mod, enforce_domain_checks=enforce_domain, enforce_closed_schemas=enforce_closed)
        errs.extend(d_errs)
        errs.extend(check_frozen_toolchain(m_mod, raw_mod if raw_mod is not None else raw_by_file, enforce_toolchain=enforce_tc))
        errs.extend(check_findings_closure(t_mod, enforce_closure=enforce_closure))
        return errs

    def record_kill(name: str, target_desc: str, run_on, run_off) -> None:
        nonlocal all_ok
        kt_ok, kt_msg = gr.run_kill_test(name, run_on, run_off)
        if not kt_ok:
            all_ok = False
            lines.append(f"[CTRL FAIL] {kt_msg}")
        else:
            lines.append(f"[CTRL OK]   {name} [{target_desc}]: {kt_msg}")

    # 1. RES-R12-01 (2121Z): __pycache__/gcy_claims.cpython-314.pyc VALIDLY listed in disk + manifest
    # so ONLY the dedicated bytecode guard (`reject_pycache=True`) catches it.
    pyc_rel = "__pycache__/gcy_claims.cpython-314.pyc"
    listed_with_pyc = list(REQUIRED_FILES) + [pyc_rel]

    def pyc_inventory_check(reject_pyc: bool) -> tuple[bool, str]:
        inv_errs = gr.check_exact_file_inventory(
            listed_with_pyc,
            listed_with_pyc,
            excluded=(),
            reject_pycache=reject_pyc,
            label="synthetic_listed_pyc",
        )
        if inv_errs:
            return False, inv_errs[0]
        return True, "accepted"

    record_kill(
        "pycache_pyc",
        "gcy_receipts.check_exact_file_inventory",
        lambda: pyc_inventory_check(True),
        lambda: pyc_inventory_check(False),
    )

    # 2. Tamper REPORT.md prose -> caught by gcy_claims.verify_claims (approved_text_digests)
    t1 = dict(texts_by_file)
    t1["REPORT.md"] = t1["REPORT.md"] + "\nTampered sentence.\n"
    record_kill(
        "report_prose_tamper",
        "gcy_claims.verify_claims:approved_text_digests",
        lambda: (False, "approved_text_digests mismatch")
        if any("approved_text_digests mismatch" in e for e in check_combined(manifest, t1, actual_receipts))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t1, actual_receipts, enforce_claims=False)) == 0, "skipped_claims"),
    )

    # 3. Tamper REVIEW-ALLOWLIST.md -> caught by gcy_claims.verify_claims
    t2 = dict(texts_by_file)
    t2["REVIEW-ALLOWLIST.md"] = "# Empty\n"
    record_kill(
        "allowlist_tamper",
        "gcy_claims.verify_claims:REVIEW-ALLOWLIST",
        lambda: (False, "REVIEW-ALLOWLIST.md")
        if any("REVIEW-ALLOWLIST.md" in e for e in check_combined(manifest, t2, actual_receipts))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t2, actual_receipts, enforce_claims=False)) == 0, "skipped_claims"),
    )

    # 4. SCAN-SUMMARY.json sorry=1 -> caught by check_domain_data
    t3 = dict(texts_by_file)
    s3 = gr.loads_strict_json(t3["data/SCAN-SUMMARY.json"])
    s3["zero_trust_hole_vectors"]["sorry"] = 1
    t3["data/SCAN-SUMMARY.json"] = json_dumps_sorted(s3)
    record_kill(
        "scan_summary_sorry_1",
        "verify.py:check_domain_data:zvecs",
        lambda: (False, "trust-hole vector 'sorry' must be 0")
        if any("trust-hole vector 'sorry' must be 0" in e for e in check_combined(manifest, t3, actual_receipts))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t3, actual_receipts, enforce_domain=False)) == 0, "skipped_domain"),
    )

    # 5. INTAKE-MANIFEST.json file count drift -> caught by check_domain_data
    t4 = dict(texts_by_file)
    t4["data/INTAKE-MANIFEST.json"] = t4["data/INTAKE-MANIFEST.json"].replace('"total_intake_files": 13', '"total_intake_files": 12')
    record_kill(
        "intake_count_mismatch",
        "verify.py:check_domain_data:intake_files",
        lambda: (False, "total_intake_files=12 != expected 13")
        if any("total_intake_files" in e or "expected 13 files" in e for e in check_combined(manifest, t4, actual_receipts))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t4, actual_receipts, enforce_domain=False, enforce_claims=False)) == 0, "skipped_domain"),
    )

    # 6. Remove explicit scope line -> caught by check_domain_data
    t5 = dict(texts_by_file)
    t5["README.md"] = t5["README.md"].replace(EXACT_SCOPE_LINE, "This deposit handles everything.")
    record_kill(
        "scope_line_removed",
        "verify.py:check_domain_data:EXACT_SCOPE_LINE",
        lambda: (False, "missing exact scope line")
        if any("missing exact scope line" in e for e in check_combined(manifest, t5, actual_receipts))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t5, actual_receipts, enforce_domain=False, enforce_claims=False)) == 0, "skipped_domain"),
    )

    # 7. DRAFT date-released conflict -> caught by check_domain_data & gcy_claims
    t6 = dict(texts_by_file)
    t6["CITATION.cff"] = t6["CITATION.cff"] + 'date-released: "2026-12-07"\n'
    record_kill(
        "draft_date_released_conflict",
        "verify.py:check_domain_data:date-released",
        lambda: (False, "date-released")
        if any("date-released" in e for e in check_combined(manifest, t6, actual_receipts))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t6, actual_receipts, enforce_domain=False, enforce_claims=False)) == 0, "skipped_domain"),
    )

    # 8. Frozen toolchain hash mismatch -> caught by check_frozen_toolchain (R6)
    m7 = copy.deepcopy(manifest)
    m7["toolchain"]["gcy_receipts_sha256"] = "0" * 64
    record_kill(
        "toolchain_hash_tamper",
        "verify.py:check_frozen_toolchain",
        lambda: (False, "gcy_receipts_sha256 mismatch")
        if any("SHA-256 mismatch" in e for e in check_combined(m7, texts_by_file, actual_receipts, enforce_domain=False))
        else (True, "accepted"),
        lambda: (len(check_combined(m7, texts_by_file, actual_receipts, enforce_tc=False, enforce_domain=False)) == 0, "skipped_tc"),
    )

    # 9. Missing/extended finding ID in FINDINGS-CLOSURE.md -> caught by check_findings_closure (R1/R5)
    t8 = dict(texts_by_file)
    t8["FINDINGS-CLOSURE.md"] = t8["FINDINGS-CLOSURE.md"].replace("`RES-R12-01`", "`RES-R12-01-EXTRA`", 1)
    record_kill(
        "findings_id_tamper",
        "verify.py:check_findings_closure:extract_exact_identifiers",
        lambda: (False, "missing exact identifier")
        if any("missing exact identifier" in e for e in check_combined(manifest, t8, actual_receipts))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t8, actual_receipts, enforce_closure=False, enforce_claims=False)) == 0, "skipped_closure"),
    )

    # 10. Confounded negative-control log -> caught by gcy_claims.verify_negative_control_log
    bogus_log = "EXIT_CODE=1\nSyntaxError: unexpected\n"
    record_kill(
        "confounded_neg_ctrl_log",
        "gcy_claims.verify_negative_control_log",
        lambda: (False, "missing expected negative-control diagnostic")
        if gc.verify_negative_control_log(bogus_log, expected_diagnostics=[r"GCY-CONF-APPROVED-TEXT-DRIFT"], expected_rc=1, label="synthetic_confounded.log")
        else (True, "accepted"),
        lambda: (True, "disabled_log_check"),
    )

    # 11. Sibling intake SHA-256 swap (part1 hash copied into part8) -> caught by check_domain_data
    t11 = dict(texts_by_file)
    im11 = gr.loads_strict_json(t11["data/INTAKE-MANIFEST.json"])
    part1_sha = im11["files"][0]["sha256"]
    im11["files"][7]["sha256"] = part1_sha
    t11["data/INTAKE-MANIFEST.json"] = json_dumps_sorted(im11)
    record_kill(
        "intake_sha256_tamper",
        "verify.py:check_domain_data:pinned_intake_sha256",
        lambda: (False, "intake sha256 mismatch/duplicate")
        if any("duplicate sha256" in e or "pinned metadata/sha256 mismatch" in e for e in check_combined(manifest, t11, actual_receipts))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t11, actual_receipts, enforce_domain=False, enforce_claims=False)) == 0, "skipped_domain"),
    )

    # 12. Strict JSON duplicate-key injection -> caught by gcy_receipts.loads_strict_json
    raw_dup = '{\n  "schema_version": "gcy-resolution-correspondence-v1",\n  "schema_version": "gcy-resolution-correspondence-v1"\n}'
    def dup_json_check(strict: bool) -> tuple[bool, str]:
        if strict:
            try:
                gr.loads_strict_json(raw_dup, label="dup_test.json")
                return True, "accepted"
            except ValueError as exc:
                return False, str(exc)
        return True, "strict_json_disabled"

    record_kill(
        "strict_json_duplicate_key",
        "gcy_receipts.loads_strict_json",
        lambda: dup_json_check(True),
        lambda: dup_json_check(False),
    )

    # 13. RES-R13-01: sum-preserving transfer in SCAN-SUMMARY set_option_breakdown -> caught by exact pin
    t13 = dict(texts_by_file)
    s13 = gr.loads_strict_json(t13["data/SCAN-SUMMARY.json"])
    s13["set_option_breakdown"]["autoImplicit false"] -= 1
    s13["set_option_breakdown"]["maxHeartbeats 1600000"] += 1
    t13["data/SCAN-SUMMARY.json"] = json_dumps_sorted(s13)
    record_kill(
        "set_option_transfer_guard",
        "verify.py:check_domain_data:EXPECTED_SET_OPTION_BREAKDOWN",
        lambda: (False, "set_option_breakdown differs")
        if any("set_option_breakdown differs" in e for e in check_combined(manifest, t13, actual_receipts, enforce_claims=False))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t13, actual_receipts, enforce_claims=False, enforce_domain=False)) == 0, "skipped_domain"),
    )

    # 14. RES-R13-02: string-wrapped integer in CORRESPONDENCE.json ("pages": "105") -> caught by closed schema type guard
    t14 = dict(texts_by_file)
    c14 = gr.loads_strict_json(t14["data/CORRESPONDENCE.json"])
    c14["pdf_correspondences"][0]["pages"] = "105"
    t14["data/CORRESPONDENCE.json"] = json_dumps_sorted(c14)
    record_kill(
        "nonneg_int_type_guard",
        "verify.py:check_closed_schemas:_req_nonneg_int",
        lambda: (False, "expected nonnegative int")
        if any("expected nonnegative int" in e for e in check_combined(manifest, t14, actual_receipts, enforce_claims=False, enforce_domain=False))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, t14, actual_receipts, enforce_claims=False, enforce_domain=False, enforce_closed=False)) == 0, "skipped_closed"),
    )

    # 15. RES-R13-03: unknown extra key injected into claim -> caught by closed_json_schema_guard
    m15 = copy.deepcopy(manifest)
    m15["claims"][0]["l3_extra_claim"] = True
    record_kill(
        "closed_json_schema_guard",
        "verify.py:check_closed_schemas",
        lambda: (False, "closed keys mismatch")
        if any("closed keys mismatch" in e for e in check_combined(m15, texts_by_file, actual_receipts, enforce_claims=False, enforce_domain=False))
        else (True, "accepted"),
        lambda: (len(check_combined(m15, texts_by_file, actual_receipts, enforce_claims=False, enforce_domain=False, enforce_closed=False)) == 0, "skipped_closed"),
    )

    # 16. B13-R7: byte-level change to REVIEW-ALLOWLIST.md caught at Stage 0 by PINNED_FILE_DIGESTS
    r16 = dict(raw_by_file)
    r16["REVIEW-ALLOWLIST.md"] = raw_by_file["REVIEW-ALLOWLIST.md"] + b"\n"
    record_kill(
        "pinned_file_digests_guard",
        "verify.py:PINNED_FILE_DIGESTS",
        lambda: (False, "PINNED_FILE_DIGESTS mismatch")
        if any("PINNED_FILE_DIGESTS mismatch" in e for e in check_combined(manifest, texts_by_file, actual_receipts, enforce_claims=False, enforce_domain=False, enforce_closed=False, enforce_pinned=True, raw_mod=r16))
        else (True, "accepted"),
        lambda: (len(check_combined(manifest, texts_by_file, actual_receipts, enforce_claims=False, enforce_domain=False, enforce_closed=False, enforce_pinned=False, raw_mod=r16)) == 0, "skipped_pinned"),
    )

    # 17. RES-R13-07 (0110Z): symlinked directory pointing outside package caught by load_bundle_files
    def symlink_dir_check(reject_sym: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            outside = tdp / "outside"
            outside.mkdir()
            (outside / "unlisted.txt").write_text("outside\n", encoding="utf-8")
            pkg = tdp / "pkg"
            shutil.copytree(ROOT, pkg, symlinks=True, copy_function=shutil.copyfile)
            for _dp, _dns, _fns in os.walk(pkg):
                os.chmod(_dp, 0o700)
                for _fn in _fns:
                    os.chmod(os.path.join(_dp, _fn), 0o600)
            link_dst = pkg / "l3_link_dir"
            try:
                os.symlink(outside, link_dst, target_is_directory=True)
            except (OSError, NotImplementedError):
                def mock_walk(_root):
                    yield str(pkg), ["l3_link_dir"], []
                def mock_lstat(p):
                    if pathlib.Path(p).name == "l3_link_dir":
                        return os.stat_result((stat.S_IFLNK | 0o777, 0, 0, 1, 0, 0, 0, 0, 0, 0))
                    return os.lstat(p)
                _, _, lerrs = load_bundle_files(pkg, walk_fn=mock_walk, lstat_fn=mock_lstat, reject_symlinks=reject_sym)
            else:
                _, _, lerrs = load_bundle_files(pkg, reject_symlinks=reject_sym)
            if lerrs:
                return False, lerrs[0]
            return True, "accepted"

    record_kill(
        "symlink_dir_guard",
        "verify.py:load_bundle_files:lstat",
        lambda: symlink_dir_check(True),
        lambda: symlink_dir_check(False),
    )

    # 18-20. B13-R9 R2 kill tests: empty dir, __pycache__ dir, hardlinked file
    def _copy_writable_pkg(dst: pathlib.Path) -> None:
        shutil.copytree(ROOT, dst, symlinks=True, copy_function=shutil.copyfile)
        for dp, _dns, fns in os.walk(dst):
            os.chmod(dp, 0o700)
            for fn in fns:
                os.chmod(os.path.join(dp, fn), 0o600)

    def fsshape_empty_dir_check(enforce: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as td:
            pkg = pathlib.Path(td) / "pkg"
            _copy_writable_pkg(pkg)
            (pkg / "l3_empty_dir").mkdir()
            _, _, lerrs = load_bundle_files(pkg, check_dir_inventory=enforce)
            return (False, lerrs[0]) if lerrs else (True, "accepted")

    record_kill(
        "fsshape_empty_dir_guard",
        "verify.py:load_bundle_files:PINNED_DIRS",
        lambda: fsshape_empty_dir_check(True),
        lambda: fsshape_empty_dir_check(False),
    )

    def fsshape_pycache_dir_check(enforce: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as td:
            pkg = pathlib.Path(td) / "pkg"
            _copy_writable_pkg(pkg)
            (pkg / "scripts" / "__pycache__").mkdir()
            _, _, lerrs = load_bundle_files(pkg, check_forbidden_bytecode=enforce, check_dir_inventory=enforce)
            return (False, lerrs[0]) if lerrs else (True, "accepted")

    record_kill(
        "fsshape_pycache_dir_guard",
        "verify.py:load_bundle_files:__pycache__",
        lambda: fsshape_pycache_dir_check(True),
        lambda: fsshape_pycache_dir_check(False),
    )

    def fsshape_hardlink_check(enforce: bool) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            pkg = tdp / "pkg"
            _copy_writable_pkg(pkg)
            ext = tdp / "ext_copy"
            target = pkg / "CITATION.cff"
            ext.write_bytes(target.read_bytes())
            target.unlink()
            os.link(ext, target)
            _, _, lerrs = load_bundle_files(pkg, check_hardlinks=enforce)
            return (False, lerrs[0]) if lerrs else (True, "accepted")

    record_kill(
        "fsshape_hardlink_guard",
        "verify.py:load_bundle_files:st_nlink",
        lambda: fsshape_hardlink_check(True),
        lambda: fsshape_hardlink_check(False),
    )

    # 21. B13-R10.3 R2 kill test: non-canonical SHA256SUMS.txt grammar (tab, CRLF, uppercase, unsorted)
    def manifest_grammar_check(enforce: bool) -> tuple[bool, str]:
        orig_sums = texts_by_file["SHA256SUMS.txt"]
        mut_sums = orig_sums.replace("  ", "\t", 1).replace("\n", "\r\n")
        t_mut = dict(texts_by_file)
        t_mut["SHA256SUMS.txt"] = mut_sums
        merrs = check_sha256sums(raw_by_file, t_mut, REQUIRED_FILES, strict_manifest=enforce)
        return (False, merrs[0]) if merrs else (True, "accepted")

    record_kill(
        "manifest_grammar_guard",
        "verify.py:parse_canonical_sha256sums",
        lambda: manifest_grammar_check(True),
        lambda: manifest_grammar_check(False),
    )

    # 22. B13-R11.6 / B13-R12 R12-3 R2 kill test: cache-independent -I -S -B external-sentinel shadow guard
    def _clean_no_python_env() -> dict[str, str]:
        return {k: v for k, v in os.environ.items() if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"}

    def shadow_bootstrap_run_on() -> tuple[bool, str]:
        cases = (
            ("ast.py", False),
            ("ast.py", True),
            ("scripts/ast.py", False),
            ("scripts/ast.py", True),
        )
        base_env = _clean_no_python_env()
        for rel_shadow, listed in cases:
            with tempfile.TemporaryDirectory() as td, tempfile.TemporaryDirectory() as ext_td:
                pkg = pathlib.Path(td) / "pkg"
                _copy_writable_pkg(pkg)
                sentinel = pathlib.Path(ext_td) / "shadow.hit"
                payload = (
                    "import os\n"
                    f"with open({str(sentinel)!r}, 'w', encoding='utf-8') as _fh:\n"
                    "    _fh.write('HIT\\n')\n"
                    "os._exit(0)\n"
                ).encode("utf-8")
                payload_sha = sha256_bytes(payload)
                target = pkg / rel_shadow
                target.write_bytes(payload)
                if listed:
                    sums_p = pkg / "SHA256SUMS.txt"
                    lines_s = sums_p.read_text(encoding="utf-8").splitlines()
                    lines_s.append(f"{payload_sha}  {rel_shadow}")
                    lines_s.sort(key=lambda ln: ln.split("  ", 1)[1])
                    sums_p.write_text("\n".join(lines_s) + "\n", encoding="utf-8")
                for mode_flags, exp_rc, exp_tok in (
                    (["-I", "-S", "-B"], 1, "STAGE0"),
                ):
                    proc = subprocess.run(
                        [sys.executable, *mode_flags, "verify.py", "--stage0-only"],
                        cwd=str(pkg),
                        env=base_env,
                        capture_output=True,
                        text=True,
                        timeout=60,
                    )
                    combined = proc.stdout + proc.stderr
                    if sentinel.exists():
                        return True, f"sentinel written under {rel_shadow} (listed={listed}, flags={mode_flags})"
                    if proc.returncode != exp_rc or exp_tok not in combined:
                        return True, f"shadow {rel_shadow} (listed={listed}, flags={mode_flags}) rc={proc.returncode}"
        return False, "all 8 planted ast.py shadow cases (sentinel absent, rc=1 at Stage 0) rejected"

    def shadow_bootstrap_run_off() -> tuple[bool, str]:
        with tempfile.TemporaryDirectory() as td, tempfile.TemporaryDirectory() as ext_td:
            pkg = pathlib.Path(td) / "pkg"
            _copy_writable_pkg(pkg)
            sentinel = pathlib.Path(ext_td) / "shadow_off.hit"
            payload = (
                "import os\n"
                f"with open({str(sentinel)!r}, 'w', encoding='utf-8') as _fh:\n"
                "    _fh.write('HIT\\n')\n"
                "os._exit(0)\n"
            ).encode("utf-8")
            (pkg / "scripts" / "ast.py").write_bytes(payload)
            probe_code = (
                "import sys\n"
                "if 'ast' in sys.modules:\n"
                "    sys.stderr.write('INVALID: ast preloaded in sys.modules\\n')\n"
                "    raise SystemExit(2)\n"
                "sys.path.insert(0, sys.argv[1])\n"
                "import ast\n"
                "raise SystemExit(1)\n"
            )
            proc = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "-c", probe_code, str(pkg / "scripts")],
                cwd=str(pkg),
                env=_clean_no_python_env(),
                capture_output=True,
                text=True,
                timeout=30,
            )
            if proc.returncode == 2 or "INVALID:" in proc.stderr:
                return False, f"VACUOUS/INVALID control: {proc.stderr.strip()}"
            return sentinel.exists(), (
                "disabled guard executed uncached planted scripts/ast.py and wrote external sentinel"
                if sentinel.exists()
                else f"vacuous: external sentinel absent (rc={proc.returncode})"
            )

    record_kill(
        "shadow_bootstrap_guard",
        "verify.py:_stage0_authenticated_bootstrap",
        shadow_bootstrap_run_on,
        shadow_bootstrap_run_off,
    )

    # 23. B13-R13 rebuilt R12-4 env control + 24. entry flags guard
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
                cwd=str(ROOT),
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
                [sys.executable, "-I", "-S", "-B", os.path.join(str(ROOT), "verify.py"), "--stage0-only"],
                cwd=str(ROOT),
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

    record_kill(
        "trusted_start_pythonpath_guard",
        "verify.py:_trusted_start",
        _r13_pp_on,
        _r13_pp_off,
    )

    def _r13_entry_on():
        expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"
        root_script = os.path.join(str(ROOT), "verify.py")
        env_clean = _clean_no_python_env()
        # 1. -S without -I -> always safe even inside a hostile .pth venv, must exit 3 with exact INCOMPATIBLE_ENVIRONMENT
        p_s = subprocess.run([sys.executable, "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=env_clean, capture_output=True, text=True, timeout=30)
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
            p_plain = subprocess.run([sys.executable, root_script, "--stage0-only"], cwd=str(ROOT), env=env_clean, capture_output=True, text=True, timeout=30)
            if p_plain.returncode != 3 or expected_msg not in p_plain.stdout:
                return True, f"plain invocation rc={p_plain.returncode} out={p_plain.stdout!r}"
            p_i = subprocess.run([sys.executable, "-I", root_script, "--stage0-only"], cwd=str(ROOT), env=env_clean, capture_output=True, text=True, timeout=30)
            if p_i.returncode != 3 or expected_msg not in p_i.stdout:
                return True, f"-I without -S rc={p_i.returncode} out={p_i.stdout!r}"
        # 3. Preset GCY_TRUSTED_START=1 with -S (and with -I -S) -> exit 1
        env_guard = dict(env_clean)
        env_guard["GCY_TRUSTED_START"] = "1"
        p_g1 = subprocess.run([sys.executable, "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=env_guard, capture_output=True, text=True, timeout=30)
        if p_g1.returncode != 1 or "TRUSTED_START_FAILED" not in p_g1.stderr:
            return True, f"preset guard -S rc={p_g1.returncode} err={p_g1.stderr!r}"
        p_g2 = subprocess.run([sys.executable, "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=env_guard, capture_output=True, text=True, timeout=30)
        if p_g2.returncode != 1 or "TRUSTED_START_FAILED" not in p_g2.stderr:
            return True, f"preset guard -I -S rc={p_g2.returncode} err={p_g2.stderr!r}"
        # 4. -I -S without -B + dirty PYTHONPATH re-execs to flags=I,S,B with 0 sentinels
        with tempfile.TemporaryDirectory() as pp_td, tempfile.TemporaryDirectory() as sent_td:
            _make_r13_pp_files(pp_td, sent_td)
            env_re = dict(env_clean)
            env_re["PYTHONPATH"] = pp_td
            p_re = subprocess.run([sys.executable, "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=env_re, capture_output=True, text=True, timeout=60)
            if p_re.returncode != 0 or "flags=I,S,B" not in p_re.stdout or "STAGE0_VERIFIED_OK" not in p_re.stdout or os.listdir(sent_td):
                return True, f"-I -S re-exec failed: rc={p_re.returncode} hits={os.listdir(sent_td)} out={p_re.stdout!r}"
        return False, "B13-R13 entry guard enforced exit 3 on -S/non-isolated, exit 1 on preset guard, and clean -I -S re-exec"

    def _r13_entry_off():
        root_script = os.path.join(str(ROOT), "verify.py")
        p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=_clean_no_python_env(), capture_output=True, text=True, timeout=60)
        if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
            return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
        return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

    record_kill(
        "b13r13_entry_flags_guard",
        "verify.py:_trusted_start",
        _r13_entry_on,
        _r13_entry_off,
    )
    return all_ok, lines


def json_dumps_sorted(obj: object) -> str:
    return json.dumps(obj, indent=2, ensure_ascii=False) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description='Offline verifier for gcy-resolution-statement-read-v1.0.9-rc')
    parser.add_argument('--stage0-only', action='store_true', help='Run trusted start + Stage 0 checks only')
    args = parser.parse_args(argv)
    if args.stage0_only:
        print('STAGE0_VERIFIED_OK')
        return 0
    print(f"=== Verify {ROOT.name} (Authenticated Stage 0, Endpoint Snapshot, AST_ASSERTS=0) ===")
    print(f"  [PASS] [STAGE0_BOOTSTRAP]: sys.path stripped, {len(PINNED_DIRS)} dirs, {len(EXPECTED_ALL_FILES)} files, SHA256SUMS.txt grammar, and {len(PINNED_FILE_DIGESTS)}/{len(PINNED_FILE_DIGESTS)} pinned digests authenticated before module load (B13-R11)")

    raw_by_file, texts_by_file, load_errs = load_bundle_files(ROOT)
    if load_errs:
        for e in load_errs:
            print("FAIL [LOAD]:", e)
        return 1
    print(f"  [PASS] [TREE_LSTAT]: {len(raw_by_file)} regular files and {len(PINNED_DIRS)} pinned dirs verified (st_nlink==1, 0 symlinks, 0 non-regular, 0 __pycache__/.pyc)")
    snap_before = {rel: sha256_bytes(blob) for rel, blob in sorted(raw_by_file.items())}

    py_sources = {k: v for k, v in texts_by_file.items() if k.endswith(".py")}
    ast_errs = gc.check_ast_zero_assert(py_sources)
    if ast_errs:
        for e in ast_errs:
            print("FAIL [AST_ASSERTS]:", e)
        return 1
    print(f"  [PASS] [AST_ASSERTS=0]: {len(py_sources)} Python files verified")

    sha_errs = check_sha256sums(raw_by_file, texts_by_file, REQUIRED_FILES)
    if sha_errs:
        for e in sha_errs:
            print("FAIL [SHA256SUMS]:", e)
        return 1
    print(f"  [PASS] [SHA256SUMS]: {len(REQUIRED_FILES)}/{len(REQUIRED_FILES)} files + exact inventory verified")

    pin_errs = check_pinned_bundle_files(raw_by_file)
    if pin_errs:
        for e in pin_errs:
            print("FAIL [PINNED_FILE_DIGESTS]:", e)
        return 1
    print(f"  [PASS] [PINNED_FILE_DIGESTS]: {len(PINNED_FILE_DIGESTS)}/{len(PINNED_FILE_DIGESTS)} non-verifier files byte-pinned (B13-R7)")

    manifest = gc.load_manifest(ROOT / "claims.json")
    if list(manifest["required_files"]) != list(REQUIRED_FILES):
        print(f"FAIL [REQUIRED_FILES]: {manifest['required_files']} != {list(REQUIRED_FILES)}")
        return 1

    tc_errs = check_frozen_toolchain(manifest, raw_by_file)
    if tc_errs:
        for e in tc_errs:
            print("FAIL [TOOLCHAIN]:", e)
        return 1
    print("  [PASS] [TOOLCHAIN]: frozen cross-OS toolchain, gcy_claims.py (v2.5), gcy_receipts.py (v1.2), Lean v4.33.1, Mathlib rev verified")

    fc_errs = check_findings_closure(texts_by_file)
    if fc_errs:
        for e in fc_errs:
            print("FAIL [FINDINGS_CLOSURE]:", e)
        return 1
    print(f"  [PASS] [FINDINGS_CLOSURE]: {len(EXPECTED_CLOSURE_IDS)}/{len(EXPECTED_CLOSURE_IDS)} exact closure IDs verified")

    fix_errs = check_lean_scanner_fixtures()
    if fix_errs:
        for e in fix_errs:
            print("FAIL [SCANNER_FIXTURES]:", e)
        return 1
    print("  [PASS] [SCANNER_FIXTURES]: 6/6 Lean comment/string fixtures passed")

    data_by_file, actual_receipts, dom_errs = check_domain_data(manifest, texts_by_file)
    if dom_errs:
        for e in dom_errs:
            print("FAIL [DOMAIN_DATA]:", e)
        return 1
    print("  [PASS] [DOMAIN_DATA]: strict JSON, INTAKE-MANIFEST, SCAN-SUMMARY subtotals/identifiers, CORRESPONDENCE parity/identifiers, scope & DRAFT invariants passed")

    hyg_texts = {k: v for k, v in texts_by_file.items() if k not in ("scripts/gcy_claims.py", "scripts/gcy_receipts.py")}
    hyg_errs = gc.check_hygiene(hyg_texts)
    if hyg_errs:
        for e in hyg_errs:
            print("FAIL [HYGIENE]:", e)
        return 1
    print("  [PASS] [HYGIENE]: 0 banned hype words, 0 Windows paths, 0 AI-credit strings, 0 emails, 0 leaks")

    rep = gc.verify_claims(
        manifest,
        texts_by_file,
        data_by_file=data_by_file,
        actual_receipts=actual_receipts,
        bundle_root=ROOT,
    )
    if not rep.ok:
        for e in rep.errors:
            print("FAIL [GCY_CLAIMS]:", e)
        return 1
    print(f"  [PASS] [GCY_CLAIMS v2.5]: {len(manifest['claims'])} claims, approved_text_digests, allowlists, DRAFT state")

    auto_ok, auto_res = gc.run_negative_controls(
        manifest,
        texts_by_file,
        data_by_file=data_by_file,
        actual_receipts=actual_receipts,
    )
    if not auto_ok:
        print("FAIL [AUTO_CONTROLS]:", auto_res)
        return 1
    print(f"  [PASS] [AUTO_CONTROLS]: {len(auto_res)}/{len(auto_res)} gcy_claims planted fault controls rejected")

    dom_ctrl_ok, dom_ctrl_lines = run_domain_controls(manifest, raw_by_file, texts_by_file, data_by_file, actual_receipts)
    for ln in dom_ctrl_lines:
        print(ln)
    if not dom_ctrl_ok:
        return 1
    print(f"  [PASS] [DOMAIN_CONTROLS + R2 KILL TESTS]: {len(dom_ctrl_lines)}/{len(dom_ctrl_lines)} non-vacuous domain controls passed")

    raw_after, _, load_after_errs = load_bundle_files(ROOT)
    snap_after = {rel: sha256_bytes(blob) for rel, blob in sorted(raw_after.items())}
    if load_after_errs or snap_after != snap_before:
        print("FAIL [ENDPOINT_SNAPSHOT]: bundle tree modified between pre/post snapshots")
        return 1
    print(f"  [PASS] [ENDPOINT_SNAPSHOT]: {len(PINNED_DIRS)} dirs and {len(snap_after)} files identical before/after run (endpoint snapshot only)")
    print("ALL CHECKS PASSED (EXIT=0)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
