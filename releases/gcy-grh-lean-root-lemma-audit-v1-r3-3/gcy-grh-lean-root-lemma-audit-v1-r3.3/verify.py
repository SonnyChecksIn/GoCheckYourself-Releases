#!/usr/bin/env python3
"""Offline verifier for gcy-grh-lean-root-lemma-audit-v1-r3.3 (version 1.2.0).

Pure Python 3 stdlib only, zero AST asserts. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
Enforces Stage 1A / Batch 13 Rules R1-R11 (authenticated Stage 0 bootstrap before explicit module loading,
shared gcy_receipts v1.2 strict JSON, library-only scripts, exact canonical SHA256SUMS.txt grammar,
byte-pinned PINNED_FILE_SHA256 trust root, closed recursive schemas, strict nonnegative integer typing,
strict UTC timestamp parse, strict Lean/TeX log grammar and JSON parity, PDF format/page-count parity,
R2 non-vacuity checks incl. shadow-module kill tests, frozen toolchain checks, FINDINGS-CLOSURE.md
completeness, H1AuxStepanovSlice.lean verification, and v2.5 claims).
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
_ROOT = os.path.dirname(os.path.abspath(__file__))
_ROOT_REAL = os.path.realpath(_ROOT)
_ROOT_REAL_PREFIX = _ROOT_REAL.rstrip(os.sep) + os.sep
sys.path[:] = [
    _p for _p in sys.path
    if _p not in ("", ".")
    and os.path.realpath(_p) != _ROOT_REAL
    and not os.path.realpath(_p).startswith(_ROOT_REAL_PREFIX)
]

import argparse
import copy
import datetime
from fractions import Fraction
import hashlib
import importlib.util
from itertools import combinations, product
import json
from math import gcd
import pathlib
import re
import shutil
import stat
import subprocess
import tempfile
import zlib

ROOT = _ROOT
SLUG = "gcy-grh-lean-root-lemma-audit-v1-r3.3"
VERSION = "1.2.3"
TERMINAL_RECEIPT = f"PASS: {SLUG}"
TEX_REL = f"paper/{SLUG}.tex"
PDF_REL = f"paper/{SLUG}.pdf"
LOG_REL = f"paper/{SLUG}.log"
LEAN_LOG_REL = "logs/v4341_stepanov_replay.log"
SLICE_REL = "lean/H1AuxStepanovSlice.lean"
EXPECTED_PDF_PAGES = 4
PINNED_DIRS = frozenset({"data", "lean", "logs", "paper", "scripts"})
MANIFEST_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^ \t\r\n*][^ \t\r\n]*)$")
PINNED_FILE_SHA256 = {
    "CITATION.cff": "fd95a17c841e7eab9796cd6c74aa9b2d367aef53b04f72d10b2199b87d9fbb97",
    "FINDINGS-CLOSURE.md": "a643e08a0d1f40c0fefaa67cc8ae6896fb710589f1f944a73a73ec899b94c7fc",
    "LICENSE-APACHE-2.0.txt": "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4",
    "LICENSE-CC-BY-4.0.txt": "f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27",
    "NOTICE.md": "194769ffa97f17e33663f6bf71aa03545d1097701562066fbf51e71c5f418292",
    "README.md": "dd236a81d8ecf1a240e0710350ab1649394cfeaa88cc05d9c9e7cd3175a4041c",
    "REPORT.md": "a71caee6f4fea8f6f5328c631b26544a34b480206cca03b5e7a914592091d12d",
    "REVIEW-ALLOWLIST.md": "b9d5ac1d3e0f42906956f643d779a8412b347fdfb7c0d23f906dc1d213f95f2a",
    "claims.json": "dd237f313fa206c076422c4e6b6faca702aae979bccb7362737481d7e4d2dba0",
    "data/INTAKE-SUMMARY.json": "3bdf6541d250f89fa75370b2eba84b627e259e6fd15e7b0feab9e6353280f848",
    "data/transfer_boundary.json": "0a414c6b66845d2b8ed245ed3daaea45937ce9b6d69ad7f7c2ac87276a7fd4ca",
    "lean/H1AuxLemma.lean": "bfdc99651981b82de532ec3ab867fa7a3515106457889b6710f4a37afd4ce511",
    "lean/H1AuxStepanovSlice.lean": "d9d46d2b7c12e596aa44f7ea9bfd7f34bf5c2a6abf796a258f2e24011fb04aa9",
    "logs/v4341_stepanov_replay.log": "ea6e4431c1ac1e10f009fabd74dad663d6666212856b5c616c3788367fd56352",
    "paper/gcy-grh-lean-root-lemma-audit-v1-r3.3.log": "6c8251785d724384cd43b78add31bb77f731172b9184738aa7859e179ddb4e92",
    "paper/gcy-grh-lean-root-lemma-audit-v1-r3.3.pdf": "76729c0e289e23db5fe4f1530970a2f85ebb8d601fea436ad189ae6464457bb3",
    "paper/gcy-grh-lean-root-lemma-audit-v1-r3.3.tex": "f116d38a653f365b5749f1467cb9f161b06f5aa0a67cc49c343d758f3c3d073a",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
}
EXPECTED_ALL_FILES = frozenset(PINNED_FILE_SHA256.keys()) | {"verify.py", "SHA256SUMS.txt"}


def parse_canonical_sha256sums(sums_text):
    """Enforce exact canonical SHA256SUMS.txt grammar (B13-R10.3)."""
    errs = []
    listed = {}
    if "\r" in sums_text:
        errs.append("SHA256SUMS.txt: CR/CRLF line endings prohibited (LF only)")
    if not sums_text or not sums_text.endswith("\n"):
        errs.append("SHA256SUMS.txt: must be non-empty and end with LF")
        return listed, errs
    raw_lines = sums_text[:-1].split("\n")
    paths_order = []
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


def stage0_authenticate(root, *, enforce_inventory=True):
    """B13-R11 / GRH-R16-01 authenticated Stage 0 bootstrap before loading any package module."""
    try:
        rst = os.stat(root)
    except OSError as exc:
        return False, f"cannot stat bundle root: {exc}"
    if not stat.S_ISDIR(rst.st_mode):
        return False, "bundle root is not a directory"
    actual_dirs = set()
    actual_files = {}
    for dp, dns, fns in os.walk(root, followlinks=False):
        kept_dns = []
        for d in sorted(dns):
            dfull = os.path.join(dp, d)
            rel_d = os.path.relpath(dfull, root).replace(os.sep, "/")
            try:
                dst = os.lstat(dfull)
            except OSError as exc:
                return False, f"cannot lstat directory {rel_d}: {exc}"
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                return False, f"symlink/non-dir entry: {rel_d}"
            if d == "__pycache__":
                return False, f"forbidden __pycache__ directory: {rel_d}"
            actual_dirs.add(rel_d)
            kept_dns.append(d)
        dns[:] = kept_dns
        for fn in sorted(fns):
            full = os.path.join(dp, fn)
            rel_f = os.path.relpath(full, root).replace(os.sep, "/")
            try:
                fst = os.lstat(full)
            except OSError as exc:
                return False, f"cannot lstat file {rel_f}: {exc}"
            if os.path.islink(full) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                return False, f"symlink/non-regular file: {rel_f}"
            if fst.st_nlink != 1:
                return False, f"forbidden hardlinked file (st_nlink={fst.st_nlink}): {rel_f}"
            if fn.endswith((".pyc", ".pyo")):
                return False, f"forbidden bytecode artifact: {rel_f}"
            try:
                with open(full, "rb") as _fh:
                    raw = _fh.read()
            except OSError as exc:
                return False, f"unreadable file {rel_f}: {exc}"
            actual_files[rel_f] = hashlib.sha256(raw).hexdigest()

    if actual_dirs != set(PINNED_DIRS):
        return False, f"directory inventory mismatch: actual={sorted(actual_dirs)} expected={sorted(PINNED_DIRS)}"

    if enforce_inventory and set(actual_files.keys()) != set(EXPECTED_ALL_FILES):
        missing = sorted(set(EXPECTED_ALL_FILES) - set(actual_files.keys()))
        extra = sorted(set(actual_files.keys()) - set(EXPECTED_ALL_FILES))
        return False, f"file inventory mismatch: missing={missing} extra={extra}"

    if "SHA256SUMS.txt" not in actual_files:
        return False, "missing SHA256SUMS.txt"
    sums_p = os.path.join(root, "SHA256SUMS.txt")
    try:
        with open(sums_p, "rb") as _sf:
            sums_raw = _sf.read().decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return False, f"unreadable SHA256SUMS.txt: {exc}"
    listed, sums_errs = parse_canonical_sha256sums(sums_raw)
    if sums_errs:
        return False, sums_errs[0]

    expected_listed = set(PINNED_FILE_SHA256.keys()) | {"verify.py"}
    if enforce_inventory and set(listed.keys()) != expected_listed:
        missing_l = sorted(expected_listed - set(listed.keys()))
        extra_l = sorted(set(listed.keys()) - expected_listed)
        return False, f"SHA256SUMS.txt inventory mismatch: missing={missing_l} extra={extra_l}"

    for rel_p, exp_h in sorted(PINNED_FILE_SHA256.items()):
        if rel_p not in actual_files:
            return False, f"missing pinned file: {rel_p}"
        if actual_files[rel_p] != exp_h:
            return False, f"pinned file SHA-256 mismatch: {rel_p}"
        if listed.get(rel_p) != exp_h:
            return False, f"SHA256SUMS.txt digest mismatch for pinned file: {rel_p}"

    if "verify.py" not in actual_files or listed.get("verify.py") != actual_files["verify.py"]:
        return False, "SHA256SUMS.txt digest mismatch for verify.py"

    return True, f"{len(PINNED_FILE_SHA256)}/{len(PINNED_FILE_SHA256)} non-root files + exact dir/file inventory authenticated"


def _load_authenticated_module(mod_name: str, rel_path: str):
    full_path = os.path.join(ROOT, rel_path)
    spec = importlib.util.spec_from_file_location(mod_name, full_path)
    if spec is None or spec.loader is None:
        print(f"  [Stage 0 Bootstrap] FAIL: cannot create module spec for {rel_path}", file=sys.stderr)
        raise SystemExit(1)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


_INTERP_FLAGS = ",".join(
    fl for fl, en in (("I", sys.flags.isolated), ("S", sys.flags.no_site), ("B", sys.flags.dont_write_bytecode), ("O", sys.flags.optimize)) if en
)
print(f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={_INTERP_FLAGS}", flush=True)
_STAGE0_OK, _STAGE0_MSG = stage0_authenticate(ROOT)
if not _STAGE0_OK:
    print(f"  [Stage 0 Bootstrap] FAIL: {_STAGE0_MSG}", file=sys.stderr)
    raise SystemExit(1)
if "--stage0-only" in sys.argv[1:]:
    print(f"  [Stage 0 Bootstrap] PASS: {_STAGE0_MSG}")
    print("STAGE0_VERIFIED_OK")
    raise SystemExit(0)

gc = _load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
gr = _load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")
EXPECTED_VERIFICATION_SCOPE = {
    "lean_invoked": True,
    "historical_lean_slice_invoked": True,
    "historical_lean_timestamp_utc": "2026-12-07T03:58:41Z",
    "offline_verifier_invokes_lean": False,
    "offline_python_replayed": True,
    "full_grh_compact_v4350_invoked": False,
    "tools": {
        "lean": True,
        "offline_lean": False,
    },
}

REQUIRED_FILES = (
    "CITATION.cff",
    "FINDINGS-CLOSURE.md",
    "LICENSE-APACHE-2.0.txt",
    "LICENSE-CC-BY-4.0.txt",
    "NOTICE.md",
    "README.md",
    "REPORT.md",
    "REVIEW-ALLOWLIST.md",
    "claims.json",
    "data/INTAKE-SUMMARY.json",
    "data/transfer_boundary.json",
    "lean/H1AuxLemma.lean",
    SLICE_REL,
    LEAN_LOG_REL,
    LOG_REL,
    PDF_REL,
    TEX_REL,
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "verify.py",
)
EXPECTED_CANONICAL_DIGESTS = {
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
}
EXPECTED_LICENSE_DIGESTS = {
    "LICENSE-CC-BY-4.0.txt": "f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27",
    "LICENSE-APACHE-2.0.txt": "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4",
}
EXPECTED_DOC_COVERAGE = {
    "docs": [
        "README.md",
        "CITATION.cff",
        {"file": "REPORT.md", "mode": "abstract_and_theorems"},
        TEX_REL,
    ],
    "strict_allowlist": True,
    "v2_1": True,
    "v2_2": True,
}
EXPECTED_GENERATED_BLOCKS = [
    {
        "id": "headline",
        "file": "README.md",
        "format": "bullets",
        "marker_style": "html",
        "claim_ids": [
            "GRH-INTAKE-COUNTS",
            "GRH-STEPANOV-COUNT",
            "GRH-UNIT-SEPARATED-THEOREM",
            "GRH-ROOT-LEMMA-OPEN",
            "GRH-TRANSFER-BOUNDARY",
            "GRH-82A-COMPANION-DOIS",
        ],
    },
    {
        "id": "citation_abstract",
        "file": "CITATION.cff",
        "format": "cff_abstract",
        "marker_style": "yaml",
        "claim_ids": [
            "GRH-STEPANOV-COUNT",
            "GRH-UNIT-SEPARATED-THEOREM",
            "GRH-ROOT-LEMMA-OPEN",
            "GRH-TRANSFER-BOUNDARY",
        ],
    },
]
EXPECTED_ALLOWLIST_SHA256 = "657b37dab869db75f9cbed28128756cfe86763be2117d9d46e42134e6a24fc41"
EXPECTED_CLAIMS_SCHEMA_SHA256 = "e628cc838c7529243c44be8deeb482f31c0c85464b90c3353c047c8624763609"
EXPECTED_CLAIM_STATUSES = {
    "GRH-INTAKE-COUNTS": "COMPUTED",
    "GRH-STEPANOV-COUNT": "KERNEL-CHECKED",
    "GRH-UNIT-SEPARATED-THEOREM": "PROVED",
    "GRH-ROOT-LEMMA-OPEN": "OPEN",
    "GRH-TRANSFER-BOUNDARY": "DIAGNOSTIC",
    "GRH-82A-COMPANION-DOIS": "CITED",
}
EXPECTED_TRANSFER_DOTTED = {
    "Classical.choice",
    "Finsupp.weight",
    "H1Aux.TwistingData.auxPoly",
    "H1Aux.TwistingData.excessWeight",
    "H1Aux.TwistingData.root_lemma",
    "H1Aux.stepanov_count",
    "H1AuxLemma.lean",
    "H1AuxStepanovSlice.lean",
    "Quot.sound",
    "RootLemma.lean",
    "T.excessWeight",
    "github.com",
    "v4.34.1",
    "v4.35.0",
    "v4341_stepanov_replay.log",
    "verify.py",
    "zenodo.24638084",
    "zenodo.24640795",
    "zenodo.24651446",
}

LOCAL_MARKERS = (
    "d" + ":\\",
    "c:" + "\\users",
    "/ho" + "me/",
    "/ro" + "ot/",
    "/mn" + "t/",
    "/us" + "ers/",
    "/tm" + "p/",
)
TEXT_EXTS = (
    ".md", ".txt", ".py", ".sh", ".json", ".lean",
    ".toml", ".tex", ".log", ".cff", ".yaml", ".yml",
)
DISALLOWED_LEAN_CODE_RE = re.compile(r"\b(sorry|axiom|opaque|unsafe|native_decide)\b")
DISALLOWED_PHRASES = (
    "clean-room",
    "NO_DUE_TO_STRUCTURAL_MISMATCH",
)

EXPECTED_CLOSURE_IDS = (
    "GRH-R3-01", "GRH-R3-02", "GRH-R3-03", "GRH-R3-04", "GRH-R3-05",
    "GRH-R3-06", "GRH-R3-07", "GRH-R3-08", "GRH-R3-09",
    "GRH-R12-01", "GRH-R12-02", "GRH-R12-03", "GRH-R12-04",
    "GRH-R12-05", "GRH-R12-06", "GRH-R12-07",
    "GRH-R13-01", "GRH-R13-02", "GRH-R13-03", "GRH-R13-04",
    "GRH-R13-05", "GRH-R13-06", "GRH-R13-07", "GRH-R13-08",
    "GRH-R16-01",
    "B13-R1", "B13-R2", "B13-R3", "B13-R4", "B13-R5", "B13-R6", "B13-R7", "B13-R9", "B13-R10", "B13-R11", "GRH-R17-01", "GRH-R17-02", "GRH-R17-03", "GRH-R17-04", "GRH-R17-B12-5", "B13-R12", "GRH-R18-01", "GRH-R18-02", "GRH-R18-03", "B13-R13",
)
CLOSURE_ID_RE = re.compile(r"^\|\s*`((?:GRH-R3|GRH-R12|GRH-R13|GRH-R16|GRH-R17|GRH-R18|B13)-[A-Za-z0-9-]+)`\s*\|", re.MULTILINE)

EXPECTED_LAKE_PKGS = {
    "mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679",
    "plausible": "dfa4f38190d07c37e315953e08b90fe2d95b3c24",
    "LeanSearchClient": "d6b4c7be5be75ec4917c873ac50c756dc1436372",
    "importGraph": "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93",
    "proofwidgets": "df72b022e558978a1c50264cfc4d7fec86fa8e04",
    "aesop": "4a174c490d8707121c4a9290800489f105d85e07",
    "Qq": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
    "batteries": "66e469188fe07963e5cf666c7d4433f45b8131c5",
    "Cli": "c24fe6078c630e89b489bffe59b3e20ac30d12c8",
}

EXPECTED_COMPANION_82A = [
    (
        "gcy-p77-zhang-zagier-82a-v1",
        "10.5281/zenodo.24638084",
        96370,
        "b808ca8ac21eb63ddb3873b0e07373152723871095fdf7a48aa215374db3ca95",
    ),
    (
        "gcy-p79-zhang-zagier-limit-v1",
        "10.5281/zenodo.24640795",
        103398,
        "22f9a5e015da381bcbfb90611a2575bb08a4db58be466dc4f2fbfcab7293735e",
    ),
    (
        "gcy-p81-zhang-zagier-82a-upper-v1",
        "10.5281/zenodo.24651446",
        87857,
        "5120f26eed6d60118265100b1a578021e8ca79b2e92558a7adc422ac1cffb505",
    ),
]


def _req_nonneg_int(val, path):
    if type(val) is not int or val < 0:
        raise ValueError(f"{path}: expected nonnegative int, got {val!r}")
    return val


def _req_closed_keys(obj, expected, path):
    if not isinstance(obj, dict) or set(obj.keys()) != expected:
        got = sorted(obj.keys()) if isinstance(obj, dict) else type(obj).__name__
        raise ValueError(f"{path}: closed schema keys mismatch (got {got})")
    return obj


def _req_nonempty_str(val, path):
    if not isinstance(val, str) or not val:
        raise ValueError(f"{path}: expected non-empty str, got {val!r}")
    return val


def pdf_page_count_stdlib(pdf_bytes):
    chunks = [pdf_bytes]
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", pdf_bytes, re.DOTALL):
        try:
            chunks.append(zlib.decompress(m.group(1)))
        except Exception:
            pass
    counts = []
    for ch in chunks:
        for pm in re.finditer(rb"/Type\s*/Pages\b[^<>]*/Count\s+(\d+)|/Count\s+(\d+)[^<>]*/Type\s*/Pages\b", ch):
            val = pm.group(1) or pm.group(2)
            if val is not None:
                counts.append(int(val))
    return max(counts) if counts else None


def check_pdf_bytes_valid(pdf_bytes, tex_log_txt, *, enforce_pdf=True):
    if not enforce_pdf:
        return True, "pdf check disabled"
    if not pdf_bytes.startswith(b"%PDF-"):
        return False, f"{PDF_REL}: missing %PDF- header"
    if b"%%EOF" not in pdf_bytes[-1024:]:
        return False, f"{PDF_REL}: missing %%EOF trailer"
    pdf_pages = pdf_page_count_stdlib(pdf_bytes)
    if pdf_pages != EXPECTED_PDF_PAGES:
        return False, f"{PDF_REL}: PDF page count {pdf_pages!r} != {EXPECTED_PDF_PAGES}"
    m = re.search(rf"Output written on {re.escape(SLUG)}\.xdv \((\d+) pages?,", tex_log_txt.replace("\n", ""))
    if m and int(m.group(1)) != pdf_pages:
        return False, f"{PDF_REL}: PDF page count {pdf_pages} != TeX log page count {m.group(1)}"
    return True, f"{PDF_REL} valid (%PDF-, %%EOF, {pdf_pages} pages == TeX log)"


def check_pinned_bundle_files(snap, *, enforce_pinned=True):
    if not enforce_pinned:
        return True, "pinned file digest check disabled"
    errs = gr.check_pinned_file_digests(pathlib.Path(ROOT), PINNED_FILE_SHA256, label="pinned bundle files")
    for rel, exp_sha in PINNED_FILE_SHA256.items():
        if rel not in snap or len(snap[rel]) != 2 or not isinstance(snap[rel][0], int):
            errs.append(f"PINNED_FILE_SHA256 missing/invalid bundle file {rel}")
        elif snap[rel][1] != exp_sha:
            errs.append(f"PINNED_FILE_SHA256 mismatch for {rel}: got {snap[rel][1]}, expected {exp_sha}")
    if errs:
        return False, "; ".join(errs)
    return True, f"{len(PINNED_FILE_SHA256)}/{len(PINNED_FILE_SHA256)} non-verifier files byte-pinned (B13-R7)"


def check_closed_grh_schemas(intake, tb, manifest, *, enforce_closed=True):
    if not enforce_closed:
        return True, "closed schema check disabled"
    try:
        im = _req_closed_keys(
            intake,
            {
                "repo_url", "html_url", "default_branch", "head_commit", "head_tree",
                "quarantine_path", "lean_toolchain", "mathlib_rev",
                "lake_manifest_packages", "counts",
            },
            "INTAKE-SUMMARY",
        )
        lmp = _req_closed_keys(im["lake_manifest_packages"], set(EXPECTED_LAKE_PKGS.keys()), "INTAKE-SUMMARY.lake_manifest_packages")
        for pk, pv in lmp.items():
            _req_nonempty_str(pv, f"INTAKE-SUMMARY.lake_manifest_packages[{pk}]")
        cnt = _req_closed_keys(im["counts"], {"grh-compact", "grh"}, "INTAKE-SUMMARY.counts")
        for bk in ("grh-compact", "grh"):
            bo = _req_closed_keys(cnt[bk], {"lean_files", "nonblank_lines", "total_lines"}, f"INTAKE-SUMMARY.counts.{bk}")
            for nf in ("lean_files", "nonblank_lines", "total_lines"):
                _req_nonneg_int(bo[nf], f"INTAKE-SUMMARY.counts.{bk}.{nf}")

        tbo = _req_closed_keys(
            tb,
            {
                "verdict", "upstream_repo", "head_commit", "upstream_toolchain",
                "upstream_mathlib_rev", "v4341_test_toolchain", "v4341_test_mathlib_rev",
                "extracted_lean", "zhang_zagier_82a_barrier", "root_lemma_domain",
                "transfer_verdict",
            },
            "transfer_boundary",
        )
        el = _req_closed_keys(
            tbo["extracted_lean"],
            {
                "file", "lines", "source_sha256", "key_declarations",
                "stepanov_count_v4341_status", "stepanov_count_axioms",
                "stepanov_count_receipt_log", "stepanov_count_slice_sha256",
                "stepanov_count_raw_slice_lines_sha256", "reconstructed_slice_file",
                "reconstructed_slice_sha256", "slice_replay_scope",
                "unit_separated_theorem_status", "unit_separated_lean_formalization",
                "finite_ring_check_scope", "root_lemma_v4341_port_status",
                "full_grh_compact_v4350_status",
            },
            "transfer_boundary.extracted_lean",
        )
        _req_nonneg_int(el["lines"], "transfer_boundary.extracted_lean.lines")
        if not isinstance(el["key_declarations"], list) or not all(isinstance(x, str) and x for x in el["key_declarations"]):
            raise ValueError("transfer_boundary.extracted_lean.key_declarations must be str list")
        if not isinstance(el["stepanov_count_axioms"], list) or not all(isinstance(x, str) and x for x in el["stepanov_count_axioms"]):
            raise ValueError("transfer_boundary.extracted_lean.stepanov_count_axioms must be str list")

        b82 = _req_closed_keys(
            tbo["zhang_zagier_82a_barrier"],
            {
                "source_note", "companion_82a_artifacts", "v5_lower_num", "v5_lower_den",
                "v5_upper_num", "v5_upper_den", "quarter_num", "quarter_den",
                "v5_integral_upper_decimal", "c82a_upper_decimal",
                "b_star_upper_decimal", "c_tau_tilde_upper_decimal",
                "h_cap_interval", "place",
            },
            "transfer_boundary.zhang_zagier_82a_barrier",
        )
        for nf in ("v5_lower_num", "v5_lower_den", "v5_upper_num", "v5_upper_den", "quarter_num", "quarter_den"):
            _req_nonneg_int(b82[nf], f"transfer_boundary.zhang_zagier_82a_barrier.{nf}")
        if not isinstance(b82["h_cap_interval"], list) or len(b82["h_cap_interval"]) != 2 or not all(isinstance(x, str) and x for x in b82["h_cap_interval"]):
            raise ValueError("transfer_boundary.zhang_zagier_82a_barrier.h_cap_interval must be 2-str list")
        if not isinstance(b82["companion_82a_artifacts"], list):
            raise ValueError("transfer_boundary.zhang_zagier_82a_barrier.companion_82a_artifacts must be list")
        for idx, art in enumerate(b82["companion_82a_artifacts"]):
            ad = _req_closed_keys(art, {"doi", "slug", "zip_bytes", "zip_sha256"}, f"companion_82a_artifacts[{idx}]")
            _req_nonneg_int(ad["zip_bytes"], f"companion_82a_artifacts[{idx}].zip_bytes")
            for sk in ("doi", "slug", "zip_sha256"):
                _req_nonempty_str(ad[sk], f"companion_82a_artifacts[{idx}].{sk}")
        _req_closed_keys(tbo["root_lemma_domain"], {"output_bound", "place"}, "transfer_boundary.root_lemma_domain")

        cm = _req_closed_keys(
            manifest,
            {
                "approved_text_digests", "bundle_id", "claims", "data_files",
                "doc_coverage", "external_specialist_review", "generated_blocks",
                "lean", "lean_logs", "non_claim_allowlist",
                "publication_authorized", "release_state", "required_files",
                "schema_version", "tex_logs", "text_files", "toolchain",
                "verification_scope", "version",
            },
            "claims.json",
        )
        vs = _req_closed_keys(cm["verification_scope"], set(EXPECTED_VERIFICATION_SCOPE.keys()), "claims.json.verification_scope")
        _req_closed_keys(vs["tools"], {"lean", "offline_lean"}, "claims.json.verification_scope.tools")
        _req_closed_keys(
            cm["toolchain"],
            {
                "gcy_claims_sha256", "gcy_receipts_sha256", "python_version",
                "upstream_lean_toolchain", "upstream_mathlib_rev",
                "v4341_test_mathlib_rev", "v4341_test_toolchain",
            },
            "claims.json.toolchain",
        )
        _req_closed_keys(cm["doc_coverage"], {"docs", "strict_allowlist", "v2_1", "v2_2"}, "claims.json.doc_coverage")
        for idx, g in enumerate(cm["generated_blocks"]):
            _req_closed_keys(g, {"claim_ids", "file", "format", "id", "marker_style"}, f"claims.json.generated_blocks[{idx}]")
        _req_closed_keys(
            cm["approved_text_digests"],
            {
                "CITATION.cff", "FINDINGS-CLOSURE.md", "NOTICE.md",
                "README.md", "REPORT.md", "REVIEW-ALLOWLIST.md", TEX_REL,
            },
            "claims.json.approved_text_digests",
        )
        for idx, entry in enumerate(cm["non_claim_allowlist"]):
            ed = _req_closed_keys(entry, {"file", "match", "occurrences", "reason"}, f"claims.json.non_claim_allowlist[{idx}]")
            _req_nonneg_int(ed["occurrences"], f"claims.json.non_claim_allowlist[{idx}].occurrences")
        allowed_ck = {"bounds", "evidence", "forbidden_statuses", "id", "locations", "statement", "status"}
        required_ck = {"bounds", "evidence", "id", "locations", "statement", "status"}
        for cl in cm["claims"]:
            if not isinstance(cl, dict) or not (required_ck <= set(cl.keys()) <= allowed_ck):
                raise ValueError(f"claims.json claim {cl.get('id') if isinstance(cl, dict) else '?'} closed keys mismatch")
            for loc in cl["locations"]:
                _req_closed_keys(loc, {"file", "pattern"}, f"claim {cl['id']}.locations")
            for bnd in cl["bounds"]:
                bd = _req_closed_keys(bnd, {"data_file", "data_path", "direction", "endpoint", "id", "locations"}, f"claim {cl['id']}.bounds")
                for bloc in bd["locations"]:
                    _req_closed_keys(bloc, {"file", "pattern"}, f"claim {cl['id']}.bounds.{bd['id']}.locations")
            ev = cl["evidence"]
            if not isinstance(ev, dict) or set(ev.keys()) not in ({"data_checks", "data_file"}, {"data_checks", "data_file", "lean_log"}):
                raise ValueError(f"claim {cl['id']}.evidence closed keys mismatch")
            for dc in ev["data_checks"]:
                _req_closed_keys(dc, {"equals", "path"}, f"claim {cl['id']}.evidence.data_checks")
        return True, "closed recursive schemas across INTAKE-SUMMARY, transfer_boundary, and claims.json OK"
    except Exception as exc:
        return False, f"Closed schema failure: {exc}"


def fail(stage, msg):
    print(f"  [{stage}] FAIL: {msg}")
    return False


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def snapshot_tree(root, *, walk_fn=os.walk, lstat_fn=os.lstat, reject_symlinks=True):
    snap = {}
    try:
        rst = os.stat(root)
    except OSError:
        snap["<root>"] = ("SYMLINK", "")
        return snap
    if not stat.S_ISDIR(rst.st_mode):
        snap["<root>"] = ("SYMLINK", "")
        return snap
    for dp, dns, fns in walk_fn(root):
        kept_dns = []
        for d in sorted(dns):
            dfull = os.path.join(dp, d)
            rel_d = os.path.relpath(dfull, root).replace(os.sep, "/")
            try:
                dst = lstat_fn(dfull)
            except OSError:
                snap[rel_d] = ("SYMLINK", "")
                continue
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                if reject_symlinks:
                    snap[rel_d] = ("SYMLINK", "")
                continue
            kept_dns.append(d)
            if d == "__pycache__":
                snap[rel_d] = ("PYCACHE_DIR", "")
            else:
                snap[f"DIR:{rel_d}"] = ("DIR", rel_d)
        dns[:] = kept_dns
        for fn in sorted(fns):
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            try:
                fst = lstat_fn(full)
            except OSError:
                snap[rel] = ("SYMLINK", "")
                continue
            if os.path.islink(full) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                if reject_symlinks:
                    snap[rel] = ("SYMLINK", "")
                continue
            if fst.st_nlink != 1:
                snap[rel] = ("HARDLINK", str(fst.st_nlink))
                continue
            with open(full, "rb") as fh:
                raw = fh.read()
            snap[rel] = (len(raw), sha256_bytes(raw))
    return snap


def read_text(rel):
    with open(os.path.join(ROOT, rel), "r", encoding="utf-8", errors="replace") as fh:
        return fh.read()


def check_manifest_integrity(sums_text, tree_files, *, check_forbidden_bytecode=True, check_dir_inventory=True, check_hardlinks=True, strict_manifest=True):
    if strict_manifest:
        listed, parse_errs = parse_canonical_sha256sums(sums_text)
        if parse_errs:
            return False, "; ".join(parse_errs), {}
    else:
        listed = {}
        for raw_line in sums_text.splitlines():
            line = raw_line.strip()
            if not line:
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                return False, f"malformed SHA256SUMS line: {line!r}", {}
            digest, rel = parts[0].lower(), parts[1].strip()
            if rel.startswith("*"):
                rel = rel[1:]
            if rel.startswith("./"):
                rel = rel[2:]
            if not gr.HEX64_RE.fullmatch(digest):
                return False, f"invalid SHA-256 hex for {rel}: {digest}", {}
            listed[rel] = digest

    actual_dirs = set()
    for rel, meta in tree_files.items():
        if meta[0] == "DIR":
            actual_dirs.add(meta[1])
            continue
        if meta[0] == "SYMLINK":
            return False, f"symlink prohibited in bundle: {rel}", {}
        if meta[0] == "HARDLINK":
            if check_hardlinks:
                return False, f"hardlinked file prohibited in bundle (st_nlink={meta[1]}): {rel}", {}
            continue
        if check_forbidden_bytecode and (
            meta[0] == "PYCACHE_DIR" or rel.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/")
        ):
            return False, f"bytecode artifact prohibited in bundle: {rel}", {}
        if meta[0] == "PYCACHE_DIR" or rel == "SHA256SUMS.txt":
            continue
        if rel not in listed:
            return False, f"unlisted file in bundle: {rel}", {}
        if meta[1] != listed[rel]:
            return False, f"SHA-256 mismatch for {rel}: got {meta[1]} expected {listed[rel]}", {}

    if check_dir_inventory and actual_dirs != set(PINNED_DIRS):
        missing_d = sorted(set(PINNED_DIRS) - actual_dirs)
        extra_d = sorted(actual_dirs - set(PINNED_DIRS))
        return False, f"directory inventory mismatch: missing={missing_d} extra={extra_d}", {}

    for rel in listed:
        if rel not in tree_files:
            return False, f"listed file missing on disk: {rel}", {}

    disk_files = [rel for rel, meta in tree_files.items() if meta[0] not in ("PYCACHE_DIR", "SYMLINK", "DIR", "HARDLINK")]
    inv_errs = gr.check_exact_file_inventory(
        disk_files,
        REQUIRED_FILES,
        excluded=("SHA256SUMS.txt",),
        reject_pycache=check_forbidden_bytecode,
        label="disk inventory",
    )
    inv_errs.extend(
        gr.check_exact_file_inventory(
            listed.keys(),
            REQUIRED_FILES,
            excluded=(),
            reject_pycache=check_forbidden_bytecode,
            label="SHA256SUMS.txt inventory",
        )
    )
    if inv_errs:
        return False, "; ".join(inv_errs), {}

    return True, f"{len(listed)}/{len(listed)} sealed files + exact inventory verified", listed


def check_frozen_toolchain(manifest, snap, *, enforce_toolchain=True):
    if not enforce_toolchain:
        return True, "toolchain check disabled"
    tc = manifest.get("toolchain")
    errs = gr.check_toolchain_manifest(
        tc,
        required_fields=(
            "python_version",
            "upstream_lean_toolchain",
            "upstream_mathlib_rev",
            "v4341_test_toolchain",
            "v4341_test_mathlib_rev",
            "gcy_claims_sha256",
            "gcy_receipts_sha256",
        ),
        hash_fields=("gcy_claims_sha256", "gcy_receipts_sha256"),
        verify_python_major_minor=False,
        label="claims.toolchain",
    )
    if errs or not isinstance(tc, dict):
        return False, "; ".join(errs or ["invalid toolchain object"])
    pin_errs = gr.check_pinned_file_digests(ROOT, EXPECTED_CANONICAL_DIGESTS, label="canonical scripts")
    if pin_errs:
        return False, "; ".join(pin_errs)
    for rel, key in (
        ("scripts/gcy_claims.py", "gcy_claims_sha256"),
        ("scripts/gcy_receipts.py", "gcy_receipts_sha256"),
    ):
        if rel not in snap:
            return False, f"claims.toolchain: missing {rel}"
        actual = snap[rel][1]
        expected = tc[key].strip().lower()
        if actual != expected:
            return False, f"claims.toolchain: {rel} SHA-256 mismatch (got {actual}, expected {expected})"
    return True, "frozen cross-OS toolchain & canonical module hashes verified (Python, Lean, Mathlib, gcy_claims v2.5, gcy_receipts v1.2)"


def check_findings_closure(closure_txt, *, enforce_closure=True):
    if not enforce_closure:
        return True, "closure check disabled"
    _, errs = gr.extract_exact_identifiers(
        closure_txt,
        CLOSURE_ID_RE,
        required_exact=EXPECTED_CLOSURE_IDS,
        strip_universe_suffix=False,
        reject_duplicates=True,
        label="FINDINGS-CLOSURE.md",
    )
    if errs:
        return False, "; ".join(errs)
    return True, f"{len(EXPECTED_CLOSURE_IDS)}/{len(EXPECTED_CLOSURE_IDS)} exact closure IDs verified"


def check_intake_and_boundary(intake, tb, manifest=None):
    expected_intake = {
        "repo_url": "https://github.com/lsernau/grh-lean.git",
        "html_url": "https://github.com/lsernau/grh-lean",
        "default_branch": "main",
        "head_commit": "72fead102f663d5c7a407964a13dc0cf9d977207",
        "head_tree": "5eb1240f03e791edd3fc7aa84a3a7d8dc3997b7f",
        "lean_toolchain": "leanprover/lean4:v4.35.0",
        "mathlib_rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
    }
    for k, v in expected_intake.items():
        if intake.get(k) != v:
            return False, f"INTAKE-SUMMARY mismatch for {k}: {intake.get(k)!r}"
    if intake.get("lake_manifest_packages") != EXPECTED_LAKE_PKGS:
        return False, "INTAKE-SUMMARY lake_manifest_packages mismatch"

    counts = intake.get("counts", {})
    if counts.get("grh-compact") != {"lean_files": 796, "total_lines": 112854, "nonblank_lines": 95050}:
        return False, f"unexpected grh-compact counts: {counts.get('grh-compact')!r}"
    if counts.get("grh") != {"lean_files": 805, "total_lines": 477151, "nonblank_lines": 432547}:
        return False, f"unexpected grh counts: {counts.get('grh')!r}"

    if tb.get("verdict") != "KEEP-LEMMA-PARK-TRANSFER":
        return False, f"unexpected verdict: {tb.get('verdict')!r}"
    if tb.get("transfer_verdict") != "NO_DIRECT_TRANSFER_IDENTIFIED":
        return False, f"unexpected transfer_verdict: {tb.get('transfer_verdict')!r}"
    if tb.get("head_commit") != expected_intake["head_commit"]:
        return False, "transfer_boundary head_commit mismatch"
    if tb.get("upstream_toolchain") != "leanprover/lean4:v4.35.0":
        return False, "transfer_boundary upstream_toolchain mismatch"
    if tb.get("upstream_mathlib_rev") != expected_intake["mathlib_rev"]:
        return False, "transfer_boundary upstream_mathlib_rev mismatch"
    if tb.get("v4341_test_toolchain") != "leanprover/lean4:v4.34.1":
        return False, "transfer_boundary v4341_test_toolchain mismatch"
    if tb.get("v4341_test_mathlib_rev") != "d13f23b723b8a846827a245b89c10fc7d3f11612":
        return False, "transfer_boundary v4341_test_mathlib_rev mismatch"

    if isinstance(manifest, dict) and isinstance(manifest.get("toolchain"), dict):
        tc = manifest["toolchain"]
        if tc.get("upstream_lean_toolchain") != tb.get("upstream_toolchain") or tc.get("upstream_mathlib_rev") != tb.get("upstream_mathlib_rev"):
            return False, "toolchain upstream Lean/Mathlib mismatch with transfer_boundary"
        if tc.get("v4341_test_toolchain") != tb.get("v4341_test_toolchain") or tc.get("v4341_test_mathlib_rev") != tb.get("v4341_test_mathlib_rev"):
            return False, "toolchain v4341 Lean/Mathlib mismatch with transfer_boundary"

    el = tb.get("extracted_lean", {})
    if el.get("file") != "lean/H1AuxLemma.lean" or el.get("lines") != 1248:
        return False, f"extracted_lean metadata mismatch: {el!r}"
    if el.get("source_sha256") != "bfdc99651981b82de532ec3ab867fa7a3515106457889b6710f4a37afd4ce511":
        return False, "extracted_lean.source_sha256 mismatch"
    if el.get("stepanov_count_receipt_log") != LEAN_LOG_REL:
        return False, "extracted_lean.stepanov_count_receipt_log mismatch"
    if el.get("stepanov_count_raw_slice_lines_sha256") != "a61d1ee18430167080273551619e4f90fbce82d396d7c1e04166bc581d06e8ac":
        return False, "extracted_lean.stepanov_count_raw_slice_lines_sha256 mismatch"
    if el.get("reconstructed_slice_file") != SLICE_REL:
        return False, "extracted_lean.reconstructed_slice_file mismatch"
    if not gr.HEX64_RE.fullmatch(str(el.get("reconstructed_slice_sha256", "")).lower()):
        return False, "extracted_lean.reconstructed_slice_sha256 malformed"
    if el.get("stepanov_count_v4341_status") != "KERNEL-CHECKED":
        return False, f"stepanov_count_v4341_status must be KERNEL-CHECKED, got {el.get('stepanov_count_v4341_status')!r}"
    if el.get("unit_separated_theorem_status") != "PROVED" or el.get("unit_separated_lean_formalization") != "OPEN":
        return False, "unit_separated_theorem status fields tampered"
    if el.get("stepanov_count_axioms") != ["propext", "Classical.choice", "Quot.sound"]:
        return False, f"stepanov_count_axioms mismatch: {el.get('stepanov_count_axioms')!r}"
    if el.get("root_lemma_v4341_port_status") != "OPEN" or el.get("full_grh_compact_v4350_status") != "OPEN":
        return False, "OPEN Lean port statuses tampered"

    b82 = tb.get("zhang_zagier_82a_barrier", {})
    try:
        v5_lo = Fraction(_req_nonneg_int(b82.get("v5_lower_num"), "v5_lower_num"), _req_nonneg_int(b82.get("v5_lower_den"), "v5_lower_den"))
        v5_hi = Fraction(_req_nonneg_int(b82.get("v5_upper_num"), "v5_upper_num"), _req_nonneg_int(b82.get("v5_upper_den"), "v5_upper_den"))
        v5_mid = Fraction(b82["v5_integral_upper_decimal"])
        qtr = Fraction(_req_nonneg_int(b82.get("quarter_num"), "quarter_num"), _req_nonneg_int(b82.get("quarter_den"), "quarter_den"))
    except Exception as exc:
        return False, f"82a rational bracket invalid: {exc}"
    if not (v5_lo < v5_mid < v5_hi < qtr == Fraction(1, 4)):
        return False, f"82a rational bracket failed: lo={v5_lo}, mid={v5_mid}, hi={v5_hi}, qtr={qtr}"

    arts = b82.get("companion_82a_artifacts", [])
    got_arts = [(a.get("slug"), a.get("doi"), a.get("zip_bytes"), a.get("zip_sha256")) for a in arts]
    if got_arts != EXPECTED_COMPANION_82A:
        return False, f"companion_82a_artifacts mismatch: {got_arts!r}"

    pin_errs = []
    pin_errs.extend(
        gr.check_pinned_json_fields(
            intake,
            {
                "repo_url": "https://github.com/lsernau/grh-lean.git",
                "html_url": "https://github.com/lsernau/grh-lean",
                "default_branch": "main",
                "head_commit": "72fead102f663d5c7a407964a13dc0cf9d977207",
                "head_tree": "5eb1240f03e791edd3fc7aa84a3a7d8dc3997b7f",
                "quarantine_path": "<local intake>",
                "lean_toolchain": "leanprover/lean4:v4.35.0",
                "mathlib_rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
                "lake_manifest_packages": EXPECTED_LAKE_PKGS,
                "counts.grh-compact": {"lean_files": 796, "total_lines": 112854, "nonblank_lines": 95050},
                "counts.grh": {"lean_files": 805, "total_lines": 477151, "nonblank_lines": 432547},
            },
            label="INTAKE-SUMMARY",
        )
    )
    pin_errs.extend(
        gr.check_pinned_json_fields(
            tb,
            {
                "verdict": "KEEP-LEMMA-PARK-TRANSFER",
                "upstream_repo": "https://github.com/lsernau/grh-lean",
                "head_commit": "72fead102f663d5c7a407964a13dc0cf9d977207",
                "upstream_toolchain": "leanprover/lean4:v4.35.0",
                "upstream_mathlib_rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
                "v4341_test_toolchain": "leanprover/lean4:v4.34.1",
                "v4341_test_mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
                "extracted_lean.file": "lean/H1AuxLemma.lean",
                "extracted_lean.lines": 1248,
                "extracted_lean.source_sha256": "bfdc99651981b82de532ec3ab867fa7a3515106457889b6710f4a37afd4ce511",
                "extracted_lean.key_declarations": [
                    "H1Aux.stepanov_count",
                    "H1Aux.TwistingData.auxPoly",
                    "H1Aux.TwistingData.excessWeight",
                    "H1Aux.TwistingData.root_lemma",
                ],
                "extracted_lean.stepanov_count_v4341_status": "KERNEL-CHECKED",
                "extracted_lean.stepanov_count_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "extracted_lean.stepanov_count_receipt_log": LEAN_LOG_REL,
                "extracted_lean.stepanov_count_slice_sha256": "4795473595b654dd09cc331d97fdf6d540104def44eb802a8af5a1429f679519",
                "extracted_lean.stepanov_count_raw_slice_lines_sha256": "a61d1ee18430167080273551619e4f90fbce82d396d7c1e04166bc581d06e8ac",
                "extracted_lean.reconstructed_slice_file": SLICE_REL,
                "extracted_lean.reconstructed_slice_sha256": "d9d46d2b7c12e596aa44f7ea9bfd7f34bf5c2a6abf796a258f2e24011fb04aa9",
                "extracted_lean.slice_replay_scope": "Compiled live on v4.34.1 from extracted lines 1-24 and 91-120 of lean/H1AuxLemma.lean (deterministic reconstruction bundled in lean/H1AuxStepanovSlice.lean; historical ephemeral /tmp wrapper sha256 recorded as slice_sha256; not full 1,248-line H1AuxLemma.lean or full v4.35.0 grh-compact); adapts upstream lsernau/grh-lean RootLemma.lean",
                "extracted_lean.unit_separated_theorem_status": "PROVED",
                "extracted_lean.unit_separated_lean_formalization": "OPEN",
                "extracted_lean.finite_ring_check_scope": "multiplicity-one special case (E_i = 1; 14,336 unit-separated root subsets over Z/4Z, Z/8Z, Z/9Z)",
                "extracted_lean.root_lemma_v4341_port_status": "OPEN",
                "extracted_lean.full_grh_compact_v4350_status": "OPEN",
                "zhang_zagier_82a_barrier.source_note": "CITED from GCY Zhang-Zagier (82a) companion Zenodo deposits (p77 DOI 10.5281/zenodo.24638084, p79 DOI 10.5281/zenodo.24640795, p81 DOI 10.5281/zenodo.24651446); outer rational inequality verified by verify.py",
                "zhang_zagier_82a_barrier.v5_lower_num": 999329,
                "zhang_zagier_82a_barrier.v5_lower_den": 4000000,
                "zhang_zagier_82a_barrier.v5_upper_num": 249835,
                "zhang_zagier_82a_barrier.v5_upper_den": 1000000,
                "zhang_zagier_82a_barrier.quarter_num": 1,
                "zhang_zagier_82a_barrier.quarter_den": 4,
                "zhang_zagier_82a_barrier.v5_integral_upper_decimal": "0.2498349137",
                "zhang_zagier_82a_barrier.c82a_upper_decimal": "0.251873024384",
                "zhang_zagier_82a_barrier.b_star_upper_decimal": "0.88347859",
                "zhang_zagier_82a_barrier.c_tau_tilde_upper_decimal": "1.625512",
                "zhang_zagier_82a_barrier.h_cap_interval": ["0.3263959853", "0.3263959937"],
                "zhang_zagier_82a_barrier.place": "Archimedean (complex plane C, logarithmic capacity cap(Omega_-) <= 1, |Delta(Q)| >= 1)",
                "root_lemma_domain.place": "Non-Archimedean (w^2 = p, finite residue field q = (p^o0)^N, 5 <= p^o0)",
                "root_lemma_domain.output_bound": "Finsupp.weight (T.excessWeight i a a') alpha <= 0",
                "transfer_verdict": "NO_DIRECT_TRANSFER_IDENTIFIED",
            },
            label="transfer_boundary",
        )
    )
    tb_dump = repr(tb)
    tb_found, tb_id_errs = gr.extract_exact_identifiers(
        tb_dump,
        re.compile(r"([A-Za-z_][A-Za-z0-9_]*\.[A-Za-z0-9_.]+)"),
        required_exact=sorted(EXPECTED_TRANSFER_DOTTED),
        strip_universe_suffix=False,
        label="transfer_boundary identifiers",
    )
    pin_errs.extend(tb_id_errs)
    extra_tb_ids = sorted(tb_found - EXPECTED_TRANSFER_DOTTED)
    if extra_tb_ids:
        pin_errs.append(f"transfer_boundary unexpected dotted identifier(s): {extra_tb_ids}")

    if isinstance(manifest, dict):
        pin_errs.extend(
            gr.check_pinned_json_fields(
                manifest,
                {
                    "schema_version": "gcy-claims-v2.5",
                    "bundle_id": SLUG,
                    "version": VERSION,
                    "release_state": "DRAFT",
                    "publication_authorized": False,
                    "external_specialist_review": "OPEN",
                    "verification_scope": EXPECTED_VERIFICATION_SCOPE,
                    "toolchain.python_version": "3.14.10",
                    "toolchain.upstream_lean_toolchain": "leanprover/lean4:v4.35.0",
                    "toolchain.upstream_mathlib_rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
                    "toolchain.v4341_test_toolchain": "leanprover/lean4:v4.34.1",
                    "toolchain.v4341_test_mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
                    "toolchain.gcy_claims_sha256": EXPECTED_CANONICAL_DIGESTS["scripts/gcy_claims.py"],
                    "toolchain.gcy_receipts_sha256": EXPECTED_CANONICAL_DIGESTS["scripts/gcy_receipts.py"],
                    "lean_logs.0.file": LEAN_LOG_REL,
                    "lean_logs.0.expected_decls": ["H1Aux.stepanov_count"],
                    "lean_logs.0.allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
                    "lean_logs.0.forbidden_axioms": ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"],
                    "tex_logs.0.file": LOG_REL,
                    "doc_coverage": EXPECTED_DOC_COVERAGE,
                    "generated_blocks": EXPECTED_GENERATED_BLOCKS,
                },
                label="claims.json",
            )
        )
        if sha256_bytes(json.dumps(manifest.get("claims"), sort_keys=True).encode("utf-8")) != EXPECTED_CLAIMS_SCHEMA_SHA256:
            pin_errs.append("claims.json internal claims ledger mutated")
        if sha256_bytes(json.dumps(manifest.get("non_claim_allowlist"), sort_keys=True).encode("utf-8")) != EXPECTED_ALLOWLIST_SHA256:
            pin_errs.append("claims.json non_claim_allowlist entries/reasons mutated")
        pin_errs.extend(gr.check_pinned_file_digests(ROOT, EXPECTED_LICENSE_DIGESTS, label="license files"))
        lean_log_entry = manifest.get("lean", {}).get("logs", {}).get(LEAN_LOG_REL, {})
        pin_errs.extend(
            gr.check_pinned_json_fields(
                lean_log_entry,
                {
                    "expected_decls": ["H1Aux.stepanov_count"],
                    "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
                    "require_leanchecker_pass": False,
                },
                label=f"claims.lean.logs[{LEAN_LOG_REL}]",
            )
        )
        got_statuses = {
            c.get("id"): c.get("status")
            for c in manifest.get("claims", [])
            if isinstance(c, dict)
        }
        if got_statuses != EXPECTED_CLAIM_STATUSES:
            pin_errs.append(f"claims.json statuses {got_statuses!r} != {EXPECTED_CLAIM_STATUSES!r}")

    if pin_errs:
        return False, "; ".join(pin_errs)

    return True, "pinned intake, transfer boundary (NO_DIRECT_TRANSFER_IDENTIFIED), 82a DOIs, and rational bracket verified"


def check_lean_source(lean_txt, lean_bytes_sha256, slice_txt=None, slice_bytes_sha256=None, tb=None):
    lines = lean_txt.splitlines()
    if len(lines) != 1248:
        return False, f"expected 1248 lines in H1AuxLemma.lean, got {len(lines)}"
    if lean_bytes_sha256 != "bfdc99651981b82de532ec3ab867fa7a3515106457889b6710f4a37afd4ce511":
        return False, "H1AuxLemma.lean SHA-256 mismatch against pinned extraction"
    no_comments = gc.strip_lean_comments_and_strings(lean_txt)
    m = DISALLOWED_LEAN_CODE_RE.search(no_comments)
    if m:
        return False, f"disallowed token in Lean code: {m.group(1)}"
    for req in ("lemma stepanov_count", "def auxPoly", "theorem root_lemma", "def excessWeight"):
        if req not in no_comments:
            return False, f"missing Lean declaration in comment-stripped code: {req}"
    expected_raw54_lines = lines[0:24] + lines[90:120]
    raw_slice = ("\n".join(expected_raw54_lines) + "\n").encode("utf-8")
    raw_slice_sha = sha256_bytes(raw_slice)
    if raw_slice_sha != "a61d1ee18430167080273551619e4f90fbce82d396d7c1e04166bc581d06e8ac":
        return False, f"extracted slice lines 1-24 + 91-120 SHA-256 mismatch: {raw_slice_sha}"

    if slice_txt is not None:
        slines = slice_txt.splitlines()
        if len(slines) < 54 or slines[:54] != expected_raw54_lines:
            return False, f"{SLICE_REL} first 54 lines do not match H1AuxLemma.lean lines 1-24 + 91-120 verbatim"
        if "#print axioms H1Aux.stepanov_count" not in slines[54:]:
            return False, f"{SLICE_REL} missing #print axioms H1Aux.stepanov_count footer"
        if tb is not None and slice_bytes_sha256 is not None:
            exp_slice_file_sha = tb["extracted_lean"].get("reconstructed_slice_sha256", "").lower()
            if slice_bytes_sha256 != exp_slice_file_sha:
                return False, f"{SLICE_REL} SHA-256 mismatch: got {slice_bytes_sha256}, expected {exp_slice_file_sha}"

    return True, f"H1AuxLemma.lean (1,248 lines, 0 code trust-holes, 4 decls) + {SLICE_REL} verbatim 54-line slice verified"


def check_unit_separated_finite_illustrations():
    """Check finite-ring multiplicity-one (E_i=1) unit-separated root subsets over Z/4Z, Z/8Z, Z/9Z (deg <= 3)."""
    checks = 0
    examples = 0
    for q in (4, 8, 9):
        for degree in range(4):
            for low in product(range(q), repeat=degree):
                for lead in range(1, q):
                    coeff = low + (lead,)
                    roots = [x for x in range(q) if sum(c * (x ** i) for i, c in enumerate(coeff)) % q == 0]
                    if len(roots) > degree:
                        examples += 1
                    for k in range(1, min(len(roots), q) + 1):
                        for subset in combinations(roots, k):
                            if all(gcd(x - y, q) == 1 for x, y in combinations(subset, 2)):
                                if k > degree:
                                    return False, f"unit-separated bound violated mod {q}: k={k} > deg={degree}"
                                checks += 1
    if checks != 14336 or examples != 690:
        return False, f"unexpected finite-ring count (checks={checks}, examples={examples})"
    return True, "14,336 multiplicity-one (E_i=1) unit-separated root subsets checked over Z/4Z, Z/8Z, Z/9Z (690 ordinary-degree exceedances)"


def check_lean_receipt(log_txt, tb, *, strict_receipt=True):
    """Verify Lean replay receipt strictly via shared gcy_receipts v1.2 parser and JSON semantic parity (GRH-R12-01/02, B13-R1/R10.5)."""
    errs = gc.verify_lean_log(
        log_txt,
        expected_decls=["H1Aux.stepanov_count"],
        allowed_axioms=("propext", "Classical.choice", "Quot.sound"),
        forbidden_axioms=("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"),
        label=LEAN_LOG_REL,
    )
    if errs:
        return False, "; ".join(errs)

    el = tb["extracted_lean"]
    if not strict_receipt:
        # Legacy r2.3 substring behavior (for R2 kill-test non-vacuity demonstration only)
        for needle in (
            "Lean (version 4.34.1,",
            f"mathlib_rev: {tb['v4341_test_mathlib_rev']}",
            f"source_sha256: {el['source_sha256']}",
            f"slice_sha256: {el['stepanov_count_slice_sha256']}",
            "exit_code: 0",
        ):
            if needle not in log_txt:
                return False, f"Lean receipt log missing expected pin {needle!r}"
        return True, "legacy substring check accepted"

    required_keys = (
        "utc_timestamp",
        "lean_version",
        "mathlib_rev",
        "source_file",
        "source_lines",
        "source_sha256",
        "extracted_slice",
        "slice_sha256",
        "exit_code",
    )
    parsed, kv_errs = gr.parse_kv_receipt(
        log_txt,
        required_keys=required_keys,
        allowed_keys=required_keys,
        header_end_marker="--- compiler output ---",
        label=LEAN_LOG_REL,
    )
    if kv_errs:
        return False, "; ".join(kv_errs)

    if "--- end compiler output ---" not in log_txt.splitlines():
        return False, f"{LEAN_LOG_REL}: missing '--- end compiler output ---' footer"
    nonempty_log = [ln.strip() for ln in log_txt.splitlines() if ln.strip()]
    if not nonempty_log or nonempty_log[0] != "# Live Lean v4.34.1 replay receipt for H1Aux.stepanov_count":
        return False, f"{LEAN_LOG_REL}: header line 1 tampered"
    if not nonempty_log or nonempty_log[-1] != "--- end compiler output ---":
        return False, f"{LEAN_LOG_REL}: must terminate with '--- end compiler output ---'"

    rc_errs = gr.require_singleton_rc(log_txt, "exit_code", 0, command_rc=0, label=LEAN_LOG_REL)
    if rc_errs:
        return False, "; ".join(rc_errs)

    hash_errs = []
    hash_errs.extend(gr.check_exact_hash_field(log_txt, "source_sha256", el["source_sha256"], label=LEAN_LOG_REL))
    hash_errs.extend(gr.check_exact_hash_field(log_txt, "slice_sha256", el["stepanov_count_slice_sha256"], label=LEAN_LOG_REL))
    if hash_errs:
        return False, "; ".join(hash_errs)

    expected_lean_ver = "Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)"
    if parsed["lean_version"] != expected_lean_ver:
        return False, f"{LEAN_LOG_REL}: unexpected lean_version {parsed['lean_version']!r}"
    if parsed["mathlib_rev"] != tb["v4341_test_mathlib_rev"]:
        return False, f"{LEAN_LOG_REL}: mathlib_rev mismatch {parsed['mathlib_rev']!r}"
    if parsed["source_file"] != el["file"]:
        return False, f"{LEAN_LOG_REL}: source_file {parsed['source_file']!r} != JSON {el['file']!r}"
    if parsed["source_lines"] != str(el["lines"]):
        return False, f"{LEAN_LOG_REL}: source_lines {parsed['source_lines']!r} != JSON {el['lines']!r}"
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", parsed["utc_timestamp"]):
        return False, f"{LEAN_LOG_REL}: malformed utc_timestamp {parsed['utc_timestamp']!r}"
    try:
        dt = datetime.datetime.fromisoformat(parsed["utc_timestamp"].replace("Z", "+00:00"))
    except ValueError as exc:
        return False, f"{LEAN_LOG_REL}: invalid calendar utc_timestamp {parsed['utc_timestamp']!r}: {exc}"
    if dt.utcoffset() != datetime.timedelta(0) or parsed["utc_timestamp"] != "2026-12-07T03:58:41Z":
        return False, f"{LEAN_LOG_REL}: utc_timestamp mismatch {parsed['utc_timestamp']!r}"

    # GRH-R13-01: strict compiler-output body grammar (exactly 1 axioms line, 0 errors/extra lines)
    log_lines = [ln.strip() for ln in log_txt.splitlines()]
    try:
        start_idx = log_lines.index("--- compiler output ---")
        end_idx = log_lines.index("--- end compiler output ---")
    except ValueError:
        return False, f"{LEAN_LOG_REL}: missing compiler output delimiters"
    if end_idx <= start_idx:
        return False, f"{LEAN_LOG_REL}: malformed compiler output delimiter order"
    body_nonempty = [ln for ln in log_lines[start_idx + 1 : end_idx] if ln]
    expected_axiom_line = f"'H1Aux.stepanov_count' depends on axioms: [{', '.join(el['stepanov_count_axioms'])}]"
    if body_nonempty != [expected_axiom_line]:
        return False, f"{LEAN_LOG_REL}: unexpected compiler output body {body_nonempty!r}"
    expected_slice_desc = "lines 1-24 and 91-120 verbatim + #print axioms H1Aux.stepanov_count (linter.style.haveILetI=false)"
    if parsed["extracted_slice"] != expected_slice_desc:
        return False, f"{LEAN_LOG_REL}: unexpected extracted_slice {parsed['extracted_slice']!r}"

    _, id_errs = gr.extract_exact_identifiers(
        log_txt,
        gr.PRINT_AXIOMS_RE,
        required_exact=["H1Aux.stepanov_count"],
        reject_duplicates=True,
        label=LEAN_LOG_REL,
    )
    if id_errs:
        return False, "; ".join(id_errs)
    all_step_ids, all_step_errs = gr.extract_exact_identifiers(
        log_txt,
        re.compile(r"([A-Za-z0-9_.]*stepanov_count[A-Za-z0-9_.]*)"),
        required_exact=["H1Aux.stepanov_count"],
        strip_universe_suffix=False,
        label=f"{LEAN_LOG_REL} all stepanov tokens",
    )
    if all_step_errs or all_step_ids != {"H1Aux.stepanov_count"}:
        return False, f"{LEAN_LOG_REL}: unexpected stepanov identifier(s): {sorted(all_step_ids)} ({all_step_errs})"

    return True, f"{LEAN_LOG_REL} verified via gcy_receipts singleton parser (v4.34.1, exit_code=0, [propext, Classical.choice, Quot.sound])"


def check_tex_log_integrity(tex_log_txt, *, strict_tex=True):
    tex_errs = gc.check_tex_pdf_log(tex_log_txt, label=LOG_REL)
    if tex_errs:
        return False, "; ".join(tex_errs)
    if strict_tex:
        bad_tex_re = re.compile(r"(?:^\s*!|^\s*error:|LaTeX Error|Runaway argument|Undefined control sequence|Fatal error|Emergency stop|Overfull \\hbox)", re.IGNORECASE)
        for ln_no, ln in enumerate(tex_log_txt.splitlines(), 1):
            if bad_tex_re.search(ln):
                return False, f"{LOG_REL}:{ln_no}: disallowed diagnostic line {ln!r}"
    nonempty = [ln.strip() for ln in tex_log_txt.splitlines() if ln.strip()]
    tail = "".join(nonempty[-2:]) if len(nonempty) >= 2 else "".join(nonempty)
    if not re.fullmatch(rf"Output written on {re.escape(SLUG)}\.xdv \({EXPECTED_PDF_PAGES} pages?, \d+ bytes\)\.", tail):
        return False, f"{LOG_REL}: missing/truncated Tectonic EOF sentinel or page count != {EXPECTED_PDF_PAGES} (got tail {tail!r})"
    tex_ids, _ = gr.extract_exact_identifiers(
        tex_log_txt,
        re.compile(r"([A-Za-z0-9_.]*(?:stepanov_count|Nat\.card)[A-Za-z0-9_.]*)"),
        required_exact=("H1Aux.stepanov_count", "Nat.card"),
        strip_universe_suffix=False,
        label=LOG_REL,
    )
    if tex_ids != {"H1Aux.stepanov_count", "Nat.card"}:
        return False, f"{LOG_REL}: unexpected/affixed Lean identifier(s) in TeX log: {sorted(tex_ids)}"
    return True, f"{LOG_REL} Tectonic EOF sentinel, strict diagnostics, and identifier integrity verified"


def mask_allowed_upstream(txt):
    return (
        txt.replace("Anthropic, PBC", "UpstreamCorp, PBC")
        .replace("at Anthropic", "at UpstreamOrg")
    )


def check_hygiene_all(doc_texts):
    masked = {k: mask_allowed_upstream(v) for k, v in doc_texts.items()}
    errs = gc.check_hygiene(masked)
    if errs:
        return False, "; ".join(errs)
    for rel, txt in doc_texts.items():
        low = txt.lower()
        for phrase in DISALLOWED_PHRASES:
            if phrase.lower() in low and not rel.endswith(".py"):
                return False, f"disallowed phrase {phrase!r} in {rel}"
        for mk in LOCAL_MARKERS:
            if mk in low:
                return False, f"local path marker {mk!r} in {rel}"
    return True, "gcy_claims hygiene clean across docs, TeX, closure, and Lean (0 banned words, 0 emails, 0 local paths)"


def check_all_text_hygiene(root):
    scanned = 0
    for dirpath, dns, filenames in os.walk(root):
        kept_dns = []
        for d in sorted(dns):
            dfull = os.path.join(dirpath, d)
            rel_d = os.path.relpath(dfull, root).replace("\\", "/")
            dst = os.lstat(dfull)
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                return False, f"symlink or non-directory entry prohibited: {rel_d}"
            if d == "__pycache__":
                return False, f"bytecode directory prohibited: {rel_d}"
            kept_dns.append(d)
        dns[:] = kept_dns
        for fn in sorted(filenames):
            full = os.path.join(dirpath, fn)
            rel = os.path.relpath(full, root).replace("\\", "/")
            fst = os.lstat(full)
            if os.path.islink(full) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                return False, f"symlink or non-regular entry prohibited: {rel}"
            if fst.st_nlink != 1:
                return False, f"hardlinked regular file prohibited (st_nlink={fst.st_nlink}): {rel}"
            if fn.endswith((".pyc", ".pyo")):
                return False, f"bytecode file prohibited: {rel}"
            if not fn.lower().endswith(TEXT_EXTS):
                continue
            with open(full, "r", encoding="utf-8", errors="replace") as f:
                low = f.read().lower()
            scanned += 1
            for mk in LOCAL_MARKERS:
                if mk in low:
                    return False, f"local path marker {mk!r} in {rel}"
    return True, f"0 local paths across all {scanned} text files"


def build_controls(
    sums_text, snap, listed, intake, tb, lean_txt, lean_sha, slice_txt, slice_sha,
    lean_log, manifest, texts_by_file, data_by_file, verifier_src, closure_txt, pdf_bytes, tex_log_txt,
):
    def ctrl_1():
        bad_sums = sums_text.replace(listed["README.md"], "0" * 64)
        ok, _, _ = check_manifest_integrity(bad_sums, snap)
        return not ok

    def ctrl_2():
        bad_tb = copy.deepcopy(tb)
        bad_tb["zhang_zagier_82a_barrier"]["v5_upper_num"] = 250001
        ok, _ = check_intake_and_boundary(intake, bad_tb, manifest)
        return not ok

    def ctrl_3():
        lines = lean_txt.splitlines()
        bad_lines = [
            "sorry" if ln.strip() == "#print axioms H1Aux.stepanov_count" else ln
            for ln in lines
        ]
        bad_lean = "\n".join(bad_lines) + "\n"
        ok, msg = check_lean_source(bad_lean, lean_sha)
        return (not ok) and ("disallowed token in Lean code: sorry" in msg)

    def ctrl_4():
        bad_intake = copy.deepcopy(intake)
        bad_intake["counts"]["grh-compact"]["lean_files"] = 795
        ok, _ = check_intake_and_boundary(bad_intake, tb, manifest)
        return not ok

    def ctrl_5():
        errs = gc.check_ast_zero_assert({"planted_assert.py": verifier_src + "\nassert True\n"})
        return len(errs) > 0

    def ctrl_6():
        bad_tb = copy.deepcopy(tb)
        bad_tb["extracted_lean"]["stepanov_count_v4341_status"] = "OPEN"
        bad_tb["extracted_lean"]["stepanov_count_axioms"] = ["sorryAx"]
        bad_data = copy.deepcopy(data_by_file)
        bad_data["data/transfer_boundary.json"] = bad_tb
        rep = gc.verify_claims(
            manifest,
            texts_by_file,
            data_by_file=bad_data,
            lean_logs={LEAN_LOG_REL: "'H1Aux.stepanov_count' depends on axioms: [sorryAx]\n"},
            tex_logs={LOG_REL: read_text(LOG_REL)},
            bundle_root=pathlib.Path(ROOT),
        )
        ok_tb, _ = check_intake_and_boundary(intake, bad_tb, manifest)
        return (not rep.ok) and (not ok_tb)

    def ctrl_7():
        bad_lean = lean_txt.replace("lemma stepanov_count", "-- lemma stepanov_count", 1)
        ok, msg = check_lean_source(bad_lean, lean_sha)
        return (not ok) and ("comment-stripped" in msg)

    def ctrl_8():
        tex_log_txt = read_text(LOG_REL)
        ok, results = gc.run_negative_controls(
            manifest,
            texts_by_file,
            data_by_file=data_by_file,
            extra_check=lambda case: gc.verify_claims(
                manifest,
                case.texts_by_file,
                data_by_file=case.data_by_file,
                lean_logs={LEAN_LOG_REL: lean_log},
                tex_logs={LOG_REL: tex_log_txt},
                bundle_root=pathlib.Path(ROOT),
            ),
            require_stage_diag_match=True,
        )
        return ok and len(results) >= 3

    def ctrl_9():
        bad_texts = copy.deepcopy(texts_by_file)
        if "CITATION.cff" in bad_texts and "KERNEL-CHECKED" in bad_texts["CITATION.cff"]:
            bad_texts["CITATION.cff"] = bad_texts["CITATION.cff"].replace("KERNEL-CHECKED", "OPEN", 1)
        rep = gc.verify_claims(
            manifest,
            bad_texts,
            data_by_file=data_by_file,
            lean_logs={LEAN_LOG_REL: lean_log},
            tex_logs={LOG_REL: read_text(LOG_REL)},
            bundle_root=pathlib.Path(ROOT),
        )
        ok, _ = gc.verify_control_diagnostic(
            rep.errors,
            expected_stage="S2-COVERAGE",
            expected_diag_id="GCY-CONF-GENERATED-BLOCK-MISMATCH",
            manifest=manifest,
        )
        return (not rep.ok) and ok

    def ctrl_10():
        bad_manifest = copy.deepcopy(manifest)
        bad_manifest["non_claim_allowlist"].append({
            "file": "README.md",
            "match": r"^Additional result: [\s\S]+",
            "is_regex": True,
            "occurrences": 1,
            "reason": "Planted regex allowlist control test",
        })
        rep = gc.verify_claims(
            bad_manifest,
            texts_by_file,
            data_by_file=data_by_file,
            lean_logs={LEAN_LOG_REL: lean_log},
            tex_logs={LOG_REL: read_text(LOG_REL)},
            bundle_root=pathlib.Path(ROOT),
        )
        ok, _ = gc.verify_control_diagnostic(
            rep.errors,
            expected_stage="S2-COVERAGE",
            expected_diag_id="GCY-CONF-SUSPICIOUS-ALLOWLIST",
            manifest=bad_manifest,
        )
        return (not rep.ok) and ok

    def ctrl_11():
        bad_texts = copy.deepcopy(texts_by_file)
        bad_texts["REPORT.md"] = texts_by_file["REPORT.md"] + "\nThe preceding conclusion is false.\n"
        rep = gc.verify_claims(
            manifest,
            bad_texts,
            data_by_file=data_by_file,
            lean_logs={LEAN_LOG_REL: lean_log},
            tex_logs={LOG_REL: read_text(LOG_REL)},
            bundle_root=pathlib.Path(ROOT),
        )
        ok, _ = gc.verify_control_diagnostic(
            rep.errors,
            expected_stage="S2-COVERAGE",
            expected_diag_id="GCY-CONF-APPROVED-TEXT-DRIFT",
            manifest=manifest,
        )
        return (not rep.ok) and ok

    def ctrl_12():
        # 2121Z: bytecode entry is VALIDLY listed in both disk & manifest so ONLY reject_pycache=True catches it
        pyc_rel = "scripts/__pycache__/gcy_claims.cpython-314.pyc"
        listed_with_pyc = list(REQUIRED_FILES) + [pyc_rel]

        def run_pyc_inv(reject_pyc):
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

        ok, _ = gr.run_kill_test(
            "pycache_pyc",
            lambda: run_pyc_inv(True),
            lambda: run_pyc_inv(False),
        )
        return ok

    def ctrl_13():
        # GRH-R12-01 Blocker: contradictory exit_code: 1 appended to valid receipt + R2 kill test
        bad_log = lean_log.rstrip("\n") + "\nexit_code: 1\n"
        ok, _ = gr.run_kill_test(
            "contradict_exit_code",
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=True),
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=False),
        )
        return ok

    def ctrl_14():
        # GRH-R12-01 Blocker: duplicate identical exit_code: 0 in header + R2 kill test
        bad_log = lean_log.replace("exit_code: 0\n", "exit_code: 0\nexit_code: 0\n", 1)
        ok, _ = gr.run_kill_test(
            "duplicate_exit_code",
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=True),
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=False),
        )
        return ok

    def ctrl_15():
        # GRH-R12-02 Blocker: contradictory source_sha256 appended + R2 kill test
        bad_log = lean_log.replace("exit_code: 0\n", f"source_sha256: {'0' * 64}\nexit_code: 0\n", 1)
        ok, _ = gr.run_kill_test(
            "contradict_source_sha256",
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=True),
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=False),
        )
        return ok

    def ctrl_16():
        # GRH-R12-02 Blocker: duplicate slice_sha256 + R2 kill test
        h_slice = tb["extracted_lean"]["stepanov_count_slice_sha256"]
        bad_log = lean_log.replace(f"slice_sha256: {h_slice}\n", f"slice_sha256: {h_slice}\nslice_sha256: {h_slice}\n", 1)
        ok, _ = gr.run_kill_test(
            "duplicate_slice_sha256",
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=True),
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=False),
        )
        return ok

    def ctrl_17():
        # R1 Exact identifier test: extended theorem name must NOT match H1Aux.stepanov_count
        bad_log = lean_log.replace("'H1Aux.stepanov_count'", "'H1Aux.stepanov_count_FAKE'")
        ok_on, _ = check_lean_receipt(bad_log, tb, strict_receipt=True)
        return not ok_on

    def ctrl_18():
        # GRH-R12-06 Deterministic slice check + R2 kill test
        bad_slice = slice_txt.replace("stepanov_count", "stepanov_count_tamper", 1)
        ok, _ = gr.run_kill_test(
            "deterministic_slice_tamper",
            lambda: check_lean_source(lean_txt, lean_sha, bad_slice, sha256_bytes(bad_slice.encode("utf-8")), tb),
            lambda: check_lean_source(lean_txt, lean_sha, None, None, None),
        )
        return ok

    def ctrl_19():
        # R6 Frozen toolchain tamper + R2 kill test
        bad_man = copy.deepcopy(manifest)
        bad_man["toolchain"]["gcy_receipts_sha256"] = "0" * 64
        ok, _ = gr.run_kill_test(
            "toolchain_hash_tamper",
            lambda: check_frozen_toolchain(bad_man, snap, enforce_toolchain=True),
            lambda: check_frozen_toolchain(bad_man, snap, enforce_toolchain=False),
        )
        return ok

    def ctrl_20():
        # R5 Findings closure missing/extended ID + R2 kill test
        bad_cl = closure_txt.replace("`GRH-R12-01`", "`GRH-R12-01-EXT`")
        ok, _ = gr.run_kill_test(
            "findings_id_tamper",
            lambda: check_findings_closure(bad_cl, enforce_closure=True),
            lambda: check_findings_closure(bad_cl, enforce_closure=False),
        )
        return ok

    def ctrl_21():
        # Stage 1A Strict JSON duplicate key + R2 kill test
        raw_dup = '{\n  "verdict": "KEEP-LEMMA-PARK-TRANSFER",\n  "verdict": "KEEP-LEMMA-PARK-TRANSFER"\n}'

        def run_dup(strict):
            if strict:
                try:
                    gr.loads_strict_json(raw_dup, label="dup_test.json")
                    return True, "accepted"
                except ValueError as exc:
                    return False, str(exc)
            return True, "strict_json_disabled"

        ok, _ = gr.run_kill_test(
            "strict_json_duplicate_key",
            lambda: run_dup(True),
            lambda: run_dup(False),
        )
        return ok

    def ctrl_22():
        # Stage 1A Tectonic truncated EOF log + R2 kill test
        trunc_log = "\n".join(tex_log_txt.splitlines()[:-1]) + "\n"
        ok, _ = gr.run_kill_test(
            "tex_log_truncated_eof",
            lambda: check_tex_log_integrity(trunc_log),
            lambda: (len(gc.check_tex_pdf_log(trunc_log, label=LOG_REL)) == 0, "skipped_eof_sentinel"),
        )
        return ok

    def ctrl_23():
        # GRH-R13-01: extra error line inside compiler output body
        bad_log = lean_log.replace("--- end compiler output ---", "error: injected syntax failure\n--- end compiler output ---")
        ok, _ = gr.run_kill_test(
            "lean_log_body_grammar",
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=True),
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=False),
        )
        return ok

    def ctrl_24():
        # GRH-R13-01: TeX error diagnostic inserted into .log
        bad_tex_log = tex_log_txt.replace("Package rerunfilecheck Info:", "error: synthetic TeX failure\nPackage rerunfilecheck Info:", 1)
        ok, _ = gr.run_kill_test(
            "tex_log_error_line",
            lambda: check_tex_log_integrity(bad_tex_log, strict_tex=True),
            lambda: check_tex_log_integrity(bad_tex_log, strict_tex=False),
        )
        return ok

    def ctrl_25():
        # GRH-R13-03: impossible calendar utc_timestamp (2026-99-99)
        bad_log = lean_log.replace("2026-12-07T03:58:41Z", "2026-99-99T03:58:41Z")
        ok, _ = gr.run_kill_test(
            "lean_log_utc_timestamp",
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=True),
            lambda: check_lean_receipt(bad_log, tb, strict_receipt=False),
        )
        return ok

    def ctrl_26():
        # GRH-R13-02/06: non-PDF bytes replacement rejected by format/page-count guard
        junk_pdf = b"X" * len(pdf_bytes)
        ok, _ = gr.run_kill_test(
            "pdf_format_and_page_count_guard",
            lambda: check_pdf_bytes_valid(junk_pdf, tex_log_txt, enforce_pdf=True),
            lambda: check_pdf_bytes_valid(junk_pdf, tex_log_txt, enforce_pdf=False),
        )
        return ok

    def ctrl_27():
        # GRH-R13-04: unknown extra key + string-wrapped integer in transfer_boundary
        bad_tb = copy.deepcopy(tb)
        bad_tb["extracted_lean"]["l3_extra_claim"] = True
        bad_tb["extracted_lean"]["lines"] = "1248"
        ok, _ = gr.run_kill_test(
            "closed_grh_schema_guard",
            lambda: check_closed_grh_schemas(intake, bad_tb, manifest, enforce_closed=True),
            lambda: check_closed_grh_schemas(intake, bad_tb, manifest, enforce_closed=False),
        )
        return ok

    def ctrl_28():
        # B13-R7: modified non-verifier file caught by PINNED_FILE_SHA256
        bad_snap = dict(snap)
        bad_snap["REVIEW-ALLOWLIST.md"] = (len(texts_by_file["REVIEW-ALLOWLIST.md"]) + 1, "0" * 64)
        ok, _ = gr.run_kill_test(
            "pinned_file_sha256_guard",
            lambda: check_pinned_bundle_files(bad_snap, enforce_pinned=True),
            lambda: check_pinned_bundle_files(bad_snap, enforce_pinned=False),
        )
        return ok

    def ctrl_29():
        # GRH-R13-08 (0110Z): symlinked directory pointing outside package rejected by snapshot_tree + lstat
        def symlink_dir_check(reject_sym):
            with tempfile.TemporaryDirectory() as td:
                outside = os.path.join(td, "outside")
                os.mkdir(outside)
                with open(os.path.join(outside, "unlisted.txt"), "w", encoding="utf-8") as fh:
                    fh.write("outside\n")
                pkg = os.path.join(td, "pkg")
                shutil.copytree(ROOT, pkg, symlinks=True, copy_function=shutil.copyfile)
                for _dp, _dns, _fns in os.walk(pkg):
                    os.chmod(_dp, 0o700)
                    for _fn in _fns:
                        os.chmod(os.path.join(_dp, _fn), 0o600)
                link_dst = os.path.join(pkg, "l3_link_dir")
                try:
                    os.symlink(outside, link_dst, target_is_directory=True)
                except (OSError, NotImplementedError):
                    def mock_walk(_r):
                        yield pkg, ["l3_link_dir"], []
                    def mock_lstat(p):
                        if os.path.basename(p) == "l3_link_dir":
                            return os.stat_result((stat.S_IFLNK | 0o777, 0, 0, 1, 0, 0, 0, 0, 0, 0))
                        return os.lstat(p)
                    bad_snap = snapshot_tree(pkg, walk_fn=mock_walk, lstat_fn=mock_lstat, reject_symlinks=reject_sym)
                    for rel, meta in bad_snap.items():
                        if meta[0] == "SYMLINK":
                            return False, f"symlink prohibited in bundle: {rel}"
                    return True, "accepted"
                bad_snap = snapshot_tree(pkg, reject_symlinks=reject_sym)
                ok_m, m_msg, _ = check_manifest_integrity(sums_text, bad_snap)
                return ok_m, m_msg

        ok, _ = gr.run_kill_test(
            "symlink_dir_guard",
            lambda: symlink_dir_check(True),
            lambda: symlink_dir_check(False),
        )
        return ok

    def _copy_writable(dst):
        shutil.copytree(ROOT, dst, symlinks=True, copy_function=shutil.copyfile)
        for _dp, _dns, _fns in os.walk(dst):
            os.chmod(_dp, 0o700)
            for _fn in _fns:
                os.chmod(os.path.join(_dp, _fn), 0o600)

    def ctrl_30():
        def check_empty(enforce):
            with tempfile.TemporaryDirectory() as td:
                pkg = os.path.join(td, "pkg")
                _copy_writable(pkg)
                os.mkdir(os.path.join(pkg, "l3_empty_dir"))
                bad_snap = snapshot_tree(pkg)
                ok_m, m_msg, _ = check_manifest_integrity(sums_text, bad_snap, check_dir_inventory=enforce)
                return ok_m, m_msg
        ok, _ = gr.run_kill_test("fsshape_empty_dir_guard", lambda: check_empty(True), lambda: check_empty(False))
        return ok

    def ctrl_31():
        def check_pyc_dir(enforce):
            with tempfile.TemporaryDirectory() as td:
                pkg = os.path.join(td, "pkg")
                _copy_writable(pkg)
                os.mkdir(os.path.join(pkg, "scripts", "__pycache__"))
                bad_snap = snapshot_tree(pkg)
                ok_m, m_msg, _ = check_manifest_integrity(sums_text, bad_snap, check_forbidden_bytecode=enforce, check_dir_inventory=enforce)
                return ok_m, m_msg
        ok, _ = gr.run_kill_test("fsshape_pycache_dir_guard", lambda: check_pyc_dir(True), lambda: check_pyc_dir(False))
        return ok

    def ctrl_32():
        def check_hardlink(enforce):
            with tempfile.TemporaryDirectory() as td:
                pkg = os.path.join(td, "pkg")
                _copy_writable(pkg)
                ext = os.path.join(td, "ext_copy")
                target = os.path.join(pkg, "CITATION.cff")
                with open(target, "rb") as fh:
                    blob = fh.read()
                with open(ext, "wb") as fh:
                    fh.write(blob)
                os.unlink(target)
                os.link(ext, target)
                bad_snap = snapshot_tree(pkg)
                if not enforce and "CITATION.cff" in bad_snap and bad_snap["CITATION.cff"][0] == "HARDLINK":
                    bad_snap["CITATION.cff"] = (len(blob), sha256_bytes(blob))
                ok_m, m_msg, _ = check_manifest_integrity(sums_text, bad_snap, check_hardlinks=enforce)
                return ok_m, m_msg
        ok, _ = gr.run_kill_test("fsshape_hardlink_guard", lambda: check_hardlink(True), lambda: check_hardlink(False))
        return ok

    def ctrl_33():
        def check_manifest_fmt(enforce):
            mut_sums = sums_text.replace("  ", "\t", 1).replace("\n", "\r\n")
            ok_m, m_msg, _ = check_manifest_integrity(mut_sums, snap, strict_manifest=enforce)
            return ok_m, m_msg
        ok, _ = gr.run_kill_test("manifest_grammar_guard", lambda: check_manifest_fmt(True), lambda: check_manifest_fmt(False))
        return ok

    def ctrl_34():
        # B13-R12 / GRH-R17-03: cache-independent -I -S -B external-sentinel shadow kill test
        def _clean_env():
            return {k: v for k, v in os.environ.items() if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"}

        def check_shadow_on():
            with tempfile.TemporaryDirectory() as td, tempfile.TemporaryDirectory() as ext_td:
                sentinel = os.path.join(ext_td, "shadow.hit")
                payload = (
                    "import os\n"
                    f"with open({sentinel!r}, 'w', encoding='utf-8') as _fh:\n"
                    "    _fh.write('HIT\\n')\n"
                    "os._exit(0)\n"
                )
                for rel_f, is_listed in (("ast.py", False), ("scripts/json.py", True)):
                    case_pkg = os.path.join(td, "c_" + rel_f.replace("/", "_") + ("_L" if is_listed else "_U"))
                    _copy_writable(case_pkg)
                    with open(os.path.join(case_pkg, rel_f), "w", encoding="utf-8") as _fh:
                        _fh.write(payload)
                    if is_listed:
                        h = sha256_bytes(payload.encode("utf-8"))
                        sums_p = os.path.join(case_pkg, "SHA256SUMS.txt")
                        with open(sums_p, "r", encoding="utf-8") as _fh:
                            lines = [ln for ln in _fh.read().splitlines() if ln]
                        lines.append(f"{h}  {rel_f}")
                        lines.sort(key=lambda s: s.split("  ", 1)[1])
                        with open(sums_p, "wb") as _fh:
                            _fh.write(("\n".join(lines) + "\n").encode("utf-8"))
                    ok_s0, _ = stage0_authenticate(case_pkg, enforce_inventory=True)
                    if ok_s0:
                        return True, f"Stage 0 failed to reject planted shadow {rel_f}"
                    env_c = _clean_env()
                    for cmd in (
                        [sys.executable, "-I", "-S", "-B", "verify.py", "--stage0-only"],
                    ):
                        proc = subprocess.run(cmd, cwd=case_pkg, env=env_c, capture_output=True, text=True, timeout=60)
                        if os.path.exists(sentinel):
                            return True, f"external sentinel written on {rel_f}"
                        if proc.returncode == 0 or "Stage 0 Bootstrap" not in proc.stderr:
                            return True, f"subprocess {cmd} failed to reject {rel_f}: rc={proc.returncode}"
                return False, "planted shadow modules rejected in Stage 0 with external sentinel absent"

        def check_shadow_off():
            with tempfile.TemporaryDirectory() as td, tempfile.TemporaryDirectory() as ext_td:
                sentinel = os.path.join(ext_td, "shadow_off.hit")
                payload = (
                    "import os\n"
                    f"with open({sentinel!r}, 'w', encoding='utf-8') as _fh:\n"
                    "    _fh.write('HIT\\n')\n"
                    "os._exit(0)\n"
                )
                pkg = os.path.join(td, "pkg_off")
                _copy_writable(pkg)
                with open(os.path.join(pkg, "ast.py"), "w", encoding="utf-8") as _fh:
                    _fh.write(payload)
                probe = (
                    "import sys\n"
                    "if 'ast' in sys.modules:\n"
                    "    sys.stderr.write('INVALID: ast preloaded\\n')\n"
                    "    sys.exit(2)\n"
                    f"sys.path.insert(0, {pkg!r})\n"
                    "import ast\n"
                    "sys.exit(1)\n"
                )
                p_off = subprocess.run(
                    [sys.executable, "-I", "-S", "-B", "-c", probe],
                    cwd=pkg,
                    env=_clean_env(),
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                if p_off.returncode == 2 or "INVALID:" in p_off.stderr:
                    return False, f"VACUOUS/INVALID control: {p_off.stderr.strip()}"
                return os.path.exists(sentinel), (
                    "disabled guard executed uncached planted ast.py and wrote external sentinel"
                    if os.path.exists(sentinel)
                    else f"vacuous: external sentinel absent (rc={p_off.returncode})"
                )

        ok, _ = gr.run_kill_test("b13_r12_shadow_module_guard", check_shadow_on, check_shadow_off)
        return ok

    def _clean_env_r13():
        return {k: v for k, v in os.environ.items() if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"}

    def _run_both_r13_kills():
        results = {}
        def _run_grh_kill(kname, _loc, fon, foff):
            ok_k, _ = gr.run_kill_test(kname, fon, foff)
            results[kname] = ok_k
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
                env_pp = _clean_env_r13()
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
                env_pp = _clean_env_r13()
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

        _run_grh_kill(
            "b13_r12_pythonpath_env_guard",
            "verify.py:_trusted_start",
            _r13_pp_on,
            _r13_pp_off,
        )

        def _r13_entry_on():
            expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"
            root_script = os.path.join(str(ROOT), "verify.py")
            env_clean = _clean_env_r13()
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
            p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=_clean_env_r13(), capture_output=True, text=True, timeout=60)
            if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
                return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
            return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

        _run_grh_kill(
            "b13_r13_entry_flags_guard",
            "verify.py:_trusted_start",
            _r13_entry_on,
            _r13_entry_off,
        )
        return results

    def ctrl_35():
        return bool(_run_both_r13_kills().get('b13_r12_pythonpath_env_guard'))

    def ctrl_36():
        return bool(_run_both_r13_kills().get('b13_r13_entry_flags_guard'))

    return [
        (1, "tampered SHA256SUMS digest", ctrl_1),
        (2, "Zhang-Zagier 82a upper bracket >= 1/4", ctrl_2),
        (3, "line-count-preserving Lean sorry injection", ctrl_3),
        (4, "grh-compact Lean file count tamper", ctrl_4),
        (5, "AST assert injection", ctrl_5),
        (6, "KERNEL-CHECKED->OPEN and sorryAx tamper", ctrl_6),
        (7, "comment-masked stepanov_count declaration", ctrl_7),
        (8, "gcy_claims automated negative controls", ctrl_8),
        (9, "generated summary block tamper", ctrl_9),
        (10, "regex allowlist control rejected", ctrl_10),
        (11, "appended negative prose drift rejected", ctrl_11),
        (12, "prohibited __pycache__/.pyc artifact validly listed in manifest (2121Z + R2 non-vacuity)", ctrl_12),
        (13, "GRH-R12-01 contradictory exit_code: 1 appended (R2 non-vacuity)", ctrl_13),
        (14, "GRH-R12-01 duplicate identical exit_code: 0 (R2 non-vacuity)", ctrl_14),
        (15, "GRH-R12-02 contradictory source_sha256 (R2 non-vacuity)", ctrl_15),
        (16, "GRH-R12-02 duplicate slice_sha256 (R2 non-vacuity)", ctrl_16),
        (17, "R1 extended theorem identifier rejected", ctrl_17),
        (18, "GRH-R12-06 deterministic slice file mismatch (R2 non-vacuity)", ctrl_18),
        (19, "R6 frozen toolchain hash mismatch (R2 non-vacuity)", ctrl_19),
        (20, "R5 FINDINGS-CLOSURE.md missing/extended ID (R2 non-vacuity)", ctrl_20),
        (21, "Stage 1A strict JSON duplicate key rejected (R2 non-vacuity)", ctrl_21),
        (22, "Stage 1A Tectonic truncated EOF log rejected (R2 non-vacuity)", ctrl_22),
        (23, "GRH-R13-01 compiler output body grammar rejected (R2 non-vacuity)", ctrl_23),
        (24, "GRH-R13-01 TeX error diagnostic rejected (R2 non-vacuity)", ctrl_24),
        (25, "GRH-R13-03 impossible calendar utc_timestamp rejected (R2 non-vacuity)", ctrl_25),
        (26, "GRH-R13-02/06 non-PDF bytes / page-count mismatch rejected (R2 non-vacuity)", ctrl_26),
        (27, "GRH-R13-04 closed recursive schema & nonneg int check (R2 non-vacuity)", ctrl_27),
        (28, "B13-R7 byte-pinned file digest guard (R2 non-vacuity)", ctrl_28),
        (29, "GRH-R13-08 symlinked directory pointing outside package rejected (0110Z + R2 non-vacuity)", ctrl_29),
        (30, "B13-R9.1 empty ordinary directory rejected (R2 non-vacuity)", ctrl_30),
        (31, "B13-R9.1 empty __pycache__ directory rejected (R2 non-vacuity)", ctrl_31),
        (32, "B13-R9.2 hardlinked regular file rejected (R2 non-vacuity)", ctrl_32),
        (33, "B13-R10.3 non-canonical SHA256SUMS.txt grammar rejected (R2 non-vacuity)", ctrl_33),
        (34, "B13-R12 / GRH-R17-03 cache-independent -I -S -B external-sentinel shadow guard (R2 non-vacuity)", ctrl_34),
        (35, "B13-R13 rebuilt R12-4 -I -S -B vs -S sitecustomize/usercustomize/ast/json/hashlib env guard (R2 non-vacuity)", ctrl_35),
        (36, "B13-R13 entry flags (-I -S required, exit 3, preset guard exit 1, re-exec) (R2 non-vacuity)", ctrl_36),
    ]


def run():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")

    parser = argparse.ArgumentParser(description=f"Verify {SLUG} archive (endpoint tree snapshot invariance).")
    parser.add_argument("--stage0-only", action="store_true", help="Run Stage 0 authentication only and exit")
    parser.add_argument("--tamper-control", type=int, choices=list(range(1, 37)), default=None)
    args = parser.parse_args()

    print(f"=== Verifying {SLUG} (Endpoint Tree Snapshot) ===")
    if args.tamper_control is None:
        print(f"  [Stage 0 Bootstrap] PASS: {_STAGE0_MSG}")
    snap = snapshot_tree(ROOT)

    sums_path = os.path.join(ROOT, "SHA256SUMS.txt")
    if not os.path.isfile(sums_path) or os.path.islink(sums_path):
        fail("Stage 0 Integrity", "SHA256SUMS.txt missing")
        return 1
    with open(sums_path, "rb") as _sf:
        sums_text = _sf.read().decode("utf-8")
    ok, msg, listed = check_manifest_integrity(sums_text, snap)
    if not ok:
        fail("Stage 0 Integrity", msg)
        return 1
    ok_pin, pin_msg = check_pinned_bundle_files(snap)
    if not ok_pin:
        fail("Stage 0 Byte-Pinning", pin_msg)
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 0 Integrity] PASS: {msg}; {pin_msg}; 0 symlinks, 0 non-regular entries")

    required = [
        "README.md",
        "CITATION.cff",
        "REPORT.md",
        "NOTICE.md",
        "REVIEW-ALLOWLIST.md",
        "FINDINGS-CLOSURE.md",
        "claims.json",
        "LICENSE-APACHE-2.0.txt",
        "LICENSE-CC-BY-4.0.txt",
        PDF_REL,
        TEX_REL,
        LOG_REL,
        LEAN_LOG_REL,
        "lean/H1AuxLemma.lean",
        SLICE_REL,
        "data/INTAKE-SUMMARY.json",
        "data/transfer_boundary.json",
        "scripts/gcy_claims.py",
        "scripts/gcy_receipts.py",
        "verify.py",
    ]
    for req in required:
        if not os.path.isfile(os.path.join(ROOT, req)):
            fail("Stage 1 Structure", f"missing required file: {req}")
            return 1

    readme_txt = read_text("README.md")
    cff_txt = read_text("CITATION.cff")
    report_txt = read_text("REPORT.md")
    notice_txt = read_text("NOTICE.md")
    allowlist_txt = read_text("REVIEW-ALLOWLIST.md")
    closure_txt = read_text("FINDINGS-CLOSURE.md")
    tex_txt = read_text(TEX_REL)
    tex_log_txt = read_text(LOG_REL)
    lean_log_txt = read_text(LEAN_LOG_REL)
    for tok in ("lsernau", "Anthropic, PBC", "Levent Alpöge", "Apache License, Version 2.0", "Creative Commons Attribution 4.0"):
        if tok not in notice_txt:
            fail("Stage 1 Attribution", f"NOTICE.md missing token: {tok}")
            return 1
    if args.tamper_control is None:
        print("  [Stage 1 Structure & Attribution] PASS: required deliverables, closure ledger, and NOTICE.md verified")

    manifest = gc.load_manifest(pathlib.Path(ROOT) / "claims.json")
    if sorted(manifest.get("required_files", [])) != sorted(REQUIRED_FILES):
        fail("Stage 1b RequiredFiles", "claims.json required_files mismatch with hardcoded REQUIRED_FILES")
        return 1
    ok_tc, tc_msg = check_frozen_toolchain(manifest, snap)
    if not ok_tc:
        fail("Stage 1b Toolchain", tc_msg)
        return 1
    ok_fc, fc_msg = check_findings_closure(closure_txt)
    if not ok_fc:
        fail("Stage 1b Closure", fc_msg)
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 1b Toolchain & Closure] PASS: {tc_msg}; {fc_msg}")

    try:
        intake = gr.loads_strict_json(read_text("data/INTAKE-SUMMARY.json"), label="data/INTAKE-SUMMARY.json")
        tb = gr.loads_strict_json(read_text("data/transfer_boundary.json"), label="data/transfer_boundary.json")
    except ValueError as exc:
        fail("Stage 2 Strict JSON", str(exc))
        return 1
    ok_cs, cs_msg = check_closed_grh_schemas(intake, tb, manifest)
    if not ok_cs:
        fail("Stage 2 Closed Schemas", cs_msg)
        return 1
    ok, bmsg = check_intake_and_boundary(intake, tb, manifest)
    if not ok:
        fail("Stage 2 Boundary & Intake", bmsg)
        return 1

    lean_path = os.path.join(ROOT, "lean/H1AuxLemma.lean")
    with open(lean_path, "rb") as fh:
        lean_sha = sha256_bytes(fh.read())
    lean_txt = read_text("lean/H1AuxLemma.lean")
    slice_path = os.path.join(ROOT, SLICE_REL)
    with open(slice_path, "rb") as fh:
        slice_sha = sha256_bytes(fh.read())
    slice_txt = read_text(SLICE_REL)

    ok, lmsg = check_lean_source(lean_txt, lean_sha, slice_txt, slice_sha, tb)
    if not ok:
        fail("Stage 2 Lean Source", lmsg)
        return 1

    ok, rmsg = check_lean_receipt(lean_log_txt, tb)
    if not ok:
        fail("Stage 2 Lean Replay Receipt", rmsg)
        return 1

    ok_tl, tl_msg = check_tex_log_integrity(tex_log_txt)
    if not ok_tl:
        fail("Stage 2 PDF Log", tl_msg)
        return 1
    pdf_bytes = pathlib.Path(os.path.join(ROOT, PDF_REL)).read_bytes()
    ok_pdf, pdf_msg = check_pdf_bytes_valid(pdf_bytes, tex_log_txt)
    if not ok_pdf:
        fail("Stage 2 PDF Format", pdf_msg)
        return 1
    ok_us, us_msg = check_unit_separated_finite_illustrations()
    if not ok_us:
        fail("Stage 2 Finite Unit-Separated Check", us_msg)
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 2 Intake, Boundary, Lean & PDF Log] PASS: {bmsg}; {lmsg}; {rmsg}; {pdf_msg}; {us_msg}")

    verifier_src = read_text("verify.py")
    claims_lib_src = read_text("scripts/gcy_claims.py")
    receipts_lib_src = read_text("scripts/gcy_receipts.py")
    ast_errs = gc.check_ast_zero_assert({
        "verify.py": verifier_src,
        "scripts/gcy_claims.py": claims_lib_src,
        "scripts/gcy_receipts.py": receipts_lib_src,
    })
    if ast_errs:
        fail("Stage 3 AST", "; ".join(ast_errs))
        return 1

    texts_by_file = {
        "README.md": readme_txt,
        "CITATION.cff": cff_txt,
        "REPORT.md": report_txt,
        "NOTICE.md": notice_txt,
        "REVIEW-ALLOWLIST.md": allowlist_txt,
        "FINDINGS-CLOSURE.md": closure_txt,
        TEX_REL: tex_txt,
    }
    data_by_file = {
        "data/INTAKE-SUMMARY.json": intake,
        "data/transfer_boundary.json": tb,
    }
    rep = gc.verify_claims(
        manifest,
        texts_by_file,
        data_by_file=data_by_file,
        lean_logs={LEAN_LOG_REL: lean_log_txt},
        tex_logs={LOG_REL: tex_log_txt},
        bundle_root=pathlib.Path(ROOT),
        pdf_bytes_by_file={PDF_REL: pdf_bytes},
    )
    if not rep.ok:
        fail("Stage 3 Claims", "; ".join(rep.errors))
        return 1

    ok, hmsg = check_hygiene_all({**texts_by_file, "lean/H1AuxLemma.lean": lean_txt, SLICE_REL: slice_txt})
    if not ok:
        fail("Stage 3 Hygiene", hmsg)
        return 1
    ok, all_hmsg = check_all_text_hygiene(ROOT)
    if not ok:
        fail("Stage 3 Archive Hygiene", all_hmsg)
        return 1
    if args.tamper_control is None:
        nb = sum(len(c.get("bounds", [])) for c in manifest["claims"])
        print(f"  [Stage 3 Claims, Hygiene & AST] PASS: claims ({len(manifest['claims'])} claims, {nb} bounds, 1 Lean log, 1 PDF log); 0 AST asserts; {hmsg}; {all_hmsg}")

    controls = build_controls(
        sums_text, snap, listed, intake, tb, lean_txt, lean_sha, slice_txt, slice_sha,
        lean_log_txt, manifest, texts_by_file, data_by_file, verifier_src, closure_txt, pdf_bytes, tex_log_txt,
    )
    if args.tamper_control is not None:
        for cid, cname, fn in controls:
            if cid == args.tamper_control:
                if fn():
                    print(f"  [Planted Tamper Control {cid}] EXPECTED REJECT (exit 1): {cname}")
                    return 1
                print(f"  [Planted Tamper Control {cid}] UNEXPECTED ACCEPT: {cname}")
                return 0
        return 1

    for cid, cname, fn in controls:
        if not fn():
            fail("Stage 4 Controls", f"planted control {cid} failed to reject: {cname}")
            return 1
    print(f"  [Stage 4 Controls] PASS: {len(controls)}/{len(controls)} planted tamper controls (incl. R2 kill tests) rejected")

    snap_after = snapshot_tree(ROOT)
    if snap_after != snap:
        fail("Stage 5 Endpoint Snapshot", "bundle tree modified between pre/post snapshots")
        return 1
    print(f"  [Stage 5 Endpoint Snapshot] PASS: {len(snap)} dir+file entries identical before/after run (endpoint snapshot only)")
    print(TERMINAL_RECEIPT)
    return 0


if __name__ == "__main__":
    sys.exit(run())
