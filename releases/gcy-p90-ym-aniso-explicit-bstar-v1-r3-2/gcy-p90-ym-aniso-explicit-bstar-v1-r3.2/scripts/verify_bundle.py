#!/usr/bin/env python3
"""Offline verifier for gcy-p90-ym-aniso-explicit-bstar-v1-r3.2 (GCY Standard, version 1.1.12). Pure Python 3 stdlib.
The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run. Exit code 0 only if every real check passes and every planted fault is caught.

Honest residual:
  Supported invocation: run with -I -S on a clean interpreter (python3 -B -O -I -S verify.py or python3 -B -O -I -S verify.py --quick).
  Startup hooks (.pth files, sitecustomize.py, usercustomize.py) are only excluded when -S is given (together with -I); missing -I or -S exits 3 with INCOMPATIBLE_ENVIRONMENT naming the supported command.
  Automated verification retains B13-R12 _trusted_start() (-I -S -B + PYTHON*-free env and GCY_TRUSTED_START preset-guard refusal in verify.py) as defense in depth,
  trust-root per-file SHA-256 pinning (verify.py), symlinked directory/file
  and non-regular filesystem object guards, closed JSON schemas, strict duplicate-rejecting parsing,
  ledger-bound claims, anchored assertions, exact/interval bounds, exact labeled (model, quantity) bindings,
  generated summary blocks, normalized approved_text_digests outside generated blocks,
  release_state/draft-stamp invariants, strict UTC timestamp validation, v2.5 literal-only allowlist/prose
  guards, strict canonical SHA256SUMS.txt grammar (B13-R10.3), authenticated bootstrap (B13-R11/R12/R13), and R2 non-vacuity kill tests (PB20..PB30); free prose outside ledger-bound anchors and generated
  summary blocks is human-reviewed and locked by approved_text_digests. Because claims.json and verify.py reside inside
  the archive (the root verifier cannot authenticate itself), obtain the archive SHA-256 digest from a trusted channel
  (Zenodo record or sidecar on gocheckyourself.org) and run on a clean Python 3 interpreter invoked with -B -O -I -S.

  Stage 0  fail-closed integrity (BEFORE importing any sibling bundle module): SHA256SUMS.txt covers every
           payload file, every hash matches, exact sealed file inventory, zero __pycache__/.pyc/.pyo,
           symlinked directory/file and non-regular filesystem object guards (os.path.islink + os.lstat
           across both dns and fns), and recursive AST zero-assert audit across every .py file in the bundle.
  Stage 0b closed JSON schemas (exact key sets at every depth, strict non-negative integer type checks,
           forbidden trust-hole key rejection, exact scope metadata pins), strict CITATION.cff validation,
           and strict ISO-8601 UTC timestamp validation/pinning.
  Stage 1  Stage 1 checks (verify_ym_aniso.main: degrees, Shen's D0 and b*, Fuss-Catalan lemma, 5 planted faults)
           and the Stage 1 intermediate rates in exact rationals.
  Stage 2  verify_ym_aniso_stage2.run_n for the two robust Stage 2 certificates (n = 3: Theorem 1' headline 1/416;
           n = 4: cross-check 25/37916).
  Stage 3  verify_ym_aniso_stage3.run_n for n = 3, 4, 5, 6 (Theorem 2' headlines; n = 3 cross-check).
  Stage 4  verify_s3b.main for Theorem 3' and reading R0 (all-orientation B-degree) recomputed by brute force.
  Stage 5  canonical claims (gcy_claims v2.5), exact labeled (model, quantity) bindings across MANUSCRIPT/README/
           CITATION, secondary numeric pool parity, and wording/hygiene checks.
  Stage 6  figures/fig1-bounds.svg XML semantic validation and byte-for-byte comparison with make_figure.build_svg().
  Stage 7  bundle-level planted faults (PB1..PB30), including real prohibited-bytecode manifest fixture (PB20),
           swapped (model, quantity) control (PB21), closed-schema/int-type/timestamp controls (PB22..PB24),
           isolated symlinked-directory fixture (PB25), filesystem-shape/hardlink fixture (PB26), strict
           manifest grammar fixture (PB27), B13-R12 cache-independent external-sentinel shadow fixture (PB28),
           B13-R13 environment-independent -I -S -B + PYTHONPATH (sitecustomize/usercustomize/ast/json/hashlib) sentinel control (PB29),
           B13-R13 entry-flag exit-3 and preset-guard refusal control (PB30), and R2 non-vacuity kill tests via gcy_receipts.run_kill_test.
  Stage 8  endpoint tree snapshot: the bundle tree (paths, directories, and file hashes) is identical before and after the run (endpoint snapshot; does not monitor transient writes during the run).

Usage (sole authenticated entrypoint from the unpacked bundle root; direct execution of scripts/verify_bundle.py is refused with exit 2 per B13-R10.1):
  python3 -B -O -I -S verify.py [--quick | --stage0-only] [--parity-extra FILE ...]
  --quick          fast structural/semantic/control gate: runs Stages 0, 0b, 4b, 5, 6, 7 (PB1..PB30 + R2 kill
                   tests), and 8 while skipping Stages 1-4 combinatorial replay (exits 0 on pass; run without
                   --quick for the full mathematical replay).
  --stage0-only    runs only root verify.py Stage 0 trust-root check and exits 0 with a Stage-0-only receipt.
  --parity-extra   also runs the Stage 5 number parity on the given text files (read only).
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/verify_bundle.py is a library module only; run 'python3 -B -O -I -S verify.py' (or '--quick') from the package root instead.\n")
    raise SystemExit(2)

import ast
import contextlib
import copy
import datetime
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from fractions import Fraction as F
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DATA = os.path.join(ROOT, "data")
SLUG = "gcy-p90-ym-aniso-explicit-bstar-v1-r3.2"
BUNDLE_VERSION = "1.1.12"
EXPECTED_SCHEMA_VERSION = "gcy-claims-v2.5"
EXPECTED_CLOSURE_TS = "2026-12-08T23:06:35Z"

EXPECTED_DIRS = frozenset({"data", "figures", "scripts"})

EXPECTED_SEALED_FILES = frozenset({
    "CITATION.cff",
    "FINDINGS-CLOSURE.md",
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "REVIEW-ALLOWLIST.md",
    "claims.json",
    "data/s3b_cert_U3.json",
    "data/s3b_super_U3.json",
    "data/stage2_cert_n3_robust.json",
    "data/stage2_cert_n4_robust.json",
    "data/stage3_cert_n3.json",
    "data/stage3_cert_n4.json",
    "data/stage3_cert_n5.json",
    "data/stage3_cert_n6.json",
    "data/stage3_super_n3.json",
    "data/stage3_super_n4.json",
    "data/stage3_super_n5.json",
    "data/stage3_super_n6.json",
    "figures/fig1-bounds.svg",
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "scripts/make_figure.py",
    "scripts/verify_bundle.py",
    "scripts/verify_s3b.py",
    "scripts/verify_ym_aniso.py",
    "scripts/verify_ym_aniso_stage2.py",
    "scripts/verify_ym_aniso_stage3.py",
    "verify.py",
})

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
STRICT_SHA256SUM_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\s*/](?:[^\r\n\t]*[^\s])?)$")
ISO_TS_RE = re.compile(r"\b\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z\b")
FORBIDDEN_TRUST_KEYS_RE = re.compile(
    r"^(?:is_regex|skip_.*|bypass.*|ignore_.*|allow_unverified|disable_.*|l3_.*)$",
    re.IGNORECASE,
)

RESULTS = []
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")


def check(name, ok, info=""):
    print(("  PASS " if ok else "  FAIL ") + name + ("  " + info if info else ""), flush=True)
    RESULTS.append((name, bool(ok)))
    return ok


def readb(rel):
    with open(os.path.join(ROOT, rel), "rb") as fh:
        return fh.read()


def readt(rel):
    return readb(rel).decode("utf-8")


# ------------------------------------------------------------------------------------------- Stage 0 / 8 (pure stdlib, fail-closed)
def sums_table(root, *, strict_grammar=True):
    p = os.path.join(root, "SHA256SUMS.txt")
    if not os.path.exists(p):
        return None, "SHA256SUMS.txt missing"
    st = os.lstat(p)
    if os.path.islink(p) or not stat.S_ISREG(st.st_mode):
        return None, "SHA256SUMS.txt is symlink or non-regular file"
    with open(p, "rb") as fh:
        raw = fh.read()
    out = {}
    if not strict_grammar:
        text = raw.decode("utf-8", errors="replace")
        for lineno, line in enumerate(text.splitlines(), 1):
            s = line.strip()
            if not s:
                continue
            parts = s.split(None, 1)
            if len(parts) != 2:
                return None, f"SHA256SUMS.txt:{lineno}: malformed line"
            h, rel = parts[0].lower(), parts[1].strip().replace("\\", "/")
            if rel.startswith("*"):
                rel = rel[1:]
            if rel.startswith("./"):
                rel = rel[2:]
            if not HEX64_RE.fullmatch(h):
                return None, f"SHA256SUMS.txt:{lineno}: invalid 64-hex digest {h!r}"
            out[rel] = h
        if not out:
            return None, "SHA256SUMS.txt empty"
        return out, ""
    if b"\r" in raw:
        return None, "SHA256SUMS.txt: CR/CRLF line endings forbidden (LF required)"
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return None, f"SHA256SUMS.txt: invalid UTF-8: {exc}"
    if not text or not text.endswith("\n"):
        return None, "SHA256SUMS.txt: empty or missing trailing LF"
    lines = text[:-1].split("\n")
    paths = []
    for lineno, line in enumerate(lines, 1):
        m = STRICT_SHA256SUM_LINE_RE.fullmatch(line)
        if not m:
            return None, f"SHA256SUMS.txt:{lineno}: non-canonical manifest line grammar: {line!r}"
        h, rel = m.group(1), m.group(2)
        if rel.startswith("./") or rel.startswith("/") or "//" in rel or "\\" in rel or ".." in rel.split("/"):
            return None, f"SHA256SUMS.txt:{lineno}: non-canonical path {rel!r}"
        if rel in out:
            return None, f"SHA256SUMS.txt:{lineno}: duplicate entry {rel!r}"
        out[rel] = h
        paths.append(rel)
    if not out:
        return None, "SHA256SUMS.txt empty"
    if paths != sorted(paths):
        return None, "SHA256SUMS.txt: manifest paths are not strictly sorted"
    return out, ""


def _is_bytecode_path(rel):
    parts = rel.replace("\\", "/").split("/")
    return rel.endswith((".pyc", ".pyo")) or "__pycache__" in parts


def integrity(root, override=None, extra_files=None, extra_sums=None, check_pycache=True, check_symlinks=True, check_dirs=True, check_hardlinks=True, check_inventory=True):
    """Verify SHA256SUMS.txt, exact sealed inventory, symlink/non-regular object guards, and bytecode absence.

    Optional fixture hooks (`override`, `extra_files`, `extra_sums`, `check_pycache`, `check_symlinks`)
    are used only by Stage 7 planted controls and R2 non-vacuity kill tests; production Stage 0 runs with
    all defaults.
    """
    tab, err = sums_table(root)
    if tab is None:
        return False, err
    if extra_sums:
        tab = dict(tab)
        tab.update(extra_sums)

    actual_dirs = set()
    actual_files = set()
    for dp, dns, fs in os.walk(root, followlinks=False):
        dns.sort()
        keep_dns = []
        for d in dns:
            dp_child = os.path.join(dp, d)
            rel_d = os.path.relpath(dp_child, root).replace(os.sep, "/")
            st = os.lstat(dp_child)
            if os.path.islink(dp_child) or stat.S_ISLNK(st.st_mode):
                if check_symlinks:
                    return False, f"forbidden symlinked directory: {rel_d}"
                continue
            if not stat.S_ISDIR(st.st_mode):
                if check_symlinks:
                    return False, f"forbidden non-directory entry: {rel_d} (mode={oct(st.st_mode)})"
                continue
            if check_pycache and check_dirs and d == "__pycache__":
                return False, f"forbidden bytecode/pycache directory: {rel_d}"
            actual_dirs.add(rel_d)
            keep_dns.append(d)
        dns[:] = keep_dns

        for f in sorted(fs):
            fp = os.path.join(dp, f)
            rel = os.path.relpath(fp, root).replace(os.sep, "/")
            st = os.lstat(fp)
            if os.path.islink(fp) or stat.S_ISLNK(st.st_mode):
                if check_symlinks:
                    return False, f"forbidden symlinked file: {rel}"
                continue
            if not stat.S_ISREG(st.st_mode):
                if check_symlinks:
                    return False, f"forbidden non-regular filesystem object: {rel} (mode={oct(st.st_mode)})"
                continue
            if check_hardlinks and st.st_nlink != 1:
                return False, f"forbidden hardlinked regular file (st_nlink={st.st_nlink}): {rel}"
            actual_files.add(rel)
    if check_dirs:
        exp_dirs = set(EXPECTED_DIRS)
        if actual_dirs != exp_dirs:
            return False, f"directory inventory mismatch (missing={sorted(exp_dirs - actual_dirs)}, extra={sorted(actual_dirs - exp_dirs)})"
    if extra_files:
        for rel in extra_files:
            actual_files.add(rel.replace("\\", "/"))

    if check_pycache:
        bad_pyc = sorted(p for p in actual_files if _is_bytecode_path(p))
        if bad_pyc:
            return False, f"forbidden bytecode/pycache artifact(s): {bad_pyc}"
        bad_tab_pyc = sorted(p for p in tab if _is_bytecode_path(p))
        if bad_tab_pyc:
            return False, f"forbidden bytecode/pycache entry in SHA256SUMS.txt: {bad_tab_pyc}"

    expected_set = set(EXPECTED_SEALED_FILES)
    if extra_sums:
        expected_set |= {p.replace("\\", "/") for p in extra_sums}

    tab_keys = set(tab.keys())
    if check_inventory and tab_keys != expected_set:
        missing_in_tab = sorted(expected_set - tab_keys)
        extra_in_tab = sorted(tab_keys - expected_set)
        return False, f"SHA256SUMS.txt inventory mismatch (missing={missing_in_tab}, extra={extra_in_tab})"

    present_non_sums = actual_files - {"SHA256SUMS.txt"}
    if present_non_sums != tab_keys:
        missing_disk = sorted(tab_keys - present_non_sums)
        extra_disk = sorted(present_non_sums - tab_keys)
        return False, f"bundle inventory mismatch (missing={missing_disk}, extra={extra_disk})"

    for rel, h in sorted(tab.items()):
        if override and rel in override:
            raw = override[rel]
        elif extra_files and rel in extra_files:
            raw = extra_files[rel]
        else:
            fp = os.path.join(root, rel)
            if not os.path.exists(fp):
                return False, f"missing {rel}"
            st = os.lstat(fp)
            if check_symlinks and (os.path.islink(fp) or not stat.S_ISREG(st.st_mode)):
                return False, f"forbidden non-regular file: {rel}"
            with open(fp, "rb") as fh:
                raw = fh.read()
        if hashlib.sha256(raw).hexdigest().lower() != h:
            return False, f"hash mismatch {rel}"

    return True, f"{len(tab)}/{len(tab)} sealed files, exact inventory, no symlinks/non-regular objects, no __pycache__"


def collect_all_py_sources(root):
    """Recursively collect every regular .py file under root without following symlinks (closes P90-R12-03)."""
    py_sources = {}
    for dp, dns, fs in os.walk(root, followlinks=False):
        dns[:] = sorted(
            d for d in dns
            if not os.path.islink(os.path.join(dp, d))
            and stat.S_ISDIR(os.lstat(os.path.join(dp, d)).st_mode)
        )
        for f in sorted(fs):
            if f.endswith(".py"):
                fp = os.path.join(dp, f)
                st = os.lstat(fp)
                if os.path.islink(fp) or not stat.S_ISREG(st.st_mode):
                    continue
                rel = os.path.relpath(fp, root).replace(os.sep, "/")
                with open(fp, "r", encoding="utf-8") as fh:
                    py_sources[rel] = fh.read()
    return py_sources


def ast_zero_assert_stdlib(py_sources):
    """Pure-stdlib recursive AST zero-assert check (usable before importing gcy_claims)."""
    errs = []
    for rel, src in sorted(py_sources.items()):
        try:
            tree = ast.parse(src, filename=rel)
        except SyntaxError as exc:
            errs.append(f"{rel}: syntax error line {exc.lineno}: {exc.msg}")
            continue
        lines = sorted(node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert))
        if lines:
            errs.append(f"{rel}: AST assert statement(s) at line(s) {lines}")
    return errs


def snapshot(root):
    snap = {}
    for dp, dns, fs in os.walk(root, followlinks=False):
        rel_d = os.path.relpath(dp, root).replace(os.sep, "/")
        snap["dir:" + rel_d] = None
        keep_dns = []
        for d in sorted(dns):
            dp_child = os.path.join(dp, d)
            rel_child = os.path.relpath(dp_child, root).replace(os.sep, "/")
            st = os.lstat(dp_child)
            if os.path.islink(dp_child) or stat.S_ISLNK(st.st_mode):
                snap["symlink_dir:" + rel_child] = os.readlink(dp_child)
            elif stat.S_ISDIR(st.st_mode):
                snap["dir:" + rel_child] = "dir"
                keep_dns.append(d)
            else:
                snap["nonregular_dir:" + rel_child] = st.st_mode
        dns[:] = keep_dns
        for f in sorted(fs):
            fp = os.path.join(dp, f)
            rel = os.path.relpath(fp, root).replace(os.sep, "/")
            st = os.lstat(fp)
            if os.path.islink(fp) or stat.S_ISLNK(st.st_mode):
                snap[rel] = ("symlink", os.readlink(fp))
            elif not stat.S_ISREG(st.st_mode):
                snap[rel] = ("non-regular", st.st_mode)
            else:
                with open(fp, "rb") as fh:
                    raw = fh.read()
                snap[rel] = (len(raw), hashlib.sha256(raw).hexdigest())
    return snap


def same_snapshot(a, b):
    if a == b:
        return None
    diff = sorted(set(a) ^ set(b)) + sorted(k for k in set(a) & set(b) if a[k] != b[k])
    return "changed: " + ", ".join(diff[:5])


# ------------------------------------------------------------------------------------------- Stage 0b closed schemas, CFF, timestamps
def _is_nonneg_int(v):
    return type(v) is int and v >= 0


def _is_pos_int(v):
    return type(v) is int and v >= 1


def _is_finite_float(v):
    return type(v) is float and math.isfinite(v)


def _is_rat_str(v):
    if type(v) is not str or not v.strip():
        return False
    try:
        F(v)
        return True
    except (ValueError, ZeroDivisionError):
        return False


def _scan_forbidden_keys(obj, path, errs):
    if isinstance(obj, dict):
        for k, v in obj.items():
            if FORBIDDEN_TRUST_KEYS_RE.match(str(k)):
                errs.append(f"{path}: forbidden trust-hole key {k!r}")
            _scan_forbidden_keys(v, f"{path}.{k}", errs)
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _scan_forbidden_keys(v, f"{path}[{i}]", errs)


def _check_exact_keys(d, expected, label, errs, check_unknown_keys=True):
    if not isinstance(d, dict):
        errs.append(f"{label}: expected JSON object, got {type(d).__name__}")
        return False
    actual = set(d.keys())
    missing = sorted(expected - actual)
    extra = sorted(actual - expected)
    if missing:
        errs.append(f"{label}: missing required key(s) {missing}")
    if check_unknown_keys and extra:
        errs.append(f"{label}: unexpected unknown key(s) {extra}")
    return not missing and (not extra if check_unknown_keys else True)


STAGE2_PINNED_META = {
    "stage2_cert_n3_robust.json": {
        "n": 3, "U": 6, "L": 40, "SP": 5, "rho": "52", "gamma": "59/2", "E": "1",
        "qstar": "1/104", "bstar_lower": "1/416", "types": 776, "seconds": 122, "robust": True,
        "nshapes": {"1": 2, "2": 20, "3": 276, "4": 4406, "5": 76534, "6": 1404268},
        "a_p": [1, 24, 540, 12032, 268938],
    },
    "stage2_cert_n4_robust.json": {
        "n": 4, "U": 4, "L": 24, "SP": 4, "rho": "9479/50", "gamma": "81", "E": "1",
        "qstar": "25/9479", "bstar_lower": "25/37916", "types": 8832, "seconds": 182, "robust": True,
        "nshapes": {"1": 4, "2": 96, "3": 3424, "4": 146320},
        "a_p": [1, 48, 2520, 142096],
    },
}

STAGE3_PINNED_META = {
    "stage3_cert_n3.json": {
        "n": 3, "U": 6, "Ls": 40, "SP": 5, "L2": 60, "depth": 3, "robust": True,
        "rho": "5191/100", "gamma": "59/2", "qstar": "50/5191", "bstar_lower": "25/10382",
        "types": 776, "seconds": 127,
        "nshapes": {"1": 2, "2": 20, "3": 276, "4": 4406, "5": 76534, "6": 1404268},
        "a_p": [1, 24, 540, 12032, 268938],
    },
    "stage3_cert_n4.json": {
        "n": 4, "U": 4, "Ls": 24, "SP": 4, "L2": 60, "depth": 3, "robust": True,
        "rho": "3557/20", "gamma": "81", "qstar": "10/3557", "bstar_lower": "5/7114",
        "types": 8832, "seconds": 206,
        "nshapes": {"1": 4, "2": 96, "3": 3424, "4": 146320},
        "a_p": [1, 48, 2520, 142096],
    },
    "stage3_cert_n5.json": {
        "n": 5, "U": 4, "Ls": 12, "SP": 3, "L2": 40, "depth": 2, "robust": True,
        "rho": "50509/100", "gamma": "739/4", "qstar": "50/50509", "bstar_lower": "25/101018",
        "types": 1024, "seconds": 399,
        "nshapes": {"1": 8, "2": 408, "3": 31576, "4": 2976756},
        "a_p": [1, 104, 12100],
    },
    "stage3_cert_n6.json": {
        "n": 6, "U": 3, "Ls": 10, "SP": 3, "L2": 60, "depth": 2, "robust": True,
        "rho": "25578/25", "gamma": "595/2", "qstar": "25/51156", "bstar_lower": "25/204624",
        "types": 2400, "seconds": 187,
        "nshapes": {"1": 12, "2": 960, "3": 118720},
        "a_p": [1, 160, 29520],
    },
}

SUPER_PINNED_META = {
    "stage3_super_n3.json": {"n": 3, "depth": 3, "gamma": "59/2", "D": 2 ** 40, "entries": 776},
    "stage3_super_n4.json": {"n": 4, "depth": 3, "gamma": "81", "D": 2 ** 40, "entries": 8832},
    "stage3_super_n5.json": {"n": 5, "depth": 2, "gamma": "739/4", "D": 2 ** 40, "entries": 1024},
    "stage3_super_n6.json": {"n": 6, "depth": 2, "gamma": "595/2", "D": 2 ** 40, "entries": 2400},
}


def validate_closed_json_schemas(manifest, certs, t3, supers, *, check_unknown_keys=True, check_int_types=True):
    """Enforce closed JSON schemas, strict int>=0 types, forbidden key checks, and exact scope pins (B13-R7)."""
    errs = []

    if check_unknown_keys:
        _scan_forbidden_keys(manifest, "claims.json", errs)
        for fn, d in sorted(certs.items()):
            _scan_forbidden_keys(d, f"data/{fn}", errs)
        _scan_forbidden_keys(t3, "data/s3b_cert_U3.json", errs)
        for fn, d in sorted(supers.items()):
            _scan_forbidden_keys(d, f"data/{fn}", errs)

    # 1. claims.json closed schema + scope metadata pins
    c_keys = {
        "schema_version", "bundle_id", "version", "required_files", "generated_blocks",
        "doc_coverage", "non_claim_allowlist", "receipts", "claims", "release_state",
        "publication_authorized", "external_specialist_review", "approved_text_digests",
    }
    _check_exact_keys(manifest, c_keys, "claims.json", errs, check_unknown_keys)
    scope_pins = {
        "schema_version": EXPECTED_SCHEMA_VERSION,
        "bundle_id": SLUG,
        "version": BUNDLE_VERSION,
        "release_state": "DRAFT",
        "publication_authorized": False,
        "external_specialist_review": "OPEN",
    }
    for k, exp in scope_pins.items():
        got = manifest.get(k)
        if type(got) is not type(exp) or got != exp:
            errs.append(f"claims.json: scope pin {k}={got!r} != expected {exp!r}")

    req_files = manifest.get("required_files")
    if not isinstance(req_files, list) or set(req_files) != (EXPECTED_SEALED_FILES | {"SHA256SUMS.txt"}):
        errs.append("claims.json: required_files does not match exact sealed inventory")

    dc = manifest.get("doc_coverage")
    if _check_exact_keys(dc, {"docs", "strict_allowlist", "v2_1", "v2_2"}, "claims.json.doc_coverage", errs, check_unknown_keys):
        if dc.get("docs") != ["README.md", "CITATION.cff", "MANUSCRIPT.md"]:
            errs.append(f"claims.json.doc_coverage.docs mismatch: {dc.get('docs')!r}")
        for bk in ("strict_allowlist", "v2_1", "v2_2"):
            if dc.get(bk) is not True:
                errs.append(f"claims.json.doc_coverage.{bk} must be True")

    gbs = manifest.get("generated_blocks")
    if isinstance(gbs, list):
        for i, gb in enumerate(gbs):
            _check_exact_keys(gb, {"id", "file", "format"}, f"claims.json.generated_blocks[{i}]", errs, check_unknown_keys)
    else:
        errs.append("claims.json.generated_blocks must be list")

    nal = manifest.get("non_claim_allowlist")
    if isinstance(nal, list):
        for i, item in enumerate(nal):
            if _check_exact_keys(item, {"file", "match", "occurrences", "reason"}, f"claims.json.non_claim_allowlist[{i}]", errs, check_unknown_keys):
                if check_int_types and not _is_pos_int(item.get("occurrences")):
                    errs.append(f"claims.json.non_claim_allowlist[{i}].occurrences must be int >= 1")
    else:
        errs.append("claims.json.non_claim_allowlist must be list")

    rcpts = manifest.get("receipts")
    if _check_exact_keys(rcpts, {"certificates"}, "claims.json.receipts", errs, check_unknown_keys):
        _check_exact_keys(rcpts.get("certificates"), {"expected_ids"}, "claims.json.receipts.certificates", errs, check_unknown_keys)

    atd = manifest.get("approved_text_digests")
    expected_atd = {"README.md", "CITATION.cff", "MANUSCRIPT.md", "FINDINGS-CLOSURE.md", "REVIEW-ALLOWLIST.md"}
    if _check_exact_keys(atd, expected_atd, "claims.json.approved_text_digests", errs, check_unknown_keys):
        for k, v in atd.items():
            if type(v) is not str or not HEX64_RE.fullmatch(v):
                errs.append(f"claims.json.approved_text_digests[{k!r}] must be lowercase 64-hex")

    claims_list = manifest.get("claims")
    if isinstance(claims_list, list):
        if len(claims_list) != 8:
            errs.append(f"claims.json.claims length {len(claims_list)} != 8")
        allowed_cl = {"id", "status", "forbidden_statuses", "statement", "locations", "bounds", "evidence"}
        req_cl = {"id", "status", "statement", "locations", "evidence"}
        for i, cl in enumerate(claims_list):
            if not isinstance(cl, dict):
                errs.append(f"claims.json.claims[{i}] must be dict")
                continue
            keys = set(cl.keys())
            if not req_cl.issubset(keys):
                errs.append(f"claims.json.claims[{i}] missing keys {sorted(req_cl - keys)}")
            if check_unknown_keys and (keys - allowed_cl):
                errs.append(f"claims.json.claims[{i}] unknown keys {sorted(keys - allowed_cl)}")
            for j, loc in enumerate(cl.get("locations", [])):
                _check_exact_keys(loc, {"file", "pattern"}, f"claims[{i}].locations[{j}]", errs, check_unknown_keys)
            for j, bnd in enumerate(cl.get("bounds", [])):
                if _check_exact_keys(bnd, {"id", "direction", "endpoint", "data_file", "data_path", "locations"}, f"claims[{i}].bounds[{j}]", errs, check_unknown_keys):
                    for k2, bl in enumerate(bnd.get("locations", [])):
                        _check_exact_keys(bl, {"file", "pattern"}, f"claims[{i}].bounds[{j}].locations[{k2}]", errs, check_unknown_keys)
            ev = cl.get("evidence")
            if isinstance(ev, dict):
                ev_keys = set(ev.keys())
                if ev_keys not in ({"data_file", "data_checks"}, {"note"}):
                    if check_unknown_keys or not ({"data_file", "data_checks"}.issubset(ev_keys) or {"note"}.issubset(ev_keys)):
                        errs.append(f"claims[{i}].evidence unexpected keys {sorted(ev_keys)}")
                for j, dc_item in enumerate(ev.get("data_checks", [])):
                    _check_exact_keys(dc_item, {"path", "equals"}, f"claims[{i}].evidence.data_checks[{j}]", errs, check_unknown_keys)
    else:
        errs.append("claims.json.claims must be list")

    # 2. Stage 2 cert closed schemas
    s2_keys = {
        "n", "U", "L", "SP", "rho", "gamma", "Yc", "Yp", "h", "E", "C", "qstar",
        "bstar_lower", "bstar_lower_float", "nshapes", "a_p", "types", "seconds", "robust",
    }
    for fn, exp in STAGE2_PINNED_META.items():
        d = certs[fn]
        lbl = f"data/{fn}"
        _check_exact_keys(d, s2_keys, lbl, errs, check_unknown_keys)
        for ik in ("n", "U", "L", "SP", "types", "seconds"):
            v = d.get(ik)
            if check_int_types and not _is_nonneg_int(v):
                errs.append(f"{lbl}.{ik}: must be non-negative int, got {v!r} ({type(v).__name__})")
            elif v != exp[ik]:
                errs.append(f"{lbl}.{ik}: {v!r} != expected {exp[ik]!r}")
        if d.get("robust") is not True:
            errs.append(f"{lbl}.robust must be True")
        for sk in ("rho", "gamma", "E", "qstar", "bstar_lower"):
            if d.get(sk) != exp[sk]:
                errs.append(f"{lbl}.{sk}: {d.get(sk)!r} != expected {exp[sk]!r}")
        for rk in ("Yc", "Yp", "C"):
            if not _is_rat_str(d.get(rk)):
                errs.append(f"{lbl}.{rk}: invalid rational string")
        if not isinstance(d.get("h"), list) or len(d["h"]) != 2 ** exp["n"] or not all(_is_rat_str(x) for x in d["h"]):
            errs.append(f"{lbl}.h: expected {2 ** exp['n']} rational strings")
        bf = d.get("bstar_lower_float")
        if not _is_finite_float(bf) or abs(bf - float(F(exp["bstar_lower"]))) > 1e-15:
            errs.append(f"{lbl}.bstar_lower_float mismatch: {bf!r}")
        ns = d.get("nshapes")
        if _check_exact_keys(ns, set(exp["nshapes"].keys()), f"{lbl}.nshapes", errs, check_unknown_keys):
            for k, ev in exp["nshapes"].items():
                got = ns.get(k)
                if check_int_types:
                    if not _is_nonneg_int(got):
                        errs.append(f"{lbl}.nshapes[{k!r}]: must be non-negative int, got {got!r}")
                    elif got != ev:
                        errs.append(f"{lbl}.nshapes[{k!r}]: {got!r} != {ev!r}")
                else:
                    try:
                        if int(got) != ev:
                            errs.append(f"{lbl}.nshapes[{k!r}]: {got!r} != {ev!r}")
                    except (TypeError, ValueError):
                        errs.append(f"{lbl}.nshapes[{k!r}]: {got!r} != {ev!r}")
        ap = d.get("a_p")
        if not isinstance(ap, list) or len(ap) != len(exp["a_p"]):
            errs.append(f"{lbl}.a_p length mismatch")
        else:
            for idx, (got, ev) in enumerate(zip(ap, exp["a_p"])):
                if check_int_types and not _is_nonneg_int(got):
                    errs.append(f"{lbl}.a_p[{idx}]: must be non-negative int, got {got!r}")
                elif got != ev:
                    errs.append(f"{lbl}.a_p[{idx}]: {got!r} != {ev!r}")

    # 3. Stage 3 cert closed schemas
    s3_keys = {
        "n", "U", "Ls", "SP", "L2", "depth", "robust", "rho", "gamma", "Yc", "Yp", "h",
        "C", "Cfloat", "qstar", "bstar_lower", "bstar_lower_float", "nshapes", "a_p", "types", "seconds",
    }
    for fn, exp in STAGE3_PINNED_META.items():
        d = certs[fn]
        lbl = f"data/{fn}"
        _check_exact_keys(d, s3_keys, lbl, errs, check_unknown_keys)
        for ik in ("n", "U", "Ls", "SP", "L2", "depth", "types", "seconds"):
            v = d.get(ik)
            if check_int_types and not _is_nonneg_int(v):
                errs.append(f"{lbl}.{ik}: must be non-negative int, got {v!r} ({type(v).__name__})")
            elif v != exp[ik]:
                errs.append(f"{lbl}.{ik}: {v!r} != expected {exp[ik]!r}")
        if d.get("robust") is not True:
            errs.append(f"{lbl}.robust must be True")
        for sk in ("rho", "gamma", "qstar", "bstar_lower"):
            if d.get(sk) != exp[sk]:
                errs.append(f"{lbl}.{sk}: {d.get(sk)!r} != expected {exp[sk]!r}")
        for rk in ("Yc", "Yp", "C"):
            if not _is_rat_str(d.get(rk)):
                errs.append(f"{lbl}.{rk}: invalid rational string")
        if not isinstance(d.get("h"), list) or len(d["h"]) != 2 ** exp["n"] or not all(_is_rat_str(x) for x in d["h"]):
            errs.append(f"{lbl}.h: expected {2 ** exp['n']} rational strings")
        cf = d.get("Cfloat")
        if not _is_finite_float(cf) or (_is_rat_str(d.get("C")) and abs(cf - float(F(d["C"]))) > 1e-5):
            errs.append(f"{lbl}.Cfloat mismatch: {cf!r}")
        bf = d.get("bstar_lower_float")
        if not _is_finite_float(bf) or abs(bf - float(F(exp["bstar_lower"]))) > 1e-15:
            errs.append(f"{lbl}.bstar_lower_float mismatch: {bf!r}")
        ns = d.get("nshapes")
        if _check_exact_keys(ns, set(exp["nshapes"].keys()), f"{lbl}.nshapes", errs, check_unknown_keys):
            for k, ev in exp["nshapes"].items():
                got = ns.get(k)
                if check_int_types:
                    if not _is_nonneg_int(got):
                        errs.append(f"{lbl}.nshapes[{k!r}]: must be non-negative int, got {got!r}")
                    elif got != ev:
                        errs.append(f"{lbl}.nshapes[{k!r}]: {got!r} != {ev!r}")
                else:
                    try:
                        if int(got) != ev:
                            errs.append(f"{lbl}.nshapes[{k!r}]: {got!r} != {ev!r}")
                    except (TypeError, ValueError):
                        errs.append(f"{lbl}.nshapes[{k!r}]: {got!r} != {ev!r}")
        ap = d.get("a_p")
        if not isinstance(ap, list) or len(ap) != len(exp["a_p"]):
            errs.append(f"{lbl}.a_p length mismatch")
        else:
            for idx, (got, ev) in enumerate(zip(ap, exp["a_p"])):
                if check_int_types and not _is_nonneg_int(got):
                    errs.append(f"{lbl}.a_p[{idx}]: must be non-negative int, got {got!r}")
                elif got != ev:
                    errs.append(f"{lbl}.a_p[{idx}]: {got!r} != {ev!r}")

    # 4. Stage 3B cert closed schema
    s3b_keys = {
        "theorem", "Delta_B", "Delta_markable", "Delta_anyplaquette_markable_nbrs", "Dl",
        "part1", "U", "Ls", "L2", "types", "nshapes", "shapes", "gamma", "Y", "series",
        "rho", "rho_float", "h", "C", "C_float", "qstar", "delta_lower", "delta_lower_float",
        "delta_upper_float", "decay_rate_m", "prefactor", "seconds",
    }
    lbl = "data/s3b_cert_U3.json"
    _check_exact_keys(t3, s3b_keys, lbl, errs, check_unknown_keys)
    s3b_ints = {
        "Delta_B": 271, "Delta_markable": 250, "Delta_anyplaquette_markable_nbrs": 270,
        "Dl": 48, "U": 3, "Ls": 16, "L2": 80, "types": 2992, "seconds": 118,
    }
    for ik, ev in s3b_ints.items():
        v = t3.get(ik)
        if check_int_types and not _is_nonneg_int(v):
            errs.append(f"{lbl}.{ik}: must be non-negative int, got {v!r}")
        elif v != ev:
            errs.append(f"{lbl}.{ik}: {v!r} != {ev!r}")
    s3b_strs = {
        "theorem": "Shen arXiv:2611.39042v1 Theorem 3 (staggered 3D), lattice only",
        "gamma": "403", "rho": "1430", "qstar": "1/2860", "delta_lower": "1/11440",
        "decay_rate_m": "(log 2)/15 per unit of the distance Shen bounds by 15n",
        "prefactor": "P(p<->p') <= 8 C rho^2 2^{-n0}, n0 = ceil(d/15)",
    }
    for sk, ev in s3b_strs.items():
        if t3.get(sk) != ev:
            errs.append(f"{lbl}.{sk}: {t3.get(sk)!r} != {ev!r}")
    if not _is_finite_float(t3.get("rho_float")) or t3["rho_float"] != 1430.0:
        errs.append(f"{lbl}.rho_float mismatch: {t3.get('rho_float')!r}")
    if not _is_finite_float(t3.get("delta_lower_float")) or abs(t3["delta_lower_float"] - 1.0 / 11440.0) > 1e-16:
        errs.append(f"{lbl}.delta_lower_float mismatch")
    if not _is_finite_float(t3.get("delta_upper_float")) or abs(t3["delta_upper_float"] - float(F(1, 2860) / (4 * (1 - F(1, 2860))))) > 1e-16:
        errs.append(f"{lbl}.delta_upper_float mismatch")
    if not _is_finite_float(t3.get("C_float")) or not _is_rat_str(t3.get("C")) or abs(t3["C_float"] - float(F(t3["C"]))) > 1e-12:
        errs.append(f"{lbl}.C_float mismatch")
    if not isinstance(t3.get("h"), list) or len(t3["h"]) != 8 or not all(_is_rat_str(x) for x in t3["h"]):
        errs.append(f"{lbl}.h must be 8 rational strings")

    p1 = t3.get("part1")
    if _check_exact_keys(p1, {"shen_literal", "shen_literal_x>=2", "eDelta"}, f"{lbl}.part1", errs, check_unknown_keys):
        for pk, exp_c, exp_D in (("shen_literal", 3993, 2341893805218), ("shen_literal_x>=2", 167, 4096392098)):
            po = p1.get(pk)
            if _check_exact_keys(po, {"c", "D", "qstar", "delta_lower", "delta_upper", "delta_lower_float"}, f"{lbl}.part1.{pk}", errs, check_unknown_keys):
                if check_int_types and (not _is_nonneg_int(po.get("c")) or not _is_nonneg_int(po.get("D"))):
                    errs.append(f"{lbl}.part1.{pk}: c and D must be non-negative int")
                if po.get("c") != exp_c or po.get("D") != exp_D:
                    errs.append(f"{lbl}.part1.{pk}: c/D mismatch")
                if po.get("qstar") != f"1/{2 * exp_D}" or po.get("delta_lower") != f"1/{8 * exp_D}":
                    errs.append(f"{lbl}.part1.{pk}: qstar/delta_lower mismatch")
                if not _is_rat_str(po.get("delta_upper")) or not _is_finite_float(po.get("delta_lower_float")):
                    errs.append(f"{lbl}.part1.{pk}: delta_upper/delta_lower_float invalid")
        ed = p1.get("eDelta")
        if _check_exact_keys(ed, {"lam", "K", "rho", "rho_exact", "qstar", "delta_lower", "delta_lower_float"}, f"{lbl}.part1.eDelta", errs, check_unknown_keys):
            if ed.get("lam") != "161/50" or ed.get("rho_exact") != "88552318071456939/2500000000000":
                errs.append(f"{lbl}.part1.eDelta: lam/rho_exact mismatch")
            if not (_is_finite_float(ed.get("K")) and _is_finite_float(ed.get("rho")) and _is_finite_float(ed.get("delta_lower_float"))):
                errs.append(f"{lbl}.part1.eDelta: float fields invalid")

    t3_ns = t3.get("nshapes")
    exp_t3_ns = {"1": 4, "2": 480, "3": 82356}
    if _check_exact_keys(t3_ns, set(exp_t3_ns), f"{lbl}.nshapes", errs, check_unknown_keys):
        for k, ev in exp_t3_ns.items():
            got = t3_ns.get(k)
            if check_int_types and not _is_nonneg_int(got):
                errs.append(f"{lbl}.nshapes[{k!r}]: must be non-negative int")
            elif got != ev:
                errs.append(f"{lbl}.nshapes[{k!r}]: {got!r} != {ev!r}")

    t3_sh = t3.get("shapes")
    if _check_exact_keys(t3_sh, {"0", "1", "2", "3"}, f"{lbl}.shapes", errs, check_unknown_keys):
        totals = {"1": 0, "2": 0, "3": 0}
        for rep_k in ("0", "1", "2", "3"):
            rd = t3_sh.get(rep_k)
            if _check_exact_keys(rd, {"1", "2", "3"}, f"{lbl}.shapes.{rep_k}", errs, check_unknown_keys):
                for uk in ("1", "2", "3"):
                    ud = rd.get(uk)
                    if not isinstance(ud, dict):
                        errs.append(f"{lbl}.shapes.{rep_k}.{uk} must be dict")
                        continue
                    for ek, cnt in ud.items():
                        if not re.fullmatch(r"\d+,\d+,\d+", str(ek)):
                            errs.append(f"{lbl}.shapes.{rep_k}.{uk}: invalid extent key {ek!r}")
                        if check_int_types and not _is_pos_int(cnt):
                            errs.append(f"{lbl}.shapes.{rep_k}.{uk}[{ek!r}]: count must be int >= 1")
                        elif isinstance(cnt, int):
                            totals[uk] += cnt
        if totals != exp_t3_ns:
            errs.append(f"{lbl}.shapes sum {totals} != nshapes {exp_t3_ns}")

    root_keys = {f"m{i}" for i in range(4)} | {f"a{i}" for i in range(12)}
    t3_Y = t3.get("Y")
    if _check_exact_keys(t3_Y, root_keys, f"{lbl}.Y", errs, check_unknown_keys):
        for rk, rv in t3_Y.items():
            if not _is_rat_str(rv):
                errs.append(f"{lbl}.Y[{rk!r}] invalid rational string")
    t3_ser = t3.get("series")
    if _check_exact_keys(t3_ser, root_keys, f"{lbl}.series", errs, check_unknown_keys):
        for rk, lst in t3_ser.items():
            if not isinstance(lst, list) or len(lst) != 17:
                errs.append(f"{lbl}.series[{rk!r}] must have length 17")
            elif check_int_types and not all(_is_nonneg_int(x) for x in lst):
                errs.append(f"{lbl}.series[{rk!r}] contains non-int or negative value")

    # 5. Stage 3 & Stage 3B supersolution closed schemas
    for fn, exp in SUPER_PINNED_META.items():
        d = supers[fn]
        slbl = f"data/{fn}"
        _check_exact_keys(d, {"n", "depth", "gamma", "D", "a"}, slbl, errs, check_unknown_keys)
        for ik in ("n", "depth", "D"):
            v = d.get(ik)
            if check_int_types and not _is_nonneg_int(v):
                errs.append(f"{slbl}.{ik}: must be non-negative int")
            elif v != exp[ik]:
                errs.append(f"{slbl}.{ik}: {v!r} != {exp[ik]!r}")
        if d.get("gamma") != exp["gamma"]:
            errs.append(f"{slbl}.gamma: {d.get('gamma')!r} != {exp['gamma']!r}")
        amap = d.get("a")
        if not isinstance(amap, dict) or len(amap) != exp["entries"]:
            errs.append(f"{slbl}.a: expected dict of {exp['entries']} entries")
        elif check_int_types:
            bad_v = [k for k, v in amap.items() if not _is_pos_int(v)]
            if bad_v:
                errs.append(f"{slbl}.a: {len(bad_v)} non-positive or non-int entries (sample {bad_v[0]!r})")

    s3b_sup = supers["s3b_super_U3.json"]
    slbl = "data/s3b_super_U3.json"
    _check_exact_keys(s3b_sup, {"K", "gamma", "y"}, slbl, errs, check_unknown_keys)
    if check_int_types and not _is_nonneg_int(s3b_sup.get("K")):
        errs.append(f"{slbl}.K must be non-negative int")
    elif s3b_sup.get("K") != 64:
        errs.append(f"{slbl}.K={s3b_sup.get('K')!r} != 64")
    if s3b_sup.get("gamma") != "403":
        errs.append(f"{slbl}.gamma={s3b_sup.get('gamma')!r} != '403'")
    ymap = s3b_sup.get("y")
    if not isinstance(ymap, dict) or len(ymap) != 2992:
        errs.append(f"{slbl}.y: expected dict of 2992 entries")
    elif check_int_types:
        bad_v = [k for k, v in ymap.items() if not _is_pos_int(v)]
        if bad_v:
            errs.append(f"{slbl}.y: {len(bad_v)} non-positive or non-int entries (sample {bad_v[0]!r})")

    return errs


def check_timestamps(texts, *, enforce=True):
    """Parse every ISO-8601 UTC timestamp strictly and pin the FINDINGS-CLOSURE.md timestamp (B13-R7)."""
    if not enforce:
        return []
    errs = []
    closure_ts_found = []
    for name, txt in sorted(texts.items()):
        for m in ISO_TS_RE.finditer(txt):
            ts = m.group(0)
            try:
                fmt = "%Y-%m-%dT%H:%M:%S.%fZ" if "." in ts else "%Y-%m-%dT%H:%M:%SZ"
                datetime.datetime.strptime(ts, fmt)
            except ValueError:
                errs.append(f"{name}: invalid ISO-8601 UTC timestamp {ts!r}")
                continue
            if name == "FINDINGS-CLOSURE.md":
                closure_ts_found.append(ts)
    if closure_ts_found != [EXPECTED_CLOSURE_TS]:
        errs.append(
            f"FINDINGS-CLOSURE.md: expected singleton pinned timestamp [{EXPECTED_CLOSURE_TS!r}], "
            f"got {closure_ts_found!r}"
        )
    return errs


def check_citation_cff_strict(cff_text):
    """Reject duplicate top-level YAML keys in CITATION.cff and pin exact required metadata fields."""
    errs = []
    top_keys = {}
    for lineno, line in enumerate(cff_text.splitlines(), 1):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        if not line[0].isspace():
            m = re.match(r"^([A-Za-z0-9_-]+)\s*:(.*)$", line)
            if not m:
                errs.append(f"CITATION.cff:{lineno}: malformed top-level line {line!r}")
                continue
            k, val = m.group(1), m.group(2).strip()
            if k in top_keys:
                errs.append(f"CITATION.cff:{lineno}: duplicate top-level key {k!r}")
            top_keys[k] = val
    expected_top = {
        "cff-version", "message", "title", "abstract", "authors", "type",
        "version", "license", "url", "keywords", "references",
    }
    if set(top_keys.keys()) != expected_top:
        errs.append(
            f"CITATION.cff: top-level key mismatch (missing={sorted(expected_top - set(top_keys))}, "
            f"extra={sorted(set(top_keys) - expected_top)})"
        )
    pins = {
        "cff-version": "1.2.0",
        "type": "dataset",
        "version": f'"{BUNDLE_VERSION}"',
        "license": "CC-BY-4.0",
        "url": '"https://gocheckyourself.org/"',
    }
    for k, exp in pins.items():
        if top_keys.get(k) != exp:
            errs.append(f"CITATION.cff: {k}={top_keys.get(k)!r} != expected {exp!r}")
    for doi in (
        "arXiv:2611.39042",
        "10.1007/s00220-022-04609-1",
        "10.1007/s00220-019-03353-3",
        "10.1016/0003-4916(78)90039-8",
        "10.4153/CJM-1967-080-4",
    ):
        if doi not in cff_text:
            errs.append(f"CITATION.cff: missing reference identifier {doi!r}")
    return errs


def check_svg_semantic(svg_bytes):
    """Validate figures/fig1-bounds.svg is well-formed XML <svg> with expected dimensions and bound tokens."""
    errs = []
    try:
        root_el = ET.fromstring(svg_bytes)
    except ET.ParseError as exc:
        return [f"figures/fig1-bounds.svg: XML parse error: {exc}"]
    if not root_el.tag.endswith("svg"):
        errs.append(f"figures/fig1-bounds.svg: root tag {root_el.tag!r} is not svg")
    if root_el.attrib.get("width") != "980" or root_el.attrib.get("height") != "420":
        errs.append(f"figures/fig1-bounds.svg: unexpected dimensions {root_el.attrib.get('width')}x{root_el.attrib.get('height')}")
    svg_txt = svg_bytes.decode("utf-8", errors="replace")
    for tok in ("1/11440", "2.403e−3", "7.028e−4", "2.474e−4", "1.221e−4"):
        if tok not in svg_txt:
            errs.append(f"figures/fig1-bounds.svg: missing expected bound label {tok!r}")
    return errs


# ------------------------------------------------------------------------------------------- Stage 1 extra
E_HI = F(271828183, 10 ** 8)   # > e


def stage1_rate(lam, c, d, delta):
    x, best = 2, F(0)
    while True:
        term = F(c * (2 * x + 1) ** d) / lam ** x
        best = max(best, term)
        if F(2 * x + 3, 2 * x + 1) ** d / lam < 1:
            break
        x += 1
    return lam ** 2 * (E_HI * delta + best)


# ------------------------------------------------------------------------------------------- headlines
def shen_Dn(n):
    m = comb(n, 2)
    return 2 * (16 * m) ** 2 * (3 ** n * m) ** 2


HEAD = {   # file: (n, rho, threshold, role)
    "stage2_cert_n3_robust.json": (3, F(52), F(1, 416), "Theorem 1' headline"),
    "stage3_cert_n4.json": (4, F(3557, 20), F(5, 7114), "Theorem 2' headline"),
    "stage3_cert_n5.json": (5, F(50509, 100), F(25, 101018), "Theorem 2' headline"),
    "stage3_cert_n6.json": (6, F(25578, 25), F(25, 204624), "Theorem 2' headline"),
    "stage3_cert_n3.json": (3, F(5191, 100), F(25, 10382), "cross-check"),
    "stage2_cert_n4_robust.json": (4, F(9479, 50), F(25, 37916), "cross-check"),
}
T3 = (F(1430), F(1, 11440))


def cert_ok(fn, d):
    n, rho, b, _ = HEAD[fn]
    if d.get("robust") is not True:
        return "certificate is not the robust variant"
    if d["n"] != n:
        return "wrong dimension"
    if F(d["rho"]) != rho:
        return f"rho {d['rho']} != {rho}"
    q = 1 / (2 * F(d["rho"]))
    if F(d["qstar"]) != q or F(d["bstar_lower"]) != q / 4:
        return "q* or b* not derived from rho"
    if F(d["bstar_lower"]) != b:
        return f"b* {d['bstar_lower']} != {b}"
    if not F(d["gamma"]) < F(d["rho"]):
        return "gamma >= rho"
    return None


def t3_ok(d):
    rho, dl = T3
    if F(d["rho"]) != rho:
        return f"rho {d['rho']} != {rho}"
    q = 1 / (2 * rho)
    if F(d["qstar"]) != q or F(d["delta_lower"]) != q / 4 or q / 4 != dl:
        return "q* or delta not derived from rho"
    if not F(d["gamma"]) < rho:
        return "gamma >= rho"
    return None


def compute_staggered_c3(t3):
    """Recompute exact rational C_3 = C_{1,stag} + 216 * Hs * A_4 * A_3 from s3b_cert_U3.json."""
    subs = [tuple(J) for k in range(4) for J in itertools.combinations(range(3), k)]
    h = [F(x) for x in t3["h"]]
    hs = sum(h)
    rho = F(t3["rho"])
    ri = 1 / rho
    gam = F(t3["gamma"])
    L2 = t3["L2"]
    Ls = t3["Ls"]
    Y = {r: F(v) for r, v in t3["Y"].items()}
    ser = t3["series"]
    aro = [f"a{i}" for i in range(12)]

    def tb(r, u):
        v = Y[r] * gam ** u
        return min(v, F(ser[r][u])) if u <= Ls else v

    Ta = {u: max(tb(r, u) for r in aro) for u in range(1, L2 + 1)}
    Ya = max(Y[r] for r in aro)
    P6 = lambda u: (3 * u + 8) ** 6
    th = gam * ri * F(P6(L2 + 2), P6(L2 + 1))
    hs_cap = (3 * (L2 + 1) + 8) ** 3
    if not (th < 1 and hs <= hs_cap and hs * (3 * (L2 + 1) - 2) ** 3 <= P6(L2 + 1) and (L2 + 1) ** 4 <= P6(L2 + 1)):
        return None

    def tail_sum(wfun):
        s = F(0)
        for u in range(1, L2 + 1):
            s += Ta[u] * ri ** u * wfun(u)
        return s + Ya * (gam * ri) ** (L2 + 1) * P6(L2 + 1) / (1 - th)

    def fp(u):
        a = 3 * u - 2
        return [(fx, min(a, 5 * u - 2 - fx), a) for fx in range(a + 1)]

    def mono(J, f):
        r = 1
        for j in J:
            r *= f[j]
        return r

    PM = {J: {u: max(mono(J, f) for f in fp(u)) for u in range(1, L2 + 1)} for J in subs}
    C1 = tail_sum(lambda u: sum(h[b] * PM[J][u] for b, J in enumerate(subs)))
    A4 = tail_sum(lambda u: F(u) ** 4)
    A3 = tail_sum(lambda u: F(u) ** 3)
    return C1 + 27 * 8 * hs * A4 * A3


# ------------------------------------------------------------------------------------------- Stage 4 extra
def all_orientation_B_degree():
    """reading R0: max number of plaquettes Q != P of any orientation whose 1-enlarged box meets that of P (3D)."""
    ori = [(0, 1), (0, 2), (1, 2)]

    def pts(v, o):
        rng = [range(v[c] - 1, v[c] + (1 if c in o else 0) + 2) for c in range(3)]
        return {(a, b, c) for a in rng[0] for b in rng[1] for c in rng[2]}

    best = 0
    for o in ori:
        P = pts((0, 0, 0), o)
        cnt = 0
        for dx in range(-5, 6):
            for dy in range(-5, 6):
                for dz in range(-5, 6):
                    for o2 in ori:
                        if (dx, dy, dz) == (0, 0, 0) and o2 == o:
                            continue
                        if not P.isdisjoint(pts((dx, dy, dz), o2)):
                            cnt += 1
        best = max(best, cnt)
    return best


# ------------------------------------------------------------------------------------------- Stage 5 parity & exact (model, quantity) bindings
def derived_values(certs, t3):
    """exact fractions VF, decimal targets VX (name -> value), integers VI, all from data/ and cited formulas."""
    VF, VX, VI = {}, {}, {}

    def addf(name, x):
        VF[name] = F(x)
        VX[name] = float(F(x))

    for fn, (n, _, _, role) in HEAD.items():
        d = certs[fn]
        tag = f"{fn}"
        for k in ("rho", "qstar", "bstar_lower", "gamma"):
            addf(f"{tag}:{k}", d[k])
        q_ex = F(d["qstar"])
        VX[f"{tag}:log2_gain_pct"] = float(q_ex * 50)
        VX[f"{tag}:C"] = float(F(d["C"]))
        for u, c in d["nshapes"].items():
            VI[f"{tag}:nshapes{u}"] = c
        for s, c in enumerate(d["a_p"], 1):
            VI[f"{tag}:a_p{s}"] = c
        VI[f"{tag}:types"] = d["types"]
        shen = F(1, 8 * shen_Dn(n))
        VX[f"shen_q*/4 n={n}"] = float(shen)
        VX[f"ratio {fn}"] = float(F(d["bstar_lower"]) / shen)
    for n in (3, 4, 5, 6):
        VI[f"D_{n}"] = shen_Dn(n)
    for k in ("rho", "qstar", "delta_lower", "gamma"):
        addf(f"T3:{k}", t3[k])
    q_t3 = F(t3["qstar"])
    VX["T3:log2_gain_pct"] = float(q_t3 * 50)
    VX["T3:Hs"] = float(sum(F(x) for x in t3["h"]))
    VI["T3:Hs_cap"] = 251 ** 3
    VX["T3:C3"] = t3["C_float"]
    for k, p in t3["part1"].items():
        if "delta_lower" in p:
            addf(f"T3:{k}:delta", p["delta_lower"])
        if "D" in p:
            VI[f"T3:{k}:D"] = p["D"]
    e = t3["part1"]["eDelta"]
    addf("T3:eDelta:lam", e["lam"])
    VX["T3:eDelta:rho"] = float(F(e["rho_exact"]))
    for u, c in t3["nshapes"].items():
        VI[f"T3:nshapes{u}"] = c
    VI["T3:types"] = t3["types"]
    dall = all_orientation_B_degree()
    D0 = 2 * dall ** 2 * 3993 ** 2
    VI["T3:R0:D"] = D0
    addf("T3:R0:delta", F(1, 8 * D0))
    VX["T3:ratio vs literal"] = float(F(t3["delta_lower"]) / F(t3["part1"]["shen_literal"]["delta_lower"]))
    VX["m=(log 2)/2"] = math.log(2) / 2
    VX["m=(log 2)/15"] = math.log(2) / 15
    return VF, VX, VI


UNI = str.maketrans({"−": "-", " ": " "})
RX_FRAC = re.compile(r"(?<![\w./(])(\d+)/(\d+)(?![\w(/])")
RX_E = re.compile(r"(?<![\w.])(\d+(?:\.\d+)?)e([+-]?\d+)(?![\w.])")
RX_DEC = re.compile(r"(?<![\w.:/])(\d+)\.(\d+)(?![\w.]|e[+-]?\d)")
RX_INT = re.compile(r"(?<![\w.,/:\-])(\d{1,3}(?:,\d{3})+|\d{5,})(?![\w./]|,\d|e[+-]?\d)")
BANNED = re.compile(
    r"(?<!breadth-)(?<!lex-)\b("
    + "|".join(["solv" + "ed", "nov" + "el", "break" + "through", "univer" + "sal", "cl" + "ay", "fir" + "st"])
    + r")\b",
    re.I,
)
ASSIST = re.compile(
    r"\b("
    + "|".join(["A" + "I", "LL" + "M", "GP" + "T", "Ch" + "atG" + "PT", "Cla" + "ude", "Gem" + "ini", "language model", "A" + "I-assisted", "generated (by|with)"])
    + r")\b",
    re.I,
)
LOCAL_PATH_RE = re.compile(
    r"(?<![a-zA-Z])[A-Za-z]:[/\\]|" + "fi" + "le:///|" + "/ho" + "me/|" + "Sonny" + "JustCheckin"
)


def direction(text, start):
    pre = text[max(0, start - 4):start].replace(" ", "")
    if pre.endswith("≥") or pre.endswith(">="):
        return "ge"
    if pre.endswith("≤") or pre.endswith("<="):
        return "le"
    return "approx"


def _dec_matches_single(tok_str, target_val, mode="approx"):
    """Verify a specific decimal or scientific-notation token against a single bound target value."""
    s = tok_str.strip().translate(UNI)
    me = re.fullmatch(r"(\d+(?:\.\d+)?)e([+-]?\d+)", s)
    if me:
        mant, ex = me.group(1), int(me.group(2))
        da = len(mant.split(".")[1]) if "." in mant else 0
        tok_val = float(mant) * 10.0 ** ex
    else:
        md = re.fullmatch(r"(\d+)(?:\.(\d+))?", s)
        if not md:
            return False
        ex = 0
        da = len(md.group(2)) if md.group(2) else 0
        tok_val = float(s)
    ulp = 10.0 ** (ex - da)
    v = float(target_val)
    if v <= 0:
        return False
    if mode == "approx":
        return abs(tok_val - v) <= 0.5 * ulp * (1 + 1e-9)
    if mode == "ge":
        return tok_val <= v * (1 + 1e-12) and (v - tok_val) < ulp
    if mode == "le":
        return tok_val >= v * (1 - 1e-12) and (tok_val - v) < ulp
    return False


def dec_matches(tok_val, digits_after, exp, VX, mode):
    """tok_val shown with `digits_after` decimals in mantissa scale 10^exp."""
    ulp = 10.0 ** (exp - digits_after)
    for v in VX.values():
        if v <= 0:
            continue
        if mode == "approx" and abs(tok_val - v) <= 0.5 * ulp * (1 + 1e-9):
            return True
        if mode == "ge" and tok_val <= v * (1 + 1e-12) and v - tok_val < ulp:
            return True
        if mode == "le" and tok_val >= v * (1 - 1e-12) and tok_val - v < ulp:
            return True
    return False


def parity_text(name, text, VF, VX, VI):
    """Secondary pool parity check (defense in depth behind primary exact labeled bindings)."""
    t = text.translate(UNI)
    t = re.sub(r"arXiv:\d+\.\d+(v\d+)?", "arXiv:ID", t)
    t = re.sub(r"doi:\S+|10\.\d{4,}/\S+", "DOI", t)
    t = "\n".join(x for x in t.split("\n") if not re.search(r"\b[0-9a-f]{64}\b", x))
    bad = []
    fr = set(VF.values())
    for m in RX_FRAC.finditer(t):
        x = F(int(m.group(1)), int(m.group(2)))
        if x not in fr:
            bad.append(f"{name}: fraction {m.group(0)} not derived from the certificates")
    for m in RX_E.finditer(t):
        mant, ex = m.group(1), int(m.group(2))
        da = len(mant.split(".")[1]) if "." in mant else 0
        val = float(mant) * 10.0 ** ex
        if not dec_matches(val, da, ex, VX, direction(t, m.start())):
            bad.append(f"{name}: {direction(t, m.start())} {m.group(0)} does not match any derived value")
    for m in RX_DEC.finditer(t):
        ip, fp_ = m.group(1), m.group(2)
        if len(fp_) < 2 and int(ip) < 10:
            continue
        val = float(m.group(0))
        if not dec_matches(val, len(fp_), 0, VX, direction(t, m.start())):
            bad.append(f"{name}: {direction(t, m.start())} {m.group(0)} does not match any derived value")
    ints = set(VI.values())
    for m in RX_INT.finditer(t):
        v = int(m.group(1).replace(",", ""))
        if v not in ints and not dec_matches(float(v), 0, 0, VX, direction(t, m.start())):
            bad.append(f"{name}: integer {m.group(1)} does not match any derived value")
    return bad


def wording(texts):
    bad = []
    for name, t in texts.items():
        for m in BANNED.finditer(t):
            bad.append(f"{name}: banned word '{m.group(0)}'")
        for m in ASSIST.finditer(t):
            bad.append(f"{name}: assistance or model wording '{m.group(0)}'")
        for m in LOCAL_PATH_RE.finditer(t):
            bad.append(f"{name}: local path '{m.group(0)}'")
    cff = texts.get("CITATION.cff", "")
    names = re.findall(r"^\s*-\s*name:\s*\"([^\"]+)\"", cff, re.M)
    if names != ["Sonny"]:
        bad.append(f"CITATION.cff: authors {names} (expected only Sonny)")
    if not re.search(r"^\*\*Author:\*\*\s*Sonny\b", texts.get("MANUSCRIPT.md", ""), re.M):
        bad.append("MANUSCRIPT.md: anchored **Author:** Sonny line missing")
    if not re.search(r"^Author:\s*Sonny\b", texts.get("README.md", ""), re.M):
        bad.append("README.md: anchored Author: Sonny line missing")
    return bad


HEAD_BY_N = {3: F(1, 416), 4: F(5, 7114), 5: F(25, 101018), 6: F(25, 204624)}
RHO_BY_N = {3: F(52), 4: F(3557, 20), 5: F(50509, 100), 6: F(25578, 25)}
CROSS_BY_N = {3: F(25, 10382), 4: F(25, 37916)}
HEAD_CERT_FILE = {
    3: "stage2_cert_n3_robust.json",
    4: "stage3_cert_n4.json",
    5: "stage3_cert_n5.json",
    6: "stage3_cert_n6.json",
}


def row_label_parity(texts, certs=None, t3=None, supers=None, *, enforce_extended=True):
    """Exact labeled (model, quantity) bindings across MANUSCRIPT.md, README.md, and CITATION.cff (closes P90-R12-04)."""
    bad = []
    for name in ("README.md", "MANUSCRIPT.md", "CITATION.cff"):
        t = texts[name].translate(UNI)
        for m in re.finditer(r"b\*\((\d+)\)\s*(?:>=|≥)\s*(\d+/\d+)", t):
            n = int(m.group(1))
            val = F(m.group(2))
            ctx = t[max(0, m.start() - 60):m.end() + 40]
            if n not in HEAD_BY_N:
                bad.append(f"{name}: unexpected dimension b*({n})")
                continue
            if "cross-check" in ctx or "stronger" in ctx or "5191/100" in ctx or "9479/50" in ctx:
                if val != CROSS_BY_N.get(n):
                    bad.append(f"{name}: cross-check b*({n}) = {val} != {CROSS_BY_N.get(n)}")
            elif val != HEAD_BY_N[n]:
                bad.append(f"{name}: headline b*({n}) = {val} != {HEAD_BY_N[n]}")
        for m in re.finditer(r"(?:delta|δ)\s*(?:>=|≥)\s*(\d+/\d+)", t):
            val = F(m.group(1))
            if val != T3[1]:
                bad.append(f"{name}: Theorem 3' delta = {val} != {T3[1]}")

    man = texts["MANUSCRIPT.md"].translate(UNI)
    # Section 0 summary table (Theorems 1' and 2')
    s0_n_seen = set()
    for m in re.finditer(
        r"^\|\s*Theorem\s*([12])′\s*\(n\s*=\s*(\d+)\)\s*\|\s*b\*\s*≈\s*([0-9.e+-]+)\s*\|\s*\*\*b\*\((\d+)\)\s*≥\s*(\d+/\d+)\s*≈\s*([0-9.e+-]+)\*\*\s*\|\s*([0-9/]+)\s*\|\s*about\s+([0-9.e+-]+)(?:\s*\([^\n|]+\))?\s*\|",
        man,
        re.M,
    ):
        n1, n2 = int(m.group(2)), int(m.group(4))
        shen_dec, bval, b_dec, rval, rat_dec = m.group(3), F(m.group(5)), m.group(6), F(m.group(7)), m.group(8)
        s0_n_seen.add(n1)
        if n1 != n2 or n1 not in HEAD_BY_N or bval != HEAD_BY_N[n1] or rval != RHO_BY_N[n1]:
            bad.append(f"MANUSCRIPT.md §0 row mismatch for n={n1}: b*={bval}, rho={rval}")
        elif enforce_extended:
            shen_exact = F(1, 8 * shen_Dn(n1))
            if not _dec_matches_single(shen_dec, shen_exact, "approx"):
                bad.append(f"MANUSCRIPT.md §0 n={n1} Shen baseline {shen_dec} != {float(shen_exact):.4e}")
            if not _dec_matches_single(b_dec, bval, "approx"):
                bad.append(f"MANUSCRIPT.md §0 n={n1} b* decimal {b_dec} != {float(bval):.4e}")
            if not _dec_matches_single(rat_dec, bval / shen_exact, "approx"):
                bad.append(f"MANUSCRIPT.md §0 n={n1} ratio {rat_dec} != {float(bval / shen_exact):.4e}")

    if not enforce_extended:
        # Legacy basic §6 check only (used by R2 kill-test disabled branch)
        for m in re.finditer(r"^\|\s*([456])\s*\|\s*([0-9/]+)\s*\|\s*([0-9/]+)\s*\|[^|\n]*\|\s*(\d+/\d+)\s*≈", man, re.M):
            n = int(m.group(1))
            rval, bval = F(m.group(2)), F(m.group(4))
            if rval != RHO_BY_N[n] or bval != HEAD_BY_N[n]:
                bad.append(f"MANUSCRIPT.md §6 table mismatch for n={n}: rho={rval}, b*={bval}")
        return bad

    if s0_n_seen != {3, 4, 5, 6}:
        bad.append(f"MANUSCRIPT.md §0 expected n={{3,4,5,6}} rows, matched {sorted(s0_n_seen)}")

    # Section 0 Theorem 3' row
    m_t3 = re.search(
        r"^\|\s*Theorem\s*3′\s*\(staggered 3D\)\s*\|\s*δ not given; literal reading ≈ ([0-9.e+-]+)\s*\|\s*\*\*δ ≥ (\d+/\d+) ≈ ([0-9.e+-]+)\*\*\s*\|\s*([0-9/]+)\s*\|\s*about ([0-9.e+-]+) \(vs literal(?: reconstructed baseline)?\)\s*\|",
        man,
        re.M,
    )
    if not m_t3:
        bad.append("MANUSCRIPT.md §0 Theorem 3' row missing or malformed")
    elif t3 is not None:
        lit_d = F(t3["part1"]["shen_literal"]["delta_lower"])
        t3_d = F(t3["delta_lower"])
        if not _dec_matches_single(m_t3.group(1), lit_d, "approx"):
            bad.append(f"MANUSCRIPT.md §0 T3 literal {m_t3.group(1)} mismatch")
        if F(m_t3.group(2)) != t3_d or not _dec_matches_single(m_t3.group(3), t3_d, "approx"):
            bad.append("MANUSCRIPT.md §0 T3 delta mismatch")
        if F(m_t3.group(4)) != F(t3["rho"]):
            bad.append("MANUSCRIPT.md §0 T3 rho mismatch")
        if not _dec_matches_single(m_t3.group(5), t3_d / lit_d, "approx"):
            bad.append(f"MANUSCRIPT.md §0 T3 ratio {m_t3.group(5)} mismatch")

    if certs is None or t3 is None or supers is None:
        return bad

    # Section 6 Theorem 2' table (exact model binding for rho, gamma, C_init, b*, dec, U, depth)
    s6_n_seen = set()
    for m in re.finditer(
        r"^\|\s*([456])\s*\|\s*([0-9/]+)\s*\|\s*([0-9/]+)\s*\|\s*≈\s*([0-9.e+-]+)\s*\|\s*(\d+/\d+)\s*≈\s*([0-9.e+-]+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|",
        man,
        re.M,
    ):
        n = int(m.group(1))
        s6_n_seen.add(n)
        c = certs[f"stage3_cert_n{n}.json"]
        if F(m.group(2)) != F(c["rho"]):
            bad.append(f"MANUSCRIPT.md §6 n={n} rho {m.group(2)} != {c['rho']}")
        if F(m.group(3)) != F(c["gamma"]):
            bad.append(f"MANUSCRIPT.md §6 n={n} gamma {m.group(3)} != {c['gamma']}")
        if not _dec_matches_single(m.group(4), F(c["C"]), "approx"):
            bad.append(f"MANUSCRIPT.md §6 n={n} C_init {m.group(4)} != {float(F(c['C'])):.5e}")
        if F(m.group(5)) != F(c["bstar_lower"]):
            bad.append(f"MANUSCRIPT.md §6 n={n} b* {m.group(5)} != {c['bstar_lower']}")
        if not _dec_matches_single(m.group(6), F(c["bstar_lower"]), "approx"):
            bad.append(f"MANUSCRIPT.md §6 n={n} b* decimal {m.group(6)} mismatch")
        if int(m.group(7)) != c["U"] or int(m.group(8)) != c["depth"]:
            bad.append(f"MANUSCRIPT.md §6 n={n} U/depth ({m.group(7)},{m.group(8)}) != ({c['U']},{c['depth']})")
    if s6_n_seen != {4, 5, 6}:
        bad.append(f"MANUSCRIPT.md §6 expected n={{4,5,6}} rows, matched {sorted(s6_n_seen)}")

    # Section 6 Theorem 1' prose binding (rho, C_init, b*, and n=3 cross-check)
    m_t1 = re.search(
        r"\*\*Theorem 1′ \(n = 3\)\.\*\* With ρ = ([0-9/]+) and C_init ≈ ([0-9.e+-]+).*?t ≤ (\d+/\d+) ≈ ([0-9.e+-]+)",
        man,
        re.S,
    )
    if not m_t1:
        bad.append("MANUSCRIPT.md §6 Theorem 1' prose missing")
    else:
        c3 = certs["stage2_cert_n3_robust.json"]
        if F(m_t1.group(1)) != F(c3["rho"]) or not _dec_matches_single(m_t1.group(2), F(c3["C"]), "approx"):
            bad.append("MANUSCRIPT.md §6 Theorem 1' rho or C_init mismatch")
        if F(m_t1.group(3)) != F(c3["bstar_lower"]) or not _dec_matches_single(m_t1.group(4), F(c3["bstar_lower"]), "approx"):
            bad.append("MANUSCRIPT.md §6 Theorem 1' b* mismatch")

    # Section 6 quadratic log-bound percentages bound per model
    m_quad = re.search(
        r"`([0-9.]+)%` for Theorem 1′ `n = 3`, `([0-9.]+)%` for the `n = 3` cross-check, "
        r"`([0-9.]+)%` / `([0-9.]+)%` for `n = 4`, `([0-9.]+)%` for `n = 5`, "
        r"`([0-9.]+)%` for `n = 6`, and `([0-9.]+)%` for Theorem 3′",
        man,
    )
    if not m_quad:
        bad.append("MANUSCRIPT.md §6 quadratic log-bound remark missing")
    else:
        quad_targets = [
            ("n=3 headline", float(F(certs["stage2_cert_n3_robust.json"]["qstar"]) * 50)),
            ("n=3 cross-check", float(F(certs["stage3_cert_n3.json"]["qstar"]) * 50)),
            ("n=4 headline", float(F(certs["stage3_cert_n4.json"]["qstar"]) * 50)),
            ("n=4 cross-check", float(F(certs["stage2_cert_n4_robust.json"]["qstar"]) * 50)),
            ("n=5 headline", float(F(certs["stage3_cert_n5.json"]["qstar"]) * 50)),
            ("n=6 headline", float(F(certs["stage3_cert_n6.json"]["qstar"]) * 50)),
            ("T3 headline", float(F(t3["qstar"]) * 50)),
        ]
        for idx, (mlbl, target) in enumerate(quad_targets, 1):
            if not _dec_matches_single(m_quad.group(idx), target, "approx"):
                bad.append(f"MANUSCRIPT.md §6 quadratic gain {mlbl}: {m_quad.group(idx)}% != {target:.3f}%")

    # Section 7.1 readings table (all 5 rows bound to exact reading values)
    dall = all_orientation_B_degree()
    D0 = 2 * dall ** 2 * 3993 ** 2
    s71_checks = [
        (r"^\|\s*R0 \+ \(b\)–\(g\), c = 3993\s*\|\s*D = ([0-9,]+)\s*\|\s*≈ ([0-9.e+-]+)\s*\|", D0, F(1, 8 * D0), None),
        (
            r"^\|\s*R1 \+ \(b\)–\(g\), c = 3993 \(Shen-literal\)\s*\|\s*D = ([0-9,]+)\s*\|\s*(\d+/\d+) ≈ ([0-9.e+-]+)\s*\|",
            t3["part1"]["shen_literal"]["D"],
            F(t3["part1"]["shen_literal"]["delta_lower"]),
            F(t3["part1"]["shen_literal"]["delta_lower"]),
        ),
        (
            r"^\|\s*R1, and x ≥ 2 always \(c = 167\)\s*\|\s*D = ([0-9,]+)\s*\|\s*(\d+/\d+) ≈ ([0-9.e+-]+)\s*\|",
            t3["part1"]["shen_literal_x>=2"]["D"],
            F(t3["part1"]["shen_literal_x>=2"]["delta_lower"]),
            F(t3["part1"]["shen_literal_x>=2"]["delta_lower"]),
        ),
    ]
    for pat, exp_D, exp_delta, exp_frac in s71_checks:
        mm = re.search(pat, man, re.M)
        if not mm:
            bad.append(f"MANUSCRIPT.md §7.1 reading row missing for D={exp_D}")
            continue
        if int(mm.group(1).replace(",", "")) != exp_D:
            bad.append(f"MANUSCRIPT.md §7.1 D={mm.group(1)} != {exp_D}")
        if exp_frac is not None:
            if F(mm.group(2)) != exp_frac or not _dec_matches_single(mm.group(3), exp_delta, "approx"):
                bad.append(f"MANUSCRIPT.md §7.1 delta mismatch for D={exp_D}")
        else:
            if not _dec_matches_single(mm.group(2), exp_delta, "approx"):
                bad.append(f"MANUSCRIPT.md §7.1 R0 delta {mm.group(2)} mismatch")

    m_ed = re.search(
        r"^\|\s*R1 with \(eΔ_B\)\^\{l-1\} per component and λ = ([0-9/]+)\s*\|\s*ρ ≈ ([0-9.]+)\s*\|\s*≈ ([0-9.e+-]+)\s*\|",
        man,
        re.M,
    )
    if not m_ed:
        bad.append("MANUSCRIPT.md §7.1 eDelta reading row missing")
    else:
        ed = t3["part1"]["eDelta"]
        if F(m_ed.group(1)) != F(ed["lam"]) or not _dec_matches_single(m_ed.group(2), F(ed["rho_exact"]), "approx") or not _dec_matches_single(m_ed.group(3), F(ed["delta_lower"]), "approx"):
            bad.append("MANUSCRIPT.md §7.1 eDelta reading values mismatch")

    m_tb = re.search(
        r"^\|\s*this bundle \(Sections 7\.2–7\.5\)\s*\|\s*ρ = ([0-9/]+)\s*\|\s*\*\*(\d+/\d+) ≈ ([0-9.e+-]+)\*\*\s*\|",
        man,
        re.M,
    )
    if not m_tb:
        bad.append("MANUSCRIPT.md §7.1 this bundle row missing")
    elif F(m_tb.group(1)) != F(t3["rho"]) or F(m_tb.group(2)) != F(t3["delta_lower"]) or not _dec_matches_single(m_tb.group(3), F(t3["delta_lower"]), "approx"):
        bad.append("MANUSCRIPT.md §7.1 this bundle values mismatch")

    # Section 8 Data table (5 model columns x 7 rows)
    s8_match = re.search(r"## 8\. Data[^\n]*\n\n(.*?)\n\nCross-check certificates:", man, re.S)
    if not s8_match:
        bad.append("MANUSCRIPT.md §8 Data table missing")
    else:
        s8_rows = {}
        for ln in s8_match.group(1).splitlines():
            if ln.startswith("|") and not ln.startswith("|---"):
                cells = [c.strip() for c in ln.strip("|").split("|")]
                if len(cells) == 6:
                    s8_rows[cells[0]] = cells[1:]
        col_models = [
            ("n=3", certs["stage2_cert_n3_robust.json"], "bstar_lower", 3),
            ("n=4", certs["stage3_cert_n4.json"], "bstar_lower", 4),
            ("n=5", certs["stage3_cert_n5.json"], "bstar_lower", 5),
            ("n=6", certs["stage3_cert_n6.json"], "bstar_lower", 6),
            ("T3", t3, "delta_lower", None),
        ]
        for row_key, field in (
            ("headline ρ", "rho"),
            ("q* = 1/(2ρ)", "qstar"),
            ("threshold ≥ q*/4", None),
            ("γ", "gamma"),
        ):
            vals = s8_rows.get(row_key)
            if not vals:
                bad.append(f"MANUSCRIPT.md §8 missing row {row_key!r}")
                continue
            for (mlbl, obj, tfld, _), cell in zip(col_models, vals):
                exp_f = F(obj[tfld if field is None else field])
                if F(cell) != exp_f:
                    bad.append(f"MANUSCRIPT.md §8 {row_key} [{mlbl}]: {cell} != {exp_f}")
        sh_vals = s8_rows.get("shapes, u = 1, 2, … (exact)")
        if not sh_vals:
            bad.append("MANUSCRIPT.md §8 missing shapes row")
        else:
            for (mlbl, obj, _, _), cell in zip(col_models, sh_vals):
                got_list = [int(x.strip()) for x in cell.split(",")]
                exp_list = [obj["nshapes"][str(u)] for u in range(1, obj["U"] + 1)]
                if got_list != exp_list:
                    bad.append(f"MANUSCRIPT.md §8 shapes [{mlbl}]: {got_list} != {exp_list}")
        ap_vals = s8_rows.get("a_p(s), s = 1, 2, …")
        if not ap_vals:
            bad.append("MANUSCRIPT.md §8 missing a_p row")
        else:
            for (mlbl, obj, _, n_dim), cell in zip(col_models, ap_vals):
                if n_dim is None:
                    if cell != "":
                        bad.append(f"MANUSCRIPT.md §8 a_p [T3] expected empty, got {cell!r}")
                else:
                    got_list = [int(x.strip()) for x in cell.split(",")]
                    if got_list != obj["a_p"]:
                        bad.append(f"MANUSCRIPT.md §8 a_p [{mlbl}]: {got_list} != {obj['a_p']}")
        dn_vals = s8_rows.get("Shen D_n")
        if not dn_vals:
            bad.append("MANUSCRIPT.md §8 missing Shen D_n row")
        else:
            for (mlbl, _, _, n_dim), cell in zip(col_models, dn_vals):
                if n_dim is None:
                    if cell != "not given":
                        bad.append(f"MANUSCRIPT.md §8 Shen D_n [T3] expected 'not given', got {cell!r}")
                else:
                    m_dn = re.match(r"^([0-9,]+)\s*\(", cell)
                    if not m_dn or int(m_dn.group(1).replace(",", "")) != shen_Dn(n_dim):
                        bad.append(f"MANUSCRIPT.md §8 Shen D_n [{mlbl}]: {cell!r} != {shen_Dn(n_dim)}")

    # Section 8 Supersolution Vector Inventory (all 5 bullets bound to loaded supersolution JSONs)
    for n in (3, 4, 5, 6):
        fn = f"stage3_super_n{n}.json"
        sup = supers[fn]
        m_sup = re.search(
            rf"^- `data/{re.escape(fn)}`: `n = (\d+)`, depth `(\d+)`, `γ = ([0-9/]+)`, `D = 2\^(\d+)`, `([0-9,]+)` entries\.$",
            man,
            re.M,
        )
        if not m_sup:
            bad.append(f"MANUSCRIPT.md §8 supersolution inventory line missing for {fn}")
        else:
            if (
                int(m_sup.group(1)) != sup["n"]
                or int(m_sup.group(2)) != sup["depth"]
                or F(m_sup.group(3)) != F(sup["gamma"])
                or (2 ** int(m_sup.group(4))) != sup["D"]
                or int(m_sup.group(5).replace(",", "")) != len(sup["a"])
            ):
                bad.append(f"MANUSCRIPT.md §8 supersolution inventory mismatch for {fn}")
    m_s3b = re.search(
        r"^- `data/s3b_super_U3\.json`: Theorem 3′ \(`K = (\d+)`\), `γ = ([0-9/]+)`, `([0-9,]+)` entries \(`len\(y\)`\)\.$",
        man,
        re.M,
    )
    if not m_s3b:
        bad.append("MANUSCRIPT.md §8 supersolution inventory line missing for s3b_super_U3.json")
    else:
        s3s = supers["s3b_super_U3.json"]
        if (
            int(m_s3b.group(1)) != s3s["K"]
            or F(m_s3b.group(2)) != F(s3s["gamma"])
            or int(m_s3b.group(3).replace(",", "")) != len(s3s["y"])
        ):
            bad.append("MANUSCRIPT.md §8 supersolution inventory mismatch for s3b_super_U3.json")

    # README.md & CITATION.cff per-claim headline bindings
    for doc_name in ("README.md", "CITATION.cff"):
        dt = texts[doc_name].translate(UNI)
        m_t3h = re.search(
            r"\[CLAIM:P90-THM3-STAGGERED\][^\n]*rho = ([0-9/]+), Dl = (\d+), Delta_B = (\d+), C_3 ~ ([0-9.]+)\): delta >= (\d+/\d+)",
            dt,
        )
        if not m_t3h:
            bad.append(f"{doc_name}: P90-THM3-STAGGERED headline parameters missing")
        else:
            if (
                F(m_t3h.group(1)) != F(t3["rho"])
                or int(m_t3h.group(2)) != t3["Dl"]
                or int(m_t3h.group(3)) != t3["Delta_B"]
                or not _dec_matches_single(m_t3h.group(4), F(t3["C"]), "approx")
                or F(m_t3h.group(5)) != F(t3["delta_lower"])
            ):
                bad.append(f"{doc_name}: P90-THM3-STAGGERED headline parameter mismatch")

    return bad


def headline_text(texts):
    bad = []
    for name in ("README.md", "CITATION.cff", "MANUSCRIPT.md"):
        t = texts[name]
        if SLUG not in t:
            bad.append(f"{name} lacks slug {SLUG}")
        if "2611.39042" not in t:
            bad.append(f"{name} lacks arXiv:2611.39042")
    return bad


def cff_scan(cff, gc_mod):
    parts = [x.group(0) for x in re.finditer(r"^title:.*$", cff, re.M)]
    for _, _, reg in gc_mod._extract_cff_abstract_regions(cff):
        parts.append(reg)
    return "\n".join(parts)


def parity_all(texts, VF, VX, VI, gc_mod):
    bad = []
    man = texts["MANUSCRIPT.md"].split("## 11. References")[0]
    bad += parity_text("MANUSCRIPT.md", man, VF, VX, VI)
    bad += parity_text("README.md", texts["README.md"], VF, VX, VI)
    bad += parity_text("CITATION.cff", cff_scan(texts["CITATION.cff"], gc_mod), VF, VX, VI)
    return bad


# ------------------------------------------------------------------------------------------- CLI parsing (reject unknown/trust-hole flags)
def parse_cli_args(args):
    quick = False
    extra = []
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--quick":
            quick = True
            i += 1
        elif a == "--parity-extra":
            i += 1
            if i >= len(args):
                return None, None, "--parity-extra requires at least one file path"
            while i < len(args) and not args[i].startswith("--"):
                extra.append(args[i])
                i += 1
        else:
            return None, None, f"forbidden or unknown CLI option: {a!r}"
    return quick, extra, ""


# ------------------------------------------------------------------------------------------- main
@contextlib.contextmanager
def argv(a):
    old = sys.argv[:]
    sys.argv = a
    try:
        yield
    finally:
        sys.argv = old


def _interpreter_line():
    f = sys.flags
    fl = []
    if f.isolated:
        fl.append("I")
    if f.no_site:
        fl.append("S")
    if f.dont_write_bytecode:
        fl.append("B")
    if f.optimize:
        fl.append("O")
    return f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={','.join(fl)}"


def _clean_child_env():
    return {
        k: v
        for k, v in os.environ.items()
        if (not k.startswith("PYTHON")) and k != "GCY_TRUSTED_START"
    }


def main(args, interpreter_line=None):
    RESULTS.clear()
    interp_line = interpreter_line or _interpreter_line()
    quick, extra, cli_err = parse_cli_args(args)
    if cli_err:
        print(f"  FAIL CLI option guard  {cli_err}", flush=True)
        print("VERIFY_BUNDLE: FAIL -> ['CLI option guard']")
        return 1

    print(f"{SLUG}: offline verifier, version {BUNDLE_VERSION} (pure stdlib, endpoint tree snapshot invariance)")
    snap0 = snapshot(ROOT)

    # ---------------- Stage 0: FAIL CLOSED BEFORE IMPORTING ANY SIBLING BUNDLE MODULE (P90-R12-02, P90-R12-03)
    print("Stage 0 Integrity & recursive AST audit (fail-closed pre-import)")
    ok_int, msg_int = integrity(ROOT)
    check("Stage 0 SHA256SUMS.txt & exact inventory", ok_int, msg_int)
    py_sources = collect_all_py_sources(ROOT)
    ast_errs_pre = ast_zero_assert_stdlib(py_sources)
    check(
        "Stage 0 recursive AST zero-assert across all **/*.py",
        not ast_errs_pre,
        "; ".join(ast_errs_pre) or f"{len(py_sources)} files, 0 asserts",
    )
    if (not ok_int) or ast_errs_pre:
        print("VERIFY_BUNDLE: FAIL CLOSED at Stage 0 before importing bundle modules", flush=True)
        return 1

    # Authenticated sibling bundle modules loaded into sys.modules by root verify.py (B13-R11: no sys.path mutation)
    import gcy_claims as gc
    import gcy_receipts as gr

    inv_errs = gr.check_exact_file_inventory(
        [k for k in snap0 if not k.startswith("dir:")],
        EXPECTED_SEALED_FILES,
        excluded=("SHA256SUMS.txt",),
        reject_pycache=True,
        label="Stage 0",
    )
    check("Stage 0 gcy_receipts.check_exact_file_inventory", not inv_errs, "; ".join(inv_errs) or f"{len(EXPECTED_SEALED_FILES)} exact files")
    ast_errs_gc = gc.check_ast_zero_assert(py_sources)
    check("Stage 0 gcy_claims.check_ast_zero_assert (recursive)", not ast_errs_gc, "; ".join(ast_errs_gc) or f"{len(py_sources)} files, 0 asserts")
    if inv_errs or ast_errs_gc:
        print("VERIFY_BUNDLE: FAIL CLOSED at Stage 0", flush=True)
        return 1

    # ---------------- Stage 0b: Strict JSON loading, closed schemas, CITATION.cff, timestamps (B13-R7)
    print("Stage 0b Closed JSON schemas, scope metadata, CITATION.cff, and UTC timestamps")
    try:
        manifest = gr.load_strict_json(Path(ROOT) / "claims.json", label="claims.json")
        certs = {fn: gr.load_strict_json(Path(DATA) / fn, label=f"data/{fn}") for fn in HEAD}
        t3 = gr.load_strict_json(Path(DATA) / "s3b_cert_U3.json", label="data/s3b_cert_U3.json")
        supers = {
            fn: gr.load_strict_json(Path(DATA) / fn, label=f"data/{fn}")
            for fn in list(SUPER_PINNED_META.keys()) + ["s3b_super_U3.json"]
        }
    except Exception as exc:
        check("Stage 0b strict JSON loading (all 13 JSON files)", False, str(exc))
        print("VERIFY_BUNDLE: FAIL CLOSED at Stage 0b", flush=True)
        return 1
    check("Stage 0b strict JSON loading (all 13 JSON files)", True, "0 duplicate keys, 0 NaN/Infinity")

    schema_errs = validate_closed_json_schemas(manifest, certs, t3, supers)
    check(
        "Stage 0b closed JSON schemas, strict int>=0 types & scope pins",
        not schema_errs,
        "; ".join(schema_errs[:6]) or "13/13 JSON files closed-schema valid",
    )

    texts = {
        f: readt(f)
        for f in (
            "MANUSCRIPT.md",
            "README.md",
            "CITATION.cff",
            "REVIEW-ALLOWLIST.md",
            "FINDINGS-CLOSURE.md",
            "claims.json",
            "figures/fig1-bounds.svg",
        )
    }
    cff_errs = check_citation_cff_strict(texts["CITATION.cff"])
    check("Stage 0b CITATION.cff strict keys & metadata pins", not cff_errs, "; ".join(cff_errs[:6]))
    ts_errs = check_timestamps(texts)
    check("Stage 0b strict ISO-8601 UTC timestamp validation & pin", not ts_errs, "; ".join(ts_errs[:6]) or EXPECTED_CLOSURE_TS)

    # ---------------- Stage 1..4 (full mathematical replay; skipped under optional --quick structural gate)
    if quick:
        print("Stages 1-4 SKIPPED (--quick structural/semantic/control gate)")
    else:
        print("Stage 1 checks (scripts/verify_ym_aniso.py)")
        import verify_ym_aniso as V1
        V1.FAILS.clear()
        check("Stage 1 verifier exit 0 (all checks pass, planted faults caught)", V1.main([]) == 0)
        r3 = stage1_rate(F(53, 25), 3, 3, 25)
        r4 = stage1_rate(F(94, 25), 6, 4, 50)
        check("Stage 1 intermediate rate 3D in [792.03, 792.04]", F(79203, 100) <= r3 <= F(79204, 100), f"rho <= {float(r3):.4f}")
        check("Stage 1 intermediate rate 4D in [5752.88, 5752.89]", F(575288, 100) <= r4 <= F(575289, 100), f"rho <= {float(r4):.4f}")

        print("Stage 2 Stage 2 certificates (scripts/verify_ym_aniso_stage2.py; C-tail ratio fix of the review)")
        import verify_ym_aniso_stage2 as V2
        for fn in ("stage2_cert_n3_robust.json", "stage2_cert_n4_robust.json"):
            n = certs[fn]["n"]
            before = len(V2.FAILS)
            V2.run_n(n, [certs[fn]])
            check(
                f"Stage 2 n={n} ({HEAD[fn][3]}): all checks pass and all planted faults caught",
                len(V2.FAILS) == before,
                "" if len(V2.FAILS) == before else str(V2.FAILS[before:]),
            )
        print("Stage 3 general-n certificates (scripts/verify_ym_aniso_stage3.py; C-tail ratio fix of the review)")
        import verify_ym_aniso_stage3 as V3
        V3.CERT_DIR = DATA
        for n in (3, 4, 5, 6):
            before = len(V3.FAILS)
            r = V3.run_n(n)
            check(
                f"Stage 3 n={n}: all checks pass and all planted faults caught",
                r is not None and len(V3.FAILS) == before,
                "" if len(V3.FAILS) == before else str(V3.FAILS[before:]),
            )
        print("Stage 4 Theorem 3' (scripts/verify_s3b.py)")
        import verify_s3b as V4
        V4.FAILS.clear()
        with argv(["verify_s3b.py", os.path.join(DATA, "s3b_cert_U3.json"), os.path.join(DATA, "s3b_super_U3.json")]):
            rc = V4.main()
        check("Stage 4 Theorem 3' verifier exit 0 (all checks pass, all planted faults caught)", rc == 0)

    print("Stage 4b reading R0 of Section 7.1 (all orientations)")
    dall = all_orientation_B_degree()
    D0 = 2 * dall ** 2 * 3993 ** 2
    check(
        "Stage 4b all-orientation B-degree = 748; D = 2*748^2*3993^2; delta >= 1/(8D)",
        dall == 748 and D0 == 17841518383392,
        f"Delta = {dall}, D = {D0}, delta >= {1 / (8 * D0):.4e}",
    )
    lit = t3["part1"]["shen_literal"]
    check(
        "Stage 4b Shen-literal reading: D = 2*271^2*3993^2, delta >= 1/(8D)",
        lit["D"] == 2 * 271 ** 2 * 3993 ** 2 and F(lit["delta_lower"]) == F(1, 8 * lit["D"]) and t3["Delta_B"] == 271,
    )
    c3_exact = compute_staggered_c3(t3)
    check(
        "Stage 4b Theorem 3' exact staggered initial constant C_3 matches s3b_cert_U3.json",
        c3_exact is not None and c3_exact == F(t3["C"]) and abs(float(c3_exact) - t3["C_float"]) < 1e-12,
        f"C_3 ~ {float(c3_exact):.6f}" if c3_exact else "failed",
    )

    print("Stage 5 canonical claims, exact (model, quantity) bindings, numeric parity and wording")
    for fn in HEAD:
        e = cert_ok(fn, certs[fn])
        check(f"Stage 5 {fn} ({HEAD[fn][3]}): b* >= {certs[fn]['bstar_lower']} from rho = {certs[fn]['rho']}", e is None, e or "")
    e = t3_ok(t3)
    check(f"Stage 5 s3b_cert_U3.json (Theorem 3' headline): delta >= {t3['delta_lower']} from rho = {t3['rho']}", e is None, e or "")
    check(
        "Stage 5 Shen's D_n formula reproduces D_3 = 2*48^2*81^2 = 30233088 and his quoted b*(4) ~ 2.87e-11",
        shen_Dn(3) == 2 * 48 ** 2 * 81 ** 2 == 30233088 and round(1 / (8 * shen_Dn(4)), 13) == 2.87e-11,
    )
    data_by_file = {f"data/{fn}": certs[fn] for fn in HEAD}
    data_by_file["data/s3b_cert_U3.json"] = t3
    cert_receipts = {"certificates": list(HEAD.keys()) + ["s3b_cert_U3.json"]}
    crep = gc.verify_claims(
        manifest,
        texts,
        data_by_file=data_by_file,
        actual_receipts=cert_receipts,
        bundle_root=Path(ROOT),
    )
    check(
        "Stage 5 gcy_claims canonical manifest & directional bounds",
        crep.ok,
        f"{crep.checked_claims} claims, {crep.checked_bounds} bounds, {crep.checked_receipts} receipts" if crep.ok else "; ".join(crep.errors[:5]),
    )
    rb = row_label_parity(texts, certs=certs, t3=t3, supers=supers, enforce_extended=True)
    check("Stage 5 exact labeled (model, quantity) bindings across MANUSCRIPT/README/CITATION", not rb, "; ".join(rb[:6]))
    VF, VX, VI = derived_values(certs, t3)
    hb = headline_text(texts)
    check("Stage 5 slug and arXiv id present in MANUSCRIPT/README/CITATION", not hb, "; ".join(hb))
    pb = parity_all(texts, VF, VX, VI, gc)
    check(
        "Stage 5 secondary numeric pool parity (MANUSCRIPT before refs, README, CITATION abstract)",
        not pb,
        "; ".join(pb[:8]) + (f" (+{len(pb) - 8} more)" if len(pb) > 8 else ""),
    )
    hyg_texts = dict(texts)
    hyg_texts.update({k: v for k, v in py_sources.items() if k not in ("scripts/gcy_claims.py", "scripts/gcy_receipts.py")})
    hyg_errs = gc.check_hygiene(hyg_texts)
    wb = wording(texts)
    check("Stage 5 hygiene (gcy_claims) and author Sonny anchored", not hyg_errs and not wb, "; ".join((hyg_errs + wb)[:8]))
    for p in extra:
        with open(p, encoding="utf-8") as fh:
            tx = fh.read()
        bx = parity_text(os.path.basename(p), tx, VF, VX, VI)
        wx = [b for b in wording({os.path.basename(p): tx}) if "CITATION" not in b and "author Sonny" not in b]
        check(
            f"Stage 5 extra file {os.path.basename(p)}: numbers match the data, wording clean",
            not bx and not wx,
            "; ".join((bx + wx)[:8]),
        )

    print("Stage 6 figure")
    import make_figure as MF
    svg = MF.build_svg().encode("utf-8")
    fig = readb("figures/fig1-bounds.svg")
    svg_errs = check_svg_semantic(fig)
    check("Stage 6 figures/fig1-bounds.svg XML semantic validation", not svg_errs, "; ".join(svg_errs[:5]))
    check("Stage 6 figures/fig1-bounds.svg == make_figure.build_svg() byte for byte", svg == fig)

    print("Stage 7 planted bundle-level faults & R2 non-vacuity kill tests (each must be caught)")
    caught = []
    raw = bytearray(readb("data/stage3_cert_n4.json"))
    i = raw.index(b'"rho": "3557/20"')
    raw[i + 9] = ord("4")
    ok_i, _ = integrity(ROOT, {"data/stage3_cert_n4.json": bytes(raw)})
    caught.append(("PB1 one byte of the 4D certificate changed (3557/20 -> 4557/20) breaks SHA256SUMS", not ok_i))
    d = dict(certs["stage3_cert_n4.json"])
    d["rho"] = "3500/20"
    caught.append(("PB2 tampered rho = 3500/20 without a new certificate", cert_ok("stage3_cert_n4.json", d) is not None))
    d = dict(certs["stage3_cert_n5.json"])
    d["bstar_lower"] = "1/4000"
    caught.append(("PB3 b*(5) = 1/4000 not derived from rho", cert_ok("stage3_cert_n5.json", d) is not None))
    t_bad = dict(texts)
    t_bad["README.md"] = texts["README.md"] + "\nb*(4) ≥ 7.03e−4\n"
    caught.append(("PB4 text claiming b*(4) >= 7.03e-4 (above 5/7114 = 7.0284e-4)", bool(parity_all(t_bad, VF, VX, VI, gc))))
    t_bad = dict(texts)
    t_bad["MANUSCRIPT.md"] = texts["MANUSCRIPT.md"].replace("| 4 | 3557/20 |", "| 4 | 3557/21 |", 1)
    caught.append((
        "PB5 manuscript table with an underived rho 3557/21",
        t_bad["MANUSCRIPT.md"] != texts["MANUSCRIPT.md"] and bool(parity_all(t_bad, VF, VX, VI, gc)),
    ))
    t_bad = dict(texts)
    t_bad["README.md"] = texts["README.md"] + "\nδ ≥ 8.75e−5\n"
    caught.append(("PB6 text claiming delta >= 8.75e-5 (above 1/11440 = 8.7413e-5)", bool(parity_all(t_bad, VF, VX, VI, gc))))
    d = dict(certs["stage2_cert_n3_robust.json"])
    d["robust"] = False
    caught.append(("PB7 non-robust certificate presented as the 3D headline", cert_ok("stage2_cert_n3_robust.json", d) is not None))
    fb = bytearray(fig)
    j = fb.index(b"2.403")
    fb[j + 4] = ord("4")
    caught.append(("PB8 one byte of the figure changed (2.403 -> 2.404)", bytes(fb) != svg))
    t_bad = dict(texts)
    t_bad["README.md"] = texts["README.md"] + "\nA " + "break" + "through" + " bound.\n"
    caught.append(("PB9 banned claim word in README", bool(wording(t_bad))))
    s_bad = dict(snap0)
    s_bad["scripts/__pycache__/x.pyc"] = (1, "0")
    caught.append(("PB10 a file modification persisting at the final snapshot is detected", same_snapshot(snap0, s_bad) is not None))
    t_swap = dict(texts)
    t_swap["README.md"] = (
        texts["README.md"]
        .replace("5/7114", "__TMP5__")
        .replace("25/101018", "5/7114")
        .replace("__TMP5__", "25/101018")
    )
    swap_rep = gc.verify_claims(manifest, t_swap, data_by_file=data_by_file, actual_receipts=cert_receipts, bundle_root=Path(ROOT))
    caught.append((
        "PB11 swapped b*(4) and b*(5) in README.md caught by claims + row_label_parity",
        (not swap_rep.ok) and bool(row_label_parity(t_swap, certs=certs, t3=t3, supers=supers)),
    ))
    t_row = dict(texts)
    t_row["MANUSCRIPT.md"] = (
        texts["MANUSCRIPT.md"]
        .replace("**b*(4) ≥ 5/7114", "__TMPB4__")
        .replace("**b*(5) ≥ 25/101018", "**b*(4) ≥ 5/7114")
        .replace("__TMPB4__", "**b*(5) ≥ 25/101018")
    )
    row_rep = gc.verify_claims(manifest, t_row, data_by_file=data_by_file, actual_receipts=cert_receipts, bundle_root=Path(ROOT))
    caught.append((
        "PB12 swapped n=4/n=5 cells in MANUSCRIPT.md table caught",
        (not row_rep.ok) and bool(row_label_parity(t_row, certs=certs, t3=t3, supers=supers)),
    ))
    nc_ok, nc_out = gc.run_negative_controls(manifest, texts, data_by_file=data_by_file, actual_receipts=cert_receipts)
    caught.append((f"PB13 gcy_claims automated negative controls ({len(nc_out)}/{len(nc_out)} rejected)", nc_ok))
    bad_t3 = dict(t3, C="8", C_float=8.0)
    caught.append(("PB14 tampered staggered initial constant C_3 in s3b_cert_U3.json caught", compute_staggered_c3(bad_t3) != F(bad_t3["C"])))
    t_cff = dict(texts)
    t_cff["CITATION.cff"] = texts["CITATION.cff"].replace("b*(4) >= 5/7114", "b*(4) >= 5/7115", 1)
    cff_rep = gc.verify_claims(manifest, t_cff, data_by_file=data_by_file, actual_receipts=cert_receipts, bundle_root=Path(ROOT))
    ok_cff, _ = gc.verify_control_diagnostic(cff_rep.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-GENERATED-BLOCK-MISMATCH")
    caught.append(("PB15 tampered generated block in CITATION.cff caught", ok_cff))
    bad_reg = copy.deepcopy(manifest)
    bad_reg["non_claim_allowlist"].append({
        "file": "README.md",
        "match": r"^Additional result: [\s\S]+",
        "is_regex": True,
        "occurrences": 1,
        "reason": "Planted regex allowlist control test",
    })
    reg_rep = gc.verify_claims(bad_reg, texts, data_by_file=data_by_file, actual_receipts=cert_receipts, bundle_root=Path(ROOT))
    ok_reg, _ = gc.verify_control_diagnostic(reg_rep.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-SUSPICIOUS-ALLOWLIST", manifest=bad_reg)
    caught.append(("PB16 regex allowlist control rejected under v2.5", (not reg_rep.ok) and ok_reg))
    t_app = dict(texts)
    t_app["MANUSCRIPT.md"] = texts["MANUSCRIPT.md"] + "\nThe preceding conclusion is false.\n"
    app_rep = gc.verify_claims(manifest, t_app, data_by_file=data_by_file, actual_receipts=cert_receipts, bundle_root=Path(ROOT))
    ok_app, _ = gc.verify_control_diagnostic(app_rep.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-APPROVED-TEXT-DRIFT", manifest=manifest)
    caught.append(("PB17 appended negative prose drift rejected by approved_text_digests", (not app_rep.ok) and ok_app))
    t_allow = dict(texts)
    t_allow["REVIEW-ALLOWLIST.md"] = "# Tampered empty allowlist\n"
    al_rep = gc.verify_claims(manifest, t_allow, data_by_file=data_by_file, actual_receipts=cert_receipts, bundle_root=Path(ROOT))
    ok_al, _ = gc.verify_control_diagnostic(al_rep.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-APPROVED-TEXT-DRIFT", manifest=manifest)
    caught.append(("PB18 tampered REVIEW-ALLOWLIST.md rejected", (not al_rep.ok) and ok_al))
    bogus_log = "EXIT_CODE=1\nTraceback: simulated error\n"
    log_errs = gc.verify_negative_control_log(bogus_log, expected_diagnostics=[r"GCY-CONF-APPROVED-TEXT-DRIFT"], expected_rc=1, label="pb19.log")
    caught.append(("PB19 verify_negative_control_log rejects confounded exit=1 without expected diagnostic", bool(log_errs)))

    # PB20 (closes P90-R12-01 + B13-R2): real planted prohibited-bytecode manifest fixture passed through production integrity() + R2 kill test
    planted_pyc_rel = "scripts/__pycache__/planted.pyc"
    planted_pyc_bytes = b"\x00\x00\x00\x00planted_pyc_fixture"
    planted_pyc_sha = hashlib.sha256(planted_pyc_bytes).hexdigest()

    def _pb20_on():
        ok_p, msg_p = integrity(
            ROOT,
            extra_files={planted_pyc_rel: planted_pyc_bytes},
            extra_sums={planted_pyc_rel: planted_pyc_sha},
            check_pycache=True,
        )
        # Require exact rejection diagnostic (never confounded)
        if not ok_p and "forbidden bytecode/pycache" not in msg_p:
            return True, f"wrong diagnostic: {msg_p}"
        return ok_p, msg_p

    def _pb20_off():
        return integrity(
            ROOT,
            extra_files={planted_pyc_rel: planted_pyc_bytes},
            extra_sums={planted_pyc_rel: planted_pyc_sha},
            check_pycache=False,
        )

    kt20_ok, kt20_msg = gr.run_kill_test("PB20_pycache_fixture", _pb20_on, _pb20_off)
    caught.append((f"PB20 integrity() rejects planted __pycache__/.pyc manifest fixture with exact diagnostic + R2 kill test ({kt20_msg})", kt20_ok))

    # PB21 (closes P90-R12-04 + B13-R2): swapped (model, quantity) control — swap gamma between n=4 and n=5 in §6 table
    t_gamma_swap = dict(texts)
    t_gamma_swap["MANUSCRIPT.md"] = (
        texts["MANUSCRIPT.md"]
        .replace("| 4 | 3557/20 | 81 |", "| 4 | 3557/20 | 739/4 |", 1)
        .replace("| 5 | 50509/100 | 739/4 |", "| 5 | 50509/100 | 81 |", 1)
    )
    pool_misses_swap = not bool(parity_all(t_gamma_swap, VF, VX, VI, gc))

    def _pb21_on():
        errs_s = row_label_parity(t_gamma_swap, certs=certs, t3=t3, supers=supers, enforce_extended=True)
        return (not errs_s), "; ".join(errs_s[:2])

    def _pb21_off():
        errs_s = row_label_parity(t_gamma_swap, certs=certs, t3=t3, supers=supers, enforce_extended=False)
        return (not errs_s), "; ".join(errs_s[:2])

    kt21_ok, kt21_msg = gr.run_kill_test("PB21_model_gamma_swap", _pb21_on, _pb21_off)
    caught.append((
        f"PB21 swapped n=4/n=5 gamma caught by exact (model, quantity) bindings (pool_misses={pool_misses_swap}) + R2 kill test ({kt21_msg})",
        (t_gamma_swap["MANUSCRIPT.md"] != texts["MANUSCRIPT.md"]) and pool_misses_swap and kt21_ok,
    ))

    # PB22 (B13-R7 + B13-R2): closed JSON schema unknown key injection
    certs_extra_key = copy.deepcopy(certs)
    certs_extra_key["stage3_cert_n4.json"]["l3_extra_claim"] = True

    def _pb22_on():
        es = validate_closed_json_schemas(manifest, certs_extra_key, t3, supers, check_unknown_keys=True)
        return (not es), "; ".join(es[:2])

    def _pb22_off():
        es = validate_closed_json_schemas(manifest, certs_extra_key, t3, supers, check_unknown_keys=False)
        return (not es), "; ".join(es[:2])

    kt22_ok, kt22_msg = gr.run_kill_test("PB22_closed_schema_unknown_key", _pb22_on, _pb22_off)
    caught.append((f"PB22 closed JSON schema rejects unknown key l3_extra_claim + R2 kill test ({kt22_msg})", kt22_ok))

    # PB23 (B13-R7 + B13-R2): strict int type mutation (int -> string same digits)
    certs_str_int = copy.deepcopy(certs)
    certs_str_int["stage3_cert_n4.json"]["nshapes"]["1"] = "4"

    def _pb23_on():
        es = validate_closed_json_schemas(manifest, certs_str_int, t3, supers, check_int_types=True)
        return (not es), "; ".join(es[:2])

    def _pb23_off():
        es = validate_closed_json_schemas(manifest, certs_str_int, t3, supers, check_int_types=False)
        return (not es), "; ".join(es[:2])

    kt23_ok, kt23_msg = gr.run_kill_test("PB23_strict_int_type", _pb23_on, _pb23_off)
    caught.append((f"PB23 closed JSON schema rejects int->string count mutation + R2 kill test ({kt23_msg})", kt23_ok))

    # PB24 (B13-R7 + B13-R2): strict UTC timestamp validation rejects impossible timestamp
    t_bad_ts = dict(texts)
    t_bad_ts["FINDINGS-CLOSURE.md"] = texts["FINDINGS-CLOSURE.md"].replace(EXPECTED_CLOSURE_TS, "2026-99-99T99:99:99Z", 1)

    def _pb24_on():
        es = check_timestamps(t_bad_ts, enforce=True)
        return (not es), "; ".join(es[:2])

    def _pb24_off():
        es = check_timestamps(t_bad_ts, enforce=False)
        return (not es), "; ".join(es[:2])

    kt24_ok, kt24_msg = gr.run_kill_test("PB24_strict_timestamp", _pb24_on, _pb24_off)
    caught.append((f"PB24 strict UTC timestamp validator rejects 2026-99-99T99:99:99Z + R2 kill test ({kt24_msg})", kt24_ok))

    # PB25 (Tools v3 + B13-R2): isolated symlinked directory pointing outside + R2 kill test
    pb25_tmp = tempfile.mkdtemp(prefix="p90-pb25-")
    try:
        pb25_pkg = os.path.join(pb25_tmp, "pkg")
        pb25_out = os.path.join(pb25_tmp, "outside")
        shutil.copytree(ROOT, pb25_pkg, symlinks=True)
        os.chmod(pb25_pkg, 0o755)
        for _dp, _ds, _fs in os.walk(pb25_pkg):
            os.chmod(_dp, 0o755)
            for _f in _fs:
                os.chmod(os.path.join(_dp, _f), 0o644)
        os.makedirs(pb25_out, exist_ok=True)
        with open(os.path.join(pb25_out, "unlisted.txt"), "wb") as fh:
            fh.write(b"outside target\n")
        os.symlink(pb25_out, os.path.join(pb25_pkg, "planted_link_dir"))

        def _pb25_on():
            ok_s, msg_s = integrity(pb25_pkg, check_symlinks=True)
            if not ok_s and "forbidden symlinked directory" not in msg_s:
                return True, f"wrong diagnostic: {msg_s}"
            return ok_s, msg_s

        def _pb25_off():
            return integrity(pb25_pkg, check_symlinks=False)

        kt25_ok, kt25_msg = gr.run_kill_test("PB25_dir_symlink_fixture", _pb25_on, _pb25_off)
    finally:
        shutil.rmtree(pb25_tmp, ignore_errors=True)
    caught.append((f"PB25 integrity() rejects isolated symlinked directory pointing outside with exact diagnostic + R2 kill test ({kt25_msg})", kt25_ok))

    # PB26 (B13-R9 + B13-R2): empty ordinary dir, empty __pycache__ dir, and hardlinked regular file kill tests
    pb26_tmp = tempfile.mkdtemp(prefix="p90-pb26-")
    try:
        def _mk_writable_copy(tag):
            dst = os.path.join(pb26_tmp, tag)
            shutil.copytree(ROOT, dst, symlinks=True)
            os.chmod(dst, 0o755)
            for _dp, _ds, _fs in os.walk(dst):
                os.chmod(_dp, 0o755)
                for _f in _fs:
                    os.chmod(os.path.join(_dp, _f), 0o644)
            return dst

        p_ed = _mk_writable_copy("edir")
        os.makedirs(os.path.join(p_ed, "l3_empty_dir"), exist_ok=True)
        kt26_ed, kt26_ed_msg = gr.run_kill_test(
            "PB26_empty_dir",
            lambda: integrity(p_ed, check_dirs=True),
            lambda: integrity(p_ed, check_dirs=False),
        )

        p_pyc = _mk_writable_copy("pycdir")
        os.makedirs(os.path.join(p_pyc, "__pycache__"), exist_ok=True)
        kt26_pyc, kt26_pyc_msg = gr.run_kill_test(
            "PB26_pycache_dir",
            lambda: integrity(p_pyc, check_dirs=True),
            lambda: integrity(p_pyc, check_dirs=False),
        )

        p_hl = _mk_writable_copy("hardlink")
        os.link(os.path.join(p_hl, "CITATION.cff"), os.path.join(pb26_tmp, "outside_hl_peer.cff"))
        kt26_hl, kt26_hl_msg = gr.run_kill_test(
            "PB26_hardlink",
            lambda: integrity(p_hl, check_hardlinks=True),
            lambda: integrity(p_hl, check_hardlinks=False),
        )
        kt26_ok = bool(kt26_ed and kt26_pyc and kt26_hl)
        kt26_msg = f"empty_dir={kt26_ed} ({kt26_ed_msg}); pycache_dir={kt26_pyc} ({kt26_pyc_msg}); hardlink={kt26_hl} ({kt26_hl_msg})"
    finally:
        shutil.rmtree(pb26_tmp, ignore_errors=True)
    caught.append((f"PB26 B13-R9 rejects empty dir, __pycache__ dir, and hardlinked file + R2 kill tests [{kt26_msg}]", kt26_ok))

    # PB27 (P90-R15-02 + B13-R10.3 + B13-R2): strict canonical SHA256SUMS.txt grammar kill tests
    pb27_tmp = tempfile.mkdtemp(prefix="p90-pb27-")
    try:
        orig_sums = (Path(ROOT) / "SHA256SUMS.txt").read_text(encoding="utf-8")
        orig_lines = orig_sums.splitlines()
        manifest_cases = [
            ("tab", "\n".join([orig_lines[0].replace("  ", "\t", 1)] + orig_lines[1:]) + "\n"),
            ("single_space", "\n".join([orig_lines[0].replace("  ", " ", 1)] + orig_lines[1:]) + "\n"),
            ("upper_hex", "\n".join([orig_lines[0][:64].upper() + orig_lines[0][64:]] + orig_lines[1:]) + "\n"),
            ("star", "\n".join([orig_lines[0].replace("  ", " *", 1)] + orig_lines[1:]) + "\n"),
            ("dot_slash", "\n".join([orig_lines[0].replace("  ", "  ./", 1)] + orig_lines[1:]) + "\n"),
            ("crlf", "\r\n".join(orig_lines) + "\r\n"),
            ("trailing_space", "\n".join([orig_lines[0] + " "] + orig_lines[1:]) + "\n"),
            ("duplicate", "\n".join(orig_lines + [orig_lines[0]]) + "\n"),
            ("unsorted", "\n".join([orig_lines[1], orig_lines[0]] + orig_lines[2:]) + "\n"),
        ]
        kt27_ok = True
        kt27_fails = []
        for tag, mutated in manifest_cases:
            cdir = os.path.join(pb27_tmp, tag)
            os.makedirs(cdir, exist_ok=True)
            with open(os.path.join(cdir, "SHA256SUMS.txt"), "wb") as fh:
                fh.write(mutated.encode("utf-8"))
            ok_c, msg_c = gr.run_kill_test(
                f"PB27_manifest_{tag}",
                lambda d=cdir: (sums_table(d, strict_grammar=True)[0] is not None, sums_table(d, strict_grammar=True)[1]),
                lambda d=cdir: (sums_table(d, strict_grammar=False)[0] is not None, sums_table(d, strict_grammar=False)[1]),
            )
            if not ok_c:
                kt27_fails.append(f"{tag}: {msg_c}")
            kt27_ok = bool(kt27_ok and ok_c)
        kt27_msg = "9/9 non-vacuous" if kt27_ok else "; ".join(kt27_fails)
    finally:
        shutil.rmtree(pb27_tmp, ignore_errors=True)
    caught.append((f"PB27 B13-R10.3 rejects all 9 non-canonical SHA256SUMS.txt grammar mutations + R2 kill tests ({kt27_msg})", kt27_ok))

    # PB28 (B13-R11 + B13-R12 R12-3 + B13-R2): cache-independent -I -S -B external-sentinel shadow control
    pb28_tmp = tempfile.mkdtemp(prefix="p90-pb28-")
    try:
        c_sh = os.path.join(pb28_tmp, "shadow_root")
        s_dir = os.path.join(pb28_tmp, "sentinels")
        os.makedirs(s_dir, exist_ok=True)
        sent_off = os.path.join(s_dir, "pb28_disabled.sentinel")
        sent_on = os.path.join(s_dir, "pb28_enabled_stage0.sentinel")
        sent_strip = os.path.join(s_dir, "pb28_enabled_strip.sentinel")

        shutil.copytree(ROOT, c_sh, symlinks=True)
        os.chmod(c_sh, 0o755)
        for dp_s, _, fns_s in os.walk(c_sh):
            os.chmod(dp_s, 0o755)
            for fn_s in fns_s:
                os.chmod(os.path.join(dp_s, fn_s), 0o644)

        child_base_env = _clean_child_env()

        # Pre-plant proof: target module 'ast' MUST NOT be preloaded in sys.modules under -I -S -B
        p_pre28 = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-c", "import sys; sys.exit(0 if 'ast' not in sys.modules else 91)"],
            env=child_base_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        pre28_ok = (p_pre28.returncode == 0)

        # Plant stdlib-named shadow module ast.py writing an external sentinel outside c_sh, and reseal SHA256SUMS.txt
        sh_mod = os.path.join(c_sh, "ast.py")
        sh_payload = (
            "import os\n"
            "_sp = os.environ.get('GCY_PB28_SENTINEL')\n"
            "if _sp:\n"
            "    with open(_sp, 'w', encoding='utf-8') as _fh:\n"
            "        _fh.write(__file__ + '\\n')\n"
        )
        with open(sh_mod, "wb") as fh:
            fh.write(sh_payload.encode("utf-8"))
        sh_hex = hashlib.sha256(sh_payload.encode("utf-8")).hexdigest()
        mf_p28 = os.path.join(c_sh, "SHA256SUMS.txt")
        lines28 = open(mf_p28, "r", encoding="utf-8").read().splitlines()
        lines28.append(f"{sh_hex}  ast.py")
        lines28.sort(key=lambda s: s.split("  ", 1)[1])
        with open(mf_p28, "wb") as fh:
            fh.write(("\n".join(lines28) + "\n").encode("utf-8"))

        # Mechanism DISABLED: child with -I -S -B proves 'ast' absent before import, puts c_sh on sys.path[0] (no strip), imports ast -> external sentinel MUST exist
        dis_code = (
            "import sys\n"
            "if 'ast' in sys.modules:\n"
            "    sys.exit(91)\n"
            "sys.path.insert(0, sys.argv[1])\n"
            "import ast\n"
        )
        env_off28 = dict(child_base_env)
        env_off28["GCY_PB28_SENTINEL"] = sent_off
        p_off28 = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-c", dis_code, c_sh],
            cwd=c_sh,
            env=env_off28,
            capture_output=True,
            text=True,
            timeout=30,
        )
        off28_sent = os.path.exists(sent_off)
        off28_ok = (p_off28.returncode == 0) and off28_sent

        # Mechanism ENABLED (a): R11 sys.path strip removes c_sh before import ast -> sentinel MUST be absent
        strip_code = (
            "import os, sys\n"
            "if 'ast' in sys.modules:\n"
            "    sys.exit(91)\n"
            "pkg = sys.argv[1]\n"
            "sys.path.insert(0, pkg)\n"
            "bn = os.path.normcase(os.path.normpath(pkg))\n"
            "br = os.path.normcase(os.path.realpath(pkg))\n"
            "def _is_pkg(e):\n"
            "    if not e or e in ('.', './'): return True\n"
            "    n = os.path.normcase(os.path.normpath(os.path.abspath(e)))\n"
            "    r = os.path.normcase(os.path.realpath(e))\n"
            "    return any(c == b or c.startswith(b + os.sep) for b, c in ((bn, n), (br, r)))\n"
            "sys.path[:] = [p for p in sys.path if not _is_pkg(p)]\n"
            "import ast\n"
        )
        env_strip28 = dict(child_base_env)
        env_strip28["GCY_PB28_SENTINEL"] = sent_strip
        p_strip28 = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-c", strip_code, c_sh],
            cwd=c_sh,
            env=env_strip28,
            capture_output=True,
            text=True,
            timeout=30,
        )
        strip28_ok = (p_strip28.returncode == 0) and (not os.path.exists(sent_strip))

        # Mechanism ENABLED (b): production verify.py --stage0-only rejects planted ast.py at Stage 0 AND sentinel MUST be absent
        env_on28 = dict(child_base_env)
        env_on28["GCY_PB28_SENTINEL"] = sent_on
        p_on28 = subprocess.run(
            [sys.executable, "-I", "-S", "-B", os.path.join(c_sh, "verify.py"), "--stage0-only"],
            cwd=c_sh,
            env=env_on28,
            capture_output=True,
            text=True,
            timeout=30,
        )
        on28_sent_absent = not os.path.exists(sent_on)
        on28_stage0_reject = (
            p_on28.returncode != 0
            and "TRUST_ROOT FAIL" in p_on28.stdout
            and "unexpected extra file(s): ['ast.py']" in p_on28.stdout
        )
        on28_ok = on28_sent_absent and on28_stage0_reject

        # R2 inventory kill test (integrity ON rejects, integrity OFF accepts)
        kt28_inv_ok, kt28_inv_msg = gr.run_kill_test(
            "PB28_shadow_ast_inventory",
            lambda: integrity(c_sh, check_inventory=True),
            lambda: integrity(c_sh, check_inventory=False),
        )
        pb28_ok = bool(pre28_ok and off28_ok and strip28_ok and on28_ok and kt28_inv_ok)
        pb28_reason = (
            f"pre_rc={p_pre28.returncode}(ast_not_cached={pre28_ok}), "
            f"disabled_rc={p_off28.returncode}(sentinel_written={off28_sent}), "
            f"strip_rc={p_strip28.returncode}(sentinel_absent={not os.path.exists(sent_strip)}), "
            f"enabled_stage0_rc={p_on28.returncode}(sentinel_absent={on28_sent_absent}, stage0_reject={on28_stage0_reject}), "
            f"{kt28_inv_msg}"
        )
    finally:
        shutil.rmtree(pb28_tmp, ignore_errors=True)
    caught.append((f"PB28 B13-R12 R12-3 cache-independent -I -S -B shadow control (ast.py) [{pb28_reason}]", pb28_ok))

    # PB29 (B13-R13 / R12-4 rebuilt environment-independent): plant sitecustomize.py, usercustomize.py,
    # ast.py, json.py, hashlib.py (each writing its own unique sentinel without os._exit) in a temp dir.
    # Positive control: -S -c "import sitecustomize, usercustomize" with PYTHONPATH -> BOTH sentinels must exist.
    # Negative control: -I -S -B -c "import json, ast, hashlib, sys; print('CUSTOMIZE_LOADED=...')" -> 0/5 sentinels, False.
    # Production Stage-0 control: -I -S -B verify.py --stage0-only with same PYTHONPATH & GCY_TRUSTED_START popped -> rc=0, 0/5 sentinels.
    pb29_tmp = tempfile.mkdtemp(prefix="p90-pb29-")
    try:
        plant29 = os.path.join(pb29_tmp, "pypath_plant")
        sent29_pos_dir = os.path.join(pb29_tmp, "sent_pos")
        sent29_neg_dir = os.path.join(pb29_tmp, "sent_neg")
        sent29_run_dir = os.path.join(pb29_tmp, "sent_run")
        os.makedirs(plant29, exist_ok=True)
        os.makedirs(sent29_pos_dir, exist_ok=True)
        os.makedirs(sent29_neg_dir, exist_ok=True)
        os.makedirs(sent29_run_dir, exist_ok=True)
        payload29 = (
            "import os\n"
            "_sd = os.environ.get('GCY_PB29_SENTINEL_DIR')\n"
            "if _sd:\n"
            "    _fn = os.path.basename(__file__) + '.sentinel'\n"
            "    with open(os.path.join(_sd, _fn), 'w', encoding='utf-8') as _fh:\n"
            "        _fh.write(__file__ + '\\n')\n"
        )
        pb29_mods = ("sitecustomize.py", "usercustomize.py", "ast.py", "json.py", "hashlib.py")
        for mod_fn in pb29_mods:
            with open(os.path.join(plant29, mod_fn), "wb") as fh:
                fh.write(payload29.encode("utf-8"))

        env29_base = _clean_child_env()

        # Positive control (environment-independent): -S -c "import sitecustomize, usercustomize"
        # with PYTHONPATH=plant29 MUST write BOTH sentinels; fail closed if either is missing.
        env29_pos = dict(env29_base)
        env29_pos["PYTHONPATH"] = plant29
        env29_pos["GCY_PB29_SENTINEL_DIR"] = sent29_pos_dir
        p_pos29 = subprocess.run(
            [sys.executable, "-S", "-c", "import sitecustomize, usercustomize"],
            env=env29_pos,
            capture_output=True,
            text=True,
            timeout=30,
        )
        pos29_sc = os.path.exists(os.path.join(sent29_pos_dir, "sitecustomize.py.sentinel"))
        pos29_uc = os.path.exists(os.path.join(sent29_pos_dir, "usercustomize.py.sentinel"))
        pos29_count = int(pos29_sc) + int(pos29_uc)
        pos29_ok = (p_pos29.returncode == 0) and pos29_sc and pos29_uc

        # Negative control: -I -S -B importing json, ast, hashlib with same PYTHONPATH ->
        # rc == 0, CUSTOMIZE_LOADED=False, and 0/5 sentinels.
        env29_neg = dict(env29_base)
        env29_neg["PYTHONPATH"] = plant29
        env29_neg["GCY_PB29_SENTINEL_DIR"] = sent29_neg_dir
        p_neg29 = subprocess.run(
            [
                sys.executable,
                "-I",
                "-S",
                "-B",
                "-c",
                "import json, ast, hashlib, sys; print('CUSTOMIZE_LOADED=' + str(('sitecustomize' in sys.modules) or ('usercustomize' in sys.modules)))",
            ],
            env=env29_neg,
            capture_output=True,
            text=True,
            timeout=30,
        )
        neg29_sentinels = [m for m in pb29_mods if os.path.exists(os.path.join(sent29_neg_dir, m + ".sentinel"))]
        neg29_all_files = sorted(os.listdir(sent29_neg_dir))
        neg29_customize_false = "CUSTOMIZE_LOADED=False" in p_neg29.stdout
        neg29_ok = (
            p_neg29.returncode == 0
            and neg29_customize_false
            and len(neg29_sentinels) == 0
            and len(neg29_all_files) == 0
        )

        # Production control (B13-R13): launch verify.py --stage0-only with -I -S -B, PYTHONPATH=plant29,
        # and GCY_TRUSTED_START popped from env. Pass = 0/5 sentinels AND exit 0 with Stage-0 receipt.
        env29_run = dict(env29_base)
        env29_run["PYTHONPATH"] = plant29
        env29_run["GCY_PB29_SENTINEL_DIR"] = sent29_run_dir
        env29_run.pop("GCY_TRUSTED_START", None)
        p_run29 = subprocess.run(
            [sys.executable, "-I", "-S", "-B", os.path.abspath(os.path.join(ROOT, "verify.py")), "--stage0-only"],
            cwd=ROOT,
            env=env29_run,
            capture_output=True,
            text=True,
            timeout=60,
        )
        run29_sentinels = [m for m in pb29_mods if os.path.exists(os.path.join(sent29_run_dir, m + ".sentinel"))]
        run29_all_files = sorted(os.listdir(sent29_run_dir))
        sent29_absent = (len(run29_sentinels) == 0) and (len(run29_all_files) == 0)
        stage0_ok = (
            p_run29.returncode == 0
            and "INTERPRETER:" in p_run29.stdout
            and "VERIFY_BUNDLE: STAGE 0 ONLY PASSED" in p_run29.stdout
        )
        pb29_ok = bool(pos29_ok and neg29_ok and sent29_absent and stage0_ok)
        pb29_reason = (
            f"pos_rc={p_pos29.returncode}(sentinels={pos29_count}/2), "
            f"neg_rc={p_neg29.returncode}(customize_false={neg29_customize_false}, sentinels={len(neg29_sentinels)}/{len(pb29_mods)}), "
            f"run_rc={p_run29.returncode}(sentinels={len(run29_sentinels)}/{len(pb29_mods)}, stage0_receipt={stage0_ok})"
        )
    finally:
        shutil.rmtree(pb29_tmp, ignore_errors=True)
    caught.append((f"PB29 B13-R13 environment-independent -I -S -B + PYTHONPATH planted sitecustomize/usercustomize/ast/json/hashlib control [{pb29_reason}]", pb29_ok))

    # PB30 (B13-R13): entry-flag exit-3 control (-S -B omitting -I, keeping -S so hostile venv .pth never runs)
    # + preset-guard exit-1 control (GCY_TRUSTED_START=1 with -I -S omitting -B).
    expected_incompat = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"
    env30_entry = _clean_child_env()
    p_entry30 = subprocess.run(
        [sys.executable, "-S", "-B", os.path.abspath(os.path.join(ROOT, "verify.py")), "--stage0-only"],
        cwd=ROOT,
        env=env30_entry,
        capture_output=True,
        text=True,
        timeout=30,
    )
    entry30_ok = (p_entry30.returncode == 3) and (expected_incompat in p_entry30.stdout)

    env30_guard = _clean_child_env()
    env30_guard["GCY_TRUSTED_START"] = "1"
    p_guard30 = subprocess.run(
        [sys.executable, "-I", "-S", os.path.abspath(os.path.join(ROOT, "verify.py")), "--stage0-only"],
        cwd=ROOT,
        env=env30_guard,
        capture_output=True,
        text=True,
        timeout=30,
    )
    guard30_ok = (p_guard30.returncode == 1) and ("TRUSTED_START_FAILED" in (p_guard30.stdout + p_guard30.stderr))
    pb30_ok = bool(entry30_ok and guard30_ok)
    pb30_reason = (
        f"entry_missing_I_rc={p_entry30.returncode}(msg_ok={expected_incompat in p_entry30.stdout}), "
        f"preset_guard_rc={p_guard30.returncode}(refused={'TRUSTED_START_FAILED' in (p_guard30.stdout + p_guard30.stderr)})"
    )
    caught.append((f"PB30 B13-R13 entry-flag exit-3 (missing -I, keeping -S) and preset-guard exit-1 refusal control [{pb30_reason}]", pb30_ok))

    for name, okc in caught:
        print(("  CAUGHT " if okc else "  MISSED ") + name)
        RESULTS.append((name, okc))

    print("Stage 8 endpoint tree snapshot invariance")
    snap1 = snapshot(ROOT)
    diff = same_snapshot(snap0, snap1)
    check(
        "Stage 8 endpoint snapshot: package tree (paths, directories and file hashes) identical before and after run; no __pycache__",
        diff is None and not any("__pycache__" in k for k in snap1),
        diff or f"{sum(1 for k in snap1 if k.startswith('dir:'))} dirs, {sum(1 for k in snap1 if not k.startswith('dir:'))} files",
    )

    bad = [n for n, ok in RESULTS if not ok]
    print()
    if bad:
        print("VERIFY_BUNDLE: FAIL ->", bad)
        return 1
    print(interp_line, flush=True)
    if quick:
        print(
            f"VERIFY_BUNDLE: QUICK GATE PASSED ({len(RESULTS)} checks; structural/control receipt ONLY -- "
            f"Stages 1-4 combinatorial replay skipped; prior full-replay records without --quick: "
            f"63 of 63 checks in 786 s on r2.7 [SHA-256 d7caaaf9e22e3a0a6420810c487d2a1d989de16aea0e88c9d3fbd0b06c427ef2], "
            f"historical 62 of 62 checks in 820 s on r2.5 [SHA-256 a1e1760fdf3b6d5802c31a078cc08b41389223d692f1a8bc35a4d9f52e1c1540])"
        )
        return 0
    print(f"VERIFY_BUNDLE: ALL {len(RESULTS)} WRAPPER CHECKS PASS, ALL PLANTED FAULTS CAUGHT")
    return 0
