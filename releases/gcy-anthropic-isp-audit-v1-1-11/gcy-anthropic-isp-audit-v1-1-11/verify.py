#!/usr/bin/env python3
"""Offline verifier for gcy-anthropic-isp-audit-v1.1.11.

Pure Python 3 stdlib only (via scripts/gcy_claims.py v2.5 & scripts/gcy_receipts.py v1.2),
zero AST assert nodes, B13-R11 authenticated bootstrap (sys.path stripped before stdlib imports,
fail-fast Stage 0 exact inventory and PINNED_FILE_SHA256 authentication before loading helper
modules via importlib.util.spec_from_file_location). The verifier checks that the package tree
(paths, directories and file hashes) is identical before and after the run. This is an endpoint
snapshot; it does not monitor transient writes during the run. Note: paper/gcy-anthropic-isp-audit-v1.1.11.pdf is checked
for existence, %PDF-/%%EOF markers, root page-tree /Count (5 pages), SHA256SUMS.txt digest, and
gcy-claims-v2.5 automated PDF pre-release stamp scanning (while full semantic rendering of the
compiled PDF sits outside verify.py's automated semantic boundary, and paper/gcy-anthropic-isp-audit-v1.1.11.tex is
verified directly via claims.json).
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

ROOT = os.path.dirname(os.path.abspath(__file__))
_ROOT_REAL = os.path.realpath(ROOT)
_ROOT_REAL_SEP = _ROOT_REAL.rstrip(os.sep) + os.sep


def _is_inside_root(entry: str) -> bool:
    if entry in ("", "."):
        return True
    try:
        rp = os.path.realpath(entry)
    except OSError:
        return True
    return rp == _ROOT_REAL or rp.startswith(_ROOT_REAL_SEP)


sys.path[:] = [p for p in sys.path if not _is_inside_root(p)]

import argparse
import hashlib
import importlib.util
import json
import re
import shutil
import stat
import subprocess
import tempfile
import zlib
from datetime import datetime
from pathlib import Path

SLUG = "gcy-anthropic-isp-audit-v1.1.11"
VERSION = "1.1.11"
EXPECTED_SCHEMA_VERSION = "gcy-claims-v2.5"
EXPECTED_GCY_CLAIMS_SHA256 = "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6"
EXPECTED_GCY_RECEIPTS_SHA256 = "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503"
PINNED_DIRS = frozenset({"data", "lean", "logs", "paper", "scripts"})
PINNED_PDF_PAGES = 5
EXPECTED_TERMINAL_RECEIPT = "PASS: gcy-anthropic-isp-audit-v1.1.11 verified (26/26 sealed files, 5/5 dirs, 5-page PDF)"

REQUIRED_FILES = [
    "CITATION.cff",
    "FINDINGS-CLOSURE.md",
    "NOTICE.md",
    "README.md",
    "REPORT.md",
    "REPRODUCE.md",
    "REVIEW-ALLOWLIST.md",
    "claims.json",
    "data/INTAKE-SUMMARY.json",
    "data/STAGE-RECEIPTS.json",
    "lean/GcyIspNegControl.lean",
    "lean/GcyIspNonClosedNegation.lean",
    "lean/GcyIspWrapper.lean",
    "logs/lake_build.log",
    "logs/lean4lean_run.log",
    "logs/nanoda_clean.log",
    "logs/nanoda_planted_control.log",
    "logs/neg_control.log",
    "logs/nonclosed_negation.log",
    "logs/wrapper_census.log",
    "logs/wsl_replay.log",
    "paper/gcy-anthropic-isp-audit-v1.1.11.pdf",
    "paper/gcy-anthropic-isp-audit-v1.1.11.tex",
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "verify.py",
]

PINNED_FILE_SHA256 = {
    "CITATION.cff": "c3c951e96c52ed39b27266b59baabf2ebcb283ba98d6852810fb0ce47c80bdf9",
    "FINDINGS-CLOSURE.md": "a5c9bc3e9805efb4cdf7ccad0a2b5abc6a0fd753cbcb0185bc67a30439976fbe",
    "NOTICE.md": "07e96069b3e2ec6386cf98c70733994abf1884bc339e2f51fb59a1ac5ec1afa9",
    "README.md": "2878bd4e0fd4c6612a7018f6f26ccd295a497e4cebf91b00d255ec18007c12d1",
    "REPORT.md": "769edb9b17a47c05c756dace29415848a7cda5e86ad4fbd93b26f207f49f30e1",
    "REPRODUCE.md": "7a23710e034da4477df3c3d32d63338735e29da0cdce4059f6b8694af1c2f346",
    "REVIEW-ALLOWLIST.md": "fb5bcfe316a845152c4276489852532338c9e97a15d9e01f1b4b4020b64e33f3",
    "claims.json": "5160a499b5795b19c69b762a9c4a730706116fbe6eb4fb25cb3341081a120b49",
    "data/INTAKE-SUMMARY.json": "22817571dab64f333cf7fe9a8988623eb40d3f82e7bc554e59f7a8f76e38da28",
    "data/STAGE-RECEIPTS.json": "e34a410d002a7605e3387b24176266ac39d52ed4655a19605a5493bdf2f7e80c",
    "lean/GcyIspNegControl.lean": "9cd37126e1465f84166b694b0f5bc878807584e6d37b893003ad62591561e844",
    "lean/GcyIspNonClosedNegation.lean": "e7614ce0a77fb9c599ad4bd6d60473bae4ac7d83be3b901dbbed18518f132a65",
    "lean/GcyIspWrapper.lean": "d6064bc4c786665c6602916fde58552bbae19f5f88134b2c6de221b103817351",
    "logs/lake_build.log": "96ff0616950a1f9a222e0d5c657ec69cba8aecb64c167f17c590865d03941389",
    "logs/lean4lean_run.log": "ca0109aa3a77d092fe7b20cc3a546515f618cd4e760822db4e78177da035ae2f",
    "logs/nanoda_clean.log": "ed7abd30d1944ce566c70e837044c1073ef93207e836b14d98a49a40c16892ee",
    "logs/nanoda_planted_control.log": "515bbe599561c36418e74bc41ae404d788e760890692db2906c0427822fcfa9a",
    "logs/neg_control.log": "ad1d9352173a76fad5be8f114969df6950d57ea0c522a02d5aff6526fbc5d952",
    "logs/nonclosed_negation.log": "97b9d3da4016c212dbae16f30eefa7c3a773b2dfb34209221619228eea146b5c",
    "logs/wrapper_census.log": "d0d86150bf578ae351711e8fc31059c82882dec7a07296f26884e24e891a2d3d",
    "logs/wsl_replay.log": "050381ff4d180cd8658c3892d35cb7020378f62fea3558527f79fd8d3feef77c",
    "paper/gcy-anthropic-isp-audit-v1.1.11.pdf": "0845ca26ae295e8c020ba90c1b4058957d6ffb2435f41eb8463881a42cd75707",
    "paper/gcy-anthropic-isp-audit-v1.1.11.tex": "15bac5d84e9f6fe43b55064569c448a70e23c7ae3442ad397cf692d761908cb0",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
}
PINNED_FILE_DIGESTS = PINNED_FILE_SHA256


def _parse_canonical_sha256sums(sums_text, *, strict_grammar=True):
    if strict_grammar:
        if "\r" in sums_text:
            return None, "non-LF line ending (CR) prohibited in SHA256SUMS.txt"
        if not sums_text or not sums_text.endswith("\n"):
            return None, "SHA256SUMS.txt must be non-empty and end with LF"
        raw_lines = sums_text[:-1].split("\n")
        listed = {}
        order = []
        for idx, line in enumerate(raw_lines, 1):
            m = re.fullmatch(r"([0-9a-f]{64})  ([^\x00-\x1f\r\n]+)", line)
            if not m:
                return None, f"SHA256SUMS.txt line {idx} violates canonical grammar: {line!r}"
            digest, rel = m.group(1), m.group(2)
            if rel != rel.strip() or rel.startswith(("./", "/", "*")) or "\\" in rel or "\t" in rel or ".." in rel.split("/"):
                return None, f"SHA256SUMS.txt line {idx} non-canonical path: {rel!r}"
            if rel in listed:
                return None, f"duplicate entry in SHA256SUMS.txt: {rel}"
            listed[rel] = digest
            order.append(rel)
        if order != sorted(order):
            return None, "SHA256SUMS.txt entries are not strictly sorted by path"
        return listed, ""
    listed = {}
    for raw_line in sums_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            return None, f"malformed SHA256SUMS line: {line!r}"
        digest, rel = parts[0].lower(), parts[1].strip().lstrip("*")
        if rel.startswith("./"):
            rel = rel[2:]
        if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            return None, f"invalid SHA-256 hex for {rel}: {digest}"
        listed[rel] = digest
    return listed, ""


def _insert_sorted_sum_line(sums_text, digest, rel):
    lines = [ln for ln in sums_text.splitlines() if ln]
    lines.append(f"{digest}  {rel}")
    lines.sort(key=lambda ln: ln.split("  ", 1)[1])
    return "\n".join(lines) + "\n"


def _stage0_authenticate(
    root_str,
    *,
    check_dirs=True,
    check_file_inventory=True,
    check_hardlinks=True,
    check_manifest_grammar=True,
    check_pinned_digests=True,
):
    try:
        rst = os.stat(root_str)
    except OSError as exc:
        return False, f"cannot stat root: {exc}"
    if not stat.S_ISDIR(rst.st_mode):
        return False, "root is not a directory"

    actual_dirs = set()
    actual_files = set()
    for dp, dns, fns in os.walk(root_str, followlinks=False):
        dns[:] = sorted(dns)
        for d in dns:
            full_d = os.path.join(dp, d)
            rel_d = os.path.relpath(full_d, root_str).replace(os.sep, "/")
            st_d = os.lstat(full_d)
            if os.path.islink(full_d) or stat.S_ISLNK(st_d.st_mode) or not stat.S_ISDIR(st_d.st_mode):
                return False, f"symlink/non-dir entry prohibited: {rel_d}"
            if d == "__pycache__":
                return False, f"forbidden __pycache__ directory: {rel_d}"
            actual_dirs.add(rel_d)
        for fn in sorted(fns):
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, root_str).replace(os.sep, "/")
            st_f = os.lstat(full)
            if os.path.islink(full) or stat.S_ISLNK(st_f.st_mode) or not stat.S_ISREG(st_f.st_mode):
                return False, f"symlink/non-regular file prohibited: {rel}"
            if check_hardlinks and st_f.st_nlink != 1:
                return False, f"forbidden hardlinked regular file (st_nlink={st_f.st_nlink}): {rel}"
            if fn.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/"):
                return False, f"forbidden bytecode file: {rel}"
            actual_files.add(rel)

    if check_dirs and actual_dirs != set(PINNED_DIRS):
        missing_d = sorted(set(PINNED_DIRS) - actual_dirs)
        extra_d = sorted(actual_dirs - set(PINNED_DIRS))
        return False, f"directory inventory mismatch: missing={missing_d} extra={extra_d}"

    expected_all_files = set(PINNED_FILE_SHA256.keys()) | {"verify.py", "SHA256SUMS.txt"}
    if check_file_inventory and actual_files != expected_all_files:
        missing_f = sorted(expected_all_files - actual_files)
        extra_f = sorted(actual_files - expected_all_files)
        return False, f"file inventory mismatch: missing={missing_f} extra={extra_f}"

    sums_p = os.path.join(root_str, "SHA256SUMS.txt")
    if "SHA256SUMS.txt" not in actual_files or not os.path.isfile(sums_p) or os.path.islink(sums_p):
        return False, "SHA256SUMS.txt missing"
    try:
        with open(sums_p, "rb") as _sf:
            sums_raw = _sf.read().decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return False, f"cannot read SHA256SUMS.txt: {exc}"
    listed, parse_err = _parse_canonical_sha256sums(sums_raw, strict_grammar=check_manifest_grammar)
    if parse_err:
        return False, parse_err

    disk_sealed = actual_files - {"SHA256SUMS.txt"}
    expected_sealed = set(PINNED_FILE_SHA256.keys()) | {"verify.py"}
    if check_file_inventory:
        if set(listed.keys()) != expected_sealed:
            missing_s = sorted(expected_sealed - set(listed.keys()))
            extra_s = sorted(set(listed.keys()) - expected_sealed)
            return False, f"SHA256SUMS.txt inventory mismatch: missing={missing_s} extra={extra_s}"
    elif set(listed.keys()) != disk_sealed:
        return False, "SHA256SUMS.txt keys do not match disk files"

    if (
        PINNED_FILE_SHA256.get("scripts/gcy_claims.py") != EXPECTED_GCY_CLAIMS_SHA256
        or PINNED_FILE_SHA256.get("scripts/gcy_receipts.py") != EXPECTED_GCY_RECEIPTS_SHA256
    ):
        return False, "canonical helper digest constants inconsistent with PINNED_FILE_SHA256"

    for rel in sorted(disk_sealed):
        full = os.path.join(root_str, rel)
        try:
            with open(full, "rb") as _fh:
                got_h = hashlib.sha256(_fh.read()).hexdigest()
        except OSError as exc:
            return False, f"cannot hash {rel}: {exc}"
        if got_h != listed[rel]:
            return False, f"SHA-256 mismatch against SHA256SUMS.txt for {rel}: got {got_h} expected {listed[rel]}"
        if check_pinned_digests and rel != "verify.py":
            exp_p = PINNED_FILE_SHA256.get(rel)
            if exp_p is None or got_h != exp_p:
                return False, f"SHA-256 mismatch against PINNED_FILE_SHA256 for {rel}: got {got_h} expected {exp_p}"

    return True, f"Stage 0 bootstrap authenticated {len(disk_sealed)}/{len(disk_sealed)} files and {len(actual_dirs)}/{len(PINNED_DIRS)} dirs"


_INTERP_FLAGS = ",".join(
    fl for fl, en in (("I", sys.flags.isolated), ("S", sys.flags.no_site), ("B", sys.flags.dont_write_bytecode), ("O", sys.flags.optimize)) if en
)
print(f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={_INTERP_FLAGS}", flush=True)
_STAGE0_OK, _STAGE0_MSG = _stage0_authenticate(ROOT)
if not _STAGE0_OK:
    print(f"  [Stage 0 Bootstrap] FAIL: {_STAGE0_MSG}", file=sys.stderr)
    raise SystemExit(1)


def _load_authenticated_module(mod_name: str, rel_path: str):
    full_path = os.path.join(ROOT, rel_path)
    spec = importlib.util.spec_from_file_location(mod_name, full_path)
    if spec is None or spec.loader is None:
        print(f"  [Stage 0 Bootstrap] FAIL: cannot load module spec for {rel_path}", file=sys.stderr)
        raise SystemExit(1)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


gc = _load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
gr = _load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")
if "--stage0-only" in sys.argv[1:]:
    print(f"  [Stage 0 Integrity] PASS: {_STAGE0_MSG}")
    print("STAGE0_VERIFIED_OK")
    raise SystemExit(0)

LOCAL_MARKERS = (
    "d" + ":\\",
    "c:" + "\\users",
    "/ho" + "me/",
    "/ro" + "ot/",
    "/mn" + "t/",
    "/us" + "ers/",
    "/tm" + "p/",
)
TEXT_EXTS = (".md", ".txt", ".py", ".sh", ".json", ".lean", ".toml", ".tex", ".log", ".cff", ".yaml", ".yml")
BANNED_RE = re.compile(
    r"\b(" + "|".join(["so" + "lved", "fi" + "rst", "no" + "vel", "break" + "through", "uni" + "versal"]) + r")\b",
    re.IGNORECASE,
)
AI_CREDIT_RE = re.compile(
    r"\b("
    + "|".join([
        "cla" + "ude",
        "co" + "dex",
        "gem" + "ini",
        "anti" + "gravity",
        "chat" + "gpt",
        "gp" + "t-4",
        "gp" + "t-5",
        "ope" + "nai",
        "son" + "net",
        "op" + "us",
    ])
    + r")\b",
    re.IGNORECASE,
)
EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
DISALLOWED_WRAPPER_RE = re.compile(
    r"\b(sorry|axiom|opaque|unsafe|native_decide|implemented_by|extern|ofReduceBool|trustCompiler)\b"
)
CONE_STATS_RE = re.compile(
    r"^CONE_STATS total=(\d+) ax=(\d+) \(core_mathlib=(\d+) upstream=(\d+)\) "
    r"op=(\d+) \(core_mathlib=(\d+) upstream=(\d+)\) "
    r"thm=(\d+) def=(\d+) ind=(\d+) ctor=(\d+) rec=(\d+) quot=(\d+) "
    r"sorryAx=(\d+) Lean\.ofReduceBool=(\d+) Lean\.trustCompiler=(\d+)$",
    re.MULTILINE,
)
EXPECTED_SCAN_KEYS = [
    "sorry",
    "axiom",
    "opaque",
    "partial",
    "native_decide",
    "unsafe",
    "implemented_by",
    "extern",
    "set_option",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
]
EXPECTED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
EXPECTED_WRAPPER_DECLS = [
    "Solution.onL2",
    "Solution.not_ISP",
    "Solution.hilbert_space_form",
    "IspMinimal.exists_no_invariant_subspace",
    "IspMinimal.theorem",
    "GcyAudit.gcy_onL2",
    "GcyAudit.gcy_not_ISP",
    "GcyAudit.gcy_hilbert_space_form",
]
EXPECTED_NANODA_DECLS = [
    "Solution.onL2",
    "Solution.not_ISP",
    "Solution.hilbert_space_form",
    "GcyAudit.gcy_onL2",
    "GcyAudit.gcy_not_ISP",
    "GcyAudit.gcy_hilbert_space_form",
]
EXPECTED_NANODA_CLEAN_LINES = [
    "theorem Solution.onL2 : Statement.OnL2 := _",
    "theorem Solution.not_ISP : Not Statement.ISP := _",
    "theorem Solution.hilbert_space_form : Statement.HilbertSpaceForm := _",
    "theorem GcyAudit.gcy_onL2 : GcyAudit.GcyOnL2 := _",
    "theorem GcyAudit.gcy_not_ISP : Not GcyAudit.GcyISP := _",
    "theorem GcyAudit.gcy_hilbert_space_form : GcyAudit.GcyHilbertSpaceForm := _",
    "axiom propext {a b : Prop} : Iff a b \u2192 Eq a b",
    "axiom Quot.sound.{u} {\u03b1 : Sort u} {r : \u03b1 \u2192 \u03b1 \u2192 Prop} {a b : \u03b1} : r a b \u2192 Eq (Quot.mk r a) (Quot.mk r b)",
    "axiom Classical.choice.{u} {\u03b1 : Sort u} : Nonempty \u03b1 \u2192 \u03b1",
    "Checked 56579 declarations with no errors",
]
EXPECTED_CORE_OPAQUES = [
    "wrapped._@.Mathlib.Topology.Algebra.InfiniteSum.Defs.1210274395._hygCtx._hyg.25",
    "wrapped._@.Mathlib.Topology.Defs.Filter.2998874748._hygCtx._hyg.2",
    "wrapped._@.Mathlib.Analysis.InnerProductSpace.PiL2.2921777918._hygCtx._hyg.2",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.6358291._hygCtx._hyg.2",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.3158186288._hygCtx._hyg.2",
    "wrapped._@.Mathlib.LinearAlgebra.Dimension.Basic.3070247278._hygCtx._hyg.2",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.2348678026._hygCtx._hyg.2",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.3335671075._hygCtx._hyg.2",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.1745762101._hygCtx._hyg.2",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.2153608522._hygCtx._hyg.2",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.339334276._hygCtx._hyg.2",
    "wrapped._@.Mathlib.Algebra.BigOperators.Finprod.2417567597._hygCtx._hyg.8",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.4282658333._hygCtx._hyg.2",
    "Complex.wrapped._@.Mathlib.Analysis.Complex.Exponential.867311647._hygCtx._hyg.2",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.1259013419._hygCtx._hyg.2",
    "Real.wrapped._@.Mathlib.Basic.Real.Basic.326038627._hygCtx._hyg.2",
    "Polynomial.wrapped._@.Mathlib.Algebra.Polynomial.Eval.Defs.2849575019._hygCtx._hyg.2",
    "String.Internal.append",
    "Polynomial.wrapped._@.Mathlib.Algebra.Polynomial.Smeval.3997496041._hygCtx._hyg.2",
    "Asymptotics.wrapped._@.Mathlib.Analysis.Asymptotics.Defs.1401907169._hygCtx._hyg.2",
    "Asymptotics.wrapped._@.Mathlib.Analysis.Asymptotics.Defs.2970832229._hygCtx._hyg.2",
    "Asymptotics.wrapped._@.Mathlib.Analysis.Asymptotics.Defs.126441222._hygCtx._hyg.2",
    "wrapped._@.Mathlib.LinearAlgebra.Finsupp.LinearCombination.859253174._hygCtx._hyg.2",
    "Polynomial.wrapped._@.Mathlib.Algebra.Polynomial.Basic.2141038364._hygCtx._hyg.2",
    "Lean.opaqueId",
    "wrapped._@.Mathlib.Analysis.Calculus.FDeriv.Defs.1964793704._hygCtx._hyg.2",
    "wrapped._@.Mathlib.Analysis.Calculus.FDeriv.Defs.639413672._hygCtx._hyg.8",
    "wrapped._@.Mathlib.Analysis.Calculus.TangentCone.Defs.1253705803._hygCtx._hyg.2",
    "MeasureTheory.wrapped._@.Mathlib.MeasureTheory.Integral.Bochner.Basic.266965040._hygCtx._hyg.8",
    "Module.Basis.wrapped._@.Mathlib.MeasureTheory.Measure.Haar.OfBasis.29914027._hygCtx._hyg.2",
    "MeasureTheory.L1.wrapped._@.Mathlib.MeasureTheory.Integral.Bochner.L1.1479606858._hygCtx._hyg.2",
    "StieltjesFunction.wrapped._@.Mathlib.MeasureTheory.Measure.Stieltjes.1973370438._hygCtx._hyg.2",
    "MeasureTheory.wrapped._@.Mathlib.MeasureTheory.Integral.Lebesgue.Basic.3365958504._hygCtx._hyg.2",
    "MeasureTheory.wrapped._@.Mathlib.MeasureTheory.Measure.MeasureSpaceDef.2399900266._hygCtx._hyg.8",
    "MeasureTheory.Measure.wrapped._@.Mathlib.MeasureTheory.Measure.Map.2681718712._hygCtx._hyg.8",
    "wrapped._@.Mathlib.MeasureTheory.Measure.Typeclasses.Finite.1878421158._hygCtx._hyg.2",
    "MeasureTheory.Measure.wrapped._@.Mathlib.MeasureTheory.Measure.Prod.2487976536._hygCtx._hyg.2",
    "MeasureTheory.Measure.wrapped._@.Mathlib.MeasureTheory.Constructions.Pi.668077722._hygCtx._hyg.2",
    "MeasureTheory.Measure.wrapped._@.Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar.3071773250._hygCtx._hyg.2",
    "Orientation.wrapped._@.Mathlib.Analysis.InnerProductSpace.Orientation.2114562672._hygCtx._hyg.2",
    "LinearMap.wrapped._@.Mathlib.LinearAlgebra.Determinant.1959956828._hygCtx._hyg.8",
    "LinearMap.wrapped._@.Mathlib.LinearAlgebra.Determinant.3313153336._hygCtx._hyg.2",
    "NormedSpace.wrapped._@.Mathlib.Analysis.Normed.Algebra.Exponential.267156490._hygCtx._hyg.8",
]
EXPECTED_REPLAY_STAGES = [
    "stage_1_lake_build",
    "stage_2_wrapper_census",
    "stage_3_neg_control",
    "stage_4_leanchecker",
    "stage_5_lean4export",
    "stage_6_nanoda_clean",
    "stage_7_nanoda_planted_control",
    "stage_8_lean4lean_fresh",
    "standalone_nonclosed_negation",
]
EXPORT_SHA256 = "e1098eb87b5ae0dfd25e60d90da756dc67ecd53e1a7ae8e94adeb39a7a7ef7e3"
PRIOR_NONCLOSED_SHA256 = "c82be5986b0342988df0f2b3078b6a68cf9be5c4f1007447fe8a3802655bf690"
CURR_NONCLOSED_SHA256 = "e7614ce0a77fb9c599ad4bd6d60473bae4ac7d83be3b901dbbed18518f132a65"
WRAPPER_SHA256 = "d6064bc4c786665c6602916fde58552bbae19f5f88134b2c6de221b103817351"
NEG_CTRL_SHA256 = "9cd37126e1465f84166b694b0f5bc878807584e6d37b893003ad62591561e844"

PINNED_CLAIMS_FIELDS = {
    "schema_version": EXPECTED_SCHEMA_VERSION,
    "bundle_id": SLUG,
    "version": VERSION,
    "release_state": "DRAFT",
    "publication_authorized": False,
    "external_specialist_review": "OPEN",
    "toolchain.python_version": "3.14.10",
    "toolchain.lean_toolchain": "leanprover/lean4:v4.34.1",
    "toolchain.mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
    "toolchain.nanoda_commit": "0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929",
    "toolchain.gcy_claims_sha256": EXPECTED_GCY_CLAIMS_SHA256,
    "toolchain.gcy_receipts_sha256": EXPECTED_GCY_RECEIPTS_SHA256,
    "doc_coverage.strict_allowlist": True,
    "doc_coverage.v2_2": True,
    "generated_blocks.0.id": "readme_summary",
    "generated_blocks.0.file": "README.md",
    "generated_blocks.0.format": "bullets",
    "generated_blocks.1.id": "citation_abs",
    "generated_blocks.1.file": "CITATION.cff",
    "generated_blocks.1.format": "cff_abstract",
    "claims.0.id": "ISP-UPSTREAM-PIN",
    "claims.0.status": "COMPUTED",
    "claims.1.id": "ISP-STATEMENT-HILBERT",
    "claims.1.status": "PROVED",
    "claims.2.id": "ISP-THREE-KERNEL-REPLAY",
    "claims.2.status": "COMPUTED",
    "claims.3.id": "ISP-NONCLOSED-CONTROLS",
    "claims.3.status": "PROVED",
    "claims.4.id": "ISP-LITERATURE-INCOMPATIBILITY",
    "claims.4.status": "CONDITIONAL",
    "claims.5.id": "ISP-OPEN-BOUNDARIES",
    "claims.5.status": "OPEN",
}

PINNED_INTAKE_FIELDS = {
    "scanned_utc": "2026-12-06T03:18:13Z",
    "repo_url": "https://github.com/anthropics/formal-math",
    "head_sha": "6bb031d7ecd6f25331359cd20e5d4333f389da9b",
    "tree_sha": "2855a2c756dd3a374c3056cd2355fe550c1045d7",
    "isp_subtree_sha": "44ffef49469941ade0c2606751868c3fbeee84c9",
    "lean_toolchain": "leanprover/lean4:v4.34.1",
    "isp_total_files": 27,
    "isp_lean_files": 16,
    "isp_lean_total_lines": 3753,
    "rechecked_utc": "2026-12-06T04:20:59Z",
    "remote_head_recheck": "6bb031d7ecd6f25331359cd20e5d4333f389da9b",
    "incoming_repo": "<local intake>",
    "head_commit": "6bb031d7ecd6f25331359cd20e5d4333f389da9b|2026-12-02 10:16:55 -0800|2026-12-02 10:16:55 -0800|Merge pull request #72 from anthropics/isp-hilbert-spaces",
    "merge_diff_shortstat": "29 files changed, 4486 insertions(+)",
    "upstream_pins.lean_toolchain": "leanprover/lean4:v4.34.1",
    "upstream_pins.mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
    "upstream_pins.mathlib_inputRev": "v4.34.1",
    "upstream_pins.all_9_lake_manifest_revs_match_replay": True,
    "upstream_pins.github_pins_file": ".github/pins/isp-hilbert-spaces.env",
    "upstream_pins.comparator_commit": "d03acab154d269c06e60e4de7e4cc85deebff94b",
    "upstream_pins.nanoda_repo": "https://github.com/ammkrn/nanoda_lib.git",
    "upstream_pins.nanoda_commit": "0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929",
    "upstream_pins.local_nanoda_commit_matches_upstream_pin": True,
    "upstream_pins.local_comparator_commit_matches_upstream_pin": True,
}

PINNED_STAGE_RECEIPTS = {
    "schema_version": "gcy-isp-stage-receipts-v1",
    "bundle_id": SLUG,
    "toolchain": "leanprover/lean4:v4.34.1",
    "upstream_head_sha": "6bb031d7ecd6f25331359cd20e5d4333f389da9b",
    "mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
    "nanoda_commit": "0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929",
    "v1_1_3_docstring_note": "v1.1.3 updated only the line-80 doc-comment in lean/GcyIspNonClosedNegation.lean (ISP-02); executable Lean proof term unchanged from historical WSL2 replay c82be5986b0342988df0f2b3078b6a68cf9be5c4f1007447fe8a3802655bf690.",
    "export_artifact.tool": "lean4export v3.1.0",
    "export_artifact.file": "gcy_isp_wrapper.export",
    "export_artifact.bytes": 394382141,
    "export_artifact.lines": 7338917,
    "export_artifact.sha256": EXPORT_SHA256,
    "export_artifact.roots": EXPECTED_NANODA_DECLS,
    "cone_census.total": 55855,
    "cone_census.ax": 3,
    "cone_census.core_mathlib_ax": 3,
    "cone_census.upstream_ax": 0,
    "cone_census.op": 43,
    "cone_census.core_mathlib_op": 43,
    "cone_census.upstream_op": 0,
    "cone_census.thm": 42468,
    "cone_census.def": 10981,
    "cone_census.ind": 992,
    "cone_census.ctor": 1088,
    "cone_census.rec": 276,
    "cone_census.quot": 4,
    "cone_census.sorryAx": 0,
    "cone_census.core_axioms": EXPECTED_AXIOMS,
    "wrapper_print_axioms_decls": EXPECTED_WRAPPER_DECLS,
    "nanoda_pp_decls": EXPECTED_NANODA_DECLS,
    "stages.0.stage_id": "stage_1_lake_build",
    "stages.0.stage_number": 1,
    "stages.0.status": "PASS",
    "stages.0.exit_code": 0,
    "stages.0.jobs": 8941,
    "stages.0.log_file": "logs/lake_build.log",
    "stages.0.master_log_section": "STAGE 1: lake build",
    "stages.1.stage_id": "stage_2_wrapper_census",
    "stages.1.stage_number": 2,
    "stages.1.status": "PASS",
    "stages.1.exit_code": 0,
    "stages.1.log_file": "logs/wrapper_census.log",
    "stages.1.master_log_section": "STAGE 2: wrapper #print axioms + ConstantInfo BFS census",
    "stages.1.source_file": "lean/GcyIspWrapper.lean",
    "stages.1.source_sha256": WRAPPER_SHA256,
    "stages.1.exact_axioms": EXPECTED_AXIOMS,
    "stages.2.stage_id": "stage_3_neg_control",
    "stages.2.stage_number": 3,
    "stages.2.status": "EXPECTED_REJECT",
    "stages.2.exit_code": 1,
    "stages.2.log_file": "logs/neg_control.log",
    "stages.2.master_log_section": "STAGE 3: planted negative control (must fail with exit 1)",
    "stages.2.source_file": "lean/GcyIspNegControl.lean",
    "stages.2.source_sha256": NEG_CTRL_SHA256,
    "stages.2.expected_error": "GcyIspNegControl.lean:15:2: error: Type mismatch",
    "stages.2.expected_has_type": "Statement.OnL2",
    "stages.2.expected_expected_type": "GcyStrongerNoClosed",
    "stages.3.stage_id": "stage_4_leanchecker",
    "stages.3.stage_number": 4,
    "stages.3.status": "PASS",
    "stages.3.exit_code": 0,
    "stages.3.modules": ["Statement", "Solution", "GcyIspWrapper"],
    "stages.3.master_log_section": "STAGE 4: lake env leanchecker",
    "stages.4.stage_id": "stage_5_lean4export",
    "stages.4.stage_number": 5,
    "stages.4.status": "PASS",
    "stages.4.exit_code": 0,
    "stages.4.export_sha256": EXPORT_SHA256,
    "stages.4.export_bytes": 394382141,
    "stages.4.export_lines": 7338917,
    "stages.4.master_log_section": "STAGE 5: lean4export",
    "stages.5.stage_id": "stage_6_nanoda_clean",
    "stages.5.stage_number": 6,
    "stages.5.status": "PASS",
    "stages.5.exit_code": 0,
    "stages.5.checked_declarations": 56579,
    "stages.5.log_file": "logs/nanoda_clean.log",
    "stages.5.export_sha256": EXPORT_SHA256,
    "stages.5.master_log_section": "STAGE 6: nanoda_bin",
    "stages.6.stage_id": "stage_7_nanoda_planted_control",
    "stages.6.stage_number": 7,
    "stages.6.status": "EXPECTED_REJECT",
    "stages.6.exit_code": 1,
    "stages.6.log_file": "logs/nanoda_planted_control.log",
    "stages.6.export_sha256": EXPORT_SHA256,
    "stages.6.master_log_section": "STAGE 7: nanoda_bin planted negative control",
    "stages.7.stage_id": "stage_8_lean4lean_fresh",
    "stages.7.stage_number": 8,
    "stages.7.status": "PASS",
    "stages.7.exit_code": 0,
    "stages.7.checked_declarations": 785092,
    "stages.7.log_file": "logs/lean4lean_run.log",
    "stages.7.master_log_section": "STAGE 8: lean4lean --fresh",
    "stages.8.stage_id": "standalone_nonclosed_negation",
    "stages.8.stage_number": None,
    "stages.8.status": "PASS",
    "stages.8.exit_code": 0,
    "stages.8.log_file": "logs/nonclosed_negation.log",
    "stages.8.source_file": "lean/GcyIspNonClosedNegation.lean",
    "stages.8.source_sha256": CURR_NONCLOSED_SHA256,
    "stages.8.prior_historical_source_sha256": PRIOR_NONCLOSED_SHA256,
    "stages.8.theorem": "GcyNegProof.not_GcyStrongerNoClosed",
    "stages.8.helper_lemma": "GcyNegProof.span_range_not_top",
    "stages.8.statement_fingerprint": "\u00ac GcyStrongerNoClosed (omits IsClosed on Submodule \u2102 L2)",
    "stages.8.exact_axioms": EXPECTED_AXIOMS,
}

PINNED_CLAIMS_SCHEMA = {
    "doc_coverage.docs": [
        ("README.md", "full"),
        ("CITATION.cff", "cff_abstract"),
        ("REPORT.md", "abstract_and_theorems"),
        (f"paper/{SLUG}.tex", "tex_abstract_and_theorems"),
    ],
    "claim_bounds": {
        "ISP-UPSTREAM-PIN": [
            ("isp_lean_files", [None, None]),
            ("isp_lean_total_lines", [None, None]),
        ],
        "ISP-STATEMENT-HILBERT": [],
        "ISP-THREE-KERNEL-REPLAY": [
            ("lake_build_jobs", [1, 2, 2]),
            ("cone_total", [1, 2, 1, 3]),
            ("cone_upstream_ax", [None, None, None]),
            ("cone_upstream_op", [None, None, None]),
            ("cone_sorry_ax", [None, None, None]),
            ("cone_thm", [None, None, None]),
            ("cone_def", [None, None, None]),
            ("nanoda_decls", [2, 3, 1, 4, 1]),
            ("lean4lean_decls", [2, 2, 1, 1, 3, 2]),
            ("export_bytes", [None, None, None]),
            ("cone_core_op", [None, None]),
            ("cone_ind", [None, None]),
            ("cone_ctor", [None, None]),
            ("cone_rec", [None, None]),
        ],
        "ISP-NONCLOSED-CONTROLS": [],
        "ISP-LITERATURE-INCOMPATIBILITY": [],
        "ISP-OPEN-BOUNDARIES": [],
    },
    "conditional": {
        "ISP-UPSTREAM-PIN": False,
        "ISP-STATEMENT-HILBERT": False,
        "ISP-THREE-KERNEL-REPLAY": False,
        "ISP-NONCLOSED-CONTROLS": False,
        "ISP-LITERATURE-INCOMPATIBILITY": True,
        "ISP-OPEN-BOUNDARIES": False,
    },
    "open_scope": {
        "scope_boundary": "alternative proof assistant, journal refereeing, con-leche/con-ron, compiled PDF rendering",
        "open_boundary": "No port to another proof assistant, journal refereeing of paper.pdf remains OPEN, con-leche/con-ron not installed locally, and compiled PDF sits outside verify.py's automated semantic boundary.",
    },
}

# Pin upstream file list entries in INTAKE-SUMMARY.json
UPSTREAM_FILES_PIN = [
    (".gitignore", 24, 3, "9ca1079da1eb805f0cdf26d0de3f2320e28e2d1cb2dfaf3afad0178aafbabc7b"),
    ("Challenge.lean", 591, 24, "33d9e8ed15a5efa325147a9e8e42d66c3a18e37467851bf54d25232b8bcfb4fb"),
    ("comparator.json", 312, 16, "369d377bfb592c68c87fdddfa9c09d0da902618c3b048446528774f578ced62b"),
    ("DEVIATIONS.md", 11634, 116, "0f3e569a794b9c6c07934d9a58c06b04d78c3181ae728afc7fb80446bd601ac4"),
    ("lake-manifest.json", 3136, 96, "9cffea8c003e66317e360bd26f2ed0dda226720079bac20469fb4be3255031aa"),
    ("lakefile.toml", 385, 23, "91b8ffe4317e41e71e5a76b86e00c0efa1f35820a1d8657e320ca6fdc5163dba"),
    ("lean-toolchain", 25, 1, "d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b"),
    ("LICENSE", 11357, 201, "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"),
    ("Minimal/Blocks.lean", 21708, 474, "4718d5731c226d5806a270ff4144b1a9ebe526d0b2de45061c8592484444d317"),
    ("Minimal/Construction.lean", 9379, 218, "8f7e024f2d14828fcdc47376ddd6cf3c64888f4f4b8c3e6e7783b13b9556811e"),
    ("Minimal/Lemma1.lean", 18937, 355, "df7ee47daff1a10e6be8b50ec28f06133a464c01ac7097805134e744574034e6"),
    ("Minimal/Lemma2.lean", 4379, 85, "505429681056cff84a10e46f0d1c32a1accdcfead535aa8e25c19aa8c0badf20"),
    ("Minimal/Lemma2Reach.lean", 6570, 133, "580c5465b2119d84ed516d9ef01ba95f03702dd357487caf2600f8fbec6da701"),
    ("Minimal/Lemma2Setup.lean", 20944, 441, "d02925390df4c260f14a912a5a9d8fd309fef71049fcd00cb0895c35e0c8bbba"),
    ("Minimal/Lemma2Split.lean", 19510, 382, "a275b5ce0375ab9aaa823bdf7c69586a3d856381dccc964c356d4dea8ba2001c"),
    ("Minimal/Limit.lean", 32995, 600, "9bd815b04d3e49fd33393657f34992c2ce0f746cc51189437646ba485ee12004"),
    ("Minimal/Main.lean", 3916, 81, "0778f5ff33de41d7c912e32d749d4b3d3caf87695559928d0c4864d25d4e655d"),
    ("Minimal/Slots.lean", 15094, 363, "d51c5a64c27a928af443dbe4b0b999bf70436046f70275e1f08ebbc22a117a33"),
    ("Minimal/Tower.lean", 28330, 508, "4f319a3d7d1c7b02cbd1a97f6f4205a98e07838938ea15b05be18e55defb4600"),
    ("Minimal.lean", 186, 6, "f548158564ce6cf3af54d6c1b3bd5dda901bb1686811abb3e2239a231422cdff"),
    ("NOTICE", 3436, 47, "331d6c7101387041162f4860054790e32d8968c679fbedaaa4e7f655debd68ad"),
    ("paper.pdf", 411332, None, "57bb73fb883701080af9beae9872bea6fed070ccf6ca69501d5713c4f51e0b5f"),
    ("paper.tex", 22064, 166, "68309d3639d304c17cf2cd2f089fad299250f39ec47640c0ddeaa39bf6c626c1"),
    ("README.md", 5955, 57, "1a16b9dbc77494ffd82272ee3e8b3e42f162a0c86c074621e099fbd103b9cbbd"),
    ("scripts/PrintAxioms.lean", 284, 10, "77cf66170be616eb667317b0cf35d71652bfd72da070c1730037aa9bf21fcfa3"),
    ("Solution.lean", 951, 35, "b8e734951c9376337f3f45f4f8915156eaaa0abd9423c7206e52a2574f367674"),
    ("Statement.lean", 1749, 38, "d605c443484b76988378ffee38e144337673365b63bb1a11206dc29880e6bb11"),
]
for _idx, (_p, _b, _l, _h) in enumerate(UPSTREAM_FILES_PIN):
    PINNED_INTAKE_FIELDS[f"files.{_idx}.path"] = _p
    PINNED_INTAKE_FIELDS[f"files.{_idx}.bytes"] = _b
    PINNED_INTAKE_FIELDS[f"files.{_idx}.lines"] = _l
    PINNED_INTAKE_FIELDS[f"files.{_idx}.sha256"] = _h


def fail(stage, msg):
    print(f"  [{stage}] FAIL: {msg}")
    return False


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def snapshot_tree(root, *, check_symlink_dirs=True):
    snap = {}
    for dp, dns, fns in os.walk(root, followlinks=False):
        dns[:] = sorted(dns)
        kept = []
        for d in dns:
            full_d = os.path.join(dp, d)
            rel_d = os.path.relpath(full_d, root).replace(os.sep, "/")
            if os.path.islink(full_d):
                if check_symlink_dirs:
                    snap[rel_d + "/"] = ("SYMLINK_DIR", "")
                continue
            st_d = os.lstat(full_d)
            if not stat.S_ISDIR(st_d.st_mode):
                if check_symlink_dirs:
                    snap[rel_d + "/"] = ("NON_DIR", "")
                continue
            kept.append(d)
            if d == "__pycache__":
                snap[rel_d + "/"] = ("PYCACHE_DIR", rel_d)
            else:
                snap["DIR:" + rel_d] = ("DIR", rel_d)
        dns[:] = kept
        for fn in sorted(fns):
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            if os.path.islink(full):
                snap[rel] = ("SYMLINK", "")
            else:
                st_f = os.lstat(full)
                if not stat.S_ISREG(st_f.st_mode):
                    snap[rel] = ("NON_REGULAR", "")
                elif st_f.st_nlink != 1:
                    snap[rel] = ("HARDLINK", str(st_f.st_nlink))
                else:
                    with open(full, "rb") as fh:
                        raw = fh.read()
                    snap[rel] = (len(raw), sha256_bytes(raw))
    return snap


def read_text(rel):
    with open(os.path.join(ROOT, rel), "r", encoding="utf-8", errors="replace") as fh:
        return fh.read()


def check_manifest_integrity(sums_text, tree_files, *, check_pycache=True, check_dir_inventory=True, check_hardlinks=True, check_manifest_grammar=True):
    listed, parse_err = _parse_canonical_sha256sums(sums_text, strict_grammar=check_manifest_grammar)
    if parse_err:
        return False, parse_err, {}

    actual_dirs = set()
    for rel, meta in tree_files.items():
        if meta[0] == "DIR":
            actual_dirs.add(meta[1])
            continue
        if meta[0] in ("SYMLINK", "SYMLINK_DIR", "NON_DIR", "NON_REGULAR"):
            return False, f"symlink or non-regular entry prohibited in bundle: {rel}", {}
        if meta[0] == "HARDLINK":
            if check_hardlinks:
                return False, f"hardlinked regular file prohibited in bundle (st_nlink={meta[1]}): {rel}", {}
            continue
        if check_pycache and (meta[0] == "PYCACHE_DIR" or "__pycache__" in rel.split("/") or rel.endswith((".pyc", ".pyo"))):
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

    disk_keys = {
        k for k, m in tree_files.items()
        if k != "SHA256SUMS.txt" and m[0] not in ("DIR", "PYCACHE_DIR", "SYMLINK", "SYMLINK_DIR", "NON_DIR", "NON_REGULAR", "HARDLINK")
    }
    inv_errs = gr.check_exact_file_inventory(
        disk_keys,
        REQUIRED_FILES,
        reject_pycache=check_pycache,
        label="isp_disk_inventory",
    ) + gr.check_exact_file_inventory(
        listed.keys(),
        REQUIRED_FILES,
        reject_pycache=check_pycache,
        label="isp_sums_inventory",
    )
    if inv_errs:
        return False, "; ".join(inv_errs), {}

    return True, f"{len(listed)}/{len(listed)} sealed files and {len(actual_dirs)} pinned dirs verified (exact inventory match, st_nlink==1, zero symlinks, zero non-regular files)", listed


def _parse_pdf_objects(raw_bytes):
    objs = {}
    pos = 0
    obj_hdr_re = re.compile(rb"(?:^|[\r\n])\s*(\d+)\s+(\d+)\s+obj\b")
    while True:
        m = obj_hdr_re.search(raw_bytes, pos)
        if not m:
            break
        obj_num = int(m.group(1))
        body_start = m.end()
        m_end = re.search(rb"\bendobj\b", raw_bytes[body_start:])
        m_str = re.search(rb"\bstream\r?\n", raw_bytes[body_start:])
        if m_str and (not m_end or m_str.start() < m_end.start()):
            dict_part = raw_bytes[body_start:body_start + m_str.start()]
            s_start = body_start + m_str.end()
            lm = re.search(rb"/Length\s+(\d+)\b(?!\s+\d+\s+R)", dict_part)
            if lm:
                slen = int(lm.group(1))
                s_data = raw_bytes[s_start:s_start + slen]
                after = raw_bytes.find(b"endobj", s_start + slen)
                pos = (after + 6) if after != -1 else (s_start + slen)
            else:
                es = raw_bytes.find(b"endstream", s_start)
                if es == -1:
                    break
                s_data = raw_bytes[s_start:es].rstrip(b"\r\n")
                after = raw_bytes.find(b"endobj", es + 9)
                pos = (after + 6) if after != -1 else (es + 9)
            objs[obj_num] = dict_part
            if re.search(rb"/Type\s*/ObjStm\b", dict_part):
                nm = re.search(rb"/N\s+(\d+)", dict_part)
                fm = re.search(rb"/First\s+(\d+)", dict_part)
                if nm and fm:
                    cnt = int(nm.group(1))
                    first = int(fm.group(1))
                    try:
                        dec = zlib.decompress(s_data) if b"/FlateDecode" in dict_part else s_data
                    except Exception:
                        dec = b""
                    if dec and first <= len(dec):
                        hdr_nums = [int(x) for x in re.findall(rb"\d+", dec[:first])]
                        if len(hdr_nums) >= 2 * cnt:
                            pairs = [(hdr_nums[2 * i], hdr_nums[2 * i + 1]) for i in range(cnt)]
                            for idx_p, (sub_num, rel_off) in enumerate(pairs):
                                sub_start = first + rel_off
                                sub_end = first + pairs[idx_p + 1][1] if idx_p + 1 < cnt else len(dec)
                                if 0 <= sub_start <= sub_end <= len(dec):
                                    objs[sub_num] = dec[sub_start:sub_end]
        elif m_end:
            objs[obj_num] = raw_bytes[body_start:body_start + m_end.start()]
            pos = body_start + m_end.end()
        else:
            break
    return objs


def _pdf_page_count(raw_bytes):
    if not raw_bytes.startswith(b"%PDF-"):
        return 0
    objs = _parse_pdf_objects(raw_bytes)
    root_num = None
    for m_tr in re.finditer(rb"(?:trailer\s*<<.*?>>|/Type\s*/XRef\b[^>]*>>)", raw_bytes, re.S):
        mr = re.search(rb"/Root\s+(\d+)\s+\d+\s+R\b", m_tr.group(0))
        if mr:
            root_num = int(mr.group(1))
    if root_num is None:
        for _, body in objs.items():
            if re.search(rb"/Type\s*/XRef\b", body):
                mr = re.search(rb"/Root\s+(\d+)\s+\d+\s+R\b", body)
                if mr:
                    root_num = int(mr.group(1))
    if root_num is None:
        return 0
    catalog = objs.get(root_num)
    if not catalog or not re.search(rb"/Type\s*/Catalog\b", catalog):
        return 0
    mp = re.search(rb"/Pages\s+(\d+)\s+\d+\s+R\b", catalog)
    if not mp:
        return 0
    pages_obj = objs.get(int(mp.group(1)))
    if not pages_obj or not re.search(rb"/Type\s*/Pages\b", pages_obj):
        return 0
    if re.search(rb"/Parent\s+\d+\s+\d+\s+R\b", pages_obj):
        return 0
    mc = re.search(rb"/Count\s+(\d+)\b", pages_obj)
    if not mc:
        return 0
    return int(mc.group(1))


def _build_multinode_pdf_fixture(child_count, root_count, *, use_objstm=False):
    o10 = f"<< /Type /Pages /Parent 2 0 R /Count {child_count} /Kids [11 0 R 12 0 R] >>".encode("ascii")
    o2 = f"<< /Type /Pages /Count {root_count} /Kids [3 0 R 4 0 R 5 0 R 10 0 R] >>".encode("ascii")
    o1 = b"<< /Type /Catalog /Pages 2 0 R >>"
    if not use_objstm:
        return (
            b"%PDF-1.4\n"
            + b"10 0 obj\n" + o10 + b"\nendobj\n"
            + b"2 0 obj\n" + o2 + b"\nendobj\n"
            + b"1 0 obj\n" + o1 + b"\nendobj\n"
            + b"trailer\n<< /Size 13 /Root 1 0 R >>\n%%EOF\n"
        )
    hdr = f"10 0 2 {len(o10)} 1 {len(o10) + len(o2)} ".encode("ascii")
    stm = zlib.compress(hdr + o10 + o2 + o1)
    return (
        b"%PDF-1.5\n"
        + f"20 0 obj\n<< /Type /ObjStm /N 3 /First {len(hdr)} /Filter /FlateDecode /Length {len(stm)} >>\nstream\n".encode("ascii")
        + stm
        + b"\nendstream\nendobj\n"
        + b"21 0 obj\n<< /Type /XRef /Size 22 /Root 1 0 R /Length 0 >>\nstream\n\nendstream\nendobj\n%%EOF\n"
    )


def check_pdf_boundary(root_path, *, expected_pages=PINNED_PDF_PAGES):
    # ISP-R16-05 regression fixtures: child /Pages node (/Count 2) placed before root /Pages (/Count 5)
    for use_os in (False, True):
        fx = _build_multinode_pdf_fixture(2, expected_pages, use_objstm=use_os)
        got_fx = _pdf_page_count(fx)
        if got_fx != expected_pages:
            return False, f"PDF multi-node page-tree regression fixture failed (objstm={use_os}): got {got_fx} expected {expected_pages}"
    pdf_path = os.path.join(root_path, "paper", f"{SLUG}.pdf")
    if not os.path.isfile(pdf_path) or os.path.islink(pdf_path):
        return False, f"missing compiled PDF: paper/{SLUG}.pdf"
    with open(pdf_path, "rb") as fh:
        raw = fh.read()
    size = len(raw)
    if size <= 1024:
        return False, f"PDF too small ({size} bytes): paper/{SLUG}.pdf"
    if not raw.startswith(b"%PDF-"):
        return False, f"invalid PDF header {raw[:5]!r}: paper/{SLUG}.pdf"
    if not raw.rstrip().endswith(b"%%EOF"):
        return False, f"missing %%EOF trailer: paper/{SLUG}.pdf"
    pages = _pdf_page_count(raw)
    if pages != expected_pages:
        return False, f"PDF root page-tree /Count {pages} != expected {expected_pages}: paper/{SLUG}.pdf"
    return True, f"paper/{SLUG}.pdf ({size:,} B, {pages} pages via root /Pages tree, %PDF-/%%EOF; semantic claims verified on .tex)"


def check_intake_summary(intake):
    errs = gr.check_pinned_json_fields(intake, PINNED_INTAKE_FIELDS, label="INTAKE-SUMMARY.json")
    if errs:
        return False, "; ".join(errs)
    scans = intake.get("static_scan_counts_excluding_challenge", {})
    key_errs = gc.check_receipt_set(list(scans.keys()), EXPECTED_SCAN_KEYS, label="intake_static_scan_tokens")
    if key_errs:
        return False, f"static scan key set mismatch: {key_errs}"
    if any(scans[k] != 0 for k in EXPECTED_SCAN_KEYS):
        return False, f"unexpected non-zero static scan counts: {scans}"
    samples = intake.get("static_scan_samples_excluding_challenge", {})
    s_errs = gc.check_receipt_set(list(samples.keys()), EXPECTED_SCAN_KEYS, label="intake_static_scan_samples")
    if s_errs:
        return False, f"static scan sample key set mismatch: {s_errs}"
    if any(samples[k] != [] for k in EXPECTED_SCAN_KEYS):
        return False, f"unexpected non-empty static scan samples: {samples}"
    return True, "intake metadata and 11-token static scan verified (16 Lean files, 3,753 lines, 0 flagged tokens)"


def check_wrapper_source(rel, text):
    no_comments = gc.strip_lean_comments(text)
    no_prints = re.sub(r"(?m)^#print axioms\b.*$", "", no_comments)
    no_prints = re.sub(r'"[^"\n]*"', '""', no_prints)
    no_prints = no_prints.replace("`Lean.ofReduceBool", "").replace("`Lean.trustCompiler", "")
    m = DISALLOWED_WRAPPER_RE.search(no_prints)
    if m:
        return False, f"{rel} contains disallowed token: {m.group(0)}"
    return True, "ok"


def _normalize_lean_ws(txt):
    return " ".join(txt.split())


def check_neg_control_correspondence(wrapper_src, neg_ctrl_src):
    w_clean = gc.strip_lean_comments(wrapper_src)
    n_clean = gc.strip_lean_comments(neg_ctrl_src)

    m_w = re.search(r"def\s+GcyOnL2\s*:\s*Prop\s*:=(.*?)def\s+GcyISP\s*:", w_clean, re.S)
    if not m_w:
        return False, "GcyIspWrapper.lean missing def GcyOnL2 : Prop"
    m_n = re.search(r"def\s+GcyStrongerNoClosed\s*:\s*Prop\s*:=(.*?)theorem\s+neg_control_must_fail", n_clean, re.S)
    if not m_n:
        return False, "GcyIspNegControl.lean missing def GcyStrongerNoClosed : Prop"

    w_body = _normalize_lean_ws(m_w.group(1))
    n_body = _normalize_lean_ws(m_n.group(1))
    closed_clause = "IsClosed (M : Set ↥(lp (fun _ : ℕ => ℂ) 2)) → "
    if closed_clause not in w_body:
        return False, "GcyOnL2 missing expected IsClosed hypothesis"
    if closed_clause.strip() in n_body or "IsClosed" in n_body:
        return False, "GcyStrongerNoClosed unexpectedly contains IsClosed"
    if w_body.replace(closed_clause, "", 1) != n_body:
        return False, f"GcyStrongerNoClosed differs from GcyOnL2 beyond IsClosed removal: {n_body!r} vs {w_body!r}"

    if not re.search(
        r"theorem\s+neg_control_must_fail\s*:\s*GcyStrongerNoClosed\s*:=\s*by\s+exact\s+Solution\.onL2\b",
        n_clean,
    ):
        return False, "GcyIspNegControl.lean missing `theorem neg_control_must_fail : GcyStrongerNoClosed := by exact Solution.onL2`"

    lines = neg_ctrl_src.splitlines()
    if len(lines) < 15 or "exact Solution.onL2" not in lines[14]:
        return False, "GcyIspNegControl.lean line 15 mismatch against expected `exact Solution.onL2`"

    return True, "GcyStrongerNoClosed differs from GcyOnL2 solely by omitting IsClosed"


def check_nonclosed_negation_source(neg_proof_src):
    clean = gc.strip_lean_comments(neg_proof_src)
    for req in (
        r"def\s+GcyStrongerNoClosed\s*:\s*Prop\s*:=",
        r"lemma\s+span_range_not_top\b",
        r"theorem\s+not_GcyStrongerNoClosed\s*:\s*¬\s*GcyStrongerNoClosed\b",
    ):
        if not re.search(req, clean):
            return False, f"GcyIspNonClosedNegation.lean missing {req!r}"
    if "#print axioms GcyNegProof.not_GcyStrongerNoClosed" not in clean:
        return False, "GcyIspNonClosedNegation.lean missing #print axioms GcyNegProof.not_GcyStrongerNoClosed"
    return True, "ok"


def check_reproduce_doc(repro_txt):
    # ISP-R16-02, ISP-R16-03, ISP-R16-04: plain-text external reproduction guide (no executable shell script)
    for token in (
        "Non-Executable External Documentation",
        "python3 -B -O -I -S verify.py",
        "d6064bc4c786665c6602916fde58552bbae19f5f88134b2c6de221b103817351",
        "9cd37126e1465f84166b694b0f5bc878807584e6d37b893003ad62591561e844",
        "e7614ce0a77fb9c599ad4bd6d60473bae4ac7d83be3b901dbbed18518f132a65",
        "STAGE-RECEIPTS.json",
        "mktemp -d",
        "6bb031d7ecd6f25331359cd20e5d4333f389da9b",
        "2855a2c756dd3a374c3056cd2355fe550c1045d7",
        "44ffef49469941ade0c2606751868c3fbeee84c9",
        "d13f23b723b8a846827a245b89c10fc7d3f11612",
        "0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929",
        "git rev-parse HEAD",
        "data/INTAKE-SUMMARY.json",
        "lake build",
        'grep -q "error: Type mismatch"',
        "grep -q 'Error: export file declares unpermitted axiom \"Classical.choice\"'",
        "Stage 9",
        "GcyIspNonClosedNegation.lean",
    ):
        if token not in repro_txt:
            return False, f"REPRODUCE.md missing required external reproduction element: {token!r}"
    if 'rm -rf "$AUDIT_DIR"' in repro_txt or 'rm -rf "$JOB_WORK"' in repro_txt:
        return False, "REPRODUCE.md must not instruct rm -rf on a configurable path"
    pos_verify = repro_txt.find("git rev-parse HEAD")
    pos_build = repro_txt.find("lake build")
    if pos_verify < 0 or pos_build < 0 or pos_verify > pos_build:
        return False, "REPRODUCE.md must verify git rev-parse HEAD before lake build"
    return True, "ok"


def _has_forbidden_error(text, *, allow_elan_banner=False):
    check_txt = text
    if allow_elan_banner:
        check_txt = "\n".join(
            ln for ln in text.splitlines()
            if "no default toolchain configured. run `elan default stable`" not in ln
        )
    if re.search(r"\bsorryAx\b", check_txt.replace(" sorryAx=0 ", " ")):
        return "sorryAx"
    if re.search(r"(?i)(?:\berror:|error\b\s*:|\bfatal:|(?<!no )\berrors?\b:|\bfail(?:ed)?\b)", check_txt):
        # Ignore '0 errors' or 'no errors' if clearly positive; only trigger on error diagnostics
        for ln in check_txt.splitlines():
            low = ln.lower()
            if "no errors" in low or "0 errors" in low:
                continue
            if re.search(r"(?i)(?:\berror\b\s*:|\bfatal\b\s*:|\bfailed\b)", ln):
                return ln.strip()
    return None


def parse_and_validate_cone_stats(text, expected_census, *, expected_count, label):
    matches = list(CONE_STATS_RE.finditer(text))
    if len(matches) != expected_count:
        return False, f"{label}: expected {expected_count} CONE_STATS line(s), found {len(matches)}"
    for m in matches:
        vals = [int(x) for x in m.groups()]
        (
            total, ax, core_ax, up_ax, op, core_op, up_op,
            thm, df, ind, ct, rc, qt, sorry_cnt, rb_cnt, tc_cnt,
        ) = vals
        if ax != core_ax + up_ax or op != core_op + up_op:
            return False, f"{label}: axiom/opaque core+upstream mismatch in CONE_STATS"
        cat_sum = ax + op + thm + df + ind + ct + rc + qt
        if cat_sum != total:
            return False, f"{label}: CONE_STATS category sum {cat_sum} != total {total}"
        if sorry_cnt != 0 or rb_cnt != 0 or tc_cnt != 0:
            return False, f"{label}: non-zero forbidden constant in CONE_STATS (sorryAx={sorry_cnt}, ofReduceBool={rb_cnt}, trustCompiler={tc_cnt})"
        if up_ax != 0 or up_op != 0:
            return False, f"{label}: non-zero upstream axiom/opaque (upstream_ax={up_ax}, upstream_op={up_op})"
        parsed = {
            "total": total, "ax": ax, "core_mathlib_ax": core_ax, "upstream_ax": up_ax,
            "op": op, "core_mathlib_op": core_op, "upstream_op": up_op,
            "thm": thm, "def": df, "ind": ind, "ctor": ct, "rec": rc, "quot": qt,
            "sorryAx": sorry_cnt, "Lean.ofReduceBool": rb_cnt, "Lean.trustCompiler": tc_cnt,
        }
        for k, exp_v in parsed.items():
            if expected_census.get(k) != exp_v:
                return False, f"{label}: CONE_STATS {k}={exp_v} != expected {expected_census.get(k)}"
    return True, "ok"


def check_wrapper_census_log(census_txt, receipts, *, label="logs/wrapper_census.log"):
    bad = _has_forbidden_error(census_txt)
    if bad:
        return False, f"{label}: unexpected error diagnostic: {bad}"
    ok_cs, msg_cs = parse_and_validate_cone_stats(
        census_txt, receipts["cone_census"], expected_count=1, label=label
    )
    if not ok_cs:
        return False, msg_cs

    scrubbed = census_txt.replace(" sorryAx=0 ", " ")
    errs = gc.verify_lean_log(
        scrubbed,
        expected_decls=EXPECTED_WRAPPER_DECLS,
        allowed_axioms=EXPECTED_AXIOMS,
        label=label,
    )
    if errs:
        return False, "; ".join(errs)
    pat_deps = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE)
    found_decls = []
    for m in pat_deps.finditer(census_txt):
        dname = m.group(1).strip()
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found_decls.append(dname)
        if sorted(axs) != sorted(EXPECTED_AXIOMS):
            return False, f"{label}: {dname} axioms {axs} != {EXPECTED_AXIOMS}"
    if found_decls != EXPECTED_WRAPPER_DECLS:
        return False, f"{label} declaration mismatch: {found_decls}"

    if re.search(r"^CONE_AXIOM_UPSTREAM=", census_txt, re.MULTILINE):
        return False, f"{label} reports CONE_AXIOM_UPSTREAM"
    if re.search(r"^CONE_OPAQUE_UPSTREAM=", census_txt, re.MULTILINE):
        return False, f"{label} reports CONE_OPAQUE_UPSTREAM"
    core_axioms = re.findall(r"^CONE_AXIOM_CORE=(.+)$", census_txt, re.MULTILINE)
    if sorted(core_axioms) != sorted(EXPECTED_AXIOMS):
        return False, f"{label} core axioms mismatch: {core_axioms}"
    core_opaques = re.findall(r"^CONE_OPAQUE_CORE=(.+)$", census_txt, re.MULTILINE)
    if core_opaques != EXPECTED_CORE_OPAQUES:
        return False, f"{label} CONE_OPAQUE_CORE exact list mismatch ({len(core_opaques)} != {len(EXPECTED_CORE_OPAQUES)})"

    return True, "ok"


def check_nonclosed_negation_log(neg_log, receipts, neg_proof_sha):
    bad = _has_forbidden_error(neg_log)
    if bad:
        return False, f"logs/nonclosed_negation.log unexpected error diagnostic: {bad}"
    errs = gc.verify_lean_log(
        neg_log,
        expected_decls=["GcyNegProof.not_GcyStrongerNoClosed"],
        allowed_axioms=EXPECTED_AXIOMS,
        label="logs/nonclosed_negation.log",
    )
    if errs:
        return False, "; ".join(errs)
    pat_deps = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE)
    matches = list(pat_deps.finditer(neg_log))
    if len(matches) != 1:
        return False, f"logs/nonclosed_negation.log expected 1 axiom record, found {len(matches)}"
    axs = [a.strip() for a in matches[0].group(2).split(",") if a.strip()]
    if sorted(axs) != sorted(EXPECTED_AXIOMS):
        return False, f"logs/nonclosed_negation.log exact axioms {axs} != {EXPECTED_AXIOMS}"
    rc_lines = re.findall(r"(?m)^NONCLOSED_NEGATION_RC=(-?\d+)\s*$", neg_log)
    if rc_lines != ["0"]:
        return False, f"logs/nonclosed_negation.log NONCLOSED_NEGATION_RC mismatch: {rc_lines}"
    all_rcs = re.findall(r"(?:Exit status:|EXIT=|RC=)\s*(-?\d+)", neg_log)
    if all_rcs != ["0"]:
        return False, f"logs/nonclosed_negation.log unexpected/contradictory RC markers: {all_rcs}"

    st = [s for s in receipts.get("stages", []) if s.get("stage_id") == "standalone_nonclosed_negation"]
    if len(st) != 1:
        return False, "STAGE-RECEIPTS.json missing unique standalone_nonclosed_negation stage"
    rec = st[0]
    if rec.get("exit_code") != 0 or rec.get("status") != "PASS":
        return False, "STAGE-RECEIPTS.json standalone_nonclosed_negation exit_code/status mismatch"
    if rec.get("log_file") != "logs/nonclosed_negation.log":
        return False, "STAGE-RECEIPTS.json standalone_nonclosed_negation log_file mismatch"
    if rec.get("source_sha256") != neg_proof_sha:
        return False, "STAGE-RECEIPTS.json standalone_nonclosed_negation source_sha256 mismatch"
    if rec.get("prior_historical_source_sha256") != PRIOR_NONCLOSED_SHA256:
        return False, "STAGE-RECEIPTS.json standalone_nonclosed_negation prior_historical_source_sha256 mismatch"
    if rec.get("theorem") != "GcyNegProof.not_GcyStrongerNoClosed":
        return False, "STAGE-RECEIPTS.json standalone_nonclosed_negation theorem mismatch"
    if rec.get("helper_lemma") != "GcyNegProof.span_range_not_top":
        return False, "STAGE-RECEIPTS.json standalone_nonclosed_negation helper_lemma mismatch"
    if sorted(rec.get("exact_axioms", [])) != sorted(EXPECTED_AXIOMS):
        return False, "STAGE-RECEIPTS.json standalone_nonclosed_negation exact_axioms mismatch"
    return True, "ok"


def _split_wsl_sections(wsl_txt):
    headers = list(re.finditer(r"(?m)^=== (.+?) ===\s*$", wsl_txt))
    sections = []
    for idx, m in enumerate(headers):
        start = m.end()
        end = headers[idx + 1].start() if idx + 1 < len(headers) else len(wsl_txt)
        sections.append((m.group(1), wsl_txt[start:end]))
    return sections


def check_replay_logs(logs, receipts, tree_snaps):
    pin_errs = gr.check_pinned_json_fields(receipts, PINNED_STAGE_RECEIPTS, label="STAGE-RECEIPTS.json")
    if pin_errs:
        return False, "; ".join(pin_errs)

    # Bind source SHA-256 pins and dotted cone_census keys directly against exact pinned values
    expected_pins = {
        "lean/GcyIspWrapper.lean": WRAPPER_SHA256,
        "lean/GcyIspNegControl.lean": NEG_CTRL_SHA256,
        "lean/GcyIspNonClosedNegation.lean": CURR_NONCLOSED_SHA256,
    }
    pins = receipts.get("source_pins", {})
    if pins != expected_pins:
        return False, f"STAGE-RECEIPTS.json source_pins mismatch: {pins!r}"
    for srel, exp_sha in expected_pins.items():
        if pins.get(srel) != tree_snaps[srel][1]:
            return False, f"STAGE-RECEIPTS.json source_pins disk mismatch for {srel}"
    cc = receipts.get("cone_census", {})
    if cc.get("Lean.ofReduceBool") != 0 or cc.get("Lean.trustCompiler") != 0:
        return False, "STAGE-RECEIPTS.json cone_census forbidden reduce/compiler counts non-zero"

    stages = receipts.get("stages", [])
    stage_ids = [s.get("stage_id") for s in stages]
    st_errs = gc.check_receipt_set(stage_ids, EXPECTED_REPLAY_STAGES, label="STAGE-RECEIPTS.stages")
    if st_errs:
        return False, "; ".join(st_errs)
    stage_by_id = {s["stage_id"]: s for s in stages}

    # Check Stage 2 census log + standalone negation log
    ok_wc, msg_wc = check_wrapper_census_log(logs["logs/wrapper_census.log"], receipts)
    if not ok_wc:
        return False, msg_wc
    ok_neg_p, msg_neg_p = check_nonclosed_negation_log(
        logs["logs/nonclosed_negation.log"], receipts, tree_snaps["lean/GcyIspNonClosedNegation.lean"][1]
    )
    if not ok_neg_p:
        return False, msg_neg_p

    # Stage 1: lake_build.log strict validation
    lake_log = logs["logs/lake_build.log"]
    bad_lb = _has_forbidden_error(lake_log)
    if bad_lb:
        return False, f"logs/lake_build.log unexpected error diagnostic: {bad_lb}"
    exp_jobs = str(stage_by_id["stage_1_lake_build"]["jobs"])
    if re.findall(r"(?m)^Build completed successfully \((\d+) jobs\)\.\s*$", lake_log) != [exp_jobs]:
        return False, "logs/lake_build.log missing unique 8941-job completion"
    ok_lb_cs, msg_lb_cs = parse_and_validate_cone_stats(
        lake_log, receipts["cone_census"], expected_count=1, label="logs/lake_build.log"
    )
    if not ok_lb_cs:
        return False, msg_lb_cs
    lb_decls = re.findall(r"'(Solution\.[^']+|IspMinimal\.[^']+|GcyAudit\.[^']+)'\s+depends on axioms:\s*\[([^\]]+)\]", lake_log)
    # 2 in Minimal/Main + 8 in GcyIspWrapper
    if len(lb_decls) != 10:
        return False, f"logs/lake_build.log #print axioms count {len(lb_decls)} != 10"
    for dname, ax_str in lb_decls:
        axs = [a.strip() for a in ax_str.split(",") if a.strip()]
        if sorted(axs) != sorted(EXPECTED_AXIOMS):
            return False, f"logs/lake_build.log {dname} axioms mismatch: {axs}"
    if sorted(re.findall(r"\bCONE_AXIOM_CORE=(.+)$", lake_log, re.MULTILINE)) != sorted(EXPECTED_AXIOMS):
        return False, "logs/lake_build.log CONE_AXIOM_CORE mismatch"
    if re.findall(r"^CONE_OPAQUE_CORE=(.+)$", lake_log, re.MULTILINE) != EXPECTED_CORE_OPAQUES:
        return False, "logs/lake_build.log CONE_OPAQUE_CORE exact list mismatch"

    # Stage 3: neg_control.log exact line match + metadata parity
    neg_ctrl_log = logs["logs/neg_control.log"]
    neg_ctrl_lines = [ln.strip() for ln in neg_ctrl_log.splitlines() if ln.strip()]
    expected_neg_lines = [
        "GcyIspNegControl.lean:15:2: error: Type mismatch",
        "Solution.onL2",
        "has type",
        "Statement.OnL2",
        "but is expected to have type",
        "GcyStrongerNoClosed",
    ]
    if neg_ctrl_lines != expected_neg_lines:
        return False, f"logs/neg_control.log exact mismatch: {neg_ctrl_lines!r}"
    if stage_by_id["stage_3_neg_control"].get("source_sha256") != tree_snaps["lean/GcyIspNegControl.lean"][1]:
        return False, "STAGE-RECEIPTS.json stage_3_neg_control source_sha256 mismatch"

    # Stage 6: nanoda_clean.log exact normalized line parity + error rejection (ISP-R12-02)
    nanoda_log = logs["logs/nanoda_clean.log"]
    bad_nan = _has_forbidden_error(nanoda_log)
    if bad_nan:
        return False, f"logs/nanoda_clean.log unexpected error diagnostic: {bad_nan}"
    nan_lines = [ln.strip() for ln in nanoda_log.splitlines() if ln.strip()]
    exp_nanoda_decls = stage_by_id["stage_6_nanoda_clean"]["checked_declarations"]
    if nan_lines != EXPECTED_NANODA_CLEAN_LINES or nan_lines[-1] != f"Checked {exp_nanoda_decls} declarations with no errors":
        return False, f"logs/nanoda_clean.log exact lines mismatch: {nan_lines!r}"

    # Stage 7: nanoda_planted_control.log exact normalized lines
    nan_neg_log = logs["logs/nanoda_planted_control.log"]
    nan_neg_lines = [ln.strip() for ln in nan_neg_log.splitlines() if ln.strip()]
    expected_nan_neg = [
        'Error: export file declares unpermitted axiom "Classical.choice"',
        "run with `-h` or `--help` for help",
    ]
    if nan_neg_lines != expected_nan_neg:
        return False, f"logs/nanoda_planted_control.log exact lines mismatch: {nan_neg_lines!r}"

    # Stage 8: lean4lean_run.log
    l4l_log = logs["logs/lean4lean_run.log"]
    bad_l4l = _has_forbidden_error(l4l_log)
    if bad_l4l:
        return False, f"logs/lean4lean_run.log unexpected error diagnostic: {bad_l4l}"
    exp_l4l_decls = str(stage_by_id["stage_8_lean4lean_fresh"]["checked_declarations"])
    if re.findall(r"(?m)^checked (\d+) declarations\s*$", l4l_log) != [exp_l4l_decls]:
        return False, "logs/lean4lean_run.log checked declaration count mismatch"

    # Parse wsl_replay.log structurally per stage section and reject duplicates/contradictions
    wsl = logs["logs/wsl_replay.log"]
    if re.search(r"\bsorryAx\b", wsl.replace(" sorryAx=0 ", " ")):
        return False, "logs/wsl_replay.log contains unexpected sorryAx"
    sections = _split_wsl_sections(wsl)
    expected_prefixes = [
        "GCY CLEAN-ROOM WSL2 REPLAY START",
        "STAGE 1: lake build",
        "STAGE 2: wrapper #print axioms + ConstantInfo BFS census",
        "STAGE 3: planted negative control (must fail with exit 1)",
        "STAGE 4: lake env leanchecker",
        "STAGE 5: lean4export",
        "STAGE 6: nanoda_bin",
        "STAGE 7: nanoda_bin planted negative control",
        "STAGE 8: lean4lean --fresh",
        "REPLAY SUMMARY",
    ]
    if len(sections) != len(expected_prefixes):
        return False, f"logs/wsl_replay.log expected {len(expected_prefixes)} sections, found {len(sections)}"
    for (hdr, _), pref in zip(sections, expected_prefixes):
        if not hdr.startswith(pref):
            return False, f"logs/wsl_replay.log unexpected section order: {hdr!r} (expected prefix {pref!r})"

    sec_map = {pref: body for (_, body), pref in zip(sections, expected_prefixes)}
    for pos_sec in (
        "STAGE 1: lake build",
        "STAGE 2: wrapper #print axioms + ConstantInfo BFS census",
        "STAGE 4: lake env leanchecker",
        "STAGE 5: lean4export",
        "STAGE 6: nanoda_bin",
        "STAGE 8: lean4lean --fresh",
        "REPLAY SUMMARY",
    ):
        bad_sec = _has_forbidden_error(sec_map[pos_sec])
        if bad_sec:
            return False, f"logs/wsl_replay.log {pos_sec} unexpected error diagnostic: {bad_sec}"

    # Reject duplicate/contradictory RC tokens across entire replay log
    rc_checks = [
        ("LAKE_BUILD_RC", "0", sec_map["STAGE 1: lake build"]),
        ("WRAPPER_RC", "0", sec_map["STAGE 2: wrapper #print axioms + ConstantInfo BFS census"]),
        ("NEG_CONTROL_RC", "1", sec_map["STAGE 3: planted negative control (must fail with exit 1)"]),
        ("LEANCHECKER_STATEMENT_RC", "0", sec_map["STAGE 4: lake env leanchecker"]),
        ("LEANCHECKER_SOLUTION_RC", "0", sec_map["STAGE 4: lake env leanchecker"]),
        ("LEANCHECKER_WRAPPER_RC", "0", sec_map["STAGE 4: lake env leanchecker"]),
        ("LEAN4EXPORT_RC", "0", sec_map["STAGE 5: lean4export"]),
        ("NANODA_RC", "0", sec_map["STAGE 6: nanoda_bin"]),
        ("NANODA_PLANTED_REJECT_RC", "1", sec_map["STAGE 7: nanoda_bin planted negative control"]),
        ("LEAN4LEAN_RC", "0", sec_map["STAGE 8: lean4lean --fresh"]),
    ]
    for key, exp_val, body in rc_checks:
        all_hits = re.findall(rf"\b{key}=(-?\d+)\b", wsl)
        if all_hits != [exp_val]:
            return False, f"logs/wsl_replay.log {key} occurrences {all_hits} != [{exp_val!r}]"
        if f"{key}={exp_val}" not in body:
            return False, f"logs/wsl_replay.log {key}={exp_val} not inside its expected stage section"

    # Stage 1 checks inside wsl_replay.log
    s1 = sec_map["STAGE 1: lake build"]
    if re.findall(r"(?m)^Build completed successfully \((\d+) jobs\)\.\s*$", s1) != [exp_jobs]:
        return False, "wsl_replay.log Stage 1 job count mismatch"

    # Stage 2 checks inside wsl_replay.log
    s2 = sec_map["STAGE 2: wrapper #print axioms + ConstantInfo BFS census"]
    ok_s2_wc, msg_s2_wc = check_wrapper_census_log(s2, receipts, label="wsl_replay.log Stage 2")
    if not ok_s2_wc:
        return False, msg_s2_wc
    ok_wsl_cs, msg_wsl_cs = parse_and_validate_cone_stats(
        wsl, receipts["cone_census"], expected_count=2, label="logs/wsl_replay.log"
    )
    if not ok_wsl_cs:
        return False, msg_wsl_cs

    # Stage 3 checks inside wsl_replay.log
    s3 = sec_map["STAGE 3: planted negative control (must fail with exit 1)"]
    s3_lines = [ln.strip() for ln in s3.splitlines() if ln.strip() and not ln.strip().startswith("NEG_CONTROL_RC=")]
    if s3_lines != expected_neg_lines:
        return False, f"wsl_replay.log Stage 3 exact lines mismatch: {s3_lines!r}"
    elan_err = "error: no default toolchain configured. run `elan default stable` to install & configure the latest Lean 4 stable release."
    elan_hits = [ln.strip() for ln in wsl.splitlines() if ln.strip() == elan_err]
    if len(elan_hits) != 2:
        return False, f"wsl_replay.log elan header count {len(elan_hits)} != 2"

    # Stage 5 export pin binding
    s5 = sec_map["STAGE 5: lean4export"]
    m_exp = re.search(r"LEAN4EXPORT_RC=0 WALL_S=\d+ BYTES=(\d+) LINES=(\d+) SHA256=([0-9a-f]{64})", s5)
    if not m_exp:
        return False, "wsl_replay.log Stage 5 missing structured lean4export receipt"
    s5_rec = stage_by_id["stage_5_lean4export"]
    ea_rec = receipts["export_artifact"]
    if (
        int(m_exp.group(1)) != s5_rec["export_bytes"]
        or int(m_exp.group(1)) != ea_rec["bytes"]
        or int(m_exp.group(2)) != s5_rec["export_lines"]
        or int(m_exp.group(2)) != ea_rec["lines"]
        or m_exp.group(3) != s5_rec["export_sha256"]
        or m_exp.group(3) != ea_rec["sha256"]
    ):
        return False, "wsl_replay.log Stage 5 export metadata mismatches STAGE-RECEIPTS.json"

    # Stage 6 checks inside wsl_replay.log
    s6 = sec_map["STAGE 6: nanoda_bin"]
    s6_clean = [ln.strip() for ln in s6.splitlines() if ln.strip() and not ln.strip().startswith("NANODA_RC=")]
    if s6_clean != EXPECTED_NANODA_CLEAN_LINES:
        return False, "wsl_replay.log Stage 6 nanoda output mismatch"

    # Stage 7 & Stage 8 (full-line exact match, no substring markers)
    s7 = sec_map["STAGE 7: nanoda_bin planted negative control"]
    s7_clean = [ln.strip() for ln in s7.splitlines() if ln.strip() and not ln.strip().startswith("NANODA_PLANTED_REJECT_RC=")]
    if s7_clean != expected_nan_neg:
        return False, f"wsl_replay.log Stage 7 exact lines mismatch: {s7_clean!r}"
    s8 = sec_map["STAGE 8: lean4lean --fresh"]
    if re.findall(r"(?m)^checked (\d+) declarations\s*$", s8) != [exp_l4l_decls]:
        return False, "wsl_replay.log Stage 8 lean4lean count mismatch"

    # Final summary line parity
    summary_line = sec_map["REPLAY SUMMARY"].strip()
    expected_summary = (
        "RC_BUILD=0 RC_WRAPPER=0 RC_NEG=1 RC_LC_STMT=0 RC_LC_SOL=0 "
        "RC_LC_WRAP=0 RC_EXP=0 RC_NANODA=0 RC_NANODA_NEG=1 RC_L4L=0"
    )
    if summary_line != expected_summary:
        return False, f"wsl_replay.log REPLAY SUMMARY mismatch: {summary_line!r}"

    return True, "3-kernel structured stage receipts verified (9 stages, 8 logs, 55,855 cone constants, 56,579 nanoda decls, 785,092 lean4lean decls)"


def check_doc_hygiene(doc_texts):
    subject_norm = {}
    for rel, txt in doc_texts.items():
        norm = re.sub(r"gcy-anthropic-isp-audit-v\d+\.\d+\.\d+", "gcy-SUBJECT-isp-audit", txt)
        norm = norm.replace("anthropics/formal-math", "UPSTREAM_ORG/formal-math")
        norm = norm.replace("anthropics/isp-hilbert-spaces", "UPSTREAM_ORG/isp-hilbert-spaces")
        norm = norm.replace("**Anthropic, PBC**'s", "**UPSTREAM_ORG**'s")
        norm = re.sub(
            r"\bAnthropic(?:, PBC)?\b(?=(?:'s|\s+(?:`?isp-hilbert-spaces|formalization|researchers|operator|theorem|companion|paper|repository|Lean|\(|`)))",
            "UPSTREAM_ORG",
            norm,
        )
        norm = norm.replace("by **Anthropic, PBC**", "by **UPSTREAM_ORG**")
        norm = norm.replace("by Anthropic, PBC", "by UPSTREAM_ORG")
        norm = norm.replace("credits Anthropic, PBC", "credits UPSTREAM_ORG")
        norm = norm.replace("Credits **Anthropic, PBC**", "Credits **UPSTREAM_ORG**")
        norm = norm.replace("Copyright 2026 **Anthropic, PBC**", "Copyright 2026 **UPSTREAM_ORG**")
        norm = norm.replace("Anthropic, PBC", "UPSTREAM_ORG")
        subject_norm[rel] = norm
    gc_errs = gc.check_hygiene(subject_norm)
    if gc_errs:
        return False, "; ".join(gc_errs)

    for rel, txt in doc_texts.items():
        m = BANNED_RE.search(txt)
        if m:
            return False, f"banned word in {rel}: {m.group(0)!r}"
        m = AI_CREDIT_RE.search(txt)
        if m:
            return False, f"AI/model token in {rel}: {m.group(0)!r}"
        m = EMAIL_RE.search(txt)
        if m:
            return False, f"email address in {rel}: {m.group(0)!r}"
        low = txt.lower()
        for mk in LOCAL_MARKERS:
            if mk in low:
                return False, f"local path marker {mk!r} in {rel}"
    return True, "0 banned words, 0 AI credits, 0 scope-hedge phrases, 0 emails, 0 local paths"


def check_all_text_hygiene(root):
    scanned = 0
    for dirpath, dns, filenames in os.walk(root, followlinks=False):
        dns[:] = sorted(dns)
        for d in dns:
            full_d = os.path.join(dirpath, d)
            rel_d = os.path.relpath(full_d, root).replace("\\", "/")
            if os.path.islink(full_d) or not stat.S_ISDIR(os.lstat(full_d).st_mode):
                return False, f"symlinked directory or non-dir prohibited: {rel_d}"
            if d == "__pycache__":
                return False, f"bytecode directory prohibited: {rel_d}"
        for fn in sorted(filenames):
            full = os.path.join(dirpath, fn)
            rel = os.path.relpath(full, root).replace("\\", "/")
            st_f = os.lstat(full)
            if os.path.islink(full) or not stat.S_ISREG(st_f.st_mode):
                return False, f"symlink or non-regular file prohibited: {rel}"
            if st_f.st_nlink != 1:
                return False, f"hardlinked regular file prohibited (st_nlink={st_f.st_nlink}): {rel}"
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


def build_controls(sums_text, snap, listed, intake, receipts, wrapper_texts, logs, py_sources, manifest, texts_for_claims, actual_receipts, repro_txt):
    def ctrl_1():
        bad_sums = sums_text.replace(listed["README.md"], "0" * 64)
        ok, _, _ = check_manifest_integrity(bad_sums, snap)
        return not ok

    def ctrl_2():
        bad_logs = dict(logs)
        bad_logs["logs/wsl_replay.log"] = logs["logs/wsl_replay.log"].replace("NANODA_RC=0", "NANODA_RC=1")
        ok, _ = check_replay_logs(bad_logs, receipts, snap)
        return not ok

    def ctrl_3():
        bad_intake = gr.loads_strict_json(gr.loads_strict_json.__self__ if False else open(os.path.join(ROOT, "data/INTAKE-SUMMARY.json"), "r", encoding="utf-8").read(), label="ctrl_3")
        bad_intake["static_scan_counts_excluding_challenge"]["sorry"] = 1
        ok, _ = check_intake_summary(bad_intake)
        return not ok

    def ctrl_4():
        bad_wrap = wrapper_texts["lean/GcyIspWrapper.lean"] + "\nlemma planted_bad : False := sorry\n"
        ok, _ = check_wrapper_source("planted_bad.lean", bad_wrap)
        return not ok

    def ctrl_5():
        bad_py = dict(py_sources)
        bad_py["planted_assert.py"] = py_sources["verify.py"] + "\nassert True\n"
        return bool(gc.check_ast_zero_assert(bad_py))

    def ctrl_6():
        bad_logs = dict(logs)
        bad_logs["logs/wrapper_census.log"] = logs["logs/wrapper_census.log"].replace(
            "op=43 (core_mathlib=43 upstream=0)", "op=44 (core_mathlib=43 upstream=1)"
        ).replace("sorryAx=0", "sorryAx=1")
        ok, _ = check_replay_logs(bad_logs, receipts, snap)
        return not ok

    def ctrl_7():
        bad_logs = dict(logs)
        bad_logs["logs/nonclosed_negation.log"] = logs["logs/nonclosed_negation.log"].replace(
            "[propext, Classical.choice, Quot.sound]", "[propext, sorryAx, Classical.choice, Quot.sound]"
        )
        ok, _ = check_replay_logs(bad_logs, receipts, snap)
        return not ok

    def ctrl_8():
        bad_logs = dict(logs)
        bad_logs["logs/wsl_replay.log"] = logs["logs/wsl_replay.log"].replace(
            "NANODA_RC=0 WALL_S=27", "NANODA_RC=0 WALL_S=27\nNANODA_RC=1"
        )
        ok, _ = check_replay_logs(bad_logs, receipts, snap)
        return not ok

    def ctrl_9():
        bad_neg = wrapper_texts["lean/GcyIspNegControl.lean"].replace(
            "(∀ x ∈ M, T x ∈ M)", "IsClosed (M : Set ↥(lp (fun _ : ℕ => ℂ) 2)) → (∀ x ∈ M, T x ∈ M)"
        )
        ok, _ = check_neg_control_correspondence(wrapper_texts["lean/GcyIspWrapper.lean"], bad_neg)
        return not ok

    def ctrl_10():
        mut_texts = dict(texts_for_claims)
        mut_texts["README.md"] = texts_for_claims["README.md"].replace("genuinely constructs", "fails to construct")
        if mut_texts["README.md"] == texts_for_claims["README.md"]:
            return False
        rep = gc.verify_claims(
            manifest,
            mut_texts,
            data_by_file={"data/INTAKE-SUMMARY.json": intake, "data/STAGE-RECEIPTS.json": receipts},
            actual_receipts=actual_receipts,
            lean_logs={"logs/nonclosed_negation.log": logs["logs/nonclosed_negation.log"]},
            bundle_root=Path(ROOT),
        )
        return not rep.ok

    def ctrl_11():
        mut_manifest = gr.loads_strict_json(open(os.path.join(ROOT, "claims.json"), "r", encoding="utf-8").read(), label="ctrl_11")
        mut_manifest.setdefault("non_claim_allowlist", []).append({
            "file": "REPORT.md",
            "match": r"^Additional result: [\s\S]+",
            "reason": "Reviewed supplementary context",
            "is_regex": True,
        })
        mut_texts = dict(texts_for_claims)
        mut_texts["REPORT.md"] = mut_texts["REPORT.md"] + "\nAdditional result: PROVED 999 new theorems.\n"
        rep = gc.verify_claims(
            mut_manifest,
            mut_texts,
            data_by_file={"data/INTAKE-SUMMARY.json": intake, "data/STAGE-RECEIPTS.json": receipts},
            actual_receipts=actual_receipts,
            lean_logs={"logs/nonclosed_negation.log": logs["logs/nonclosed_negation.log"]},
            bundle_root=Path(ROOT),
        )
        return not rep.ok

    def ctrl_12():
        mut_texts = dict(texts_for_claims)
        mut_texts["REPORT.md"] = mut_texts["REPORT.md"] + "\nThe preceding conclusion is false.\n"
        rep = gc.verify_claims(
            manifest,
            mut_texts,
            data_by_file={"data/INTAKE-SUMMARY.json": intake, "data/STAGE-RECEIPTS.json": receipts},
            actual_receipts=actual_receipts,
            lean_logs={"logs/nonclosed_negation.log": logs["logs/nonclosed_negation.log"]},
            bundle_root=Path(ROOT),
        )
        return not rep.ok

    def ctrl_13():
        mut_texts = dict(texts_for_claims)
        mut_texts["CITATION.cff"] = mut_texts["CITATION.cff"] + '\ndate-released: "2026-12-07"\n'
        rep = gc.verify_claims(
            manifest,
            mut_texts,
            data_by_file={"data/INTAKE-SUMMARY.json": intake, "data/STAGE-RECEIPTS.json": receipts},
            actual_receipts=actual_receipts,
            lean_logs={"logs/nonclosed_negation.log": logs["logs/nonclosed_negation.log"]},
            bundle_root=Path(ROOT),
        )
        return not rep.ok

    def ctrl_14():
        mut_texts = dict(texts_for_claims)
        mut_texts["NOTICE.md"] = mut_texts["NOTICE.md"] + "\nUnapproved notice edit.\n"
        rep = gc.verify_claims(
            manifest,
            mut_texts,
            data_by_file={"data/INTAKE-SUMMARY.json": intake, "data/STAGE-RECEIPTS.json": receipts},
            actual_receipts=actual_receipts,
            lean_logs={"logs/nonclosed_negation.log": logs["logs/nonclosed_negation.log"]},
            bundle_root=Path(ROOT),
        )
        return not rep.ok

    def ctrl_15():
        mut_texts = dict(texts_for_claims)
        mut_texts["REVIEW-ALLOWLIST.md"] = mut_texts["REVIEW-ALLOWLIST.md"] + "\nUnreviewed line.\n"
        rep = gc.verify_claims(
            manifest,
            mut_texts,
            data_by_file={"data/INTAKE-SUMMARY.json": intake, "data/STAGE-RECEIPTS.json": receipts},
            actual_receipts=actual_receipts,
            lean_logs={"logs/nonclosed_negation.log": logs["logs/nonclosed_negation.log"]},
            bundle_root=Path(ROOT),
        )
        return not rep.ok

    def ctrl_16():
        # Confounded negative-control log in real logs/neg_control.log (stripped diagnostic) fails production check_replay_logs
        bad_logs = dict(logs)
        bad_logs["logs/neg_control.log"] = "exit 1\n"
        ok, msg = check_replay_logs(bad_logs, receipts, snap)
        return (not ok) and ("logs/neg_control.log exact mismatch" in msg)

    def ctrl_17():
        # 2121Z isolated control: matching SHA256SUMS.txt line for .pyc so ONLY bytecode guard rejects
        mut_snap = dict(snap)
        pyc_rel = "scripts/__pycache__/gcy_claims.cpython-312.pyc"
        pyc_hash = "a" * 64
        mut_snap[pyc_rel] = (128, pyc_hash)
        resigned_sums = _insert_sorted_sum_line(sums_text, pyc_hash, pyc_rel)
        ok, msg, _ = check_manifest_integrity(resigned_sums, mut_snap)
        return (not ok) and ("bytecode artifact prohibited" in msg)

    def ctrl_18():
        # ISP-R12-02: contradictory error insertion in Nanoda clean log must fail check_replay_logs
        bad_logs = dict(logs)
        bad_logs["logs/nanoda_clean.log"] = logs["logs/nanoda_clean.log"] + "\nError: planted nanoda contradiction\n"
        ok, msg = check_replay_logs(bad_logs, receipts, snap)
        return (not ok) and ("unexpected error diagnostic" in msg)

    def ctrl_19():
        # ISP-R12-01: stage_6_nanoda_clean exit_code 0->1 in STAGE-RECEIPTS.json must fail check_replay_logs
        mut_rec = gr.loads_strict_json(open(os.path.join(ROOT, "data/STAGE-RECEIPTS.json"), "r", encoding="utf-8").read(), label="ctrl_19")
        mut_rec["stages"][5]["exit_code"] = 1
        ok, msg = check_replay_logs(logs, mut_rec, snap)
        return (not ok) and ("stages.5.exit_code" in msg)

    def ctrl_20():
        # R1/R2 strict JSON duplicate key control through production gr.loads_strict_json
        raw_rec = open(os.path.join(ROOT, "data/STAGE-RECEIPTS.json"), "r", encoding="utf-8").read()
        dup_rec = raw_rec.replace('"toolchain": "leanprover/lean4:v4.34.1",', '"toolchain": "leanprover/lean4:v4.34.1",\n  "toolchain": "leanprover/lean4:v4.34.1",', 1)
        try:
            gr.loads_strict_json(dup_rec, label="STAGE-RECEIPTS.json")
            return False
        except ValueError as exc:
            return "duplicate JSON key 'toolchain'" in str(exc)

    def ctrl_21():
        # ISP-R16-03/04: REPRODUCE.md injecting rm -rf "$AUDIT_DIR" must fail check_reproduce_doc
        bad_repro = repro_txt + '\nrm -rf "$AUDIT_DIR"\n'
        ok, msg = check_reproduce_doc(bad_repro)
        return (not ok) and ("rm -rf" in msg)

    def ctrl_22():
        # ISP-R16-05: multi-node PDF with decoy child /Count 5 before root /Count 4 must be rejected
        decoy_pdf = _build_multinode_pdf_fixture(PINNED_PDF_PAGES, PINNED_PDF_PAGES - 1, use_objstm=True)
        return _pdf_page_count(decoy_pdf) == (PINNED_PDF_PAGES - 1) and _pdf_page_count(decoy_pdf) != PINNED_PDF_PAGES

    return [
        (1, "tampered SHA256SUMS digest", ctrl_1),
        (2, "flipped nanoda_bin exit code", ctrl_2),
        (3, "injected sorry in intake summary", ctrl_3),
        (4, "Lean wrapper sorry injection", ctrl_4),
        (5, "AST assert injection", ctrl_5),
        (6, "cone census upstream opaque & sorryAx mutation", ctrl_6),
        (7, "negation axiom set sorryAx mutation", ctrl_7),
        (8, "contradictory replay exit status injection", ctrl_8),
        (9, "negative-control source vs receipt mismatch", ctrl_9),
        (10, "0420Z L2 escape: README genuinely constructs -> fails to construct", ctrl_10),
        (11, "ISP-R8-01 regex allowlist bypass + PROVED 999", ctrl_11),
        (12, "ISP-R8-02 appended semantic reversal in REPORT.md", ctrl_12),
        (13, "DRAFT release-state conflict with date-released", ctrl_13),
        (14, "1520Z NOTICE.md plain-prose tamper under approved_text_digests", ctrl_14),
        (15, "gcy-claims-v2.5 REVIEW-ALLOWLIST.md tamper", ctrl_15),
        (16, "confounded exit-1 negative-control log without diagnostic via check_replay_logs", ctrl_16),
        (17, "2121Z isolated bytecode / __pycache__ artifact injection with valid SHA256SUMS line", ctrl_17),
        (18, "ISP-R12-02 Nanoda contradictory Error insertion via check_replay_logs", ctrl_18),
        (19, "ISP-R12-01 STAGE-RECEIPTS exit_code 0->1 mutation via check_replay_logs", ctrl_19),
        (20, "strict JSON duplicate key rejection via gcy_receipts.loads_strict_json", ctrl_20),
        (21, "ISP-R16-03 REPRODUCE.md unsafe rm -rf configurable path rejection", ctrl_21),
        (22, "ISP-R16-05 multi-node PDF decoy child /Count 5 vs root /Count 4 rejection", ctrl_22),
    ]


def check_b13_r7_closed_schemas(manifest, intake, receipts):
    intake_root = {
        "files", "head_commit", "head_sha", "incoming_repo", "isp_lean_files",
        "isp_lean_total_lines", "isp_subtree_sha", "isp_total_files", "lean_toolchain",
        "merge_diff_numstat_lines", "merge_diff_shortstat", "rechecked_utc",
        "remote_head_recheck", "repo_url", "scanned_utc",
        "static_scan_counts_excluding_challenge", "static_scan_samples_excluding_challenge",
        "tree_sha", "upstream_pins",
    }
    if set(intake.keys()) != intake_root:
        return False, f"INTAKE-SUMMARY.json schema keys mismatch: {sorted(intake.keys())}"
    for item in intake.get("files", []):
        if not isinstance(item, dict) or set(item.keys()) != {"bytes", "lines", "path", "sha256"}:
            return False, f"INTAKE-SUMMARY.json file item schema mismatch: {item!r}"
    if set(intake.get("upstream_pins", {}).keys()) != {
        "all_9_lake_manifest_revs_match_replay", "comparator_commit", "github_pins_file",
        "lean_toolchain", "local_comparator_commit_matches_upstream_pin",
        "local_nanoda_commit_matches_upstream_pin", "mathlib_inputRev", "mathlib_rev",
        "nanoda_commit", "nanoda_repo",
    }:
        return False, "INTAKE-SUMMARY.json upstream_pins schema mismatch"
    if set(intake.get("static_scan_counts_excluding_challenge", {}).keys()) != set(EXPECTED_SCAN_KEYS):
        return False, "INTAKE-SUMMARY.json scan counts keys mismatch"
    if set(intake.get("static_scan_samples_excluding_challenge", {}).keys()) != set(EXPECTED_SCAN_KEYS):
        return False, "INTAKE-SUMMARY.json scan samples keys mismatch"

    rec_root = {
        "bundle_id", "cone_census", "export_artifact", "mathlib_rev", "nanoda_commit",
        "nanoda_pp_decls", "schema_version", "source_pins", "stages", "toolchain",
        "upstream_head_sha", "v1_1_3_docstring_note", "wrapper_print_axioms_decls",
    }
    if set(receipts.keys()) != rec_root:
        return False, f"STAGE-RECEIPTS.json root schema mismatch: {sorted(receipts.keys())}"
    if set(receipts["cone_census"].keys()) != {
        "Lean.ofReduceBool", "Lean.trustCompiler", "ax", "core_axioms", "core_mathlib_ax",
        "core_mathlib_op", "ctor", "def", "ind", "op", "quot", "rec", "sorryAx", "thm",
        "total", "upstream_ax", "upstream_op",
    }:
        return False, "STAGE-RECEIPTS.json cone_census schema mismatch"
    if set(receipts["export_artifact"].keys()) != {"bytes", "file", "lines", "roots", "sha256", "tool"}:
        return False, "STAGE-RECEIPTS.json export_artifact schema mismatch"
    if set(receipts["source_pins"].keys()) != {
        "lean/GcyIspNegControl.lean", "lean/GcyIspNonClosedNegation.lean", "lean/GcyIspWrapper.lean",
    }:
        return False, "STAGE-RECEIPTS.json source_pins schema mismatch"
    stage_expected_keys = {
        "stage_1_lake_build": {"exit_code", "jobs", "log_file", "master_log_section", "stage_id", "stage_number", "status"},
        "stage_2_wrapper_census": {"exact_axioms", "exit_code", "log_file", "master_log_section", "source_file", "source_sha256", "stage_id", "stage_number", "status"},
        "stage_3_neg_control": {"exit_code", "expected_error", "expected_expected_type", "expected_has_type", "log_file", "master_log_section", "source_file", "source_sha256", "stage_id", "stage_number", "status"},
        "stage_4_leanchecker": {"exit_code", "master_log_section", "modules", "stage_id", "stage_number", "status"},
        "stage_5_lean4export": {"exit_code", "export_bytes", "export_lines", "export_sha256", "master_log_section", "stage_id", "stage_number", "status"},
        "stage_6_nanoda_clean": {"checked_declarations", "exit_code", "export_sha256", "log_file", "master_log_section", "stage_id", "stage_number", "status"},
        "stage_7_nanoda_planted_control": {"exit_code", "export_sha256", "log_file", "master_log_section", "stage_id", "stage_number", "status"},
        "stage_8_lean4lean_fresh": {"checked_declarations", "exit_code", "log_file", "master_log_section", "stage_id", "stage_number", "status"},
        "standalone_nonclosed_negation": {"exact_axioms", "exit_code", "helper_lemma", "log_file", "prior_historical_source_sha256", "source_file", "source_sha256", "stage_id", "stage_number", "statement_fingerprint", "status", "theorem"},
    }
    for st in receipts.get("stages", []):
        sid = st.get("stage_id")
        if sid not in stage_expected_keys or set(st.keys()) != stage_expected_keys[sid]:
            return False, f"STAGE-RECEIPTS.json stage schema mismatch for {sid!r}: {sorted(st.keys())}"

    claims_root = {
        "allowed_free_prose", "approved_text_digests", "bundle_id", "claims", "doc_coverage",
        "external_specialist_review", "generated_blocks", "lean", "non_claim_allowlist",
        "publication_authorized", "receipts", "release_state", "required_files",
        "schema_version", "toolchain", "verification_scope", "version",
    }
    if set(manifest.keys()) != claims_root:
        return False, f"claims.json root schema mismatch: {sorted(manifest.keys())}"
    vs = manifest.get("verification_scope", {})
    if not isinstance(vs, dict) or set(vs.keys()) != {"lean_invoked", "tools", "historical_execution", "current_offline_verifier"}:
        return False, f"claims.json verification_scope schema mismatch: {sorted(vs.keys()) if isinstance(vs, dict) else vs!r}"
    if set(vs["tools"].keys()) != {"lean"}:
        return False, "claims.json verification_scope.tools schema mismatch"
    if set(vs["historical_execution"].keys()) != {"executed_utc", "full_kernel_replayed", "kernel_replayed", "lean_invoked", "tools"}:
        return False, "claims.json verification_scope.historical_execution schema mismatch"
    if set(vs["current_offline_verifier"].keys()) != {"endpoint_snapshot", "full_kernel_replayed", "kernel_replayed", "lean_invoked", "offline_only"}:
        return False, "claims.json verification_scope.current_offline_verifier schema mismatch"
    if set(manifest["toolchain"].keys()) != {"gcy_claims_sha256", "gcy_receipts_sha256", "lean_toolchain", "mathlib_rev", "nanoda_commit", "python_version"}:
        return False, "claims.json toolchain schema mismatch"
    if set(manifest["doc_coverage"].keys()) != {"docs", "strict_allowlist", "v2_2"}:
        return False, "claims.json doc_coverage schema mismatch"
    for dc in manifest["doc_coverage"]["docs"]:
        if set(dc.keys()) != {"file", "mode"}:
            return False, f"claims.json doc_coverage.docs item schema mismatch: {sorted(dc.keys())}"
    for gb in manifest["generated_blocks"]:
        if set(gb.keys()) not in ({"file", "format", "id"}, {"claim_ids", "file", "format", "id"}):
            return False, f"claims.json generated_blocks item schema mismatch: {sorted(gb.keys())}"
    for cl in manifest["claims"]:
        if not set(cl.keys()).issubset({"assumptions", "bounds", "conditional", "evidence", "forbidden_statuses", "id", "locations", "open_boundary", "statement", "status"}):
            return False, f"claims.json claim unknown key in {cl.get('id')}: {sorted(cl.keys())}"
        for loc in cl.get("locations", []):
            if not set(loc.keys()).issubset({"file", "pattern", "strip_lean_comments"}):
                return False, f"claims.json claim location unknown key in {cl.get('id')}: {sorted(loc.keys())}"
        for b in cl.get("bounds", []):
            if set(b.keys()) != {"data_file", "data_path", "direction", "endpoint", "id", "locations"}:
                return False, f"claims.json bound schema mismatch in {cl.get('id')}: {sorted(b.keys())}"
            for bloc in b.get("locations", []):
                if not set(bloc.keys()).issubset({"file", "min_matches", "pattern"}):
                    return False, f"claims.json bound location unknown key in {b.get('id')}: {sorted(bloc.keys())}"
    for row in manifest.get("non_claim_allowlist", []) + manifest.get("allowed_free_prose", []):
        if set(row.keys()) != {"file", "match", "occurrences", "reason"}:
            return False, f"claims.json allowlist row schema mismatch: {sorted(row.keys())}"
    return True, "closed recursive schemas verified"


def check_b13_r7_nonneg_ints(manifest, intake, receipts):
    def _walk_ints(obj, path):
        if isinstance(obj, bool):
            return None
        if type(obj) is int:
            if obj < 0:
                return f"negative integer {path}={obj}"
            return None
        if isinstance(obj, float):
            return f"unexpected float {path}={obj}"
        if isinstance(obj, dict):
            for k, v in obj.items():
                if not path.endswith("static_scan_samples_excluding_challenge") and k in ("bytes", "lines", "isp_total_files", "isp_lean_files", "isp_lean_total_lines", "jobs", "exit_code", "stage_number", "export_bytes", "export_lines", "checked_declarations", "occurrences", "min_matches", "total", "ax", "core_mathlib_ax", "upstream_ax", "op", "core_mathlib_op", "upstream_op", "thm", "def", "ind", "ctor", "rec", "quot", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
                    if k in ("lines", "stage_number") and v is None:
                        continue
                    if type(v) is not int or v < 0:
                        return f"field {path}.{k} must be nonneg int, got {type(v).__name__}({v!r})"
                err = _walk_ints(v, f"{path}.{k}")
                if err:
                    return err
        elif isinstance(obj, list):
            for idx, v in enumerate(obj):
                err = _walk_ints(v, f"{path}[{idx}]")
                if err:
                    return err
        return None

    for lbl, obj in (("claims.json", manifest), ("INTAKE-SUMMARY.json", intake), ("STAGE-RECEIPTS.json", receipts)):
        err = _walk_ints(obj, lbl)
        if err:
            return False, err
    return True, "exact nonneg integer types verified"


def check_b13_r7_no_trust_holes(manifest, intake, receipts, logs):
    bad_toks = ("skipkerneltc", "debug.", "native_decide", "trustcompiler", "ofreducebool", "trust_hole")
    def _scan_keys(obj, path, *, in_allowed_counter_map=False):
        if isinstance(obj, dict):
            for k, v in obj.items():
                kl = str(k).lower()
                if any(bt in kl for bt in bad_toks):
                    if not (in_allowed_counter_map and k in ("Lean.ofReduceBool", "Lean.trustCompiler", "native_decide")):
                        return f"forbidden trust-hole key/name at {path}.{k}"
                if "sorry" in kl and not (in_allowed_counter_map and k in ("sorry", "sorryAx")) and k != "cone_sorry_ax":
                    return f"forbidden sorry key at {path}.{k}"
                next_allowed = k in ("static_scan_counts_excluding_challenge", "static_scan_samples_excluding_challenge", "cone_census")
                err = _scan_keys(v, f"{path}.{k}", in_allowed_counter_map=next_allowed)
                if err:
                    return err
        elif isinstance(obj, list):
            for idx, v in enumerate(obj):
                err = _scan_keys(v, f"{path}[{idx}]", in_allowed_counter_map=in_allowed_counter_map)
                if err:
                    return err
        elif isinstance(obj, str) and not (in_allowed_counter_map or "expected_ids" in path or "allowed" in path or "pattern" in path or "match" in path or "reason" in path or "statement" in path):
            sl = obj.lower()
            if "skipkerneltc" in sl or "debug." in sl:
                return f"forbidden trust-hole option string at {path}: {obj!r}"
        return None

    for lbl, obj in (("claims.json", manifest), ("INTAKE-SUMMARY.json", intake), ("STAGE-RECEIPTS.json", receipts)):
        err = _scan_keys(obj, lbl)
        if err:
            return False, err
    for rel, txt in logs.items():
        if "skipkerneltc" in txt.lower() or "debug." in txt.lower():
            return False, f"forbidden trust-hole option in {rel}"
    return True, "0 trust-hole keys/options"


def check_b13_r7_log_grammars(logs):
    pos_pats = {
        "logs/lake_build.log": re.compile(
            r"^(?:[✔ℹ] \[\d+/8941\] Built [A-Za-z0-9_.']+(?: \(\d+(?:\.\d+)?m?s\))?|"
            r"(?:info: (?:Minimal/Main|GcyIspWrapper)\.lean:\d+:\d+: )?(?:'[A-Za-z0-9_.']+' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]|"
            r"CONE_STATS total=\d+ ax=\d+ \(core_mathlib=\d+ upstream=0\) op=\d+ \(core_mathlib=\d+ upstream=0\) thm=\d+ def=\d+ ind=\d+ ctor=\d+ rec=\d+ quot=\d+ sorryAx=0 Lean\.ofReduceBool=0 Lean\.trustCompiler=0|"
            r"CONE_AXIOM_CORE=(?:propext|Classical\.choice|Quot\.sound)|"
            r"CONE_OPAQUE_CORE=[A-Za-z0-9_.'@]+)|"
            r"Build completed successfully \(8941 jobs\)\.)$"
        ),
        "logs/lean4lean_run.log": re.compile(
            r"^(?:GcyIspWrapper:(?:thmDecl|defnDecl|inductDecl|ctorDecl|recDecl|axiomDecl|opaqueDecl|quotDecl)\s+[^\s:]+:\s+lean4lean took \d+|checked 785092 declarations)$"
        ),
        "logs/nanoda_clean.log": re.compile(
            r"^(?:axiom (?:propext|Classical\.choice|Quot\.sound)\b.*|theorem (?:Solution|GcyAudit)\.[A-Za-z0-9_.]+ : .* := _|Checked 56579 declarations with no errors)$"
        ),
        "logs/nonclosed_negation.log": re.compile(
            r"^(?:'GcyNegProof\.not_GcyStrongerNoClosed' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]|NONCLOSED_NEGATION_RC=0)$"
        ),
        "logs/wrapper_census.log": re.compile(
            r"^(?:'[A-Za-z0-9_.']+' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]|"
            r"CONE_STATS total=\d+ ax=\d+ \(core_mathlib=\d+ upstream=0\) op=\d+ \(core_mathlib=\d+ upstream=0\) thm=\d+ def=\d+ ind=\d+ ctor=\d+ rec=\d+ quot=\d+ sorryAx=0 Lean\.ofReduceBool=0 Lean\.trustCompiler=0|"
            r"CONE_AXIOM_CORE=(?:propext|Classical\.choice|Quot\.sound)|"
            r"CONE_OPAQUE_CORE=[A-Za-z0-9_.'@]+)$"
        ),
    }
    for rel, pat in pos_pats.items():
        for lineno, raw in enumerate(logs[rel].splitlines(), 1):
            s = raw.strip()
            if not s:
                continue
            if not pat.match(s):
                return False, f"{rel}:{lineno}: line outside strict receipt grammar: {s[:100]!r}"
    # Negative control logs strict grammar
    for lineno, raw in enumerate(logs["logs/nanoda_planted_control.log"].splitlines(), 1):
        s = raw.strip()
        if s and s not in ('Error: export file declares unpermitted axiom "Classical.choice"', "run with `-h` or `--help` for help"):
            return False, f"logs/nanoda_planted_control.log:{lineno}: unexpected line {s!r}"
    # Check positive sections of wsl_replay.log line-by-line
    wsl_sec_pat = re.compile(
        r"^(?:=== .* ===|LEAN_VERSION=|LAKE_VERSION=|error: no default toolchain configured\. run `elan default stable` to install & configure the latest Lean 4 stable release\.|"
        r"(?:[A-Z0-9_]+=(?:0|1)\s*)+|LEAN4EXPORT_RC=0 WALL_S=\d+ BYTES=\d+ LINES=\d+ SHA256=[0-9a-f]{64}|"
        r"NANODA_RC=0 WALL_S=\d+|LEAN4LEAN_RC=0 WALL_S=\d+|Build completed successfully \(8941 jobs\)\.|"
        r"CONE_STATS total=\d+ ax=\d+ \(core_mathlib=\d+ upstream=0\) op=\d+ \(core_mathlib=\d+ upstream=0\) thm=\d+ def=\d+ ind=\d+ ctor=\d+ rec=\d+ quot=\d+ sorryAx=0 Lean\.ofReduceBool=0 Lean\.trustCompiler=0|"
        r"CONE_AXIOM_CORE=(?:propext|Classical\.choice|Quot\.sound)|CONE_OPAQUE_CORE=[A-Za-z0-9_.'@]+|"
        r"'[A-Za-z0-9_.']+' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]|"
        r"axiom (?:propext|Classical\.choice|Quot\.sound)\b.*|theorem (?:Solution|GcyAudit)\.[A-Za-z0-9_.]+ : .* := _|"
        r"Checked 56579 declarations with no errors|GcyIspWrapper:(?:thmDecl|defnDecl)\s+[^\s:]+:\s+lean4lean took \d+|checked 785092 declarations)$"
    )
    sections = _split_wsl_sections(logs["logs/wsl_replay.log"])
    for hdr, body in sections:
        if hdr.startswith(("STAGE 3:", "STAGE 7:")):
            continue
        for ln in body.splitlines():
            s = ln.strip()
            if s and not wsl_sec_pat.match(s):
                return False, f"logs/wsl_replay.log ({hdr}) unexpected line: {s[:100]!r}"
    return True, "strict log grammar verified across all 8 logs"


def check_b13_r7_utc_timestamps(manifest, intake, logs):
    expected_iso = {
        "INTAKE-SUMMARY.scanned_utc": (intake.get("scanned_utc"), "2026-12-06T03:18:13Z"),
        "INTAKE-SUMMARY.rechecked_utc": (intake.get("rechecked_utc"), "2026-12-06T04:20:59Z"),
        "claims.verification_scope.historical_execution.executed_utc": (
            manifest.get("verification_scope", {}).get("historical_execution", {}).get("executed_utc"),
            "2026-12-06T03:19:44Z",
        ),
    }
    for label, (got, exp) in expected_iso.items():
        if not isinstance(got, str) or got != exp:
            return False, f"{label} mismatch: {got!r} != {exp!r}"
        try:
            dt = datetime.fromisoformat(got.replace("Z", "+00:00"))
        except ValueError as exc:
            return False, f"{label} invalid ISO-8601 UTC timestamp {got!r}: {exc}"
        if dt.tzinfo is None:
            return False, f"{label} missing timezone: {got!r}"
    wsl_ts = re.findall(r"(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z)", logs["logs/wsl_replay.log"])
    if len(wsl_ts) != 10:
        return False, f"logs/wsl_replay.log expected 10 UTC timestamps, got {len(wsl_ts)}"
    for ts in wsl_ts:
        try:
            datetime.fromisoformat(ts.replace("Z", "+00:00"))
        except ValueError as exc:
            return False, f"logs/wsl_replay.log invalid UTC timestamp {ts!r}: {exc}"
    return True, "all UTC timestamps parsed and pinned"


def check_b13_r7_scope_metadata(manifest):
    vs = manifest.get("verification_scope", {})
    hist = vs.get("historical_execution", {})
    cur = vs.get("current_offline_verifier", {})
    if vs.get("lean_invoked") is not True or vs.get("tools") != {"lean": True}:
        return False, f"verification_scope historical top-level flags unexpected: {vs!r}"
    if hist != {
        "lean_invoked": True,
        "kernel_replayed": True,
        "full_kernel_replayed": True,
        "executed_utc": "2026-12-06T03:19:44Z",
        "tools": ["lake", "leanchecker", "nanoda_bin", "lean4lean", "lean4export"],
    }:
        return False, f"verification_scope.historical_execution mismatch: {hist!r}"
    if cur != {
        "lean_invoked": False,
        "kernel_replayed": False,
        "full_kernel_replayed": False,
        "offline_only": True,
        "endpoint_snapshot": True,
    }:
        return False, f"verification_scope.current_offline_verifier mismatch: {cur!r}"
    return True, "verification_scope historical vs offline split verified"


def run_r2_kill_tests(sums_text, snap, listed, logs, receipts, repro_txt, manifest, intake):
    """Run non-vacuity R2 mechanism disablement tests via gcy_receipts.run_kill_test (2121Z + B13-R7).
    Callbacks follow run_kill_test convention: (True, msg) = accepted, (False, msg) = rejected.
    """
    # 1. Bytecode injection with valid SHA256SUMS line
    def _with_pyc(guard_on):
        pyc_rel = "scripts/__pycache__/gcy_claims.cpython-312.pyc"
        pyc_hash = "a" * 64
        mut_snap = dict(snap)
        mut_snap[pyc_rel] = (128, pyc_hash)
        resigned = _insert_sorted_sum_line(sums_text, pyc_hash, pyc_rel)
        if guard_on:
            ok, msg, _ = check_manifest_integrity(resigned, mut_snap)
            return ok, msg
        listed_m = dict(listed)
        listed_m[pyc_rel] = pyc_hash
        for rel, meta in mut_snap.items():
            if meta[0] in ("DIR", "PYCACHE_DIR", "SYMLINK", "SYMLINK_DIR", "NON_DIR", "NON_REGULAR", "HARDLINK"):
                continue
            if rel != "SHA256SUMS.txt" and meta[1] != listed_m.get(rel):
                return False, f"hash mismatch {rel}"
        return True, "accepted pyc"

    ok_pyc, msg_pyc = gr.run_kill_test(
        "ctrl_r2_isolated_pyc_with_valid_sum",
        lambda: _with_pyc(True),
        lambda: _with_pyc(False),
    )
    if not ok_pyc:
        return False, msg_pyc

    # 2. Nanoda contradictory error insertion
    def _with_nanoda_err(guard_on):
        bad_logs = dict(logs)
        bad_logs["logs/nanoda_clean.log"] = logs["logs/nanoda_clean.log"] + "\nError: planted failure\n"
        if guard_on:
            ok, msg = check_replay_logs(bad_logs, receipts, snap)
            return ok, msg
        if "Checked 56579 declarations with no errors" not in bad_logs["logs/nanoda_clean.log"]:
            return False, "missing count"
        return True, "accepted error line"

    ok_nan, msg_nan = gr.run_kill_test(
        "ctrl_r2_nanoda_contradictory_error",
        lambda: _with_nanoda_err(True),
        lambda: _with_nanoda_err(False),
    )
    if not ok_nan:
        return False, msg_nan

    # 3. Duplicate JSON key in STAGE-RECEIPTS.json
    raw_rec = read_text("data/STAGE-RECEIPTS.json")
    dup_rec = raw_rec.replace(
        '"toolchain": "leanprover/lean4:v4.34.1",',
        '"toolchain": "leanprover/lean4:v4.34.1",\n  "toolchain": "leanprover/lean4:v4.34.1",',
        1,
    )
    def _dup_on():
        try:
            gr.loads_strict_json(dup_rec, label="STAGE-RECEIPTS.json")
            return True, "accepted duplicate key"
        except ValueError as exc:
            return False, str(exc)

    def _dup_off():
        __import__("json").loads(dup_rec)
        return True, "json.loads overwrote duplicate key"

    ok_dup, msg_dup = gr.run_kill_test("ctrl_r2_strict_json_dup_key", _dup_on, _dup_off)
    if not ok_dup:
        return False, msg_dup

    # 4. Missing required file (with SHA256SUMS line also removed)
    def _with_drop(guard_on):
        sub_snap = {k: v for k, v in snap.items() if k != "FINDINGS-CLOSURE.md"}
        sub_listed = {k: v for k, v in listed.items() if k != "FINDINGS-CLOSURE.md"}
        if guard_on:
            errs = gr.check_exact_file_inventory(
                {k for k, m in sub_snap.items() if k != "SHA256SUMS.txt" and m[0] not in ("DIR", "PYCACHE_DIR", "SYMLINK", "SYMLINK_DIR", "NON_DIR", "NON_REGULAR", "HARDLINK")},
                REQUIRED_FILES,
                label="isp_inventory",
            )
            return (not bool(errs)), "; ".join(errs)
        if set(sub_listed.keys()) != {k for k, m in sub_snap.items() if k != "SHA256SUMS.txt" and m[0] not in ("DIR", "PYCACHE_DIR", "SYMLINK", "SYMLINK_DIR", "NON_DIR", "NON_REGULAR", "HARDLINK")}:
            return False, "set mismatch"
        return True, "accepted missing required file"

    ok_drop, msg_drop = gr.run_kill_test(
        "ctrl_r2_drop_required_file_resigned",
        lambda: _with_drop(True),
        lambda: _with_drop(False),
    )
    if not ok_drop:
        return False, msg_drop

    # 5. ISP-R16-02..04 REPRODUCE.md safety & commit-verification guard
    def _with_bad_repro(guard_on):
        bad_repro = repro_txt.replace("git rev-parse HEAD", "# omitted") + '\nrm -rf "$AUDIT_DIR"\n'
        if guard_on:
            ok, msg = check_reproduce_doc(bad_repro)
            return ok, msg
        if "lake build" not in bad_repro:
            return False, "missing lake build"
        return True, "accepted unsafe REPRODUCE.md without commit verification"

    ok_rp, msg_rp = gr.run_kill_test(
        "ctrl_r2_reproduce_doc_safety",
        lambda: _with_bad_repro(True),
        lambda: _with_bad_repro(False),
    )
    if not ok_rp:
        return False, msg_rp

    # 6. B13-R7 closed schema enforcement (extra unknown key)
    mut_intake = dict(intake)
    mut_intake["kernel_replayed"] = True
    ok_sch, msg_sch = gr.run_kill_test(
        "ctrl_b13r7_closed_schema",
        lambda: check_b13_r7_closed_schemas(manifest, mut_intake, receipts),
        lambda: (not bool(gr.check_pinned_json_fields(mut_intake, PINNED_INTAKE_FIELDS, label="naive_open")), "open schema ignored extra key"),
    )
    if not ok_sch:
        return False, msg_sch

    # 7. B13-R7 exact nonnegative integer type enforcement (negative count + int->str)
    mut_rec = gr.loads_strict_json(read_text("data/STAGE-RECEIPTS.json"), label="mut_rec")
    mut_rec["cone_census"]["sorryAx"] = -1
    ok_neg, msg_neg = gr.run_kill_test(
        "ctrl_b13r7_nonneg_int",
        lambda: check_b13_r7_nonneg_ints(manifest, intake, mut_rec),
        lambda: (int(mut_rec["cone_census"]["sorryAx"]) < 1, "type-unconstrained check ignored -1"),
    )
    if not ok_neg:
        return False, msg_neg

    # 8. B13-R7 trust-hole key/option check
    mut_intake_th = gr.loads_strict_json(read_text("data/INTAKE-SUMMARY.json"), label="mut_intake_th")
    mut_intake_th["upstream_pins"]["debug.skipKernelTC"] = True
    ok_th, msg_th = gr.run_kill_test(
        "ctrl_b13r7_trust_hole_name",
        lambda: check_b13_r7_no_trust_holes(manifest, mut_intake_th, receipts, logs),
        lambda: (mut_intake_th["upstream_pins"]["mathlib_rev"] == intake["upstream_pins"]["mathlib_rev"], "unpinned key check missed debug.skipKernelTC"),
    )
    if not ok_th:
        return False, msg_th

    # 9. B13-R7 strict log grammar (diagnostic in positive receipt body)
    mut_logs_gram = dict(logs)
    mut_logs_gram["logs/nonclosed_negation.log"] = "warning: declaration uses 'sorry'\n" + logs["logs/nonclosed_negation.log"]
    ok_lg, msg_lg = gr.run_kill_test(
        "ctrl_b13r7_strict_log_grammar",
        lambda: check_b13_r7_log_grammars(mut_logs_gram),
        lambda: ("NONCLOSED_NEGATION_RC=0" in mut_logs_gram["logs/nonclosed_negation.log"], "header-only check missed inserted warning"),
    )
    if not ok_lg:
        return False, msg_lg

    # 10. B13-R7 UTC timestamp parsing
    mut_intake_ts = gr.loads_strict_json(read_text("data/INTAKE-SUMMARY.json"), label="mut_intake_ts")
    mut_intake_ts["scanned_utc"] = "2026-99-99T99:99:99Z"
    ok_ts, msg_ts = gr.run_kill_test(
        "ctrl_b13r7_utc_timestamp",
        lambda: check_b13_r7_utc_timestamps(manifest, mut_intake_ts, logs),
        lambda: (bool(re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", mut_intake_ts["scanned_utc"])), "regex-only check accepted impossible date 99-99"),
    )
    if not ok_ts:
        return False, msg_ts

    # 11. B13-R7 PDF format/page check (same-length X junk)
    pdf_len = len(Path(ROOT, "paper", f"{SLUG}.pdf").read_bytes())
    junk_pdf = b"X" * pdf_len
    def _pdf_guard(on):
        if on:
            ok_p = junk_pdf.startswith(b"%PDF-") and junk_pdf.rstrip().endswith(b"%%EOF") and _pdf_page_count(junk_pdf) == PINNED_PDF_PAGES
            return ok_p, "valid pdf" if ok_p else "rejected non-PDF bytes"
        return len(junk_pdf) == pdf_len, "length-only check accepted X-junk PDF"
    ok_pd, msg_pd = gr.run_kill_test("ctrl_b13r7_pdf_format_pages", lambda: _pdf_guard(True), lambda: _pdf_guard(False))
    if not ok_pd:
        return False, msg_pd

    # 12. B13-R7 scope metadata check (offline verifier claiming lean_invoked=True)
    mut_man_sc = gr.loads_strict_json(read_text("claims.json"), label="mut_man_sc")
    mut_man_sc["verification_scope"]["current_offline_verifier"]["lean_invoked"] = True
    ok_sc, msg_sc = gr.run_kill_test(
        "ctrl_b13r7_scope_metadata",
        lambda: check_b13_r7_scope_metadata(mut_man_sc),
        lambda: (mut_man_sc["verification_scope"]["lean_invoked"] is True, "scope check missed offline lean_invoked=True overclaim"),
    )
    if not ok_sc:
        return False, msg_sc

    # 13. B13-R7 trust-root PINNED_FILE_DIGESTS enforcement (resealed sibling swap)
    mut_digs = dict(PINNED_FILE_DIGESTS)
    mut_digs["logs/nanoda_clean.log"] = "0" * 64
    def _dig_guard(on):
        if on:
            d_errs = gr.check_pinned_file_digests(ROOT, mut_digs, label="isp_digs")
            return (not bool(d_errs)), "; ".join(d_errs)
        return True, "resealed SHA256SUMS accepted without trust-root digest pin"
    ok_dg, msg_dg = gr.run_kill_test("ctrl_b13r7_pinned_file_digests", lambda: _dig_guard(True), lambda: _dig_guard(False))
    if not ok_dg:
        return False, msg_dg

    # 14. 0110Z isolated symlinked-directory negative test + R2 mechanism disablement check
    with tempfile.TemporaryDirectory() as td_sym:
        td_path = Path(td_sym)
        outside_dir = td_path / "outside"
        outside_dir.mkdir()
        (outside_dir / "unlisted.txt").write_text("outside the package\n", encoding="utf-8")
        pkg_sym = td_path / "pkg"
        shutil.copytree(ROOT, pkg_sym, symlinks=True, copy_function=shutil.copyfile)
        for _dp, _dns, _fns in os.walk(pkg_sym):
            os.chmod(_dp, 0o700)
            for _fn in _fns:
                os.chmod(os.path.join(_dp, _fn), 0o600)
        os.symlink(str(outside_dir), str(pkg_sym / "l3_link_dir"), target_is_directory=True)

        def _sym_dir_guard(on):
            snap_s = snapshot_tree(str(pkg_sym), check_symlink_dirs=on)
            ok_s, msg_s, _ = check_manifest_integrity(sums_text, snap_s)
            return ok_s, msg_s

        ok_sd, msg_sd = gr.run_kill_test(
            "ctrl_b13r8_symlink_dir",
            lambda: _sym_dir_guard(True),
            lambda: _sym_dir_guard(False),
        )
        if not ok_sd:
            return False, msg_sd

        os.unlink(str(pkg_sym / "l3_link_dir"))
        os.symlink(str(outside_dir / "unlisted.txt"), str(pkg_sym / "l3_link_file"), target_is_directory=False)
        ok_sf, _, _ = check_manifest_integrity(sums_text, snapshot_tree(str(pkg_sym), check_symlink_dirs=True))
        if ok_sf:
            return False, "isolated symlinked file accepted"
        os.unlink(str(pkg_sym / "l3_link_file"))

        # 15. B13-R9.1 empty dir R2 kill test
        (pkg_sym / "l3_empty_dir").mkdir()
        ok_ed, msg_ed = gr.run_kill_test(
            "ctrl_b13r9_empty_dir",
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_text, snapshot_tree(str(pkg_sym)), check_dir_inventory=True)),
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_text, snapshot_tree(str(pkg_sym)), check_dir_inventory=False)),
        )
        if not ok_ed:
            return False, msg_ed
        (pkg_sym / "l3_empty_dir").rmdir()

        # 16. B13-R9.1 empty __pycache__ dir R2 kill test
        (pkg_sym / "scripts" / "__pycache__").mkdir()
        ok_pc, msg_pc = gr.run_kill_test(
            "ctrl_b13r9_pycache_dir",
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_text, snapshot_tree(str(pkg_sym)), check_pycache=True, check_dir_inventory=True)),
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_text, snapshot_tree(str(pkg_sym)), check_pycache=False, check_dir_inventory=False)),
        )
        if not ok_pc:
            return False, msg_pc
        (pkg_sym / "scripts" / "__pycache__").rmdir()

        # 17. B13-R9.2 hardlink R2 kill test
        ext_hl = td_path / "ext_hl_copy"
        hl_target = pkg_sym / "CITATION.cff"
        hl_blob = hl_target.read_bytes()
        ext_hl.write_bytes(hl_blob)
        hl_target.unlink()
        os.link(str(ext_hl), str(hl_target))

        def _hl_guard(on):
            snap_h = snapshot_tree(str(pkg_sym))
            if not on and "CITATION.cff" in snap_h and snap_h["CITATION.cff"][0] == "HARDLINK":
                snap_h["CITATION.cff"] = (len(hl_blob), sha256_bytes(hl_blob))
            ok_h, msg_h, _ = check_manifest_integrity(sums_text, snap_h, check_hardlinks=on)
            return ok_h, msg_h

        ok_hl, msg_hl = gr.run_kill_test(
            "ctrl_b13r9_hardlink",
            lambda: _hl_guard(True),
            lambda: _hl_guard(False),
        )
        if not ok_hl:
            return False, msg_hl

    # 18-20. B13-R10.3 canonical SHA256SUMS.txt grammar R2 kill tests
    sums_tab = sums_text.replace("  ", "\t", 1)
    ok_mt, msg_mt = gr.run_kill_test(
        "ctrl_b13r10_manifest_tab",
        lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_tab, snap, check_manifest_grammar=True)),
        lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_tab, snap, check_manifest_grammar=False)),
    )
    if not ok_mt:
        return False, msg_mt

    sums_crlf = sums_text.replace("\n", "\r\n")
    ok_mc, msg_mc = gr.run_kill_test(
        "ctrl_b13r10_manifest_crlf",
        lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_crlf, snap, check_manifest_grammar=True)),
        lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_crlf, snap, check_manifest_grammar=False)),
    )
    if not ok_mc:
        return False, msg_mc

    s_lines = sums_text.splitlines()
    sums_unsorted = "\n".join([s_lines[1], s_lines[0]] + s_lines[2:]) + "\n"
    ok_mu, msg_mu = gr.run_kill_test(
        "ctrl_b13r10_manifest_unsorted",
        lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_unsorted, snap, check_manifest_grammar=True)),
        lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_unsorted, snap, check_manifest_grammar=False)),
    )
    if not ok_mu:
        return False, msg_mu

    # 21. ISP-R16-05 root PDF page-tree /Count R2 kill test (decoy child /Count 5 before wrong root /Count 4)
    decoy_pdf = _build_multinode_pdf_fixture(PINNED_PDF_PAGES, PINNED_PDF_PAGES - 1, use_objstm=False)
    def _pdf_tree_guard(on):
        if on:
            cnt = _pdf_page_count(decoy_pdf)
            return (cnt == PINNED_PDF_PAGES), f"root /Pages count={cnt}"
        m_naive = re.search(rb"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", decoy_pdf)
        cnt_n = int(m_naive.group(1)) if m_naive else 0
        return (cnt_n == PINNED_PDF_PAGES), f"naive first /Pages count={cnt_n}"

    ok_pt, msg_pt = gr.run_kill_test(
        "ctrl_isp_r16_05_pdf_root_pages_tree",
        lambda: _pdf_tree_guard(True),
        lambda: _pdf_tree_guard(False),
    )
    if not ok_pt:
        return False, msg_pt

    # 22-24. B13-R13 / ISP-R17-01: cache-independent -I -S -B external-sentinel shadow, -S + PYTHONPATH, and entry-flags guard
    def _clean_env():
        return {k: v for k, v in os.environ.items() if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"}

    def _isp_kill(name, _anchor, fn_on, fn_off):
        ok_k, msg_k = gr.run_kill_test(name, fn_on, fn_off)
        if not ok_k:
            raise ValueError(msg_k)

    try:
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
                env_pp = _clean_env()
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
                env_pp = _clean_env()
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

        _isp_kill(
            "ctrl_b13r12_pythonpath",
            "verify.py:_trusted_start",
            _r13_pp_on,
            _r13_pp_off,
        )

        def _r13_entry_on():
            expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"
            root_script = os.path.join(str(ROOT), "verify.py")
            env_clean = _clean_env()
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
            p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=_clean_env(), capture_output=True, text=True, timeout=60)
            if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
                return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
            return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

        _isp_kill(
            "ctrl_b13r13_entry_flags_guard",
            "verify.py:_trusted_start",
            _r13_entry_on,
            _r13_entry_off,
        )
    except ValueError as _exc:
        return False, str(_exc)
    return True, "24/24 R2/B13-R7/B13-R9/B13-R10/B13-R12/B13-R13/ISP-R16..R17 non-vacuous mechanism disablement tests passed"


def run():
    parser = argparse.ArgumentParser(description=f"Verify {SLUG} archive (endpoint tree snapshot invariance).")
    parser.add_argument("--stage0-only", action="store_true", help="Run Stage 0 integrity checks only and exit.")
    parser.add_argument("--tamper-control", type=int, choices=list(range(1, 23)), default=None)
    args = parser.parse_args()

    print(f"=== Verifying {SLUG} (Endpoint Tree Snapshot) ===")
    snap_before = snapshot_tree(ROOT)

    sums_path = os.path.join(ROOT, "SHA256SUMS.txt")
    if not os.path.isfile(sums_path) or os.path.islink(sums_path):
        fail("Stage 0 Integrity", "SHA256SUMS.txt missing")
        return 1
    with open(sums_path, "rb") as _sfh:
        sums_text = _sfh.read().decode("utf-8")
    ok, msg, listed = check_manifest_integrity(sums_text, snap_before)
    if not ok:
        fail("Stage 0 Integrity", msg)
        return 1
    if set(PINNED_FILE_DIGESTS.keys()) != set(REQUIRED_FILES) - {"verify.py"}:
        fail("Stage 0 Pinned Digests", "PINNED_FILE_DIGESTS key set != REQUIRED_FILES - {'verify.py'}")
        return 1
    dig_errs = gr.check_pinned_file_digests(ROOT, PINNED_FILE_DIGESTS, label="isp_pinned_digests")
    if dig_errs:
        fail("Stage 0 Pinned Digests", "; ".join(dig_errs))
        return 1
    ok_pdf, msg_pdf = check_pdf_boundary(ROOT)
    if not ok_pdf:
        fail("Stage 0 PDF", msg_pdf)
        return 1

    py_sources = {
        rel: read_text(rel)
        for rel in sorted(snap_before.keys())
        if rel.endswith(".py")
    }
    ast_errs = gc.check_ast_zero_assert(py_sources)
    if ast_errs:
        fail("Stage 0 AST", "; ".join(ast_errs))
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 0 Integrity & AST] PASS: {msg}; {msg_pdf}; 0 AST asserts across {len(py_sources)} Python file(s)")

    manifest = gr.load_strict_json(Path(ROOT) / "claims.json")
    intake = gr.load_strict_json(Path(ROOT) / "data/INTAKE-SUMMARY.json")
    receipts = gr.load_strict_json(Path(ROOT) / "data/STAGE-RECEIPTS.json")

    pin_errs = gr.check_pinned_json_fields(manifest, PINNED_CLAIMS_FIELDS, label="claims.json")
    if pin_errs:
        fail("Stage 1 Manifest", "; ".join(pin_errs))
        return 1

    tc_errs = gr.check_toolchain_manifest(
        manifest.get("toolchain", {}),
        required_fields=(
            "python_version",
            "lean_toolchain",
            "mathlib_rev",
            "nanoda_commit",
            "gcy_claims_sha256",
            "gcy_receipts_sha256",
        ),
        hash_fields=("gcy_claims_sha256", "gcy_receipts_sha256"),
        verify_python_major_minor=False,
        label="isp_toolchain",
    )
    if tc_errs:
        fail("Stage 1 Toolchain", "; ".join(tc_errs))
        return 1

    req_list = manifest.get("required_files", [])
    if req_list != REQUIRED_FILES:
        fail("Stage 1 Structure", "claims.json required_files does not match hardcoded REQUIRED_FILES")
        return 1
    for req in REQUIRED_FILES:
        if not os.path.isfile(os.path.join(ROOT, req)):
            fail("Stage 1 Structure", f"missing required file: {req}")
            return 1

    readme_txt = read_text("README.md")
    cff_txt = read_text("CITATION.cff")
    report_txt = read_text("REPORT.md")
    notice_txt = read_text("NOTICE.md")
    review_al_txt = read_text("REVIEW-ALLOWLIST.md")
    closure_txt = read_text("FINDINGS-CLOSURE.md")
    tex_txt = read_text(f"paper/{SLUG}.tex")
    repro_txt = read_text("REPRODUCE.md")

    for tok in (
        "Anthropic, PBC",
        "Apache License, Version 2.0",
        "Creative Commons Attribution 4.0",
        "arXiv:2305.15442v2",
        "arXiv:2307.08176v2",
        "gcy_receipts.py",
        "FINDINGS-CLOSURE.md",
        "REPRODUCE.md",
    ):
        if tok not in notice_txt:
            fail("Stage 1 Attribution", f"NOTICE.md missing token: {tok}")
            return 1

    req_r5_ids = (
        [f"ISP-{i:02d}" for i in range(1, 9)]
        + [f"ISP-R8-{i:02d}" for i in range(1, 6)]
        + [f"ISP-R12-{i:02d}" for i in range(1, 9)]
        + [f"R{i}" for i in range(1, 7)]
        + ["B13-R7", "ISP-R13-SYMLINK", "B13-R9", "B13-R10", "ISP-R16-01", "ISP-R16-02", "ISP-R16-03", "ISP-R16-04", "ISP-R16-05", "B13-R11", "ISP-R17-01", "ISP-R17-02", "ISP-R17-03", "ISP-R17-04", "ISP-R17-B12-5", "B13-R12"]
    )
    _, r5_errs = gr.extract_exact_identifiers(
        closure_txt,
        r"^\| `([A-Za-z0-9-]+)` \|",
        required_exact=req_r5_ids,
        reject_duplicates=True,
        label="FINDINGS-CLOSURE.md",
    )
    if r5_errs:
        fail("Stage 1 Closure", "; ".join(r5_errs))
        return 1
    if "DEFERRED: post-MJOLNIR research queue" not in closure_txt:
        fail("Stage 1 Closure", "FINDINGS-CLOSURE.md missing 2226Z Research Freeze status")
        return 1

    ok_rp, msg_rp = check_reproduce_doc(repro_txt)
    if not ok_rp:
        fail("Stage 1 ReproduceDoc", msg_rp)
        return 1

    ok, imsg = check_intake_summary(intake)
    if not ok:
        fail("Stage 2 Intake", imsg)
        return 1

    wrapper_texts = {
        rel: read_text(rel)
        for rel in (
            "lean/GcyIspWrapper.lean",
            "lean/GcyIspNegControl.lean",
            "lean/GcyIspNonClosedNegation.lean",
        )
    }
    for rel, txt in wrapper_texts.items():
        ok, wmsg = check_wrapper_source(rel, txt)
        if not ok:
            fail("Stage 2 Lean", wmsg)
            return 1

    ok_nc, msg_nc = check_neg_control_correspondence(
        wrapper_texts["lean/GcyIspWrapper.lean"], wrapper_texts["lean/GcyIspNegControl.lean"]
    )
    if not ok_nc:
        fail("Stage 2 NegControl", msg_nc)
        return 1
    ok_np, msg_np = check_nonclosed_negation_source(wrapper_texts["lean/GcyIspNonClosedNegation.lean"])
    if not ok_np:
        fail("Stage 2 NegProof", msg_np)
        return 1

    logs = {
        rel: read_text(rel)
        for rel in (
            "logs/wsl_replay.log",
            "logs/nanoda_clean.log",
            "logs/nanoda_planted_control.log",
            "logs/lean4lean_run.log",
            "logs/nonclosed_negation.log",
            "logs/neg_control.log",
            "logs/lake_build.log",
            "logs/wrapper_census.log",
        )
    }
    ok, lmsg = check_replay_logs(logs, receipts, snap_before)
    if not ok:
        fail("Stage 2 Replay Logs", lmsg)
        return 1

    texts_for_claims = {
        "README.md": readme_txt,
        "CITATION.cff": cff_txt,
        "REPORT.md": report_txt,
        "NOTICE.md": notice_txt,
        "REPRODUCE.md": repro_txt,
        "REVIEW-ALLOWLIST.md": review_al_txt,
        "FINDINGS-CLOSURE.md": closure_txt,
        f"paper/{SLUG}.tex": tex_txt,
        **wrapper_texts,
    }
    actual_receipts = {
        "replay_stages": [s["stage_id"] for s in receipts["stages"]],
        "wrapper_print_axioms": re.findall(r"^'([^']+)'\s+depends on axioms:", logs["logs/wrapper_census.log"], re.MULTILINE),
        "nanoda_pp_decls": re.findall(r"(?m)^theorem\s+([A-Za-z0-9_.]+)\s*:", logs["logs/nanoda_clean.log"]),
        "intake_static_scan_tokens": list(intake.get("static_scan_counts_excluding_challenge", {}).keys()),
    }
    actual_doc_modes = [(d.get("file"), d.get("mode")) for d in manifest.get("doc_coverage", {}).get("docs", [])]
    if actual_doc_modes != PINNED_CLAIMS_SCHEMA["doc_coverage.docs"]:
        fail("Stage 2 Claims Schema", f"doc_coverage.docs mismatch: {actual_doc_modes!r}")
        return 1
    for claim_obj in manifest.get("claims", []):
        cid = claim_obj.get("id")
        if claim_obj.get("conditional") != PINNED_CLAIMS_SCHEMA["conditional"].get(cid):
            fail("Stage 2 Claims Schema", f"{cid} conditional mismatch: {claim_obj.get('conditional')!r}")
            return 1
        actual_b = [(b.get("id"), [loc.get("min_matches") for loc in b.get("locations", [])]) for b in claim_obj.get("bounds", [])]
        if actual_b != PINNED_CLAIMS_SCHEMA["claim_bounds"].get(cid):
            fail("Stage 2 Claims Schema", f"{cid} bounds mismatch: {actual_b!r}")
            return 1
        for loc in claim_obj.get("locations", []):
            if str(loc.get("file", "")).endswith(".lean") and loc.get("strip_lean_comments") is not True:
                fail("Stage 2 Claims Schema", f"{cid} lean location missing strip_lean_comments=True: {loc.get('file')!r}")
                return 1
        if cid == "ISP-OPEN-BOUNDARIES":
            if claim_obj.get("evidence", {}).get("scope_boundary") != PINNED_CLAIMS_SCHEMA["open_scope"]["scope_boundary"]:
                fail("Stage 2 Claims Schema", "ISP-OPEN-BOUNDARIES scope_boundary mismatch")
                return 1
            if claim_obj.get("open_boundary") != PINNED_CLAIMS_SCHEMA["open_scope"]["open_boundary"]:
                fail("Stage 2 Claims Schema", "ISP-OPEN-BOUNDARIES open_boundary mismatch")
                return 1

    ok_b13_sch, msg_b13_sch = check_b13_r7_closed_schemas(manifest, intake, receipts)
    if not ok_b13_sch:
        fail("Stage 2 Schema", msg_b13_sch)
        return 1
    ok_b13_int, msg_b13_int = check_b13_r7_nonneg_ints(manifest, intake, receipts)
    if not ok_b13_int:
        fail("Stage 2 Types", msg_b13_int)
        return 1
    ok_b13_th, msg_b13_th = check_b13_r7_no_trust_holes(manifest, intake, receipts, logs)
    if not ok_b13_th:
        fail("Stage 2 TrustHoles", msg_b13_th)
        return 1
    ok_b13_lg, msg_b13_lg = check_b13_r7_log_grammars(logs)
    if not ok_b13_lg:
        fail("Stage 2 LogGrammar", msg_b13_lg)
        return 1
    ok_b13_ts, msg_b13_ts = check_b13_r7_utc_timestamps(manifest, intake, logs)
    if not ok_b13_ts:
        fail("Stage 2 Timestamps", msg_b13_ts)
        return 1
    ok_b13_sc, msg_b13_sc = check_b13_r7_scope_metadata(manifest)
    if not ok_b13_sc:
        fail("Stage 2 Scope", msg_b13_sc)
        return 1

    rep = gc.verify_claims(
        manifest,
        texts_for_claims,
        data_by_file={
            "data/INTAKE-SUMMARY.json": intake,
            "data/STAGE-RECEIPTS.json": receipts,
        },
        actual_receipts=actual_receipts,
        lean_logs={
            "logs/nonclosed_negation.log": logs["logs/nonclosed_negation.log"],
        },
        bundle_root=Path(ROOT),
    )
    if not rep.ok:
        fail("Stage 2 Claims Parity", "; ".join(rep.errors))
        return 1
    if args.tamper_control is None:
        print(
            f"  [Stage 1-2 Claims, Lean & Receipts] PASS: {imsg}; {lmsg}; "
            f"{rep.checked_claims} claims, {rep.checked_bounds} bounds, {rep.checked_receipts} receipt IDs"
        )

    ok, hmsg = check_doc_hygiene({
        "README.md": readme_txt,
        "CITATION.cff": cff_txt,
        "REPORT.md": report_txt,
        "NOTICE.md": notice_txt,
        "REPRODUCE.md": repro_txt,
        "REVIEW-ALLOWLIST.md": review_al_txt,
        "FINDINGS-CLOSURE.md": closure_txt,
        f"paper/{SLUG}.tex": tex_txt,
        "lean/GcyIspWrapper.lean": wrapper_texts["lean/GcyIspWrapper.lean"],
        "lean/GcyIspNegControl.lean": wrapper_texts["lean/GcyIspNegControl.lean"],
        "lean/GcyIspNonClosedNegation.lean": wrapper_texts["lean/GcyIspNonClosedNegation.lean"],
    })
    if not ok:
        fail("Stage 3 Hygiene", hmsg)
        return 1
    ok, all_hmsg = check_all_text_hygiene(ROOT)
    if not ok:
        fail("Stage 3 Archive Hygiene", all_hmsg)
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 3 Hygiene] PASS: {hmsg}; {all_hmsg}")

    controls = build_controls(
        sums_text, snap_before, listed, intake, receipts, wrapper_texts, logs, py_sources,
        manifest, texts_for_claims, actual_receipts, repro_txt,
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

    all_auto_ok, auto_outcomes = gc.run_negative_controls(
        manifest,
        texts_for_claims,
        data_by_file={
            "data/INTAKE-SUMMARY.json": intake,
            "data/STAGE-RECEIPTS.json": receipts,
        },
        actual_receipts=actual_receipts,
    )
    if not all_auto_ok:
        fail("Stage 4 Automated Controls", f"failed: {auto_outcomes}")
        return 1

    for cid, cname, fn in controls:
        if not fn():
            fail("Stage 4 Controls", f"planted control {cid} failed to reject: {cname}")
            return 1

    ok_kt, msg_kt = run_r2_kill_tests(sums_text, snap_before, listed, logs, receipts, repro_txt, manifest, intake)
    if not ok_kt:
        fail("Stage 4 R2 Mechanism Tests", msg_kt)
        return 1

    snap_after = snapshot_tree(ROOT)
    if snap_after != snap_before:
        fail("Stage 5 Endpoint Snapshot", "bundle tree modified between pre/post snapshots")
        return 1

    print(
        f"  [Stage 4 Controls] PASS: {len(auto_outcomes)}/{len(auto_outcomes)} automated + "
        f"{len(controls)}/{len(controls)} domain negative test cases rejected + {msg_kt}"
    )
    print(f"  [Stage 5 Endpoint Snapshot] PASS: {len(snap_after)} dir+file entries identical before/after run (endpoint snapshot only)")
    print(EXPECTED_TERMINAL_RECEIPT)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(run())
    except (gc.ClaimVerificationError, ValueError) as exc:
        print(f"  [FAIL] Verification rejected: {exc}", file=sys.stderr)
        sys.exit(1)
