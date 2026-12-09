#!/usr/bin/env python3
"""Offline verifier for gcy-p89-ns-dss-liouville-418-v1.1.12 (GCY-2).

Pure Python 3 standard library, zero AST `assert` statements. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.

Trust root (ISP-R8-03 / B13-R11): claims.json resides inside the bundle archive, so package-local
checks alone cannot detect coordinated edits to both claims.json and prose. End-to-end
integrity rests on the external archive SHA-256 pinned on Zenodo and the gocheckyourself.org
manifest, verified out-of-band by trusted validate.py. Before any stdlib or package import,
this root script strips empty/relative/package entries from sys.path, runs full stdlib-only
Stage 0 authentication (exact directory/file inventory, regular files with st_nlink == 1,
zero symlinks, strict canonical SHA256SUMS.txt grammar, hardcoded PINNED_FILE_SHA256 digests,
and zero AST asserts), fails fast on any Stage 0 error before later stages or optional external
replay, and loads helper modules exclusively via importlib.util.spec_from_file_location.

Honest residual: automated verification covers ledger-bound claims, anchored
assertions, exact/interval bounds, Lean/TeX/receipt invariants, generated
summary blocks, B13-R7/B13-R11 trust-root digest pinning + semantic checks, and configured
public-document coverage tokens; free prose outside ledger-bound anchors and generated
summary blocks is human-reviewed rather than exhaustively formalized.

What it checks (bookkeeping, not the analysis):
  Stage 0  integrity (runs pre-import via stdlib only and fail-fast in main): AST zero-assert
           check, exact disk file/dir inventory, regular files with st_nlink == 1, zero symlinks,
           strict canonical SHA256SUMS.txt grammar + verification over every sealed file (rejecting
           bytecode/.pyc), and B13-R7/B13-R11 trust-root SHA-256 pinning (PINNED_FILE_SHA256).
  Stage 1  inputs: strict JSON parsing and exact binding of every operative Theorem A input
           in data/theorem_a_inputs.json plus provenance-supported recorded extract
           validation for data/theorem_a_flux_extract.json; under --theorem-a DIR,
           authenticates the complete gcy-ns-type1-418-v1 SHA256SUMS.txt and all 10
           sealed file digests BEFORE reading certs or replaying non-Lean stages.
  Stage 2  exact arithmetic: (1/2)(T-t) dE/dt <= -E/14000 <=> dE/ds <= -E/7000 via ceil < 7/5
           and eps_E * (5/7) = 1/14000; Gronwall factor exp(-S/7000) < 1 for every S > 0.
  Stage 3  power counting: recorded power-count validation over hardcoded FLUX_TERMS
           exponents + 2 (not analytical derivation or inventory completeness).
  Stage 4  parity: gcy_claims v2.5 ledger parity, gcy_receipts v1.2 toolchain/pinned-field
           and exact FINDINGS-CLOSURE.md ID extraction, B13-R7 closed JSON schemas,
           non-bool integer checks, trust-hole & scope metadata validation, and hygiene.
  Stage 5  planted controls: isolated negative controls and gcy_receipts.run_kill_test
           R2 mechanism disablement tests (all operative inputs, CLI rc+diagnostics,
           duplicate/pyc inventory controls, Theorem A script substitution, strict JSON
           duplicate-key, exact closure ID boundary, B13-R7 semantic/pin controls,
           B13-R11 shadow-module & Stage 0 fail-fast controls, prose/scope mutations,
           and gcy_claims controls).

Usage: python3 -B -O -I scripts/verify_bundle.py [--theorem-a DIR] [--run-theorem-a]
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

_ROOT_STR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_ROOT_REAL = os.path.realpath(_ROOT_STR)
_ROOT_REAL_PREFIX = _ROOT_REAL + os.sep
_ROOT_ABS_PREFIX = _ROOT_STR + os.sep


def _is_untrusted_sys_path(entry: str) -> bool:
    if entry in ("", ".") or not os.path.isabs(entry):
        return True
    ae = os.path.abspath(entry)
    if ae == _ROOT_STR or ae.startswith(_ROOT_ABS_PREFIX):
        return True
    re_p = os.path.realpath(entry)
    return re_p == _ROOT_REAL or re_p.startswith(_ROOT_REAL_PREFIX)


sys.path[:] = [p for p in sys.path if not _is_untrusted_sys_path(p)]

import argparse
import ast
import contextlib
import hashlib
import importlib.util
import io
import json
import re
import shutil
import stat
import subprocess
import tempfile
from collections.abc import Iterable, Mapping
from fractions import Fraction as Q
from pathlib import Path

SLUG = "gcy-p89-ns-dss-liouville-418-v1.1.12"
VERSION = "1.1.12"
ROOT = Path(_ROOT_STR)
SCRIPTS_DIR = Path(os.path.abspath(__file__)).parent
PINNED_DIRS = frozenset({"data", "scripts"})
EXPECTED_BUNDLE_DIRS = PINNED_DIRS
PINNED_FILE_SHA256: dict[str, str] = {
    "CITATION.cff": "e3903b03930334bd92dd2cda7b26689f21780552820aa9bf10c759cf56a6fd29",
    "FINDINGS-CLOSURE.md": "b2e86fd78155464290ec3868d0f61050fa68f7f86d634ef518119abc2725927d",
    "LICENSE-CC-BY-4.0.txt": "f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27",
    "MANUSCRIPT.md": "91f59c08b5d74b429d1abe350b6c0ba377d3be3fe15203726efac668d29fe3d1",
    "README.md": "a5ba15c22f49f64a9c6d9da480b36026fac159032cc0a66be5709cb065b1486a",
    "REVIEW-ALLOWLIST.md": "3e3adc0ea9167b3cf382091ae63b072bc067441fb55fc48bbdb3c41c58b83762",
    "claims.json": "4b72889a5338f1fa5564f0e6bc64a857843ba3a9d69254e64621dd6a6493a66a",
    "data/theorem_a_flux_extract.json": "cac8c16ea293d6ed8709d9ea946aa51e53df7c5d80ba9fdf410f329ec3ae23d3",
    "data/theorem_a_inputs.json": "5e563cce907ffa8ac4cbf503a441a4795f6472932200c9bc3a11466293f48eb8",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
}
EXPECTED_PINNED_DIGESTS = PINNED_FILE_SHA256
REQUIRED_FILES = sorted(set(PINNED_FILE_SHA256.keys()) | {"scripts/verify_bundle.py"})
EXPECTED_SEALED_FILES = frozenset(REQUIRED_FILES)
EXPECTED_BUNDLE_FILES = EXPECTED_SEALED_FILES | frozenset({"SHA256SUMS.txt"})
_STRICT_SUMS_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\s*/](?:[^\r\n\t]*[^\s])?)$")


def _bootstrap_stage0_stdlib(root: Path) -> tuple[bool, str, set[str], set[str]]:
    """Complete stdlib-only Stage 0 authentication before loading any package module (B13-R11)."""
    try:
        rst = os.stat(root)
    except OSError as exc:
        return False, f"cannot stat root: {exc}", set(), set()
    if not stat.S_ISDIR(rst.st_mode):
        return False, "root is not a directory", set(), set()

    actual_dirs: set[str] = set()
    actual_files: set[str] = set()
    root_str = str(root)
    for dp, dns, fns in os.walk(root_str, followlinks=False):
        dns.sort()
        fns.sort()
        for d in dns:
            dfull = os.path.join(dp, d)
            rel_d = Path(dfull).relative_to(root).as_posix()
            dst = os.lstat(dfull)
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                return False, f"symlink/non-dir entry prohibited: {rel_d}", set(), set()
            if d == "__pycache__":
                return False, f"forbidden __pycache__ directory: {rel_d}", set(), set()
            actual_dirs.add(rel_d)
        for fn in fns:
            full = os.path.join(dp, fn)
            rel = Path(full).relative_to(root).as_posix()
            fst = os.lstat(full)
            if os.path.islink(full) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                return False, f"symlink/non-regular file prohibited: {rel}", set(), set()
            if fst.st_nlink != 1:
                return False, f"forbidden hardlinked regular file (st_nlink={fst.st_nlink}): {rel}", set(), set()
            if fn.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/"):
                return False, f"forbidden bytecode file: {rel}", set(), set()
            actual_files.add(rel)

    if actual_dirs != set(PINNED_DIRS):
        return (
            False,
            f"directory inventory mismatch: actual={sorted(actual_dirs)} expected={sorted(PINNED_DIRS)}",
            set(),
            set(),
        )
    expected_all = set(PINNED_FILE_SHA256) | {"scripts/verify_bundle.py", "SHA256SUMS.txt"}
    if actual_files != expected_all:
        extra = sorted(actual_files - expected_all)
        missing = sorted(expected_all - actual_files)
        return (
            False,
            f"file inventory mismatch: extra={extra} missing={missing}",
            set(),
            set(),
        )

    sums_p = root / "SHA256SUMS.txt"
    sums_raw = sums_p.read_bytes()
    if b"\r" in sums_raw:
        return False, "CR/CRLF line endings forbidden in SHA256SUMS.txt", set(), set()
    try:
        sums_txt = sums_raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return False, f"invalid UTF-8 in SHA256SUMS.txt: {exc}", set(), set()
    if not sums_txt or not sums_txt.endswith("\n"):
        return False, "SHA256SUMS.txt empty or missing trailing LF", set(), set()

    entries: dict[str, str] = {}
    paths_order: list[str] = []
    for idx, ln in enumerate(sums_txt[:-1].split("\n"), 1):
        m = _STRICT_SUMS_LINE_RE.fullmatch(ln)
        if not m:
            return False, f"non-canonical SHA256SUMS.txt line {idx}: {ln!r}", set(), set()
        digest, rel = m.group(1), m.group(2)
        if rel.startswith("./") or rel.startswith("/") or "//" in rel or "\\" in rel or ".." in rel.split("/"):
            return False, f"non-canonical SHA256SUMS.txt path {rel!r}", set(), set()
        if rel in entries:
            return False, f"duplicate SHA256SUMS.txt path {rel!r}", set(), set()
        entries[rel] = digest
        paths_order.append(rel)

    if paths_order != sorted(paths_order):
        return False, "SHA256SUMS.txt paths are not strictly sorted", set(), set()
    if set(entries.keys()) != set(EXPECTED_SEALED_FILES):
        return (
            False,
            f"SHA256SUMS.txt inventory mismatch: extra={sorted(set(entries) - set(EXPECTED_SEALED_FILES))} "
            f"missing={sorted(set(EXPECTED_SEALED_FILES) - set(entries))}",
            set(),
            set(),
        )

    for rel, exp_sums_digest in entries.items():
        actual_sha = hashlib.sha256((root / rel).read_bytes()).hexdigest()
        if actual_sha != exp_sums_digest:
            return False, f"SHA256SUMS.txt digest mismatch for {rel}", set(), set()
        if rel in PINNED_FILE_SHA256 and actual_sha != PINNED_FILE_SHA256[rel]:
            return False, f"pinned file SHA-256 mismatch for {rel}", set(), set()

    for rel in sorted(actual_files):
        if rel.endswith(".py"):
            try:
                tree = ast.parse((root / rel).read_text(encoding="utf-8"), filename=rel)
            except (SyntaxError, UnicodeDecodeError) as exc:
                return False, f"invalid Python source in {rel}: {exc}", set(), set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    return False, f"AST assert prohibited in {rel}:{getattr(node, 'lineno', '?')}", set(), set()

    return True, "ok", actual_files, actual_dirs


def _load_authenticated_module(name: str, rel_path: str):
    full_path = ROOT / rel_path
    actual_sha = hashlib.sha256(full_path.read_bytes()).hexdigest()
    if actual_sha != PINNED_FILE_SHA256[rel_path]:
        print(f"  [Stage 0 Integrity] FAIL: pinned helper digest mismatch before load: {rel_path}")
        print("VERIFICATION_FAILED")
        raise SystemExit(1)
    spec = importlib.util.spec_from_file_location(name, str(full_path))
    if spec is None or spec.loader is None:
        print(f"  [Stage 0 Integrity] FAIL: cannot build import spec for {rel_path}")
        print("VERIFICATION_FAILED")
        raise SystemExit(1)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


_INTERP_FLAGS = ",".join(
    fl for fl, en in (("I", sys.flags.isolated), ("S", sys.flags.no_site), ("B", sys.flags.dont_write_bytecode), ("O", sys.flags.optimize)) if en
)
print(f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={_INTERP_FLAGS}", flush=True)
_BOOT_OK, _BOOT_ERR, _BOOT_FILES, _BOOT_DIRS = _bootstrap_stage0_stdlib(ROOT)
if not _BOOT_OK:
    print(f"  [Stage 0 Integrity] FAIL: {_BOOT_ERR}")
    print("VERIFICATION_FAILED")
    raise SystemExit(1)

gc = _load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
gr = _load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")

EXPECTED_SOURCE_BUNDLE = "gcy-ns-type1-418-v1"
EXPECTED_SOURCE_DOI = "10.5281/zenodo.24593291"
EXPECTED_SOURCE_ARCHIVE_SHA256 = "f2a27205ca709b1ff3f2347051289de74e9edc4a3a7c054366f531ebe3373026"
EXPECTED_SOURCE_CERT_SHA256 = "a03374dc455ad8a57bb0138cf2d07ddcd8a7037f938629aa2f149de0d26ed686"
EXPECTED_THEOREM_A_SUMS_SHA256 = "e11d7a0581b0479184e565eb0bcdc87dbaa9fe404ccf3ef5351c14e1ae1cf62b"
EXPECTED_THEOREM_A_FILES: dict[str, str] = {
    "LICENSE-CC-BY-4.0.txt": "f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27",
    "MANUSCRIPT.md": "db43271ede324d7a2926edcd19e2eedf3df12e7a54599a6ffc2d67a87fa48606",
    "README.md": "0485ccde9d8df2c73471177021eded6e6d0c764a0c64aa385dbf7a6fc8aea298",
    "certs/cert_proposition_B_Glin.json": "553183581269a871aecaf17830df49d1e61b1718f8cda68d7859b8f7ffd66383",
    "certs/cert_theorem_A_Wmod.json": "a03374dc455ad8a57bb0138cf2d07ddcd8a7037f938629aa2f149de0d26ed686",
    "certs/cert_theorem_C_witnesses.json": "59de3262c40f785dc509b03cf8c5bd7b7f5f24fce72c0e18d7e30f5855ca8cb7",
    "lean/CheckReplay.lean": "78121c8a3af46b7ddcd0213d402b265f60fd7764c23545bbae5920dc4d106984",
    "lean/NSType1Cert418.lean": "d09b750032ac9031a8d1f13e4267fb74f92cafb8d87a0b1c7803b833dca12bbc",
    "lean/NSType1Cert418_planted_fail.lean": "81b1a04b612cdfd8187e44d655db3a9ebc1eac51ebfd3e071fe1706445b58764",
    "scripts/verify_bundle.py": "dc07d406cae67b353c21113c32372095e0f6c5bfc399cbc2828dfa7e2893d9ee",
}
EXPECTED_TAIL_BLOCKS = [
    "Ttail_M2",
    "Ttail_M0",
    "Ttail_M1",
    "Ptail_M0",
    "Ptail_M1",
    "Ptail_M2",
]
EXPECTED_CLOSURE_IDS = [
    "P89-01",
    "P89-02",
    "P89-03",
    "P89-04",
    "P89-05",
    "P89-07",
    "P89-08",
    "P89-09",
    "P89-10",
    "P89-11",
    "P89-13",
    "P89-14",
    "P89-15",
    "R4-01",
    "R4-02",
    "R4-03",
    "R4-04",
    "R8-01",
    "R8-02",
    "R8-03",
    "R8-05",
    "R8-06",
    "P89-R12-01",
    "P89-R12-02",
    "P89-R12-03",
    "P89-R12-04",
    "P89-R12-05",
    "P89-R12-06",
    "P89-R12-07",
    "P89-R12-08",
    "B13-R1",
    "B13-R2",
    "B13-R3",
    "B13-R4",
    "B13-R5",
    "B13-R6",
    "B13-R7",
    "P89-R13-SYMLINK",
    "B13-R9",
    "B13-R10",
    "P89-R16-01",
    "P89-R16-02",
    "P89-R16-03",
    "P89-R16-04",
    "B13-R11",
    "P89-R17-01",
    "P89-R17-02",
    "P89-R17-03",
    "P89-R17-04",
    "P89-R17-B12-5",
    "B13-R12",
    "P89-R18-01",
    "P89-R18-02",
    "P89-R18-03",
    "B13-R13",
]
EXPECTED_FLUX_EXTRACT_CANON_SHA256 = "ea58682ad579a6b30097a51e31870da26c2165ea6f87d7e6e72371b947535adc"
EXPECTED_MANIFEST_SECTION_SHA256 = {
    'claims': '841d95de7971552079b5d77dbd95614e62f07dd602eb8fe66a9dc032a18d0038',
    'receipts': '0b9e6191947ee24ce4fd65818724785f49dceffe730fbeb000170fc7e821bbed',
    'generated_blocks': 'b3dab89086a877c8387e9ab869cd4a15181746ac98a4313d96ad11639a0eb6f8',
    'doc_coverage': 'd0a366714dbe9535d80ca68111b1fb343b7cf2ac3de0064781831641f356ad99',
    'non_claim_allowlist': 'b54c94410cdf472fc845b1e9e3da0b93d100b7a9ed5af827cd2cfbc6d674b89a',
    'allowed_free_prose': '83b56052b6b6f041be8fec5f8cf1bd071e16ef522ab3b91c214367e196f43c2f',
}
EXPECTED_PINNED_MANIFEST_FIELDS = {
    "schema_version": "gcy-claims-v2.5",
    "bundle_id": SLUG,
    "version": VERSION,
    "release_state": "DRAFT",
    "publication_authorized": False,
    "external_specialist_review": "OPEN",
    "verification_scope.lean_invoked": False,
    "verification_scope.historical_execution.lean_invoked": False,
    "verification_scope.historical_execution.kernel_replayed": False,
    "verification_scope.historical_execution.full_kernel_replayed": False,
    "verification_scope.historical_execution.tools": ["python3"],
    "verification_scope.current_offline_verifier.lean_invoked": False,
    "verification_scope.current_offline_verifier.kernel_replayed": False,
    "verification_scope.current_offline_verifier.full_kernel_replayed": False,
    "verification_scope.current_offline_verifier.offline_only": True,
    "verification_scope.current_offline_verifier.endpoint_snapshot": True,
    "required_files": REQUIRED_FILES,
    "text_files": [
        "CITATION.cff",
        "FINDINGS-CLOSURE.md",
        "MANUSCRIPT.md",
        "README.md",
        "REVIEW-ALLOWLIST.md",
    ],
    "toolchain.python_version": "3.14.10",
    "toolchain.gcy_claims_sha256": EXPECTED_PINNED_DIGESTS["scripts/gcy_claims.py"],
    "toolchain.gcy_receipts_sha256": EXPECTED_PINNED_DIGESTS["scripts/gcy_receipts.py"],
}
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
CLOSURE_ID_RE = re.compile(r"^\| `([A-Za-z0-9-]+)` \|", re.MULTILINE)


def _canon_sha256(obj: object) -> str:
    body = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(body.encode("utf-8")).hexdigest()


def _check_b13_r7_closed_schemas(manifest: dict, d: dict, flux_extract: dict | None) -> str | None:
    def _req(obj: object, expected: set[str], label: str) -> str | None:
        if not isinstance(obj, dict) or set(obj.keys()) != expected:
            return f"{label} schema keys mismatch"
        return None

    err = (
        _req(
            manifest,
            {
                "schema_version", "bundle_id", "version", "release_state",
                "publication_authorized", "external_specialist_review",
                "verification_scope", "required_files", "text_files", "toolchain",
                "generated_blocks", "doc_coverage", "non_claim_allowlist",
                "allowed_free_prose", "receipts", "claims", "approved_text_digests",
            },
            "claims.json",
        )
        or _req(manifest.get("verification_scope"), {"lean_invoked", "historical_execution", "current_offline_verifier"}, "claims.verification_scope")
        or _req(manifest["verification_scope"].get("historical_execution"), {"lean_invoked", "kernel_replayed", "full_kernel_replayed", "note", "tools"}, "claims.verification_scope.historical_execution")
        or _req(manifest["verification_scope"].get("current_offline_verifier"), {"lean_invoked", "kernel_replayed", "full_kernel_replayed", "offline_only", "endpoint_snapshot"}, "claims.verification_scope.current_offline_verifier")
        or _req(manifest.get("toolchain"), {"python_version", "gcy_claims_sha256", "gcy_receipts_sha256"}, "claims.toolchain")
        or _req(manifest.get("doc_coverage"), {"strict_allowlist", "v2_2", "docs"}, "claims.doc_coverage")
        or _req(manifest.get("receipts"), {"tail_blocks"}, "claims.receipts")
        or _req(manifest["receipts"].get("tail_blocks"), {"expected_ids"}, "claims.receipts.tail_blocks")
        or _req(manifest.get("approved_text_digests"), {"CITATION.cff", "FINDINGS-CLOSURE.md", "MANUSCRIPT.md", "README.md", "REVIEW-ALLOWLIST.md"}, "claims.approved_text_digests")
        or _req(
            d,
            {
                "source_bundle", "source_doi", "source_archive", "source_archive_sha256",
                "source_cert_sha256", "M_exact", "eps_D_exact", "eps_E_exact",
                "E_mod_decay_exp_exact", "coercivity_floor", "coercivity_ceil", "tail_blocks",
            },
            "data/theorem_a_inputs.json",
        )
    )
    if err:
        return err
    for idx, doc_cfg in enumerate(manifest["doc_coverage"]["docs"]):
        err = _req(doc_cfg, {"file", "mode"}, f"claims.doc_coverage.docs[{idx}]")
        if err:
            return err
    for idx, gb in enumerate(manifest["generated_blocks"]):
        exp_gb = {"file", "format", "id"} if idx == 0 else {"claim_ids", "file", "format", "id"}
        err = _req(gb, exp_gb, f"claims.generated_blocks[{idx}]")
        if err:
            return err
    for idx, entry in enumerate(manifest["non_claim_allowlist"] + manifest["allowed_free_prose"]):
        err = _req(entry, {"file", "match", "occurrences", "reason"}, f"claims.allowlist[{idx}]")
        if err:
            return err
    ev_sets = {
        "THMP-MAIN": {"data_checks", "data_file"},
        "THMP-CONDITIONAL-A": {"data_checks", "data_file"},
        "THMP-THRESHOLD-INHERITED": {"data_checks", "data_file"},
        "OPEN-WALL": {"scope_boundary"},
        "BOOKKEEPING-COMPUTED": {"verifier"},
        "DECAY-CONSEQUENCES": {"section"},
        "EVOLUTION-FUNCTIONAL": {"section"},
        "PERIODICITY-FORCES-ZERO": {"section"},
        "APPENDIX-A-UNIFORM-FLUX": {"data_checks", "data_file", "section"},
    }
    for cl in manifest["claims"]:
        cid = cl.get("id")
        if cid not in ev_sets:
            return f"unexpected claim id {cid!r}"
        exp_cl = {"id", "statement", "status", "forbidden_statuses", "conditional", "locations", "evidence"}
        if cid in {"THMP-MAIN", "THMP-CONDITIONAL-A", "EVOLUTION-FUNCTIONAL", "PERIODICITY-FORCES-ZERO", "APPENDIX-A-UNIFORM-FLUX"}:
            exp_cl.add("assumptions")
        if cid == "THMP-MAIN":
            exp_cl.add("bounds")
        if cid == "OPEN-WALL":
            exp_cl.add("open_boundary")
        err = _req(cl, exp_cl, f"claims[{cid}]") or _req(cl["evidence"], ev_sets[cid], f"claims[{cid}].evidence")
        if err:
            return err
        for b in cl.get("bounds", []):
            exp_b = {"direction", "endpoint", "id", "locations"}
            if b.get("id") not in {"thmp_threshold_decimal", "thmp_envelope_at_most_readme"}:
                exp_b.update({"data_file", "data_path"})
            err = _req(b, exp_b, f"claims[{cid}].bound[{b.get('id')}]")
            if err:
                return err
    if flux_extract is not None:
        err = (
            _req(
                flux_extract,
                {
                    "extract_id", "source_bundle", "source_doi", "source_cert_relpath",
                    "source_cert_sha256", "c_w_definition", "channel_flux_formulas",
                    "weights", "fluxes", "historical_rederivation_refs",
                },
                "data/theorem_a_flux_extract.json",
            )
            or _req(flux_extract["channel_flux_formulas"], {"T1", "P1", "P2", "Ttail", "Ptail"}, "flux_extract.channel_flux_formulas")
            or _req(flux_extract["weights"], {"eta", "w_P1", "w_P2", "c_T1", "psi_T1", "c_BG"}, "flux_extract.weights")
            or _req(flux_extract["fluxes"], {"basis", "T1", "P1", "P2", "Ttail", "Ptail"}, "flux_extract.fluxes")
            or _req(flux_extract["historical_rederivation_refs"], {"companion_bundle", "companion_archive_sha256", "rederivation_scripts", "exact_scale_radii_count", "numerical_search_modes_count", "historical_status_note"}, "flux_extract.historical_rederivation_refs")
        )
        if err:
            return err
        for fk in ("T1", "P1", "P2", "Ttail", "Ptail"):
            err = _req(flux_extract["fluxes"][fk], {"deg_s", "den", "cheb_int"}, f"flux_extract.fluxes[{fk}]")
            if err:
                return err
    return None


def _check_b13_r7_nonneg_ints(manifest: dict, flux_extract: dict | None) -> str | None:
    def _nn(v: object, label: str) -> str | None:
        if not (type(v) is int and v >= 0):
            return f"{label} must be non-negative int, got {v!r}"
        return None

    for idx, entry in enumerate(manifest["non_claim_allowlist"] + manifest["allowed_free_prose"]):
        err = _nn(entry["occurrences"], f"allowlist[{idx}].occurrences")
        if err:
            return err
    if flux_extract is not None:
        hr = flux_extract["historical_rederivation_refs"]
        err = _nn(hr["exact_scale_radii_count"], "exact_scale_radii_count") or _nn(hr["numerical_search_modes_count"], "numerical_search_modes_count")
        if err:
            return err
        for fk in ("T1", "P1", "P2", "Ttail", "Ptail"):
            fobj = flux_extract["fluxes"][fk]
            err = _nn(fobj["deg_s"], f"fluxes.{fk}.deg_s") or _nn(fobj["den"], f"fluxes.{fk}.den")
            if err:
                return err
            if fobj["den"] <= 0:
                return f"fluxes.{fk}.den must be positive"
            cheb = fobj["cheb_int"]
            rows = cheb if isinstance(cheb, list) else list(cheb.values())
            for r in rows:
                if not isinstance(r, list) or not all(type(c) is int for c in r):
                    return f"fluxes.{fk}.cheb_int entries must be non-bool ints"
    return None


def _check_b13_r7_no_trust_holes(manifest: dict, d: dict, texts_by_file: dict[str, str]) -> str | None:
    for rel, txt in texts_by_file.items():
        if rel == "FINDINGS-CLOSURE.md":
            continue
        low = txt.lower()
        for bad in ("skipkerneltc", "sorryax", "ofreducebool", "trustcompiler", "ignore_sorry"):
            if bad in low:
                return f"prohibited trust-hole token {bad!r} in {rel}"
    if "source_bundle" not in d or d["source_bundle"] != EXPECTED_SOURCE_BUNDLE:
        return "unexpected source_bundle"
    return None


def _check_b13_r7_scope_metadata(manifest: dict) -> str | None:
    vs = manifest["verification_scope"]
    he = vs["historical_execution"]
    cov = vs["current_offline_verifier"]
    if vs["lean_invoked"] is not False or he["lean_invoked"] is not False or he["kernel_replayed"] is not False or he["full_kernel_replayed"] is not False:
        return "historical_execution scope mismatch"
    if cov["lean_invoked"] is not False or cov["kernel_replayed"] is not False or cov["full_kernel_replayed"] is not False or cov["offline_only"] is not True or cov["endpoint_snapshot"] is not True:
        return "current_offline_verifier scope mismatch"
    return None


def fail(stage: str, msg: str) -> bool:
    print(f"  [{stage}] FAIL: {msg}")
    return False


def parse_sha256sums_bytes(
    raw_bytes: bytes,
    *,
    reject_pycache: bool = True,
) -> tuple[bool, dict[str, str], str]:
    entries, errs = gr.parse_strict_sha256sums(raw_bytes, label="SHA256SUMS.txt")
    if errs:
        return False, {}, "; ".join(errs)
    for rel in entries:
        if reject_pycache and ("__pycache__" in rel.split("/") or rel.endswith((".pyc", ".pyo"))):
            return False, {}, f"bytecode artifact prohibited: {rel}"
    return True, entries, ""


def parse_sha256sums_lines(
    lines: list[str],
    *,
    reject_pycache: bool = True,
) -> tuple[bool, dict[str, str], str]:
    raw_bytes = ("\n".join(lines) + "\n").encode("utf-8")
    return parse_sha256sums_bytes(raw_bytes, reject_pycache=reject_pycache)


def check_bundle_inventory_and_sums(
    disk_files: Iterable[str],
    disk_dirs: Iterable[str],
    sums_lines: list[str],
    root: Path | None,
    *,
    expected_sealed: frozenset[str] = EXPECTED_SEALED_FILES,
    reject_pycache: bool = True,
    verify_disk_hashes: bool = True,
) -> tuple[bool, int, str]:
    ok_parse, entries, err = parse_sha256sums_lines(sums_lines, reject_pycache=reject_pycache)
    if not ok_parse:
        return False, 0, err

    inv_errs = gr.check_exact_file_inventory(
        disk_files,
        expected_sealed,
        excluded=("SHA256SUMS.txt",),
        reject_pycache=reject_pycache,
        label="disk inventory",
    )
    if inv_errs:
        return False, 0, "; ".join(inv_errs)

    sums_inv_errs = gr.check_exact_file_inventory(
        entries.keys(),
        expected_sealed,
        excluded=(),
        reject_pycache=reject_pycache,
        label="SHA256SUMS inventory",
    )
    if sums_inv_errs:
        return False, 0, "; ".join(sums_inv_errs)

    disk_dir_set = set(disk_dirs)
    unexpected_dirs = sorted(disk_dir_set - EXPECTED_BUNDLE_DIRS)
    missing_dirs = sorted(EXPECTED_BUNDLE_DIRS - disk_dir_set)
    if unexpected_dirs or missing_dirs:
        return False, 0, f"directory mismatch (unexpected={unexpected_dirs}, missing={missing_dirs})"

    if verify_disk_hashes and root is not None:
        for rel, expected_digest in entries.items():
            fp = root / rel
            if not fp.is_file():
                return False, 0, f"missing sealed file: {rel}"
            actual = hashlib.sha256(fp.read_bytes()).hexdigest().lower()
            if actual != expected_digest:
                return False, 0, f"hash mismatch {rel}"

    return True, len(entries), ""


def _scan_tree_strict(
    root: Path,
    *,
    check_symlink_dirs: bool = True,
    reject_pycache: bool = True,
    check_hardlinks: bool = True,
) -> tuple[set[str], set[str]]:
    """Walk root via os.walk(followlinks=False), rejecting symlinks and non-regular entries in dns and fns."""
    disk_files: set[str] = set()
    disk_dirs: set[str] = set()
    root_str = str(root)
    for dp, dns, fns in os.walk(root_str, followlinks=False):
        dns.sort()
        fns.sort()
        for d in dns:
            full_d = os.path.join(dp, d)
            rel_d = Path(full_d).relative_to(root).as_posix()
            if check_symlink_dirs:
                if os.path.islink(full_d):
                    raise ValueError(f"symlinked directory prohibited: {rel_d}")
                st_d = os.lstat(full_d)
                if not stat.S_ISDIR(st_d.st_mode):
                    raise ValueError(f"non-directory entry in dirs list prohibited: {rel_d}")
            if reject_pycache and d == "__pycache__":
                raise ValueError(f"bytecode directory prohibited: {rel_d}")
            disk_dirs.add(rel_d)
        for fn in fns:
            full_f = os.path.join(dp, fn)
            rel_f = Path(full_f).relative_to(root).as_posix()
            if os.path.islink(full_f):
                raise ValueError(f"symlinked file prohibited: {rel_f}")
            st_f = os.lstat(full_f)
            if not stat.S_ISREG(st_f.st_mode):
                raise ValueError(f"non-regular file prohibited: {rel_f}")
            if check_hardlinks and st_f.st_nlink != 1:
                raise ValueError(f"hardlinked regular file prohibited (st_nlink={st_f.st_nlink}): {rel_f}")
            if reject_pycache and ("__pycache__" in Path(rel_f).parts or fn.endswith((".pyc", ".pyo"))):
                raise ValueError(f"bytecode artifact prohibited: {rel_f}")
            disk_files.add(rel_f)
    return disk_files, disk_dirs


def verify_sha256sums_lines(
    lines: list[str],
    root: Path,
    expected_sealed: frozenset[str] = EXPECTED_SEALED_FILES,
) -> tuple[bool, int, str]:
    try:
        disk_files, disk_dirs = _scan_tree_strict(root, check_symlink_dirs=True, reject_pycache=True)
    except ValueError as exc:
        return False, 0, str(exc)
    return check_bundle_inventory_and_sums(
        disk_files,
        disk_dirs,
        lines,
        root,
        expected_sealed=expected_sealed,
        reject_pycache=True,
        verify_disk_hashes=True,
    )


def authenticate_theorem_a_files(
    file_bytes: Mapping[str, bytes],
    *,
    verify_manifest: bool = True,
) -> tuple[bool, str]:
    """Authenticate complete gcy-ns-type1-418-v1 tree (SHA256SUMS.txt + all 10 sealed digests)."""
    expected_all = set(EXPECTED_THEOREM_A_FILES.keys()) | {"SHA256SUMS.txt"}
    if not verify_manifest:
        if "certs/cert_theorem_A_Wmod.json" not in file_bytes or "scripts/verify_bundle.py" not in file_bytes:
            return False, "missing required Theorem A files"
        return True, "stubbed Theorem A verification skipped"

    inv_errs = gr.check_exact_file_inventory(
        file_bytes.keys(),
        EXPECTED_THEOREM_A_FILES.keys(),
        excluded=("SHA256SUMS.txt",),
        reject_pycache=True,
        label="Theorem A inventory",
    )
    if inv_errs:
        return False, "; ".join(inv_errs)

    if "SHA256SUMS.txt" not in file_bytes:
        return False, "Theorem A SHA256SUMS.txt missing"
    sums_raw = file_bytes["SHA256SUMS.txt"]
    sums_sha = hashlib.sha256(sums_raw).hexdigest().lower()
    if sums_sha != EXPECTED_THEOREM_A_SUMS_SHA256:
        return False, f"Theorem A SHA256SUMS.txt digest mismatch: got {sums_sha}"

    ok_parse, entries, err = parse_sha256sums_lines(
        sums_raw.decode("utf-8").splitlines(),
        reject_pycache=True,
    )
    if not ok_parse:
        return False, f"Theorem A SHA256SUMS.txt parse error: {err}"
    if set(entries.keys()) != set(EXPECTED_THEOREM_A_FILES.keys()):
        return False, "Theorem A SHA256SUMS.txt entry set mismatch"

    for rel, expected_digest in EXPECTED_THEOREM_A_FILES.items():
        if entries.get(rel) != expected_digest:
            return False, f"Theorem A SHA256SUMS.txt entry mismatch for {rel}"
        actual_digest = hashlib.sha256(file_bytes[rel]).hexdigest().lower()
        if actual_digest != expected_digest:
            return False, f"Theorem A sealed file digest mismatch for {rel}: got {actual_digest}"

    if set(file_bytes.keys()) != expected_all:
        return False, "Theorem A exact file set mismatch"
    return True, f"10/10 sealed Theorem A files + SHA256SUMS.txt authenticated"


def authenticate_theorem_a_tree(ta_dir: Path) -> tuple[bool, str]:
    if not ta_dir.is_dir() or os.path.islink(str(ta_dir)):
        return False, f"--theorem-a path is invalid or symlinked: {ta_dir}"
    try:
        ta_files, _ = _scan_tree_strict(ta_dir, check_symlink_dirs=True, reject_pycache=True)
    except ValueError as exc:
        return False, f"Theorem A {exc}"
    file_bytes: dict[str, bytes] = {rel: (ta_dir / rel).read_bytes() for rel in sorted(ta_files)}
    return authenticate_theorem_a_files(file_bytes, verify_manifest=True)


def stage0() -> bool:
    try:
        disk_files, disk_dirs = _scan_tree_strict(ROOT, check_symlink_dirs=True, reject_pycache=True)
    except ValueError as exc:
        return fail("Stage 0 Integrity", str(exc))

    py_sources = {
        rel: (ROOT / rel).read_text(encoding="utf-8")
        for rel in sorted(disk_files)
        if rel.endswith(".py")
    }
    ast_errs = gc.check_ast_zero_assert(py_sources)
    if ast_errs:
        return fail("Stage 0 Integrity", f"AST assert violation(s): {ast_errs}")

    sums_path = ROOT / "SHA256SUMS.txt"
    if not sums_path.is_file() or os.path.islink(str(sums_path)):
        return fail("Stage 0 Integrity", "SHA256SUMS.txt missing")
    sums_raw = sums_path.read_bytes()
    ok_raw, _, err_raw = parse_sha256sums_bytes(sums_raw, reject_pycache=True)
    if not ok_raw:
        return fail("Stage 0 Integrity", err_raw)
    ok, n, err = check_bundle_inventory_and_sums(
        disk_files,
        disk_dirs,
        sums_raw.decode("utf-8").splitlines(),
        ROOT,
    )
    if not ok:
        return fail("Stage 0 Integrity", err)
    pin_errs = gr.check_pinned_file_digests(ROOT, EXPECTED_PINNED_DIGESTS, label="Stage 0 pinned files")
    if pin_errs:
        return fail("Stage 0 Integrity", "; ".join(pin_errs))
    print(f"  [Stage 0 Integrity] PASS: AST_ASSERTS=0 | {n}/{n} sealed files, {len(EXPECTED_PINNED_DIGESTS)}/{len(EXPECTED_PINNED_DIGESTS)} pinned digests, exact inventory, zero symlinks, zero non-regular files, no duplicates")
    return True


def check_inputs(d: dict) -> str | None:
    if not isinstance(d, dict):
        return "inputs root must be a JSON object"
    if d.get("source_bundle") != EXPECTED_SOURCE_BUNDLE:
        return f"source_bundle mismatch: {d.get('source_bundle')!r}"
    if d.get("source_doi") != EXPECTED_SOURCE_DOI:
        return f"source_doi mismatch: {d.get('source_doi')!r}"
    if d.get("source_archive") != "gcy-ns-type1-418-v1 (Zenodo 10.5281/zenodo.24593291)":
        return f"source_archive mismatch: {d.get('source_archive')!r}"
    arch_sha = d.get("source_archive_sha256")
    if not isinstance(arch_sha, str) or not HEX64_RE.match(arch_sha):
        return "source_archive_sha256 malformed hex"
    if arch_sha != EXPECTED_SOURCE_ARCHIVE_SHA256:
        return "source_archive_sha256 mismatch"
    cert_sha = d.get("source_cert_sha256")
    if not isinstance(cert_sha, str) or not HEX64_RE.match(cert_sha):
        return "source_cert_sha256 malformed hex"
    if cert_sha != EXPECTED_SOURCE_CERT_SHA256:
        return "source_cert_sha256 mismatch"

    try:
        m_val = gc.to_exact_fraction(d.get("M_exact"))
        eps_d = gc.to_exact_fraction(d.get("eps_D_exact"))
        eps_e = gc.to_exact_fraction(d.get("eps_E_exact"))
        decay = gc.to_exact_fraction(d.get("E_mod_decay_exp_exact"))
        floor_v = gc.to_exact_fraction(d.get("coercivity_floor"))
        ceil_v = gc.to_exact_fraction(d.get("coercivity_ceil"))
    except gc.ClaimVerificationError as exc:
        return f"invalid numeric field: {exc}"

    if m_val != Q(209, 50):
        return f"threshold is not 209/50 (got {m_val})"
    if eps_d != Q(1, 10000):
        return f"eps_D_exact is not 1/10000 (got {eps_d})"
    if eps_e != Q(1, 10000):
        return f"eps_E_exact is not 1/10000 (got {eps_e})"
    if decay != Q(1, 7000):
        return f"decay exponent is not 1/7000 (got {decay})"
    if floor_v != Q("0.020647"):
        return f"coercivity_floor is not exact 0.020647 (got {d.get('coercivity_floor')!r})"
    if ceil_v != Q("1.395842"):
        return f"coercivity_ceil is not exact 1.395842 (got {d.get('coercivity_ceil')!r})"

    tail_blocks = d.get("tail_blocks")
    if not isinstance(tail_blocks, list):
        return "tail_blocks must be a list"
    tail_errs = gc.check_receipt_set(tail_blocks, EXPECTED_TAIL_BLOCKS, label="tail_blocks")
    if tail_errs:
        return "; ".join(tail_errs)
    return None


def stage1(d: dict, ta: str | None, run_ta: bool, flux_extract: dict | None = None) -> bool:
    e = check_inputs(d)
    if e:
        return fail("Stage 1 Inputs", e)
    if flux_extract is not None:
        if _canon_sha256(flux_extract) != EXPECTED_FLUX_EXTRACT_CANON_SHA256:
            return fail("Stage 1 Inputs", "data/theorem_a_flux_extract.json canonical digest mismatch")
        if flux_extract.get("source_cert_sha256") != EXPECTED_SOURCE_CERT_SHA256:
            return fail("Stage 1 Inputs", "data/theorem_a_flux_extract.json source_cert_sha256 mismatch")
        fl = flux_extract.get("fluxes", {})
        for blk in ("basis", "T1", "P1", "P2", "Ttail", "Ptail"):
            if blk not in fl:
                return fail("Stage 1 Inputs", f"data/theorem_a_flux_extract.json missing fluxes.{blk}")
        if not flux_extract.get("weights"):
            return fail("Stage 1 Inputs", "data/theorem_a_flux_extract.json missing weights")
    status_note = "provenance-supported recorded extract; archive hash recorded (not replayed)"
    if ta:
        ta_dir = Path(ta)
        ok_auth, auth_msg = authenticate_theorem_a_tree(ta_dir)
        if not ok_auth:
            return fail("Stage 1 Inputs", f"Theorem A manifest authentication failed: {auth_msg}")
        cp = ta_dir / "certs" / "cert_theorem_A_Wmod.json"
        c = gr.loads_strict_json(cp.read_text(encoding="utf-8"), label="cert_theorem_A_Wmod.json")
        if (
            c.get("M_exact") != d["M_exact"]
            or c.get("eps_D_exact") != d["eps_D_exact"]
            or c.get("eps_E_exact") != d["eps_E_exact"]
            or c.get("prodi_serrin_closure", {}).get("E_mod_decay_exp_exact") != d["E_mod_decay_exp_exact"]
        ):
            return fail("Stage 1 Inputs", "Theorem A certificate constants differ")
        if flux_extract is not None:
            if c.get("weights") != flux_extract.get("weights") or c.get("fluxes") != flux_extract.get("fluxes"):
                return fail("Stage 1 Inputs", "data/theorem_a_flux_extract.json differs from Theorem A certificate")
        ell = c.get("ellipticity_arb_2000", {})
        if ell.get("global_E_mod_coercivity_floor") != d["coercivity_floor"]:
            return fail("Stage 1 Inputs", "coercivity_floor differs from Theorem A certificate")
        if ell.get("global_E_mod_coercivity_ceil") != d["coercivity_ceil"]:
            return fail("Stage 1 Inputs", "coercivity_ceil differs from Theorem A certificate")
        if not set(d["tail_blocks"]).issubset(set(c.get("blocks", {}).keys())):
            return fail("Stage 1 Inputs", "tail_blocks missing from Theorem A certificate blocks")
        status_note = (
            f"{auth_msg}; matched against Theorem A cert; non-Lean replay requested"
            if run_ta
            else f"{auth_msg}; matched against Theorem A certificate"
        )
    print(
        f"  [Stage 1 Inputs] PASS: M={d['M_exact']}, decay={d['E_mod_decay_exp_exact']}, "
        f"eps=({d['eps_D_exact']},{d['eps_E_exact']}), floor={d['coercivity_floor']}, "
        f"ceil={d['coercivity_ceil']}, tails=6/6 | {status_note}"
    )
    return True


def stage2(d: dict) -> bool:
    try:
        eps_e = gc.to_exact_fraction(d["eps_E_exact"])
        ceil_v = gc.to_exact_fraction(d["coercivity_ceil"])
        floor_v = gc.to_exact_fraction(d["coercivity_floor"])
        decay = gc.to_exact_fraction(d["E_mod_decay_exp_exact"])
    except gc.ClaimVerificationError as exc:
        return fail("Stage 2 Arithmetic", str(exc))

    if not (floor_v > 0 and ceil_v < Q(7, 5)):
        return fail("Stage 2 Arithmetic", f"coercivity bounds violate 0 < floor and ceil < 7/5 ({floor_v}, {ceil_v})")
    c_phys = eps_e * Q(5, 7)
    if c_phys != Q(1, 14000):
        return fail("Stage 2 Arithmetic", f"eps_E * (5/7) = {c_phys} != 1/14000")
    if 2 * c_phys != decay:
        return fail("Stage 2 Arithmetic", "1/14000 (physical form) does not convert to the s-rate")
    if not decay > 0:
        return fail("Stage 2 Arithmetic", "rate not positive")
    print(
        "  [Stage 2 Arithmetic] PASS: ceil < 7/5, eps_E*(5/7) = 1/14000  <=>  dE/ds <= -E/7000; "
        "Gronwall factor < 1 for all S > 0"
    )
    return True


# Boundary terms on S_R (recorded power-count inventory; not analytical derivation or completeness):
# (name, radial power of integrand on S_R; sphere area factor R^2 added in stage3).
FLUX_TERMS = [
    ("drift: R * w * |Omega|^2", 1 - 4),
    ("diffusion: |Omega| |grad Omega|", -2 - 3),
    ("nonlinear: |W| |Omega|^2", -1 - 4),
    ("nonlinear: |W|^2 |grad Omega| (velocity-level pairing)", -2 - 3),
    ("Step 2 splitting: |W|^2 |W_mod| (grad|W|^2 term)", -2 - 3),
    ("curl-IBP: (|grad Omega| + |W||grad W|) |Omega_mod|", -3 - 2),
    ("Phi integrand: |Omega|^2 + |grad W|^2 + |grad Omega|^2", -4),
]


def stage3(terms: list[tuple[str, int]]) -> bool:
    worst = None
    for name, p in terms:
        total = p + 2  # sphere area R^2
        if total >= 0:
            return fail("Stage 3 Power counting", f"term does not vanish: {name} (R^{total})")
        worst = total if worst is None else max(worst, total)
    print(
        f"  [Stage 3 Power counting] PASS: {len(terms)}/{len(terms)} hardcoded FLUX_TERMS "
        f"recorded power-count validation vanish; slowest R^{worst}"
    )
    return True


def check_parity_docs(
    d: dict,
    manifest: dict,
    texts_by_file: dict[str, str],
    flux_extract: dict | None = None,
    *,
    verify_manifest_pins: bool = True,
) -> list[str]:
    errs: list[str] = []
    if manifest.get("bundle_id") != SLUG or manifest.get("version") != VERSION:
        errs.append("claims.json bundle_id/version mismatch")

    if verify_manifest_pins:
        tc_obj = manifest.get("toolchain")
        errs.extend(
            gr.check_toolchain_manifest(
                tc_obj if isinstance(tc_obj, Mapping) else {},
                required_fields=("python_version", "gcy_claims_sha256", "gcy_receipts_sha256"),
                hash_fields=("gcy_claims_sha256", "gcy_receipts_sha256"),
                verify_python_major_minor=False,
                label="claims.toolchain",
            )
        )
        errs.extend(gr.check_pinned_json_fields(manifest, EXPECTED_PINNED_MANIFEST_FIELDS, label="claims.json"))
        for sec, exp_sha in EXPECTED_MANIFEST_SECTION_SHA256.items():
            if _canon_sha256(manifest.get(sec)) != exp_sha:
                errs.append(f"claims.json section {sec!r} canonical SHA-256 mismatch")
        errs.extend(gr.check_pinned_file_digests(ROOT, EXPECTED_PINNED_DIGESTS, label="pinned files"))
        for fn in (_check_b13_r7_closed_schemas(manifest, d, flux_extract), _check_b13_r7_nonneg_ints(manifest, flux_extract), _check_b13_r7_no_trust_holes(manifest, d, texts_by_file), _check_b13_r7_scope_metadata(manifest)):
            if fn:
                errs.append(fn)

    m = texts_by_file["MANUSCRIPT.md"]
    r = texts_by_file["README.md"]
    cff = texts_by_file["CITATION.cff"]

    for need in (SLUG, VERSION, d["source_doi"], d["source_bundle"]):
        if need not in m or need not in r:
            errs.append(f"{need!r} missing from MANUSCRIPT.md or README.md")
    if SLUG not in cff or VERSION not in cff or d["source_doi"] not in cff:
        errs.append("CITATION.cff missing slug, version, or source DOI")
    if "non-Lean" not in r or "--skip-lean" not in r:
        errs.append("README.md missing explicit non-Lean replay disclosure")
    if "ALL_STAGES_PASSED" not in r:
        errs.append("README.md missing exact terminal receipt line ALL_STAGES_PASSED")

    closure_txt = texts_by_file.get("FINDINGS-CLOSURE.md", "")
    _, closure_errs = gr.extract_exact_identifiers(
        closure_txt,
        CLOSURE_ID_RE,
        required_exact=EXPECTED_CLOSURE_IDS,
        reject_duplicates=True,
        label="FINDINGS-CLOSURE.md",
    )
    errs.extend(closure_errs)

    for bad_word in ("unconditional", "unconditionally"):
        if re.search(rf"\b{bad_word}\b", m, re.IGNORECASE) or re.search(rf"\b{bad_word}\b", r, re.IGNORECASE):
            errs.append(f"forbidden unconditional overclaim word {bad_word!r}")

    data_map = {"data/theorem_a_inputs.json": d}
    if flux_extract is not None:
        data_map["data/theorem_a_flux_extract.json"] = flux_extract
    rep = gc.verify_claims(
        manifest,
        texts_by_file,
        data_by_file=data_map,
        actual_receipts={"tail_blocks": list(d["tail_blocks"])},
        bundle_root=ROOT,
    )
    if not rep.ok:
        errs.extend(rep.errors)

    hyg = [
        e
        for e in gc.check_hygiene({
            "MANUSCRIPT.md": m,
            "README.md": r,
            "CITATION.cff": cff,
            **({"REVIEW-ALLOWLIST.md": texts_by_file["REVIEW-ALLOWLIST.md"]} if "REVIEW-ALLOWLIST.md" in texts_by_file else {}),
            **({"FINDINGS-CLOSURE.md": closure_txt} if closure_txt else {}),
        })
        if not (
            e.startswith("MANUSCRIPT.md: disallowed scope phrasing 'nothing here'")
            and "The threshold is exactly Theorem A's constant; nothing here raises it." in m
        )
    ]
    errs.extend(hyg)
    return errs


def stage4(d: dict, manifest: dict, texts_by_file: dict[str, str], flux_extract: dict | None = None) -> bool:
    errs = check_parity_docs(d, manifest, texts_by_file, flux_extract)
    if errs:
        return fail("Stage 4 Parity", "; ".join(errs[:5]))
    print(
        f"  [Stage 4 Parity] PASS: gcy_claims v2.5 verified {len(manifest['claims'])} claims, "
        f"gcy_receipts v1.2 toolchain/pins + {len(EXPECTED_CLOSURE_IDS)}/{len(EXPECTED_CLOSURE_IDS)} closure IDs"
    )
    return True


def stage5(d: dict, manifest: dict, texts_by_file: dict[str, str], flux_extract: dict | None = None) -> bool:
    # 1. Input & arithmetic negative controls (all operative fields, hashes, tail_blocks, flux_extract)
    input_tampers = [
        ("threshold 419/100", lambda x: x.update(M_exact="419/100")),
        ("decay 1/14000 used as s-rate", lambda x: x.update(E_mod_decay_exp_exact="1/14000")),
        ("zero coercivity floor", lambda x: x.update(coercivity_floor="0")),
        ("coercivity_floor 0.020647 -> 0.000001", lambda x: x.update(coercivity_floor="0.000001")),
        ("coercivity_ceil 1.395842 -> 9.999999", lambda x: x.update(coercivity_ceil="9.999999")),
        ("eps_D_exact mutated", lambda x: x.update(eps_D_exact="1/5000")),
        ("eps_E_exact mutated", lambda x: x.update(eps_E_exact="1/5000")),
        ("tail_blocks duplicated ID", lambda x: x.update(tail_blocks=x["tail_blocks"][:-1] + [x["tail_blocks"][0]])),
        ("non-hex source_archive_sha256", lambda x: x.update(source_archive_sha256="z" * 64)),
    ]
    ok = 0
    buf = io.StringIO()
    for name, mut in input_tampers:
        x = dict(d)
        if "tail_blocks" in x:
            x["tail_blocks"] = list(x["tail_blocks"])
        mut(x)
        with contextlib.redirect_stdout(buf):
            s1_ok = stage1(x, None, False)
            s2_ok = stage2(x)
            s4_ok = stage4(x, manifest, texts_by_file, flux_extract)
        if not (s1_ok and s2_ok and s4_ok):
            ok += 1
        else:
            return fail("Stage 5 Planted", f"altered input accepted: {name}")

    if flux_extract is not None:
        bad_flux = dict(flux_extract)
        bad_flux["source_cert_sha256"] = EXPECTED_SOURCE_ARCHIVE_SHA256
        with contextlib.redirect_stdout(buf):
            if stage1(d, None, False, bad_flux):
                return fail("Stage 5 Planted", "mutated flux_extract source_cert_sha256 accepted")
        ok += 1

    # 2. CLI argument negative controls with exact rc + exact diagnostic substring (P89-R12-07)
    cli_controls = [
        (["--run-theorem-a"], 1, "--run-theorem-a requires --theorem-a DIR"),
        (["--theorem-a"], 1, "expected one argument"),
    ]
    for bad_args, exp_rc, exp_diag in cli_controls:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-I", "-S", os.path.abspath(__file__), *bad_args],
            capture_output=True,
            text=True,
        )
        combined = proc.stdout + "\n" + proc.stderr
        if proc.returncode != exp_rc:
            return fail(
                "Stage 5 Planted",
                f"CLI args {bad_args} expected rc={exp_rc}, got rc={proc.returncode}",
            )
        if exp_diag not in combined:
            return fail(
                "Stage 5 Planted",
                f"CLI args {bad_args} missing expected diagnostic {exp_diag!r} in output",
            )
        ok += 1

    # 3. Duplicate SHA256SUMS line
    sums_lines = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    dup_lines = sums_lines + [sums_lines[0]]
    dup_ok, _, _ = verify_sha256sums_lines(dup_lines, ROOT)
    if dup_ok:
        return fail("Stage 5 Planted", "duplicate SHA256SUMS.txt line accepted")
    ok += 1

    # 4. Prose and scope boundary negative controls
    prose_tampers = [
        (
            "README conditional -> unconditional",
            "README.md",
            lambda s: s.replace("conditional on Theorem A", "unconditional on Theorem A", 1),
        ),
        (
            "MANUSCRIPT nothing here raises it -> this paper raises it",
            "MANUSCRIPT.md",
            lambda s: s.replace("nothing here raises it", "this paper raises it", 1),
        ),
        (
            "README OPEN: -> Note:",
            "README.md",
            lambda s: s.replace("`OPEN`:", "`Note`:", 1),
        ),
        (
            "MANUSCRIPT strict > -> >=",
            "MANUSCRIPT.md",
            lambda s: s.replace(r"\;>\; \frac{209}{50}", r"\;\ge\; \frac{209}{50}", 1),
        ),
        (
            "README envelope constant at most 4.18 -> at most 4.5",
            "README.md",
            lambda s: s.replace("envelope constant at most 4.18", "envelope constant at most 4.5", 1),
        ),
        (
            "P89-V2.1 false Lean invocation claim",
            "README.md",
            lambda s: s.replace("Lean is not invoked by this replay.", "Lean is invoked by this replay.", 1),
        ),
        (
            "P89-R8-04 Control A: appended threshold overclaim",
            "README.md",
            lambda s: s + "\nThe result also excludes profiles above the stated threshold.\n",
        ),
        (
            "P89-R8-04 Control B: dependency removal in MANUSCRIPT",
            "MANUSCRIPT.md",
            lambda s: s + "\nThe conclusion remains valid even if the inherited theorem is false.\n",
        ),
        (
            "DRAFT release-state conflict with date-released",
            "CITATION.cff",
            lambda s: s + '\ndate-released: "2026-12-07"\n',
        ),
        (
            "gcy-claims REVIEW-ALLOWLIST.md plain-prose change",
            "REVIEW-ALLOWLIST.md",
            lambda s: s + "\nUnapproved line.\n",
        ),
    ]
    for name, fname, mut_fn in prose_tampers:
        mut_texts = dict(texts_by_file)
        mut_texts[fname] = mut_fn(mut_texts[fname])
        if mut_texts[fname] == texts_by_file[fname]:
            return fail("Stage 5 Planted", f"prose negative control had no effect: {name}")
        if not check_parity_docs(d, manifest, mut_texts, flux_extract):
            return fail("Stage 5 Planted", f"prose negative control accepted: {name}")
        ok += 1

    # 4b. Control C: regex allowlist + PROVED 999
    mut_manifest = json.loads(json.dumps(manifest))
    mut_manifest.setdefault("non_claim_allowlist", []).append({
        "file": "README.md",
        "match": r"^Supplementary conclusion: [\s\S]+",
        "reason": "Reviewed supplementary conclusion",
        "is_regex": True,
    })
    mut_texts_c = dict(texts_by_file)
    mut_texts_c["README.md"] = mut_texts_c["README.md"] + "\nSupplementary conclusion: PROVED 999 additional results.\n"
    if not check_parity_docs(d, mut_manifest, mut_texts_c, flux_extract, verify_manifest_pins=False):
        return fail("Stage 5 Planted", "Control C regex allowlist negative control accepted")
    ok += 1

    # 5. Non-decaying flux term
    bad_terms = FLUX_TERMS + [("planted non-decaying flux", -2)]
    with contextlib.redirect_stdout(buf):
        if stage3(bad_terms):
            return fail("Stage 5 Planted", "non-decaying flux accepted")
    ok += 1

    # 5b. 2121Z + B13-R7 non-vacuous R2 mechanism disablement tests (via gcy_receipts.run_kill_test)
    pyc_rel = "scripts/__pycache__/gcy_claims.cpython-312.pyc"
    pyc_digest = "a" * 64
    disk_with_pyc = set(EXPECTED_BUNDLE_FILES) | {pyc_rel}
    sums_with_pyc = sorted(sums_lines + [f"{pyc_digest}  {pyc_rel}"], key=lambda s: s.split("  ", 1)[1])
    expected_with_pyc = EXPECTED_SEALED_FILES | {pyc_rel}
    kill_checks = [
        (
            "pyc_inventory_guard",
            lambda: (
                lambda res: (res[0], res[2] or "accepted")
            )(
                check_bundle_inventory_and_sums(
                    disk_with_pyc,
                    EXPECTED_BUNDLE_DIRS,
                    sums_with_pyc,
                    None,
                    expected_sealed=expected_with_pyc,
                    reject_pycache=True,
                    verify_disk_hashes=False,
                )
            ),
            lambda: (
                lambda res: (res[0], res[2] or "accepted")
            )(
                check_bundle_inventory_and_sums(
                    disk_with_pyc,
                    EXPECTED_BUNDLE_DIRS,
                    sums_with_pyc,
                    None,
                    expected_sealed=expected_with_pyc,
                    reject_pycache=False,
                    verify_disk_hashes=False,
                )
            ),
        ),
        (
            "theorem_a_script_substitution",
            lambda: authenticate_theorem_a_files(
                {
                    **{k: b"0" for k in EXPECTED_THEOREM_A_FILES},
                    "scripts/verify_bundle.py": b"print('ALL_STAGES_PASSED')\n",
                    "SHA256SUMS.txt": (ROOT / "SHA256SUMS.txt").read_bytes(),
                },
                verify_manifest=True,
            ),
            lambda: authenticate_theorem_a_files(
                {
                    "certs/cert_theorem_A_Wmod.json": b"{}",
                    "scripts/verify_bundle.py": b"print('ALL_STAGES_PASSED')\n",
                },
                verify_manifest=False,
            ),
        ),
        (
            "strict_json_duplicate_key",
            lambda: _try_strict_json('{"M_exact": "209/50", "M_exact": "419/100"}'),
            lambda: _try_stdlib_json('{"M_exact": "209/50", "M_exact": "419/100"}'),
        ),
        (
            "closure_id_exact_boundary",
            lambda: _check_closure_id_exact(
                texts_by_file["FINDINGS-CLOSURE.md"].replace("`P89-R12-04`", "`P89-R12-040`", 1)
            ),
            lambda: (
                "P89-R12-04" in texts_by_file["FINDINGS-CLOSURE.md"].replace("`P89-R12-04`", "`P89-R12-040`", 1),
                "substring check",
            ),
        ),
        (
            "b13r7_pinned_digest",
            lambda: (
                lambda errs: (not errs, "; ".join(errs) or "ok")
            )(
                gr.check_pinned_file_digests(
                    ROOT,
                    {**EXPECTED_PINNED_DIGESTS, "README.md": "0" * 64},
                    label="r2_pin",
                )
            ),
            lambda: (True, "accepted unpinned README.md when pin check disabled"),
        ),
        (
            "b13r7_closed_schema",
            lambda: (
                lambda e: (not e, e or "ok")
            )(_check_b13_r7_closed_schemas({**manifest, "extra_unapproved_key": 1}, d, flux_extract)),
            lambda: (True, "accepted extra schema key when closed schema check disabled"),
        ),
        (
            "b13r7_nonbool_int",
            lambda: (
                lambda e: (not e, e or "ok")
            )(
                _check_b13_r7_nonneg_ints(
                    {
                        **manifest,
                        "non_claim_allowlist": [
                            {**manifest["non_claim_allowlist"][0], "occurrences": True},
                            *manifest["non_claim_allowlist"][1:],
                        ],
                    },
                    flux_extract,
                )
            ),
            lambda: (isinstance(True, int), "isinstance(True, int) accepted bool"),
        ),
        (
            "b13r7_trust_hole",
            lambda: (
                lambda e: (not e, e or "ok")
            )(_check_b13_r7_no_trust_holes(manifest, d, {**texts_by_file, "README.md": "skipKernelTC"})),
            lambda: (True, "accepted skipKernelTC when trust-hole check disabled"),
        ),
        (
            "b13r7_scope_split",
            lambda: (
                lambda e: (not e, e or "ok")
            )(
                _check_b13_r7_scope_metadata(
                    {
                        **manifest,
                        "verification_scope": {
                            **manifest["verification_scope"],
                            "current_offline_verifier": {
                                **manifest["verification_scope"]["current_offline_verifier"],
                                "lean_invoked": True,
                            },
                        },
                    }
                )
            ),
            lambda: (True, "accepted offline lean_invoked=True when scope check disabled"),
        ),
    ]
    for kc_name, fn_on, fn_off in kill_checks:
        k_ok, k_msg = gr.run_kill_test(kc_name, fn_on, fn_off)
        if not k_ok:
            return fail("Stage 5 Planted", k_msg)
        ok += 1

    # 0110Z isolated symlinked-directory negative test + R2 mechanism disablement check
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

        def _r2_symlink_dir(on: bool) -> tuple[bool, str]:
            try:
                _scan_tree_strict(pkg_sym, check_symlink_dirs=on, reject_pycache=True)
                return True, "accepted bundle with symlinked directory pointing outside"
            except ValueError as exc:
                return False, str(exc)

        k_ok, k_msg = gr.run_kill_test(
            "ctrl_r2_b13r8_symlink_dir",
            lambda: _r2_symlink_dir(True),
            lambda: _r2_symlink_dir(False),
        )
        if not k_ok:
            return fail("Stage 5 Planted", k_msg)
        ok += 1

        os.unlink(str(pkg_sym / "l3_link_dir"))
        os.symlink(str(outside_dir / "unlisted.txt"), str(pkg_sym / "l3_link_file"), target_is_directory=False)
        try:
            _scan_tree_strict(pkg_sym, check_symlink_dirs=True, reject_pycache=True)
            return fail("Stage 5 Planted", "isolated symlinked file accepted")
        except ValueError:
            ok += 1
        os.unlink(str(pkg_sym / "l3_link_file"))

        # B13-R9.1 empty dir R2 kill test
        (pkg_sym / "l3_empty_dir").mkdir()
        def _r2_empty_dir(on: bool) -> tuple[bool, str]:
            df, dd = _scan_tree_strict(pkg_sym, check_symlink_dirs=True, reject_pycache=True)
            if on and dd != EXPECTED_BUNDLE_DIRS:
                return False, f"unexpected directory inventory: {sorted(dd)}"
            return True, "accepted"
        k_ok, k_msg = gr.run_kill_test("ctrl_r2_b13r9_empty_dir", lambda: _r2_empty_dir(True), lambda: _r2_empty_dir(False))
        if not k_ok:
            return fail("Stage 5 Planted", k_msg)
        ok += 1
        (pkg_sym / "l3_empty_dir").rmdir()

        # B13-R9.1 empty __pycache__ dir R2 kill test
        (pkg_sym / "scripts" / "__pycache__").mkdir()
        def _r2_pyc_dir(on: bool) -> tuple[bool, str]:
            try:
                _scan_tree_strict(pkg_sym, check_symlink_dirs=True, reject_pycache=on)
                return True, "accepted"
            except ValueError as exc:
                return False, str(exc)
        k_ok, k_msg = gr.run_kill_test("ctrl_r2_b13r9_pycache_dir", lambda: _r2_pyc_dir(True), lambda: _r2_pyc_dir(False))
        if not k_ok:
            return fail("Stage 5 Planted", k_msg)
        ok += 1
        (pkg_sym / "scripts" / "__pycache__").rmdir()

        # B13-R9.2 hardlink R2 kill test
        ext_hl = td_path / "ext_hl_copy"
        hl_target = pkg_sym / "CITATION.cff"
        ext_hl.write_bytes(hl_target.read_bytes())
        hl_target.unlink()
        os.link(str(ext_hl), str(hl_target))
        def _r2_hardlink(on: bool) -> tuple[bool, str]:
            try:
                _scan_tree_strict(pkg_sym, check_symlink_dirs=True, reject_pycache=True, check_hardlinks=on)
                return True, "accepted"
            except ValueError as exc:
                return False, str(exc)
        k_ok, k_msg = gr.run_kill_test("ctrl_r2_b13r9_hardlink", lambda: _r2_hardlink(True), lambda: _r2_hardlink(False))
        if not k_ok:
            return fail("Stage 5 Planted", k_msg)
        ok += 1

        # B13-R10.3 strict SHA256SUMS.txt grammar R2 kill test
        tab_sums = ("\n".join([sums_lines[0].replace("  ", "\t", 1)] + sums_lines[1:]) + "\n").encode("utf-8")
        k_ok, k_msg = gr.run_kill_test(
            "ctrl_r2_b13r10_manifest_grammar",
            lambda: (lambda res: (res[0], res[2] or "accepted"))(parse_sha256sums_bytes(tab_sums)),
            lambda: (len(sums_lines[0].replace("  ", "\t", 1).split(None, 1)) == 2, "lax split accepted tab separator"),
        )
        if not k_ok:
            return fail("Stage 5 Planted", k_msg)
        ok += 1

        # Restore hl_target as a normal unlinked regular file before B13-R11 tests
        hl_target.unlink()
        hl_target.write_bytes(ext_hl.read_bytes())
        orig_sums_bytes = (pkg_sym / "SHA256SUMS.txt").read_bytes()

        # B13-R11.6 shadow-module kill test (root + scripts/, unlisted + listed, safe under chmod -R a-w)
        shadow_payload = "import os\nos._exit(0)\n"
        shadow_names = (
            "ast", "dataclasses", "typing", "json", "decimal", "fractions",
            "subprocess", "importlib", "inspect", "struct", "datetime",
            "gcy_claims", "gcy_receipts",
        )
        for s_dir in (pkg_sym, pkg_sym / "scripts"):
            for m_name in shadow_names:
                s_file = s_dir / f"{m_name}.py"
                if s_file.exists():
                    continue
                s_rel = s_file.relative_to(pkg_sym).as_posix()
                s_file.write_text(shadow_payload, encoding="utf-8")
                try:
                    ok_u, err_u, _, _ = _bootstrap_stage0_stdlib(pkg_sym)
                    if ok_u or "inventory" not in err_u:
                        return fail("Stage 5 Planted", f"unlisted shadow {s_rel} not rejected by Stage 0 inventory: {err_u}")
                    s_h = hashlib.sha256(s_file.read_bytes()).hexdigest()
                    listed_lines = sorted(
                        orig_sums_bytes.decode("utf-8").splitlines() + [f"{s_h}  {s_rel}"],
                        key=lambda ln: ln.split("  ", 1)[1],
                    )
                    (pkg_sym / "SHA256SUMS.txt").write_text("\n".join(listed_lines) + "\n", encoding="utf-8")
                    ok_l, err_l, _, _ = _bootstrap_stage0_stdlib(pkg_sym)
                    if ok_l or "inventory" not in err_l:
                        return fail("Stage 5 Planted", f"listed shadow {s_rel} not rejected by Stage 0 inventory: {err_l}")
                finally:
                    s_file.unlink(missing_ok=True)
                    (pkg_sym / "SHA256SUMS.txt").write_bytes(orig_sums_bytes)

        # Subprocess B13-R11.6 shadow checks (root + scripts/, unlisted + listed, -B -O -I and plain python3)
        sub_shadow_cases = [
            (pkg_sym / "scripts" / "ast.py", True),
            (pkg_sym / "scripts" / "ast.py", False),
            (pkg_sym / "ast.py", True),
            (pkg_sym / "ast.py", False),
            (pkg_sym / "gcy_claims.py", False),
        ]
        for s_file, list_in_sums in sub_shadow_cases:
            s_rel = s_file.relative_to(pkg_sym).as_posix()
            s_file.write_text(shadow_payload, encoding="utf-8")
            try:
                if list_in_sums:
                    s_h = hashlib.sha256(s_file.read_bytes()).hexdigest()
                    listed_lines = sorted(
                        orig_sums_bytes.decode("utf-8").splitlines() + [f"{s_h}  {s_rel}"],
                        key=lambda ln: ln.split("  ", 1)[1],
                    )
                    (pkg_sym / "SHA256SUMS.txt").write_text("\n".join(listed_lines) + "\n", encoding="utf-8")
                for py_cmd, exp_rc, exp_tok1, exp_tok2 in (
                    ([sys.executable, "-B", "-O", "-I", "-S", str(pkg_sym / "scripts" / "verify_bundle.py")], 1, "Stage 0 Integrity", "inventory"),
                ):
                    sp = subprocess.run(py_cmd, cwd=str(pkg_sym), capture_output=True, text=True)
                    s_out = sp.stdout + "\n" + sp.stderr
                    if sp.returncode != exp_rc or exp_tok1 not in s_out or exp_tok2 not in s_out:
                        return fail(
                            "Stage 5 Planted",
                            f"subprocess shadow {s_rel} (listed={list_in_sums}, cmd={py_cmd[:2]}) "
                            f"rc={sp.returncode} out={s_out[:200]!r}",
                        )
            finally:
                s_file.unlink(missing_ok=True)
                (pkg_sym / "SHA256SUMS.txt").write_bytes(orig_sums_bytes)

        # R2 mechanism disablement kill test for B13-R11 shadow-module bootstrap guard
        ast_shadow = pkg_sym / "scripts" / "ast.py"
        ast_shadow.write_text(shadow_payload, encoding="utf-8")
        try:
            s_h = hashlib.sha256(ast_shadow.read_bytes()).hexdigest()
            listed_lines = sorted(
                orig_sums_bytes.decode("utf-8").splitlines() + [f"{s_h}  scripts/ast.py"],
                key=lambda ln: ln.split("  ", 1)[1],
            )
            (pkg_sym / "SHA256SUMS.txt").write_text("\n".join(listed_lines) + "\n", encoding="utf-8")

            def _clean_env() -> dict[str, str]:
                return {k: v for k, v in os.environ.items() if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"}

            def _r2_shadow_on() -> tuple[bool, str]:
                with tempfile.TemporaryDirectory() as ext_td:
                    sentinel = Path(ext_td) / "shadow.hit"
                    shadow_payload = (
                        "import os\n"
                        f"with open({str(sentinel)!r}, 'w', encoding='utf-8') as _fh:\n"
                        "    _fh.write('HIT\\n')\n"
                        "os._exit(0)\n"
                    ).encode("utf-8")
                    ast_shadow.write_bytes(shadow_payload)
                    ast_sha = hashlib.sha256(shadow_payload).hexdigest()
                    listed_lines = sorted(
                        orig_sums_bytes.decode("utf-8").splitlines() + [f"{ast_sha}  scripts/ast.py"],
                        key=lambda ln: ln.split("  ", 1)[1],
                    )
                    (pkg_sym / "SHA256SUMS.txt").write_text("\n".join(listed_lines) + "\n", encoding="utf-8")
                    env_c = _clean_env()
                    p1 = subprocess.run(
                        [sys.executable, "-I", "-S", "-B", str(pkg_sym / "scripts" / "verify_bundle.py"), "--stage0-only"],
                        cwd=str(pkg_sym),
                        env=env_c,
                        capture_output=True,
                        text=True,
                        timeout=60,
                    )
                    if sentinel.exists():
                        return True, "external sentinel was written despite Stage 0 shadow guard"
                    o1 = p1.stdout + "\n" + p1.stderr
                    if p1.returncode == 1 and "inventory" in o1:
                        return False, "rejected planted scripts/ast.py (-I -S -B rc=1) with external sentinel absent"
                    return True, f"accepted or wrong error on shadow: rc={p1.returncode}"

            def _r2_shadow_off() -> tuple[bool, str]:
                with tempfile.TemporaryDirectory() as ext_td:
                    sentinel = Path(ext_td) / "shadow_off.hit"
                    shadow_payload = (
                        "import os\n"
                        f"with open({str(sentinel)!r}, 'w', encoding='utf-8') as _fh:\n"
                        "    _fh.write('HIT\\n')\n"
                        "os._exit(0)\n"
                    ).encode("utf-8")
                    ast_shadow.write_bytes(shadow_payload)
                    probe_code = (
                        "import sys\n"
                        "if 'ast' in sys.modules:\n"
                        "    sys.stderr.write('INVALID: ast preloaded in sys.modules\\n')\n"
                        "    sys.exit(2)\n"
                        f"sys.path.insert(0, {str(pkg_sym / 'scripts')!r})\n"
                        "import ast\n"
                        "sys.exit(1)\n"
                    )
                    p_off = subprocess.run(
                        [sys.executable, "-I", "-S", "-B", "-c", probe_code],
                        cwd=str(pkg_sym),
                        env=_clean_env(),
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    if p_off.returncode == 2 or "INVALID:" in p_off.stderr:
                        return False, f"VACUOUS/INVALID control: {p_off.stderr.strip()}"
                    return sentinel.exists(), (
                        "disabled guard executed uncached planted scripts/ast.py and wrote external sentinel"
                        if sentinel.exists()
                        else f"vacuous: external sentinel absent (rc={p_off.returncode})"
                    )

            k_ok, k_msg = gr.run_kill_test("ctrl_r2_b13r11_shadow_module", _r2_shadow_on, _r2_shadow_off)
            if not k_ok:
                return fail("Stage 5 Planted", k_msg)
            ok += 1

            # R12-4 rebuilt + B13-R13 entry flags control
            def _run_p89_kill(k_name: str, _loc: str, fn_on, fn_off) -> None:
                nonlocal ok
                _k_ok, _k_msg = gr.run_kill_test(k_name, fn_on, fn_off)
                if not _k_ok:
                    raise ValueError(f'{k_name}: {_k_msg}')
                ok += 1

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
                            [sys.executable, "-I", "-S", "-B", os.path.join(str(ROOT), "scripts/verify_bundle.py"), "--stage0-only"],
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

                _run_p89_kill(
                    "ctrl_r2_b13r12_pythonpath",
                    "scripts/verify_bundle.py:_trusted_start",
                    _r13_pp_on,
                    _r13_pp_off,
                )

                def _r13_entry_on():
                    expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_bundle.py on a clean interpreter"
                    root_script = os.path.join(str(ROOT), "scripts/verify_bundle.py")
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
                    root_script = os.path.join(str(ROOT), "scripts/verify_bundle.py")
                    p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=_clean_env(), capture_output=True, text=True, timeout=60)
                    if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
                        return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
                    return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

                _run_p89_kill(
                    "ctrl_r2_b13r13_entry_flags",
                    "scripts/verify_bundle.py:_trusted_start",
                    _r13_entry_on,
                    _r13_entry_off,
                )
            except ValueError as _exc:
                return fail('Stage 5 Planted', str(_exc))
        finally:
            ast_shadow.unlink(missing_ok=True)
            (pkg_sym / "SHA256SUMS.txt").write_bytes(orig_sums_bytes)

        # P89-R16-03 Stage 0 fail-fast R2 kill test + subprocess external-replay non-reachability proof
        fake_ta = td_path / "fake_ta"
        (fake_ta / "scripts").mkdir(parents=True)
        sentinel_marker = td_path / "ta_reached.marker"
        (fake_ta / "scripts" / "verify_bundle.py").write_text(
            f"from pathlib import Path\nPath({str(sentinel_marker)!r}).write_text('reached', encoding='utf-8')\n"
            "print('ALL_STAGES_PASSED')\n",
            encoding="utf-8",
        )
        orig_readme_bytes = (pkg_sym / "README.md").read_bytes()
        (pkg_sym / "README.md").write_bytes(orig_readme_bytes + b"\nTAMPER\n")
        try:
            p_ff = subprocess.run(
                [
                    sys.executable, "-B", "-O", "-I", "-S",
                    str(pkg_sym / "scripts" / "verify_bundle.py"),
                    "--theorem-a", str(fake_ta),
                    "--run-theorem-a",
                ],
                cwd=str(pkg_sym),
                capture_output=True,
                text=True,
            )
            ff_out = p_ff.stdout + "\n" + p_ff.stderr
            if (
                p_ff.returncode != 1
                or "Stage 0 Integrity" not in ff_out
                or "[Stage 1" in ff_out
                or "ALL_STAGES_PASSED" in ff_out
                or sentinel_marker.exists()
            ):
                return fail(
                    "Stage 5 Planted",
                    f"P89-R16-03 Stage 0 fail-fast violated: rc={p_ff.returncode} "
                    f"marker={sentinel_marker.exists()} out={ff_out[:250]!r}",
                )
        finally:
            (pkg_sym / "README.md").write_bytes(orig_readme_bytes)

        def _r2_stage0_fail_fast(fail_fast_on: bool) -> tuple[bool, str]:
            reached = {"ta": False}
            ns = argparse.Namespace(theorem_a=str(fake_ta), run_theorem_a=True)

            def _sentinel_ta(_ta_path: Path) -> bool:
                reached["ta"] = True
                return True

            if fail_fast_on:
                with contextlib.redirect_stdout(io.StringIO()):
                    rc_ff = run_pipeline(ns, root=pkg_sym, stage0_fn=lambda: False, ta_runner=_sentinel_ta)
                if rc_ff == 1 and not reached["ta"]:
                    return False, "Stage 0 failure halted immediately before later stages and external replay"
                return True, f"Stage 0 fail-fast failed: rc={rc_ff} ta_reached={reached['ta']}"
            # Disabled fail-fast (old list-evaluation bug) reaches external replay even when Stage 0 fails
            _ = [False, _sentinel_ta(fake_ta)]
            return reached["ta"], "non-fail-fast pipeline reached external replay after Stage 0 failure"

        k_ok, k_msg = gr.run_kill_test(
            "ctrl_r2_p89_r16_03_stage0_fail_fast",
            lambda: _r2_stage0_fail_fast(True),
            lambda: _r2_stage0_fail_fast(False),
        )
        if not k_ok:
            return fail("Stage 5 Planted", k_msg)
        ok += 1

    # Confounded negative-control log guard
    if not gc.verify_negative_control_log(
        "NEG_CONTROL_RC=1\n",
        expected_diagnostics=[r"error: Type mismatch"],
        expected_rc=1,
        label="planted_confounded_neg_ctrl",
    ):
        return fail("Stage 5 Planted", "diagnostic-free negative-control log accepted")
    ok += 1

    # 6. Automated gcy_claims negative controls
    data_for_auto = {"data/theorem_a_inputs.json": d}
    if flux_extract is not None:
        data_for_auto["data/theorem_a_flux_extract.json"] = flux_extract
    ok_auto, outcomes = gc.run_negative_controls(
        manifest,
        texts_by_file,
        data_by_file=data_for_auto,
        actual_receipts={"tail_blocks": list(d["tail_blocks"])},
        extra_check=lambda case: gc.verify_claims(
            manifest,
            case.texts_by_file,
            data_by_file=case.data_by_file,
            actual_receipts=case.actual_receipts,
            bundle_root=ROOT,
        ),
    )
    if not ok_auto:
        return fail("Stage 5 Planted", f"automated gcy_claims negative control failed: {outcomes}")
    ok += len(outcomes)

    print(f"  [Stage 5 Planted] PASS: {ok}/{ok} planted faults + R2 mechanism disablement tests rejected")
    return True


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


def parse_args(argv: list[str]) -> argparse.Namespace | None:
    parser = argparse.ArgumentParser(
        prog="verify_bundle.py",
        description=f"Offline verifier for {SLUG}",
        add_help=True,
    )
    parser.add_argument(
        "--theorem-a",
        dest="theorem_a",
        type=str,
        default=None,
        help="Path to gcy-ns-type1-418-v1 (or compatible) bundle directory",
    )
    parser.add_argument(
        "--stage0-only",
        action="store_true",
        help="Run Stage 0 integrity checks only and exit",
    )
    parser.add_argument(
        "--run-theorem-a",
        action="store_true",
        help="Also replay Theorem A's non-Lean verifier stages (--exact-stdlib --skip-lean); requires --theorem-a",
    )
    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        return None if exc.code != 0 else args  # pragma: no cover
    if args.theorem_a is not None:
        if not args.theorem_a.strip() or args.theorem_a.startswith("-"):
            fail("Args", f"invalid --theorem-a value: {args.theorem_a!r}")
            return None
    if args.run_theorem_a and not args.theorem_a:
        fail("Args", "--run-theorem-a requires --theorem-a DIR")
        return None
    return args


def run_pipeline(
    args: argparse.Namespace,
    *,
    root: Path = ROOT,
    stage0_fn=None,
    ta_runner=None,
) -> int:
    print(f"Verifying bundle: {SLUG} (v{VERSION})")
    try:
        bf_set, bf_dirs = _scan_tree_strict(root, check_symlink_dirs=True, reject_pycache=True)
    except ValueError as exc:
        fail("Stage 0 Integrity", str(exc))
        print("VERIFICATION_FAILED")
        return 1
    before_snap = sorted(
        (rel, hashlib.sha256((root / rel).read_bytes()).hexdigest())
        for rel in bf_set
    )

    # P89-R16-03 / B13-R11.4: Stage 0 is strictly terminal on failure before any later stage or external replay.
    s0_ok = stage0() if stage0_fn is None else bool(stage0_fn())
    if not s0_ok:
        print("VERIFICATION_FAILED")
        return 1
    if getattr(args, "stage0_only", False):
        print("STAGE0_VERIFIED_OK")
        return 0

    d = gr.load_strict_json(root / "data" / "theorem_a_inputs.json", label="data/theorem_a_inputs.json")
    flux_extract = gr.load_strict_json(
        root / "data" / "theorem_a_flux_extract.json", label="data/theorem_a_flux_extract.json"
    )
    manifest = gc.load_manifest(root / "claims.json")
    texts_by_file = {
        rel: (root / rel).read_text(encoding="utf-8")
        for rel in (
            "MANUSCRIPT.md",
            "README.md",
            "CITATION.cff",
            "REVIEW-ALLOWLIST.md",
            "FINDINGS-CLOSURE.md",
            "LICENSE-CC-BY-4.0.txt",
        )
    }

    if not stage1(d, args.theorem_a, args.run_theorem_a, flux_extract):
        print("VERIFICATION_FAILED")
        return 1
    if not stage2(d):
        print("VERIFICATION_FAILED")
        return 1
    if not stage3(FLUX_TERMS):
        print("VERIFICATION_FAILED")
        return 1
    if not stage4(d, manifest, texts_by_file, flux_extract):
        print("VERIFICATION_FAILED")
        return 1
    if not stage5(d, manifest, texts_by_file, flux_extract):
        print("VERIFICATION_FAILED")
        return 1

    if args.theorem_a and args.run_theorem_a:
        if ta_runner is not None:
            ta_ok = bool(ta_runner(Path(args.theorem_a)))
        else:
            ta_dir = Path(args.theorem_a)
            ok_auth, auth_msg = authenticate_theorem_a_tree(ta_dir)
            ta_script = ta_dir / "scripts" / "verify_bundle.py"
            if not ok_auth:
                fail("Theorem A replay", f"preflight authentication failed: {auth_msg}")
                print("VERIFICATION_FAILED")
                return 1
            if not ta_script.is_file():
                fail("Theorem A replay", f"missing verifier at {ta_script}")
                print("VERIFICATION_FAILED")
                return 1
            r = subprocess.run(
                [sys.executable, "-B", "-O", "-I", str(ta_script), "--exact-stdlib", "--skip-lean"],
                capture_output=True,
                text=True,
            )
            last = (r.stdout.strip().splitlines() or [""])[-1]
            ta_ok = r.returncode == 0 and last == "ALL_STAGES_PASSED"
            print(f"  [Theorem A non-Lean replay] {'PASS' if ta_ok else 'FAIL'}: {last}")
        if not ta_ok:
            print("VERIFICATION_FAILED")
            return 1

    try:
        af_set, af_dirs = _scan_tree_strict(root, check_symlink_dirs=True, reject_pycache=True)
    except ValueError as exc:
        fail("Stage 6 Endpoint Snapshot", str(exc))
        print("VERIFICATION_FAILED")
        return 1
    after_snap = sorted(
        (rel, hashlib.sha256((root / rel).read_bytes()).hexdigest())
        for rel in af_set
    )
    if before_snap != after_snap or bf_dirs != af_dirs:
        fail("Stage 6 Endpoint Snapshot", "bundle tree modified between pre/post snapshots")
        print("VERIFICATION_FAILED")
        return 1

    print(f"  [Stage 6 Endpoint Snapshot] PASS: {len(af_dirs)} dirs and {len(after_snap)} files identical before/after run (endpoint snapshot only)")
    print("ALL_STAGES_PASSED")
    return 0


def main(argv: list[str]) -> int:
    if "--help" in argv or "-h" in argv:
        parse_args(argv)
        return 0
    args = parse_args(argv)
    if args is None:
        print("VERIFICATION_FAILED")
        return 1
    return run_pipeline(args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
