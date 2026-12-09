#!/usr/bin/env python3
"""Offline verifier for gcy-zkvm-sp1-v610-soundness-audit-v1-r2.11 (v1.1.8, gcy-claims-v2.5).

Honest boundary:
- Automated verification validates structural integrity, strict JSON parsing, exact file
  inventory, pinned toolchain/section digests, correspondence ledger metadata, fresh pure-Python
  re-execution of 8 reduced-polynomial negative controls + 7/7 LtChip reference traces +
  184 deterministic DivRem SMT-LIB2 query hash reconstructions, and inventory/integrity checks
  of 7 historical Z3 4.8.12 JSON receipt files + 28 archived SAT control witness records
  (without invoking Z3 or evaluating archived Z3 SAT assignments offline).

Pure Python 3 stdlib, zero AST assert statements across all .py files. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
"""

from __future__ import annotations

import os
import sys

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

_ROOT_ABS = os.path.dirname(os.path.abspath(__file__))
_ROOT_REAL = os.path.realpath(_ROOT_ABS)


def _is_inside_root(entry: str) -> bool:
    if entry in ("", "."):
        return True
    try:
        rp = os.path.realpath(entry)
    except OSError:
        return False
    return rp == _ROOT_REAL or rp.startswith(_ROOT_REAL + os.sep)


sys.path[:] = [p for p in sys.path if not _is_inside_root(p)]
sys.dont_write_bytecode = True

import argparse
import copy
import hashlib
import importlib.util
import json
import re
import shutil
import stat
import tempfile
import zlib
from pathlib import Path
from typing import Any

ROOT = Path(_ROOT_ABS)
SCRIPTS_DIR = ROOT / "scripts"
SLUG = "gcy-zkvm-sp1-v610-soundness-audit-v1-r2.11"
VERSION = "1.1.11"
COMMIT_HASH = "92ce7cfae507be0ce6e54a84fc2f7e2b64c1021e"

P = 2130706433
BASE_U16 = 1 << 16
INV_8 = pow(8, P - 2, P)
INV_256 = pow(256, P - 2, P)
INV_65536 = pow(65536, P - 2, P)

EXPECTED_DIVREM_OPCODES = ["div", "divu", "rem", "remu", "divw", "remw", "divuw", "remuw"]
EXPECTED_DIVREM_SPEC_DIVISORS = (
    "0x0", "0x1", "0x2", "0x3", "0x7", "0x7fff", "0x8000", "0xffff",
    "0x10000", "0x7fffffff", "0x80000000", "0xffffffff",
    "0x100000000", "0x7fffffffffffffff", "0x8000000000000000", "0xffffffffffffffff",
)
EXPECTED_DIVREM_DUAL_DIVISORS = (
    "0x0", "0x1", "0x2", "0x3", "0x80000000", "0x8000000000000000", "0xffffffffffffffff",
)

PINNED_DIRS = frozenset({"data", "paper", "scripts"})
EXPECTED_BUNDLE_DIRS = PINNED_DIRS

REQUIRED_FILES = (
    "README.md",
    "CITATION.cff",
    "REPORT.md",
    "NOTICE.md",
    "FINDINGS-CLOSURE.md",
    "REVIEW-ALLOWLIST.md",
    "claims.json",
    "verify.py",
    f"paper/{SLUG}.tex",
    f"paper/{SLUG}.pdf",
    "data/smt_scan_results.json",
    "data/divrem_results.json",
    "data/mem_chips_results.json",
    "data/ops_field_results.json",
    "data/field_sqrt_results.json",
    "data/poly_eval_results.json",
    "data/constraint_correspondence_ledger.json",
    "data/sat_control_witnesses.json",
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "scripts/gadget_spec.py",
    "scripts/smt_scan.py",
    "scripts/divrem_spec.py",
    "scripts/divrem_scan.py",
    "scripts/mem_chips_scan.py",
    "scripts/ops_field_scan.py",
    "scripts/poly_eval_all.py",
    "scripts/verify_poly_controls.py",
)

TEXT_FILES = (
    "README.md",
    "CITATION.cff",
    "REPORT.md",
    "NOTICE.md",
    "FINDINGS-CLOSURE.md",
    "REVIEW-ALLOWLIST.md",
    f"paper/{SLUG}.tex",
)

PINNED_FILE_DIGESTS = {
    "CITATION.cff": "b063e5b65dfbe4c87c66e36effe3bd776a33b11da70556888e7b3c6b950ac383",
    "FINDINGS-CLOSURE.md": "95cd6a8b76643a78c19d759da89ba6ffea10444a03d798a6da0fcc548449c099",
    "NOTICE.md": "4fcbd37343230c0f45316e77f27e2432e5cc8570459e8968f38c01113362fb76",
    "README.md": "af99a7358772328f4f29e06f6244c9762dd90eccf5e6ee6ded3ac6623927074c",
    "REPORT.md": "68092233800c4e5bd61b3fda663bc0f782a0890c8115fa82cf59fadbb3eee5cf",
    "REVIEW-ALLOWLIST.md": "b470de8a91cd78427e6bf3f49d9ddcf60522f475d2fbe9a242a87f5cb5b5d4fc",
    "claims.json": "829c73a58465dbecab36d606bffb6a56180827659c005a124da924724d33ac78",
    "data/constraint_correspondence_ledger.json": "5823fa0325cc7aa17b1016d3df8779238d2bef847bcbbf5b736b93953b325508",
    "data/divrem_results.json": "434ef54a58cae86d6e5bde6d7cf6d5d7e6444ae86b5ac0f7f1343930c70ce4e3",
    "data/field_sqrt_results.json": "909a18f4a08b74409e9aca43475f680ffd3c5859b25624c4f6bb30b012ae1194",
    "data/mem_chips_results.json": "18efb4563f82c7596ac654cda18b1d1be45f220ca76a268d4b95c53488f732a5",
    "data/ops_field_results.json": "24c81b759944d824746382bb5d7cfe9ad20c8644012775c8819e1c56feba8839",
    "data/poly_eval_results.json": "848514eea5577369775c3dbe665c4f557c84a3854c667f3f36f28e1c40894aeb",
    "data/sat_control_witnesses.json": "a152393c33a68fc2fda471054fc729134b19c246f6a7bf26e3cab1ee1d61684e",
    "data/smt_scan_results.json": "629d1737059df243acc59744929ede7302e2ed64b151fa1e63744d6eca86783f",
    "paper/gcy-zkvm-sp1-v610-soundness-audit-v1-r2.11.pdf": "5770259d20fe40d4c8cba25e8af726374db92919d2f90b2cb541d3aad1ef6036",
    "paper/gcy-zkvm-sp1-v610-soundness-audit-v1-r2.11.tex": "2af3258f47d724bf759abdaddee57c5215793c87e08cc630b4b7893bbae97def",
    "scripts/divrem_scan.py": "4586159bd03473446cfafde47504ae5a2c6c01df033a6e4a5b9165d3372d2474",
    "scripts/divrem_spec.py": "7b881416389ee8a9d6ec4c51fd373d06b51e2ebc5d5121ba540790578e2a53bc",
    "scripts/gadget_spec.py": "3d8691c7b70c19dca8252aace35bf9697b5fffb106f0253107e2bf139933594d",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
    "scripts/mem_chips_scan.py": "6c4dcf674367d5e8dd8d273044a004928c03ce04a7a2f9aabc0724b3a80d0258",
    "scripts/ops_field_scan.py": "2d38c8ddfcdd3c9fa2de080078932d41495ddb773c576c030c7272bb798630b2",
    "scripts/poly_eval_all.py": "fcb0dce7d7a990104a2716851e429f23136aecf0a728ff93d348f345f3b2fe18",
    "scripts/smt_scan.py": "294bbc3827301c0d62d6d76a6b25f2d794730c90a93894619c3502cf9e6ec622",
    "scripts/verify_poly_controls.py": "143e6fd8ce0b6c1e2c58ab7b8ab45d56b41c7cd491b80b02ba085f74a2340d15",
}

_BOOTSTRAP_SUMS_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\s*/](?:[^\r\n\t]*[^\s])?)$")


def _check_bootstrap_state(
    root: Path,
    *,
    enforce_exact_file_inventory: bool = True,
) -> tuple[bool, str]:
    try:
        rst = os.stat(root)
    except OSError as exc:
        return False, f"cannot stat root: {exc}"
    if not stat.S_ISDIR(rst.st_mode):
        return False, "root is not a directory"

    actual_dirs: set[str] = set()
    actual_files: set[str] = set()
    for dp, dns, fns in os.walk(root, followlinks=False):
        for d in sorted(dns):
            dfull = Path(dp) / d
            rel_d = dfull.relative_to(root).as_posix()
            dst = os.lstat(dfull)
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                return False, f"symlink/non-dir entry: {rel_d}"
            if d == "__pycache__":
                return False, f"forbidden __pycache__ directory: {rel_d}"
            actual_dirs.add(rel_d)
        for fn in sorted(fns):
            full = Path(dp) / fn
            rel = full.relative_to(root).as_posix()
            fst = os.lstat(full)
            if os.path.islink(full) or stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                return False, f"symlink/non-regular file: {rel}"
            if fst.st_nlink != 1:
                return False, f"forbidden hardlinked file (st_nlink={fst.st_nlink}): {rel}"
            if fn.endswith((".pyc", ".pyo")):
                return False, f"forbidden bytecode file: {rel}"
            actual_files.add(rel)

    if actual_dirs != set(PINNED_DIRS):
        return False, f"directory inventory mismatch: actual={sorted(actual_dirs)} expected={sorted(PINNED_DIRS)}"

    expected_files = set(PINNED_FILE_DIGESTS) | {"verify.py", "SHA256SUMS.txt"}
    if enforce_exact_file_inventory and actual_files != expected_files:
        missing = sorted(expected_files - actual_files)
        extra = sorted(actual_files - expected_files)
        return False, f"file inventory mismatch: missing={missing} extra={extra}"

    if "SHA256SUMS.txt" not in actual_files:
        return False, "missing SHA256SUMS.txt"
    sums_p = root / "SHA256SUMS.txt"
    sums_raw = sums_p.read_bytes()
    if b"\r" in sums_raw or not sums_raw.endswith(b"\n"):
        return False, "SHA256SUMS.txt must use LF endings with trailing LF"
    try:
        sums_decoded = sums_raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return False, f"SHA256SUMS.txt invalid UTF-8: {exc}"
    seen_p: list[str] = []
    sums_map: dict[str, str] = {}
    for idx, ln in enumerate(sums_decoded.split("\n")[:-1], 1):
        m = _BOOTSTRAP_SUMS_LINE_RE.fullmatch(ln)
        if not m:
            return False, f"SHA256SUMS.txt:{idx} non-canonical grammar"
        digest_h, rel_p = m.group(1), m.group(2)
        if rel_p.startswith("./") or rel_p.startswith("/") or "//" in rel_p or "\\" in rel_p or ".." in rel_p.split("/"):
            return False, f"SHA256SUMS.txt:{idx} non-canonical path {rel_p!r}"
        if rel_p in sums_map:
            return False, f"SHA256SUMS.txt:{idx} duplicate path {rel_p!r}"
        seen_p.append(rel_p)
        sums_map[rel_p] = digest_h
    if seen_p != sorted(seen_p):
        return False, "SHA256SUMS.txt paths are not sorted"

    expected_sums_keys = set(PINNED_FILE_DIGESTS) | {"verify.py"}
    if enforce_exact_file_inventory and set(sums_map.keys()) != expected_sums_keys:
        missing_s = sorted(expected_sums_keys - set(sums_map.keys()))
        extra_s = sorted(set(sums_map.keys()) - expected_sums_keys)
        return False, f"SHA256SUMS.txt inventory mismatch: missing={missing_s} extra={extra_s}"

    for rel_s, exp_h in sorted(PINNED_FILE_DIGESTS.items()):
        sp = root / rel_s
        if rel_s not in actual_files or not sp.is_file():
            return False, f"missing pinned file: {rel_s}"
        got_h = hashlib.sha256(sp.read_bytes()).hexdigest()
        if got_h != exp_h:
            return False, f"pinned file digest mismatch: {rel_s}"
        if sums_map.get(rel_s) != exp_h:
            return False, f"SHA256SUMS.txt digest mismatch for pinned file: {rel_s}"

    vp = root / "verify.py"
    if "verify.py" not in actual_files or not vp.is_file():
        return False, "missing verify.py"
    if sums_map.get("verify.py") != hashlib.sha256(vp.read_bytes()).hexdigest():
        return False, "SHA256SUMS.txt digest mismatch for verify.py"

    return True, f"bootstrap authenticated ({len(PINNED_FILE_DIGESTS)}/{len(PINNED_FILE_DIGESTS)} pinned files, {len(actual_files)} exact files, {len(actual_dirs)} exact dirs)"


def _bootstrap_authenticate(root: Path) -> None:
    ok, msg = _check_bootstrap_state(root, enforce_exact_file_inventory=True)
    if not ok:
        print(f"FAIL [Stage 0 Bootstrap]: {msg}", file=sys.stderr)
        raise SystemExit(1)


def _load_authenticated_module(mod_name: str, rel_path: str) -> Any:
    if rel_path not in PINNED_FILE_DIGESTS:
        print(f"FAIL [Stage 0 Bootstrap]: unpinned module load requested: {rel_path}", file=sys.stderr)
        raise SystemExit(1)
    mod_path = ROOT / rel_path
    spec = importlib.util.spec_from_file_location(mod_name, str(mod_path))
    if spec is None or spec.loader is None:
        print(f"FAIL [Stage 0 Bootstrap]: cannot build module spec for {rel_path}", file=sys.stderr)
        raise SystemExit(1)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


_INTERP_FLAGS = ",".join(
    fl for fl, en in (("I", sys.flags.isolated), ("S", sys.flags.no_site), ("B", sys.flags.dont_write_bytecode), ("O", sys.flags.optimize)) if en
)
print(f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={_INTERP_FLAGS}", flush=True)
_bootstrap_authenticate(ROOT)
if "--stage0-only" in sys.argv[1:]:
    print("  [Stage 0 Integrity] PASS: bootstrap authenticated")
    print("STAGE0_VERIFIED_OK")
    raise SystemExit(0)
ds = _load_authenticated_module("divrem_spec", "scripts/divrem_spec.py")
dscan = _load_authenticated_module("divrem_scan", "scripts/divrem_scan.py")
gs = _load_authenticated_module("gadget_spec", "scripts/gadget_spec.py")
gc = _load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
gr = _load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")

EXPECTED_MANIFEST_SECTION_SHA256 = {
    "claims": "c5f0474799565b1e7d1b524f526b4c87c0822e19e86244cb474b58be64d9c402",
    "receipts": "80995f85a4acfbda45b1636ffbcb4c64b4bec74306819248017233d4f3e4dcc9",
    "generated_blocks": "a6688905bc8b24074edfb197a798ae7290743616a0c166815f3946657e17e38a",
    "doc_coverage": "c5b7730fb6e4c3a15e597aa9aba1bb3bf7ca62cf995333cb6555003291d49760",
    "non_claim_allowlist": "f2277b243b32a02564e82f607f9933ca872e3cfe0feb9b3a71be9c48aaabede2",
    "allowed_free_prose": "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945",
    "verification_scope": "6aab25eb24ac7ff058590b551ca46e6eeb0d789620daacc5492e2b17fa1bd9ce",
    "toolchain": "3556dddd0c44c5481bde1dbdbce8daec546567a46feb55be83dcc0c768a5d682",
}

EXPECTED_PINNED_CLAIMS_FIELDS = {
    "schema_version": "gcy-claims-v2.5",
    "bundle_id": SLUG,
    "version": VERSION,
    "release_state": "DRAFT",
    "publication_authorized": False,
    "external_specialist_review": "OPEN",
    "verification_scope.lean_invoked": False,
    "verification_scope.z3_invoked": False,
    "verification_scope.historical_z3_executed": True,
    "verification_scope.offline_python_replayed": True,
    "required_files": list(REQUIRED_FILES),
    "text_files": list(TEXT_FILES),
    "toolchain.python_version": "3.14.10",
    "toolchain.gcy_claims_sha256": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "toolchain.gcy_receipts_sha256": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
}

EXPECTED_CLOSURE_IDS = (
    "SP1-01",
    "SP1-02",
    "SP1-03",
    "SP1-04",
    "SP1-05",
    "SP1-06",
    "SP1-R12-01",
    "SP1-R12-02",
    "SP1-R12-03",
    "SP1-R12-04",
    "SP1-R12-05",
    "SP1-R12-06",
    "SP1-R12-07",
    "SP1-R12-RESEARCH",
    "SP1-R13-01",
    "B13-R1",
    "B13-R2",
    "B13-R3",
    "B13-R4",
    "B13-R5",
    "B13-R6",
    "B13-R7",
    "B13-R9",
    "SP1-R16-01",
    "SP1-R16-02",
    "B13-R10",
    "B13-R11",
    "SP1-R17-01",
    "SP1-R17-02",
    "SP1-R17-03",
    "SP1-R17-B12-5",
    "B13-R12",
    "SP1-R18-01",
    "SP1-R18-02",
    "B13-R13",
)
EXPECTED_PDF_PAGES = 3
TRUST_HOLE_TOKENS = ("skipKernelTC", "debug.", "sorryAx", "native_decide", "Lean.ofReduceBool")
CLOSURE_ID_RE = re.compile(r"^\| `((?:SP1-0[1-6]|SP1-R12-\d+|SP1-R12-RESEARCH|SP1-R13-\d+|SP1-R16-\d+|SP1-R17-(?:\d+|B12-5)|SP1-R18-\d+|B13-R\d+))` \|", re.MULTILINE)
CLOSURE_ROW_RE = re.compile(r"^\| `((?:SP1-0[1-6]|SP1-R12-\d+|SP1-R12-RESEARCH|SP1-R13-\d+|SP1-R16-\d+|SP1-R17-(?:\d+|B12-5)|SP1-R18-\d+|B13-R\d+))` \| `([^`]+)` \|", re.MULTILINE)

LOCAL_MARKERS = (
    "d" + ":\\",
    "d" + ":/",
    "c:" + "\\users",
    "c:" + "/users",
    "/ho" + "me/",
    "/ro" + "ot/",
    "/mn" + "t/",
    "/us" + "ers/",
    "/tm" + "p/",
    "bo" + "unty",
)
TEXT_EXTS = (".md", ".txt", ".py", ".sh", ".json", ".lean", ".toml", ".tex", ".log", ".cff", ".yaml", ".yml")


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def fail(stage: str, msg: str) -> bool:
    print(f"  [{stage}] FAIL: {msg}")
    return False


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def snapshot_tree(
    root: Path,
    *,
    walk_fn: Any = os.walk,
    lstat_fn: Any = os.lstat,
    reject_symlinks: bool = True,
) -> dict[str, tuple[str | int, str]]:
    snap: dict[str, tuple[str | int, str]] = {}
    root_st = os.stat(root)
    if not stat.S_ISDIR(root_st.st_mode):
        snap["."] = ("NONREGULAR", "")
        return snap

    for dp, dns, fns in walk_fn(root, followlinks=not reject_symlinks):
        kept_dns: list[str] = []
        for dn in sorted(dns):
            dfull = Path(dp) / dn
            drel = dfull.relative_to(root).as_posix()
            if os.path.islink(dfull):
                if reject_symlinks:
                    snap[drel] = ("SYMLINK", "")
                else:
                    kept_dns.append(dn)
                continue
            dst = lstat_fn(dfull)
            if stat.S_ISLNK(dst.st_mode):
                if reject_symlinks:
                    snap[drel] = ("SYMLINK", "")
                else:
                    kept_dns.append(dn)
            elif not stat.S_ISDIR(dst.st_mode):
                snap[drel] = ("NONREGULAR", "")
            else:
                kept_dns.append(dn)
                if dn == "__pycache__":
                    snap[f"PYCACHE:{drel}"] = ("PYCACHE_DIR", drel)
                else:
                    snap[f"DIR:{drel}"] = ("DIR", drel)
        dns[:] = kept_dns

        for fn in sorted(fns):
            full = Path(dp) / fn
            rel = full.relative_to(root).as_posix()
            if os.path.islink(full):
                if reject_symlinks:
                    snap[rel] = ("SYMLINK", "")
                    continue
            fst = lstat_fn(full)
            if stat.S_ISLNK(fst.st_mode):
                if reject_symlinks:
                    snap[rel] = ("SYMLINK", "")
                    continue
                raw = full.read_bytes()
                snap[rel] = (len(raw), sha256_bytes(raw))
            elif not stat.S_ISREG(fst.st_mode):
                snap[rel] = ("NONREGULAR", "")
            elif fst.st_nlink != 1:
                snap[rel] = ("HARDLINK", str(fst.st_nlink))
            else:
                raw = full.read_bytes()
                snap[rel] = (len(raw), sha256_bytes(raw))
    return snap


def read_text(rel: str) -> str:
    return (ROOT / rel).read_text(encoding="utf-8")


def is_prime_deterministic(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_manifest_integrity(
    sums_data: bytes | str,
    tree_files: dict[str, tuple[str | int, str]],
    *,
    reject_pycache: bool = True,
    expected_files: tuple[str, ...] = REQUIRED_FILES,
    check_dir_inventory: bool = True,
    check_hardlinks: bool = True,
    strict_manifest_grammar: bool = True,
) -> tuple[bool, str, dict[str, str]]:
    raw_bytes = sums_data.encode("utf-8") if isinstance(sums_data, str) else sums_data
    if strict_manifest_grammar:
        listed, parse_errs = gr.parse_strict_sha256sums(raw_bytes, label="SHA256SUMS.txt")
        if parse_errs:
            return False, "; ".join(parse_errs), {}
    else:
        listed = {}
        for raw_line in raw_bytes.decode("utf-8").splitlines():
            line = raw_line.strip()
            if not line:
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                return False, f"malformed SHA256SUMS line: {line!r}", {}
            digest, rel = parts[0].lower(), parts[1].strip()
            if rel.startswith("./"):
                rel = rel[2:]
            if rel in listed:
                return False, f"duplicate entry in SHA256SUMS.txt: {rel}", {}
            if not gr.HEX64_RE.fullmatch(digest):
                return False, f"invalid SHA-256 hex for {rel}: {digest}", {}
            listed[rel] = digest

    actual_dirs: set[str] = set()
    for rel, meta in tree_files.items():
        if meta[0] == "DIR":
            actual_dirs.add(meta[1])
            continue
        if meta[0] == "SYMLINK":
            return False, f"symlink prohibited in bundle: {rel}", {}
        if meta[0] == "NONREGULAR":
            return False, f"non-regular filesystem entry prohibited in bundle: {rel}", {}
        if meta[0] == "HARDLINK":
            if check_hardlinks:
                return False, f"hardlinked regular file prohibited in bundle (st_nlink={meta[1]}): {rel}", {}
            continue
        if meta[0] == "PYCACHE_DIR":
            if reject_pycache:
                return False, f"bytecode directory prohibited in bundle: {meta[1]}", {}
            continue
        if rel == "SHA256SUMS.txt":
            continue
        if rel not in listed:
            return False, f"unlisted file in bundle: {rel}", {}
        if meta[1] != listed[rel]:
            return False, f"SHA-256 mismatch for {rel}: got {meta[1]} expected {listed[rel]}", {}

    if check_dir_inventory and actual_dirs != set(PINNED_DIRS):
        missing_d = sorted(set(PINNED_DIRS) - actual_dirs)
        extra_d = sorted(actual_dirs - set(PINNED_DIRS))
        return False, f"directory inventory mismatch: missing={missing_d} extra={extra_d}", {}

    disk_file_keys = [k for k, m in tree_files.items() if m[0] not in ("DIR", "PYCACHE_DIR", "SYMLINK", "NONREGULAR", "HARDLINK")]
    disk_inv_errs = gr.check_exact_file_inventory(
        disk_file_keys,
        expected_files,
        excluded=("SHA256SUMS.txt",),
        reject_pycache=reject_pycache,
        label="disk",
    )
    if disk_inv_errs:
        return False, "; ".join(disk_inv_errs), {}

    sums_inv_errs = gr.check_exact_file_inventory(
        listed.keys(),
        expected_files,
        excluded=(),
        reject_pycache=reject_pycache,
        label="SHA256SUMS",
    )
    if sums_inv_errs:
        return False, "; ".join(sums_inv_errs), {}

    return True, f"{len(listed)}/{len(listed)} exact sealed files verified", listed


def eval_reduced_poly_controls() -> tuple[bool, str, dict[str, tuple[bool, bool]]]:
    def check_lb(b, c, mem, ob, sel_limb, low_b, sel_byte, msb, is_lb, is_lbu, drop=None):
        addr = [((b[i] + c[i]) & 0xFFFF) for i in range(3)]
        aligned0 = (addr[0] - 4 * ob[2] - 2 * ob[1] - ob[0]) % P
        if drop != "addr_align_range13" and not (0 <= (aligned0 * INV_8) % P < (1 << 13)):
            return False
        if (addr[1] + addr[2]) % P == 0:
            return False
        idx = 2 * ob[2] + ob[1]
        if sel_limb != mem[idx]:
            return False
        byte1 = ((sel_limb - low_b) * INV_256) % P
        if drop != "byte_u8" and not (0 <= low_b < 256 and 0 <= byte1 < 256):
            return False
        if sel_byte != (byte1 if ob[0] else low_b):
            return False
        if is_lb and drop != "msb_range" and not (0 <= (2 * sel_byte - msb * 256) % P < 256):
            return False
        return True

    def check_lh(mem, ob, sel_half, msb, is_lh, is_lhu, drop=None):
        if drop != "half_select" and sel_half != mem[2 * ob[1] + ob[0]]:
            return False
        if is_lh and drop != "msb_range" and not (0 <= (2 * sel_half - msb * BASE_U16) % P < BASE_U16):
            return False
        return True

    def check_sb(a0, mem, ob, mem_limb, reg_lo, mem_lo, sv, drop=None):
        idx = 2 * ob[2] + ob[1]
        if mem_limb != mem[idx]:
            return False
        reg_hi = ((a0 - reg_lo) * INV_256) % P
        if drop != "reg_u8" and not (0 <= reg_lo < 256 and 0 <= reg_hi < 256):
            return False
        mem_hi = ((mem_limb - mem_lo) * INV_256) % P
        if drop != "mem_u8" and not (0 <= mem_lo < 256 and 0 <= mem_hi < 256):
            return False
        inc = ((reg_lo - mem_lo) * (1 - ob[0]) + 256 * (reg_lo - mem_hi) * ob[0]) % P
        for i in range(4):
            exp = (mem[i] + inc) % P if i == idx else mem[i]
            if sv[i] != exp:
                return False
        return True

    def check_sh(a0, mem, ob, sv, drop=None):
        idx = 2 * ob[1] + ob[0]
        if drop != "store_eq":
            for i in range(4):
                exp = a0 if i == idx else mem[i]
                if sv[i] != exp:
                    return False
        return True

    def check_subw(a, b, v, drop=None):
        carry = 1
        for i in range(2):
            if not (0 <= v[i] < BASE_U16):
                return False
            carry = ((a[i] + BASE_U16 - 1 - b[i] - v[i] + carry) * INV_65536) % P
            if drop != "carry_bool" and carry not in (0, 1):
                return False
        return True

    def check_syscall(addr, len_val=32, drop=None):
        sum_top = (addr[1] + addr[2]) % P
        if drop != "stack_guard" and sum_top == 0:
            return False
        is_max = 1 if (sum_top - 2 * 65535) % P == 0 else 0
        if drop != "range13" and not (0 <= ((addr[0] + is_max * len_val) * INV_8) % P < (1 << 13)):
            return False
        return True

    def check_sp1word(v, bit, drop=None):
        top = (P - 1) >> 16
        if drop != "upper_zero" and (v[2] != 0 or v[3] != 0):
            return False
        if not (0 <= (v[1] - top + bit * BASE_U16) % P < BASE_U16):
            return False
        if drop != "zero_low" and bit == 0 and v[0] != 0:
            return False
        return True

    def check_eval_field(v, w, offset=32768, drop=None):
        if drop != "witness_u16" and any(not (0 <= wi < BASE_U16) for wi in w):
            return False
        for k in range(len(v)):
            hi = (w[k - 1] - offset) if k > 0 else 0
            lo = (w[k] - offset) if k < len(w) else 0
            if (v[k] % P) != (hi - 256 * lo) % P:
                return False
        return True

    delta = (P + 255) // 256
    fake_w0 = 32768 + delta
    v_fake = [-255, delta, 0, 0, 0, 0, 0]
    cases = [
        ("LoadByteChip_drop_byte_u8", lambda d: check_lb([0, 1, 0, 0], [0, 0, 0, 0], [0x0100, 0, 0, 0], [0, 0, 0], 0x0100, 256, 256, 0, 0, 1, drop=d), "byte_u8"),
        ("LoadHalfChip_drop_msb_range", lambda d: check_lh([0x8000, 0, 0, 0], [0, 0], 0x8000, 0, 1, 0, drop=d), "msb_range"),
        ("StoreByteChip_drop_reg_u8", lambda d: check_sb(5, [0, 0, 0, 0], [0, 0, 0], 0, 261, 0, [261, 0, 0, 0], drop=d), "reg_u8"),
        ("StoreHalfChip_drop_store_eq", lambda d: check_sh(0x1234, [0, 0, 0, 0], [0, 0], [0x9999, 0, 0, 0], drop=d), "store_eq"),
        ("SubwOperation_drop_carry_bool", lambda d: check_subw([5, 0], [2, 0], [3, 1], drop=d), "carry_bool"),
        ("SyscallAddrOperation_drop_stack_guard", lambda d: check_syscall([0, 0, 0], 32, drop=d), "stack_guard"),
        ("SP1FieldWord_drop_zero_low", lambda d: check_sp1word([1, 32512, 0, 0], 0, drop=d), "zero_low"),
        ("EvalFieldOp_drop_witness_u16", lambda d: check_eval_field(v_fake, [fake_w0, 32768, 32768, 32768, 32768, 32768], drop=d), "witness_u16"),
    ]
    eval_map: dict[str, tuple[bool, bool]] = {}
    for name, fn, drop_key in cases:
        full_acc = bool(fn(None))
        drop_acc = bool(fn(drop_key))
        eval_map[name] = (full_acc, drop_acc)
        if full_acc or not drop_acc:
            return False, f"reduced-poly check failed for {name}", eval_map
    return True, "8/8 reduced-polynomial negative controls freshly re-executed offline", eval_map


def verify_lt_reference_traces() -> int:
    ref_cases = [
        (0, 0, False),
        (0, 1, False),
        (1, 0, False),
        (0x8000_0001_0000_0005, 0x0000_0001_0000_0002, True),
        (0x8000_0000_0000_0000, 0x7FFF_FFFF_FFFF_FFFF, True),
        (0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFE, True),
        (0x1234_5678_9ABC_0001, 0x1234_5678_9ABC_0002, False),
    ]
    for b_u64, c_u64, is_slt in ref_cases:
        w = gs.build_valid_witness(b_u64, c_u64, is_slt)
        ok, errs = gs.check_witness_python(w)
        _req(ok, f"LtChip reference trace failed: {errs}")
    return len(ref_cases)


def extract_and_check_datasets(
    data: dict[str, object],
    poly_eval_map: dict[str, tuple[bool, bool]],
    *,
    check_divrem_184_hashes: bool = True,
) -> tuple[bool, str, dict[str, list[str]]]:
    try:
        _req(P == (1 << 31) - (1 << 24) + 1 and is_prime_deterministic(P), "KoalaBear prime identity failed")

        # 1. LtChip (smt_scan_results.json)
        lt = data["data/smt_scan_results.json"]
        _req(isinstance(lt, dict), "smt_scan_results.json must be object")
        _req(lt.get("meta", {}).get("p") == P, "LtChip meta.p mismatch")
        checks = lt.get("checks", {})
        _req(isinstance(checks, dict), "LtChip checks must be object")

        lt_ids: list[str] = []
        ref = checks.get("python_reference_cases", {})
        _req(ref.get("passed") == 7 and ref.get("total") == 7, "LtChip python_reference_cases != 7/7")
        lt_ids.append("LtChip|ref_traces|python|7of7|u16=True|drop=None|pass")

        a1 = checks.get("step_A1_valid_trace_sat", {})
        _req(a1.get("status") == "sat" and a1.get("bit") == 1 and a1.get("python_verified") is True, "LtChip step_A1 invalid")
        lt_ids.append("LtChip|valid_trace|A1|u16=True|drop=None|sat")

        a2 = checks.get("step_A2_mutated_output_unsat", {})
        _req(a2.get("status") == "unsat", "LtChip step_A2 not unsat")
        lt_ids.append("LtChip|mutated_output|A2|u16=True|drop=None|unsat")

        for key, tag in (
            ("step_B0_selector_exclusivity", "selector_excl|B0"),
            ("step_B1_true_system_dual_witness", "dual|B1"),
            ("step_B2_spec_equivalence", "spec|B2"),
        ):
            rec = checks.get(key, {})
            _req(rec.get("status") == "unsat", f"LtChip {key} not unsat")
            lt_ids.append(f"LtChip|{tag}|u16=True|drop=None|{rec['status']}")

        pad = checks.get("step_B3_probe_padding_row_is_real_0", {})
        _req(pad.get("status") == "sat" and pad.get("both_pass_python") is True and pad.get("w1_bit") != pad.get("w2_bit"), "LtChip padding probe invalid")
        lt_ids.append(f"LtChip|padding_row|B3_is_real_0|u16=True|drop=None|{pad['status']}")

        no_u16_dual = checks.get("step_B3_probe_no_u16_input_assumption", {})
        _req(no_u16_dual.get("status") == "unsat", "LtChip weakened dual probe not unsat")
        lt_ids.append(f"LtChip|weakened_dual|B3_no_u16|u16=False|drop=None|{no_u16_dual['status']}")

        b3c = checks.get("step_B3c_non_u16_input_accepted_by_chip_alone", {})
        _req(b3c.get("status") == "sat" and b3c.get("passes_python_without_u16_inputs") is True, "LtChip step_B3c invalid")
        wit = b3c.get("witness", {})
        lt_w = gs.LtWitness(
            b=tuple(wit["b"]),
            c=tuple(wit["c"]),
            is_slt=int(wit["is_slt"]),
            is_sltu=int(wit["is_sltu"]),
            b_msb=int(wit["b_msb"]),
            c_msb=int(wit["c_msb"]),
            u16_flags=tuple(wit["u16_flags"]),
            not_eq_inv=int(wit["not_eq_inv"]),
            comparison_limbs=tuple(wit["comparison_limbs"]),
            bit=int(wit["bit"]),
        )
        ok_nou16, errs_nou16 = gs.check_witness_python(lt_w, assume_u16_inputs=False)
        _req(ok_nou16, f"LtChip step_B3c witness failed pure-Python without u16: {errs_nou16}")
        ok_withu16, _ = gs.check_witness_python(lt_w, assume_u16_inputs=True)
        _req(not ok_withu16, "LtChip step_B3c witness unexpectedly passed u16 check")
        lt_ids.append(f"LtChip|non_u16_accept|B3c|u16=False|drop=None|{b3c['status']}")

        negs_lt = checks.get("step_A3_planted_negative_controls", {})
        _req(isinstance(negs_lt, dict), "LtChip step_A3_planted_negative_controls must be object")
        for drop_name, nv in negs_lt.items():
            _req(nv.get("status") == "sat", f"LtChip neg {drop_name} not sat")
            _req(nv.get("both_pass_reduced_python_check") is True, f"LtChip neg {drop_name} missing bool both_pass_reduced_python_check")
            b_arr, c_arr = nv.get("b"), nv.get("c")
            _req(isinstance(b_arr, list) and len(b_arr) == 4 and isinstance(c_arr, list) and len(c_arr) == 4, f"LtChip neg {drop_name} invalid b/c")
            _req(all(isinstance(x, int) and 0 <= x < BASE_U16 for x in b_arr + c_arr), f"LtChip neg {drop_name} non-u16 b/c")
            w1_b, w2_b = nv.get("w1_bit"), nv.get("w2_bit")
            _req(w1_b in (0, 1) and w2_b in (0, 1) and w1_b != w2_b, f"LtChip neg {drop_name} invalid dual bits")
            b_u64 = sum(b_arr[i] << (16 * i) for i in range(4))
            c_u64 = sum(c_arr[i] << (16 * i) for i in range(4))
            ref_w = gs.build_valid_witness(b_u64, c_u64, bool(nv["is_slt"]))
            _req(ref_w.bit in (w1_b, w2_b), f"LtChip neg {drop_name} neither dual bit matches spec")
            lt_ids.append(f"LtChip|neg|A3|u16=True|drop={drop_name}|{nv['status']}")

        # 2. MulOperation & DivRemChip (divrem_results.json)
        dr = data["data/divrem_results.json"]
        _req(isinstance(dr, dict), "divrem_results.json must be object")

        mul_ids: list[str] = []
        for mc in dr.get("mul_checks", []):
            chk = mc.get("check", "")
            st = mc.get("status", "")
            if chk in ("mul_stage1_decomp_u16", "mul_stage1_decomp_weakened_fp", "mul_stage2_carry_prop"):
                _req(st == "unsat", f"MulOperation {chk} expected unsat, got {st!r}")
                drop_tag = "None"
            elif chk.startswith("mul_stage1_neg_drop_") or chk.startswith("mul_stage2_neg_drop_"):
                _req(st == "sat", f"MulOperation {chk} expected sat, got {st!r}")
                drop_tag = chk.split("_neg_drop_", 1)[1]
            else:
                raise RuntimeError(f"Unexpected MulOperation check: {chk!r}")
            mul_ids.append(f"MulOperation|{chk}|drop={drop_tag}|{st}")

        divrem_opcodes: list[str] = []
        divrem_ids: list[str] = []
        for dc in dr.get("divrem_checks", []):
            chk = dc.get("check", "")
            op = dc.get("opcode", "")
            if "dual_all_unsat" in dc:
                _req(dc.get("dual_all_unsat") is True and dc.get("spec_all_unsat") is True, f"DivRem {op} dual/spec not all unsat")
                _req(dc.get("num_spec_divisors") == 16 and dc.get("num_dual_divisors") == 7, f"DivRem {op} divisor count mismatch")
                _req(chk == f"dual_and_spec_all_divisors_{op}", f"DivRem check/opcode mismatch: {chk!r} vs {op!r}")
                divrem_opcodes.append(op)
                divrem_ids.append(f"DivRemChip|dual_and_spec|{op}|spec=16|dual=7|u16=True|drop=None|unsat")
            elif chk.startswith("weakened_caller_no_u16_b_"):
                _req(dc.get("status") == "unsat", f"DivRem weakened {chk} expected unsat")
                divrem_ids.append(f"DivRemChip|weakened_caller_no_u16_b|{op}|c={dc.get('c')}|u16=False|drop=None|{dc['status']}")
            elif chk.startswith("neg_drop_"):
                # SP1-R12-04: verify RV64M reference output + distinct dual witness discrepancy (not full model SAT check)
                _req(dc.get("status") == "sat", f"DivRem neg {chk} expected sat")
                b_int = int(dc["b_u64"], 16)
                c_int = int(dc["c"], 16)
                w1_int = int(dc["w1_a"], 16)
                w2_int = int(dc["w2_a"], 16)
                spec_int = int(dc["spec_a"], 16)
                expected_spec_a, _, _ = ds.riscv_divrem_spec(op, b_int, c_int)
                _req(spec_int == expected_spec_a, f"DivRem neg {chk} spec_a mismatch vs RV64M")
                _req(w1_int != w2_int and (w1_int != spec_int or w2_int != spec_int), f"DivRem neg {chk} witness lacks distinct output discrepancy")
                drop_tag = chk[len("neg_drop_"):]
                divrem_ids.append(f"DivRemChip|{chk}|{op}|c={dc.get('c')}|u16=True|drop={drop_tag}|{dc['status']}")
            else:
                raise RuntimeError(f"Unexpected DivRem check: {chk!r}")

        # SP1-R12-03: validate all 184 individual fixed-divisor DivRem runs & deterministic smt2_sha256
        expected_184_tuples = {
            (op, "spec", div_hex)
            for op in EXPECTED_DIVREM_OPCODES
            for div_hex in EXPECTED_DIVREM_SPEC_DIVISORS
        } | {
            (op, "dual", div_hex)
            for op in EXPECTED_DIVREM_OPCODES
            for div_hex in EXPECTED_DIVREM_DUAL_DIVISORS
        }
        runs_184 = dr.get("divrem_runs_184", [])
        _req(isinstance(runs_184, list) and len(runs_184) == 184, f"Expected 184 divrem_runs_184 entries, got {len(runs_184) if isinstance(runs_184, list) else type(runs_184).__name__}")
        seen_184_tuples: set[tuple[str, str, str]] = set()
        divrem_184_ids: list[str] = []
        expected_assumptions = ["assume_u16_b=True", "drop=None", "z3_4.8.12_QF_LIA", "exact_c_q_over_Z"]
        for r184 in runs_184:
            _req(isinstance(r184, dict), "divrem_runs_184 entry must be object")
            op = r184.get("opcode")
            qt = r184.get("query_type")
            div_hex = r184.get("divisor")
            rid = r184.get("receipt_id")
            _req(isinstance(op, str) and isinstance(qt, str) and isinstance(div_hex, str), f"Malformed divrem_runs_184 key fields: {r184!r}")
            _req((op, qt, div_hex) in expected_184_tuples, f"Unexpected (opcode, query_type, divisor) in divrem_runs_184: {(op, qt, div_hex)!r}")
            _req((op, qt, div_hex) not in seen_184_tuples, f"Duplicate (opcode, query_type, divisor) in divrem_runs_184: {(op, qt, div_hex)!r}")
            seen_184_tuples.add((op, qt, div_hex))
            expected_rid = f"DivRemChip|{qt}|{op}|c={div_hex}|u16=True|drop=None|unsat"
            _req(rid == expected_rid, f"divrem_runs_184 receipt_id mismatch: {rid!r} != {expected_rid!r}")
            _req(r184.get("status") == "unsat", f"divrem_runs_184 {rid} status != unsat")
            _req(r184.get("assumptions") == expected_assumptions, f"divrem_runs_184 {rid} assumptions mismatch")
            tm = r184.get("time_s")
            _req(isinstance(tm, (int, float)) and not isinstance(tm, bool) and tm >= 0, f"divrem_runs_184 {rid} invalid time_s")
            smt_h = r184.get("smt2_sha256")
            _req(isinstance(smt_h, str) and bool(gr.HEX64_RE.fullmatch(smt_h)), f"divrem_runs_184 {rid} malformed smt2_sha256")
            if check_divrem_184_hashes:
                rebuilt_smt = dscan.build_divrem_smt_fixed_c(
                    op,
                    int(div_hex, 16),
                    assume_u16_b=True,
                    drop=None,
                    mode=qt,
                )
                rebuilt_hash = sha256_bytes(rebuilt_smt.encode("utf-8"))
                _req(rebuilt_hash == smt_h, f"divrem_runs_184 {rid} smt2_sha256 mismatch: {rebuilt_hash} != {smt_h}")
            divrem_184_ids.append(rid)
        _req(seen_184_tuples == expected_184_tuples, "divrem_runs_184 coverage set mismatch")

        # 3. Memory Load/Store Chips (mem_chips_results.json)
        mem_ids: list[str] = []
        for mc in data["data/mem_chips_results.json"]:
            chip = mc["chip"]
            mode = mc["mode"]
            u16 = mc["assume_u16"]
            drop = mc["drop"]
            st = mc["status"]
            _req(isinstance(u16, bool), f"Mem {chip} assume_u16 not bool")
            if mode in ("spec_8_offsets", "dual_8_offsets"):
                runs = mc.get("runs", [])
                _req(len(runs) == 8 and all(r.get("status") == "unsat" and r.get("chip") == chip for r in runs), f"Mem {chip} {mode} 8-offset sub-runs invalid")
            elif mode == "weakened_off_0_1":
                _req(st == "timeout", f"StoreByteChip weakened_off_0_1 must be 'timeout', got {st!r}")
                _req(str(mc.get("time_s")) == "30.0076", f"StoreByteChip weakened_off_0_1 time_s mismatch: {mc.get('time_s')!r}")
                runs = mc.get("runs", [])
                _req(len(runs) == 2 and all(r.get("status") == "timeout" and r.get("chip") == chip for r in runs), "StoreByteChip weakened sub-runs must be timeout")
            elif drop is not None:
                _req(st == "sat", f"Mem neg {chip} drop={drop} must be sat")
            else:
                _req(st == "unsat", f"Mem {chip} {mode} u16={u16} must be unsat")
            mem_ids.append(f"{chip}|{mode}|u16={u16}|drop={drop}|{st}")

        # 4. Arithmetic, Address & Emulated-Field Ops (ops_field_results.json)
        ops_ids: list[str] = []
        for oc in data["data/ops_field_results.json"]:
            chip = oc["chip"]
            mode = oc["mode"]
            drop = oc["drop"]
            st = oc["status"]
            if "assume_u16" in oc:
                _req(isinstance(oc["assume_u16"], bool), f"Ops {chip} assume_u16 not bool")
                cflag = f"u16_{oc['assume_u16']}"
            elif "assume_u8_lhs" in oc:
                _req(isinstance(oc["assume_u8_lhs"], bool), f"Ops {chip} assume_u8_lhs not bool")
                cflag = f"u8_{oc['assume_u8_lhs']}"
            else:
                cflag = "u16_wit"
            if drop is not None:
                _req(st == "sat", f"Ops neg {chip} drop={drop} must be sat")
            elif cflag in ("u16_False", "u8_False") and chip in ("SyscallAddrOperation", "FieldLtCols_Ed25519_32B"):
                _req(st == "sat", f"Ops boundary {chip} {cflag} must be sat")
            else:
                _req(st == "unsat", f"Ops {chip} {mode} {cflag} must be unsat")
            ops_ids.append(f"{chip}|{mode}|caller={cflag}|drop={drop}|{st}")

        # 5. FieldSqrtCols (field_sqrt_results.json) + matched (a, is_odd) baseline invariant
        fs_ids: list[str] = []
        fs_baselines: set[tuple[int, int]] = set()
        fs_neg_pairs: set[tuple[int, int]] = set()
        for fc in data["data/field_sqrt_results.json"]:
            _req(fc.get("chip") == "FieldSqrtCols", f"Unexpected FieldSqrt chip: {fc.get('chip')!r}")
            drop = fc.get("drop")
            st = fc.get("status")
            if drop is not None:
                _req(st == "sat", f"FieldSqrt neg drop={drop} must be sat")
                fs_neg_pairs.add((int(fc["a"]), int(fc["is_odd"])))
            else:
                _req(st == "unsat", f"FieldSqrt concrete a={fc.get('a')} odd={fc.get('is_odd')} must be unsat")
                fs_baselines.add((int(fc["a"]), int(fc["is_odd"])))
            fs_ids.append(f"FieldSqrtCols|a={fc['a']}|is_odd={fc['is_odd']}|drop={drop}|{st}")
        _req(fs_neg_pairs <= fs_baselines, f"FieldSqrt negative control missing matched baseline: {fs_neg_pairs - fs_baselines}")

        # 5b. SP1-R12-01: 28 archived SAT control witness records (query hash integrity + archived model presence, not offline SAT evaluation)
        sat_w = data["data/sat_control_witnesses.json"]
        _req(isinstance(sat_w, dict) and sat_w.get("count") == 28, "sat_control_witnesses.json must have count=28")
        sat_recs = sat_w.get("records", [])
        _req(len(sat_recs) == 28, f"Expected 28 sat_control_witnesses records, got {len(sat_recs)}")
        sat_ids: list[str] = []
        for sr in sat_recs:
            _req(sr.get("status") == "sat", f"sat_control_witnesses {sr.get('receipt_id')} status != sat")
            _req(isinstance(sr.get("model_vals"), dict) and len(sr["model_vals"]) > 0, f"Empty model_vals for {sr.get('receipt_id')}")
            smt2_txt = sr.get("smt2", "")
            _req(isinstance(smt2_txt, str) and "(check-sat)" in smt2_txt.splitlines(), f"Missing standalone (check-sat) line for {sr.get('receipt_id')}")
            _req(sha256_bytes(smt2_txt.encode("utf-8")) == sr.get("smt2_sha256"), f"smt2_sha256 mismatch for {sr.get('receipt_id')}")
            sat_ids.append(sr["receipt_id"])

        # 6. Reduced-polynomial evaluator parity (poly_eval_results.json vs live eval_reduced_poly_controls)
        pe_ids: list[str] = []
        for pe in data["data/poly_eval_results.json"]:
            cid = pe.get("control")
            fa = pe.get("full_accepts")
            da = pe.get("dropped_accepts")
            _req(isinstance(cid, str) and cid in poly_eval_map, f"Unknown poly_eval control {cid!r}")
            _req(isinstance(fa, bool) and isinstance(da, bool), f"poly_eval {cid} must have explicit bool fields")
            _req(fa is False and da is True, f"poly_eval {cid} expected full=False/dropped=True, got {fa}/{da}")
            _req((fa, da) == poly_eval_map[cid], f"poly_eval {cid} mismatch vs live evaluator")
            pe_ids.append(cid)

        # 7. SP1-R12-06: Correspondence ledger pinned commit & checkout procedure (preserving OPEN equivalence boundary)
        ledger = data["data/constraint_correspondence_ledger.json"]
        _req(isinstance(ledger, dict), "constraint_correspondence_ledger.json must be object")
        upstream = ledger.get("upstream", {})
        _req(isinstance(upstream, dict), "Ledger missing upstream object")
        _req(upstream.get("upstream_files_redistributed") is False, "Ledger boundary flag mismatch")
        _req(upstream.get("commit") == COMMIT_HASH, f"Ledger commit mismatch: {upstream.get('commit')!r} != {COMMIT_HASH!r}")
        boundary_txt = upstream.get("extraction_boundary", "")
        _req(isinstance(boundary_txt, str) and "OPEN" in boundary_txt, "Ledger extraction_boundary must preserve OPEN status")
        proc = upstream.get("reproducible_correspondence_procedure")
        _req(isinstance(proc, list) and len(proc) >= 3, "Ledger missing reproducible_correspondence_procedure")
        proc_joined = "\n".join(str(x) for x in proc)
        _req("clone https://github.com/succinctlabs/sp1" in proc_joined.lower() and f"git checkout {COMMIT_HASH}" in proc_joined, "Ledger procedure missing pinned clone/checkout tokens")
        corr_ids = [t["target"] for t in ledger.get("targets", [])]

        actual_receipts = {
            "ltchip_queries": lt_ids,
            "mul_queries": mul_ids,
            "divrem_opcodes": divrem_opcodes,
            "divrem_queries": divrem_ids,
            "divrem_runs_184": divrem_184_ids,
            "mem_chips_queries": mem_ids,
            "ops_field_queries": ops_ids,
            "field_sqrt_queries": fs_ids,
            "poly_eval_controls": pe_ids,
            "correspondence_targets": corr_ids,
            "sat_control_witnesses_28": sat_ids,
        }
        msg = (
            "historical Z3 receipts: 9 targets, 8 DivRem opcodes, 184 DivRem smt2_sha256 reconstructions OK, "
            "28 archived witness records (smt2_sha256 + non-empty model_vals presence only)"
        )
        return True, msg, actual_receipts
    except Exception as exc:
        return False, str(exc), {}


def _req_nonneg_int(val: object, label: str) -> int:
    _req(type(val) is int and val >= 0, f"{label}: expected nonnegative int, got {val!r}")
    return val  # type: ignore[return-value]


def pdf_page_count_stdlib(pdf_bytes: bytes) -> int | None:
    obj_map: dict[int, bytes] = {}
    for m in re.finditer(rb"(?s)(\d+)\s+\d+\s+obj\b(.*?)\bendobj\b", pdf_bytes):
        obj_id = int(m.group(1))
        body = m.group(2)
        obj_map[obj_id] = body
        if re.search(rb"/Type\s*/ObjStm\b", body):
            n_m = re.search(rb"/N\s+(\d+)", body)
            f_m = re.search(rb"/First\s+(\d+)", body)
            s_m = re.search(rb"stream\r?\n(.*?)\r?\nendstream", body, re.DOTALL)
            if n_m and f_m and s_m:
                n_objs = int(n_m.group(1))
                first_off = int(f_m.group(1))
                try:
                    dec = zlib.decompress(s_m.group(1))
                except Exception:
                    continue
                hdr = dec[:first_off].split()
                if len(hdr) >= 2 * n_objs:
                    pairs = [(int(hdr[2 * i]), int(hdr[2 * i + 1])) for i in range(n_objs)]
                    for idx, (cid, rel_off) in enumerate(pairs):
                        start = first_off + rel_off
                        end = first_off + pairs[idx + 1][1] if idx + 1 < n_objs else len(dec)
                        obj_map[cid] = dec[start:end]
    roots = re.findall(rb"/Root\s+(\d+)\s+\d+\s+R", pdf_bytes)
    if not roots:
        return None
    cat = obj_map.get(int(roots[-1]))
    if not cat:
        return None
    pm = re.search(rb"/Pages\s+(\d+)\s+\d+\s+R", cat)
    if not pm:
        return None
    pages_obj = obj_map.get(int(pm.group(1)))
    if not pages_obj or not re.search(rb"/Type\s*/Pages\b", pages_obj):
        return None
    cm = re.search(rb"/Count\s+(\d+)", pages_obj)
    return int(cm.group(1)) if cm else None


def check_pdf_bytes_valid(pdf_bytes: bytes) -> tuple[bool, str]:
    if len(pdf_bytes) <= 1024:
        return False, "undersized PDF"
    if pdf_bytes[:5] != b"%PDF-" or b"%%EOF" not in pdf_bytes[-1024:]:
        return False, "invalid PDF header/EOF marker"
    pages = pdf_page_count_stdlib(pdf_bytes)
    if pages != EXPECTED_PDF_PAGES:
        return False, f"PDF page count {pages!r} != expected {EXPECTED_PDF_PAGES}"
    return True, f"PDF valid (%PDF-, %%EOF, {pages} pages)"


def check_closed_sp1_schemas(data: dict[str, object], manifest: dict[str, Any]) -> tuple[bool, str]:
    try:
        def _scan_trust_holes(obj: object, path: str) -> None:
            if isinstance(obj, dict):
                for k, v in obj.items():
                    _req(not any(th in str(k) for th in TRUST_HOLE_TOKENS), f"trust-hole JSON key {path}.{k}")
                    _scan_trust_holes(v, f"{path}.{k}")
            elif isinstance(obj, list):
                for idx, v in enumerate(obj):
                    _scan_trust_holes(v, f"{path}[{idx}]")

        _scan_trust_holes(data, "data")
        _scan_trust_holes(manifest, "claims")

        ccl = data["data/constraint_correspondence_ledger.json"]
        _req(isinstance(ccl, dict) and set(ccl.keys()) == {"schema_version", "targets", "upstream"}, "ledger top keys mismatch")
        _req(isinstance(ccl["upstream"], dict) and set(ccl["upstream"].keys()) == {"commit", "extraction_boundary", "license", "repo", "reproducible_correspondence_procedure", "upstream_files_redistributed", "version"}, "ledger.upstream keys mismatch")
        for t in ccl["targets"]:
            _req(isinstance(t, dict) and set(t.keys()) == {"constraint_mapping", "external_caller_contracts", "python_model_files", "smt_logic", "target", "upstream_rust"}, "ledger target keys mismatch")
            for cm in t["constraint_mapping"]:
                _req(isinstance(cm, dict) and set(cm.keys()) == {"constraint_id", "control_receipt", "python_fn", "rust_ref"}, "ledger mapping keys mismatch")

        dr = data["data/divrem_results.json"]
        _req(isinstance(dr, dict) and set(dr.keys()) == {"divrem_checks", "divrem_runs_184", "mul_checks"}, "divrem_results top keys mismatch")
        for mc in dr["mul_checks"]:
            _req(isinstance(mc, dict) and set(mc.keys()) == {"check", "status", "time_s"}, "mul_checks entry keys mismatch")
        for dc in dr["divrem_checks"]:
            _req(isinstance(dc, dict), "divrem_checks entry must be dict")
            kset = set(dc.keys())
            if "dual_all_unsat" in dc:
                _req(kset == {"check", "dual_all_unsat", "dual_time_s", "num_dual_divisors", "num_spec_divisors", "opcode", "spec_all_unsat", "spec_time_s"}, "divrem summary keys mismatch")
                _req_nonneg_int(dc["num_dual_divisors"], "num_dual_divisors")
                _req_nonneg_int(dc["num_spec_divisors"], "num_spec_divisors")
            elif dc.get("check", "").startswith("weakened_caller_no_u16_b_"):
                _req(kset == {"c", "check", "opcode", "status", "time_s"}, "divrem weakened keys mismatch")
            else:
                _req(kset == {"b_u64", "c", "check", "opcode", "spec_a", "status", "time_s", "w1_a", "w2_a"}, "divrem neg keys mismatch")
        for r184 in dr["divrem_runs_184"]:
            _req(isinstance(r184, dict) and set(r184.keys()) == {"assumptions", "divisor", "opcode", "query_type", "receipt_id", "smt2_sha256", "status", "time_s"}, "divrem_runs_184 entry keys mismatch")

        for fc in data["data/field_sqrt_results.json"]:  # type: ignore[attr-defined]
            _req(isinstance(fc, dict) and set(fc.keys()) == {"a", "chip", "drop", "is_odd", "label", "status", "time_s", "vals"}, "field_sqrt entry keys mismatch")
            _req_nonneg_int(fc["a"], "field_sqrt.a")
            _req_nonneg_int(fc["is_odd"], "field_sqrt.is_odd")

        for mc in data["data/mem_chips_results.json"]:  # type: ignore[attr-defined]
            _req(isinstance(mc, dict) and set(mc.keys()) in ({"assume_u16", "chip", "drop", "label", "mode", "status", "time_s"}, {"assume_u16", "chip", "drop", "label", "mode", "runs", "status", "time_s"}), "mem_chips entry keys mismatch")
            for sub in mc.get("runs", []):
                _req(isinstance(sub, dict) and set(sub.keys()) == {"assume_u16", "chip", "drop", "mode", "status", "time_s"}, "mem_chips sub-run keys mismatch")

        for oc in data["data/ops_field_results.json"]:  # type: ignore[attr-defined]
            _req(isinstance(oc, dict) and set(oc.keys()) in ({"assume_u16", "chip", "drop", "label", "mode", "status", "time_s"}, {"assume_u8_lhs", "chip", "drop", "label", "mode", "status", "time_s"}, {"chip", "drop", "label", "mode", "status", "time_s"}), "ops_field entry keys mismatch")

        for pe in data["data/poly_eval_results.json"]:  # type: ignore[attr-defined]
            _req(isinstance(pe, dict) and set(pe.keys()) == {"control", "dropped_accepts", "full_accepts"}, "poly_eval entry keys mismatch")

        sat_w = data["data/sat_control_witnesses.json"]
        _req(isinstance(sat_w, dict) and set(sat_w.keys()) == {"count", "records", "schema_version", "solver"}, "sat_control_witnesses top keys mismatch")
        _req_nonneg_int(sat_w["count"], "sat_control_witnesses.count")
        for sr in sat_w["records"]:
            _req(isinstance(sr, dict) and set(sr.keys()) == {"model_vals", "receipt_id", "smt2", "smt2_sha256", "status", "time_s"}, "sat_control_witnesses record keys mismatch")
            for mk, mv in sr["model_vals"].items():
                _req(type(mv) is int, f"sat_control_witnesses {sr['receipt_id']} model_vals[{mk}] must be exact int")
                if not ("_q_" in mk or "_qk" in mk or "_qb" in mk or "_qm" in mk or "_qr" in mk or mk in {"v_2", "v_4", "v_5"}):
                    _req_nonneg_int(mv, f"sat_control_witnesses {sr['receipt_id']} model_vals[{mk}]")

        lt = data["data/smt_scan_results.json"]
        _req(isinstance(lt, dict) and set(lt.keys()) == {"checks", "meta"}, "smt_scan_results top keys mismatch")
        _req(isinstance(lt["meta"], dict) and set(lt["meta"].keys()) == {"chip", "commit", "field", "p", "repo", "version"}, "smt_scan_results.meta keys mismatch")
        _req_nonneg_int(lt["meta"]["p"], "smt_scan_results.meta.p")
        ch = lt["checks"]
        _req(set(ch.keys()) == {"python_reference_cases", "step_A1_valid_trace_sat", "step_A2_mutated_output_unsat", "step_A3_planted_negative_controls", "step_B0_selector_exclusivity", "step_B1_true_system_dual_witness", "step_B2_spec_equivalence", "step_B3_probe_no_u16_input_assumption", "step_B3_probe_padding_row_is_real_0", "step_B3c_non_u16_input_accepted_by_chip_alone"}, "smt_scan checks keys mismatch")
        _req(set(ch["python_reference_cases"].keys()) == {"passed", "total"}, "python_reference_cases keys mismatch")
        _req_nonneg_int(ch["python_reference_cases"]["passed"], "python_reference_cases.passed")
        _req_nonneg_int(ch["python_reference_cases"]["total"], "python_reference_cases.total")
        for sk in ("step_A2_mutated_output_unsat", "step_B0_selector_exclusivity", "step_B1_true_system_dual_witness", "step_B2_spec_equivalence", "step_B3_probe_no_u16_input_assumption"):
            _req(set(ch[sk].keys()) == {"elapsed_s", "status"}, f"{sk} keys mismatch")
        _req(set(ch["step_A1_valid_trace_sat"].keys()) == {"bit", "elapsed_s", "python_verified", "status"}, "step_A1 keys mismatch")
        _req_nonneg_int(ch["step_A1_valid_trace_sat"]["bit"], "step_A1.bit")
        _req(set(ch["step_B3_probe_padding_row_is_real_0"].keys()) == {"both_pass_python", "elapsed_s", "note", "status", "w1_bit", "w2_bit"}, "step_B3 padding keys mismatch")
        _req_nonneg_int(ch["step_B3_probe_padding_row_is_real_0"]["w1_bit"], "step_B3.w1_bit")
        _req_nonneg_int(ch["step_B3_probe_padding_row_is_real_0"]["w2_bit"], "step_B3.w2_bit")
        for nk, nv in ch["step_A3_planted_negative_controls"].items():
            _req(set(nv.keys()) == {"b", "both_pass_reduced_python_check", "c", "elapsed_s", "is_slt", "status", "w1_bit", "w2_bit"}, f"step_A3[{nk}] keys mismatch")
            for idx_x, x in enumerate(nv["b"] + nv["c"]):
                _req_nonneg_int(x, f"step_A3[{nk}].b_c[{idx_x}]")
            _req_nonneg_int(nv["w1_bit"], f"step_A3[{nk}].w1_bit")
            _req_nonneg_int(nv["w2_bit"], f"step_A3[{nk}].w2_bit")
        b3c = ch["step_B3c_non_u16_input_accepted_by_chip_alone"]
        _req(set(b3c.keys()) == {"elapsed_s", "passes_python_without_u16_inputs", "status", "witness"}, "step_B3c keys mismatch")
        wit = b3c["witness"]
        _req(set(wit.keys()) == {"b", "b_msb", "bit", "c", "c_msb", "comparison_limbs", "is_slt", "is_sltu", "not_eq_inv", "u16_flags"}, "step_B3c.witness keys mismatch")
        for ik in ("b_msb", "bit", "c_msb", "is_slt", "is_sltu", "not_eq_inv"):
            _req_nonneg_int(wit[ik], f"step_B3c.witness.{ik}")

        _req(isinstance(manifest, dict) and set(manifest.keys()) == {"allowed_free_prose", "approved_text_digests", "bundle_id", "claims", "doc_coverage", "external_specialist_review", "generated_blocks", "non_claim_allowlist", "publication_authorized", "receipts", "release_state", "required_files", "schema_version", "text_files", "toolchain", "verification_scope", "version"}, "claims.json top keys mismatch")
        _req(isinstance(manifest["verification_scope"], dict) and set(manifest["verification_scope"].keys()) == {"historical_z3_executed", "lean_invoked", "offline_python_replayed", "z3_invoked"}, "verification_scope keys mismatch")
        _req(isinstance(manifest["toolchain"], dict) and set(manifest["toolchain"].keys()) == {"gcy_claims_sha256", "gcy_receipts_sha256", "python_version"}, "toolchain keys mismatch")
        _req(isinstance(manifest["doc_coverage"], dict) and set(manifest["doc_coverage"].keys()) == {"docs", "strict_allowlist", "v2_1", "v2_2"}, "doc_coverage keys mismatch")
        for d in manifest["doc_coverage"]["docs"]:
            _req(isinstance(d, dict) and set(d.keys()) == {"file", "mode"}, "doc_coverage.docs entry keys mismatch")
        for g in manifest["generated_blocks"]:
            _req(isinstance(g, dict) and set(g.keys()) == {"file", "format", "id"}, "generated_blocks entry keys mismatch")
        for rn, ro in manifest["receipts"].items():
            _req(isinstance(ro, dict) and set(ro.keys()) == {"expected_ids"}, f"receipts[{rn}] keys mismatch")
        for a in manifest["non_claim_allowlist"]:
            _req(isinstance(a, dict) and set(a.keys()) == {"file", "match", "occurrences", "reason"}, "non_claim_allowlist entry keys mismatch")
            _req_nonneg_int(a["occurrences"], "non_claim_allowlist.occurrences")
        allowed_ck = {"bounds", "evidence", "forbidden_statuses", "id", "locations", "statement", "status"}
        for cl in manifest["claims"]:
            _req(isinstance(cl, dict) and set(cl.keys()) <= allowed_ck and {"evidence", "id", "locations", "statement", "status"} <= set(cl.keys()), f"claim {cl.get('id') if isinstance(cl, dict) else '?'} keys mismatch")
            ev = cl.get("evidence")
            _req(isinstance(ev, dict) and set(ev.keys()) in ({"data_file", "data_checks"}, {"written_proof"}), f"claim {cl['id']} evidence keys mismatch")
            if "data_checks" in ev:
                _req(isinstance(ev["data_checks"], list) and all(isinstance(dc, dict) and set(dc.keys()) == {"equals", "path"} for dc in ev["data_checks"]), f"claim {cl['id']} data_checks mismatch")
            for loc in cl["locations"]:
                _req(isinstance(loc, dict) and set(loc.keys()) == {"file", "pattern"}, "claim location keys mismatch")
            for bnd in cl.get("bounds", []):
                _req(isinstance(bnd, dict) and set(bnd.keys()) in ({"direction", "endpoint", "id", "locations"}, {"data_file", "data_path", "direction", "endpoint", "id", "locations"}), "bound keys mismatch")
                for bloc in bnd["locations"]:
                    _req(isinstance(bloc, dict) and set(bloc.keys()) == {"file", "pattern"}, "bound location keys mismatch")
        return True, "closed schemas across all 8 data JSONs and claims.json + exact nonnegative int types OK"
    except Exception as exc:
        return False, str(exc)


def check_claims_structure_and_sections(manifest: dict[str, Any]) -> tuple[bool, str]:
    pin_errs = gr.check_pinned_json_fields(manifest, EXPECTED_PINNED_CLAIMS_FIELDS, label="claims.json")
    if pin_errs:
        return False, "; ".join(pin_errs)

    tc_errs = gr.check_toolchain_manifest(
        manifest.get("toolchain", {}),
        required_fields=("python_version",),
        hash_fields=("gcy_claims_sha256", "gcy_receipts_sha256"),
        verify_python_major_minor=False,
        label="toolchain",
    )
    if tc_errs:
        return False, "; ".join(tc_errs)

    for sec, exp_sha in EXPECTED_MANIFEST_SECTION_SHA256.items():
        if sec not in manifest:
            return False, f"claims.json missing pinned section {sec!r}"
        canon = json.dumps(manifest[sec], sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode("utf-8")
        got_sha = sha256_bytes(canon)
        if got_sha != exp_sha:
            return False, f"claims.json section {sec!r} sha256 mismatch: {got_sha} != {exp_sha}"

    return True, "pinned metadata, toolchain hashes, and 8 canonical manifest section digests verified"


def check_closure_ledger(closure_text: str) -> tuple[bool, str]:
    found_ids, errs = gr.extract_exact_identifiers(
        closure_text,
        CLOSURE_ID_RE,
        required_exact=EXPECTED_CLOSURE_IDS,
        reject_duplicates=True,
        label="FINDINGS-CLOSURE.md",
    )
    if errs:
        return False, "; ".join(errs)
    extra = sorted(found_ids - set(EXPECTED_CLOSURE_IDS))
    if extra:
        return False, f"FINDINGS-CLOSURE.md unexpected extra identifier(s): {extra}"
    row_statuses = {m.group(1): m.group(2) for m in CLOSURE_ROW_RE.finditer(closure_text)}
    allowed_statuses = {"FIXED", "FIXED (documentation)", "OPEN", "DEFERRED: post-MJOLNIR research queue", "FIXED (BOUNDARY: B13-R12)", "FIXED (POST-R12 REPLAYED)"}
    for cid in EXPECTED_CLOSURE_IDS:
        st = row_statuses.get(cid)
        if st not in allowed_statuses:
            return False, f"FINDINGS-CLOSURE.md invalid status {st!r} for {cid}"
    if row_statuses.get("SP1-R12-RESEARCH") != "DEFERRED: post-MJOLNIR research queue":
        return False, f"SP1-R12-RESEARCH must have DEFERRED: post-MJOLNIR research queue, got {row_statuses.get('SP1-R12-RESEARCH')!r}"
    return True, f"{len(EXPECTED_CLOSURE_IDS)}/{len(EXPECTED_CLOSURE_IDS)} exact closure IDs verified"


def check_all_text_hygiene(root: Path) -> tuple[bool, str]:
    scanned = 0
    root_st = os.stat(root)
    if not stat.S_ISDIR(root_st.st_mode):
        return False, "non-regular filesystem entry at bundle root"
    for dirpath, dns, filenames in os.walk(root, followlinks=False):
        kept_dns: list[str] = []
        for dn in sorted(dns):
            dfull = Path(dirpath) / dn
            drel = dfull.relative_to(root).as_posix()
            dst = os.lstat(dfull)
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode):
                return False, f"symlink directory prohibited in bundle: {drel}"
            if not stat.S_ISDIR(dst.st_mode):
                return False, f"non-regular directory entry prohibited in bundle: {drel}"
            kept_dns.append(dn)
        dns[:] = kept_dns
        for fn in sorted(filenames):
            full = Path(dirpath) / fn
            rel = full.relative_to(root).as_posix()
            fst = os.lstat(full)
            if os.path.islink(full) or stat.S_ISLNK(fst.st_mode):
                return False, f"symlink prohibited in bundle: {rel}"
            if not stat.S_ISREG(fst.st_mode):
                return False, f"non-regular filesystem entry prohibited in bundle: {rel}"
            if not fn.lower().endswith(TEXT_EXTS):
                continue
            low = full.read_text(encoding="utf-8", errors="replace").lower()
            scanned += 1
            for mk in LOCAL_MARKERS:
                if mk in low:
                    return False, f"disallowed path/term marker {mk!r} in {rel}"
    return True, f"0 local paths or disallowed terms across all {scanned} text files"


def build_domain_controls(
    sums_text: str,
    snap: dict[str, tuple[str | int, str]],
    listed: dict[str, str],
    data: dict[str, object],
    poly_eval_map: dict[str, tuple[bool, bool]],
    py_sources: dict[str, str],
    manifest: dict[str, Any],
    texts: dict[str, str],
    actual_receipts: dict[str, list[str]],
) -> list[tuple[int, str, Any]]:
    def ctrl_1() -> bool:
        bad_sums = sums_text.replace(listed["README.md"], "0" * 64)
        ok, _, _ = check_manifest_integrity(bad_sums, snap)
        return not ok

    def ctrl_2() -> bool:
        bad_data = copy.deepcopy(data)
        bad_data["data/divrem_results.json"]["divrem_checks"][5]["dual_all_unsat"] = False  # type: ignore[index]
        ok, _, _ = extract_and_check_datasets(bad_data, poly_eval_map)
        return not ok

    def ctrl_3() -> bool:
        bad_data = copy.deepcopy(data)
        for dc in bad_data["data/divrem_results.json"]["divrem_checks"]:  # type: ignore[index]
            if dc.get("opcode") == "divu" and "dual_all_unsat" in dc:
                dc["opcode"] = "div"
                dc["check"] = "dual_and_spec_all_divisors_div"
                break
        ok, _, recs = extract_and_check_datasets(bad_data, poly_eval_map)
        if not ok:
            return True
        rep = gc.verify_claims(manifest, texts, data_by_file=bad_data, actual_receipts=recs, bundle_root=ROOT)
        return not rep.ok

    def ctrl_4() -> bool:
        bad_data = copy.deepcopy(data)
        del bad_data["data/poly_eval_results.json"][0]["full_accepts"]  # type: ignore[index]
        ok, _, _ = extract_and_check_datasets(bad_data, poly_eval_map)
        return not ok

    def ctrl_5() -> bool:
        bad_py = dict(py_sources)
        bad_py["scripts/planted_assert.py"] = "assert True\n"
        return bool(gc.check_ast_zero_assert(bad_py))

    def ctrl_6() -> bool:
        bad_data = copy.deepcopy(data)
        bad_data["data/mem_chips_results.json"][17]["status"] = "unsat"  # type: ignore[index]
        ok, _, _ = extract_and_check_datasets(bad_data, poly_eval_map)
        return not ok

    def ctrl_7() -> bool:
        mut_texts = dict(texts)
        old_tok = "(`OPEN` outside these chips)"
        new_tok = "(`PROVED` outside these chips)"
        if old_tok not in mut_texts["README.md"]:
            return False
        mut_texts["README.md"] = mut_texts["README.md"].replace(old_tok, new_tok, 1)
        rep = gc.verify_claims(manifest, mut_texts, data_by_file=data, actual_receipts=actual_receipts, bundle_root=ROOT)
        return not rep.ok

    def ctrl_8() -> bool:
        mut_texts = dict(texts)
        mut_texts["CITATION.cff"] = mut_texts["CITATION.cff"].replace("2130706433", "2130706431", 1)
        rep = gc.verify_claims(manifest, mut_texts, data_by_file=data, actual_receipts=actual_receipts, bundle_root=ROOT)
        return not rep.ok

    def ctrl_9() -> bool:
        bad_m = copy.deepcopy(manifest)
        mut_texts = dict(texts)
        mut_texts["README.md"] = mut_texts["README.md"] + "\nSupplementary result: PROVED 999 additional guarantees.\n"
        bad_m["non_claim_allowlist"].append({
            "file": "README.md",
            "match": "^Supplementary result: [\\s\\S]+",
            "reason": "Reviewed supplementary context",
            "is_regex": True,
        })
        rep = gc.verify_claims(bad_m, mut_texts, data_by_file=data, actual_receipts=actual_receipts, bundle_root=ROOT)
        return not rep.ok

    def ctrl_10() -> bool:
        mut_texts = dict(texts)
        mut_texts["README.md"] = mut_texts["README.md"] + "\nAll SP1 chips are completely sound across every input.\n"
        rep = gc.verify_claims(manifest, mut_texts, data_by_file=data, actual_receipts=actual_receipts, bundle_root=ROOT)
        return not rep.ok

    def ctrl_11() -> bool:
        mut_texts = dict(texts)
        mut_texts["CITATION.cff"] = mut_texts["CITATION.cff"] + 'date-released: "2026-12-07"\n'
        rep = gc.verify_claims(manifest, mut_texts, data_by_file=data, actual_receipts=actual_receipts, bundle_root=ROOT)
        return not rep.ok

    def ctrl_12() -> bool:
        # 2121Z R2 non-vacuous .pyc test: valid matching entries on disk AND in SHA256SUMS.txt + expected_files
        pyc_rel = "scripts/__pycache__/gadget_spec.cpython-312.pyc"
        bad_tree = dict(snap)
        bad_tree[pyc_rel] = (4, "0" * 64)
        bad_lines = sorted(sums_text.splitlines() + [f"{'0' * 64}  {pyc_rel}"], key=lambda s: s.split("  ", 1)[1])
        bad_sums = "\n".join(bad_lines) + "\n"
        bad_expected = REQUIRED_FILES + (pyc_rel,)

        def _on() -> tuple[bool, str]:
            ok_pyc, msg_pyc, _ = check_manifest_integrity(
                bad_sums,
                bad_tree,
                reject_pycache=True,
                expected_files=bad_expected,
            )
            return ok_pyc, msg_pyc

        def _off() -> tuple[bool, str]:
            ok_pyc, msg_pyc, _ = check_manifest_integrity(
                bad_sums,
                bad_tree,
                reject_pycache=False,
                expected_files=bad_expected,
            )
            return ok_pyc, msg_pyc

        ok_kt, _ = gr.run_kill_test("ctrl_12_pyc_inventory_guard", _on, _off)
        return ok_kt

    def ctrl_13() -> bool:
        # B13-R2 strict JSON duplicate-key guard
        dup_json = '{"a": 1, "a": 2}'

        def _on() -> tuple[bool, str]:
            try:
                gr.loads_strict_json(dup_json, label="dup_ctrl")
                return True, "unexpectedly parsed duplicate keys"
            except Exception as exc:
                return False, str(exc)

        def _off() -> tuple[bool, str]:
            json.loads(dup_json)
            return True, "stdlib json.loads accepted duplicate keys"

        ok_kt, _ = gr.run_kill_test("strict_json_duplicate_key_guard", _on, _off)
        return ok_kt

    def ctrl_14() -> bool:
        # SP1-R12-03 + B13-R2 DivRem 184-run smt2_sha256 tamper guard
        bad_data = copy.deepcopy(data)
        bad_data["data/divrem_results.json"]["divrem_runs_184"][0]["smt2_sha256"] = "0" * 64  # type: ignore[index]

        def _on() -> tuple[bool, str]:
            ok_d, msg_d, _ = extract_and_check_datasets(bad_data, poly_eval_map, check_divrem_184_hashes=True)
            return ok_d, msg_d

        def _off() -> tuple[bool, str]:
            ok_d, msg_d, _ = extract_and_check_datasets(bad_data, poly_eval_map, check_divrem_184_hashes=False)
            return ok_d, msg_d

        ok_kt, _ = gr.run_kill_test("divrem_184_smt2_guard", _on, _off)
        return ok_kt

    def ctrl_15() -> bool:
        # B13-R2 + B13-R5 exact closure ID boundary guard
        mut_closure = texts["FINDINGS-CLOSURE.md"].replace("| `SP1-R12-01` |", "| `SP1-R12-01X` |", 1)

        def _on() -> tuple[bool, str]:
            return check_closure_ledger(mut_closure)

        def _off() -> tuple[bool, str]:
            ok_sub = all(cid in mut_closure for cid in EXPECTED_CLOSURE_IDS)
            return ok_sub, "substring fallback accepted SP1-R12-01X"

        ok_kt, _ = gr.run_kill_test("closure_id_exact_boundary_guard", _on, _off)
        return ok_kt

    def ctrl_16() -> bool:
        bad_data = copy.deepcopy(data)
        bad_data["data/divrem_results.json"]["l3_extra_claim"] = True  # type: ignore[index]
        ok_kt, _ = gr.run_kill_test(
            "closed_data_schema_guard",
            lambda: check_closed_sp1_schemas(bad_data, manifest),
            lambda: (True, "closed data schema guard disabled"),
        )
        return ok_kt

    def ctrl_17() -> bool:
        bad_m = copy.deepcopy(manifest)
        bad_m["verification_scope"]["l3_extra_claim"] = True
        ok_kt, _ = gr.run_kill_test(
            "closed_claims_schema_guard",
            lambda: check_closed_sp1_schemas(data, bad_m),
            lambda: (True, "closed claims schema guard disabled"),
        )
        return ok_kt

    def ctrl_18() -> bool:
        bad_data = copy.deepcopy(data)
        bad_data["data/sat_control_witnesses.json"]["count"] = -1  # type: ignore[index]
        ok_kt, _ = gr.run_kill_test(
            "exact_nonneg_int_guard",
            lambda: check_closed_sp1_schemas(bad_data, manifest),
            lambda: (True, "exact nonnegative int guard disabled"),
        )
        return ok_kt

    def ctrl_19() -> bool:
        junk_pdf = b"X" * 4096
        wrong_root_pdf = (
            b"%PDF-1.4\n"
            + b"%" + b"0" * 1024 + b"\n"
            + b"1 0 obj\n<< /Type /Pages /Count 3 /Kids [] >>\nendobj\n"
            + b"2 0 obj\n<< /Type /Pages /Count 5 /Kids [1 0 R] >>\nendobj\n"
            + b"3 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n"
            + b"trailer\n<< /Root 3 0 R >>\n%%EOF\n"
        )

        def _on() -> tuple[bool, str]:
            ok_j, msg_j = check_pdf_bytes_valid(junk_pdf)
            if ok_j:
                return True, f"junk accepted: {msg_j}"
            return check_pdf_bytes_valid(wrong_root_pdf)

        def _off() -> tuple[bool, str]:
            return (len(junk_pdf) > 1024 and b"/Count 3" in wrong_root_pdf, "size/substring PDF check accepted invalid PDFs")

        ok_kt, _ = gr.run_kill_test(
            "pdf_format_and_page_count_guard",
            _on,
            _off,
        )
        return ok_kt

    def ctrl_20() -> bool:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            pkg = td_path / "pkg"
            outside = td_path / "outside_dir"
            outside.mkdir()
            shutil.copytree(ROOT, pkg, symlinks=True, copy_function=shutil.copyfile)
            for _dp, _dns, _fns in os.walk(pkg):
                os.chmod(_dp, 0o700)
                for _fn in _fns:
                    os.chmod(os.path.join(_dp, _fn), 0o600)
            link_path = pkg / "l3_link_dir"
            synthetic = False
            try:
                os.symlink(outside, link_path, target_is_directory=True)
            except OSError:
                synthetic = True

            def _sim_walk(root_arg: Path, followlinks: bool = False):
                for dp, dns, fns in os.walk(root_arg, followlinks=followlinks):
                    if Path(dp) == pkg:
                        dns_list = sorted(dns + ["l3_link_dir"])
                        dns[:] = dns_list
                    yield dp, dns, fns

            def _sim_lstat(p: Path):
                if p == link_path:
                    return os.stat_result((stat.S_IFLNK | 0o777, 0, 0, 1, 0, 0, 0, 0, 0, 0))
                return os.lstat(p)

            def _eval(reject_symlinks: bool) -> tuple[bool, str]:
                if synthetic:
                    t = snapshot_tree(
                        pkg,
                        walk_fn=_sim_walk,
                        lstat_fn=_sim_lstat,
                        reject_symlinks=reject_symlinks,
                    )
                else:
                    t = snapshot_tree(pkg, reject_symlinks=reject_symlinks)
                ok_m, msg_m, _ = check_manifest_integrity(sums_text, t)
                return ok_m, msg_m

            ok_kt, _ = gr.run_kill_test(
                "symlink_dir_guard",
                lambda: _eval(True),
                lambda: _eval(False),
            )
            return ok_kt

    def _copy_writable_sp1(dst: Path) -> None:
        shutil.copytree(ROOT, dst, symlinks=True, copy_function=shutil.copyfile)
        for _dp, _dns, _fns in os.walk(dst):
            os.chmod(_dp, 0o700)
            for _fn in _fns:
                os.chmod(os.path.join(_dp, _fn), 0o600)

    def ctrl_21() -> bool:
        def _eval(enforce: bool) -> tuple[bool, str]:
            with tempfile.TemporaryDirectory() as td:
                pkg = Path(td) / "pkg"
                _copy_writable_sp1(pkg)
                (pkg / "l3_empty_dir").mkdir()
                ok_m, msg_m, _ = check_manifest_integrity(sums_text, snapshot_tree(pkg), check_dir_inventory=enforce)
                return ok_m, msg_m
        ok_kt, _ = gr.run_kill_test("fsshape_empty_dir_guard", lambda: _eval(True), lambda: _eval(False))
        return ok_kt

    def ctrl_22() -> bool:
        def _eval(enforce: bool) -> tuple[bool, str]:
            with tempfile.TemporaryDirectory() as td:
                pkg = Path(td) / "pkg"
                _copy_writable_sp1(pkg)
                (pkg / "scripts" / "__pycache__").mkdir()
                ok_m, msg_m, _ = check_manifest_integrity(sums_text, snapshot_tree(pkg), reject_pycache=enforce, check_dir_inventory=enforce)
                return ok_m, msg_m
        ok_kt, _ = gr.run_kill_test("fsshape_pycache_dir_guard", lambda: _eval(True), lambda: _eval(False))
        return ok_kt

    def ctrl_23() -> bool:
        def _eval(enforce: bool) -> tuple[bool, str]:
            with tempfile.TemporaryDirectory() as td:
                tdp = Path(td)
                pkg = tdp / "pkg"
                _copy_writable_sp1(pkg)
                ext = tdp / "ext_copy"
                target = pkg / "CITATION.cff"
                blob = target.read_bytes()
                ext.write_bytes(blob)
                target.unlink()
                os.link(ext, target)
                t = snapshot_tree(pkg)
                if not enforce and "CITATION.cff" in t and t["CITATION.cff"][0] == "HARDLINK":
                    t["CITATION.cff"] = (len(blob), sha256_bytes(blob))
                ok_m, msg_m, _ = check_manifest_integrity(sums_text, t, check_hardlinks=enforce)
                return ok_m, msg_m
        ok_kt, _ = gr.run_kill_test("fsshape_hardlink_guard", lambda: _eval(True), lambda: _eval(False))
        return ok_kt

    def ctrl_24() -> bool:
        tab_sums = sums_text.replace("  ", "\t", 1).encode("utf-8")
        crlf_sums = sums_text.replace("\n", "\r\n").encode("utf-8")

        def _eval(enforce: bool) -> tuple[bool, str]:
            ok_t, msg_t, _ = check_manifest_integrity(tab_sums, snap, strict_manifest_grammar=enforce)
            if not ok_t:
                return False, msg_t
            ok_c, msg_c, _ = check_manifest_integrity(crlf_sums, snap, strict_manifest_grammar=enforce)
            return ok_c, msg_c

        ok_kt, _ = gr.run_kill_test("b13r10_strict_manifest_grammar", lambda: _eval(True), lambda: _eval(False))
        return ok_kt

    def _clean_env_r12() -> dict[str, str]:
        return {k: v for k, v in os.environ.items() if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"}

    def _sp1_r13_kill(name: str, _anchor: str, fn_on, fn_off) -> None:
        ok_k, msg_k = gr.run_kill_test(name, fn_on, fn_off)
        if not ok_k:
            raise ValueError(msg_k)

    def ctrl_25() -> bool:
        import subprocess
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
                    env_pp = _clean_env_r12()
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
                    env_pp = _clean_env_r12()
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

            _sp1_r13_kill(
                "b13r12_pythonpath_guard",
                "verify.py:_trusted_start",
                _r13_pp_on,
                _r13_pp_off,
            )

            def _r13_entry_on():
                expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"
                root_script = os.path.join(str(ROOT), "verify.py")
                env_clean = _clean_env_r12()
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
                p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=_clean_env_r12(), capture_output=True, text=True, timeout=60)
                if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
                    return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
                return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

            _sp1_r13_kill(
                "b13r13_entry_flags_guard",
                "verify.py:_trusted_start",
                _r13_entry_on,
                _r13_entry_off,
            )
        except (AssertionError, ValueError):
            return False
        return True

    def ctrl_26() -> bool:
        import subprocess
        def _pg_on() -> tuple[bool, str]:
            env_g = _clean_env_r12()
            env_g["GCY_TRUSTED_START"] = "1"
            p = subprocess.run([sys.executable, "-I", "-S", str(ROOT / "verify.py"), "--stage0-only"], cwd=str(ROOT), env=env_g, capture_output=True, text=True, timeout=60)
            if p.returncode == 1 and "TRUSTED_START_FAILED" in p.stderr:
                return False, "preset GCY_TRUSTED_START=1 rejected with exit 1"
            return True, f"preset GCY_TRUSTED_START=1 accepted: rc={p.returncode}"
        def _pg_off() -> tuple[bool, str]:
            p = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", str(ROOT / "verify.py"), "--stage0-only"], cwd=str(ROOT), env=_clean_env_r12(), capture_output=True, text=True, timeout=60)
            return (p.returncode == 0 and "STAGE0_VERIFIED_OK" in p.stdout), f"clean rc={p.returncode}"
        ok_pg, _ = gr.run_kill_test("b13r13_preset_guard_exit1", _pg_on, _pg_off)
        return ok_pg

    return [
        (1, "modified SHA256SUMS digest", ctrl_1),
        (2, "DivRemChip dual_all_unsat flip", ctrl_2),
        (3, "duplicated div opcode (divu relabeled as div)", ctrl_3),
        (4, "poly_eval missing full_accepts boolean field", ctrl_4),
        (5, "AST assert insertion", ctrl_5),
        (6, "StoreByteChip timeout relabeled as unsat", ctrl_6),
        (7, "L2 scope check: OPEN outside these chips -> PROVED", ctrl_7),
        (8, "CITATION.cff generated summary block change", ctrl_8),
        (9, "v2.1 P0-1: regex allowlist check", ctrl_9),
        (10, "v2.1 P0-2: appended free-prose check", ctrl_10),
        (11, "v2.1 P0-4: CITATION.cff date-released under DRAFT rejected", ctrl_11),
        (12, "2121Z R2 .pyc artifact guard (ON reject / OFF accept)", ctrl_12),
        (13, "B13-R2 strict JSON duplicate-key guard", ctrl_13),
        (14, "SP1-R12-03 DivRem 184-run smt2_sha256 mismatch guard", ctrl_14),
        (15, "B13-R2/R5 exact closure ID boundary guard", ctrl_15),
        (16, "B13-R7 closed data JSON schema guard", ctrl_16),
        (17, "B13-R7 closed claims JSON schema guard", ctrl_17),
        (18, "B13-R7 exact nonnegative integer guard", ctrl_18),
        (19, "B13-R7 PDF format and page-count guard", ctrl_19),
        (20, "0110Z directory symlink lstat guard (ON reject / OFF accept)", ctrl_20),
        (21, "B13-R9.1 empty ordinary directory rejected (R2 non-vacuity)", ctrl_21),
        (22, "B13-R9.1 empty __pycache__ directory rejected (R2 non-vacuity)", ctrl_22),
        (23, "B13-R9.2 hardlinked regular file rejected (R2 non-vacuity)", ctrl_23),
        (24, "B13-R10.3 strict canonical SHA256SUMS.txt grammar (R2 non-vacuity)", ctrl_24),
        (25, "B13-R13 cache-independent -I -S -B shadow, -S + PYTHONPATH, and entry-flags guard", ctrl_25),
        (26, "B13-R13 preset GCY_TRUSTED_START=1 exit-1 guard", ctrl_26),
    ]


def run() -> int:
    parser = argparse.ArgumentParser(description=f"Verify {SLUG} archive (endpoint tree snapshot invariance).")
    parser.add_argument("--stage0-only", action="store_true", help="Run Stage 0 integrity checks only and exit.")
    parser.add_argument("--tamper-control", type=int, choices=list(range(1, 27)), default=None)
    args = parser.parse_args()

    print(f"=== Verifying {SLUG} (Endpoint Tree Snapshot) ===")
    snap_before = snapshot_tree(ROOT)

    top_dirs = frozenset(
        p.name for p in ROOT.iterdir()
        if not os.path.islink(p) and stat.S_ISDIR(os.lstat(p).st_mode)
    )
    if top_dirs != EXPECTED_BUNDLE_DIRS:
        fail("Stage 0 Integrity", f"top-level directories {sorted(top_dirs)} != {sorted(EXPECTED_BUNDLE_DIRS)}")
        return 1

    sums_path = ROOT / "SHA256SUMS.txt"
    sums_st = os.lstat(sums_path) if sums_path.exists() or os.path.islink(sums_path) else None
    if sums_st is None or os.path.islink(sums_path) or stat.S_ISLNK(sums_st.st_mode) or not stat.S_ISREG(sums_st.st_mode):
        fail("Stage 0 Integrity", "SHA256SUMS.txt missing or non-regular")
        return 1
    sums_raw = sums_path.read_bytes()
    ok, msg, listed = check_manifest_integrity(sums_raw, snap_before)
    sums_text = sums_raw.decode("utf-8", errors="replace")
    if not ok:
        fail("Stage 0 Integrity", msg)
        return 1

    pin_file_errs = gr.check_pinned_file_digests(ROOT, PINNED_FILE_DIGESTS, label="PINNED_FILE_DIGESTS")
    if pin_file_errs:
        fail("Stage 0 Pinned Digests", "; ".join(pin_file_errs))
        return 1

    py_sources: dict[str, str] = {}
    for dp, dns, fns in os.walk(ROOT, followlinks=False):
        kept_dns: list[str] = []
        for dn in sorted(dns):
            dfull = Path(dp) / dn
            drel = dfull.relative_to(ROOT).as_posix()
            dst = os.lstat(dfull)
            if os.path.islink(dfull) or stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                fail("Stage 0 Integrity", f"disallowed directory entry in Python scan: {drel}")
                return 1
            kept_dns.append(dn)
        dns[:] = kept_dns
        for fn in sorted(fns):
            if not fn.endswith(".py"):
                continue
            pyf = Path(dp) / fn
            prel = pyf.relative_to(ROOT).as_posix()
            pst = os.lstat(pyf)
            if os.path.islink(pyf) or stat.S_ISLNK(pst.st_mode) or not stat.S_ISREG(pst.st_mode):
                fail("Stage 0 Integrity", f"disallowed Python file entry: {prel}")
                return 1
            py_sources[prel] = pyf.read_text(encoding="utf-8")
    ast_errs = gc.check_ast_zero_assert(py_sources)
    if ast_errs:
        fail("Stage 0 AST", "; ".join(ast_errs))
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 0 Integrity, Pinned Files & AST] PASS: {msg}; {len(PINNED_FILE_DIGESTS)}/{len(PINNED_FILE_DIGESTS)} PINNED_FILE_DIGESTS OK; AST_ASSERTS=0 ({len(py_sources)} Python files); 0 symlinks, 0 non-regular entries")

    strict_manifest = gr.load_strict_json(ROOT / "claims.json", label="claims.json")
    manifest = gc.load_manifest(ROOT / "claims.json")
    _req(isinstance(strict_manifest, dict) and isinstance(manifest, dict), "claims.json must be object")

    ok_sec, sec_msg = check_claims_structure_and_sections(manifest)
    if not ok_sec:
        fail("Stage 1 Manifest Pins", sec_msg)
        return 1

    for req in REQUIRED_FILES:
        if not (ROOT / req).is_file():
            fail("Stage 1 Structure", f"missing required file: {req}")
            return 1

    pdf_path = ROOT / f"paper/{SLUG}.pdf"
    if not pdf_path.is_file():
        fail("Stage 1 PDF", "missing PDF")
        return 1
    ok_pdf, pdf_msg = check_pdf_bytes_valid(pdf_path.read_bytes())
    if not ok_pdf:
        fail("Stage 1 PDF", pdf_msg)
        return 1

    texts = {rel: read_text(rel) for rel in TEXT_FILES}
    for tok in ("Succinct Labs", "Z3", "Creative Commons Attribution 4.0", COMMIT_HASH):
        if tok not in texts["NOTICE.md"]:
            fail("Stage 1 Attribution", f"NOTICE.md missing token: {tok}")
            return 1

    ok_cl, cl_msg = check_closure_ledger(texts["FINDINGS-CLOSURE.md"])
    if not ok_cl:
        fail("Stage 1 Closure Ledger", cl_msg)
        return 1

    if args.tamper_control is None:
        print(f"  [Stage 1 Structure, Pins, PDF & Closure] PASS: {sec_msg}; {pdf_msg}; {cl_msg}; NOTICE.md verified")

    json_rels = (
        "data/smt_scan_results.json",
        "data/divrem_results.json",
        "data/mem_chips_results.json",
        "data/ops_field_results.json",
        "data/field_sqrt_results.json",
        "data/poly_eval_results.json",
        "data/constraint_correspondence_ledger.json",
        "data/sat_control_witnesses.json",
    )
    data: dict[str, object] = {rel: gr.load_strict_json(ROOT / rel, label=rel) for rel in json_rels}

    ok_sc, sc_msg = check_closed_sp1_schemas(data, manifest)
    if not ok_sc:
        fail("Stage 2 Closed Schemas", sc_msg)
        return 1

    ok_p, pmsg, poly_eval_map = eval_reduced_poly_controls()
    if not ok_p:
        fail("Stage 2 Poly Evaluator", pmsg)
        return 1
    n_ref = verify_lt_reference_traces()
    ok_d, dmsg, actual_receipts = extract_and_check_datasets(data, poly_eval_map)
    if not ok_d:
        fail("Stage 2 Datasets", dmsg)
        return 1

    rep = gc.verify_claims(
        manifest,
        texts,
        data_by_file=data,
        actual_receipts=actual_receipts,
        bundle_root=ROOT,
    )
    if not rep.ok:
        fail("Stage 2 Claims Parity", "; ".join(rep.errors))
        return 1
    if args.tamper_control is None:
        print(
            f"  [Stage 2 Evaluators, Historical Receipts & Parity] PASS: "
            f"fresh Python offline ({pmsg}; {n_ref}/{n_ref} LtChip traces); "
            f"{dmsg}; claims parity ({rep.checked_claims} claims, {rep.checked_bounds} bounds, {rep.checked_receipts} receipts)"
        )

    hyg_errs = gc.check_hygiene(texts)
    if hyg_errs:
        fail("Stage 3 Hygiene", "; ".join(hyg_errs))
        return 1
    ok_all_h, all_hmsg = check_all_text_hygiene(ROOT)
    if not ok_all_h:
        fail("Stage 3 Archive Hygiene", all_hmsg)
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 3 Hygiene] PASS: gcy_claims hygiene clean (0 hits); {all_hmsg}")

    domain_ctrls = build_domain_controls(sums_text, snap_before, listed, data, poly_eval_map, py_sources, manifest, texts, actual_receipts)
    if args.tamper_control is not None:
        for cid, cname, fn in domain_ctrls:
            if cid == args.tamper_control:
                if fn():
                    print(f"  [Planted Tamper Control {cid}] EXPECTED REJECT (exit 1): {cname}")
                    return 1
                print(f"  [Planted Tamper Control {cid}] UNEXPECTED ACCEPT: {cname}")
                return 0
        return 1

    all_nc_ok, nc_outcomes = gc.run_negative_controls(
        manifest,
        texts,
        data_by_file=data,
        actual_receipts=actual_receipts,
    )
    if not all_nc_ok:
        fail("Stage 4 Automated Controls", f"automated negative control failed: {nc_outcomes}")
        return 1
    if not any(o.get("kind") == "generated_block_tamper" for o in nc_outcomes):
        fail("Stage 4 Automated Controls", "missing generated_block_tamper control")
        return 1
    for cid, cname, fn in domain_ctrls:
        if not fn():
            fail("Stage 4 Domain Controls", f"planted control {cid} failed to reject: {cname}")
            return 1
    print(f"  [Stage 4 Controls] PASS: {len(nc_outcomes)}/{len(nc_outcomes)} automated + {len(domain_ctrls)}/{len(domain_ctrls)} domain/R2 kill-test controls rejected")

    snap_after = snapshot_tree(ROOT)
    if snap_before != snap_after:
        fail("Stage 5 Endpoint Snapshot", "bundle tree modified between pre/post snapshots")
        return 1
    print(f"  [Stage 5 Endpoint Snapshot] PASS: {len(snap_after)} dir+file entries identical before/after run (endpoint snapshot only)")
    print("PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(run())
