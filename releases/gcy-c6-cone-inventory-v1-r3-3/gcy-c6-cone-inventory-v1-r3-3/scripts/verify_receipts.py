#!/usr/bin/env python3
"""Offline verifier for gcy-c6-cone-inventory-v1-r3.3 (v1.2.3).

Pure Python 3 stdlib, zero third-party deps, zero AST assert nodes. Authenticated Stage 0 bootstrap strips package paths from `sys.path` before stdlib imports and checks exact directory/file inventory, regular files (`st_nlink == 1`), zero symlinks/bytecode, canonical `SHA256SUMS.txt` grammar, and SHA-256 of every non-root file against `PINNED_FILE_DIGESTS` before loading `scripts/gcy_claims.py` (`gcy-claims-v2.5`) and `scripts/gcy_receipts.py` (`gcy-receipts-v1.2`) via `importlib.util.spec_from_file_location`. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.

Honest residual: Automated verification covers ledger-bound claims, anchored
assertions, exact/interval bounds, Lean/TeX/receipt invariants, strict JSON/TOML parsing, generated
summary blocks, pinned external reference provenance, cross-OS toolchain manifest parity,
R2 mechanism disablement tests, B13-R7 trust-root digest pinning + semantic checks, B13-R11
authenticated bootstrap, and configured public-document coverage tokens; free prose outside
ledger-bound anchors and generated summary blocks is human-reviewed rather than exhaustively
formalized. Visual PDF layout rendering lies outside automated verification.

Usage:
  python3 -B -O -I -S scripts/verify_receipts.py
  python3 -B -O -I -S scripts/verify_receipts.py --tamper-control 1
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
            "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_receipts.py on a clean interpreter\n"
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


def _is_pkg_sys_path(entry: str) -> bool:
    if entry in ("", "."):
        return True
    try:
        p_abs = os.path.abspath(entry)
        p_real = os.path.realpath(entry)
    except OSError:
        return True
    for base in (_ROOT_ABS, _ROOT_REAL):
        b_pref = base.rstrip(os.sep) + os.sep
        if p_abs == base or p_abs.startswith(b_pref):
            return True
        if p_real == base or p_real.startswith(b_pref):
            return True
    return False


sys.path[:] = [p for p in sys.path if not _is_pkg_sys_path(p)]

import argparse  # noqa: E402
import copy  # noqa: E402
import hashlib  # noqa: E402
import importlib.util  # noqa: E402
import json  # noqa: E402
import re  # noqa: E402
import shutil  # noqa: E402
import stat  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
import tomllib  # noqa: E402
import zlib  # noqa: E402
from datetime import datetime, timezone  # noqa: E402
from pathlib import Path  # noqa: E402

ROOT_PATH = Path(_ROOT_ABS)
ROOT = _ROOT_ABS
SLUG = "gcy-c6-cone-inventory-v1"
VERSION = "1.2.3"

GCY_CLAIMS_SHA256 = "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6"
GCY_RECEIPTS_SHA256 = "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503"

PINNED_DIRS = frozenset({
    "arxiv", "f381-openai-poincare", "isp-anthropic", "lean",
    "logs", "omega94-openai", "scripts", "vpvnp-anthropic",
})

PINNED_FILE_DIGESTS = {
    "CITATION.cff": "e67c86950ee3f7b238d532db871dade5203c708f85fd7cf6235aabef0b0a5d24",
    "FINDINGS-CLOSURE.md": "b4e887ad05b6c33c891bfbdbe6c0508450c348cb663f6517a10ac7d926c1b471",
    "INVENTORY.md": "3e28f113062eb1e41171232e6b2d648cf19d2e72cf42ff5230bf7d1f9ede2e95",
    "LICENSE": "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4",
    "NOTICE": "2242b3110cd3f6ec2477a60a737f3bbaa59dc638c78db62b7e49abb0cce59c42",
    "README.md": "cc8307be82c7b710ed7b65facb4b5fc6ebcfeb1a47778cccccbb65af6c73a11b",
    "REFS-MANIFEST.json": "ec2f99faf31044eb3ed9d1f97ad962930b40e7936ebb814dbf1661ed18b35d79",
    "REVIEW-ALLOWLIST.md": "0b32bf53fc483b0c9dab6ac4a67708c0798b344b48e46dfa6a75e5d0876b636f",
    "arxiv/c6-cone-inventory-public.pdf": "0bbcc7772f226b0a11c582faaf6ace6898682d3dcf77909963b9f4a1e1dc5d40",
    "arxiv/c6-cone-inventory-public.tex": "05e9065fb3ed6fd95c0008a5633be80660fbabda3e66811d53c73d7a3dc2cdd5",
    "claims.json": "2fdd6f185c3aed097a78f33530c3005221a766bb211646839aa0ed96d2708154",
    "f381-openai-poincare/CONE-INVENTORY.md": "9aafbb2407300c77d63226a4e9605e3282edab7b311469b5e0782c1d3071c92b",
    "isp-anthropic/CONE-INVENTORY.md": "f2336b400884a0b47f00899d981a91902d20403bcd773523adca902d146e5202",
    "lean/C6ConeReachCheck.lean": "22c6acc131397d3638b53d033f58ab7565dbc9b3fd405f7b6752d1cb9959ff7e",
    "lean/C6NegControlF381.lean": "72c22cbcb46983328f3638b34f7bdc7f45d755ff304ac9440b58337e9692bee6",
    "lean/C6NonVacuityF381.lean": "f207676badd3b2845ec892347e01dceed5a2652cd4ee8c7e7b601d78c6161b10",
    "lean/C6SardBridge.lean": "b91635386f233904785c90775a3345a5dae5e41096be36055922395c8cb35d0e",
    "lean/C6SardBridgeAxioms.lean": "a857d573bc619c12ec686730895dd71f54b554917ad8f91b903502ed5d6eb02a",
    "lean/C6SardBridgeNeg.lean": "59a9377b2bdfeb0cda83d6ac86c6b4ba75bd85a35da174a791a4c70da91c3c55",
    "lean/C6WitnessAxioms.lean": "888ed719e220f3ee16b3dcd2f0e15551012d6621e69bcc10c008f591331c75d4",
    "logs/f381_checkers_summary.txt": "ad8b297bf7709e08d4dcdaec4676a52711fcce3c9466f93d007027990ba0ec6a",
    "logs/lean4lean_f381_nv.log": "94fc22c11faf9fa2c8580ede7fc99fc47df5b8aaee417888d5a81c14a5dbf7ee",
    "logs/leanchecker_f381_nv.log": "1b50b7d8a872805a751abeb53a0f8c7db093c6b2db7642ad259fe83b913e5d0e",
    "logs/mathlib_invariance_grep.txt": "925854fd37ec8d0bc71f6f547b7a825b08f0d07bbcf933d535db911e4b7b45d8",
    "logs/neg_control_f381.log": "5cd4d596395521021a241ddc7bafc78407673e54ed69c245245eccd5b5bbf0b8",
    "logs/neg_sard_bridge.log": "cfae8ac1cece6ae5025b933c70919377393c88284092c32323a09cd863a09584",
    "logs/sard_and_annulus_exact.txt": "e9573de00df79d800a3bc0f79f22eacf8a4fe7e018a79900afeb17f69c266ad8",
    "logs/sard_bridge_axioms.log": "37376ea072be11c9845b4c14769f272689aa4cb0a64dd29f0e7959406a9156ff",
    "logs/sard_bridge_checkers.log": "25fa8cab1ad67de4291410ac7d8f899044a71b38c30668e4b43b01d17426e212",
    "logs/sard_bridge_nanoda.log": "194745914beaa07c90e6bd50b932a7640cff0d2fcebdb55f02433f4136f24bb6",
    "logs/test_nanoda.log": "e3da1614cb2bf6193f76b6a94bc99f2bf90f959cc887921a6f3e08c5413fef90",
    "logs/witness_axioms.log": "385ce6360b68e52ab822846d143f77769fe33d2d132e540fabc372bcadc1c8cb",
    "omega94-openai/CONE-INVENTORY.md": "02fdcfebb9b2f8ed526aaa71021bc43c2ed7abcb1f8d40b7b15b9d3ef65049f9",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
    "vpvnp-anthropic/CONE-INVENTORY.md": "0d7bf83c4f6ff1684896e266386cc6ec4a7e1234cf8e6532ab15a18e4040f885",
}
PINNED_FILE_SHA256 = PINNED_FILE_DIGESTS

REQUIRED_FILES = tuple(sorted(set(PINNED_FILE_DIGESTS) | {"scripts/verify_receipts.py"}))


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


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


def _snap_file_keys(snap):
    return [k for k, m in snap.items() if m[0] not in ("DIR", "PYCACHE_DIR", "SYMLINK", "SYMLINK_DIR", "NON_DIR", "NON_REGULAR", "HARDLINK")]


def check_manifest_integrity(sums_text, tree_files, *, check_pycache=True, check_unlisted=True, check_dir_inventory=True, check_hardlinks=True, check_manifest_grammar=True):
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
        if check_pycache and (meta[0] == "PYCACHE_DIR" or rel.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/")):
            return False, f"bytecode artifact prohibited in bundle: {rel}", {}
        if meta[0] == "PYCACHE_DIR" or rel == "SHA256SUMS.txt":
            continue
        if rel not in listed:
            if check_unlisted:
                return False, f"unlisted file in bundle: {rel}", {}
            continue
        if meta[1] != listed[rel]:
            return False, f"SHA-256 mismatch for {rel}: got {meta[1]} expected {listed[rel]}", {}

    if check_dir_inventory and actual_dirs != set(PINNED_DIRS):
        missing_d = sorted(set(PINNED_DIRS) - actual_dirs)
        extra_d = sorted(actual_dirs - set(PINNED_DIRS))
        return False, f"directory inventory mismatch: missing={missing_d} extra={extra_d}", {}

    for rel in listed:
        if rel not in tree_files:
            return False, f"listed file missing on disk: {rel}", {}

    return True, f"{len(listed)}/{len(listed)} sealed files, {len(actual_dirs)} pinned dirs, st_nlink==1, zero symlinks, zero non-regular files, zero duplicates, zero unlisted files", listed


def _stage0_authenticated_bootstrap(root_str):
    try:
        rst = os.stat(root_str)
    except OSError as exc:
        print(f"  [Stage 0 Integrity] FAIL: cannot stat root: {exc}", file=sys.stderr)
        raise SystemExit(1)
    if not stat.S_ISDIR(rst.st_mode):
        print("  [Stage 0 Integrity] FAIL: root is not a directory", file=sys.stderr)
        raise SystemExit(1)

    snap = snapshot_tree(root_str, check_symlink_dirs=True)

    actual_dirs = set()
    for rel, meta in snap.items():
        if meta[0] == "DIR":
            actual_dirs.add(meta[1])
            continue
        if meta[0] in ("SYMLINK", "SYMLINK_DIR", "NON_DIR", "NON_REGULAR"):
            print(f"  [Stage 0 Integrity] FAIL: symlink or non-regular entry prohibited in bundle: {rel}", file=sys.stderr)
            raise SystemExit(1)
        if meta[0] == "HARDLINK":
            print(f"  [Stage 0 Integrity] FAIL: hardlinked regular file prohibited in bundle (st_nlink={meta[1]}): {rel}", file=sys.stderr)
            raise SystemExit(1)
        if meta[0] == "PYCACHE_DIR" or rel.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/"):
            print(f"  [Stage 0 Integrity] FAIL: bytecode artifact prohibited in bundle: {rel}", file=sys.stderr)
            raise SystemExit(1)

    if actual_dirs != set(PINNED_DIRS):
        missing_d = sorted(set(PINNED_DIRS) - actual_dirs)
        extra_d = sorted(actual_dirs - set(PINNED_DIRS))
        print(f"  [Stage 0 Integrity] FAIL: directory inventory mismatch: missing={missing_d} extra={extra_d}", file=sys.stderr)
        raise SystemExit(1)

    expected_all = set(PINNED_FILE_DIGESTS) | {"scripts/verify_receipts.py", "SHA256SUMS.txt"}
    actual_all = set(_snap_file_keys(snap))
    if actual_all != expected_all:
        missing_f = sorted(expected_all - actual_all)
        extra_f = sorted(actual_all - expected_all)
        print(f"  [Stage 0 Integrity] FAIL: exact file inventory mismatch: missing={missing_f} extra={extra_f}", file=sys.stderr)
        raise SystemExit(1)

    sums_p = os.path.join(root_str, "SHA256SUMS.txt")
    try:
        with open(sums_p, "rb") as fh:
            sums_raw = fh.read().decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        print(f"  [Stage 0 Integrity] FAIL: cannot read SHA256SUMS.txt: {exc}", file=sys.stderr)
        raise SystemExit(1)

    ok_m, msg_m, listed = check_manifest_integrity(sums_raw, snap)
    if not ok_m:
        print(f"  [Stage 0 Integrity] FAIL: {msg_m}", file=sys.stderr)
        raise SystemExit(1)

    for rel_p, exp_h in sorted(PINNED_FILE_DIGESTS.items()):
        got_meta = snap.get(rel_p)
        if got_meta is None or got_meta[1] != exp_h:
            got_h = got_meta[1] if got_meta is not None else "<missing>"
            print(f"  [Stage 0 Integrity] FAIL: pinned SHA-256 mismatch for {rel_p}: got {got_h} expected {exp_h}", file=sys.stderr)
            raise SystemExit(1)

    return snap, sums_raw, listed, msg_m


def _load_authenticated_module(name: str, file_path: str):
    spec = importlib.util.spec_from_file_location(name, file_path)
    if spec is None or spec.loader is None:
        print(f"  [Stage 0 Integrity] FAIL: cannot load authenticated module {name} from {file_path}", file=sys.stderr)
        raise SystemExit(1)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


_INTERP_FLAGS = ",".join(
    fl for fl, en in (("I", sys.flags.isolated), ("S", sys.flags.no_site), ("B", sys.flags.dont_write_bytecode), ("O", sys.flags.optimize)) if en
)
print(f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={_INTERP_FLAGS}", flush=True)
_STAGE0_SNAP, _STAGE0_SUMS, _STAGE0_LISTED, _STAGE0_MSG = _stage0_authenticated_bootstrap(ROOT)
gc = _load_authenticated_module("gcy_claims", os.path.join(ROOT, "scripts", "gcy_claims.py"))
gr = _load_authenticated_module("gcy_receipts", os.path.join(ROOT, "scripts", "gcy_receipts.py"))
if "--stage0-only" in sys.argv[1:]:
    print(f"  [Stage 0 Integrity] PASS: authenticated bootstrap; {_STAGE0_MSG}")
    print("STAGE0_VERIFIED_OK")
    raise SystemExit(0)


EXPECTED_MG_GREP_HITS = [
    ("Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean", 259),
    ("Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean", 260),
    ("Mathlib/AlgebraicGeometry/Morphisms/FlatDescent.lean", 109),
    ("Mathlib/AlgebraicGeometry/Morphisms/FlatMono.lean", 55),
    ("Mathlib/AlgebraicGeometry/Gluing.lean", 416),
    ("Mathlib/Geometry/RingedSpace/OpenImmersion.lean", 320),
    ("Mathlib/Topology/Homeomorph/Lemmas.lean", 579),
    ("Mathlib/Topology/Homeomorph/Defs.lean", 462),
    ("Mathlib/Topology/SeparatedMap.lean", 157),
    ("Mathlib/Topology/Constructions/SumProd.lean", 787),
    ("Mathlib/Topology/Constructions/SumProd.lean", 790),
    ("Mathlib/Topology/Algebra/Constructions.lean", 170),
    ("Mathlib/Topology/Constructions.lean", 1270),
    ("Mathlib/Topology/Sets/Closeds.lean", 524),
    ("Mathlib/Topology/Connected/Clopen.lean", 50),
    ("Mathlib/Topology/Connected/Clopen.lean", 73),
    ("Mathlib/Topology/Connected/Clopen.lean", 78),
    ("Mathlib/Topology/Connected/Basic.lean", 381),
    ("Mathlib/Topology/Connected/LocallyConnected.lean", 145),
    ("Mathlib/Topology/Bases.lean", 419),
    ("Mathlib/Topology/Bases.lean", 420),
    ("Mathlib/Topology/Bases.lean", 426),
    ("Mathlib/Topology/Compactification/OnePoint/Basic.lean", 273),
    ("Mathlib/Topology/Maps/Basic.lean", 313),
    ("Mathlib/Topology/Maps/Basic.lean", 460),
]

LOCAL_MARKERS = (
    "d" + ":\\",
    "d" + ":/",
    "c:" + "\\users",
    "c:" + "/users",
    "fi" + "le:///",
    "/ho" + "me/",
    "/ro" + "ot/",
    "/mn" + "t/",
    "/us" + "ers/",
    "/tm" + "p/",
    "sonny" + "justcheckin",
)
WIN_DRIVE_RE = re.compile(
    r"(?<![a-zA-Z])[A-Za-z]:[/\\]|" + "fi" + "le:///|" + "/ho" + "me/|" + "Sonny" + "JustCheckin"
)
GCY_MODEL_CREDIT_RE = re.compile(
    r"\b("
    + "|".join([
        "cla" + "ude",
        "cod" + "ex",
        "gem" + "ini",
        "antigrav" + "ity",
        "chatg" + "pt",
        "gp" + "t-?[0-9]*",
        "sonn" + "et",
        "op" + "us",
    ])
    + r")\b",
    re.IGNORECASE,
)
DISALLOWED_LEAN_RE = re.compile(
    r"\b(sorry|axiom|opaque|unsafe|native_decide|implemented_by|extern|ofReduceBool|trustCompiler)\b"
)

EXPECTED_F381_NANODA_TARGETS = {
    "schoenflies_double": ("OAI.GeometricTopology.Schoenflies.interior_homeomorphic_of_double", 36576),
    "sard": ("OAI.Analysis.Sard.measure_criticalValues", 44858),
    "vankampen": ("OAI.AlgebraicTopology.VanKampen.StarCover.mapping", 15302),
    "uhlenbeck_fixed": ("OAI.Yamabe.Uhlenbeck.Compactness.compact_fixed", 62822),
    "hadamard": ("OAI.DifferentialTopology.hadamard_lemma", 42721),
    "morse": ("OAI.DifferentialTopology.SmoothAt.morse_lemma", 48883),
    "fredholm": ("OAI.Analysis.Fredholm.isFredholm_of_parametrices", 25703),
    "weitzenbock": ("OAI.Yamabe.Dirac.weitzenbock", 40526),
    "lichnerowicz": ("OAI.Yamabe.Dirac.lichnerowicz", 40483),
    "excision": ("OAI.AlgebraicTopology.AugmentedSingular.excision", 17395),
    "bing": ("OAI.GeometricTopology.Shrinking.BingCondition.approximable", 13433),
    "sphere_H2": ("OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2", 74262),
    "sphere_euler": ("OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler", 74709),
    "nv_witnesses": ("C6NonVacuityF381.witness_vankampen_real", 16114),
}

EXPECTED_BFS_REACH = {
    "OAI.GeometricTopology.InvarianceOfDomain.open_eqdim": True,
    "OAI.GeometricTopology.InvarianceOfDomain.image_mem_nhds": True,
    "OAI.GeometricTopology.Schoenflies.interior_homeomorphic_of_double": True,
    "OAI.GeometricTopology.Schoenflies.ProperQuotient.homeomorphic_of_one_fiber": True,
    "OAI.Analysis.Sard.measure_criticalValues": True,
    "OAI.AlgebraicTopology.VanKampen.StarCover.mapping": False,
    "OAI.Yamabe.Uhlenbeck.Compactness.compact_fixed": True,
    "OAI.Yamabe.Uhlenbeck.Compactness.compact": True,
    "OAI.DifferentialTopology.hadamard_lemma": True,
    "OAI.DifferentialTopology.SmoothAt.morse_lemma": True,
    "OAI.Analysis.Fredholm.isFredholm_of_parametrices": True,
    "OAI.Yamabe.Dirac.weitzenbock": True,
    "OAI.Yamabe.Dirac.lichnerowicz": True,
    "OAI.AlgebraicTopology.AugmentedSingular.excision": True,
    "OAI.GeometricTopology.Shrinking.BingCondition.approximable": True,
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2": True,
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler": True,
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy": True,
}

EXPECTED_WITNESS_DECLS = [
    "C6NonVacuityF381.witness_invariance_of_domain",
    "C6NonVacuityF381.witness_sard_quadratic",
    "C6NonVacuityF381.witness_hadamard",
    "C6NonVacuityF381.witness_morse_lemma",
    "C6NonVacuityF381.witness_fredholm_id",
    "C6NonVacuityF381.witness_excision_real",
    "C6NonVacuityF381.witness_bing_unit_interval",
    "C6NonVacuityF381.witness_vankampen_real",
]

EXPECTED_SARD_FINGERPRINTS = {
    "E": "b497c8ba7f01b62a3147d9ae65652772ff3f81e57aa19b116f1283fef7a3cc60",
    "fderivRank": "7647d6b54cb0ed486b1df74a250d7b2ae1d27d36b074235944b24ca0f8f36d18",
    "IsCriticalPoint": "d81025e60d227f63d882c682285d8df5ff4f070cc1c80af74acd5a843941898c",
    "criticalValues": "0e4b7b6391ecfc78709fa527614d2397e65b1c6e32274a09778ea55b94787aaa",
    "sard_sig": "91cf422de1e83c5de26695ca3e8c0c8d21e6c45d6964ef3c0133288eaf5b9087",
}

SARD_L4L_DECLS = "395323"
SARD_NANODA_DECLS = "44884"

EXPECTED_SARD_ANNULUS_SECTION_SHA256 = {
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/Challenge.lean': '3d48b512e1c93d360280fd351d01a0aed1206a3427dcf6fd83bdaeba85403829',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/ChallengeDeps.lean': '9a0d71c8f9fba115a3a8f0d470c65bfe10df80b067375763335260163202030c',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/README.md': '619b5d48e144f662bc482970ba7a75d7d86569adf250f4e66d307f92cdbf0204',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/Solution.lean': 'd474e7c758b3b953c6db806a739a1fe1d2675bdba026da6bbd613de37d01c10c',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/Submission.lean': '88f32cbcdbf9ff30e90c858d07b34389f72112471c2ece9cc2bc01c9a4fe0893',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/Submission/Helpers.lean': '304879ba8d4e04cb30b75e96c601d465bc30da2c3c35f2b4ee7fcfb20d6bc690',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/WorkspaceTest.lean': '5734366c0f0cc726ee2a11057c6820838c3167f3ec1f6c7d1805f956bbfa51a6',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/config.json': '29b6c2a7d5040aa71cd1f3123530a8a8634edb853eff054b38336e0593f96796',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/holes.json': 'b34348dc85dbc2b79cda60e092f5ac0d0aced2daa2e47182feba372c252ae8c9',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/lakefile.toml': 'c6d7c6e2fed398cbf16d76b454b605070ff60f1bec2294fac940d0febbefe602',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_dim_four/lean-toolchain': '09baa6d80390a55f82416868aa9c7aa7bb80b3ad821770cea858b5fc6435da37',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/Challenge.lean': 'c2c3aede9bbd42d4faad2599d44ebbd084a546c5627395e6351ef39e97cbf1b8',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/ChallengeDeps.lean': '9a0d71c8f9fba115a3a8f0d470c65bfe10df80b067375763335260163202030c',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/README.md': '0c23743dd9b7ae1a447d875de7e86c7f162719a666c5f258770f195f0f79adfc',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/Solution.lean': '1b99a53dbbcd7bceefd883b747b29a047e0f38e822d992b2f10a45f3f55fb5c5',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/Submission.lean': 'af49bebd19d3416a43bdfd6e6a3de40877e3f3d1c69a34a5bc38656c7d23f546',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/Submission/Helpers.lean': '304879ba8d4e04cb30b75e96c601d465bc30da2c3c35f2b4ee7fcfb20d6bc690',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/WorkspaceTest.lean': '5734366c0f0cc726ee2a11057c6820838c3167f3ec1f6c7d1805f956bbfa51a6',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/config.json': '746f77e5555d282b8b27fac77c275b0d9ff3f79f019d78220142578f7b7dcf43',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/holes.json': '2ad4c97bf92f393dcdc0e4acef5f203f2b5d82ee083dd012935b9f8244c5c32d',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/lakefile.toml': '86e750b49bfd9812ad0e2e90ac14d6ff9a6dc8db886c0894f69ecbe36f46e00a',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/annulus_theorem_high_dim/lean-toolchain': '09baa6d80390a55f82416868aa9c7aa7bb80b3ad821770cea858b5fc6435da37',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/Challenge.lean': '726f842670a29337fed40ddfaa0cb8b5ae88a82bd3bf0ba668fa5c9c336ef3c2',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/ChallengeDeps.lean': '242cd1e6c060b0e1f3f146aa5b3203da0437a1d6ddbf096fd0f5f6d87015fe00',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/README.md': '1b80febf108d019735240a5a158142195aad7ec47223d40da4ccfc88bb8cdf9c',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/Solution.lean': '63656256e5d67876658966d39b91af2f7b86b6d8c108ff809c836cb0b7c7586b',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/Submission.lean': '3b3cbbd705b038c0778218ca2abe5990e03bdf75474cdcbdc60794183529406a',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/Submission/Helpers.lean': '304879ba8d4e04cb30b75e96c601d465bc30da2c3c35f2b4ee7fcfb20d6bc690',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/WorkspaceTest.lean': '5734366c0f0cc726ee2a11057c6820838c3167f3ec1f6c7d1805f956bbfa51a6',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/config.json': '0b607771b044cf8148ec03ec5ec84811268e67c91ceeff9a5278c5a9edad15df',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/holes.json': 'ce64bec5e045efd8f1b8fbc6f95a76d69c090737c3de509043809c05dfcddc8f',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/lakefile.toml': '764f0d5a79858058d540a24f4c044923d9559de79e2aed015bf831a69baa822a',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/lean-toolchain': '09baa6d80390a55f82416868aa9c7aa7bb80b3ad821770cea858b5fc6435da37',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/Challenge.lean': '1af9ecbea7298cf464f13baad2f6323240c4833c47d5d9e0edd4939bbb5f7591',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/ChallengeDeps.lean': 'fa289b641ddcd008f29a0a3569053f39a4d7b12bf6fb28e02d66d2abd962904e',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/README.md': 'c5554551b2bee79ffbb17620bfc56d65eff5a05b91cec1e8e940fe2e286bd4fa',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/Solution.lean': 'e1bedca88e50a957299f5beb38f1ba4b6198d5b38e13f97915c768e85bbfc3ab',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/Submission.lean': 'd6b272a72844c065495e6c4457acc706335ed0d952914b8e2674b479c1d259a9',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/Submission/Helpers.lean': '304879ba8d4e04cb30b75e96c601d465bc30da2c3c35f2b4ee7fcfb20d6bc690',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/WorkspaceTest.lean': '5734366c0f0cc726ee2a11057c6820838c3167f3ec1f6c7d1805f956bbfa51a6',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/config.json': 'd8dcd38f2ef0c3f79f40ca693b108675670d5b6043c415178ad554b75ae4b23a',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/holes.json': '01dc3de48ff9273a2a1ab7b019fa6a8ba544112f28d4388cd7500c4bd1cd154b',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/lakefile.toml': '9ecdd9d3cf79122585c347b062aaa05044cbf69322ba474714f7c038f3f56ff3',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/lean-toolchain': '09baa6d80390a55f82416868aa9c7aa7bb80b3ad821770cea858b5fc6435da37',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/manifests/problems/annulus_theorem_dim_four.toml': '5e8097e0c17876772a81279609268d052ccb6ae43818016cec1ab6893f06f92e',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/manifests/problems/annulus_theorem_high_dim.toml': '14a561100cbc4767eeac21c8f397507379c324de7c509a930c2378ed0c5d073c',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/manifests/problems/regular_value_ae.toml': '0e89d2cd38729563fd727610755c99e36cfcb135e4b7262ae8bc5674a2f6ea1b',
    'lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/manifests/problems/sard_theorem.toml': 'fa530dfada85e1587b7db822c17741ad59c895565b630d75ce5ba9aaa4827b0c',
    'F381 ANNULUS FILES (67)': '6b632bd4cbe86b08544b5c1378d04f2065d4c9623cc39b4879e31ae7fac05425',
    'F381 ANNULUS DECLS (91)': '891c24804609ab62be91796181650ccb0336236783fc647ce45585eea7e7ce3f',
}


def fail(stage, msg):
    print(f"  [{stage}] FAIL: {msg}")
    return False


def read_text(rel):
    with open(os.path.join(ROOT, rel), "r", encoding="utf-8", errors="replace") as fh:
        return fh.read()


def read_bytes(rel):
    with open(os.path.join(ROOT, rel), "rb") as fh:
        return fh.read()


def check_lean_source(rel, text, expected_defs):
    # C6-09 / Sweep Hit 1: lexical hygiene screen on nested-comment- and string-stripped Lean text
    no_comments_and_strings = gc.strip_lean_comments_and_strings(text)
    m = DISALLOWED_LEAN_RE.search(no_comments_and_strings)
    if m:
        return False, f"{rel} contains disallowed token: {m.group(0)}"
    no_comments = gc.strip_lean_comments(text)
    for tok in expected_defs:
        if tok not in no_comments:
            return False, f"{rel} missing expected token (after comment stripping): {tok}"
    return True, "ok"


def _extract_sard_items(txt):
    clean = gc.strip_lean_comments(txt)
    items = {}
    for pat, name in (
        (r"(abbrev E \(n : ℕ\) := EuclideanSpace ℝ \(Fin n\))", "E"),
        (r"(noncomputable def fderivRank \{m n : ℕ\} \(f : E m → E n\) \(x : E m\) : ℕ :=\s*finrank ℝ \(LinearMap\.range \(fderiv ℝ f x\)\.toLinearMap\))", "fderivRank"),
        (r"(def IsCriticalPoint \{m n : ℕ\} \(f : E m → E n\) \(x : E m\) : Prop :=\s*fderivRank f x < m ∧ fderivRank f x < n)", "IsCriticalPoint"),
        (r"(def criticalValues \{m n : ℕ\} \(f : E m → E n\) : Set \(E n\) :=\s*f '' \{x \| IsCriticalPoint f x\})", "criticalValues"),
        (r"(theorem sard \{m n : ℕ\} \(f : E m → E n\) \(_hf : ContDiff ℝ ∞ f\) :\s*volume \(criticalValues f\) = 0)", "sard_sig"),
    ):
        mm = re.search(pat, clean)
        items[name] = " ".join(mm.group(1).split()) if mm else None
    return items


def _check_clean_log_tokens(txt, label, *, expected_rcs=None):
    """Reject contradictory RC/error/panic/sorryAx tokens and enforce singleton integer RCs via gcy_receipts (R1)."""
    if re.search(r"(?:^|\n)\s*[^\n]*\b(?:error(?:\([^)]*\))?:|panic\b|sorryAx\b|Lean\.ofReduceBool\b|Lean\.trustCompiler\b)", txt, re.IGNORECASE):
        return f"{label} contains error/panic/trust-escape diagnostic"
    for key, exp_val in (expected_rcs or {}).items():
        errs = gr.require_singleton_rc(txt, key, exp_val, label=label)
        if errs:
            return "; ".join(errs)
    return None


def _verify_neg_log_legacy_r23(text, *, expected_diagnostics, expected_rc, rc_pattern, label):
    """Legacy pre-v2.3 relaxed negative-control checker used ONLY in R2 kill-test disabled path."""
    diag_hits = re.findall(r":\d+:\d+:\s*error(?:\([^)]*\))?:\s*([^\n]+)", text)
    if len(diag_hits) != len(expected_diagnostics):
        return [f"{label}: legacy diag count mismatch"]
    for exp in expected_diagnostics:
        if not any(exp in d for d in diag_hits):
            return [f"{label}: missing diag {exp!r}"]
    rcs = [int(x) for x in re.findall(rc_pattern, text)]
    if not rcs or set(rcs) != {expected_rc}:
        return [f"{label}: RC mismatch"]
    return []


def check_kernel_logs(logs, sard_bridge_src, manifest, *, disabled_mechanisms=None):
    disabled = set(disabled_mechanisms or ())
    sum_txt = logs["logs/f381_checkers_summary.txt"]

    # Whole-file singleton / exact-count RC checks across f381_checkers_summary.txt (kills EOF flip_rc)
    err_sum_clean = _check_clean_log_tokens(sum_txt, "f381_checkers_summary.txt")
    if err_sum_clean:
        return False, err_sum_clean
    if re.findall(r"(?<![A-Za-z0-9_])EXP_RC\s*[=:]\s*([^\s|,;]+)", sum_txt) != ["0"] * len(EXPECTED_F381_NANODA_TARGETS):
        return False, "f381_checkers_summary.txt global EXP_RC count/value mismatch (expected exact 14 x 0)"
    if re.findall(r"(?<![A-Za-z0-9_])NANODA_RC\s*[=:]\s*([^\s|,;]+)", sum_txt) != ["0"] * len(EXPECTED_F381_NANODA_TARGETS):
        return False, "f381_checkers_summary.txt global NANODA_RC count/value mismatch (expected exact 14 x 0)"
    for g_key, g_exp in (
        ("REACH_RC", 0),
        ("SMOOTH_POINCARE_BFS_SIZE", 132902),
        ("LC_NV_RC", 0),
    ):
        g_errs = gr.require_singleton_rc(sum_txt, g_key, g_exp, label="f381_checkers_summary.txt")
        if g_errs:
            return False, "; ".join(g_errs)
    if "l4l_singleton_rc" not in disabled:
        l4l_errs = gr.require_singleton_rc(sum_txt, "L4L_NV_RC", 0, label="f381_checkers_summary.txt")
        if l4l_errs:
            return False, "; ".join(l4l_errs)

    sum_lines = sum_txt.splitlines()
    if len(sum_lines) != 69:
        return False, f"f381_checkers_summary.txt line count {len(sum_lines)} != 69"
    if sum_lines[0] != "=== 0. SmoothPoincare BFS Reachability Check ===":
        return False, "f381_checkers_summary.txt line 1 header mismatch"
    if sum_lines[1] != "REACH_RC=0" or sum_lines[2] != "SMOOTH_POINCARE_BFS_SIZE=132902":
        return False, "f381_checkers_summary.txt lines 2-3 REACH_RC/BFS_SIZE mismatch"
    if sum_lines[21] != "=== 1. Individual lean4export + nanoda_bin sub-cone checks ===":
        return False, "f381_checkers_summary.txt line 22 section 1 header mismatch"
    if sum_lines[50] != "=== 2. lean4lean --fresh C6NonVacuityF381 ===":
        return False, "f381_checkers_summary.txt line 51 section 2 header mismatch"
    if sum_lines[62] != "=== 3. leanchecker --fresh C6NonVacuityF381 ===":
        return False, "f381_checkers_summary.txt line 63 section 3 header mismatch"
    if sum_lines[68] != "ALL_F381_CHECKERS_DONE":
        return False, "f381_checkers_summary.txt line 69 missing ALL_F381_CHECKERS_DONE"

    # Section 0: C6-02 exact 18 SmoothPoincare BFS reachability entries + exact booleans
    s0_idx = sum_txt.find("=== 0. SmoothPoincare BFS Reachability Check ===")
    s1_idx = sum_txt.find("=== 1. Individual lean4export + nanoda_bin sub-cone checks ===")
    s2_idx = sum_txt.find("=== 2. lean4lean --fresh C6NonVacuityF381 ===")
    s3_idx = sum_txt.find("=== 3. leanchecker --fresh C6NonVacuityF381 ===")
    if min(s0_idx, s1_idx, s2_idx, s3_idx) == -1 or not (s0_idx < s1_idx < s2_idx < s3_idx):
        return False, "f381_checkers_summary.txt missing expected section ordering (0..3)"

    bfs_hits = []
    for ln in sum_lines[3:21]:
        m_bfs = re.fullmatch(r"IN_SP_CONE ([A-Za-z0-9_.]+) = (true|false)", ln)
        if not m_bfs:
            return False, f"f381_checkers_summary.txt malformed BFS line: {ln!r}"
        bfs_hits.append((m_bfs.group(1), m_bfs.group(2)))
    bfs_decls = [d for d, _ in bfs_hits]
    bfs_errs = gc.check_receipt_set(bfs_decls, list(EXPECTED_BFS_REACH.keys()), label="SmoothPoincare.BFS")
    if bfs_errs:
        return False, "; ".join(bfs_errs)
    for decl, bstr in bfs_hits:
        bval = (bstr == "true")
        if bval != EXPECTED_BFS_REACH[decl]:
            return False, f"SmoothPoincare BFS mismatch for {decl}: got {bval}, expected {EXPECTED_BFS_REACH[decl]}"

    # Section 1: C6-01 parse per-target nanoda blocks line-by-line with full $ anchor
    blocks = []
    for idx in range(22, 50, 2):
        hdr_ln = sum_lines[idx]
        res_ln = sum_lines[idx + 1]
        m_hdr = re.fullmatch(r"--- \[([a-zA-Z0-9_]+)\] ([A-Za-z0-9_.]+) ---", hdr_ln)
        m_res = re.fullmatch(r"\s*EXP_RC=(\d+) bytes=(\d+) \| NANODA_RC=(\d+) \| Checked (\d+) declarations with no errors\s*", res_ln)
        if not m_hdr or not m_res:
            return False, f"f381_checkers_summary.txt malformed section 1 block at lines {idx+1}-{idx+2}: {hdr_ln!r} / {res_ln!r}"
        blocks.append((m_hdr.group(1), m_hdr.group(2), m_res.group(1), m_res.group(2), m_res.group(3), m_res.group(4)))
    seen_keys = [b[0] for b in blocks]
    key_errs = gc.check_receipt_set(seen_keys, list(EXPECTED_F381_NANODA_TARGETS.keys()), label="f381.nanoda.targets")
    if key_errs:
        return False, "; ".join(key_errs)
    for key, decl, exp_rc, nbytes, nan_rc, decl_cnt in blocks:
        exp_decl, exp_cnt = EXPECTED_F381_NANODA_TARGETS[key]
        if decl != exp_decl:
            return False, f"f381_checkers_summary.txt [{key}] decl mismatch: {decl!r} != {exp_decl!r}"
        if exp_rc != "0" or nan_rc != "0" or int(nbytes) <= 0:
            return False, f"f381_checkers_summary.txt [{key}] bad RC/bytes: EXP_RC={exp_rc}, NANODA_RC={nan_rc}, bytes={nbytes}"
        if int(decl_cnt) != exp_cnt:
            return False, f"f381_checkers_summary.txt [{key}] decl count {decl_cnt} != {exp_cnt}"

    # C6-R12-01 + C6-R12-02: test_nanoda.log genuine WSL2 run -> singleton NANODA_RC=0 + exact identifier set & conclusion
    tn_txt = logs["logs/test_nanoda.log"]
    tn_expected_rcs = {} if "nanoda_singleton_rc" in disabled else {"NANODA_RC": 0}
    err_tn = _check_clean_log_tokens(tn_txt, "test_nanoda.log", expected_rcs=tn_expected_rcs)
    if err_tn:
        return False, err_tn
    _, tn_id_errs = gr.extract_exact_identifiers(
        tn_txt,
        required_exact=[
            "OAI.GeometricTopology.InvarianceOfDomain.open_eqdim",
            "propext",
            "Quot.sound",
            "Classical.choice",
        ],
        reject_duplicates=True,
        label="logs/test_nanoda.log",
    )
    if tn_id_errs:
        return False, "; ".join(tn_id_errs)
    if "Eq (Module.finrank Real X) (Module.finrank Real J) → (forall {W : Set X} {f : X → J}, ContinuousOn f W → Set.InjOn f W → IsOpen W → IsOpen (Set.image f W))" not in " ".join(tn_txt.split()):
        return False, "test_nanoda.log open_eqdim statement signature drift"
    if "axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)" not in " ".join(tn_txt.split()):
        return False, "test_nanoda.log Quot.sound statement signature drift"
    if re.findall(r"Checked (\d+) declarations with no errors", tn_txt) != ["26120"]:
        return False, "test_nanoda.log missing exact singleton Checked 26120 declarations"

    # Section 2: lean4lean --fresh C6NonVacuityF381 exact 15-line log + summary timing parity (kills truncate_log!)
    sec2 = sum_txt[s2_idx:s3_idx]
    l4l_txt = logs["logs/lean4lean_f381_nv.log"]
    err2_l4l = _check_clean_log_tokens(l4l_txt, "lean4lean_f381_nv.log")
    if err2_l4l:
        return False, err2_l4l
    if "l4l_singleton_rc" in disabled:
        if "L4L_NV_RC=0" not in sum_lines[51]:
            return False, "f381_checkers_summary.txt line 52 missing L4L_NV_RC=0"
    elif sum_lines[51] != "L4L_NV_RC=0":
        return False, "f381_checkers_summary.txt line 52 L4L_NV_RC != 0"
    for p_ln in sum_lines[52:57]:
        if not re.fullmatch(r"C6NonVacuityF381:(?:thmDecl|defnDecl)\s+[A-Za-z0-9_.']+:\s+lean4lean took \d+", p_ln):
            return False, f"f381_checkers_summary.txt malformed sec2 trace line: {p_ln!r}"
    if sum_lines[57] != "checked 499115 declarations" or sum_lines[58] != "":
        return False, "f381_checkers_summary.txt sec2 declaration summary mismatch"
    l4l_lines = l4l_txt.splitlines()
    if len(l4l_lines) != 15:
        return False, f"lean4lean_f381_nv.log line count {len(l4l_lines)} != 15"
    for p_ln in l4l_lines[:10]:
        if not re.fullmatch(r"C6NonVacuityF381:(?:thmDecl|defnDecl)\s+[A-Za-z0-9_.']+:\s+lean4lean took \d+", p_ln):
            return False, f"lean4lean_f381_nv.log malformed trace line: {p_ln!r}"
    if l4l_lines[10] != "checked 499115 declarations" or l4l_lines[11] != "":
        return False, "lean4lean_f381_nv.log declaration summary mismatch"
    for idx_t, pref in ((12, "real\t"), (13, "user\t"), (14, "sys\t")):
        if not re.fullmatch(rf"{pref}\d+m[\d.]+s", l4l_lines[idx_t]):
            return False, f"lean4lean_f381_nv.log malformed timing line: {l4l_lines[idx_t]!r}"
    if l4l_lines[12:15] != sum_lines[59:62]:
        return False, f"lean4lean_f381_nv.log timing footer {l4l_lines[12:15]} != summary {sum_lines[59:62]}"

    # Section 3 + C6-05: leanchecker_f381_nv.log strict validation (reject 'checked' or truncated placeholders)
    sec3 = sum_txt[s3_idx:]
    err3 = _check_clean_log_tokens(sec3, "f381_checkers_summary.txt[section 3]", expected_rcs={"LC_NV_RC": 0})
    if err3:
        return False, err3
    if sum_lines[63] != "LC_NV_RC=0" or sum_lines[64] != "":
        return False, "f381_checkers_summary.txt sec3 LC_NV_RC layout mismatch"
    lc_txt = logs["logs/leanchecker_f381_nv.log"]
    lc_stripped = lc_txt.strip()
    if not lc_stripped or lc_stripped.lower() in ("checked", "ok", "passed"):
        return False, f"leanchecker_f381_nv.log rejected placeholder/empty log ({lc_stripped!r})"
    if re.search(r"\b(?:error|panic|sorryAx|failed)\b", lc_txt, re.IGNORECASE):
        return False, "leanchecker_f381_nv.log contains error/panic/sorryAx"
    exit_codes = re.findall(r"(?:Exit status:|EXIT=|RC=)\s*(-?\d+)", lc_txt)
    if any(c != "0" for c in exit_codes):
        return False, f"leanchecker_f381_nv.log non-zero exit status: {exit_codes}"
    has_explicit_exit0 = (exit_codes == ["0"])
    m_time = re.fullmatch(
        r"\s*real\t(\d+m[\d.]+s)\nuser\t(\d+m[\d.]+s)\nsys\t(\d+m[\d.]+s)\s*",
        lc_txt,
    )
    if not has_explicit_exit0:
        if not m_time:
            return False, "leanchecker_f381_nv.log lacks uniquely parsed Exit status: 0 or exact timing block"
        lc_tlines = [f"real\t{m_time.group(1)}", f"user\t{m_time.group(2)}", f"sys\t{m_time.group(3)}"]
        if lc_tlines != sum_lines[65:68]:
            return False, f"leanchecker_f381_nv.log timing {lc_tlines} does not match summary lines 66-68"

    # C6-03 + R1: witness_axioms.log exact 8 distinct declarations & standard axioms
    ax_txt = logs["logs/witness_axioms.log"]
    err_ax = _check_clean_log_tokens(ax_txt, "witness_axioms.log", expected_rcs={"AX_RC": 0})
    if err_ax:
        return False, err_ax
    _, ax_id_errs = gr.extract_exact_identifiers(
        ax_txt,
        decl_re=gr.PRINT_AXIOMS_RE,
        required_exact=EXPECTED_WITNESS_DECLS,
        reject_duplicates=True,
        label="logs/witness_axioms.log",
    )
    if ax_id_errs:
        return False, "; ".join(ax_id_errs)
    w_errs = gc.verify_lean_log(
        ax_txt,
        expected_decls=EXPECTED_WITNESS_DECLS,
        allowed_axioms=("propext", "Classical.choice", "Quot.sound"),
        label="witness_axioms.log",
    )
    if w_errs:
        return False, "; ".join(w_errs)

    # C6-R12-03: Neg control F381 (exact diagnostic-set + singleton RC=1 check in gcy_claims v2.4 + exact application)
    neg_txt = logs["logs/neg_control_f381.log"]
    if "dup_neg_control_rc" in disabled:
        neg_f381_errs = _verify_neg_log_legacy_r23(
            neg_txt,
            expected_diagnostics=["Application type mismatch"],
            expected_rc=1,
            rc_pattern=r"\bNEG_CONTROL_RC=(-?\d+)",
            label="neg_control_f381.log",
        )
    else:
        neg_f381_errs = gc.verify_negative_control_log(
            neg_txt,
            expected_diagnostics=["Application type mismatch"],
            expected_rc=1,
            rc_pattern=r"\bNEG_CONTROL_RC=(-?\d+)",
            label="neg_control_f381.log",
        )
    if neg_f381_errs:
        return False, "; ".join(neg_f381_errs)
    if "@OAI.GeometricTopology.InvarianceOfDomain.open_eqdim ℝ (ℝ × ℝ)" not in neg_txt:
        return False, "neg_control_f381.log missing expected @OAI.GeometricTopology.InvarianceOfDomain.open_eqdim target"
    if not re.search(r"(?<![A-Za-z0-9_.])Module\.finrank ℝ ℝ = (?<![A-Za-z0-9_.])Module\.finrank ℝ \(ℝ × ℝ\)", neg_txt):
        return False, "neg_control_f381.log missing exact Module.finrank mismatch target"

    # Sard bridge logs (C6SardBridge.lean: sard + sard_codomain) - strict 21-line layout + exact singletons
    sb_chk = logs["logs/sard_bridge_checkers.log"]
    err_sbc = _check_clean_log_tokens(
        sb_chk,
        "sard_bridge_checkers.log",
        expected_rcs={"COMP_RC": 0, "LC_SARD_RC": 0, "L4L_SARD_RC": 0, "EXP_SARD_RC": 0, "NANODA_SARD_RC": 0},
    )
    if err_sbc:
        return False, err_sbc
    sbc_lines = sb_chk.splitlines()
    if len(sbc_lines) != 21:
        return False, f"sard_bridge_checkers.log line count {len(sbc_lines)} != 21"
    if (
        sbc_lines[0] != "=== 1. Compile C6SardBridge.lean ==="
        or sbc_lines[1] != "COMP_RC=0"
        or sbc_lines[2] != "=== 4. leanchecker --fresh ==="
        or sbc_lines[7] != "LC_SARD_RC=0"
        or sbc_lines[8] != "=== 5. lean4lean --fresh ==="
        or sbc_lines[13] != f"checked {SARD_L4L_DECLS} declarations"
        or sbc_lines[18] != "L4L_SARD_RC=0"
        or sbc_lines[19] != "EXP_SARD_RC=0"
        or sbc_lines[20] != "NANODA_SARD_RC=0"
    ):
        return False, "sard_bridge_checkers.log structural line/header/RC mismatch"
    for p_ln in sbc_lines[9:13]:
        if not re.fullmatch(r"C6SardBridge:(?:thmDecl|defnDecl)\s+[A-Za-z0-9_.']+:\s+lean4lean took \d+", p_ln):
            return False, f"sard_bridge_checkers.log malformed trace line: {p_ln!r}"

    # C6-R12-02: exact identifier-set extraction (no substring prefix collision)
    sb_nan = logs["logs/sard_bridge_nanoda.log"]
    err_sbn = _check_clean_log_tokens(
        sb_nan,
        "sard_bridge_nanoda.log",
        expected_rcs={"EXP_SARD_RC": 0, "NANODA_SARD_RC": 0},
    )
    if err_sbn:
        return False, err_sbn
    if "sard_exact_id_set" in disabled:
        for req in (
            "theorem LeanEval.Geometry.SardTheoremProblem.sard",
            "theorem LeanEval.Geometry.SardTheoremProblem.sard_codomain",
        ):
            if req not in sb_nan:
                return False, f"sard_bridge_nanoda.log missing: {req}"
    else:
        _, sbn_id_errs = gr.extract_exact_identifiers(
            sb_nan,
            required_exact=[
                "LeanEval.Geometry.SardTheoremProblem.sard",
                "LeanEval.Geometry.SardTheoremProblem.sard_codomain",
                "propext",
                "Quot.sound",
                "Classical.choice",
            ],
            reject_duplicates=True,
            label="logs/sard_bridge_nanoda.log",
        )
        if sbn_id_errs:
            return False, "; ".join(sbn_id_errs)
        sbn_norm = " ".join(sb_nan.split())
        for req_clause in (
            "theorem LeanEval.Geometry.SardTheoremProblem.sard : forall {m n : Nat} (f : LeanEval.Geometry.SardTheoremProblem.E m → LeanEval.Geometry.SardTheoremProblem.E n), ContDiff Real (WithTop.some Top.top) f → Eq (DFunLike.coe MeasureTheory.MeasureSpace.volume (LeanEval.Geometry.SardTheoremProblem.criticalValues f)) (OfNat.ofNat 0) := _",
            "theorem LeanEval.Geometry.SardTheoremProblem.sard_codomain : forall {m n : Nat} (f : LeanEval.Geometry.SardTheoremProblem.E m → LeanEval.Geometry.SardTheoremProblem.E n), ContDiff Real (WithTop.some Top.top) f → Eq (DFunLike.coe MeasureTheory.MeasureSpace.volume (Set.image f (Set.ofPred (fun (x : LeanEval.Geometry.SardTheoremProblem.E m) => LT.lt (LeanEval.Geometry.SardTheoremProblem.fderivRank f x) n)))) (OfNat.ofNat 0) := _",
            "axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)",
        ):
            if req_clause not in sbn_norm:
                return False, f"sard_bridge_nanoda.log missing exact statement clause: {req_clause!r}"
    if re.findall(r"Checked (\d+) declarations with no errors", sb_nan) != [SARD_NANODA_DECLS]:
        return False, f"sard_bridge_nanoda.log missing exact {SARD_NANODA_DECLS} declarations"

    sb_ax = logs["logs/sard_bridge_axioms.log"]
    err_sbax = _check_clean_log_tokens(sb_ax, "sard_bridge_axioms.log", expected_rcs={"AX_RC": 0})
    if err_sbax:
        return False, err_sbax
    _, sbax_id_errs = gr.extract_exact_identifiers(
        sb_ax,
        decl_re=gr.PRINT_AXIOMS_RE,
        required_exact=[
            "LeanEval.Geometry.SardTheoremProblem.sard",
            "LeanEval.Geometry.SardTheoremProblem.sard_codomain",
        ],
        reject_duplicates=True,
        label="logs/sard_bridge_axioms.log",
    )
    if sbax_id_errs:
        return False, "; ".join(sbax_id_errs)
    sb_ax_errs = gc.verify_lean_log(
        sb_ax,
        expected_decls=[
            "LeanEval.Geometry.SardTheoremProblem.sard",
            "LeanEval.Geometry.SardTheoremProblem.sard_codomain",
        ],
        allowed_axioms=("propext", "Classical.choice", "Quot.sound"),
        label="sard_bridge_axioms.log",
    )
    if sb_ax_errs:
        return False, "; ".join(sb_ax_errs)

    sb_neg = logs["logs/neg_sard_bridge.log"]
    neg_sb_errs = gc.verify_negative_control_log(
        sb_neg,
        expected_diagnostics=["Invalid field `contDiffAt`"],
        expected_rc=1,
        rc_pattern=r"\bNEG_SARD_RC=(-?\d+)",
        label="neg_sard_bridge.log",
    )
    if neg_sb_errs:
        return False, "; ".join(neg_sb_errs)
    if "The environment does not contain `Continuous.contDiffAt`" not in sb_neg:
        return False, "neg_sard_bridge.log missing exact Continuous.contDiffAt rejection target"

    # C6-04 + R1: mathlib_invariance_grep.txt exact 40-hex commit, 34 lines, 25 pinned (file, line) hits, & singleton grep_exit=1 (2 queries)
    mg_txt = logs["logs/mathlib_invariance_grep.txt"]
    mg_commits = set(re.findall(r"\b([0-9a-f]{40})\b", mg_txt))
    if "d13f23b723b8a846827a245b89c10fc7d3f11612" not in mg_commits:
        return False, "mathlib_invariance_grep.txt missing exact pinned 40-hex mathlib4 commit"
    if 'grep -rnE "open_eqdim|InvarianceOfDomain|isOpen_of_continuous_injOn" $MATHLIB/Mathlib $MATHLIB/Wanted\n(grep_exit=1)' not in mg_txt:
        return False, "mathlib_invariance_grep.txt missing narrow query 1 (grep_exit=1)"
    if "# Check Mathlib Analysis/Topology/Geometry/Manifold for isOpenMap + injective/Finrank:\n(grep_exit=1)" not in mg_txt:
        return False, "mathlib_invariance_grep.txt missing narrow query 2 (grep_exit=1)"
    if re.findall(r"(?<![A-Za-z0-9_])grep_exit\s*[=:]\s*([^\s|,;)]+)", mg_txt) != ["1", "1"]:
        return False, "mathlib_invariance_grep.txt unexpected or contradictory grep_exit occurrences"
    mg_lines = mg_txt.splitlines()
    if len(mg_lines) != 34:
        return False, f"mathlib_invariance_grep.txt line count {len(mg_lines)} != 34"
    got_mg_hits = []
    for ln in mg_lines[3:28]:
        m_hit = re.fullmatch(r"<WORKDIR>/\.lake/packages/mathlib/(Mathlib/[^:]+):(\d+):.+", ln)
        if not m_hit:
            return False, f"mathlib_invariance_grep.txt malformed hit line: {ln!r}"
        got_mg_hits.append((m_hit.group(1), int(m_hit.group(2))))
    if got_mg_hits != EXPECTED_MG_GREP_HITS:
        return False, f"mathlib_invariance_grep.txt grep hit (file, line) mismatch"

    # C6-06 + R1: sard_and_annulus_exact.txt strict TOML/JSON parsing + normalized Sard fingerprints + exact 67 files / 91 decls
    sa_txt = logs["logs/sard_and_annulus_exact.txt"]
    for req in ('id = "sard_theorem"', 'effective_date = "2026-08-20"', "=== F381 ANNULUS FILES (67) ===", "=== F381 ANNULUS DECLS (91) ==="):
        if req not in sa_txt:
            return False, f"sard_and_annulus_exact.txt missing: {req}"
    sa_sections = re.split(r"^=== ([^\n]+) ===\n", sa_txt, flags=re.M)
    sa_map = {sa_sections[i]: sa_sections[i + 1] for i in range(1, len(sa_sections), 2)}
    expected_toml_meta = {
        "lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/manifests/problems/annulus_theorem_dim_four.toml": (
            "annulus_theorem_dim_four", "active", "LeanEval.Topology.AnnulusTheoremDimFour",
            "F. Quinn, *Ends of maps III: dimensions 4 and 5*, J. Differential Geom. 17 (1982), building on M. H. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. 17 (1982).",
        ),
        "lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/manifests/problems/annulus_theorem_high_dim.toml": (
            "annulus_theorem_high_dim", "active", "LeanEval.Topology.AnnulusTheoremHighDim",
            "R. C. Kirby, *Stable homeomorphisms and the annulus conjecture*, Ann. of Math. 89 (1969).",
        ),
        "lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/manifests/problems/regular_value_ae.toml": (
            "regular_value_ae", "archived", "LeanEval.Geometry.RegularValue",
            "A. Sard, *The measure of the critical values of differentiable maps*, Bull. AMS 48 (1942); A. P. Morse (1939). Knill, *Some fundamental theorems in mathematics*, §125.",
        ),
        "lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/manifests/problems/sard_theorem.toml": (
            "sard_theorem", "archived", "LeanEval.Geometry.SardTheorem",
            "A.P. Morse, 'The behavior of a function on its critical set', Ann. of Math. (2) 40 (1939) 62–70; A. Sard, 'The measure of the critical values of differentiable maps', Bull. Amer. Math. Soc. 48 (1942) 883–890. §125 in O. Knill, *Some Fundamental Theorems in Mathematics* (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).",
        ),
    }
    for sec_name, (exp_id, exp_st, exp_mod, exp_src) in expected_toml_meta.items():
        if sec_name not in sa_map:
            return False, f"sard_and_annulus_exact.txt missing TOML section: {sec_name}"
        try:
            tobj = tomllib.loads(sa_map[sec_name])
        except Exception as exc:
            return False, f"sard_and_annulus_exact.txt strict TOML parse failed for {sec_name}: {exc}"
        if (tobj.get("id"), tobj.get("status"), tobj.get("module"), tobj.get("source")) != (exp_id, exp_st, exp_mod, exp_src):
            return False, f"sard_and_annulus_exact.txt TOML field mismatch in {sec_name}"
        hist = tobj.get("status_history")
        if hist != [{"status": exp_st, "effective_date": "2026-08-20", "reason": "policy"}]:
            return False, f"sard_and_annulus_exact.txt TOML status_history mismatch in {sec_name}: {hist!r}"
        hsec = sec_name.replace("manifests/problems/", "generated/").replace(".toml", "/holes.json")
        if hsec not in sa_map:
            return False, f"sard_and_annulus_exact.txt missing holes.json section: {hsec}"
        try:
            hobj = gr.loads_strict_json(sa_map[hsec], label=hsec)
        except Exception as exc:
            return False, f"sard_and_annulus_exact.txt strict JSON parse failed for {hsec}: {exc}"
        exp_hole_names = {
            "annulus_theorem_dim_four": "LeanEval.Topology.annulus_theorem_dim_four",
            "annulus_theorem_high_dim": "LeanEval.Topology.annulus_theorem_high_dim",
            "regular_value_ae": "LeanEval.Geometry.RegularValue.regular_value_ae",
            "sard_theorem": "LeanEval.Geometry.SardTheoremProblem.sard",
        }
        hole_names = [h.get("name") for h in hobj.get("holes", [])]
        if hobj.get("id") != exp_id or hobj.get("module") != exp_mod or hole_names != [exp_hole_names[exp_id]]:
            return False, f"sard_and_annulus_exact.txt holes.json mismatch in {hsec}"
        csec = sec_name.replace("manifests/problems/", "generated/").replace(".toml", "/config.json")
        lsec = sec_name.replace("manifests/problems/", "generated/").replace(".toml", "/lakefile.toml")
        tsec = sec_name.replace("manifests/problems/", "generated/").replace(".toml", "/lean-toolchain")
        if csec not in sa_map or lsec not in sa_map or tsec not in sa_map:
            return False, f"sard_and_annulus_exact.txt missing config/lakefile/toolchain for {exp_id}"
        try:
            cobj = gr.loads_strict_json(sa_map[csec], label=csec)
            lobj = tomllib.loads(sa_map[lsec])
        except Exception as exc:
            return False, f"sard_and_annulus_exact.txt strict config/lakefile parse failed for {exp_id}: {exc}"
        exp_tname = ["sard"] if exp_id == "sard_theorem" else [exp_id]
        if (
            cobj.get("challenge_module") != "Challenge"
            or cobj.get("solution_module") != "Solution"
            or cobj.get("theorem_names") != exp_tname
            or cobj.get("permitted_axioms") != ["propext", "Quot.sound", "Classical.choice"]
            or cobj.get("enable_nanoda") is not False
        ):
            return False, f"sard_and_annulus_exact.txt config.json mismatch in {csec}"
        if (
            lobj.get("name") != exp_id
            or lobj.get("testDriver") != "workspace_test"
            or lobj.get("defaultTargets") != ["Challenge", "Solution", "Submission"]
            or lobj.get("allowNonModules") is not True
            or lobj.get("leanOptions") != {"autoImplicit": False}
            or [lib.get("name") for lib in lobj.get("lean_lib", [])] != ["ChallengeDeps", "Challenge", "Solution", "Submission"]
            or lobj.get("lean_exe") != [{"name": "workspace_test", "root": "WorkspaceTest"}]
            or [(r.get("name"), r.get("git"), r.get("rev")) for r in lobj.get("require", [])]
            != [
                ("lean-pool", "https://github.com/Vilin97/lean-pool.git", "e9d53e9cbcff8dfd0cc816ba94db7a26b082929f"),
                ("cfsg", "https://github.com/AxiomMath/CFSG.git", "5437cdc31389dd9aeaa5c2a9465a4e164f8dea33"),
                ("Stacks", "https://github.com/AxiomMath/Stacks.git", "c496df0d9beea9deaeabcea8492605f9a0a2313b"),
                ("mathlib", "https://github.com/leanprover-community/mathlib4.git", "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"),
            ]
        ):
            return False, f"sard_and_annulus_exact.txt lakefile.toml mismatch in {lsec}"
        if sa_map[tsec].strip() != "leanprover/lean4:v4.37.0-rc1":
            return False, f"sard_and_annulus_exact.txt lean-toolchain mismatch in {tsec}"
    rv_sol = sa_map.get("lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/regular_value_ae/Solution.lean", "")
    if re.findall(r"(?<![A-Za-z0-9_.])Submission\.regular_value_ae(?![A-Za-z0-9_])", rv_sol) != ["Submission.regular_value_ae"]:
        return False, "sard_and_annulus_exact.txt missing exact Submission.regular_value_ae in regular_value_ae/Solution.lean"
    st_chal = sa_map.get("lean-eval-063acb7e9c63ae1c1a6b40fcecd58c5406796994/generated/sard_theorem/Challenge.lean", "")
    if "open LeanEval.Geometry.SardTheoremProblem" not in st_chal:
        return False, "sard_and_annulus_exact.txt sard_theorem/Challenge.lean missing LeanEval.Geometry.SardTheoremProblem"
    ann_files = [ln for ln in sa_map.get("F381 ANNULUS FILES (67)", "").splitlines() if ln.strip()]
    ann_decls = [ln for ln in sa_map.get("F381 ANNULUS DECLS (91)", "").splitlines() if ln.strip()]
    if len(ann_files) != 40 or len(set(ann_files)) != 40 or not all(ln.endswith(".lean") for ln in ann_files):
        return False, f"sard_and_annulus_exact.txt F381 ANNULUS FILES excerpt count/format mismatch ({len(ann_files)})"
    if len(ann_decls) != 40 or not all(re.match(r"^[^:]+\.lean:\d+:", ln) for ln in ann_decls):
        return False, f"sard_and_annulus_exact.txt F381 ANNULUS DECLS excerpt count/format mismatch ({len(ann_decls)})"
    m_deps = re.search(r"=== lean-eval-[^=]+/generated/sard_theorem/ChallengeDeps\.lean ===\n(.*?)\n=== lean-eval-", sa_txt, re.S)
    m_chal = re.search(r"=== lean-eval-[^=]+/generated/sard_theorem/Challenge\.lean ===\n(.*?)\n=== lean-eval-", sa_txt, re.S)
    if not m_deps or not m_chal:
        return False, "sard_and_annulus_exact.txt missing ChallengeDeps.lean / Challenge.lean excerpts"
    ref_items = _extract_sard_items(m_deps.group(1) + "\n" + m_chal.group(1))
    br_items = _extract_sard_items(sard_bridge_src)
    for k, exp_sha in EXPECTED_SARD_FINGERPRINTS.items():
        if not ref_items.get(k) or not br_items.get(k):
            return False, f"C6-06 missing Sard item {k!r} in excerpt or C6SardBridge.lean"
        if ref_items[k] != br_items[k]:
            return False, f"C6-06 Sard benchmark drift for {k!r}: C6SardBridge.lean != lean-eval excerpt"
        got_sha = hashlib.sha256(br_items[k].encode("utf-8")).hexdigest()
        if got_sha != exp_sha:
            return False, f"C6-06 Sard fingerprint mismatch for {k!r}: {got_sha} != {exp_sha}"

    # 2307Z Fix 1: Check verbatim SHA-256 of every section body in logs/sard_and_annulus_exact.txt
    if "sard_annulus_section_sha256" not in disabled:
        if set(sa_map.keys()) != set(EXPECTED_SARD_ANNULUS_SECTION_SHA256.keys()):
            return False, f"sard_and_annulus_exact.txt section key mismatch ({len(sa_map)} vs {len(EXPECTED_SARD_ANNULUS_SECTION_SHA256)})"
        for sec_k, exp_sec_sha in EXPECTED_SARD_ANNULUS_SECTION_SHA256.items():
            got_sec_sha = hashlib.sha256(sa_map[sec_k].encode("utf-8")).hexdigest()
            if got_sec_sha != exp_sec_sha:
                return False, f"sard_and_annulus_exact.txt section SHA-256 mismatch for {sec_k}: {got_sec_sha} != {exp_sec_sha}"

    # B13-R10.5: Explicit field-by-field semantic parity between parsed logs and claims.json manifest
    claims_by_id = {c["id"]: c for c in manifest.get("claims", [])}
    bfs_bounds = {b["id"]: str(b["endpoint"]) for b in claims_by_id["C6-F381-BFS-CENSUS"].get("bounds", [])}
    sard_bounds = {b["id"]: str(b["endpoint"]) for b in claims_by_id["C6-SARD-BRIDGE"].get("bounds", [])}
    if bfs_bounds.get("f381_bfs_size") != "132902" or bfs_bounds.get("f381_l4l_decls") != "499115":
        return False, f"B13-R10.5 manifest/log parity mismatch on C6-F381-BFS-CENSUS: {bfs_bounds}"
    if sard_bounds.get("sard_nanoda_decls") != SARD_NANODA_DECLS or sard_bounds.get("sard_l4l_decls") != SARD_L4L_DECLS:
        return False, f"B13-R10.5 manifest/log parity mismatch on C6-SARD-BRIDGE: {sard_bounds}"

    return True, (
        "3 kernel checkers + 14/14 distinct F381 nanoda targets + open_eqdim (26,120) + "
        f"17/18 BFS reachability + 8/8 distinct witnesses + C6SardBridge (sard & sard_codomain, {SARD_NANODA_DECLS} nanoda / {SARD_L4L_DECLS} lean4lean) + "
        "exact Sard benchmark fingerprints + 50/50 sard_and_annulus section SHA-256 + 2 negative controls exit 1"
    )


def _check_b13_r7_closed_schemas(manifest, refs):
    def _req_keys(obj, expected, label):
        if not isinstance(obj, dict) or set(obj.keys()) != expected:
            return f"{label} schema keys mismatch: got {sorted(obj.keys()) if isinstance(obj, dict) else type(obj).__name__}"
        return ""

    checks = [
        _req_keys(
            manifest,
            {
                "schema_version", "bundle_id", "version", "release_state",
                "publication_authorized", "external_specialist_review",
                "verification_scope", "toolchain", "required_files",
                "generated_blocks", "doc_coverage", "non_claim_allowlist",
                "allowed_free_prose", "receipts", "lean", "claims",
                "approved_text_digests",
            },
            "claims.json",
        ),
        _req_keys(manifest.get("verification_scope"), {"lean_invoked", "historical_execution", "current_offline_verifier"}, "claims.verification_scope"),
        _req_keys(manifest.get("verification_scope", {}).get("historical_execution"), {"lean_invoked", "kernel_replayed", "full_kernel_replayed", "executed_utc", "tools"}, "claims.verification_scope.historical_execution"),
        _req_keys(manifest.get("verification_scope", {}).get("current_offline_verifier"), {"lean_invoked", "kernel_replayed", "full_kernel_replayed", "offline_only", "endpoint_snapshot"}, "claims.verification_scope.current_offline_verifier"),
        _req_keys(manifest.get("toolchain"), {"python_version", "lean_toolchain", "mathlib_rev", "gcy_claims_sha256", "gcy_receipts_sha256"}, "claims.toolchain"),
        _req_keys(manifest.get("doc_coverage"), {"strict_allowlist", "v2_1", "v2_2", "docs"}, "claims.doc_coverage"),
        _req_keys(manifest.get("lean"), {"source_declarations"}, "claims.lean"),
        _req_keys(
            manifest.get("receipts"),
            {"f381_nanoda_targets", "smooth_poincare_bfs_targets", "f381_witness_axioms", "sard_bridge_axioms", "refs_manifest_sources", "refs_manifest_local_files"},
            "claims.receipts",
        ),
        _req_keys(
            manifest.get("approved_text_digests"),
            {
                "CITATION.cff", "FINDINGS-CLOSURE.md", "INVENTORY.md", "README.md", "REVIEW-ALLOWLIST.md",
                "arxiv/c6-cone-inventory-public.tex", "f381-openai-poincare/CONE-INVENTORY.md",
                "isp-anthropic/CONE-INVENTORY.md", "omega94-openai/CONE-INVENTORY.md", "vpvnp-anthropic/CONE-INVENTORY.md",
            },
            "claims.approved_text_digests",
        ),
        _req_keys(refs, {"generated_utc", "local_ref_files_bundled", "note", "sources", "local_ref_files"}, "REFS-MANIFEST.json"),
    ]
    for err in checks:
        if err:
            return err
    for idx, gb in enumerate(manifest["generated_blocks"]):
        err = _req_keys(gb, {"id", "file", "format"}, f"claims.generated_blocks[{idx}]")
        if err:
            return err
    for idx, d in enumerate(manifest["doc_coverage"]["docs"]):
        err = _req_keys(d, {"file", "mode"}, f"claims.doc_coverage.docs[{idx}]")
        if err:
            return err
    for idx, nc in enumerate(manifest["non_claim_allowlist"]):
        err = _req_keys(nc, {"file", "match", "reason", "occurrences"}, f"claims.non_claim_allowlist[{idx}]")
        if err:
            return err
    for rname, robj in manifest["receipts"].items():
        err = _req_keys(robj, {"expected_ids"}, f"claims.receipts[{rname}]")
        if err:
            return err
    for cl in manifest["claims"]:
        cid = cl.get("id")
        exp_cl_keys = {"id", "statement", "status", "forbidden_statuses", "conditional", "locations", "evidence"}
        if cid in {"C6-ENUM-TOTALS", "C6-F381-STEP3", "C6-F381-BFS-CENSUS", "C6-SARD-BRIDGE"}:
            exp_cl_keys.add("bounds")
        if cid == "C6-OPEN-BOUNDARIES":
            exp_cl_keys.add("open_boundary")
        err = _req_keys(cl, exp_cl_keys, f"claims[{cid}]")
        if err:
            return err
        for loc in cl["locations"]:
            err = _req_keys(loc, {"file", "pattern"}, f"claims[{cid}].loc")
            if err:
                return err
        for b in cl.get("bounds", []):
            exp_b_keys = {"id", "direction", "endpoint", "locations"}
            if b.get("id") in {"lean_eval_problems", "proof_wanted_count"}:
                exp_b_keys.update({"data_file", "data_path"})
            err = _req_keys(b, exp_b_keys, f"claims[{cid}].bound[{b.get('id')}]")
            if err:
                return err
            for loc in b["locations"]:
                err = _req_keys(loc, {"file", "pattern"}, f"claims[{cid}].bound.loc")
                if err:
                    return err
    refs_src_keys = [
        {"name", "repo", "commit", "archive_url", "archive_bytes", "archive_sha256", "fetched_utc", "proof_wanted_count", "docs_hashes", "baseline_v4_33_1"},
        {"name", "repo", "web_index", "commit", "archive_sha256", "fetched_utc", "problem_count"},
        {"name", "repo", "commit", "archive_sha256"},
        {"name", "web_1000", "yaml_100", "yaml_1000", "web_eval"},
    ]
    if len(refs["sources"]) != 4:
        return f"REFS-MANIFEST sources count {len(refs['sources'])} != 4"
    for idx, (src, expk) in enumerate(zip(refs["sources"], refs_src_keys)):
        err = _req_keys(src, expk, f"REFS-MANIFEST.sources[{idx}]")
        if err:
            return err
    for idx, lf in enumerate(refs["local_ref_files"]):
        err = _req_keys(lf, {"file", "path", "sha256", "bytes"}, f"REFS-MANIFEST.local_ref_files[{idx}]")
        if err:
            return err
    return ""


def _check_b13_r7_nonneg_ints(manifest, refs):
    def _chk_int(v, label):
        if not (type(v) is int and v >= 0):
            return f"{label} must be non-negative int, got {v!r}"
        return ""

    for idx, nc in enumerate(manifest["non_claim_allowlist"]):
        err = _chk_int(nc["occurrences"], f"non_claim_allowlist[{idx}].occurrences")
        if err:
            return err
    for cl in manifest["claims"]:
        for dchk in cl["evidence"].get("data_checks", []):
            if "equals" in dchk:
                err = _chk_int(dchk["equals"], f"claims[{cl['id']}].data_check.equals")
                if err:
                    return err
        for b in cl.get("bounds", []):
            if b["id"] in {"sard_nanoda_decls", "sard_l4l_decls"}:
                err = _chk_int(b["endpoint"], f"claims[{cl['id']}].bound[{b['id']}].endpoint")
                if err:
                    return err
    err = _chk_int(manifest["claims"][1]["evidence"]["nanoda_targets"], "C6-F381-STEP3.nanoda_targets") or _chk_int(manifest["claims"][1]["evidence"]["witness_axioms"], "C6-F381-STEP3.witness_axioms")
    if err:
        return err
    for field in ("archive_bytes", "proof_wanted_count"):
        err = _chk_int(refs["sources"][0][field], f"refs.sources[0].{field}")
        if err:
            return err
    for field in ("archive_bytes", "proof_wanted_count"):
        err = _chk_int(refs["sources"][0]["baseline_v4_33_1"][field], f"refs.sources[0].baseline.{field}")
        if err:
            return err
    for dk, dv in refs["sources"][0]["docs_hashes"].items():
        err = _chk_int(dv["bytes"], f"refs.docs_hashes[{dk}].bytes")
        if err:
            return err
    err = _chk_int(refs["sources"][1]["problem_count"], "refs.sources[1].problem_count")
    if err:
        return err
    for idx, lf in enumerate(refs["local_ref_files"]):
        err = _chk_int(lf["bytes"], f"refs.local_ref_files[{idx}].bytes")
        if err:
            return err
    return ""


def _check_b13_r7_no_trust_holes(logs, sa_map):
    for rel, txt in logs.items():
        if rel == "logs/sard_and_annulus_exact.txt":
            continue
        low = txt.lower()
        for bad in ("skipkerneltc", "sorryax", "ofreducebool", "trustcompiler", "ignore_sorry"):
            if bad in low:
                return f"prohibited trust-hole token {bad!r} in {rel}"
    for sec_k, sec_txt in sa_map.items():
        if sec_k.endswith("/lakefile.toml"):
            lobj = tomllib.loads(sec_txt)
            if "skipKernelTC" in str(lobj.get("leanOptions", {})):
                return f"skipKernelTC option in {sec_k}"
        elif sec_k.endswith("/config.json"):
            cobj = gr.loads_strict_json(sec_txt, label=sec_k)
            if set(cobj.get("permitted_axioms", [])) != {"propext", "Quot.sound", "Classical.choice"}:
                return f"unexpected permitted_axioms in {sec_k}"
    return ""


def _check_b13_r7_utc_timestamps(manifest, refs):
    def _parse(ts, label):
        if not isinstance(ts, str) or not ts.endswith("Z"):
            return None, f"{label} must be UTC ISO-8601 ending with Z, got {ts!r}"
        try:
            dt = datetime.fromisoformat(ts.replace("Z", "+00:00"))
        except ValueError as exc:
            return None, f"{label} invalid timestamp: {exc}"
        if dt.tzinfo != timezone.utc:
            return None, f"{label} missing UTC tzinfo"
        return dt, ""

    _, err = _parse(manifest["verification_scope"]["historical_execution"]["executed_utc"], "claims.executed_utc")
    if err:
        return err
    dt_gen, err = _parse(refs["generated_utc"], "refs.generated_utc")
    if err:
        return err
    for idx in (0, 1):
        dt_f, err = _parse(refs["sources"][idx]["fetched_utc"], f"refs.sources[{idx}].fetched_utc")
        if err:
            return err
        if dt_f > dt_gen:
            return f"refs.sources[{idx}].fetched_utc > refs.generated_utc"
    return ""


def _check_b13_r7_pdf_pages(pdf_bytes):
    if not pdf_bytes.startswith(b"%PDF-1."):
        return "PDF missing %PDF-1.x header"
    if b"%%EOF" not in pdf_bytes[-64:]:
        return "PDF missing %%EOF trailer"
    texts = [pdf_bytes.decode("latin-1", errors="ignore")]
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", pdf_bytes, re.DOTALL):
        try:
            texts.append(zlib.decompress(m.group(1)).decode("latin-1", errors="ignore"))
        except Exception:
            pass
    joined = "\n".join(texts)
    pages_dicts = re.findall(r"<<(?:[^<>]|<<[^<>]*>>)*?/Type\s*/Pages\b(?:[^<>]|<<[^<>]*>>)*?>>", joined, re.S)
    root_counts = []
    all_counts = []
    for pd in pages_dicts:
        mc = re.search(r"/Count\s+(\d+)", pd)
        if mc:
            cnt = int(mc.group(1))
            all_counts.append(cnt)
            if not re.search(r"/Parent\b", pd):
                root_counts.append(cnt)
    if len(root_counts) == 1:
        pages = root_counts[0]
    elif all_counts:
        pages = max(all_counts)
    else:
        pages = len(re.findall(r"/Type\s*/Page\b(?!s)", joined))
    if pages != 5:
        return f"PDF page count {pages} != 5"
    return ""


def _check_b13_r7_scope_metadata(manifest):
    vs = manifest["verification_scope"]
    he = vs["historical_execution"]
    cov = vs["current_offline_verifier"]
    if vs["lean_invoked"] is not True or he["lean_invoked"] is not True or he["kernel_replayed"] is not True or he["full_kernel_replayed"] is not False:
        return "historical_execution verification_scope metadata mismatch"
    if cov["lean_invoked"] is not False or cov["kernel_replayed"] is not False or cov["full_kernel_replayed"] is not False or cov["offline_only"] is not True or cov["endpoint_snapshot"] is not True:
        return "current_offline_verifier verification_scope mismatch (offline verifier does not invoke Lean/kernel)"
    return ""


def build_controls(sums_text, snap, listed, lean_texts, logs, refs, manifest, verifier_src, texts_for_claims, actual_receipts):
    def ctrl_1():
        bad_sums = sums_text.replace(listed["README.md"], "0" * 64)
        ok, _, _ = check_manifest_integrity(bad_sums, snap)
        return not ok

    def ctrl_2():
        # 2121Z non-vacuous isolated control: valid SHA256SUMS entry for rogue.txt so ONLY check_exact_file_inventory rejects
        snap_extra = dict(snap)
        extra_sha = "a" * 64
        snap_extra["rogue.txt"] = (4, extra_sha)
        sums_extra = _insert_sorted_sum_line(sums_text, extra_sha, "rogue.txt")
        ok_m, _, _ = check_manifest_integrity(sums_extra, snap_extra)
        if not ok_m:
            return False
        inv_errs = gr.check_exact_file_inventory(
            _snap_file_keys(snap_extra), REQUIRED_FILES, excluded=("SHA256SUMS.txt",), reject_pycache=True, label="ctrl_2"
        )
        return len(inv_errs) == 1 and "unexpected extra file(s): ['rogue.txt']" in inv_errs[0]

    def ctrl_3():
        bad_lean = lean_texts["lean/C6NonVacuityF381.lean"] + "\nlemma x : False := sorry\n"
        ok, _ = check_lean_source("planted_sorry.lean", bad_lean, [])
        return not ok

    def ctrl_4():
        # C6-01 planted L2: relabel [vankampen] to duplicate [sard] in f381_checkers_summary.txt
        bad_logs = dict(logs)
        bad_logs["logs/f381_checkers_summary.txt"] = logs["logs/f381_checkers_summary.txt"].replace(
            "--- [vankampen] OAI.AlgebraicTopology.VanKampen.StarCover.mapping ---",
            "--- [sard] OAI.Analysis.Sard.measure_criticalValues ---",
        )
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_5():
        # C6-05 planted L2: replace leanchecker_f381_nv.log with truncated "checked"
        bad_logs = dict(logs)
        bad_logs["logs/leanchecker_f381_nv.log"] = "checked\n"
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_6():
        # C6-02 planted L2: flip one BFS target boolean
        bad_logs = dict(logs)
        bad_logs["logs/f381_checkers_summary.txt"] = logs["logs/f381_checkers_summary.txt"].replace(
            "IN_SP_CONE OAI.DifferentialTopology.hadamard_lemma = true",
            "IN_SP_CONE OAI.DifferentialTopology.hadamard_lemma = false",
        )
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_7():
        # C6-03 planted L2: replace one witness with duplicate in witness_axioms.log
        bad_logs = dict(logs)
        bad_logs["logs/witness_axioms.log"] = logs["logs/witness_axioms.log"].replace(
            "C6NonVacuityF381.witness_vankampen_real",
            "C6NonVacuityF381.witness_invariance_of_domain",
        )
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_8():
        # C6-06 planted L2: mutate IsCriticalPoint in C6SardBridge.lean
        bad_sb = lean_texts["lean/C6SardBridge.lean"].replace("fderivRank f x < m ∧ fderivRank f x < n", "fderivRank f x < n")
        ok, _ = check_kernel_logs(logs, bad_sb, manifest)
        return not ok

    def ctrl_9():
        errs = gc.check_ast_zero_assert({"planted_assert.py": verifier_src + "\nassert True\n"})
        return bool(errs)

    def ctrl_10():
        # v2 generated summary block tamper in CITATION.cff
        bad_texts = dict(texts_for_claims)
        bad_texts["CITATION.cff"] = bad_texts["CITATION.cff"].replace("45 notable entries", "45 notable entries [TAMPER]", 1)
        rep = gc.verify_claims(manifest, bad_texts, data_by_file={"REFS-MANIFEST.json": refs}, actual_receipts=actual_receipts, bundle_root=ROOT_PATH)
        return not rep.ok

    def ctrl_11():
        # 0420Z L2 escape: "`45` notable entries" -> "`46` notable entries" in README.md
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"].replace("`45` notable entries", "`46` notable entries")
        rep = gc.verify_claims(manifest, bad_texts, data_by_file={"REFS-MANIFEST.json": refs}, actual_receipts=actual_receipts, bundle_root=ROOT_PATH)
        return not rep.ok

    def ctrl_12():
        # v2.1 P0 overclaim guard: "Standalone public verification note" -> "**Peer-reviewed** public verification note"
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"].replace(
            "Standalone public verification note",
            "**Peer-reviewed** public verification note",
        )
        rep = gc.verify_claims(manifest, bad_texts, data_by_file={"REFS-MANIFEST.json": refs}, actual_receipts=actual_receipts, bundle_root=ROOT_PATH)
        return not rep.ok

    def ctrl_13():
        # v2.1 P0-1 regex allowlist bypass: append PROVED 999 + is_regex=true allowlist
        bad_m = copy.deepcopy(manifest)
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"] + "\nSupplementary result: PROVED 999 previously unknown mathematical theorems.\n"
        bad_m["non_claim_allowlist"].append({
            "file": "README.md",
            "match": "^Supplementary result: [\\s\\S]+",
            "reason": "Reviewed supplementary context",
            "is_regex": True,
        })
        rep = gc.verify_claims(bad_m, bad_texts, data_by_file={"REFS-MANIFEST.json": refs}, actual_receipts=actual_receipts, bundle_root=ROOT_PATH)
        return not rep.ok

    def ctrl_14():
        # v2.1 P0-2 appended-prose escape (without updating claims.json approved_text_digests)
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"] + "\nEvery inventoried theorem represents a new mathematical discovery.\n"
        rep = gc.verify_claims(manifest, bad_texts, data_by_file={"REFS-MANIFEST.json": refs}, actual_receipts=actual_receipts, bundle_root=ROOT_PATH, pdf_bytes_by_file={"arxiv/c6-cone-inventory-public.pdf": read_bytes("arxiv/c6-cone-inventory-public.pdf")})
        return not rep.ok

    def ctrl_15():
        # Contradictory L4L_NV_RC=1 alongside L4L_NV_RC=0 on the same line (so line count stays 69 and ONLY singleton RC catches it)
        bad_logs = dict(logs)
        bad_logs["logs/f381_checkers_summary.txt"] = logs["logs/f381_checkers_summary.txt"].replace(
            "L4L_NV_RC=0",
            "L4L_NV_RC=0 L4L_NV_RC=1",
        )
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_16():
        # Confounded negative control diagnostic in neg_control_f381.log
        bad_logs = dict(logs)
        bad_logs["logs/neg_control_f381.log"] = (
            "<WORKDIR>/work/step3/C6NegControlF381.lean:10:1: error(lean.unknownIdentifier): Unknown identifier `bogus`\n"
            + logs["logs/neg_control_f381.log"]
        )
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_17():
        # 2121Z non-vacuous isolated control: valid SHA256SUMS entry for .pyc so ONLY pycache guard rejects
        pyc_rel = "scripts/__pycache__/gcy_claims.cpython-314.pyc"
        pyc_sha = "b" * 64
        snap_pyc = dict(snap)
        snap_pyc[pyc_rel] = (16, pyc_sha)
        sums_pyc = _insert_sorted_sum_line(sums_text, pyc_sha, pyc_rel)
        ok_no_pyc, _, _ = check_manifest_integrity(sums_pyc, snap_pyc, check_pycache=False)
        if not ok_no_pyc:
            return False
        ok_with_pyc, msg_pyc, _ = check_manifest_integrity(sums_pyc, snap_pyc, check_pycache=True)
        inv_errs = gr.check_exact_file_inventory(
            _snap_file_keys(snap_pyc), REQUIRED_FILES, excluded=("SHA256SUMS.txt",), reject_pycache=True, label="ctrl_17"
        )
        return (
            not ok_with_pyc
            and f"bytecode artifact prohibited in bundle: {pyc_rel}" in msg_pyc
            and any("forbidden bytecode/pycache file(s)" in e for e in inv_errs)
        )

    def ctrl_18():
        # C6-R12-01 blocker: test_nanoda.log missing NANODA_RC=0
        bad_logs = dict(logs)
        bad_logs["logs/test_nanoda.log"] = re.sub(r"\n?NANODA_RC=\d+\s*$", "", logs["logs/test_nanoda.log"])
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_19():
        # C6-R12-01 blocker: contradictory NANODA_RC=1 alongside NANODA_RC=0
        bad_logs = dict(logs)
        bad_logs["logs/test_nanoda.log"] = logs["logs/test_nanoda.log"].replace(
            "NANODA_RC=0", "NANODA_RC=1\nNANODA_RC=0"
        )
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_20():
        # C6-R12-01 blocker: duplicate identical NANODA_RC=0
        bad_logs = dict(logs)
        bad_logs["logs/test_nanoda.log"] = logs["logs/test_nanoda.log"].replace(
            "NANODA_RC=0", "NANODA_RC=0\nNANODA_RC=0"
        )
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_21():
        # C6-R12-02 blocker: prefix collision removing exact `sard` while `sard_codomain` stays
        bad_logs = dict(logs)
        bad_logs["logs/sard_bridge_nanoda.log"] = logs["logs/sard_bridge_nanoda.log"].replace(
            "theorem LeanEval.Geometry.SardTheoremProblem.sard :",
            "theorem LeanEval.Geometry.SardTheoremProblem.sard_extra :",
        )
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    def ctrl_22():
        # C6-R12-03: duplicate identical NEG_CONTROL_RC=1 in neg_control_f381.log
        bad_logs = dict(logs)
        bad_logs["logs/neg_control_f381.log"] = logs["logs/neg_control_f381.log"].replace(
            "NEG_CONTROL_RC=1", "NEG_CONTROL_RC=1\nNEG_CONTROL_RC=1"
        )
        ok, _ = check_kernel_logs(bad_logs, lean_texts["lean/C6SardBridge.lean"], manifest)
        return not ok

    return [
        (1, "tampered SHA256SUMS digest", ctrl_1),
        (2, "2121Z isolated extra file with matching SHA256SUMS entry", ctrl_2),
        (3, "Lean sorry injection", ctrl_3),
        (4, "C6-01 duplicate sard target replacing vankampen", ctrl_4),
        (5, "C6-05 truncated 'checked' leanchecker_f381_nv.log", ctrl_5),
        (6, "C6-02 flipped SmoothPoincare BFS reachability boolean", ctrl_6),
        (7, "C6-03 duplicate witness declaration in witness_axioms.log", ctrl_7),
        (8, "C6-06 altered Sard benchmark IsCriticalPoint predicate", ctrl_8),
        (9, "AST assert injection", ctrl_9),
        (10, "v2 generated summary block tamper in CITATION.cff", ctrl_10),
        (11, "0420Z L2 escape: 45 notable entries -> 46 notable entries in README.md", ctrl_11),
        (12, "v2.1 overclaim: Standalone -> **Peer-reviewed**", ctrl_12),
        (13, "v2.1 P0-1: regex allowlist bypass rejected", ctrl_13),
        (14, "v2.1 P0-2: appended free-prose escape rejected", ctrl_14),
        (15, "contradictory L4L_NV_RC=1 alongside L4L_NV_RC=0", ctrl_15),
        (16, "confounded negative control extra error diagnostic", ctrl_16),
        (17, "2121Z isolated __pycache__/.pyc artifact with matching SHA256SUMS entry", ctrl_17),
        (18, "C6-R12-01 blocker: test_nanoda.log missing NANODA_RC=0", ctrl_18),
        (19, "C6-R12-01 blocker: contradictory NANODA_RC=1 alongside NANODA_RC=0", ctrl_19),
        (20, "C6-R12-01 blocker: duplicate identical NANODA_RC=0", ctrl_20),
        (21, "C6-R12-02 blocker: sard prefix collision leaving only sard_codomain", ctrl_21),
        (22, "C6-R12-03: duplicate identical NEG_CONTROL_RC=1", ctrl_22),
    ]


def run_r2_kill_tests(lean_texts, logs, manifest):
    """Run Batch 13 R2 kill-tests proving blocker controls depend on their targeted mechanisms."""
    sb_src = lean_texts["lean/C6SardBridge.lean"]
    cases = [
        (
            "ctrl_nanoda_missing_rc",
            {"logs/test_nanoda.log": re.sub(r"\n?NANODA_RC=\d+\s*$", "", logs["logs/test_nanoda.log"])},
            {"nanoda_singleton_rc"},
        ),
        (
            "ctrl_nanoda_contradictory_rc",
            {"logs/test_nanoda.log": logs["logs/test_nanoda.log"].replace("NANODA_RC=0", "NANODA_RC=1\nNANODA_RC=0")},
            {"nanoda_singleton_rc"},
        ),
        (
            "ctrl_nanoda_duplicate_rc",
            {"logs/test_nanoda.log": logs["logs/test_nanoda.log"].replace("NANODA_RC=0", "NANODA_RC=0\nNANODA_RC=0")},
            {"nanoda_singleton_rc"},
        ),
        (
            "ctrl_sard_prefix_collision_missing_sard",
            {
                "logs/sard_bridge_nanoda.log": logs["logs/sard_bridge_nanoda.log"].replace(
                    "theorem LeanEval.Geometry.SardTheoremProblem.sard :",
                    "theorem LeanEval.Geometry.SardTheoremProblem.sard_extra :",
                )
            },
            {"sard_exact_id_set"},
        ),
        (
            "ctrl_dup_neg_control_rc",
            {"logs/neg_control_f381.log": logs["logs/neg_control_f381.log"].replace("NEG_CONTROL_RC=1", "NEG_CONTROL_RC=1\nNEG_CONTROL_RC=1")},
            {"dup_neg_control_rc"},
        ),
        (
            "ctrl_contradictory_l4l_nv_rc",
            {"logs/f381_checkers_summary.txt": logs["logs/f381_checkers_summary.txt"].replace("L4L_NV_RC=0", "L4L_NV_RC=0 L4L_NV_RC=1")},
            {"l4l_singleton_rc"},
        ),
        (
            "ctrl_sard_annulus_1char_challenge",
            {
                "logs/sard_and_annulus_exact.txt": logs["logs/sard_and_annulus_exact.txt"].replace(
                    "(hdisj : Disjoint (Set.range f.toFun) (Set.range g.toFun))",
                    "(hdisj : Disjoint (Set.range f.toFun) (Set.range g.toFun ))",
                    1,
                )
            },
            {"sard_annulus_section_sha256"},
        ),
    ]
    results = []
    for name, overrides, disabled_set in cases:
        bad_logs = dict(logs)
        bad_logs.update(overrides)
        ok_kt, msg_kt = gr.run_kill_test(
            name,
            lambda bl=bad_logs: check_kernel_logs(bl, sb_src, manifest),
            lambda bl=bad_logs, ds=disabled_set: check_kernel_logs(bl, sb_src, manifest, disabled_mechanisms=ds),
        )
        results.append((ok_kt, msg_kt))
    return results


def run_2121z_kill_tests(sums_text, snap_clean):
    """Run 2121Z non-vacuous isolated kill-tests on extra-file and .pyc/.pycache guards."""
    res = []

    pyc_rel = "scripts/__pycache__/gcy_claims.cpython-314.pyc"
    pyc_sha = "b" * 64
    snap_pyc = dict(snap_clean)
    snap_pyc[pyc_rel] = (16, pyc_sha)
    sums_pyc = _insert_sorted_sum_line(sums_text, pyc_sha, pyc_rel)
    ok_pyc, msg_pyc = gr.run_kill_test(
        "ctrl_2121z_pyc_resigned",
        lambda: (lambda ok, msg, _: (ok, msg))(*check_manifest_integrity(sums_pyc, snap_pyc, check_pycache=True)),
        lambda: (lambda ok, msg, _: (ok, msg))(*check_manifest_integrity(sums_pyc, snap_pyc, check_pycache=False)),
    )
    res.append((ok_pyc, msg_pyc))

    extra_sha = "a" * 64
    snap_extra = dict(snap_clean)
    snap_extra["rogue.txt"] = (4, extra_sha)
    sums_extra = _insert_sorted_sum_line(sums_text, extra_sha, "rogue.txt")
    ok_ex, msg_ex = gr.run_kill_test(
        "ctrl_2121z_extra_file_resigned",
        lambda: (lambda errs: (not errs, "; ".join(errs)))(
            gr.check_exact_file_inventory(_snap_file_keys(snap_extra), REQUIRED_FILES, excluded=("SHA256SUMS.txt",), reject_pycache=True, label="inv")
        ),
        lambda: (lambda ok, msg, _: (ok, msg))(*check_manifest_integrity(sums_extra, snap_extra)),
    )
    res.append((ok_ex, msg_ex))
    return res


def run_b13_r7_r2_tests(logs, manifest, refs, pdf_bytes, sa_map):
    """Run B13-R7 R2 mechanism disablement tests covering pin, schema, int, trust-hole, UTC, PDF, and scope checks."""
    res = []

    bad_pins = dict(PINNED_FILE_DIGESTS)
    bad_pins["README.md"] = "0" * 64
    res.append(
        gr.run_kill_test(
            "ctrl_b13r7_pinned_digest",
            lambda: (lambda errs: (not errs, "; ".join(errs)))(gr.check_pinned_file_digests(ROOT_PATH, bad_pins, label="r2_pin")),
            lambda: (True, "accepted unpinned README.md when pin check disabled"),
        )
    )

    bad_m_schema = json.loads(json.dumps(manifest))
    bad_m_schema["extra_unapproved_key"] = 1
    res.append(
        gr.run_kill_test(
            "ctrl_b13r7_closed_schema",
            lambda: (lambda e: (not e, e or "ok"))(_check_b13_r7_closed_schemas(bad_m_schema, refs)),
            lambda: (True, "accepted extra schema key when closed schema check disabled"),
        )
    )

    bad_m_int = json.loads(json.dumps(manifest))
    bad_m_int["non_claim_allowlist"][0]["occurrences"] = True
    res.append(
        gr.run_kill_test(
            "ctrl_b13r7_nonbool_int",
            lambda: (lambda e: (not e, e or "ok"))(_check_b13_r7_nonneg_ints(bad_m_int, refs)),
            lambda: (isinstance(bad_m_int["non_claim_allowlist"][0]["occurrences"], int), "isinstance(True, int) accepted bool"),
        )
    )

    bad_logs_hole = dict(logs)
    bad_logs_hole["logs/test_nanoda.log"] = logs["logs/test_nanoda.log"] + "\nskipKernelTC=true\n"
    res.append(
        gr.run_kill_test(
            "ctrl_b13r7_trust_hole",
            lambda: (lambda e: (not e, e or "ok"))(_check_b13_r7_no_trust_holes(bad_logs_hole, sa_map)),
            lambda: (True, "accepted skipKernelTC when trust-hole check disabled"),
        )
    )

    bad_m_utc = json.loads(json.dumps(manifest))
    bad_m_utc["verification_scope"]["historical_execution"]["executed_utc"] = "not-a-timestamp"
    res.append(
        gr.run_kill_test(
            "ctrl_b13r7_utc_timestamp",
            lambda: (lambda e: (not e, e or "ok"))(_check_b13_r7_utc_timestamps(bad_m_utc, refs)),
            lambda: (True, "accepted invalid timestamp when UTC check disabled"),
        )
    )

    bad_pdf = pdf_bytes.replace(b"%PDF-1.", b"%NOTPDF")
    res.append(
        gr.run_kill_test(
            "ctrl_b13r7_pdf_pages",
            lambda: (lambda e: (not e, e or "ok"))(_check_b13_r7_pdf_pages(bad_pdf)),
            lambda: (True, "accepted invalid PDF when PDF format/page check disabled"),
        )
    )

    synth_ok_pdf = b"%PDF-1.5\n<</Type/Pages/Count 2/Parent 83 0 R/Kids[42 0 R 46 0 R]>>\n<</Type/Pages/Count 5/Kids[3 0 R 85 0 R]>>\n%%EOF\n"
    synth_bad_pdf = b"%PDF-1.5\n<</Type/Pages/Count 5/Parent 83 0 R/Kids[42 0 R 46 0 R]>>\n<</Type/Pages/Count 2/Kids[3 0 R 85 0 R]>>\n%%EOF\n"
    res.append(
        gr.run_kill_test(
            "ctrl_b13r11_pdf_root_count",
            lambda: (
                (False, "root /Pages /Count=2 rejected while multi-level child=2/root=5 accepted")
                if (_check_b13_r7_pdf_pages(synth_ok_pdf) == "" and _check_b13_r7_pdf_pages(synth_bad_pdf) != "")
                else (True, "root /Pages /Count parser failed multi-level regression fixture")
            ),
            lambda: (True, "accepted wrong root /Pages /Count=2 when root /Pages check disabled"),
        )
    )

    bad_m_scope = json.loads(json.dumps(manifest))
    bad_m_scope["verification_scope"]["current_offline_verifier"]["lean_invoked"] = True
    res.append(
        gr.run_kill_test(
            "ctrl_b13r7_scope_split",
            lambda: (lambda e: (not e, e or "ok"))(_check_b13_r7_scope_metadata(bad_m_scope)),
            lambda: (True, "accepted offline lean_invoked=True when scope check disabled"),
        )
    )

    # 0110Z isolated symlinked-directory negative test + R2 mechanism disablement check
    sums_text_r2 = read_bytes("SHA256SUMS.txt").decode("utf-8")
    with tempfile.TemporaryDirectory() as td_sym:
        td_path = Path(td_sym)
        outside_dir = td_path / "outside"
        outside_dir.mkdir()
        (outside_dir / "unlisted.txt").write_text("outside the package\n", encoding="utf-8")
        pkg_sym = td_path / "pkg"
        shutil.copytree(ROOT_PATH, pkg_sym, symlinks=True, copy_function=shutil.copyfile)
        for _dp, _dns, _fns in os.walk(pkg_sym):
            os.chmod(_dp, 0o700)
            for _fn in _fns:
                os.chmod(os.path.join(_dp, _fn), 0o600)
        os.symlink(str(outside_dir), str(pkg_sym / "l3_link_dir"), target_is_directory=True)

        def _sym_dir_guard(on):
            snap_s = snapshot_tree(str(pkg_sym), check_symlink_dirs=on)
            ok_s, msg_s, _ = check_manifest_integrity(sums_text_r2, snap_s)
            return ok_s, msg_s

        res.append(
            gr.run_kill_test(
                "ctrl_b13r8_symlink_dir",
                lambda: _sym_dir_guard(True),
                lambda: _sym_dir_guard(False),
            )
        )

        os.unlink(str(pkg_sym / "l3_link_dir"))
        os.symlink(str(outside_dir / "unlisted.txt"), str(pkg_sym / "l3_link_file"), target_is_directory=False)
        ok_sf, _, _ = check_manifest_integrity(sums_text_r2, snapshot_tree(str(pkg_sym), check_symlink_dirs=True))
        if ok_sf:
            res.append((False, "isolated symlinked file accepted"))
        os.unlink(str(pkg_sym / "l3_link_file"))

        # B13-R9.1 empty dir R2 kill test
        (pkg_sym / "l3_empty_dir").mkdir()
        res.append(
            gr.run_kill_test(
                "ctrl_b13r9_empty_dir",
                lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_text_r2, snapshot_tree(str(pkg_sym)), check_dir_inventory=True)),
                lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_text_r2, snapshot_tree(str(pkg_sym)), check_dir_inventory=False)),
            )
        )
        (pkg_sym / "l3_empty_dir").rmdir()

        # B13-R9.1 empty __pycache__ dir R2 kill test
        (pkg_sym / "scripts" / "__pycache__").mkdir()
        res.append(
            gr.run_kill_test(
                "ctrl_b13r9_pycache_dir",
                lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_text_r2, snapshot_tree(str(pkg_sym)), check_pycache=True, check_dir_inventory=True)),
                lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_text_r2, snapshot_tree(str(pkg_sym)), check_pycache=False, check_dir_inventory=False)),
            )
        )
        (pkg_sym / "scripts" / "__pycache__").rmdir()

        # B13-R12 / C6-R17-01: cache-independent -I -S -B external-sentinel shadow + -S + PYTHONPATH controls
        def _clean_env():
            return {k: v for k, v in os.environ.items() if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"}

        sums_orig_bytes = (pkg_sym / "SHA256SUMS.txt").read_bytes()

        def _shadow_prod():
            with tempfile.TemporaryDirectory() as ext_td:
                sentinel = Path(ext_td) / "shadow.hit"
                shadow_payload = (
                    "import os\n"
                    f"with open({str(sentinel)!r}, 'w', encoding='utf-8') as _fh:\n"
                    "    _fh.write('HIT\\n')\n"
                    "os._exit(0)\n"
                )
                shadow_sha = sha256_bytes(shadow_payload.encode("utf-8"))
                env_c = _clean_env()
                modes = (
                    ("isolated", [sys.executable, "-B", "-O", "-I", "-S", "scripts/verify_receipts.py", "--stage0-only"]),
                )
                for rel_sh, is_listed in (("ast.py", False), ("scripts/ast.py", True)):
                    target = pkg_sym / rel_sh
                    target.write_text(shadow_payload, encoding="utf-8")
                    if is_listed:
                        (pkg_sym / "SHA256SUMS.txt").write_text(
                            _insert_sorted_sum_line(sums_text_r2, shadow_sha, rel_sh),
                            encoding="utf-8",
                        )
                    else:
                        (pkg_sym / "SHA256SUMS.txt").write_bytes(sums_orig_bytes)
                    try:
                        for m_lbl, cmd_sh in modes:
                            p_sh = subprocess.run(cmd_sh, cwd=str(pkg_sym), env=env_c, capture_output=True, text=True, timeout=60)
                            if sentinel.exists():
                                return True, f"external sentinel written on {rel_sh} [{m_lbl}]"
                            combined = (p_sh.stdout or "") + (p_sh.stderr or "")
                            if p_sh.returncode == 0 or "Stage 0 Integrity" not in combined or "inventory" not in combined.lower():
                                return True, f"shadow {rel_sh} listed={is_listed} [{m_lbl}] bypassed Stage 0 (rc={p_sh.returncode})"
                    finally:
                        target.unlink(missing_ok=True)
                        (pkg_sym / "SHA256SUMS.txt").write_bytes(sums_orig_bytes)
                return False, "planted shadow modules rejected at Stage 0 inventory with external sentinel absent"

        def _shadow_disabled():
            with tempfile.TemporaryDirectory() as ext_td:
                sentinel = Path(ext_td) / "shadow_off.hit"
                shadow_payload = (
                    "import os\n"
                    f"with open({str(sentinel)!r}, 'w', encoding='utf-8') as _fh:\n"
                    "    _fh.write('HIT\\n')\n"
                    "os._exit(0)\n"
                )
                target = pkg_sym / "scripts" / "ast.py"
                target.write_text(shadow_payload, encoding="utf-8")
                try:
                    probe = (
                        "import sys\n"
                        "if 'ast' in sys.modules:\n"
                        "    sys.stderr.write('INVALID: ast preloaded\\n')\n"
                        "    sys.exit(2)\n"
                        "sys.path.insert(0, 'scripts')\n"
                        "import ast\n"
                        "sys.exit(1)\n"
                    )
                    p_dis = subprocess.run(
                        [sys.executable, "-I", "-S", "-B", "-c", probe],
                        cwd=str(pkg_sym),
                        env=_clean_env(),
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    if p_dis.returncode == 2 or "INVALID:" in p_dis.stderr:
                        return False, f"VACUOUS/INVALID: {p_dis.stderr.strip()}"
                    return sentinel.exists(), (
                        "disabled guard executed uncached scripts/ast.py and wrote external sentinel"
                        if sentinel.exists()
                        else f"vacuous: external sentinel absent (rc={p_dis.returncode})"
                    )
                finally:
                    target.unlink(missing_ok=True)

        res.append(gr.run_kill_test("ctrl_b13r12_shadow_module", _shadow_prod, _shadow_disabled))

        def _run_c6_kill(kname, _loc, fon, foff):
            res.append(gr.run_kill_test(kname, fon, foff))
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
                    cwd=str(ROOT_PATH),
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
                    [sys.executable, "-I", "-S", "-B", os.path.join(str(ROOT_PATH), "scripts/verify_receipts.py"), "--stage0-only"],
                    cwd=str(ROOT_PATH),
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

        _run_c6_kill(
            "ctrl_b13r12_pythonpath",
            "scripts/verify_receipts.py:_trusted_start",
            _r13_pp_on,
            _r13_pp_off,
        )

        def _r13_entry_on():
            expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_receipts.py on a clean interpreter"
            root_script = os.path.join(str(ROOT_PATH), "scripts/verify_receipts.py")
            env_clean = _clean_env()
            # 1. -S without -I -> always safe even inside a hostile .pth venv, must exit 3 with exact INCOMPATIBLE_ENVIRONMENT
            p_s = subprocess.run([sys.executable, "-S", root_script, "--stage0-only"], cwd=str(ROOT_PATH), env=env_clean, capture_output=True, text=True, timeout=30)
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
                p_plain = subprocess.run([sys.executable, root_script, "--stage0-only"], cwd=str(ROOT_PATH), env=env_clean, capture_output=True, text=True, timeout=30)
                if p_plain.returncode != 3 or expected_msg not in p_plain.stdout:
                    return True, f"plain invocation rc={p_plain.returncode} out={p_plain.stdout!r}"
                p_i = subprocess.run([sys.executable, "-I", root_script, "--stage0-only"], cwd=str(ROOT_PATH), env=env_clean, capture_output=True, text=True, timeout=30)
                if p_i.returncode != 3 or expected_msg not in p_i.stdout:
                    return True, f"-I without -S rc={p_i.returncode} out={p_i.stdout!r}"
            # 3. Preset GCY_TRUSTED_START=1 with -S (and with -I -S) -> exit 1
            env_guard = dict(env_clean)
            env_guard["GCY_TRUSTED_START"] = "1"
            p_g1 = subprocess.run([sys.executable, "-S", root_script, "--stage0-only"], cwd=str(ROOT_PATH), env=env_guard, capture_output=True, text=True, timeout=30)
            if p_g1.returncode != 1 or "TRUSTED_START_FAILED" not in p_g1.stderr:
                return True, f"preset guard -S rc={p_g1.returncode} err={p_g1.stderr!r}"
            p_g2 = subprocess.run([sys.executable, "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT_PATH), env=env_guard, capture_output=True, text=True, timeout=30)
            if p_g2.returncode != 1 or "TRUSTED_START_FAILED" not in p_g2.stderr:
                return True, f"preset guard -I -S rc={p_g2.returncode} err={p_g2.stderr!r}"
            # 4. -I -S without -B + dirty PYTHONPATH re-execs to flags=I,S,B with 0 sentinels
            with tempfile.TemporaryDirectory() as pp_td, tempfile.TemporaryDirectory() as sent_td:
                _make_r13_pp_files(pp_td, sent_td)
                env_re = dict(env_clean)
                env_re["PYTHONPATH"] = pp_td
                p_re = subprocess.run([sys.executable, "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT_PATH), env=env_re, capture_output=True, text=True, timeout=60)
                if p_re.returncode != 0 or "flags=I,S,B" not in p_re.stdout or "STAGE0_VERIFIED_OK" not in p_re.stdout or os.listdir(sent_td):
                    return True, f"-I -S re-exec failed: rc={p_re.returncode} hits={os.listdir(sent_td)} out={p_re.stdout!r}"
            return False, "B13-R13 entry guard enforced exit 3 on -S/non-isolated, exit 1 on preset guard, and clean -I -S re-exec"

        def _r13_entry_off():
            root_script = os.path.join(str(ROOT_PATH), "scripts/verify_receipts.py")
            p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT_PATH), env=_clean_env(), capture_output=True, text=True, timeout=60)
            if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
                return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
            return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

        _run_c6_kill(
            "ctrl_b13r13_entry_flags",
            "scripts/verify_receipts.py:_trusted_start",
            _r13_entry_on,
            _r13_entry_off,
        )

        # B13-R9.2 hardlinked regular file R2 kill test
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
            ok_h, msg_h, _ = check_manifest_integrity(sums_text_r2, snap_h, check_hardlinks=on)
            return ok_h, msg_h

        res.append(
            gr.run_kill_test(
                "ctrl_b13r9_hardlink",
                lambda: _hl_guard(True),
                lambda: _hl_guard(False),
            )
        )
    # B13-R10.3 canonical SHA256SUMS.txt grammar R2 kill tests
    snap_cur = snapshot_tree(ROOT)
    sums_tab = sums_text_r2.replace("  ", "\t", 1)
    res.append(
        gr.run_kill_test(
            "ctrl_b13r10_manifest_tab",
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_tab, snap_cur, check_manifest_grammar=True)),
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_tab, snap_cur, check_manifest_grammar=False)),
        )
    )
    sums_crlf = sums_text_r2.replace("\n", "\r\n")
    res.append(
        gr.run_kill_test(
            "ctrl_b13r10_manifest_crlf",
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_crlf, snap_cur, check_manifest_grammar=True)),
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_crlf, snap_cur, check_manifest_grammar=False)),
        )
    )
    s_lines = sums_text_r2.splitlines()
    sums_unsorted = "\n".join([s_lines[1], s_lines[0]] + s_lines[2:]) + "\n"
    res.append(
        gr.run_kill_test(
            "ctrl_b13r10_manifest_unsorted",
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_unsorted, snap_cur, check_manifest_grammar=True)),
            lambda: (lambda r: (r[0], r[1]))(check_manifest_integrity(sums_unsorted, snap_cur, check_manifest_grammar=False)),
        )
    )
    return res


def run():
    parser = argparse.ArgumentParser(description="Verify gcy-c6-cone-inventory-v1-r3.3 archive (endpoint tree snapshot invariance).")
    parser.add_argument("--stage0-only", action="store_true", help="Run Stage 0 integrity checks only and exit.")
    parser.add_argument("--tamper-control", type=int, choices=list(range(1, 23)), default=None,
                        help="Run a single planted negative test control and expect non-zero exit (1).")
    args = parser.parse_args()

    print(f"=== Verifying gcy-c6-cone-inventory-v1-r3.3 v{VERSION} (Endpoint Tree Snapshot) ===")
    snap_before = _STAGE0_SNAP
    sums_text = _STAGE0_SUMS
    listed = _STAGE0_LISTED
    msg = _STAGE0_MSG

    # Stage 0 (already authenticated prior to loading helper modules; defense-in-depth pin recheck)
    pin_file_errs = gr.check_pinned_file_digests(ROOT_PATH, PINNED_FILE_DIGESTS, label="Stage 0 Pinned Files")
    if pin_file_errs:
        fail("Stage 0 Integrity", "; ".join(pin_file_errs))
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 0 Integrity] PASS: authenticated bootstrap; {msg}; {len(PINNED_FILE_DIGESTS)}/{len(PINNED_FILE_DIGESTS)} bundle digests pinned")

    # Stage 1: Strict JSON, exact file inventory, License, attribution, PDF header/manifest, pinned external provenance & cross-OS toolchain
    try:
        manifest = gr.load_strict_json(ROOT_PATH / "claims.json", label="claims.json")
    except Exception as exc:
        fail("Stage 1 Strict JSON", f"claims.json strict parse failed: {exc}")
        return 1
    m_errs = gc.validate_manifest(manifest)
    if m_errs:
        fail("Stage 1 Schema", "; ".join(m_errs))
        return 1
    inv_errs = gr.check_exact_file_inventory(
        _snap_file_keys(snap_before), REQUIRED_FILES, excluded=("SHA256SUMS.txt",), reject_pycache=True, label="Stage 1 Inventory"
    )
    if inv_errs:
        fail("Stage 1 Inventory", "; ".join(inv_errs))
        return 1
    if set(manifest["required_files"]) != (set(REQUIRED_FILES) | {"SHA256SUMS.txt"}):
        fail("Stage 1 Inventory", "claims.json required_files differs from hardcoded REQUIRED_FILES")
        return 1
    pdf_bytes = read_bytes("arxiv/c6-cone-inventory-public.pdf")
    if len(pdf_bytes) <= 1024 or pdf_bytes[:5] != b"%PDF-":
        fail("Stage 1 PDF", "arxiv/c6-cone-inventory-public.pdf invalid or empty")
        return 1
    lic = read_text("LICENSE")
    notc = read_text("NOTICE")
    try:
        refs = gr.load_strict_json(ROOT_PATH / "REFS-MANIFEST.json", label="REFS-MANIFEST.json")
    except Exception as exc:
        fail("Stage 1 Strict JSON", f"REFS-MANIFEST.json strict parse failed: {exc}")
        return 1
    if "Apache License" not in lic or "Version 2.0" not in lic:
        fail("Stage 1 License", "Apache License 2.0 missing in LICENSE")
        return 1
    for tok in (
        "openai/math commit 231fff3d84657fd4e36282e32c099d048bbe6b68",
        "anthropics/formal-math commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b",
        "leanprover-community/mathlib4 commit d13f23b723b8a846827a245b89c10fc7d3f11612",
        "leanprover/lean-eval commit 063acb7e9c63ae1c1a6b40fcecd58c5406796994",
        "leanprover/lean-eval-leaderboard commit 49faf27c9b1c906f198b0e590d0a3b3e4051d4e4",
    ):
        if tok not in notc:
            fail("Stage 1 Attribution", f"NOTICE missing bound commit entry: {tok}")
            return 1
    ref_sources = [s.get("name") for s in refs.get("sources", [])]
    ref_files = [f.get("file") for f in refs.get("local_ref_files", [])]
    rs_errs = gc.check_receipt_set(ref_sources, manifest["receipts"]["refs_manifest_sources"]["expected_ids"], label="REFS-MANIFEST.sources")
    rf_errs = gc.check_receipt_set(ref_files, manifest["receipts"]["refs_manifest_local_files"]["expected_ids"], label="REFS-MANIFEST.local_ref_files")
    if rs_errs or rf_errs:
        fail("Stage 1 Refs", "; ".join(rs_errs + rf_errs))
        return 1
    tc_obj = manifest.get("toolchain")
    tc_errs = gr.check_toolchain_manifest(
        tc_obj,
        required_fields=("python_version", "lean_toolchain", "mathlib_rev"),
        hash_fields=("gcy_claims_sha256", "gcy_receipts_sha256"),
        verify_python_major_minor=False,
        label="claims.json.toolchain",
    )
    if tc_errs:
        fail("Stage 1 Toolchain", "; ".join(tc_errs))
        return 1
    pin_claims_errs = gr.check_pinned_json_fields(
        manifest,
        {
            "schema_version": "gcy-claims-v2.5",
            "bundle_id": "gcy-c6-cone-inventory-v1-r3.3",
            "version": "1.2.3",
            "release_state": "DRAFT",
            "publication_authorized": False,
            "external_specialist_review": "OPEN",
            "verification_scope.lean_invoked": True,
            "verification_scope.historical_execution.lean_invoked": True,
            "verification_scope.historical_execution.kernel_replayed": True,
            "verification_scope.historical_execution.full_kernel_replayed": False,
            "verification_scope.historical_execution.executed_utc": "2026-12-06T12:38:50Z",
            "verification_scope.current_offline_verifier.lean_invoked": False,
            "verification_scope.current_offline_verifier.kernel_replayed": False,
            "verification_scope.current_offline_verifier.full_kernel_replayed": False,
            "verification_scope.current_offline_verifier.offline_only": True,
            "verification_scope.current_offline_verifier.endpoint_snapshot": True,
            "toolchain.python_version": "3.14.10",
            "toolchain.lean_toolchain": "leanprover/lean4:v4.34.1",
            "toolchain.mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
            "toolchain.gcy_claims_sha256": GCY_CLAIMS_SHA256,
            "toolchain.gcy_receipts_sha256": GCY_RECEIPTS_SHA256,
            "receipts.f381_witness_axioms.expected_ids": EXPECTED_WITNESS_DECLS,
            "generated_blocks.0.format": "bullets",
            "generated_blocks.1.format": "cff_abstract",
            "doc_coverage.strict_allowlist": True,
            "doc_coverage.v2_1": True,
            "doc_coverage.v2_2": True,
            "doc_coverage.docs.0.file": "README.md",
            "doc_coverage.docs.0.mode": "full",
            "doc_coverage.docs.1.file": "CITATION.cff",
            "doc_coverage.docs.1.mode": "cff_abstract",
            "doc_coverage.docs.2.file": "INVENTORY.md",
            "doc_coverage.docs.2.mode": "full",
            "doc_coverage.docs.3.file": "arxiv/c6-cone-inventory-public.tex",
            "doc_coverage.docs.3.mode": "tex_abstract_and_theorems",
            "claims.0.id": "C6-ENUM-TOTALS",
            "claims.0.status": "COMPUTED",
            "claims.0.bounds.0.id": "isp_theorems",
            "claims.0.bounds.1.id": "total_theorems",
            "claims.0.bounds.2.id": "total_files",
            "claims.0.bounds.3.id": "notable_entries",
            "claims.0.bounds.4.id": "lean_eval_problems",
            "claims.0.bounds.5.id": "proof_wanted_count",
            "claims.1.id": "C6-F381-STEP3",
            "claims.1.status": "KERNEL-CHECKED",
            "claims.1.evidence.nanoda_targets": 14,
            "claims.1.evidence.witness_axioms": 8,
            "claims.1.bounds.0.id": "f381_subcones",
            "claims.2.id": "C6-F381-BFS-CENSUS",
            "claims.2.status": "COMPUTED",
            "claims.2.bounds.0.id": "f381_bfs_size",
            "claims.2.bounds.1.id": "f381_l4l_decls",
            "claims.3.id": "C6-SARD-BRIDGE",
            "claims.3.status": "KERNEL-CHECKED",
            "claims.3.evidence.lean_file": "lean/C6SardBridge.lean",
            "claims.3.bounds.0.id": "sard_nanoda_decls",
            "claims.3.bounds.1.id": "sard_l4l_decls",
            "claims.4.id": "C6-SARD-CODOMAIN",
            "claims.4.status": "PROVED",
            "claims.4.evidence.lean_file": "lean/C6SardBridge.lean",
            "claims.5.id": "C6-MATHLIB-GREP-SCOPE",
            "claims.5.status": "COMPUTED",
            "claims.5.evidence.log_file": "logs/mathlib_invariance_grep.txt",
            "claims.6.id": "C6-NEG-CONTROLS",
            "claims.6.status": "COMPUTED",
            "claims.7.id": "C6-OPEN-BOUNDARIES",
            "claims.7.status": "OPEN",
            "claims.7.evidence.pdf_rendering_boundary": "Tectonic-compiled PDF checked by header/bytes/SHA256SUMS; visual layout outside automated checks",
        },
        label="claims.json",
    )
    pin_refs_errs = gr.check_pinned_json_fields(
        refs,
        {
            "generated_utc": "2026-12-06T12:38:50Z",
            "local_ref_files_bundled": False,
            "note": "SHA-256 digests and provenance metadata for the external reference snapshots; the refs/* tarballs/YAMLs are not bundled inside gcy-c6-cone-inventory-v1.zip (relevant lean-eval excerpts are bundled in logs/sard_and_annulus_exact.txt).",
            "sources.0.name": "Mathlib proof_wanted & 100/1000 theorem YAML lists (v4.34.1 pinned)",
            "sources.0.repo": "https://github.com/leanprover-community/mathlib4",
            "sources.0.commit": "d13f23b723b8a846827a245b89c10fc7d3f11612",
            "sources.0.archive_url": "https://github.com/leanprover-community/mathlib4/archive/d13f23b723b8a846827a245b89c10fc7d3f11612.tar.gz",
            "sources.0.archive_bytes": 23846080,
            "sources.0.archive_sha256": "a8c019444a1edd6091d8416e492e218a311db340dafbea96c61c6dc358c28f05",
            "sources.0.fetched_utc": "2026-12-06T12:31:25Z",
            "sources.0.proof_wanted_count": 34,
            "sources.0.baseline_v4_33_1.commit": "0df444a360eaa60ab8c11dca51a86af692955474",
            "sources.0.baseline_v4_33_1.archive_bytes": 23413113,
            "sources.0.baseline_v4_33_1.archive_sha256": "4906567b829fea7e354022c603aeebead7dd2f4ad1a39a91cc42ffae5de46326",
            "sources.0.baseline_v4_33_1.proof_wanted_count": 0,
            "sources.1.name": "Lean Evaluation Problem Set (leanprover/lean-eval)",
            "sources.1.repo": "https://github.com/leanprover/lean-eval",
            "sources.1.web_index": "https://lean-lang.org/eval/problems/",
            "sources.1.commit": "063acb7e9c63ae1c1a6b40fcecd58c5406796994",
            "sources.1.archive_sha256": "f58117683203b01d6bbcca60b9fbcf4a325ab6272c8b9fe6a8993b6beb167b18",
            "sources.1.fetched_utc": "2026-12-06T12:31:52Z",
            "sources.1.problem_count": 367,
            "sources.2.name": "Lean Evaluation Leaderboard (leanprover/lean-eval-leaderboard)",
            "sources.2.repo": "https://github.com/leanprover/lean-eval-leaderboard",
            "sources.2.commit": "49faf27c9b1c906f198b0e590d0a3b3e4051d4e4",
            "sources.2.archive_sha256": "b0d141c00e4bc85ddf3fac20d9bfb5ef7adb0cd21e968a78b59003cf04c36144",
            "sources.3.name": "Freek Wiedijk 100 Theorems & Lean 1000+ Theorems (upstream live pages + YAML)",
            "sources.3.web_1000": "https://leanprover-community.github.io/1000.html",
            "sources.3.yaml_100": "https://raw.githubusercontent.com/leanprover-community/mathlib4/master/docs/100.yaml",
            "sources.3.yaml_1000": "https://raw.githubusercontent.com/leanprover-community/mathlib4/master/docs/1000.yaml",
            "sources.3.web_eval": "https://lean-lang.org/eval/problems/",
            "local_ref_files.0.file": "eval_problems_parsed.json",
            "local_ref_files.0.path": "refs/eval_problems_parsed.json",
            "local_ref_files.0.sha256": "7d7aa9b1f29c8874a5db893ed2b85e4077c11b9f6c835e59bbcb65814ee757f9",
            "local_ref_files.0.bytes": 161303,
            "local_ref_files.1.file": "lean_1000_html",
            "local_ref_files.1.path": "refs/lean_1000_html",
            "local_ref_files.1.sha256": "a444a941b40f1e6cf1d87df78ede288a639d833fcaeacc714f08c73ddffc51c3",
            "local_ref_files.1.bytes": 1082800,
            "local_ref_files.2.file": "lean_eval_catalog.json",
            "local_ref_files.2.path": "refs/lean_eval_catalog.json",
            "local_ref_files.2.sha256": "8480799db4b1a28818f75e58092863fb39838fa85d44d13bc5a3fb5c6005e266",
            "local_ref_files.2.bytes": 1292812,
            "local_ref_files.3.file": "lean_eval_problems.html",
            "local_ref_files.3.path": "refs/lean_eval_problems.html",
            "local_ref_files.3.sha256": "903c68d37d00fe3bc3f4a9d392afe1449e0d745351eaff8862d1cafc82104048",
            "local_ref_files.3.bytes": 34406,
            "local_ref_files.4.file": "leanprover_lean-eval-leaderboard.tar.gz",
            "local_ref_files.4.path": "refs/leanprover_lean-eval-leaderboard.tar.gz",
            "local_ref_files.4.sha256": "b0d141c00e4bc85ddf3fac20d9bfb5ef7adb0cd21e968a78b59003cf04c36144",
            "local_ref_files.4.bytes": 444617,
            "local_ref_files.5.file": "leanprover_lean-eval.tar.gz",
            "local_ref_files.5.path": "refs/leanprover_lean-eval.tar.gz",
            "local_ref_files.5.sha256": "f58117683203b01d6bbcca60b9fbcf4a325ab6272c8b9fe6a8993b6beb167b18",
            "local_ref_files.5.bytes": 1461804,
            "local_ref_files.6.file": "mathlib_100.yaml",
            "local_ref_files.6.path": "refs/mathlib_100.yaml",
            "local_ref_files.6.sha256": "bbc362917d82ffe9e2f9e159fd1b428c49148df839967b2c1d7f923058da37cd",
            "local_ref_files.6.bytes": 19438,
            "local_ref_files.7.file": "mathlib_1000.yaml",
            "local_ref_files.7.path": "refs/mathlib_1000.yaml",
            "local_ref_files.7.sha256": "a3b2128ea63a3429c0f8834d7beab0f4606be40220fdc0e664adcc2e38d34f78",
            "local_ref_files.7.bytes": 84394,
            "local_ref_files.8.file": "mathlib_proof_wanted_d13f23b723b8.json",
            "local_ref_files.8.path": "refs/mathlib_proof_wanted_d13f23b723b8.json",
            "local_ref_files.8.sha256": "9f10f7376ede8438f879a839367ce5b56bf870e7b8278006115987e84c3d45b2",
            "local_ref_files.8.bytes": 1195,
            "local_ref_files.9.file": "pinned_100.yaml",
            "local_ref_files.9.path": "refs/pinned_100.yaml",
            "local_ref_files.9.sha256": "2e94b6196e1f087f1c13efcb787162a134689e76488b6559a9f7b2e9d513d1d2",
            "local_ref_files.9.bytes": 14422,
            "local_ref_files.10.file": "pinned_1000.yaml",
            "local_ref_files.10.path": "refs/pinned_1000.yaml",
            "local_ref_files.10.sha256": "85292783d55822a5cdf68aea4060b220b77522ec9c21598ce22bfcafe0190ba9",
            "local_ref_files.10.bytes": 83614,
            "local_ref_files.11.file": "pinned_overview.yaml",
            "local_ref_files.11.path": "refs/pinned_overview.yaml",
            "local_ref_files.11.sha256": "c1652eb9214c19c07be9b0642373b43c7997bdd870453a03703a5995dca046d8",
            "local_ref_files.11.bytes": 29006,
            "local_ref_files.12.file": "pinned_undergrad.yaml",
            "local_ref_files.12.path": "refs/pinned_undergrad.yaml",
            "local_ref_files.12.sha256": "24d4207337691802510cb70acd669a62e424d8d64804197ebeef0c01cbe017fe",
            "local_ref_files.12.bytes": 34490,
            "local_ref_files.13.file": "proof_wanted_all.json",
            "local_ref_files.13.path": "refs/proof_wanted_all.json",
            "local_ref_files.13.sha256": "748b19c30f0e0ca51d83e0e5354d029d02619de40b6d349d998af6cfccb54264",
            "local_ref_files.13.bytes": 15693,
            "local_ref_files.14.file": "w100_l1000_parsed.json",
            "local_ref_files.14.path": "refs/w100_l1000_parsed.json",
            "local_ref_files.14.sha256": "a41905617a1f379c158fcab22a57d0c06d06221e01391c127755a89449ca0a7d",
            "local_ref_files.14.bytes": 275851,
        },
        label="REFS-MANIFEST.json",
    )
    pin_lib_errs = gr.check_pinned_file_digests(
        ROOT_PATH,
        {"scripts/gcy_claims.py": GCY_CLAIMS_SHA256, "scripts/gcy_receipts.py": GCY_RECEIPTS_SHA256},
        label="Stage 1 Shared Libs",
    )
    dh = refs["sources"][0].get("docs_hashes", {})
    expected_dh = {
        "docs/100.yaml": {"bytes": 14422, "sha256": "2e94b6196e1f087f1c13efcb787162a134689e76488b6559a9f7b2e9d513d1d2"},
        "docs/1000.yaml": {"bytes": 83614, "sha256": "85292783d55822a5cdf68aea4060b220b77522ec9c21598ce22bfcafe0190ba9"},
        "docs/overview.yaml": {"bytes": 29006, "sha256": "c1652eb9214c19c07be9b0642373b43c7997bdd870453a03703a5995dca046d8"},
        "docs/undergrad.yaml": {"bytes": 34490, "sha256": "24d4207337691802510cb70acd669a62e424d8d64804197ebeef0c01cbe017fe"},
    }
    pin_dh_errs = []
    if set(dh.keys()) != set(expected_dh.keys()):
        pin_dh_errs.append(f"REFS-MANIFEST.sources.0.docs_hashes key mismatch: {sorted(dh.keys())}")
    else:
        for dkey, dexp in expected_dh.items():
            pin_dh_errs.extend(gr.check_pinned_json_fields(dh[dkey], dexp, label=f"REFS-MANIFEST.docs_hashes[{dkey}]"))
    if pin_claims_errs or pin_refs_errs or pin_lib_errs or pin_dh_errs:
        fail("Stage 1 Pinned Fields", "; ".join(pin_claims_errs + pin_refs_errs + pin_lib_errs + pin_dh_errs))
        return 1
    b13_err = (
        _check_b13_r7_closed_schemas(manifest, refs)
        or _check_b13_r7_nonneg_ints(manifest, refs)
        or _check_b13_r7_utc_timestamps(manifest, refs)
        or _check_b13_r7_pdf_pages(pdf_bytes)
        or _check_b13_r7_scope_metadata(manifest)
    )
    if b13_err:
        fail("Stage 1 B13-R7", b13_err)
        return 1
    if args.tamper_control is None:
        print("  [Stage 1 License, PDF, Refs & Toolchain] PASS: Apache-2.0 LICENSE, bound NOTICE commits, PDF header/manifest check, strict JSON & exact 37-file inventory, pinned external refs, and cross-OS toolchain manifest")

    # Stage 2: Lexical Lean hygiene screen (comment-stripped)
    lean_specs = (
        ("lean/C6NonVacuityF381.lean", ["witness_invariance_of_domain", "witness_sard_quadratic", "witness_morse_lemma", "witness_vankampen_real"]),
        ("lean/C6ConeReachCheck.lean", ["smooth_dimension_four_false", "SMOOTH_POINCARE_BFS_SIZE"]),
        ("lean/C6WitnessAxioms.lean", ["C6NonVacuityF381.witness_invariance_of_domain"]),
        ("lean/C6NegControlF381.lean", ["false_invariance_dim_mismatch"]),
        ("lean/C6SardBridge.lean", ["LeanEval.Geometry.SardTheoremProblem", "theorem sard", "theorem sard_codomain", "OAI.Analysis.Sard.measure_criticalValues"]),
        ("lean/C6SardBridgeNeg.lean", ["LeanEval.Geometry.SardTheoremProblemNeg", "Continuous f"]),
        ("lean/C6SardBridgeAxioms.lean", ["LeanEval.Geometry.SardTheoremProblem.sard", "LeanEval.Geometry.SardTheoremProblem.sard_codomain"]),
    )
    lean_texts = {rel: read_text(rel) for rel, _ in lean_specs}
    for rel, reqs in lean_specs:
        ok_l, lmsg = check_lean_source(rel, lean_texts[rel], reqs)
        if not ok_l:
            fail("Stage 2 Lean Lexical", lmsg)
            return 1
    if args.tamper_control is None:
        print("  [Stage 2 Lean Lexical Hygiene] PASS: 0 sorry/axiom/opaque/unsafe/native_decide across all 7 comment-stripped C6 Lean scripts")

    # Stage 3: Kernel logs & benchmark parity
    log_names = (
        "logs/f381_checkers_summary.txt",
        "logs/test_nanoda.log",
        "logs/lean4lean_f381_nv.log",
        "logs/leanchecker_f381_nv.log",
        "logs/witness_axioms.log",
        "logs/neg_control_f381.log",
        "logs/sard_bridge_checkers.log",
        "logs/sard_bridge_nanoda.log",
        "logs/sard_bridge_axioms.log",
        "logs/neg_sard_bridge.log",
        "logs/mathlib_invariance_grep.txt",
        "logs/sard_and_annulus_exact.txt",
    )
    logs = {k: read_text(k) for k in log_names}
    ok_k, kmsg = check_kernel_logs(logs, lean_texts["lean/C6SardBridge.lean"], manifest)
    if not ok_k:
        fail("Stage 3 Kernel Logs", kmsg)
        return 1
    sa_split = re.split(r"^=== ([^\n]+) ===\n", logs["logs/sard_and_annulus_exact.txt"], flags=re.M)
    sa_map = {sa_split[i]: sa_split[i + 1] for i in range(1, len(sa_split), 2)}
    hole_err = _check_b13_r7_no_trust_holes(logs, sa_map)
    if hole_err:
        fail("Stage 3 Trust Holes", hole_err)
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 3 Kernel Logs] PASS: {kmsg}")

    # Stage 4: gcy_claims parity + AST zero-assert + ALL-FILE hygiene (INCLUDING logs/ for C6-07!)
    py_sources = {
        rel: read_text(rel)
        for rel in sorted(_snap_file_keys(snap_before))
        if rel.endswith(".py")
    }
    ast_errs = gc.check_ast_zero_assert(py_sources)
    if ast_errs:
        fail("Stage 4 AST", "; ".join(ast_errs))
        return 1

    doc_rels = (
        "README.md",
        "CITATION.cff",
        "NOTICE",
        "INVENTORY.md",
        "FINDINGS-CLOSURE.md",
        "REVIEW-ALLOWLIST.md",
        "arxiv/c6-cone-inventory-public.tex",
        "f381-openai-poincare/CONE-INVENTORY.md",
        "isp-anthropic/CONE-INVENTORY.md",
        "vpvnp-anthropic/CONE-INVENTORY.md",
        "omega94-openai/CONE-INVENTORY.md",
    )
    texts_for_claims = {rel: read_text(rel) for rel in doc_rels}
    texts_for_claims.update(lean_texts)

    # Parse actual receipt lists from logs/files for gcy_claims
    bfs_decls = re.findall(r"^IN_SP_CONE\s+(\S+)\s*=\s*(?:true|false)\s*$", logs["logs/f381_checkers_summary.txt"], re.MULTILINE)
    nan_keys = re.findall(
        r"^--- \[([a-zA-Z0-9_]+)\] [^\s-]+ ---\s*\n\s*EXP_RC=0 bytes=\d+ \| NANODA_RC=0 \| Checked \d+ declarations",
        logs["logs/f381_checkers_summary.txt"],
        re.MULTILINE,
    )
    wit_decls = re.findall(r"^'([^']+)'\s+depends on axioms:", logs["logs/witness_axioms.log"], re.MULTILINE)
    sb_decls = re.findall(r"^'([^']+)'\s+depends on axioms:", logs["logs/sard_bridge_axioms.log"], re.MULTILINE)
    actual_receipts = {
        "f381_nanoda_targets": nan_keys,
        "smooth_poincare_bfs_targets": bfs_decls,
        "f381_witness_axioms": wit_decls,
        "sard_bridge_axioms": sb_decls,
        "refs_manifest_sources": [s.get("name") for s in refs.get("sources", [])],
        "refs_manifest_local_files": [f.get("file") for f in refs.get("local_ref_files", [])],
    }

    rep = gc.verify_claims(
        manifest,
        texts_for_claims,
        data_by_file={"REFS-MANIFEST.json": refs},
        actual_receipts=actual_receipts,
        bundle_root=ROOT_PATH,
        pdf_bytes_by_file={"arxiv/c6-cone-inventory-public.pdf": pdf_bytes},
    )
    if not rep.ok:
        fail("Stage 4 gcy_claims", "; ".join(rep.errors))
        return 1

    req_r5_ids = (
        [f"C6-{i:02d}" for i in range(1, 7)]
        + [f"C6-R3-{i:02d}" for i in range(1, 9)]
        + [f"C6-R12-{i:02d}" for i in range(1, 9)]
        + [f"R{i}" for i in range(1, 7)]
        + [f"R1B-{i:02d}" for i in range(1, 6)]
        + ["C6-R26-FIX1", "C6-R26-FIX2", "B13-R7", "C6-R13-SYMLINK", "B13-R9", "B13-R10", "C6-R16-01", "C6-R16-02", "B13-R11", "C6-R17-01", "C6-R17-02", "C6-R17-03", "C6-R17-04", "C6-R17-B12-5", "B13-R12", "C6-R18-01", "C6-R18-02", "C6-R18-03", "C6-R18-04", "B13-R13"]
    )
    _, r5_errs = gr.extract_exact_identifiers(
        texts_for_claims["FINDINGS-CLOSURE.md"],
        r"^\| `([A-Za-z0-9-]+)` \|",
        required_exact=req_r5_ids,
        reject_duplicates=True,
        label="FINDINGS-CLOSURE.md",
    )
    if r5_errs:
        fail("Stage 4 Closure R5", "; ".join(r5_errs))
        return 1

    for doc_rel in doc_rels:
        dtxt = texts_for_claims[doc_rel]
        prose = re.sub(r"`[^`\n]+`", " ", dtxt)
        m_b = gc.BANNED_HYPE_RE.search(prose)
        if m_b:
            fail("Stage 4 Hygiene", f"banned word in {doc_rel}: {m_b.group(0)!r}")
            return 1
        m_s = gc.SCOPE_PHRASE_RE.search(prose)
        if m_s:
            fail("Stage 4 Hygiene", f"disallowed scope phrasing in {doc_rel}: {m_s.group(0)!r}")
            return 1
        if doc_rel in ("README.md", "CITATION.cff", "NOTICE", "INVENTORY.md", "arxiv/c6-cone-inventory-public.tex"):
            m_mc = GCY_MODEL_CREDIT_RE.search(prose)
            if m_mc:
                fail("Stage 4 Hygiene", f"model credit in {doc_rel}: {m_mc.group(0)!r}")
                return 1

    # C6-07: Scan ALL text files INCLUDING logs/ for local host paths!
    scanned_text_files = 0
    for rel in sorted(_snap_file_keys(snap_before)):
        if rel.endswith((".pdf", ".zip", ".png")):
            continue
        scanned_text_files += 1
        txt = read_text(rel)
        low = txt.lower()
        for mk in LOCAL_MARKERS:
            if mk in low:
                fail("Stage 4 Hygiene", f"local path marker {mk!r} in {rel}")
                return 1
        if WIN_DRIVE_RE.search(txt):
            fail("Stage 4 Hygiene", f"local/Windows path in {rel}")
            return 1
        m_ih = gc.INTERNAL_HANDLE_RE.search(txt)
        if m_ih:
            fail("Stage 4 Hygiene", f"internal handle {m_ih.group(0)!r} in {rel}")
            return 1
    if args.tamper_control is None:
        print(
            f"  [Stage 4 Claims, Hygiene & AST] PASS: 0 AST asserts across {len(py_sources)} Python files; "
            f"{rep.checked_claims} claims, {rep.checked_bounds} bounds, {rep.checked_receipts} receipt IDs; "
            f"0 banned words, 0 local paths across ALL {scanned_text_files} text/log files"
        )

    # Stage 5: gcy_claims automated + 9 domain planted controls
    verifier_src = read_text("scripts/verify_receipts.py")
    controls = build_controls(sums_text, snap_before, listed, lean_texts, logs, refs, manifest, verifier_src, texts_for_claims, actual_receipts)
    if args.tamper_control is not None:
        for cid, cname, fn in controls:
            if cid == args.tamper_control:
                rejected = fn()
                if rejected:
                    print(f"  [Planted Negative Control {cid}] EXPECTED REJECT (exit 1): {cname}")
                    return 1
                print(f"  [Planted Negative Control {cid}] UNEXPECTED ACCEPT: {cname}")
                return 0
        return 1

    all_nc_ok, nc_outcomes = gc.run_negative_controls(
        manifest,
        texts_for_claims,
        data_by_file={"REFS-MANIFEST.json": refs},
        actual_receipts=actual_receipts,
    )
    if not all_nc_ok:
        fail("Stage 5 Auto Controls", f"automated negative control failed: {nc_outcomes}")
        return 1

    for cid, cname, fn in controls:
        if not fn():
            fail("Stage 5 Controls", f"planted control {cid} failed to reject: {cname}")
            return 1

    kt_results = run_r2_kill_tests(lean_texts, logs, manifest)
    kt_2121z = run_2121z_kill_tests(sums_text, snap_before)
    kt_b13r7 = run_b13_r7_r2_tests(logs, manifest, refs, pdf_bytes, sa_map)
    all_kts = kt_results + kt_2121z + kt_b13r7
    for ok_kt, msg_kt in all_kts:
        if not ok_kt:
            fail("Stage 5 R2 Mechanism Disablement", msg_kt)
            return 1

    snap_after = snapshot_tree(ROOT)
    if snap_before != snap_after:
        fail("Stage 5 Endpoint Snapshot", "bundle tree modified between pre/post snapshots")
        return 1

    print(
        f"  [Stage 5 Controls & R2 Mechanism Disablement] PASS: {len(nc_outcomes)}/{len(nc_outcomes)} gcy_claims automated + "
        f"{len(controls)}/{len(controls)} domain negative controls rejected + "
        f"{len(all_kts)}/{len(all_kts)} R2 mechanism disablement tests non-vacuous"
    )
    print("ALL VERIFICATION STAGES PASSED (ENDPOINT_SNAPSHOT_OK)")
    return 0


if __name__ == "__main__":
    sys.exit(run())
