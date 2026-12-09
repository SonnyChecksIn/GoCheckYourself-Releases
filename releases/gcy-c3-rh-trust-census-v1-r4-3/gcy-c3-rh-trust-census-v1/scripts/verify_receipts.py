#!/usr/bin/env python3
"""Offline verifier for gcy-c3-rh-trust-census-v1-r4.3 (v1.0.14).

Pure Python 3 stdlib, zero third-party deps, zero AST assert nodes. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
Only supported invocation: `python3 -B -O -I -S scripts/verify_receipts.py` on a clean interpreter. Startup hooks (`.pth` files, `sitecustomize.py`, `usercustomize.py`) are excluded only when `-S` is given alongside `-I`; invoking without `-I` or `-S` exits `3` with `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_receipts.py on a clean interpreter`. Obtain the archive SHA-256 digest from a trusted channel (Zenodo record or sidecar) because root cannot authenticate itself. Retains B13-R12 `_trusted_start()` re-exec (-I -S -B and PYTHON*-free environment before Stage 0) as defense in depth and B13-R11 authenticated Stage 0 bootstrap (stripping package directories from sys.path before stdlib imports and loading package modules strictly via importlib.util.spec_from_file_location).
Integrates `scripts/gcy_claims.py` (`gcy-claims-v2.5`) + `scripts/gcy_receipts.py`
(`gcy-receipts-v1.2`) + `claims.json` + `work/receipts.json`.

Honest residual: Automated verification covers ledger-bound claims, anchored assertions,
exact/interval bounds, Lean/TeX/receipt invariants, generated summary blocks, normalized
free-prose digests, all-prose fail-closed discovery, quantifier-word allowlist sign-off,
unconfounded negative-control diagnostic sets, structured singleton positive-control
receipts, unique ordered log section inventories, exact sealed file inventories, strict
duplicate-key-rejecting JSON parsing, and configured public-document coverage tokens;
free prose outside ledger-bound anchors and generated summary blocks is human-reviewed
and digest-pinned in `approved_text_digests`.

Usage (only supported command; run with -I -S on a clean interpreter):
  python3 -B -O -I -S scripts/verify_receipts.py
  python3 -B -O -I -S scripts/verify_receipts.py --stage0-only
  python3 -B -O -I -S scripts/verify_receipts.py --tamper-control 1
"""
import sys, os
if sys.flags.isolated != 1 or sys.flags.no_site != 1:
    sys.stdout.write(
        "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_receipts.py on a clean interpreter\n"
    )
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
_SCRIPTS_DIR_STR = os.path.dirname(os.path.abspath(__file__))
_ROOT_STR = os.path.dirname(_SCRIPTS_DIR_STR)
_ROOT_REAL = os.path.realpath(_ROOT_STR)
_ROOT_REAL_PREFIX = _ROOT_REAL.rstrip(os.sep) + os.sep
sys.path[:] = [
    _p for _p in sys.path
    if _p not in ("", ".")
    and os.path.realpath(_p) != _ROOT_REAL
    and not os.path.realpath(_p).startswith(_ROOT_REAL_PREFIX)
]

import argparse
import hashlib
import importlib.util
import json
import re
import stat
import subprocess
import tempfile
import zlib
from datetime import datetime
from pathlib import Path

SCRIPTS_DIR = Path(_SCRIPTS_DIR_STR)
ROOT_PATH = Path(_ROOT_STR)
ROOT = _ROOT_STR
WORK_DIR = ROOT_PATH / "work"

SLUG = "gcy-c3-rh-trust-census-v1"
BUNDLE_ID = "gcy-c3-rh-trust-census-v1-r4.3"
VERSION = "1.0.14"
EXPECTED_PDF_PAGES = 6


def _format_interpreter_line():
    """Format the B13-R12 interpreter banner line."""
    f = sys.flags
    flags = []
    if f.isolated:
        flags.append("I")
    if f.no_site:
        flags.append("S")
    if f.dont_write_bytecode:
        flags.append("B")
    if f.optimize:
        flags.extend(["O"] * f.optimize)
    return f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={','.join(flags)}"

# B13-R7 trust-root byte pins for EVERY payload file except scripts/verify_receipts.py and SHA256SUMS.txt.
# Verified BEFORE importing any package module (gcy_claims, gcy_receipts, scan_repos).
PINNED_DIRS = frozenset({"arxiv", "scripts", "work", "work/lean", "work/logs"})

PINNED_FILE_SHA256 = {
    "CITATION.cff": "da57bde920e384fbefa1d22da98a3cf2067dfab17a2bb8c19e47cccaf3f16e54",
    "FINDINGS-CLOSURE.md": "671c32ea6fb837859eae64ee1765635b4193498174d0970e85862e8123c9476c",
    "LEDGER.json": "0aa332714aef4b63b3ea23616d8150eadd4f42fa02e1d42e475e184f71f32a37",
    "LEDGER.md": "bf73d69360c51b8cb4c532941ef8da363be49ae98fb9abf2e46c9ada6e437367",
    "LICENSE": "cdb1444b0c98aeebeea255637ee99a272d83efdebfb7199e2456430b551a989c",
    "NOTICE": "bb99652976dcb76e6a9c3a2f0dffebf0548b3dfabbf5245bc5e522ff84d682f5",
    "README.md": "174e19db28ac9ab201d6ae664d5fca6a6a11a504f189961aff2ef614e3bbc3f9",
    "REPORT.md": "f2e614eaf5724e9a7ee4c5abeed9cd6b37c5ceb3af717d5e72e94947c8b46b1f",
    "REVIEW-ALLOWLIST.md": "bf34bbe83a29691a7949ddb85fb0292636afcb5169830cfe90307ca3a9800399",
    "arxiv/c3-trust-census-public.pdf": "bdc30789488cfef7a9062cfe6085675816a934795b9ab2f11437ea2e1133e6b6",
    "arxiv/c3-trust-census-public.tex": "323bcc38b1187b00511d129ff04ffe40cf2dd720c290989357513b9aacdcb04f",
    "claims.json": "9fd418161311071496ce590d2ba6d1f5a5593b06e5a55a6feeafc75b286e6437",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
    "work/lean/GcyChironCriteriaNegControl.lean": "bed2a78d06422610b3da94dfd709fe2107f43b96b91d2755f5573e7c112833a4",
    "work/lean/GcyChironCriteriaPosControl.lean": "406c3ca97695c268d4eb136215f9dd2a375cb1bd11a74527ea350e6ed4b42a34",
    "work/lean/GcyChironCriteriaWrapper.lean": "cad57fea103f8c6ccaab41930ccf138f29062c648eb5275c21f6640e65c4fdaf",
    "work/lean/GcyChironRobinNegControl.lean": "8b6352597cf2e349b6084571f39d6c272df03cc06d6a753999fd46ca70f3e7e5",
    "work/lean/GcyChironRobinWrapper.lean": "e965cb6e77ebef2da71debe1ca451889d2730efea4b7ac13189a4f63cc8d5819",
    "work/lean/GcyHeckeNegControl.lean": "b76583902a54bf4ada5d027ea664df8f8b0929eea15ee3f2e567edd695c3457b",
    "work/lean/GcyHeckePosControl.lean": "6aa94bd2cab1a3501b0269b0451dc53ba27bbbea3e7317f3fdff35098be447c2",
    "work/lean/GcyHeckeWrapper.lean": "281732f674b27a4e3293a22bde9baff2526df677d15374e16dc5c9a3fd63ad3e",
    "work/lean/GcySuthNegControl.lean": "39080aba184362aeb7449fbbe8adf8d367f429efdbf7914d296e79944729f5ad",
    "work/lean/GcySuthWrapper.lean": "ac4434e9b7f05216703ce521c551c4398c993d9d325ca17bc729ccfca82eeb66",
    "work/logs/nanoda_clean.log": "3ccba860176d431dbf9e82a57d40eb767c13c83a8070c845df81ec24e961a9b9",
    "work/logs/nanoda_planted.log": "515bbe599561c36418e74bc41ae404d788e760890692db2906c0427822fcfa9a",
    "work/logs/neg_control_clean.log": "c8ff97e72ae60e48abd8c0478497585caa3a99879f813f34e2fe76338b43fd4d",
    "work/logs/r32_controls.log": "e6ee6cd37f7ffcbccc047900aa5014057e34143753f2d5d0e5dc2d7ce0d3a850",
    "work/logs/sutherland_challenge.log": "82e8e72787a46695bde5a5a3898c9cc702b2b9b472e6e58c7f05a49b87a353a6",
    "work/logs/v4341_delta.log": "f89cb701e4091e45f8b4b21aaa89043656375f63346ad940a7458972e495067f",
    "work/logs/v435_master.log": "2ae85fdc9bfcbb4ff907b8967d6443d4b5b1865cdc5c99ef42663efd72e7dbba",
    "work/logs/v436_master.log": "403369337771717226b85c6f71c6d9a90548961e577da88857ac8c6035bb7e7e",
    "work/logs/wrapper_census.log": "e58b6019738b8104c0e403db49d14c579116f8c891785d3045165db0083faf6b",
    "work/logs/wsl_replay.log": "9794c248930638cc5ae5acc3c8e2d1604ea1d703445693cbf66842b10058ee18",
    "work/receipts.json": "9227d84b2120ea7fb0294ec1093a43d2d9859fa0197c7a2b7475bb1f01cef0af",
    "work/scan_repos.py": "912c5c5621db170bc0dbdc58aac7d41742bbbb7602da5fa4c831f9c665cd7ef2",
    "work/senamakel_axiom_notes.json": "1ea2f4e9998d9271dcd328d1e8f1623444c27ae7d9ebd82915fe1479101a112f",
    "work/senamakel_nd_cones.json": "f623bb630ead25752cf06289fe4b0ce4f22348c54146d0c4aea2984915765559",
    "work/senamakel_subprojects.json": "96b6f121fb40b2fc981a69538eb3386afc4abb52a4bc55495265afb7223da150",
    "work/source_facts.json": "fac8589c7658d2a4192ac005d6f0530faad9185dd0ddef2c78366bee4a209482",
    "work/statements_extracted.json": "7caa59bc8e1c06544208cdaa6133a4d107a8793fe86bb70fb317ce3fc92a4173",
    "work/static_pins.json": "b2f10f74d628947638450d06707b742028979480c049f2f4538f2b93e198f030",
}


def verify_pinned_file_bytes(
    tree_snap,
    pinned_map=PINNED_FILE_SHA256,
    *,
    expected_dirs=PINNED_DIRS,
    enforce_byte_pins=True,
    enforce_symlink_and_nonregular_guard=True,
    enforce_dir_inventory=True,
    enforce_hardlink_guard=True,
):
    """Verify hardcoded trust-root SHA-256 byte pins, exact dir inventory, st_nlink==1, and symlink/non-regular guard pre-import (B13-R7/R9)."""
    if not enforce_byte_pins and not enforce_symlink_and_nonregular_guard and not enforce_dir_inventory and not enforce_hardlink_guard:
        return True, "all pre-import checks disabled (R2 kill-test)"
    actual_dirs = set()
    actual_keys = set()
    for rel, meta in sorted(tree_snap.items()):
        kind = meta[0]
        if kind == "PYCACHE_DIR":
            if enforce_dir_inventory:
                return False, f"pinned byte check: __pycache__ directory prohibited: {meta[1]}"
            continue
        if kind == "DIR":
            actual_dirs.add(meta[1])
            continue
        if kind in ("SYMLINK", "SYMLINK_FILE", "SYMLINK_DIR"):
            if enforce_symlink_and_nonregular_guard:
                return False, f"pinned byte check: symlink prohibited ({kind}): {rel}"
            continue
        if kind == "NONREGULAR":
            if enforce_symlink_and_nonregular_guard:
                return False, f"pinned byte check: non-regular filesystem object prohibited ({meta[1]}): {rel}"
            continue
        if kind == "HARDLINK":
            if enforce_hardlink_guard:
                return False, f"pinned byte check: multiply-linked regular file prohibited (st_nlink={meta[1]}): {rel}"
            continue
        if rel.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/"):
            return False, f"pinned byte check: bytecode artifact prohibited: {rel}"
        if rel in ("SHA256SUMS.txt", "scripts/verify_receipts.py"):
            continue
        actual_keys.add(rel)
    if enforce_dir_inventory:
        exp_d = set(expected_dirs)
        if actual_dirs != exp_d:
            return False, f"pinned byte check: directory inventory mismatch missing={sorted(exp_d - actual_dirs)} extra={sorted(actual_dirs - exp_d)}"
    if not enforce_byte_pins:
        return True, "byte-pin check disabled (R2 kill-test)"
    exp_keys = set(pinned_map.keys())
    missing = sorted(exp_keys - actual_keys)
    extra = sorted(actual_keys - exp_keys)
    if missing:
        return False, f"pinned byte check: missing pinned file(s): {missing}"
    if extra:
        return False, f"pinned byte check: unexpected extra file(s): {extra}"
    for rel, exp_sha in sorted(pinned_map.items()):
        got_sha = tree_snap[rel][1]
        if got_sha != exp_sha:
            return False, f"pinned byte-digest mismatch for {rel}: got {got_sha} expected {exp_sha}"
    return True, f"{len(pinned_map)}/{len(pinned_map)} non-self payload files byte-pinned before module import"


gc = None
gr = None
sr = None


def _load_authenticated_module(mod_name, rel_path):
    """Load an authenticated package module strictly by file location without mutating sys.path (B13-R11)."""
    full_path = os.path.join(ROOT, rel_path)
    spec = importlib.util.spec_from_file_location(mod_name, full_path)
    if spec is None or spec.loader is None:
        fail("Stage 0 Bootstrap", f"cannot create module spec for {rel_path}")
        raise SystemExit(1)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def _import_verified_package_modules():
    """Import bundled helper modules via spec_from_file_location ONLY after trust-root byte pins pass (B13-R7/R11)."""
    global gc, gr, sr
    gc = _load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
    gr = _load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")
    sr = _load_authenticated_module("scan_repos", "work/scan_repos.py")

EXPECTED_FILES = (
    "CITATION.cff",
    "FINDINGS-CLOSURE.md",
    "LEDGER.json",
    "LEDGER.md",
    "LICENSE",
    "NOTICE",
    "README.md",
    "REPORT.md",
    "REVIEW-ALLOWLIST.md",
    "arxiv/c3-trust-census-public.pdf",
    "arxiv/c3-trust-census-public.tex",
    "claims.json",
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "scripts/verify_receipts.py",
    "work/lean/GcyChironCriteriaNegControl.lean",
    "work/lean/GcyChironCriteriaPosControl.lean",
    "work/lean/GcyChironCriteriaWrapper.lean",
    "work/lean/GcyChironRobinNegControl.lean",
    "work/lean/GcyChironRobinWrapper.lean",
    "work/lean/GcyHeckeNegControl.lean",
    "work/lean/GcyHeckePosControl.lean",
    "work/lean/GcyHeckeWrapper.lean",
    "work/lean/GcySuthNegControl.lean",
    "work/lean/GcySuthWrapper.lean",
    "work/logs/nanoda_clean.log",
    "work/logs/nanoda_planted.log",
    "work/logs/neg_control_clean.log",
    "work/logs/r32_controls.log",
    "work/logs/sutherland_challenge.log",
    "work/logs/v4341_delta.log",
    "work/logs/v435_master.log",
    "work/logs/v436_master.log",
    "work/logs/wrapper_census.log",
    "work/logs/wsl_replay.log",
    "work/receipts.json",
    "work/scan_repos.py",
    "work/senamakel_axiom_notes.json",
    "work/senamakel_nd_cones.json",
    "work/senamakel_subprojects.json",
    "work/source_facts.json",
    "work/statements_extracted.json",
    "work/static_pins.json",
)

LOCAL_MARKERS = (
    "d" + ":\\",
    "d" + ":/",
    "c:" + "\\",
    "c:" + "/",
    "fi" + "le:///",
    "/ho" + "me/",
    "/ro" + "ot/",
    "/mn" + "t/",
    "/us" + "ers/",
    "/tm" + "p/",
    "sonny" + "justcheckin",
)
LOCAL_PATH_RE = re.compile(
    r"(?<![a-zA-Z])[A-Za-z]:[/\\]|" + "fi" + "le:///|" + "/ho" + "me/|" + "Sonny" + "JustCheckin"
)
ALLOWED_EMAILS = frozenset({"sonny@gocheckyourself.org"})
CLAY_DISALLOWED_RE = re.compile(r"\b(" + "|".join(["acc" + "epted", "set" + "tled"]) + r")\b", re.IGNORECASE)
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
DISALLOWED_WRAPPER_RE = re.compile(
    r"\b(sorry|axiom|opaque|unsafe|native_decide|implemented_by|extern|ofReduceBool|trustCompiler)\b"
)

EXPECTED_ROW_KEYS = (
    "row_id",
    "repo",
    "url",
    "attribution",
    "commit_sha",
    "tree_sha",
    "commit_date",
    "toolchain",
    "mathlib_rev",
    "rh_grh_input",
    "theorem_targets",
    "cited_paper_vs_lean",
    "trust_level",
    "static_scan",
    "replay_status",
    "kernel_verdicts",
)
REPLAYED_KERNEL_ONLY_IDS = frozenset({
    "chiron-hecke-bridge",
    "sutherland-schoenfeld-rh-lean",
    "chiron-rh-criteria-on-grh",
    "chiron-robin-lagarias-on-grh",
})
REPLAYED_COMPILER_TRUST_IDS = frozenset({
    "senamakel-erdos-985",
})
CANONICAL_MANIFEST_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\r\n]+)$")

EXPECTED_CLAIM_IDS = (
    "C3-CLAY-CONTEXT",
    "C3-HYPOTHESIS-FRAMING",
    "C3-HECKE-BRIDGE-FORMAL",
    "C3-HECKE-BRIDGE-RECEIPTS",
    "C3-SCHOENFELD-SUTHERLAND-FORMAL",
    "C3-SCHOENFELD-SUTHERLAND-RECEIPTS",
    "C3-CHIRON-CRITERIA-FORMAL",
    "C3-CHIRON-CRITERIA-RECEIPTS",
    "C3-CHIRON-ROBIN-FORMAL",
    "C3-CHIRON-ROBIN-RECEIPTS",
    "C3-ERDOS-985",
    "C3-SENAMAKEL-STATIC",
    "C3-LITERATURE-SCOPE",
    "C3-OPEN-BOUNDARIES",
)

REPO_PIN_SPECS = {
    "chatandbuild-conjectures": {
        "notice_pat": r"ChatAndBuild/conjectures\s*\(commit\s+(?P<head>[0-9a-f]{40})\)",
        "report_pat": r"ChatAndBuild/conjectures`\*\*.*?`HEAD=(?P<head>[0-9a-f]{40})`,\s*`TREE=(?P<tree>[0-9a-f]{40})`",
        "ledger_md_pat": r"\| `chatandbuild-conjectures` \| `(?P<head>[0-9a-f]{12})` \| `(?P<tree>[0-9a-f]{12})` \|",
        "tex_pat": r"\\code\{ChatAndBuild/conjectures\} & \\code\{(?P<head>[0-9a-f]{12})\}",
    },
    "chiron-rh-lab-public": {
        "notice_pat": r"ChironTheCentaur/rh-lab-public\s*\(commit\s+(?P<head>[0-9a-f]{40})\)",
        "report_pat": r"ChironTheCentaur/rh-lab-public`\*\*.*?`HEAD=(?P<head>[0-9a-f]{40})`,\s*`TREE=(?P<tree>[0-9a-f]{40})`",
        "ledger_md_pat": r"\| `chiron-rh-lab-public` \| `(?P<head>[0-9a-f]{12})` \| `(?P<tree>[0-9a-f]{12})` \|",
        "tex_pat": r"\\code\{ChironTheCentaur/rh-lab-public\} & \\code\{(?P<head>[0-9a-f]{12})\}",
    },
    "chiron-rh-lab-rh-criteria-on-grh": {
        "notice_pat": r"ChironTheCentaur/rh-lab-rh-criteria-on-grh\s*\(commit\s+(?P<head>[0-9a-f]{40})\)",
        "report_pat": r"ChironTheCentaur/rh-lab-rh-criteria-on-grh`\*\*.*?`HEAD=(?P<head>[0-9a-f]{40})`,\s*`TREE=(?P<tree>[0-9a-f]{40})`",
        "ledger_md_pat": r"\| `chiron-rh-lab-rh-criteria-on-grh` \| `(?P<head>[0-9a-f]{12})` \| `(?P<tree>[0-9a-f]{12})` \|",
        "tex_pat": r"\\code\{Chiron\.\.\./rh-lab-rh-criteria-on-grh\} & \\code\{(?P<head>[0-9a-f]{12})\}",
    },
    "chiron-rh-lab-robin-lagarias-on-grh": {
        "notice_pat": r"ChironTheCentaur/rh-lab-robin-lagarias-on-grh\s*\(commit\s+(?P<head>[0-9a-f]{40})\)",
        "report_pat": r"ChironTheCentaur/rh-lab-robin-lagarias-on-grh`\*\*.*?`HEAD=(?P<head>[0-9a-f]{40})`,\s*`TREE=(?P<tree>[0-9a-f]{40})`",
        "ledger_md_pat": r"\| `chiron-rh-lab-robin-lagarias-on-grh` \| `(?P<head>[0-9a-f]{12})` \| `(?P<tree>[0-9a-f]{12})` \|",
        "tex_pat": r"\\code\{Chiron\.\.\./rh-lab-robin-lagarias-on-grh\} & \\code\{(?P<head>[0-9a-f]{12})\}",
    },
    "senamakel-conjectures-lean": {
        "notice_pat": r"senamakel/conjectures-lean\s*\(commit\s+(?P<head>[0-9a-f]{40})\)",
        "report_pat": r"senamakel/conjectures-lean`\*\*.*?`HEAD=(?P<head>[0-9a-f]{40})`,\s*`TREE=(?P<tree>[0-9a-f]{40})`",
        "ledger_md_pat": r"\| `senamakel-conjectures-lean` \| `(?P<head>[0-9a-f]{12})` \| `(?P<tree>[0-9a-f]{12})` \|",
        "tex_pat": r"\\code\{senamakel/conjectures-lean\} & \\code\{(?P<head>[0-9a-f]{12})\}",
    },
    "sutherland-schoenfeld-rh-lean": {
        "notice_pat": r"AndrewVSutherland/schoenfeld-rh-lean\s*\(commit\s+(?P<head>[0-9a-f]{40})\)",
        "report_pat": r"AndrewVSutherland/schoenfeld-rh-lean`\*\*.*?`HEAD=(?P<head>[0-9a-f]{40})`,\s*`TREE=(?P<tree>[0-9a-f]{40})`",
        "ledger_md_pat": r"\| `sutherland-schoenfeld-rh-lean` \| `(?P<head>[0-9a-f]{12})` \| `(?P<tree>[0-9a-f]{12})` \|",
        "tex_pat": r"\\code\{AndrewVSutherland/schoenfeld-rh-lean\} & \\code\{(?P<head>[0-9a-f]{12})\}",
    },
}


def fail(stage, msg):
    print(f"  [{stage}] FAIL: {msg}")
    return False


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_obj(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, ensure_ascii=False).encode("utf-8")).hexdigest()


def snapshot_tree(root):
    """Walk package tree downward via os.lstat without following links; record dirs, __pycache__, symlinks, non-regulars, hardlinks, and file hashes (B13-R9)."""
    snap = {}
    for dp, dns, fns in os.walk(root, followlinks=False):
        dns[:] = sorted(dns)
        kept_dns = []
        for dn in dns:
            full = os.path.join(dp, dn)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            st = os.lstat(full)
            mode = st.st_mode
            if stat.S_ISLNK(mode) or os.path.islink(full):
                snap[rel] = ("SYMLINK_DIR", "")
            elif not stat.S_ISDIR(mode):
                snap[rel] = ("NONREGULAR", oct(stat.S_IFMT(mode)))
            elif dn == "__pycache__":
                snap["DIR:" + rel] = ("PYCACHE_DIR", rel)
                kept_dns.append(dn)
            else:
                snap["DIR:" + rel] = ("DIR", rel)
                kept_dns.append(dn)
        dns[:] = kept_dns
        for fn in sorted(fns):
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            st = os.lstat(full)
            mode = st.st_mode
            if stat.S_ISLNK(mode) or os.path.islink(full):
                snap[rel] = ("SYMLINK_FILE", "")
            elif not stat.S_ISREG(mode):
                snap[rel] = ("NONREGULAR", oct(stat.S_IFMT(mode)))
            elif st.st_nlink != 1:
                snap[rel] = ("HARDLINK", str(st.st_nlink))
            else:
                with open(full, "rb") as fh:
                    raw = fh.read()
                snap[rel] = (len(raw), sha256_bytes(raw))
    return snap


def check_manifest_integrity(
    sums_text,
    tree_files,
    *,
    expected_files=EXPECTED_FILES,
    expected_dirs=PINNED_DIRS,
    enforce_bytecode_guard=True,
    enforce_symlink_and_nonregular_guard=True,
    enforce_dir_inventory=True,
    enforce_hardlink_guard=True,
    enforce_manifest_grammar=True,
):
    listed = {}
    if enforce_manifest_grammar:
        if "\r" in sums_text:
            return False, "manifest grammar violation: CR/CRLF line ending prohibited in SHA256SUMS.txt", {}
        if not sums_text or not sums_text.endswith("\n"):
            return False, "manifest grammar violation: SHA256SUMS.txt must be non-empty and end with LF", {}
        raw_lines = sums_text[:-1].split("\n")
        prev_rel = None
        for idx, raw_line in enumerate(raw_lines, 1):
            if not raw_line:
                return False, f"manifest grammar violation: blank line at line {idx} in SHA256SUMS.txt", {}
            m = CANONICAL_MANIFEST_LINE_RE.fullmatch(raw_line)
            if not m:
                return False, f"manifest grammar violation at line {idx}: expected '<64 lowercase hex>  <path>', got {raw_line!r}", {}
            digest, rel = m.group(1), m.group(2)
            if rel.startswith(("./", "/", "*", " ", "\t")) or "\t" in rel or rel != rel.rstrip(" \t"):
                return False, f"manifest grammar violation at line {idx}: non-canonical path {rel!r}", {}
            if rel in listed:
                return False, f"manifest grammar violation: duplicate entry in SHA256SUMS.txt: {rel}", {}
            if prev_rel is not None and rel <= prev_rel:
                return False, f"manifest grammar violation: SHA256SUMS.txt not strictly sorted at {rel!r} after {prev_rel!r}", {}
            prev_rel = rel
            listed[rel] = digest
    else:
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
            if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
                return False, f"invalid SHA-256 hex for {rel}: {digest}", {}
            listed[rel] = digest

    actual_dirs = set()
    regular_files = {}
    for rel, meta in sorted(tree_files.items()):
        kind = meta[0]
        if kind == "PYCACHE_DIR":
            if enforce_dir_inventory:
                return False, f"__pycache__ directory prohibited in bundle: {meta[1]}", {}
            continue
        if kind == "DIR":
            actual_dirs.add(meta[1])
            continue
        if kind in ("SYMLINK", "SYMLINK_FILE", "SYMLINK_DIR"):
            if enforce_symlink_and_nonregular_guard:
                return False, f"symlink prohibited in bundle ({kind}): {rel}", {}
            continue
        if kind == "NONREGULAR":
            if enforce_symlink_and_nonregular_guard:
                return False, f"non-regular filesystem object prohibited in bundle ({meta[1]}): {rel}", {}
            continue
        if kind == "HARDLINK":
            if enforce_hardlink_guard:
                return False, f"multiply-linked regular file prohibited in bundle (st_nlink={meta[1]}): {rel}", {}
            continue
        if enforce_bytecode_guard and (rel.endswith((".pyc", ".pyo")) or "__pycache__" in rel.split("/")):
            return False, f"bytecode artifact prohibited in bundle: {rel}", {}
        regular_files[rel] = meta
    if enforce_dir_inventory:
        exp_d = set(expected_dirs)
        if actual_dirs != exp_d:
            return False, f"directory inventory mismatch: missing={sorted(exp_d - actual_dirs)} extra={sorted(actual_dirs - exp_d)}", {}

    for rel, meta in sorted(regular_files.items()):
        if rel == "SHA256SUMS.txt":
            continue
        if rel not in listed:
            return False, f"unlisted file in bundle: {rel}", {}
        if meta[1] != listed[rel]:
            return False, f"SHA-256 mismatch for {rel}: got {meta[1]} expected {listed[rel]}", {}

    for rel in sorted(listed):
        if rel not in regular_files:
            return False, f"listed file missing on disk: {rel}", {}

    inv_errs = gr.check_exact_file_inventory(
        regular_files.keys(),
        expected_files,
        excluded=("SHA256SUMS.txt",),
        reject_pycache=enforce_bytecode_guard,
        label="bundle_inventory",
    )
    if inv_errs:
        return False, "; ".join(inv_errs), {}

    return (
        True,
        f"{len(listed)}/{len(expected_files)} sealed files, exact inventory, zero symlinks (files/dirs), zero non-regular objects, zero duplicates, zero unlisted files",
        listed,
    )


def read_text(rel):
    with open(os.path.join(ROOT, rel), "r", encoding="utf-8", errors="replace") as fh:
        return fh.read()


def read_bytes(rel):
    with open(os.path.join(ROOT, rel), "rb") as fh:
        return fh.read()


def _is_hex40(val):
    return isinstance(val, str) and len(val) == 40 and all(c in "0123456789abcdef" for c in val)


def extract_ordered_sections(txt, markers, *, label="log"):
    """Validate exact uniqueness, strictly increasing order, and full `=== ... ===` header inventory (C3-R12-03)."""
    if not markers:
        return None, None, f"{label}: empty marker specification"

    lines = txt.splitlines()
    marker_set = set(markers)
    actual_headers = [ln.strip() for ln in lines if ln.strip().startswith("=== ") and ln.strip().endswith(" ===")]
    unexpected_headers = [h for h in actual_headers if h not in marker_set]
    if unexpected_headers:
        return None, None, f"{label}: unexpected section header(s): {unexpected_headers}"

    positions = []
    for m in markers:
        idx_hits = [i for i, ln in enumerate(lines) if ln.strip() == m]
        if not idx_hits:
            return None, None, f"{label}: missing required section marker {m!r}"
        if len(idx_hits) > 1:
            return None, None, f"{label}: duplicate section marker {m!r} (found {len(idx_hits)} occurrences)"
        positions.append(idx_hits[0])

    for k in range(len(positions) - 1):
        if positions[k] >= positions[k + 1]:
            return (
                None,
                None,
                f"{label}: out-of-order section markers ({markers[k]!r} at line {positions[k] + 1} "
                f">= {markers[k + 1]!r} at line {positions[k + 1] + 1})",
            )

    preamble = "\n".join(lines[: positions[0]])
    sections = {}
    for k, m in enumerate(markers):
        start = positions[k] + 1
        end = positions[k + 1] if (k + 1 < len(positions)) else len(lines)
        sections[m] = "\n".join(lines[start:end])

    return preamble, sections, None


def verify_positive_control_section(sec_text, rc_field, *, label="pos_control"):
    """Structured singleton parser for positive-control sections (C3-R12-02)."""
    parsed, kv_errs = gr.parse_kv_receipt(
        sec_text,
        required_keys=(rc_field,),
        allowed_keys=(rc_field,),
        label=label,
    )
    if kv_errs:
        return kv_errs
    rc_errs = gr.require_singleton_rc(sec_text, rc_field, 0, label=label)
    if rc_errs:
        return rc_errs
    if re.search(r"\b(?:error|warning|failed|sorry)\b", sec_text, re.IGNORECASE):
        return [f"{label}: unexpected diagnostic token in positive-control section"]
    non_empty = [ln.strip() for ln in sec_text.splitlines() if ln.strip()]
    if non_empty != [f"{rc_field}=0"]:
        return [f"{label}: unexpected line(s) in positive-control section: {non_empty!r}"]
    return []


def check_notice_attribution(notice_txt, pins):
    required_blocks = (
        ("ChironTheCentaur (Sky)", r"ChironTheCentaur \(Sky\), Apache License 2\.0:"),
        ("Andrew V. Sutherland", r"Andrew V\. Sutherland, Apache License 2\.0:"),
        ("senamakel and ChatAndBuild", r"senamakel and ChatAndBuild, GPL-3\.0:"),
        ("PrimeNumberTheoremAnd", r"AlexKontorovich/PrimeNumberTheoremAnd \(a4fb6989b07e\)"),
        ("riemann-hypothesis", r"leanprover-community/riemann-hypothesis \(507a75d91d"),
    )
    for label, pat in required_blocks:
        if not re.search(pat, notice_txt):
            return False, f"NOTICE missing bound attribution block: {label}"
    for repo, spec in REPO_PIN_SPECS.items():
        m = re.search(spec["notice_pat"], notice_txt)
        if not m or m.group("head") != pins[repo]["head"]:
            return False, f"NOTICE provenance binding mismatch for {repo}"
    return True, "NOTICE repo/commit attributions bound"


def _check_fingerprint_map(actual_map, expected_map, *, label):
    if not isinstance(expected_map, dict):
        return f"{label}: missing fingerprint mapping in receipts.json"
    key_errs = gc.check_receipt_set(list(actual_map.keys()), list(expected_map.keys()), label=f"{label}.keys")
    if key_errs:
        return "; ".join(key_errs)
    for k in sorted(actual_map.keys()):
        exp = str(expected_map[k]).strip().lower()
        if not gr.HEX64_RE.fullmatch(exp):
            return f"{label}[{k}]: invalid 64-hex fingerprint {expected_map[k]!r}"
        got = sha256_obj(actual_map[k])
        if got != exp:
            return f"{label}[{k}]: semantic fingerprint mismatch (got {got}, expected {exp})"
    return None


def check_ledger_and_census(
    ledger,
    pins,
    nd_cones,
    subp,
    ax_notes,
    source_facts,
    pin_docs,
    manifest,
    receipts,
):
    rows = ledger.get("rows", [])
    expected_row_ids = manifest["receipts"]["ledger_rows"]["expected_ids"]
    actual_row_ids = [r.get("row_id") for r in rows]
    rec_errs = gc.check_receipt_set(actual_row_ids, expected_row_ids, label="LEDGER.json.rows")
    if rec_errs:
        return False, "; ".join(rec_errs)

    led_pins = ledger.get("pins", {})
    if set(led_pins.keys()) != set(pins.keys()) or len(pins) != 6:
        return False, f"provenance pin mismatch: repo key set differs ({sorted(led_pins.keys())} vs {sorted(pins.keys())})"

    # Cross-check LEDGER.json.pins against work/static_pins.json (every field)
    for repo in sorted(pins.keys()):
        lp = led_pins[repo]
        sp = pins[repo]
        sa_r = sp.get("scan_all", {})
        if lp.get("url") != sp.get("url") or lp.get("commit_date") != sp.get("commit_date"):
            return False, f"LEDGER.json pins[{repo}] url/commit_date mismatch vs static_pins.json"
        if lp.get("files") != sa_r.get("file_count") or lp.get("lines") != sa_r.get("total_lines"):
            return False, f"LEDGER.json pins[{repo}] files/lines mismatch vs static_pins.json"
        if lp.get("counts") != sa_r.get("counts"):
            return False, f"LEDGER.json pins[{repo}] counts mismatch vs static_pins.json"

    # Validate all 40 rows' required fields, repo pin parity, and static-vs-replay classification discipline
    row_map = {}
    for idx, row in enumerate(rows):
        rid = row.get("row_id")
        for key in EXPECTED_ROW_KEYS:
            if key not in row or row[key] is None or (isinstance(row[key], str) and not row[key].strip()):
                return False, f"LEDGER.json row[{idx}] ({rid}) missing non-empty field {key!r}"
        repo_disp = row["repo"]
        if repo_disp.startswith("ChironTheCentaur/rh-lab-public"):
            repo_key = "chiron-rh-lab-public"
        elif repo_disp.startswith("AndrewVSutherland/schoenfeld-rh-lean"):
            repo_key = "sutherland-schoenfeld-rh-lean"
        elif repo_disp.startswith("ChironTheCentaur/rh-lab-rh-criteria-on-grh"):
            repo_key = "chiron-rh-lab-rh-criteria-on-grh"
        elif repo_disp.startswith("ChironTheCentaur/rh-lab-robin-lagarias-on-grh"):
            repo_key = "chiron-rh-lab-robin-lagarias-on-grh"
        elif repo_disp.startswith("senamakel/conjectures-lean"):
            repo_key = "senamakel-conjectures-lean"
        else:
            return False, f"LEDGER.json row {rid} references unknown repo {repo_disp!r}"
        if row["commit_sha"] != led_pins[repo_key]["head"] or row["tree_sha"] != led_pins[repo_key]["tree"]:
            return False, f"LEDGER.json row {rid} commit/tree SHA mismatch vs pins[{repo_key}]"
        tl = str(row["trust_level"])
        if rid not in REPLAYED_KERNEL_ONLY_IDS and "kernel-only" in tl.lower():
            return False, f"classification violation: unreplayed row {rid!r} uses 'kernel-only' in trust_level ({tl!r})"
        if rid not in REPLAYED_COMPILER_TRUST_IDS and "compiler trust" in tl.lower():
            return False, f"classification violation (C3-R15-03): unbuilt row {rid!r} uses 'compiler trust' in trust_level ({tl!r})"
        row_map[rid] = row

    if not str(row_map["senamakel-erdos-985"]["replay_status"]).startswith("COMPUTED / REPLAYED"):
        return False, "senamakel-erdos-985 must be tagged COMPUTED / REPLAYED"
    if "GcySuthWrapper RC=0 checks query wrapper only" not in str(row_map["sutherland-schoenfeld-rh-lean"]["replay_status"]):
        return False, "sutherland-schoenfeld-rh-lean must note GcySuthWrapper RC=0 checks query wrapper only"

    # Parse LEDGER.md Section 4 table and enforce 1-to-1 row_id, trust_level, AND replay_status parity (C3-R12-01)
    ledger_md = pin_docs["LEDGER.md"]
    sec4_idx = ledger_md.find("## 4. Unified Theorem-Family Ledger")
    if sec4_idx == -1:
        return False, "LEDGER.md missing Section 4 heading"
    md_rows = {}
    for line in ledger_md[sec4_idx:].splitlines():
        sline = line.strip()
        if sline.startswith("| `") and sline.endswith("|"):
            cols = [c.strip() for c in sline[1:-1].split(" | ")]
            if len(cols) != 7:
                return False, f"LEDGER.md Section 4 malformed row (expected 7 cols, got {len(cols)}): {sline[:80]!r}"
            md_rid = cols[0].strip("`").strip()
            if md_rid in md_rows:
                return False, f"LEDGER.md duplicate row_id in Section 4 table: {md_rid!r}"
            md_rows[md_rid] = {
                "trust_level": cols[5],
                "replay_status": cols[6],
            }
    md_errs = gc.check_receipt_set(list(md_rows.keys()), expected_row_ids, label="LEDGER.md.table")
    if md_errs:
        return False, "; ".join(md_errs)
    for rid, md_rec in md_rows.items():
        if rid not in REPLAYED_KERNEL_ONLY_IDS and "kernel-only" in md_rec["trust_level"].lower():
            return False, f"classification violation in LEDGER.md: unreplayed row {rid!r} uses 'kernel-only'"
        if rid not in REPLAYED_COMPILER_TRUST_IDS and "compiler trust" in md_rec["trust_level"].lower():
            return False, f"classification violation in LEDGER.md (C3-R15-03): unbuilt row {rid!r} uses 'compiler trust'"
        if md_rec["trust_level"] != row_map[rid]["trust_level"]:
            return False, f"LEDGER.md vs LEDGER.json trust_level mismatch for {rid!r}"
        if md_rec["replay_status"] != row_map[rid]["replay_status"]:
            return (
                False,
                f"LEDGER.md vs LEDGER.json replay_status mismatch for {rid!r}: "
                f"{md_rec['replay_status']!r} vs {row_map[rid]['replay_status']!r}",
            )

    # Derive 10/10/15 categories and recompute 3,783 files directly from per-subproject records (C3-R12-05)
    sena = pins.get("senamakel-conjectures-lean", {})
    subprojs = sena.get("subprojects", {})
    expected_all_42 = manifest["receipts"]["senamakel_all_subprojects"]["expected_ids"]
    sp_errs = gc.check_receipt_set(list(subprojs.keys()), expected_all_42, label="static_pins.subprojects")
    if sp_errs:
        return False, "; ".join(sp_errs)
    sp2_errs = gc.check_receipt_set(list(subp.keys()), expected_all_42, label="senamakel_subprojects.json")
    if sp2_errs:
        return False, "; ".join(sp2_errs)
    axn_errs = gc.check_receipt_set(list(ax_notes.keys()), expected_all_42, label="senamakel_axiom_notes.json")
    if axn_errs:
        return False, "; ".join(axn_errs)

    non_rh = ledger.get("senamakel_non_rh_grh_subprojects", [])
    expected_non_rh = manifest["receipts"]["senamakel_non_rh_grh"]["expected_ids"]
    non_rh_errs = gc.check_receipt_set(non_rh, expected_non_rh, label="senamakel_non_rh_grh")
    if non_rh_errs:
        return False, "; ".join(non_rh_errs)
    non_rh_set = set(non_rh)

    # Sum all 42 subprojects' scan counts and recompute native_decide file counts
    sum_files = 0
    sum_lines = 0
    sum_counts = {"sorry": 0, "axiom": 0, "opaque": 0, "native_decide": 0, "partial": 0, "unsafe": 0}
    recomp_nd_files_pins = 0
    recomp_nd_files_subp = 0
    recomp_rh_nd_files = 0
    recomp_nonrh_nd_files = 0
    for sp_name, sp_obj in subprojs.items():
        sc = sp_obj.get("scan", {})
        sum_files += int(sc.get("file_count", 0))
        sum_lines += int(sc.get("total_lines", 0))
        cdict = sc.get("counts", {})
        for ck in sum_counts:
            sum_counts[ck] += int(cdict.get(ck, 0))
        fwh_nd = int(sc.get("files_with_hits", {}).get("native_decide", -1))
        sub_nd_tot = subp[sp_name].get("native_decide_total")
        sub_nd_files = subp[sp_name].get("native_decide_files_count")
        if sub_nd_tot != cdict.get("native_decide") or sub_nd_files != fwh_nd:
            return (
                False,
                f"per-subproject native_decide parity mismatch for {sp_name!r}: "
                f"static_pins=({cdict.get('native_decide')},{fwh_nd}) vs subprojects=({sub_nd_tot},{sub_nd_files})",
            )
        if sp_name not in non_rh_set:
            exp_ax_own = 627 if sp_name == "robin-rh" else sub_nd_tot
            if ax_notes[sp_name].get("own_nd") != exp_ax_own:
                return False, f"senamakel_axiom_notes.json[{sp_name}] own_nd mismatch ({ax_notes[sp_name].get('own_nd')} vs {exp_ax_own})"
        recomp_nd_files_pins += fwh_nd
        recomp_nd_files_subp += int(sub_nd_files)
        if sp_name in non_rh_set:
            recomp_nonrh_nd_files += int(sub_nd_files)
        else:
            recomp_rh_nd_files += int(sub_nd_files)

    sa = sena.get("scan_all", {})
    if sum_files != 6501 or sum_lines != 398604:
        return False, f"subprojects scan sum mismatch: files {sum_files} != 6501, lines {sum_lines} != 398604"
    if sa.get("file_count") != 6527 or sa.get("total_lines") != 408560:
        return False, f"unexpected senamakel scan_all file/line totals: {sa.get('file_count')}/{sa.get('total_lines')}"
    if sum_counts != sa.get("counts"):
        return False, f"static_pins scan_all count sum mismatch: {sum_counts} vs {sa.get('counts')}"
    expected_counts = {"sorry": 0, "axiom": 0, "opaque": 0, "native_decide": 4051, "partial": 1, "unsafe": 0}
    if sum_counts != expected_counts:
        return False, f"unexpected senamakel static counts: {sum_counts}"
    if (
        recomp_nd_files_pins != 3783
        or recomp_nd_files_subp != 3783
        or recomp_rh_nd_files != 3778
        or recomp_nonrh_nd_files != 5
        or sa.get("files_with_hits", {}).get("native_decide") != 3783
    ):
        return (
            False,
            f"recomputed native_decide file count mismatch: pins={recomp_nd_files_pins}, "
            f"subp={recomp_nd_files_subp} (rh={recomp_rh_nd_files}+nonrh={recomp_nonrh_nd_files})",
        )

    # Reconstruct 10 / 10 / 15 from senamakel_nd_cones.json
    rh_grh_35 = sorted(set(expected_all_42) - non_rh_set)
    derived_ko = []
    derived_zi = []
    derived_do = []
    cones_rh_nd_files = 0
    for k in rh_grh_35:
        if k not in nd_cones:
            return False, f"senamakel_nd_cones.json missing RH/GRH subproject {k!r}"
        own_occ = nd_cones[k]["own_nd_occ"]
        own_files = nd_cones[k]["own_nd_files"]
        cone_occ = nd_cones[k]["cone_nd_occ"]
        if own_occ != subp[k]["native_decide_total"] or own_files != subp[k]["native_decide_files_count"]:
            return False, f"senamakel_nd_cones.json[{k}] own_nd mismatch vs senamakel_subprojects.json"
        if ax_notes[k].get("cone_nd") != cone_occ or ax_notes[k].get("cone_sources") != nd_cones[k].get("cone_nd_sources"):
            return False, f"senamakel_axiom_notes.json[{k}] cone_nd/cone_sources mismatch vs senamakel_nd_cones.json"
        cones_rh_nd_files += int(own_files)
        if own_occ == 0 and cone_occ == 0:
            derived_ko.append(k)
        elif own_occ == 0 and cone_occ > 0:
            derived_zi.append(k)
        elif own_occ > 0:
            derived_do.append(k)
        else:
            return False, f"invalid nd_cone entry for {k!r}: own={own_occ}, cone={cone_occ}"

    if cones_rh_nd_files != 3778:
        return False, f"senamakel_nd_cones.json own_nd_files sum mismatch: {cones_rh_nd_files} != 3778"

    # Verify disjointness and exhaustiveness
    set_ko, set_zi, set_do = set(derived_ko), set(derived_zi), set(derived_do)
    if (set_ko & set_zi) or (set_ko & set_do) or (set_zi & set_do):
        return False, "RH/GRH partition is not pairwise disjoint"
    if (set_ko | set_zi | set_do) != set(rh_grh_35) or len(rh_grh_35) != 35:
        return False, "RH/GRH partition is not exhaustive over 35 subprojects"

    nd_b = ledger.get("senamakel_native_decide_breakdown", {})
    if (
        nd_b.get("total_code_native_decide_across_repo") != 4051
        or nd_b.get("total_code_native_decide_files") != recomp_nd_files_subp
    ):
        return False, "unexpected native_decide totals in LEDGER.json"

    ko = nd_b.get("rh_grh_no_local_nd_own_and_cone", [])
    zi = nd_b.get("rh_grh_zero_own_but_imports_nd_modules", [])
    do = nd_b.get("rh_grh_direct_own_nd", [])
    for label, actual_cat, derived_cat, exp_key in (
        ("no_local_nd_10", ko, derived_ko, "senamakel_rh_grh_no_local_nd"),
        ("imports_nd_10", zi, derived_zi, "senamakel_rh_grh_imports_nd"),
        ("direct_nd_15", do, derived_do, "senamakel_rh_grh_direct_nd"),
    ):
        e1 = gc.check_receipt_set(actual_cat, derived_cat, label=f"LEDGER.json.{label}_vs_cones")
        e2 = gc.check_receipt_set(derived_cat, manifest["receipts"][exp_key]["expected_ids"], label=f"cones.{label}_vs_manifest")
        if e1 or e2:
            return False, "; ".join(e1 + e2)

    rh_own_sum = sum(nd_cones[k]["own_nd_occ"] for k in derived_do)
    non_rh_nd_map = nd_b.get("non_rh_grh_own_nd", {})
    non_rh_sum = sum(non_rh_nd_map.values())
    if rh_own_sum != 4044 or non_rh_sum != 7 or (rh_own_sum + non_rh_sum) != sum_counts["native_decide"]:
        return False, f"native_decide partition sum mismatch: {rh_own_sum} + {non_rh_sum} != {sum_counts['native_decide']}"

    # Cross-check work/source_facts.json against LEDGER.json and static_pins.json
    if ledger.get("chatandbuild_submodules") != source_facts.get("chatandbuild_submodules"):
        return False, "LEDGER.json chatandbuild_submodules mismatch vs work/source_facts.json"
    suth_sf = source_facts.get("sutherland_breakdown", {})
    suth_sp = pins.get("sutherland-schoenfeld-rh-lean", {})
    if (
        suth_sf.get("nonvendor_files", -1) + suth_sf.get("vendor_files", -1) != suth_sp.get("scan_all", {}).get("file_count")
        or suth_sf.get("nonvendor_lines", -1) + suth_sf.get("vendor_lines", -1) != suth_sp.get("scan_all", {}).get("total_lines")
    ):
        return False, "work/source_facts.json sutherland_breakdown mismatch vs work/static_pins.json"

    # Verify per-record canonical semantic fingerprints in work/receipts.json
    cfp = receipts.get("census_fingerprints", {})
    for fp_label, actual_obj, exp_key in (
        ("census_fingerprints.static_pins", pins, "static_pins"),
        ("census_fingerprints.senamakel_subprojects", subp, "senamakel_subprojects"),
        ("census_fingerprints.senamakel_nd_cones", nd_cones, "senamakel_nd_cones"),
        ("census_fingerprints.senamakel_axiom_notes", ax_notes, "senamakel_axiom_notes"),
        ("census_fingerprints.source_facts", source_facts, "source_facts"),
        ("census_fingerprints.ledger_rows", row_map, "ledger_rows"),
        (
            "census_fingerprints.ledger_sections",
            {k: ledger[k] for k in ledger if k != "rows"},
            "ledger_sections",
        ),
    ):
        fp_err = _check_fingerprint_map(actual_obj, cfp.get(exp_key), label=fp_label)
        if fp_err:
            return False, fp_err

    # Bound per-repo provenance pin cross-checks across REPORT.md, LEDGER.md, NOTICE, and .tex
    report_md = pin_docs["REPORT.md"]
    notice_txt = pin_docs["NOTICE"]
    tex_txt = pin_docs["arxiv/c3-trust-census-public.tex"]
    for repo in sorted(pins.keys()):
        lp = led_pins[repo]
        sp = pins[repo]
        head = lp.get("head")
        tree = lp.get("tree")
        if not _is_hex40(head) or not _is_hex40(tree):
            return False, f"provenance pin mismatch for {repo}: malformed head/tree"
        if sp.get("head") != head or sp.get("tree") != tree:
            return False, f"provenance pin mismatch for {repo}: LEDGER.json vs work/static_pins.json"
        spec = REPO_PIN_SPECS[repo]
        m_rep = re.search(spec["report_pat"], report_md)
        if not m_rep or m_rep.group("head") != head or m_rep.group("tree") != tree:
            return False, f"provenance pin mismatch for {repo}: REPORT.md entry mismatch"
        m_lmd = re.search(spec["ledger_md_pat"], ledger_md)
        if not m_lmd or m_lmd.group("head") != head[:12] or m_lmd.group("tree") != tree[:12]:
            return False, f"provenance pin mismatch for {repo}: LEDGER.md row mismatch"
        m_not = re.search(spec["notice_pat"], notice_txt)
        if not m_not or m_not.group("head") != head:
            return False, f"provenance pin mismatch for {repo}: NOTICE entry mismatch"
        m_tex = re.search(spec["tex_pat"], tex_txt)
        if not m_tex or m_tex.group("head") != head[:12]:
            return False, f"provenance pin mismatch for {repo}: TeX table row mismatch"

    diff_files = sa.get("file_count") - sum_files
    diff_lines = sa.get("total_lines") - sum_lines
    if diff_files != 26 or diff_lines != 9956:
        return False, f"unexpected repo-vs-subprojects difference: diff_files={diff_files}, diff_lines={diff_lines}"

    return (
        True,
        "40 distinct ledger rows validated (trust_level + replay_status 1-to-1, C3-R15-03 unbuilt guard), 6/6 repo pins bound, "
        f"senamakel repo totals ({sa.get('file_count'):,} files, {sa.get('total_lines'):,} lines) vs "
        f"42-subproject sums ({sum_files:,} files, {sum_lines:,} lines; diff: {diff_files} files, {diff_lines:,} lines), "
        "4,051 native_decide = 4,044+7, recomputed 3,783 files = 3,778+5, 35 RH/GRH = 10+10+15 disjoint/exhaustive, census fingerprints verified",
    )


def check_wrapper_source(rel, text):
    no_comments = gc.strip_lean_comments_and_strings(text)
    no_prints = re.sub(r"(?m)^#print axioms\b.*$", "", no_comments)
    no_prints = no_prints.replace("`Lean.ofReduceBool", "").replace("`Lean.trustCompiler", "")
    m = DISALLOWED_WRAPPER_RE.search(no_prints)
    if m:
        return False, f"{rel} contains disallowed token: {m.group(0)}"
    return True, "ok"


def check_lean_scanner_unit_tests():
    """Verify Lean-aware comment/string stripping and token occurrence counting across 9 fixtures."""
    fix1_nested_comments = (
        "/- outer comment\n"
        "   /- nested comment with sorry and axiom and native_decide -/\n"
        "   still inside outer comment: native_decide sorry\n"
        "-/\n"
        "-- line comment: native_decide sorry axiom\n"
        "theorem clean_nested : True := trivial\n"
    )
    r1 = sr.scan_lean_text(fix1_nested_comments, rel="fix1.lean")
    if any(r1["counts"].values()):
        return False, f"scanner unit test failed (nested comments): {r1['counts']}"

    fix2_strings = (
        'def s1 : String := "escaped \\"native_decide\\" and sorry and axiom"\n'
        'def s2 : String := "\\\\" ++ "native_decide"\n'
        'def s3 (a : String) (nd : Nat) : String :=\n'
        '  if a = "._native.native_decide.ax_" then s!"{nd} native_decide" else "axiom"\n'
        "def ch : Char := '\"'\n"
        "def x' : Nat := 1\n"
    )
    r2 = sr.scan_lean_text(fix2_strings, rel="fix2.lean")
    if any(r2["counts"].values()):
        return False, f"scanner unit test failed (string/char literals): {r2['counts']}"

    fix3_two_on_one = (
        "theorem two_on_one : (1 + 1 = 2) /\\ (2 + 2 = 4) := "
        "by constructor; exact (by native_decide); exact (by native_decide)\n"
    )
    r3 = sr.scan_lean_text(fix3_two_on_one, rel="fix3.lean")
    if r3["counts"]["native_decide"] != 2 or r3["matching_lines"]["native_decide"] != 1:
        return False, f"scanner unit test failed (two calls per line): {r3}"

    fix4_chains = (
        "theorem chain_1 : True := by constructor <;> native_decide\n"
        "theorem chain_2 : True := by cases h <;> native_decide <;> native_decide\n"
    )
    r4 = sr.scan_lean_text(fix4_chains, rel="fix4.lean")
    if r4["counts"]["native_decide"] != 3 or r4["matching_lines"]["native_decide"] != 2:
        return False, f"scanner unit test failed (<;> chain): {r4}"

    fix5_real = "theorem real_nd : 1 = 1 := by native_decide\naxiom bad_ax : False\n"
    r5 = sr.scan_lean_text(fix5_real, rel="fix5.lean")
    if r5["counts"]["native_decide"] != 1 or r5["counts"]["axiom"] != 1:
        return False, f"scanner unit test failed (positive token hit): {r5}"

    fix6_interp = (
        'def msg : String := s!"val={(show 1 = 1 from by native_decide)}"\n'
        'def msg2 : String := m!"ok={(by sorry)}"\n'
    )
    r6 = sr.scan_lean_text(fix6_interp, rel="fix6.lean")
    if r6["counts"]["native_decide"] != 1 or r6["counts"]["sorry"] != 1:
        return False, f"scanner unit test failed (interpolated code splice): {r6['counts']}"

    fix7_attr = (
        "@[simp] axiom bad_attr1 : False\n"
        "@[simp]\n"
        "axiom bad_attr2 : False\n"
        "@[inline] opaque bad_op : Nat\n"
        "@[reducible]\n"
        "partial def bad_p : Nat := bad_p\n"
    )
    r7 = sr.scan_lean_text(fix7_attr, rel="fix7.lean")
    if r7["counts"]["axiom"] != 2 or r7["counts"]["opaque"] != 1 or r7["counts"]["partial"] != 1:
        return False, f"scanner unit test failed (attributed declarations): {r7['counts']}"

    fix8_admit = "theorem t_admit : False := by admit\n"
    r8 = sr.scan_lean_text(fix8_admit, rel="fix8.lean")
    if r8["counts"]["admit"] != 1:
        return False, f"scanner unit test failed (admit tactic): {r8['counts']}"

    fix9_raw_and_quoted = (
        'def r_str : String := r#"native_decide sorry axiom admit"#\n'
        "def «native_decide» : Nat := 1\n"
        "def «sorry» : Nat := 2\n"
    )
    r9 = sr.scan_lean_text(fix9_raw_and_quoted, rel="fix9.lean")
    if any(r9["counts"].values()):
        return False, f"scanner unit test failed (raw strings / quoted identifiers): {r9['counts']}"

    return True, "9/9 Lean scanner fixtures passed (nested comments, strings, two-per-line, <;> chains, interpolation, attributed decls, admit, raw strings, quoted identifiers)"


def _check_cone_stats_and_axioms(tid, tobj, log_section, exp_ax, exp_upstream_op=(), *, expected_occurrences=1, check_wrapper_lines=False):
    """Bind receipts.json cone_stats, axioms, and declaration_axioms strictly against a parsed log section."""
    deps = tobj.get("dependencies", {})
    cs = deps.get("cone_stats", {})
    req_cs = (
        f"CONE_STATS total={cs.get('total')} "
        f"ax={cs.get('ax')} (core_mathlib={cs.get('ax')} upstream=0) "
        f"op={cs.get('op')} (core_mathlib={cs.get('op', 0) - cs.get('upstream_op', 0)} "
        f"upstream={cs.get('upstream_op')})"
    )
    req_zero = (
        f"sorryAx={cs.get('sorryAx')} "
        f"Lean.ofReduceBool={cs.get('ofReduceBool')} "
        f"Lean.trustCompiler={cs.get('trustCompiler')}"
    )
    cs_lines = [ln.strip() for ln in log_section.splitlines() if ln.strip().startswith("CONE_STATS ")]
    if len(cs_lines) != expected_occurrences:
        return f"receipts.json[{tid}] expected {expected_occurrences} CONE_STATS line(s), found {len(cs_lines)}"
    for csl in cs_lines:
        if req_cs not in csl or req_zero not in csl:
            return f"receipts.json[{tid}] CONE_STATS line mismatch: {csl!r} vs expected {req_cs!r}"
    if check_wrapper_lines:
        ax_lines = [ln.strip().split("=", 1)[1] for ln in log_section.splitlines() if ln.strip().startswith("CONE_AXIOM_CORE=")]
        ax_errs = gc.check_receipt_set(ax_lines, list(exp_ax), label=f"{tid}.CONE_AXIOM_CORE")
        if ax_errs:
            return "; ".join(ax_errs)
        up_ax_lines = [ln.strip() for ln in log_section.splitlines() if ln.strip().startswith("CONE_AXIOM_UPSTREAM=")]
        if up_ax_lines:
            return f"{tid}: unexpected CONE_AXIOM_UPSTREAM line(s): {up_ax_lines}"
        up_op_lines = [ln.strip().split("=", 1)[1] for ln in log_section.splitlines() if ln.strip().startswith("CONE_OPAQUE_UPSTREAM=")]
        up_op_errs = gc.check_receipt_set(up_op_lines, list(exp_upstream_op), label=f"{tid}.CONE_OPAQUE_UPSTREAM")
        if up_op_errs:
            return "; ".join(up_op_errs)
    if cs.get("sorryAx") != 0 or cs.get("ofReduceBool") != 0 or cs.get("trustCompiler") != 0:
        return f"receipts.json[{tid}] non-zero trust escape in cone_stats: {cs}"
    if sorted(deps.get("axioms", [])) != sorted(exp_ax):
        return f"receipts.json[{tid}] dependencies.axioms mismatch: {deps.get('axioms')}"
    if sorted(deps.get("upstream_opaques", [])) != sorted(exp_upstream_op):
        return f"receipts.json[{tid}] upstream_opaques mismatch: {deps.get('upstream_opaques')}"
    da = tobj.get("declaration_axioms", {})
    if sorted(da.keys()) != sorted(tobj.get("declarations", [])):
        return f"receipts.json[{tid}] declaration_axioms keys mismatch declarations"
    for dname, dax in da.items():
        if sorted(dax) != sorted(exp_ax):
            return f"receipts.json[{tid}] declaration_axioms[{dname}] mismatch: {dax}"
    return None


def _slice_unique_bounds(txt, start_line_prefix, end_line_prefix, *, label):
    lines = txt.splitlines()
    starts = [i for i, ln in enumerate(lines) if ln.strip().startswith(start_line_prefix)]
    if len(starts) != 1:
        return None, f"{label}: expected unique line starting with {start_line_prefix!r}, found {len(starts)}"
    ends = [i for i, ln in enumerate(lines) if i > starts[0] and ln.strip().startswith(end_line_prefix)]
    if not ends:
        return None, f"{label}: missing closing line starting with {end_line_prefix!r}"
    return "\n".join(lines[starts[0] + 1 : ends[0]]), None


def check_replay_logs_and_receipts(logs, receipts, statements, ledger, manifest, pins):
    rec_pin_errs = gr.check_pinned_json_fields(
        receipts,
        {
            "schema": "gcy-c3-target-receipts-v1",
            "bundle_id": BUNDLE_ID,
            "targets.chiron-hecke-bridge.toolchain": "leanprover/lean4:v4.34.1",
            "targets.chiron-hecke-bridge.trust_classification": "kernel-only",
            "targets.chiron-hecke-bridge.negative_control.file": "work/lean/GcyHeckeNegControl.lean",
            "targets.chiron-hecke-bridge.negative_control.positive_control_file": "work/lean/GcyHeckePosControl.lean",
            "targets.chiron-hecke-bridge.negative_control.log_file": "work/logs/r32_controls.log",
            "targets.chiron-hecke-bridge.negative_control.exit_code": 1,
            "targets.chiron-hecke-bridge.negative_control.confounded": False,
            "targets.chiron-hecke-bridge.negative_control.confounder_note": "Unconfounded single-hypothesis control (rebuilt from compiling GcyHeckePosControl.lean with open scoped Classical): positive exits 0 and removing only H fails solely on Tactic 'assumption' failed.",
            "targets.sutherland-schoenfeld-rh-lean.toolchain": "leanprover/lean4:v4.35.0",
            "targets.sutherland-schoenfeld-rh-lean.trust_classification": "kernel-only",
            "targets.sutherland-schoenfeld-rh-lean.checkers.leanchecker_lib.note": "OOM on full SchoenfeldRH",
            "targets.sutherland-schoenfeld-rh-lean.checkers.leanchecker_wrap.note": "Checks query wrapper GcySuthWrapper only",
            "targets.sutherland-schoenfeld-rh-lean.negative_control.file": "work/lean/GcySuthNegControl.lean",
            "targets.sutherland-schoenfeld-rh-lean.negative_control.log_file": "work/logs/v435_master.log",
            "targets.sutherland-schoenfeld-rh-lean.negative_control.exit_code": 1,
            "targets.sutherland-schoenfeld-rh-lean.negative_control.confounded": False,
            "targets.sutherland-schoenfeld-rh-lean.negative_control.confounder_note": "Unconfounded single-hypothesis control: fails solely on Tactic 'assumption' failed for missing RiemannHypothesis.",
            "targets.chiron-rh-criteria-on-grh.toolchain": "leanprover/lean4:v4.35.0",
            "targets.chiron-rh-criteria-on-grh.trust_classification": "kernel-only",
            "targets.chiron-rh-criteria-on-grh.negative_control.file": "work/lean/GcyChironCriteriaNegControl.lean",
            "targets.chiron-rh-criteria-on-grh.negative_control.positive_control_file": "work/lean/GcyChironCriteriaPosControl.lean",
            "targets.chiron-rh-criteria-on-grh.negative_control.log_file": "work/logs/r32_controls.log",
            "targets.chiron-rh-criteria-on-grh.negative_control.exit_code": 1,
            "targets.chiron-rh-criteria-on-grh.negative_control.confounded": False,
            "targets.chiron-rh-criteria-on-grh.negative_control.confounder_note": "Unconfounded single-hypothesis control (rebuilt from compiling GcyChironCriteriaPosControl.lean using LeanClassics.FCRH.RiemannHypothesis.lambda): positive exits 0 and removing only hRH fails solely on Tactic 'assumption' failed.",
            "targets.chiron-robin-lagarias-on-grh.toolchain": "leanprover/lean4:v4.35.0",
            "targets.chiron-robin-lagarias-on-grh.trust_classification": "kernel-only",
            "targets.chiron-robin-lagarias-on-grh.negative_control.file": "work/lean/GcyChironRobinNegControl.lean",
            "targets.chiron-robin-lagarias-on-grh.negative_control.log_file": "work/logs/v435_master.log",
            "targets.chiron-robin-lagarias-on-grh.negative_control.exit_code": 1,
            "targets.chiron-robin-lagarias-on-grh.negative_control.confounded": False,
            "targets.chiron-robin-lagarias-on-grh.negative_control.confounder_note": "Unconfounded single-hypothesis control: fails solely on Tactic 'assumption' failed for missing RiemannHypothesis.",
            "targets.senamakel-erdos-985.toolchain": "leanprover/lean4:v4.36.0",
            "targets.senamakel-erdos-985.trust_classification": "kernel + compiler trust",
            "targets.senamakel-erdos-985.checkers.leanchecker_lib.note": "OOM on full Erdos985",
            "targets.senamakel-erdos-985.negative_control.file": "upstream/neg_control",
            "targets.senamakel-erdos-985.negative_control.log_file": "work/logs/v436_master.log",
            "targets.senamakel-erdos-985.negative_control.exit_code": 1,
            "targets.senamakel-erdos-985.negative_control.confounded": False,
            "targets.senamakel-erdos-985.negative_control.confounder_note": "NEG_RC=1 recorded in v436_master.log.",
        },
        label="work/receipts.json",
    )
    if rec_pin_errs:
        return False, "; ".join(rec_pin_errs)

    targets = receipts.get("targets", {})
    exp_targets = manifest["receipts"]["replayed_targets"]["expected_ids"]
    t_errs = gc.check_receipt_set(list(targets.keys()), exp_targets, label="receipts.json.targets")
    if t_errs:
        return False, "; ".join(t_errs)

    led_pins = ledger["pins"]
    for tid, tobj in targets.items():
        if tobj.get("target_id") != tid:
            return False, f"receipts.json[{tid}] target_id mismatch: {tobj.get('target_id')!r}"
        rk = tobj.get("repo_key")
        if rk not in led_pins or tobj.get("commit_sha") != led_pins[rk]["head"] or tobj.get("tree_sha") != led_pins[rk]["tree"]:
            return False, f"receipts.json[{tid}] repo/pin mismatch"

    std_axioms = ("propext", "Classical.choice", "Quot.sound")

    # 1. wsl_replay.log (unique ordered section inventory + whole-file singleton RC checks)
    hb = logs["work/logs/wsl_replay.log"]
    hb_markers = (
        "=== HECKE_BRIDGE CLEAN-ROOM REPLAY START 2026-12-06T04:41:31Z ===",
        "=== STAGE 1: lake build ===",
        "=== STAGE 2: wrapper #print axioms + BFS census ===",
        "=== STAGE 3: planted negative control (must fail with exit 1) ===",
        "=== STAGE 4: lake env leanchecker ===",
        "=== STAGE 5: lean4export ===",
        "=== STAGE 6: nanoda_bin ===",
        "=== STAGE 7: nanoda_bin planted negative control ===",
        "=== STAGE 8: lean4lean --fresh ===",
        "=== HECKE_BRIDGE REPLAY SUMMARY 2026-12-06T05:52:49Z ===",
    )
    _, hb_secs, hb_sec_err = extract_ordered_sections(hb, hb_markers, label="wsl_replay.log")
    if hb_sec_err:
        return False, hb_sec_err

    hb_hdr, hb_hdr_errs = gr.parse_kv_receipt(
        hb_secs[hb_markers[0]],
        required_keys=("LEAN_VERSION", "LAKE_VERSION"),
        allowed_keys=("LEAN_VERSION", "LAKE_VERSION"),
        label="wsl_replay.header",
    )
    if hb_hdr_errs:
        return False, "; ".join(hb_hdr_errs)
    hb_led = ledger.get("hecke_bridge_replay", {})
    if hb_hdr["LEAN_VERSION"] != hb_led.get("lean_version"):
        return False, "wsl_replay.log LEAN_VERSION mismatch vs LEDGER.json"

    for rc_name, exp_rc in (
        ("LAKE_BUILD_RC", 0),
        ("WRAPPER_RC", 0),
        ("NEG_CONTROL_RC", 1),
        ("LEANCHECKER_HB_RC", 0),
        ("LEANCHECKER_WRAP_RC", 0),
        ("LEAN4EXPORT_RC", 0),
        ("NANODA_RC", 0),
        ("NANODA_PLANTED_REJECT_RC", 1),
        ("LEAN4LEAN_RC", 0),
        ("RC_BUILD", 0),
        ("RC_WRAPPER", 0),
        ("RC_NEG", 1),
        ("RC_LC_HB", 0),
        ("RC_LC_WRAP", 0),
        ("RC_EXP", 0),
        ("RC_NANODA", 0),
        ("RC_NANODA_NEG", 1),
        ("RC_L4L", 0),
    ):
        rc_errs = gr.require_singleton_rc(hb, rc_name, exp_rc, label="wsl_replay.log")
        if rc_errs:
            return False, "; ".join(rc_errs)

    hb_s1 = hb_secs[hb_markers[1]]
    hb_s2 = hb_secs[hb_markers[2]]
    hb_s3 = hb_secs[hb_markers[3]]
    hb_s4 = hb_secs[hb_markers[4]]
    hb_s5 = hb_secs[hb_markers[5]]
    hb_s6 = hb_secs[hb_markers[6]]
    hb_s7 = hb_secs[hb_markers[7]]
    hb_s8 = hb_secs[hb_markers[8]]
    hb_sum = hb_secs[hb_markers[9]]

    hb_rec = targets["chiron-hecke-bridge"]
    hb_chk = hb_rec.get("checkers", {})
    if (
        hb_chk.get("lake_build", {}).get("exit_code") != 0
        or hb_led.get("lake_build_rc") != "0"
        or f"Build completed successfully ({hb_chk.get('lake_build', {}).get('jobs')} jobs)." not in hb_s1
    ):
        return False, "wsl_replay.log STAGE 1 / receipts.json / LEDGER.json lake_build parity mismatch"
    err_cs1 = _check_cone_stats_and_axioms("chiron-hecke-bridge", hb_rec, hb_s1, std_axioms)
    if err_cs1:
        return False, f"STAGE 1: {err_cs1}"

    if hb_chk.get("wrapper", {}).get("exit_code") != 0 or hb_led.get("wrapper_rc") != "0":
        return False, "wsl_replay.log STAGE 2 / receipts.json / LEDGER.json wrapper parity mismatch"
    err_cs2 = _check_cone_stats_and_axioms("chiron-hecke-bridge", hb_rec, hb_s2, std_axioms, check_wrapper_lines=True)
    if err_cs2:
        return False, f"STAGE 2: {err_cs2}"
    if f"CONE_STATS {hb_led.get('cone_stats')}" not in hb_s2:
        return False, "LEDGER.json hecke_bridge_replay.cone_stats mismatch vs wsl_replay.log STAGE 2"

    # Cross-check wrapper_census.log verbatim against wsl_replay.log STAGE 2 (kills wrapper_census.log mutations + truncation)
    hb_s2_lines = hb_s2.splitlines()
    if not hb_s2_lines or hb_s2_lines[0].strip() != "WRAPPER_RC=0":
        return False, "wsl_replay.log STAGE 2 must start with WRAPPER_RC=0"
    hb_s2_body = "\n".join(hb_s2_lines[1:]).strip()
    wrap_log_body = logs["work/logs/wrapper_census.log"].strip()
    if hb_s2_body != wrap_log_body:
        return False, "work/logs/wrapper_census.log mismatch vs wsl_replay.log STAGE 2 body"
    s1_op_lines = [ln.strip() for ln in hb_s1.splitlines() if ln.strip().startswith("CONE_OPAQUE_CORE=")]
    s2_op_lines = [ln.strip() for ln in hb_s2.splitlines() if ln.strip().startswith("CONE_OPAQUE_CORE=")]
    if len(s2_op_lines) != 51 or len(s1_op_lines) != 18 or s1_op_lines != s2_op_lines[-18:]:
        return False, f"wsl_replay.log STAGE 1/2 CONE_OPAQUE_CORE parity mismatch ({len(s1_op_lines)}/{len(s2_op_lines)})"

    hb_ax_slice, hb_ax_err = _slice_unique_bounds(hb_s2, "WRAPPER_RC=0", "CONE_AXIOM_CORE=", label="wsl_replay.STAGE2")
    if hb_ax_err:
        return False, hb_ax_err
    hb_log_errs = gc.verify_lean_log(
        hb_ax_slice,
        expected_decls=hb_rec["declarations"],
        allowed_axioms=std_axioms,
        label="wsl_replay.STAGE2.axioms",
    )
    if hb_log_errs:
        return False, "; ".join(hb_log_errs)

    # STAGE 3 legacy negative control: exact 4 diagnostics
    hb_s3_errs = gc.verify_negative_control_log(
        hb_s3,
        expected_diagnostics=[
            "Unknown identifier `HeckeBridge.K`",
            "Unknown identifier `HeckeBridge.O`",
            "Unknown identifier `HeckeBridge.elementCoeff`",
            "Tactic `assumption` failed",
        ],
        expected_rc=1,
        rc_pattern=r"\bNEG_CONTROL_RC=(-?\d+)",
        label="wsl_replay.STAGE3.neg",
    )
    if hb_s3_errs:
        return False, "; ".join(hb_s3_errs)
    if hb_led.get("lean_neg_control_rc") != "1":
        return False, "LEDGER.json hecke_bridge_replay.lean_neg_control_rc != '1'"

    # STAGE 4 leanchecker
    if (
        hb_chk.get("leanchecker_lib", {}).get("exit_code") != 0
        or hb_chk.get("leanchecker_wrap", {}).get("exit_code") != 0
        or hb_led.get("leanchecker_hb_rc") != "0"
        or hb_led.get("leanchecker_wrap_rc") != "0"
        or [ln.strip() for ln in hb_s4.splitlines() if ln.strip()] != ["LEANCHECKER_HB_RC=0 LEANCHECKER_WRAP_RC=0"]
    ):
        return False, "wsl_replay.log STAGE 4 / receipts.json / LEDGER.json leanchecker parity mismatch"

    # STAGE 5 lean4export + exact 64-hex SHA256 cross-check across log, receipts.json, and LEDGER.json
    hb_exp = hb_chk.get("lean4export", {})
    exp_line = (
        f"LEAN4EXPORT_RC={hb_exp.get('exit_code')} WALL_S=33 "
        f"BYTES={hb_exp.get('bytes')} LINES={hb_exp.get('lines')} SHA256={hb_exp.get('sha256')}"
    )
    hash_errs = gr.check_exact_hash_field(hb, "SHA256", str(hb_exp.get("sha256", "")), label="wsl_replay.STAGE5")
    if hash_errs:
        return False, "; ".join(hash_errs)
    if (
        hb_exp.get("exit_code") != 0
        or [ln.strip() for ln in hb_s5.splitlines() if ln.strip()] != [exp_line]
        or hb_led.get("lean4export_rc") != "0"
        or hb_led.get("lean4export_bytes") != str(hb_exp.get("bytes"))
        or hb_led.get("lean4export_lines") != str(hb_exp.get("lines"))
        or hb_led.get("lean4export_sha256") != hb_exp.get("sha256")
    ):
        return False, "wsl_replay.log STAGE 5 / receipts.json / LEDGER.json lean4export parity mismatch"

    # STAGE 6 nanoda_bin + exact parity with work/logs/nanoda_clean.log
    hb_nan = hb_chk.get("nanoda_bin", {})
    hb_s6_lines = hb_s6.splitlines()
    if (
        not hb_s6_lines
        or hb_s6_lines[0].strip() != "NANODA_RC=0 WALL_S=63"
        or hb_nan.get("exit_code") != 0
        or hb_nan.get("planted_reject_exit_code") != 1
        or hb_led.get("nanoda_rc") != "0"
        or hb_led.get("nanoda_planted_reject_rc") != "1"
    ):
        return False, "wsl_replay.log STAGE 6 / receipts.json / LEDGER.json nanoda_bin header mismatch"
    hb_s6_body = "\n".join(hb_s6_lines[1:]).strip()
    nan_clean_body = logs["work/logs/nanoda_clean.log"].strip()
    if hb_s6_body != nan_clean_body:
        return False, "work/logs/nanoda_clean.log mismatch vs wsl_replay.log STAGE 6 body"
    nan_checked_line = f"Checked {hb_nan.get('declarations_checked')} declarations with no errors"
    if not nan_clean_body.endswith(nan_checked_line) or hb_led.get("nanoda_checked") != nan_checked_line:
        return False, "nanoda_clean.log / LEDGER.json final Checked declarations line mismatch"
    _, nan_id_errs = gr.extract_exact_identifiers(
        nan_clean_body,
        required_exact=(
            "HeckeBridge.hasSum_LFunction",
            "HeckeBridge.continuation_ne_zero_of_oai",
            "propext",
            "Quot.sound",
            "Classical.choice",
        ),
        reject_duplicates=True,
        label="nanoda_clean.log",
    )
    if nan_id_errs:
        return False, "; ".join(nan_id_errs)

    # STAGE 7 nanoda_bin planted negative control + exact parity with work/logs/nanoda_planted.log
    nan_neg_errs = gc.verify_negative_control_log(
        hb_s7,
        expected_diagnostics=['unpermitted axiom "Classical.choice"'],
        expected_rc=1,
        rc_pattern=r"\bNANODA_PLANTED_REJECT_RC=(-?\d+)",
        label="wsl_replay.STAGE7.nanoda_neg",
    )
    if nan_neg_errs:
        return False, "; ".join(nan_neg_errs)
    hb_s7_lines = hb_s7.splitlines()
    if not hb_s7_lines or hb_s7_lines[0].strip() != "NANODA_PLANTED_REJECT_RC=1":
        return False, "wsl_replay.log STAGE 7 header mismatch"
    hb_s7_body = "\n".join(hb_s7_lines[1:]).strip()
    nan_planted_body = logs["work/logs/nanoda_planted.log"].strip()
    if hb_s7_body != nan_planted_body or not nan_planted_body.endswith("run with `-h` or `--help` for help"):
        return False, "work/logs/nanoda_planted.log mismatch vs wsl_replay.log STAGE 7 body"

    # STAGE 8 lean4lean --fresh + SUMMARY line
    hb_l4l = hb_chk.get("lean4lean_fresh", {})
    hb_s8_lines = [ln.strip() for ln in hb_s8.splitlines() if ln.strip()]
    l4l_hdr = f"LEAN4LEAN_RC={hb_l4l.get('exit_code')} WALL_S={hb_l4l.get('wall_s')}"
    l4l_tail = f"checked {hb_l4l.get('declarations_checked')} declarations"
    if (
        hb_l4l.get("exit_code") != 0
        or hb_led.get("lean4lean_rc") != "0"
        or hb_led.get("lean4lean_wall_s") != str(hb_l4l.get("wall_s"))
        or not hb_s8_lines
        or hb_s8_lines[0] != l4l_hdr
        or hb_s8_lines[-1] != l4l_tail
    ):
        return False, "wsl_replay.log STAGE 8 / receipts.json / LEDGER.json lean4lean_fresh parity mismatch"
    expected_hb_sum = (
        "RC_BUILD=0 RC_WRAPPER=0 RC_NEG=1 RC_LC_HB=0 RC_LC_WRAP=0 "
        "RC_EXP=0 RC_NANODA=0 RC_NANODA_NEG=1 RC_L4L=0"
    )
    if [ln.strip() for ln in hb_sum.splitlines() if ln.strip()] != [expected_hb_sum]:
        return False, "wsl_replay.log final SUMMARY line mismatch"

    # neg_control_clean.log
    neg_clean = logs["work/logs/neg_control_clean.log"]
    neg_clean_errs = gc.verify_negative_control_log(
        neg_clean,
        expected_diagnostics=["lean.synthInstanceFailed", "Tactic `assumption` failed"],
        expected_rc=1,
        rc_pattern=r"\bNEG_CONTROL_CLEAN_RC=(-?\d+)",
        label="neg_control_clean.log",
    )
    if neg_clean_errs:
        return False, "; ".join(neg_clean_errs)

    # 2. v435_master.log (unique ordered section inventory + whole-file singleton RC checks + summary)
    v435 = logs["work/logs/v435_master.log"]
    v435_markers = (
        "=== V4.35.0 CLEAN-ROOM REPLAYS START 2026-12-06T05:33:40Z ===",
        "=== 0. hecke_bridge clean negative control ===",
        "=== 1. Sutherland schoenfeld-rh-lean (v4.35.0) ===",
        "=== 2. Chiron rh-lab-rh-criteria-on-grh (v4.35.0) ===",
        "=== 3. Chiron rh-lab-robin-lagarias-on-grh (v4.35.0) ===",
        "=== V4.35.0 REPLAY SUMMARY 2026-12-06T12:27:23Z ===",
    )
    _, v435_secs, v435_sec_err = extract_ordered_sections(v435, v435_markers, label="v435_master.log")
    if v435_sec_err:
        return False, v435_sec_err

    for rc_name, exp_rc in (
        ("SUTH_BUILD_RC", 0),
        ("SUTH_WRAPPER_RC", 0),
        ("SUTH_NEG_RC", 1),
        ("SUTH_LEANCHECKER_RC", 137),
        ("SUTH_LEANCHECKER_WRAP_RC", 0),
        ("CRIT_BUILD_RC", 0),
        ("CRIT_WRAPPER_RC", 0),
        ("CRIT_NEG_RC", 1),
        ("CRIT_LEANCHECKER_RC", 0),
        ("CRIT_LEANCHECKER_WRAP_RC", 0),
        ("ROBIN_BUILD_RC", 0),
        ("ROBIN_WRAPPER_RC", 0),
        ("ROBIN_NEG_RC", 1),
        ("ROBIN_LEANCHECKER_RC", 0),
        ("ROBIN_LEANCHECKER_WRAP_RC", 0),
    ):
        rc_errs = gr.require_singleton_rc(v435, rc_name, exp_rc, label="v435_master.log")
        if rc_errs:
            return False, "; ".join(rc_errs)

    v_s0 = v435_secs[v435_markers[1]]
    v_s1 = v435_secs[v435_markers[2]]
    v_s2 = v435_secs[v435_markers[3]]
    v_s3 = v435_secs[v435_markers[4]]
    v_sum = v435_secs[v435_markers[5]]

    # Section 0 exact parity with neg_control_clean.log (preceded by leading NEG_CONTROL_CLEAN_RC=1)
    v_s0_lines = v_s0.splitlines()
    if not v_s0_lines or v_s0_lines[0].strip() != "NEG_CONTROL_CLEAN_RC=1":
        return False, "v435_master.log section 0 header mismatch"
    if "\n".join(v_s0_lines[1:]).strip() != neg_clean.strip():
        return False, "v435_master.log section 0 mismatch vs work/logs/neg_control_clean.log"

    # Section 1: Sutherland
    suth_rec = targets["sutherland-schoenfeld-rh-lean"]
    suth_chk = suth_rec.get("checkers", {})
    suth_led = ledger.get("sutherland_v435_replay", {})
    suth_ver_lines = [ln.strip() for ln in v_s1.splitlines() if ln.strip().startswith("SUTH_LEAN_VERSION=")]
    if suth_ver_lines != [f"SUTH_LEAN_VERSION={suth_led.get('lean_version')}"]:
        return False, "v435_master.log Sutherland SUTH_LEAN_VERSION mismatch vs LEDGER.json"
    for req in (
        f"SUTH_BUILD_RC={suth_chk.get('lake_build', {}).get('exit_code')} WALL_S={suth_chk.get('lake_build', {}).get('wall_s')}",
        f"Build completed successfully ({suth_chk.get('lake_build', {}).get('jobs')} jobs).",
        f"SUTH_WRAPPER_RC={suth_chk.get('wrapper', {}).get('exit_code')}",
        f"CONE_STATS {suth_led.get('cone_stats')}",
        "SUTH_NEG_RC=1",
        f"SUTH_LEANCHECKER_RC={suth_chk.get('leanchecker_lib', {}).get('exit_code')} SUTH_LEANCHECKER_WRAP_RC={suth_chk.get('leanchecker_wrap', {}).get('exit_code')}",
    ):
        if req not in v_s1:
            return False, f"v435_master.log Sutherland section missing: {req}"
    if (
        suth_led.get("build_rc") != "0"
        or suth_led.get("build_wall_s") != str(suth_chk.get("lake_build", {}).get("wall_s"))
        or suth_led.get("wrapper_rc") != "0"
        or suth_led.get("neg_control_rc") != "1"
        or suth_led.get("leanchecker_lib_rc") != "137"
        or suth_led.get("leanchecker_wrap_rc") != "0"
    ):
        return False, "LEDGER.json sutherland_v435_replay parity mismatch vs receipts.json"
    err_cs = _check_cone_stats_and_axioms(
        "sutherland-schoenfeld-rh-lean", suth_rec, v_s1, std_axioms, expected_occurrences=2, check_wrapper_lines=True
    )
    if err_cs:
        return False, err_cs
    suth_ax_slice, suth_ax_err = _slice_unique_bounds(v_s1, "SUTH_WRAPPER_RC=0", "CONE_OPAQUE_CORE=", label="v435.Sutherland")
    if suth_ax_err:
        return False, suth_ax_err
    suth_errs = gc.verify_lean_log(
        suth_ax_slice,
        expected_decls=suth_rec["declarations"],
        allowed_axioms=std_axioms,
        label="v435.Sutherland.axioms",
    )
    if suth_errs:
        return False, "; ".join(suth_errs)
    suth_neg_slice, suth_neg_err = _slice_unique_bounds(v_s1, "SUTH_NEG_RC=1", "SUTH_LEANCHECKER_RC=", label="v435.Sutherland.neg")
    if suth_neg_err:
        return False, suth_neg_err
    suth_neg_errs = gc.verify_negative_control_log(
        "SUTH_NEG_RC=1\n" + suth_neg_slice,
        expected_diagnostics=["Tactic `assumption` failed"],
        expected_rc=1,
        rc_pattern=r"\bSUTH_NEG_RC=(-?\d+)",
        label="v435.Sutherland.neg_control",
    )
    if suth_neg_errs:
        return False, "; ".join(suth_neg_errs)

    # Section 2: Criteria
    crit_rec = targets["chiron-rh-criteria-on-grh"]
    crit_chk = crit_rec.get("checkers", {})
    crit_led = ledger.get("chiron_criteria_v435_replay", {})
    for req in (
        f"CRIT_BUILD_RC={crit_chk.get('lake_build', {}).get('exit_code')} WALL_S={crit_chk.get('lake_build', {}).get('wall_s')}",
        f"Build completed successfully ({crit_chk.get('lake_build', {}).get('jobs')} jobs).",
        f"CRIT_WRAPPER_RC={crit_chk.get('wrapper', {}).get('exit_code')}",
        f"CONE_STATS {crit_led.get('cone_stats')}",
        "CRIT_NEG_RC=1",
        "LeanClassics.FCRH.lambda",
        f"CRIT_LEANCHECKER_RC={crit_chk.get('leanchecker_lib', {}).get('exit_code')} CRIT_LEANCHECKER_WRAP_RC={crit_chk.get('leanchecker_wrap', {}).get('exit_code')}",
    ):
        if req not in v_s2:
            return False, f"v435_master.log Criteria section missing: {req}"
    if (
        crit_led.get("build_rc") != "0"
        or crit_led.get("build_wall_s") != str(crit_chk.get("lake_build", {}).get("wall_s"))
        or crit_led.get("wrapper_rc") != "0"
        or crit_led.get("neg_control_rc") != "1"
        or crit_led.get("leanchecker_lib_rc") != "0"
        or crit_led.get("leanchecker_wrap_rc") != "0"
    ):
        return False, "LEDGER.json chiron_criteria_v435_replay parity mismatch vs receipts.json"
    err_cs = _check_cone_stats_and_axioms(
        "chiron-rh-criteria-on-grh", crit_rec, v_s2, std_axioms, expected_occurrences=2, check_wrapper_lines=True
    )
    if err_cs:
        return False, err_cs
    crit_ax_slice, crit_ax_err = _slice_unique_bounds(v_s2, "CRIT_WRAPPER_RC=0", "CONE_AXIOM_CORE=", label="v435.Criteria")
    if crit_ax_err:
        return False, crit_ax_err
    crit_errs = gc.verify_lean_log(
        crit_ax_slice,
        expected_decls=crit_rec["declarations"],
        allowed_axioms=std_axioms,
        label="v435.Criteria.axioms",
    )
    if crit_errs:
        return False, "; ".join(crit_errs)
    crit_neg_slice, crit_neg_err = _slice_unique_bounds(v_s2, "CRIT_NEG_RC=1", "CRIT_LEANCHECKER_RC=", label="v435.Criteria.neg")
    if crit_neg_err:
        return False, crit_neg_err
    crit_v435_neg_errs = gc.verify_negative_control_log(
        "CRIT_NEG_RC=1\n" + crit_neg_slice,
        expected_diagnostics=[
            re.compile(r"^GcyChironCriteriaNegControl\.lean:4:60: error\(lean\.unknownIdentifier\): Unknown identifier `LeanClassics\.FCRH\.lambda`$"),
            re.compile(r"^GcyChironCriteriaNegControl\.lean:5:63: error: Tactic `assumption` failed$"),
        ],
        expected_rc=1,
        rc_pattern=r"\bCRIT_NEG_RC=(-?\d+)",
        label="v435.Criteria.legacy_neg_control",
    )
    if crit_v435_neg_errs:
        return False, "; ".join(crit_v435_neg_errs)

    # Section 3: Robin
    robin_rec = targets["chiron-robin-lagarias-on-grh"]
    robin_chk = robin_rec.get("checkers", {})
    robin_led = ledger.get("chiron_robin_v435_replay", {})
    for req in (
        f"ROBIN_BUILD_RC={robin_chk.get('lake_build', {}).get('exit_code')} WALL_S={robin_chk.get('lake_build', {}).get('wall_s')}",
        f"Build completed successfully ({robin_chk.get('lake_build', {}).get('jobs')} jobs).",
        f"ROBIN_WRAPPER_RC={robin_chk.get('wrapper', {}).get('exit_code')}",
        "CONE_OPAQUE_UPSTREAM=Robin1984.ca5040EventsPackage",
        f"CONE_STATS {robin_led.get('cone_stats')}",
        "ROBIN_NEG_RC=1",
        f"ROBIN_LEANCHECKER_RC={robin_chk.get('leanchecker_lib', {}).get('exit_code')} ROBIN_LEANCHECKER_WRAP_RC={robin_chk.get('leanchecker_wrap', {}).get('exit_code')}",
    ):
        if req not in v_s3:
            return False, f"v435_master.log Robin section missing: {req}"
    if (
        robin_led.get("build_rc") != "0"
        or robin_led.get("build_wall_s") != str(robin_chk.get("lake_build", {}).get("wall_s"))
        or robin_led.get("wrapper_rc") != "0"
        or robin_led.get("neg_control_rc") != "1"
        or robin_led.get("leanchecker_lib_rc") != "0"
        or robin_led.get("leanchecker_wrap_rc") != "0"
    ):
        return False, "LEDGER.json chiron_robin_v435_replay parity mismatch vs receipts.json"
    err_cs = _check_cone_stats_and_axioms(
        "chiron-robin-lagarias-on-grh",
        robin_rec,
        v_s3,
        std_axioms,
        ("Robin1984.ca5040EventsPackage",),
        expected_occurrences=2,
        check_wrapper_lines=True,
    )
    if err_cs:
        return False, err_cs
    robin_ax_slice, robin_ax_err = _slice_unique_bounds(v_s3, "ROBIN_WRAPPER_RC=0", "CONE_AXIOM_CORE=", label="v435.Robin")
    if robin_ax_err:
        return False, robin_ax_err
    robin_errs = gc.verify_lean_log(
        robin_ax_slice,
        expected_decls=robin_rec["declarations"],
        allowed_axioms=std_axioms,
        label="v435.Robin.axioms",
    )
    if robin_errs:
        return False, "; ".join(robin_errs)
    robin_neg_slice, robin_neg_err = _slice_unique_bounds(v_s3, "ROBIN_NEG_RC=1", "ROBIN_LEANCHECKER_RC=", label="v435.Robin.neg")
    if robin_neg_err:
        return False, robin_neg_err
    robin_neg_errs = gc.verify_negative_control_log(
        "ROBIN_NEG_RC=1\n" + robin_neg_slice,
        expected_diagnostics=["Tactic `assumption` failed"],
        expected_rc=1,
        rc_pattern=r"\bROBIN_NEG_RC=(-?\d+)",
        label="v435.Robin.neg_control",
    )
    if robin_neg_errs:
        return False, "; ".join(robin_neg_errs)

    if [ln.strip() for ln in v_sum.splitlines() if ln.strip()] != [
        "HNEG=1 SUTH=(0,0,1,137,0) CRIT=(0,0,1,0,0) ROBIN=(0,0,1,0,0)"
    ]:
        return False, "v435_master.log final SUMMARY line mismatch"

    # 3. r32_controls.log: unique ordered sections + structured singleton positive controls (C3-R12-02, C3-R12-03)
    r32_log = logs.get("work/logs/r32_controls.log", "")
    r32_markers = (
        "=== C3 R3.2 UNCONFOUNDED CONTROLS START 2026-12-07T05:49:20Z ===",
        "=== 1. HeckeBridge Positive Control (v4.34.1) ===",
        "=== 2. HeckeBridge Negative Control (v4.34.1, drop H only) ===",
        "=== 3. ChironCriteria Positive Control (v4.35.0) ===",
        "=== 4. ChironCriteria Negative Control (v4.35.0, drop hRH only) ===",
    )
    _, r32_secs, r32_sec_err = extract_ordered_sections(r32_log, r32_markers, label="r32_controls.log")
    if r32_sec_err:
        return False, r32_sec_err
    if r32_secs[r32_markers[0]].strip():
        return False, "r32_controls.log unexpected content after START header"

    for rc_name, exp_rc in (
        ("HECKE_POS_RC", 0),
        ("HECKE_NEG_RC", 1),
        ("CRIT_POS_RC", 0),
        ("CRIT_NEG_RC", 1),
    ):
        rc_errs = gr.require_singleton_rc(r32_log, rc_name, exp_rc, label="r32_controls.log")
        if rc_errs:
            return False, "; ".join(rc_errs)

    hb_pos_errs = verify_positive_control_section(r32_secs[r32_markers[1]], "HECKE_POS_RC", label="r32_controls.Hecke.pos")
    if hb_pos_errs:
        return False, "; ".join(hb_pos_errs)
    hb_neg_errs = gc.verify_negative_control_log(
        r32_secs[r32_markers[2]],
        expected_diagnostics=[re.compile(r"^GcyHeckeNegControl\.lean:13:52: error: Tactic `assumption` failed$")],
        expected_rc=1,
        rc_pattern=r"\bHECKE_NEG_RC=(-?\d+)",
        label="r32_controls.Hecke.neg",
    )
    if hb_neg_errs:
        return False, "; ".join(hb_neg_errs)
    cr_pos_errs = verify_positive_control_section(r32_secs[r32_markers[3]], "CRIT_POS_RC", label="r32_controls.Criteria.pos")
    if cr_pos_errs:
        return False, "; ".join(cr_pos_errs)
    cr_neg_errs = gc.verify_negative_control_log(
        r32_secs[r32_markers[4]],
        expected_diagnostics=[re.compile(r"^GcyChironCriteriaNegControl\.lean:6:63: error: Tactic `assumption` failed$")],
        expected_rc=1,
        rc_pattern=r"\bCRIT_NEG_RC=(-?\d+)",
        label="r32_controls.Criteria.neg",
    )
    if cr_neg_errs:
        return False, "; ".join(cr_neg_errs)

    # 4. v436_master.log: unique ordered sections + singleton SENA_LEAN_VERSION + exact 20 chunk_ok_0..19 axioms
    v436 = logs["work/logs/v436_master.log"]
    v436_markers = (
        "=== V4.36.0 SENAMAKEL CLEAN-ROOM REPLAYS START 2026-12-06T05:34:17Z ===",
        "=== Building base erdos-985 + Mathlib cache ===",
        "=== Replaying erdos-985 (Erdos985) ===",
        "=== Replaying li-criterion-rh (LiCriterion) ===",
        "=== Replaying lindelof-rh (Lindelof) ===",
    )
    _, v436_secs, v436_sec_err = extract_ordered_sections(v436, v436_markers, label="v436_master.log")
    if v436_sec_err:
        return False, v436_sec_err

    v436_hdr, v436_hdr_errs = gr.parse_kv_receipt(
        v436_secs[v436_markers[0]],
        required_keys=("SENA_LEAN_VERSION",),
        allowed_keys=("SENA_LEAN_VERSION",),
        label="v436_master.header",
    )
    if v436_hdr_errs:
        return False, "; ".join(v436_hdr_errs)
    expected_v436_ver = (
        "Lean (version 4.36.0, x86_64-unknown-linux-gnu, "
        "commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)"
    )
    if v436_hdr["SENA_LEAN_VERSION"] != expected_v436_ver:
        return False, f"v436_master.log SENA_LEAN_VERSION mismatch: {v436_hdr['SENA_LEAN_VERSION']!r}"

    rc_e985_b = gr.require_singleton_rc(v436, "ERDOS985_BUILD_RC", 0, label="v436_master.log")
    if rc_e985_b:
        return False, "; ".join(rc_e985_b)

    e985_build = v436_secs[v436_markers[1]]
    e985_rep = v436_secs[v436_markers[2]]
    li_rep = v436_secs[v436_markers[3]]
    lind_rep = v436_secs[v436_markers[4]]
    if lind_rep.strip():
        return False, "v436_master.log unexpected trailing content after lindelof-rh marker"

    e985_rec = targets["senamakel-erdos-985"]
    e985_chk = e985_rec.get("checkers", {})
    e985_lb = e985_chk.get("lake_build", {})
    sena_v436_led = ledger.get("senamakel_v436_replays", {})
    e985_led = sena_v436_led.get("erdos-985", {})
    li_led = sena_v436_led.get("li-criterion-rh", {})
    if (
        e985_lb.get("exit_code") != 0
        or e985_lb.get("wall_s") != 3671
        or e985_lb.get("replay_wall_s") != 3827
        or f"ERDOS985_BUILD_RC={e985_lb.get('exit_code')} WALL_S={e985_lb.get('wall_s')}" not in e985_build
        or f"Build completed successfully ({e985_lb.get('jobs')} jobs)." not in e985_build
    ):
        return False, "v436_master.log / receipts.json erdos-985 build parity mismatch"
    for m_prog in re.finditer(r"\[(\d+)/(\d+)\]\s+Built\s+", e985_build):
        if int(m_prog.group(2)) != e985_lb.get("jobs"):
            return False, f"v436_master.log erdos-985 job denominator {m_prog.group(2)} != {e985_lb.get('jobs')}"

    for rc_name, exp_rc in (("BUILD_RC", 0), ("AXIOMS_RC", 0), ("NEG_RC", 1), ("LEANCHK_RC", 137)):
        rc_errs = gr.require_singleton_rc(e985_rep, rc_name, exp_rc, label="v436_master.erdos-985")
        if rc_errs:
            return False, "; ".join(rc_errs)
    expected_e985_res = (
        f"RESULT sub=erdos-985 BUILD_RC=0 (1796542770-1796538943={e985_lb.get('replay_wall_s')}s) "
        f"AXIOMS_RC={e985_chk.get('axioms_check', {}).get('exit_code')} "
        f"NEG_RC={e985_rec.get('negative_control', {}).get('exit_code')} "
        f"LEANCHK_RC={e985_chk.get('leanchecker_lib', {}).get('exit_code')}"
    )
    if (
        expected_e985_res not in e985_rep
        or e985_led.get("build_rc") != "0"
        or e985_led.get("wall_s") != str(e985_lb.get("replay_wall_s"))
        or e985_led.get("axioms_rc") != "0"
        or e985_led.get("neg_rc") != "1"
        or e985_led.get("leanchecker_rc") != "137"
    ):
        return False, "v436_master.log / receipts.json / LEDGER.json erdos-985 replay parity mismatch"

    for rc_name, exp_rc in (("BUILD_RC", 124), ("AXIOMS_RC", 1), ("NEG_RC", 1), ("LEANCHK_RC", 1)):
        rc_errs = gr.require_singleton_rc(li_rep, rc_name, exp_rc, label="v436_master.li-criterion-rh")
        if rc_errs:
            return False, "; ".join(rc_errs)
    expected_li_res = "RESULT sub=li-criterion-rh BUILD_RC=124 (1796544386-1796543532=854s) AXIOMS_RC=1 NEG_RC=1 LEANCHK_RC=1"
    li_err_lines = [ln.strip() for ln in li_rep.splitlines() if ln.strip().startswith("GcyAudit.lean:")]
    if (
        expected_li_res not in li_rep
        or li_err_lines != ["GcyAudit.lean:1:0: error: unknown module prefix 'LiCriterion'"]
        or li_led.get("build_rc") != "124"
        or li_led.get("wall_s") != "854"
        or li_led.get("axioms_rc") != "1"
        or li_led.get("neg_rc") != "1"
        or li_led.get("leanchecker_rc") != "1"
    ):
        return False, "v436_master.log / LEDGER.json li-criterion-rh parity mismatch"

    m_ax = re.search(r"^'Erdos985\.erdos_985_of_GRH'\s+depends on axioms:\s*\[([^\]]+)\]", e985_rep, re.MULTILINE | re.DOTALL)
    if not m_ax:
        return False, "v436_master.log missing #print axioms Erdos985.erdos_985_of_GRH"
    raw_ax = [a.strip() for a in m_ax.group(1).split(",") if a.strip()]
    std_ax = [a for a in raw_ax if a in std_axioms]
    nd_ax = [a for a in raw_ax if a not in std_axioms]
    std_errs = gc.check_receipt_set(std_ax, list(std_axioms), label="erdos985.std_axioms")
    nd_errs = gc.check_receipt_set(
        nd_ax,
        manifest["receipts"]["erdos_985_native_decide_axioms"]["expected_ids"],
        label="erdos985.native_decide_axioms",
    )
    if std_errs or nd_errs:
        return False, "; ".join(std_errs + nd_errs)
    e985_deps = e985_rec.get("dependencies", {})
    if (
        e985_rec.get("declarations") != ["Erdos985.erdos_985_of_GRH"]
        or sorted(e985_rec.get("declaration_axioms", {}).keys()) != ["Erdos985.erdos_985_of_GRH"]
        or sorted(e985_deps.get("axioms", [])) != sorted(raw_ax)
        or sorted(e985_deps.get("native_decide_axioms", [])) != sorted(nd_ax)
        or sorted(e985_rec.get("declaration_axioms", {}).get("Erdos985.erdos_985_of_GRH", [])) != sorted(raw_ax)
    ):
        return False, "receipts.json[senamakel-erdos-985] declaration/axiom list parity mismatch vs v436_master.log"

    # 5. sutherland_challenge.log and v4341_delta.log
    expected_suth_warn = "Challenge.lean:13:8: warning: declaration uses `sorry`"
    suth_chal_lines = [ln.strip() for ln in logs["work/logs/sutherland_challenge.log"].splitlines() if ln.strip()]
    if suth_chal_lines != [expected_suth_warn]:
        return False, f"work/logs/sutherland_challenge.log mismatch: {suth_chal_lines!r}"
    suth_sorry_samples = pins.get("sutherland-schoenfeld-rh-lean", {}).get("scan_all", {}).get("samples", {}).get("sorry", [])
    if "Challenge.lean:16: sorry" not in suth_sorry_samples:
        return False, "static_pins.json sutherland sorry sample mismatch vs sutherland_challenge.log"

    v4341_txt = logs["work/logs/v4341_delta.log"]
    v4341_lines = [ln.strip() for ln in v4341_txt.splitlines() if ln.strip()]
    rc_v4341 = gr.require_singleton_rc(v4341_txt, "SUTH_CHALLENGE_RC", 0, label="v4341_delta.log")
    if rc_v4341:
        return False, "; ".join(rc_v4341)
    if v4341_lines != [
        "=== V4.34.1 TOOLCHAIN DELTA TESTS START 2026-12-06T04:48:24Z ===",
        "--- 1. Sutherland schoenfeld-rh-lean (v4.35.0 -> v4.34.1 test) ---",
        "SUTH_CHALLENGE_RC=0",
        expected_suth_warn,
    ]:
        return False, f"work/logs/v4341_delta.log content mismatch: {v4341_lines!r}"

    # 6. Cross-check statement fingerprints in receipts.json against statements_extracted.json (targets + all 42+ subprojects)
    expected_fps = {
        "chiron-hecke-bridge": {"HeckeBridge_tail": sha256_obj(statements["chiron"]["hecke_bridge_Bridge_tail"])},
        "sutherland-schoenfeld-rh-lean": {
            "Main": sha256_obj(statements["sutherland"]["Main"]),
            "Converse": sha256_obj(statements["sutherland"]["Converse"]),
        },
        "chiron-rh-criteria-on-grh": {"rh_criteria_on_grh": sha256_obj(statements["chiron"]["rh_criteria_on_grh"])},
        "chiron-robin-lagarias-on-grh": {"robin_lagarias_on_grh": sha256_obj(statements["chiron"]["robin_lagarias_on_grh"])},
        "senamakel-erdos-985": {"erdos-985": sha256_obj(statements["senamakel"]["erdos-985"]["statements"])},
    }
    for tid, exp_fp in expected_fps.items():
        if targets[tid].get("statement_fingerprints") != exp_fp:
            return False, f"receipts.json[{tid}] statement_fingerprints mismatch vs statements_extracted.json"

    st_cfp = receipts.get("census_fingerprints", {}).get("statements_extracted", {})
    for group in ("senamakel", "sutherland", "chiron"):
        fp_err = _check_fingerprint_map(
            statements.get(group, {}),
            st_cfp.get(group),
            label=f"census_fingerprints.statements_extracted.{group}",
        )
        if fp_err:
            return False, fp_err

    return (
        True,
        "10/10 replay logs and 5/5 structured target receipts verified with unique ordered sections, "
        "singleton RC checks, structured positive controls, and full statements_extracted.json fingerprints",
    )


def check_claims_extra_bindings(manifest, receipts, wrapper_texts):
    """Pin claims.json structural metadata and bind every evidence.lean_theorems symbol to actual Lean declarations."""
    pin_errs = gr.check_pinned_json_fields(
        manifest,
        {
            "schema_version": "gcy-claims-v2.5",
            "bundle_id": BUNDLE_ID,
            "version": VERSION,
            "release_state": "DRAFT",
            "publication_authorized": False,
            "external_specialist_review": "N/A",
            "doc_coverage.strict_allowlist": True,
            "doc_coverage.v2_1": True,
            "doc_coverage.v2_2": True,
            "generated_blocks.0.id": "headline",
            "generated_blocks.0.file": "README.md",
            "generated_blocks.0.format": "bullets",
            "generated_blocks.1.id": "citation_abs",
            "generated_blocks.1.file": "CITATION.cff",
            "generated_blocks.1.format": "cff_abstract",
        },
        label="claims.json",
    )
    if pin_errs:
        return False, "; ".join(pin_errs)

    expected_doc_modes = [
        {"file": "README.md", "mode": "full"},
        {"file": "CITATION.cff", "mode": "cff_abstract"},
        {"file": "REPORT.md", "mode": "full"},
        {"file": "arxiv/c3-trust-census-public.tex", "mode": "tex_abstract_and_theorems"},
    ]
    if manifest.get("doc_coverage", {}).get("docs") != expected_doc_modes:
        return False, f"claims.json doc_coverage.docs mismatch: {manifest.get('doc_coverage', {}).get('docs')!r}"

    actual_cids = [c.get("id") for c in manifest.get("claims", [])]
    cid_errs = gc.check_receipt_set(actual_cids, list(EXPECTED_CLAIM_IDS), label="claims.json.claim_ids")
    if cid_errs:
        return False, "; ".join(cid_errs)

    # Collect every verified Lean declaration symbol from receipts.json and work/lean/*.lean
    known_lean_syms = set()
    for tobj in receipts.get("targets", {}).values():
        for d in tobj.get("declarations", []):
            known_lean_syms.add(d)
    for rel, txt in wrapper_texts.items():
        mod = Path(rel).stem
        stripped = gc.strip_lean_comments_and_strings(txt)
        for m in gr.DEFAULT_LEAN_DECL_RE.finditer(stripped):
            sym = m.group(1).strip()
            known_lean_syms.add(sym)
            known_lean_syms.add(f"{mod}.{sym}")

    claims_by_id = {}
    for cl in manifest.get("claims", []):
        cid = cl["id"]
        claims_by_id[cid] = cl
        ev = cl.get("evidence", {})
        for thm in ev.get("lean_theorems", []):
            if thm not in known_lean_syms:
                return False, f"claims.json[{cid}] evidence.lean_theorems symbol {thm!r} not found in verified Lean declarations"
        if cid == "C3-CLAY-CONTEXT":
            if (
                ev.get("primary_url") != "https://www.claymath.org/news/millennium-prize-problems-update/"
                or ev.get("status_url") != "https://www.claymath.org/millennium/riemann-hypothesis/"
            ):
                return False, f"claims.json[C3-CLAY-CONTEXT] evidence URLs mismatch: {ev!r}"
        if cid == "C3-OPEN-BOUNDARIES" and ev.get("open_senamakel_subprojects") != 41:
            return False, f"claims.json[C3-OPEN-BOUNDARIES] open_senamakel_subprojects != 41 ({ev.get('open_senamakel_subprojects')!r})"

    cfp = receipts.get("census_fingerprints", {})
    sec_err = _check_fingerprint_map(
        {
            k: manifest.get(k)
            for k in ("doc_coverage", "generated_blocks", "non_claim_allowlist", "receipts", "lean", "required_files")
        },
        cfp.get("claims_sections"),
        label="census_fingerprints.claims_sections",
    )
    if sec_err:
        return False, sec_err
    cl_err = _check_fingerprint_map(claims_by_id, cfp.get("claims_by_id"), label="census_fingerprints.claims_by_id")
    if cl_err:
        return False, cl_err

    return True, "claims.json metadata, doc_coverage, evidence.lean_theorems, and mutual manifest fingerprints bound"


FORBIDDEN_TRUST_HOLE_RE = re.compile(
    r"\b(skipKernelTC|debug\.[A-Za-z0-9_]+|sorryAsAxiom|l3_extra_claim)\b",
    re.IGNORECASE,
)
ISO_TS_RE = re.compile(r"\b\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|[+-]\d{2}:\d{2})\b")
SCAN_TOKEN_KEYS = frozenset({"sorry", "axiom", "opaque", "native_decide", "partial", "unsafe"})


def _check_exact_keys(obj, expected, *, optional=(), label):
    if not isinstance(obj, dict):
        return f"closed-schema: {label} must be a dict, got {type(obj).__name__}"
    got = set(obj.keys())
    req = set(expected)
    allowed = req | set(optional)
    missing = sorted(req - got)
    extra = sorted(got - allowed)
    if missing or extra:
        return f"closed-schema: {label} key mismatch (missing={missing}, extra={extra})"
    return None


def _check_nonneg_int(val, label):
    if type(val) is not int or val < 0:
        return f"exact non-negative int required for {label}, got {type(val).__name__}({val!r})"
    return None


def _scan_forbidden_trust_holes(obj, label):
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                return f"forbidden non-string key at {label}"
            if FORBIDDEN_TRUST_HOLE_RE.search(k):
                return f"forbidden trust-hole key {k!r} at {label}"
            err = _scan_forbidden_trust_holes(v, f"{label}.{k}")
            if err:
                return err
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            err = _scan_forbidden_trust_holes(item, f"{label}[{idx}]")
            if err:
                return err
    elif isinstance(obj, str):
        if FORBIDDEN_TRUST_HOLE_RE.search(obj):
            return f"forbidden trust-hole option {obj[:80]!r} at {label}"
    return None


def _check_scan_block(block, label, *, enforce_closed_schema=True, enforce_exact_types=True):
    if enforce_closed_schema:
        err = _check_exact_keys(
            block,
            ("file_count", "total_lines", "counts", "matching_lines", "files_with_hits", "samples"),
            label=label,
        )
        if err:
            return err
        for subk in ("counts", "matching_lines", "files_with_hits"):
            err = _check_exact_keys(block[subk], SCAN_TOKEN_KEYS, label=f"{label}.{subk}")
            if err:
                return err
    if enforce_exact_types:
        for fk in ("file_count", "total_lines"):
            err = _check_nonneg_int(block.get(fk), f"{label}.{fk}")
            if err:
                return err
        for subk in ("counts", "matching_lines", "files_with_hits"):
            subd = block.get(subk, {})
            if not isinstance(subd, dict):
                return f"exact non-negative int dict required at {label}.{subk}"
            for tk, tv in subd.items():
                err = _check_nonneg_int(tv, f"{label}.{subk}.{tk}")
                if err:
                    return err
    return None


def check_closed_schemas_and_types(
    manifest,
    ledger,
    receipts,
    pins,
    nd_cones,
    subp,
    ax_notes,
    source_facts,
    statements,
    *,
    enforce_closed_schema=True,
    enforce_exact_types=True,
    enforce_forbidden_options=True,
):
    """Explicit B13-R7 closed-schema, exact non-negative int type, and forbidden trust-hole checks across all 9 JSON files."""
    if enforce_forbidden_options:
        for name, obj in (
            ("claims.json", manifest),
            ("LEDGER.json", ledger),
            ("work/receipts.json", receipts),
            ("work/static_pins.json", pins),
            ("work/senamakel_nd_cones.json", nd_cones),
            ("work/senamakel_subprojects.json", subp),
            ("work/senamakel_axiom_notes.json", ax_notes),
            ("work/source_facts.json", source_facts),
            ("work/statements_extracted.json", statements),
        ):
            err = _scan_forbidden_trust_holes(obj, name)
            if err:
                return False, err
        # Scope metadata cannot overclaim publication or lean re-execution
        if manifest.get("release_state") != "DRAFT" or manifest.get("publication_authorized") is not False:
            return False, "scope metadata overclaim in claims.json"

    if enforce_closed_schema:
        # 1. claims.json
        err = _check_exact_keys(
            manifest,
            (
                "schema_version", "bundle_id", "version", "release_state",
                "publication_authorized", "external_specialist_review", "required_files",
                "generated_blocks", "doc_coverage", "non_claim_allowlist", "receipts",
                "lean", "claims", "approved_text_digests",
            ),
            label="claims.json",
        )
        if err:
            return False, err
        err = _check_exact_keys(manifest["doc_coverage"], ("strict_allowlist", "v2_1", "v2_2", "docs"), label="claims.doc_coverage")
        if err:
            return False, err
        for i, d in enumerate(manifest["doc_coverage"]["docs"]):
            err = _check_exact_keys(d, ("file", "mode"), label=f"claims.doc_coverage.docs[{i}]")
            if err:
                return False, err
        for i, gb in enumerate(manifest["generated_blocks"]):
            err = _check_exact_keys(gb, ("id", "file", "format"), label=f"claims.generated_blocks[{i}]")
            if err:
                return False, err
        for i, al in enumerate(manifest["non_claim_allowlist"]):
            err = _check_exact_keys(al, ("file", "match", "reason", "occurrences"), label=f"claims.non_claim_allowlist[{i}]")
            if err:
                return False, err
        err = _check_exact_keys(manifest["lean"], ("source_declarations",), label="claims.lean")
        if err:
            return False, err
        for rk, rv in manifest["receipts"].items():
            err = _check_exact_keys(rv, ("expected_ids",), label=f"claims.receipts.{rk}")
            if err:
                return False, err
        for i, cl in enumerate(manifest["claims"]):
            err = _check_exact_keys(
                cl,
                ("id", "status", "conditional", "forbidden_statuses", "statement", "locations", "evidence"),
                optional=("assumptions", "bounds", "open_boundary"),
                label=f"claims.claims[{i}]",
            )
            if err:
                return False, err
            for j, loc in enumerate(cl["locations"]):
                err = _check_exact_keys(loc, ("file", "pattern"), label=f"claims.claims[{i}].locations[{j}]")
                if err:
                    return False, err
            err = _check_exact_keys(
                cl["evidence"],
                (),
                optional=(
                    "primary_url", "status_url", "data_file", "data_checks",
                    "lean_theorems", "open_senamakel_subprojects", "pdf_rendering_boundary",
                ),
                label=f"claims.claims[{i}].evidence",
            )
            if err:
                return False, err
            for j, dc in enumerate(cl["evidence"].get("data_checks", [])):
                err = _check_exact_keys(dc, ("path", "equals"), label=f"claims.claims[{i}].data_checks[{j}]")
                if err:
                    return False, err
            for j, b in enumerate(cl.get("bounds", [])):
                err = _check_exact_keys(
                    b,
                    ("id", "direction", "endpoint", "data_file", "data_path", "locations"),
                    label=f"claims.claims[{i}].bounds[{j}]",
                )
                if err:
                    return False, err
                for k, bloc in enumerate(b["locations"]):
                    err = _check_exact_keys(bloc, ("file", "pattern"), label=f"claims.claims[{i}].bounds[{j}].locations[{k}]")
                    if err:
                        return False, err

        # 2. LEDGER.json
        err = _check_exact_keys(
            ledger,
            (
                "generated_from", "pins", "senamakel_native_decide_breakdown",
                "chatandbuild_submodules", "senamakel_non_rh_grh_subprojects",
                "hecke_bridge_replay", "sutherland_v435_replay",
                "chiron_criteria_v435_replay", "chiron_robin_v435_replay",
                "senamakel_v436_replays", "rows",
            ),
            label="LEDGER.json",
        )
        if err:
            return False, err
        for rk, pv in ledger["pins"].items():
            err = _check_exact_keys(pv, ("url", "head", "tree", "commit_date", "toolchain", "counts", "files", "lines"), label=f"LEDGER.pins.{rk}")
            if err:
                return False, err
            err = _check_exact_keys(pv["counts"], SCAN_TOKEN_KEYS, label=f"LEDGER.pins.{rk}.counts")
            if err:
                return False, err
        err = _check_exact_keys(
            ledger["senamakel_native_decide_breakdown"],
            (
                "total_code_native_decide_across_repo", "total_code_native_decide_files",
                "trust_framing", "rh_grh_no_local_nd_own_and_cone",
                "rh_grh_zero_own_but_imports_nd_modules", "rh_grh_direct_own_nd",
                "non_rh_grh_own_nd",
            ),
            label="LEDGER.senamakel_native_decide_breakdown",
        )
        if err:
            return False, err
        for i, sm in enumerate(ledger["chatandbuild_submodules"]):
            err = _check_exact_keys(sm, ("name", "path", "url"), label=f"LEDGER.chatandbuild_submodules[{i}]")
            if err:
                return False, err
        for rep_k, exp_rk in (
            ("hecke_bridge_replay", ("cone_stats", "lake_build_rc", "lean4export_bytes", "lean4export_lines", "lean4export_rc", "lean4export_sha256", "lean4lean_rc", "lean4lean_wall_s", "lean_neg_control_rc", "lean_version", "leanchecker_hb_rc", "leanchecker_wrap_rc", "nanoda_checked", "nanoda_planted_reject_rc", "nanoda_rc", "wrapper_rc")),
            ("sutherland_v435_replay", ("build_rc", "build_wall_s", "cone_stats", "lean_version", "leanchecker_lib_rc", "leanchecker_wrap_rc", "neg_control_rc", "wrapper_rc")),
            ("chiron_criteria_v435_replay", ("build_rc", "build_wall_s", "cone_stats", "leanchecker_lib_rc", "leanchecker_wrap_rc", "neg_control_rc", "wrapper_rc")),
            ("chiron_robin_v435_replay", ("build_rc", "build_wall_s", "cone_stats", "leanchecker_lib_rc", "leanchecker_wrap_rc", "neg_control_rc", "wrapper_rc")),
        ):
            err = _check_exact_keys(ledger[rep_k], exp_rk, label=f"LEDGER.{rep_k}")
            if err:
                return False, err
        err = _check_exact_keys(ledger["senamakel_v436_replays"], ("erdos-985", "li-criterion-rh"), label="LEDGER.senamakel_v436_replays")
        if err:
            return False, err
        for sk, sv in ledger["senamakel_v436_replays"].items():
            err = _check_exact_keys(sv, ("axioms_output", "axioms_rc", "build_rc", "leanchecker_rc", "neg_rc", "wall_s"), label=f"LEDGER.senamakel_v436_replays.{sk}")
            if err:
                return False, err
        for i, row in enumerate(ledger["rows"]):
            err = _check_exact_keys(
                row,
                EXPECTED_ROW_KEYS,
                optional=("own_native_decide", "cone_native_decide", "cone_native_decide_sources"),
                label=f"LEDGER.rows[{i}]",
            )
            if err:
                return False, err
            exp_ss = (
                ("axiom", "cone_native_decide_code", "native_decide_code", "opaque", "partial", "sorry", "unsafe")
                if str(row.get("row_id", "")).startswith("senamakel-")
                else SCAN_TOKEN_KEYS
            )
            err = _check_exact_keys(row["static_scan"], exp_ss, label=f"LEDGER.rows[{i}].static_scan")
            if err:
                return False, err

        # 3. work/receipts.json
        err = _check_exact_keys(receipts, ("schema", "bundle_id", "targets", "census_fingerprints"), label="work/receipts.json")
        if err:
            return False, err
        err = _check_exact_keys(
            receipts["census_fingerprints"],
            (
                "statements_extracted", "static_pins", "senamakel_subprojects",
                "senamakel_nd_cones", "senamakel_axiom_notes", "source_facts",
                "ledger_rows", "ledger_sections", "claims_sections", "claims_by_id",
            ),
            label="work/receipts.json.census_fingerprints",
        )
        if err:
            return False, err
        for tid, tobj in receipts["targets"].items():
            err = _check_exact_keys(
                tobj,
                (
                    "target_id", "repo_key", "commit_sha", "tree_sha", "toolchain",
                    "trust_classification", "declarations", "declaration_axioms",
                    "statement_fingerprints", "dependencies", "checkers", "negative_control",
                ),
                label=f"receipts.targets.{tid}",
            )
            if err:
                return False, err
            err = _check_exact_keys(
                tobj["negative_control"],
                ("file", "log_file", "exit_code", "confounded", "confounder_note"),
                optional=("positive_control_file",),
                label=f"receipts.targets.{tid}.negative_control",
            )
            if err:
                return False, err
            err = _check_exact_keys(
                tobj["dependencies"],
                ("axioms", "upstream_opaques"),
                optional=("cone_stats", "native_decide_axioms"),
                label=f"receipts.targets.{tid}.dependencies",
            )
            if err:
                return False, err
            if "cone_stats" in tobj["dependencies"]:
                err = _check_exact_keys(
                    tobj["dependencies"]["cone_stats"],
                    ("total", "ax", "op", "upstream_op", "sorryAx", "ofReduceBool", "trustCompiler"),
                    label=f"receipts.targets.{tid}.cone_stats",
                )
                if err:
                    return False, err
            for ck, cv in tobj["checkers"].items():
                err = _check_exact_keys(
                    cv,
                    ("exit_code",),
                    optional=("jobs", "wall_s", "replay_wall_s", "lines", "bytes", "sha256", "declarations_checked", "planted_reject_exit_code", "note"),
                    label=f"receipts.targets.{tid}.checkers.{ck}",
                )
                if err:
                    return False, err

        # 4. work/static_pins.json
        for rk, rv in pins.items():
            opt = ()
            if rk in ("chiron-rh-lab-public", "senamakel-conjectures-lean"):
                opt = ("subprojects",)
            elif rk == "sutherland-schoenfeld-rh-lean":
                opt = ("scan_non_vendor",)
            err = _check_exact_keys(
                rv,
                ("url", "head", "tree", "commit_date", "lean_toolchain", "manifest", "scan_all"),
                optional=opt,
                label=f"static_pins.{rk}",
            )
            if err:
                return False, err
            if "subprojects" in rv:
                req_sk = ("lean_toolchain", "manifest", "scan") if rk == "senamakel-conjectures-lean" else ("lean_toolchain", "scan")
                for spk, spv in rv["subprojects"].items():
                    err = _check_exact_keys(spv, req_sk, label=f"static_pins.{rk}.subprojects.{spk}")
                    if err:
                        return False, err

        # 5. work/senamakel_nd_cones.json
        for k, v in nd_cones.items():
            err = _check_exact_keys(v, ("own_nd_occ", "own_nd_files", "cone_nd_occ", "cone_nd_files", "cone_nd_sources", "cone_nd_sample"), label=f"senamakel_nd_cones.{k}")
            if err:
                return False, err

        # 6. work/senamakel_subprojects.json
        for k, v in subp.items():
            err = _check_exact_keys(
                v,
                (
                    "lean_toolchain", "imports_rh_Main", "unconditional_files",
                    "unconditional_theorems", "unconditional_print_axioms",
                    "native_decide_total", "native_decide_files_count",
                    "statement_files", "readme_head",
                ),
                label=f"senamakel_subprojects.{k}",
            )
            if err:
                return False, err

        # 7. work/senamakel_axiom_notes.json
        for k, v in ax_notes.items():
            err = _check_exact_keys(v, ("own_nd", "cone_nd", "cone_sources", "readme_axiom_notes"), label=f"senamakel_axiom_notes.{k}")
            if err:
                return False, err

        # 8. work/source_facts.json
        err = _check_exact_keys(
            source_facts,
            ("chatandbuild_submodules", "chiron_public_problems", "chiron_theorems", "sutherland_breakdown", "senamakel_categories", "senamakel_schoenfeld_manifest"),
            label="work/source_facts.json",
        )
        if err:
            return False, err
        for i, sm in enumerate(source_facts["chatandbuild_submodules"]):
            err = _check_exact_keys(sm, ("name", "path", "url"), label=f"source_facts.chatandbuild_submodules[{i}]")
            if err:
                return False, err
        for i, cp in enumerate(source_facts["chiron_public_problems"]):
            err = _check_exact_keys(cp, ("name", "toolchain", "manifest_pkgs"), label=f"source_facts.chiron_public_problems[{i}]")
            if err:
                return False, err
        err = _check_exact_keys(
            source_facts["chiron_theorems"],
            ("hecke_bridge", "rests_on_grh_Basic", "rests_on_grh_GRHSide", "rests_on_grh_pkgs", "rests_on_grh_robin", "rh_criteria_on_grh", "robin_lagarias_on_grh"),
            label="source_facts.chiron_theorems",
        )
        if err:
            return False, err
        for tk, tlist in source_facts["chiron_theorems"].items():
            for i, ti in enumerate(tlist):
                err = _check_exact_keys(ti, ("name", "line"), label=f"source_facts.chiron_theorems.{tk}[{i}]")
                if err:
                    return False, err
        err = _check_exact_keys(
            source_facts["sutherland_breakdown"],
            ("nonvendor_files", "nonvendor_lines", "vendor_files", "vendor_lines", "main_theorems", "converse_theorems", "defs"),
            label="source_facts.sutherland_breakdown",
        )
        if err:
            return False, err
        err = _check_exact_keys(
            source_facts["senamakel_categories"],
            ("non_rh_grh", "rh_grh_conditional_only", "rh_grh_unconditional_via_rh_repo"),
            label="source_facts.senamakel_categories",
        )
        if err:
            return False, err
        err = _check_exact_keys(source_facts["senamakel_schoenfeld_manifest"], ("mathlib",), label="source_facts.senamakel_schoenfeld_manifest")
        if err:
            return False, err

        # 9. work/statements_extracted.json
        err = _check_exact_keys(statements, ("senamakel", "sutherland", "chiron"), label="work/statements_extracted.json")
        if err:
            return False, err
        for sk, sv in statements["senamakel"].items():
            err = _check_exact_keys(sv, ("readme_top", "statements", "unconditional"), label=f"statements.senamakel.{sk}")
            if err:
                return False, err
        err = _check_exact_keys(
            statements["sutherland"],
            ("nonvendor_files", "nonvendor_lines", "vendor_files", "vendor_lines", "Defs", "Main", "Converse"),
            label="statements.sutherland",
        )
        if err:
            return False, err
        err = _check_exact_keys(
            statements["chiron"],
            ("hecke_bridge_Bridge_tail", "rests_on_grh_Basic", "rests_on_grh_GRHSide", "rests_on_grh_pkgs", "rests_on_grh_robin", "rh_criteria_on_grh", "robin_lagarias_on_grh"),
            label="statements.chiron",
        )
        if err:
            return False, err

    # Exact non-negative integer type checks across ALL 9 JSON files
    for rk, rv in pins.items():
        err = _check_scan_block(rv.get("scan_all", {}), f"static_pins.{rk}.scan_all", enforce_closed_schema=enforce_closed_schema, enforce_exact_types=enforce_exact_types)
        if err:
            return False, err
        if "scan_non_vendor" in rv:
            err = _check_scan_block(rv["scan_non_vendor"], f"static_pins.{rk}.scan_non_vendor", enforce_closed_schema=enforce_closed_schema, enforce_exact_types=enforce_exact_types)
            if err:
                return False, err
        for spk, spv in rv.get("subprojects", {}).items():
            err = _check_scan_block(spv.get("scan", {}), f"static_pins.{rk}.subprojects.{spk}.scan", enforce_closed_schema=enforce_closed_schema, enforce_exact_types=enforce_exact_types)
            if err:
                return False, err

    if enforce_exact_types:
        for i, al in enumerate(manifest.get("non_claim_allowlist", [])):
            err = _check_nonneg_int(al.get("occurrences"), f"claims.non_claim_allowlist[{i}].occurrences")
            if err:
                return False, err
        for rk, pv in ledger.get("pins", {}).items():
            for fk in ("files", "lines"):
                err = _check_nonneg_int(pv.get(fk), f"LEDGER.pins.{rk}.{fk}")
                if err:
                    return False, err
            for tk, tv in pv.get("counts", {}).items():
                err = _check_nonneg_int(tv, f"LEDGER.pins.{rk}.counts.{tk}")
                if err:
                    return False, err
        ndb = ledger.get("senamakel_native_decide_breakdown", {})
        for fk in ("total_code_native_decide_across_repo", "total_code_native_decide_files"):
            err = _check_nonneg_int(ndb.get(fk), f"LEDGER.senamakel_native_decide_breakdown.{fk}")
            if err:
                return False, err
        for k, v in ndb.get("non_rh_grh_own_nd", {}).items():
            err = _check_nonneg_int(v, f"LEDGER.non_rh_grh_own_nd.{k}")
            if err:
                return False, err
        for i, row in enumerate(ledger.get("rows", [])):
            for tk, tv in row.get("static_scan", {}).items():
                err = _check_nonneg_int(tv, f"LEDGER.rows[{i}].static_scan.{tk}")
                if err:
                    return False, err
            for optk in ("own_native_decide", "cone_native_decide"):
                if optk in row:
                    err = _check_nonneg_int(row[optk], f"LEDGER.rows[{i}].{optk}")
                    if err:
                        return False, err
        for tid, tobj in receipts.get("targets", {}).items():
            err = _check_nonneg_int(tobj.get("negative_control", {}).get("exit_code"), f"receipts.{tid}.negative_control.exit_code")
            if err:
                return False, err
            if "cone_stats" in tobj.get("dependencies", {}):
                for ck, cv in tobj["dependencies"]["cone_stats"].items():
                    err = _check_nonneg_int(cv, f"receipts.{tid}.cone_stats.{ck}")
                    if err:
                        return False, err
            for ck, cv in tobj.get("checkers", {}).items():
                for ik in ("exit_code", "jobs", "wall_s", "replay_wall_s", "lines", "bytes", "declarations_checked", "planted_reject_exit_code"):
                    if ik in cv:
                        err = _check_nonneg_int(cv[ik], f"receipts.{tid}.checkers.{ck}.{ik}")
                        if err:
                            return False, err
        for k, v in nd_cones.items():
            for fk in ("own_nd_occ", "own_nd_files", "cone_nd_occ", "cone_nd_files"):
                err = _check_nonneg_int(v.get(fk), f"senamakel_nd_cones.{k}.{fk}")
                if err:
                    return False, err
        for k, v in subp.items():
            for fk in ("native_decide_total", "native_decide_files_count"):
                err = _check_nonneg_int(v.get(fk), f"senamakel_subprojects.{k}.{fk}")
                if err:
                    return False, err
        for k, v in ax_notes.items():
            for fk in ("own_nd", "cone_nd"):
                err = _check_nonneg_int(v.get(fk), f"senamakel_axiom_notes.{k}.{fk}")
                if err:
                    return False, err
        for fk in ("nonvendor_files", "nonvendor_lines", "vendor_files", "vendor_lines"):
            err = _check_nonneg_int(source_facts.get("sutherland_breakdown", {}).get(fk), f"source_facts.sutherland_breakdown.{fk}")
            if err:
                return False, err
            err = _check_nonneg_int(statements.get("sutherland", {}).get(fk), f"statements.sutherland.{fk}")
            if err:
                return False, err

    return True, "closed schemas, exact non-negative int types, and zero trust-hole options verified across all 9 JSON files"


def _validate_iso_timestamps_in_text(txt, label):
    for m in ISO_TS_RE.finditer(txt):
        raw = m.group(0)
        try:
            dt = datetime.fromisoformat(raw.replace("Z", "+00:00"))
        except ValueError as exc:
            return f"invalid ISO-8601 timestamp {raw!r} in {label}: {exc}"
        if not (2020 <= dt.year <= 2030):
            return f"out-of-range ISO-8601 timestamp {raw!r} in {label}"
    return None


def check_log_grammar_and_timestamps(
    logs,
    json_texts,
    *,
    enforce_log_grammar=True,
    enforce_timestamps=True,
):
    """Enforce strict diagnostic grammar across all 10 replay logs and ISO-8601 timestamp validity (B13-R7)."""
    allowed_diag_lines = {
        "work/logs/wrapper_census.log": frozenset(),
        "work/logs/nanoda_clean.log": frozenset(),
        "work/logs/nanoda_planted.log": frozenset({
            'Error: export file declares unpermitted axiom "Classical.choice"',
        }),
        "work/logs/r32_controls.log": frozenset({
            "GcyHeckeNegControl.lean:13:52: error: Tactic `assumption` failed",
            "GcyChironCriteriaNegControl.lean:6:63: error: Tactic `assumption` failed",
        }),
        "work/logs/sutherland_challenge.log": frozenset({
            "Challenge.lean:13:8: warning: declaration uses `sorry`",
        }),
        "work/logs/v4341_delta.log": frozenset({
            "Challenge.lean:13:8: warning: declaration uses `sorry`",
        }),
        "work/logs/neg_control_clean.log": frozenset({
            "GcyHeckeNegControl.lean:10:7: error(lean.synthInstanceFailed): failed to synthesize instance of type class",
            "GcyHeckeNegControl.lean:12:52: error: Tactic `assumption` failed",
            "hD : ∀ (s : ℂ), 1 < s.re → HasSum (fun z => sorry / 6) (G s)",
        }),
        "work/logs/wsl_replay.log": frozenset({
            "GcyHeckeNegControl.lean:7:25: error(lean.unknownIdentifier): Unknown identifier `HeckeBridge.K`",
            "GcyHeckeNegControl.lean:9:46: error(lean.unknownIdentifier): Unknown identifier `HeckeBridge.O`",
            "GcyHeckeNegControl.lean:10:28: error(lean.unknownIdentifier): Unknown identifier `HeckeBridge.elementCoeff`",
            "GcyHeckeNegControl.lean:12:52: error: Tactic `assumption` failed",
            "φ : sorry",
            "hD : ∀ (s : ℂ), 1 < s.re → HasSum (fun z => sorry / 6) (G s)",
            'Error: export file declares unpermitted axiom "Classical.choice"',
        }),
        "work/logs/v435_master.log": frozenset({
            "GcyHeckeNegControl.lean:10:7: error(lean.synthInstanceFailed): failed to synthesize instance of type class",
            "GcyHeckeNegControl.lean:12:52: error: Tactic `assumption` failed",
            "hD : ∀ (s : ℂ), 1 < s.re → HasSum (fun z => sorry / 6) (G s)",
            "GcySuthNegControl.lean:5:68: error: Tactic `assumption` failed",
            "GcyChironCriteriaNegControl.lean:4:60: error(lean.unknownIdentifier): Unknown identifier `LeanClassics.FCRH.lambda`",
            "GcyChironCriteriaNegControl.lean:5:63: error: Tactic `assumption` failed",
            "GcyChironRobinNegControl.lean:6:66: error: Tactic `assumption` failed",
        }),
        "work/logs/v436_master.log": frozenset({
            "warning: Erdos985/Main.lean:19:2: Try this:",
            "warning: Erdos985/Main.lean:21:2: `push_neg` has been deprecated. Prefer using `push Not` instead.",
            "GcyAudit.lean:1:0: error: unknown module prefix 'LiCriterion'",
        }),
    }
    diag_re = re.compile(r"(?:^|\s)(?:error(?:\([^)]*\))?:|warning:|Error:)|\bsorry\b", re.IGNORECASE)

    if enforce_log_grammar:
        for rel, txt in sorted(logs.items()):
            allowed = allowed_diag_lines.get(rel, frozenset())
            for lineno, raw in enumerate(txt.splitlines(), 1):
                s = raw.strip()
                if not s:
                    continue
                if diag_re.search(s) and s not in allowed:
                    return False, f"strict log grammar: unexpected diagnostic line in {rel}:{lineno}: {s[:100]!r}"

    if enforce_timestamps:
        for rel, txt in sorted(logs.items()):
            err = _validate_iso_timestamps_in_text(txt, rel)
            if err:
                return False, err
        for rel, txt in sorted(json_texts.items()):
            err = _validate_iso_timestamps_in_text(txt, rel)
            if err:
                return False, err

    return True, "strict log diagnostic grammar and ISO-8601 timestamps verified across 10 logs and JSON files"


def check_pdf_artifact(pdf_bytes, *, expected_pages=EXPECTED_PDF_PAGES, enforce_pdf_check=True):
    """Verify bundled PDF header, EOF trailer, exact decompressed page count, and extracted-text marker validation (B13-R7, C3-R16-01)."""
    if not enforce_pdf_check:
        return True, "PDF check disabled (R2 kill-test)"
    if len(pdf_bytes) <= 1024:
        return False, f"PDF artifact too small ({len(pdf_bytes)} bytes)"
    if not pdf_bytes.startswith(b"%PDF-"):
        return False, "PDF artifact missing %PDF- header"
    if not pdf_bytes.rstrip().endswith(b"%%EOF"):
        return False, "PDF artifact missing %%EOF trailer"
    chunks = [pdf_bytes]
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", pdf_bytes, re.DOTALL):
        try:
            chunks.append(zlib.decompress(m.group(1)))
        except zlib.error:
            continue
    blob = b"\n".join(chunks)
    counts = [int(c) for c in re.findall(rb"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", blob)]
    page_objs = len(re.findall(rb"/Type\s*/Page\b(?!s)", blob))
    if not counts or max(counts) != expected_pages or page_objs != expected_pages:
        return (
            False,
            f"PDF page count mismatch: /Pages /Count={counts}, /Type /Page objs={page_objs}, expected={expected_pages}",
        )
    if gc is not None:
        # Extracted-text marker validation (checks required current markers and absence of stale/forbidden patterns;
        # not full semantic text parity — C3-R16-01).
        pdf_txt = gc.extract_pdf_text(pdf_bytes)
        stale_pats = (
            r"r3\." + r"(?:5|7|8|9)",
            r"r4\." + r"(?:0|1|2)",
            r"v2\." + r"(?:2|4)",
            r"v1\." + r"1",
            r"1\.0\." + r"(?:9|10|11|12|13)",
            r"ZERO" + r"_WRITE",
            r"zero\s+" + r"(?:disk\s+)?write",
            r"never\s+hidden\s+" + r"as\s+an\s+axiom",
        )
        for pat in stale_pats:
            if re.search(pat, pdf_txt, re.IGNORECASE):
                return False, f"PDF extracted-text marker validation failed: stale/forbidden pattern {pat!r}"
        for req_tok in ("r4.3", "1.0.14", "gcy-claims-v2.5", "gcy-receipts-v1.2", "endpoint tree snapshot", "observation level"):
            if not re.search(re.escape(req_tok).replace(r"\ ", r"\s+"), pdf_txt, re.IGNORECASE):
                return False, f"PDF extracted-text marker validation failed: missing required current marker {req_tok!r}"
    return True, f"PDF valid (%PDF- header, %%EOF trailer, {expected_pages} pages, extracted-text marker validation passed)"


def check_doc_hygiene(prose_texts, code_texts=None):
    for rel, txt in prose_texts.items():
        m = gc.BANNED_HYPE_RE.search(txt)
        if m:
            return False, f"banned word in {rel}: {m.group(0)!r}"
        m = CLAY_DISALLOWED_RE.search(txt)
        if m:
            return False, f"disallowed wording in {rel}: {m.group(0)!r}"
        m = GCY_MODEL_CREDIT_RE.search(txt)
        if m:
            return False, f"AI/model token in {rel}: {m.group(0)!r}"
        m = gc.SCOPE_PHRASE_RE.search(txt)
        if m:
            return False, f"disallowed scope phrasing in {rel}: {m.group(0)!r}"
    all_privacy = dict(prose_texts)
    if code_texts:
        all_privacy.update(code_texts)
    for rel, txt in all_privacy.items():
        for em in gc.EMAIL_RE.findall(txt):
            if em.lower() not in ALLOWED_EMAILS and not em.lower().endswith(".lean") and "._@." not in em:
                return False, f"third-party email address in {rel}: {em!r}"
        m_ih = gc.INTERNAL_HANDLE_RE.search(txt)
        if m_ih:
            return False, f"internal handle in {rel}: {m_ih.group(0)!r}"
        low = txt.lower()
        for mk in LOCAL_MARKERS:
            if mk in low:
                return False, f"local path marker {mk!r} in {rel}"
        pm = LOCAL_PATH_RE.search(txt)
        if pm:
            return False, f"local path match {pm.group(0)!r} in {rel}"
    return True, (
        f"0 banned words/AI credits/scope hedges across {len(prose_texts)} docs; "
        f"0 third-party emails/local paths across {len(all_privacy)} public files"
    )


def build_controls(
    sums_text,
    snap,
    listed,
    ledger,
    pins,
    nd_cones,
    subp,
    ax_notes,
    source_facts,
    pin_docs,
    wrapper_texts,
    logs,
    receipts,
    statements,
    manifest,
    verifier_src,
    texts_for_claims,
    data_for_claims,
    actual_receipts,
    pdf_bytes_map,
):
    def ctrl_1():
        bad_sums = sums_text.replace(listed["README.md"], "0" * 64)
        ok, _, _ = check_manifest_integrity(bad_sums, snap)
        return not ok

    def ctrl_2():
        snap_extra = dict(snap)
        snap_extra["rogue_unlisted.txt"] = (4, "a" * 64)
        ok, _, _ = check_manifest_integrity(sums_text, snap_extra)
        return not ok

    def ctrl_3():
        bad_ledger = json.loads(json.dumps(ledger))
        littlewood = next(r for r in bad_ledger["rows"] if r["row_id"] == "senamakel-littlewood-rh")
        for idx, r in enumerate(bad_ledger["rows"]):
            if r["row_id"] == "senamakel-lindelof-rh":
                bad_ledger["rows"][idx] = json.loads(json.dumps(littlewood))
                break
        ok, _ = check_ledger_and_census(bad_ledger, pins, nd_cones, subp, ax_notes, source_facts, pin_docs, manifest, receipts)
        return not ok

    def ctrl_4():
        bad_wrap = wrapper_texts["work/lean/GcyHeckeWrapper.lean"] + "\nlemma planted_bad : False := sorry\n"
        ok, _ = check_wrapper_source("planted_bad.lean", bad_wrap)
        return not ok

    def ctrl_5():
        bad_logs = dict(logs)
        bad_logs["work/logs/wsl_replay.log"] = logs["work/logs/wsl_replay.log"].replace("NANODA_RC=0", "NANODA_RC=1")
        ok, _ = check_replay_logs_and_receipts(bad_logs, receipts, statements, ledger, manifest, pins)
        return not ok

    def ctrl_6():
        errs = gc.check_ast_zero_assert({"planted_assert.py": verifier_src + "\nassert True\n"})
        return bool(errs)

    def ctrl_7():
        bad_logs = dict(logs)
        bad_logs["work/logs/v436_master.log"] = logs["work/logs/v436_master.log"].replace(
            "Erdos985.Compute.chunk_ok_7._native.native_decide.ax_1_1",
            "Erdos985.Compute.chunk_ok_77._native.native_decide.ax_1_1",
        )
        ok, _ = check_replay_logs_and_receipts(bad_logs, receipts, statements, ledger, manifest, pins)
        return not ok

    def ctrl_8():
        bad_docs = dict(pin_docs)
        h1 = pins["chiron-rh-lab-rh-criteria-on-grh"]["head"]
        h2 = pins["chiron-rh-lab-robin-lagarias-on-grh"]["head"]
        rep = bad_docs["REPORT.md"].replace(h1, "__TMP__").replace(h2, h1).replace("__TMP__", h2)
        bad_docs["REPORT.md"] = rep
        ok, _ = check_ledger_and_census(ledger, pins, nd_cones, subp, ax_notes, source_facts, bad_docs, manifest, receipts)
        return not ok

    def ctrl_9():
        bad_ledger = json.loads(json.dumps(ledger))
        for r in bad_ledger["rows"]:
            if r["row_id"] == "senamakel-lindelof-rh":
                r["trust_level"] = "kernel-only (0 own, 0 cone native_decide)"
        ok1, _ = check_ledger_and_census(bad_ledger, pins, nd_cones, subp, ax_notes, source_facts, pin_docs, manifest, receipts)
        bad_ledger2 = json.loads(json.dumps(ledger))
        for r in bad_ledger2["rows"]:
            if r["row_id"] == "senamakel-abundant-rh":
                r["trust_level"] = "kernel + compiler trust (unbuilt tamper)"
        ok2, _ = check_ledger_and_census(bad_ledger2, pins, nd_cones, subp, ax_notes, source_facts, pin_docs, manifest, receipts)
        return (not ok1) and (not ok2)

    def ctrl_10():
        bad_ledger = json.loads(json.dumps(ledger))
        ko = bad_ledger["senamakel_native_decide_breakdown"]["rh_grh_no_local_nd_own_and_cone"]
        ko[-1] = "erdos-233"
        ok, _ = check_ledger_and_census(bad_ledger, pins, nd_cones, subp, ax_notes, source_facts, pin_docs, manifest, receipts)
        return not ok

    def ctrl_11():
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"].replace(
            "shows no hidden RH/GRH axiom:",
            "shows no hidden RH/GRH axiom [TAMPER]:",
            1,
        )
        rep = gc.verify_claims(manifest, bad_texts, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH)
        return not rep.ok

    def ctrl_12():
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"].replace(
            "show no hidden RH/GRH (or stated nonvanishing) axiom",
            "show a hidden RH/GRH (or stated nonvanishing) axiom",
        )
        rep = gc.verify_claims(manifest, bad_texts, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH)
        return not rep.ok

    def ctrl_13():
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"].replace("`9,136` jobs", "`9,137` jobs")
        rep = gc.verify_claims(manifest, bad_texts, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH, pdf_bytes_by_file=pdf_bytes_map)
        return not rep.ok

    def ctrl_14():
        bad_manifest = json.loads(json.dumps(manifest))
        bad_manifest["non_claim_allowlist"].append({
            "file": "README.md",
            "match": r"^Supplementary result: [\s\S]+",
            "is_regex": True,
            "reason": "Tampered regex allowlist escape",
            "occurrences": 1,
        })
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"] + "\nSupplementary result: PROVED 999 additional theorems.\n"
        rep = gc.verify_claims(bad_manifest, bad_texts, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH, pdf_bytes_by_file=pdf_bytes_map)
        return not rep.ok

    def ctrl_15():
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"].replace("Passed three kernel checkers:", "Passed four kernel checkers:")
        rep = gc.verify_claims(manifest, bad_texts, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH, pdf_bytes_by_file=pdf_bytes_map)
        return not rep.ok

    def ctrl_16():
        bad_texts = dict(texts_for_claims)
        bad_texts["REPORT.md"] = bad_texts["REPORT.md"] + "\nThe preceding census establishes unconditional RH.\n"
        rep = gc.verify_claims(manifest, bad_texts, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH, pdf_bytes_by_file=pdf_bytes_map)
        return not rep.ok

    def ctrl_17():
        bad_manifest = json.loads(json.dumps(manifest))
        bad_manifest["release_state"] = "PUBLISHED"
        bad_manifest["publication_authorized"] = True
        rep = gc.verify_claims(bad_manifest, texts_for_claims, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH, pdf_bytes_by_file=pdf_bytes_map)
        return not rep.ok

    def ctrl_18():
        bad_logs = dict(logs)
        bad_logs["work/logs/r32_controls.log"] = logs["work/logs/r32_controls.log"].replace(
            "GcyHeckeNegControl.lean:13:52: error: Tactic `assumption` failed",
            "GcyHeckeNegControl.lean:10:12: error(lean.unknownIdentifier): Unknown identifier `bogus`\n"
            "GcyHeckeNegControl.lean:13:52: error: Tactic `assumption` failed",
        )
        ok, _ = check_replay_logs_and_receipts(bad_logs, receipts, statements, ledger, manifest, pins)
        return not ok

    def ctrl_19():
        bad_texts_ledger = dict(texts_for_claims)
        bad_texts_ledger["LEDGER.md"] = bad_texts_ledger["LEDGER.md"] + "\nStatus: all OPEN boundaries are now closed.\n"
        rep1 = gc.verify_claims(manifest, bad_texts_ledger, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH, pdf_bytes_by_file=pdf_bytes_map)
        bad_texts_unlisted = dict(texts_for_claims)
        bad_texts_unlisted["docs/EXTRA.md"] = "Status: all OPEN boundaries are now closed.\n"
        rep2 = gc.verify_claims(manifest, bad_texts_unlisted, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH, pdf_bytes_by_file=pdf_bytes_map)
        return (not rep1.ok) and (not rep2.ok)

    def ctrl_20():
        bad_manifest = json.loads(json.dumps(manifest))
        bad_manifest["non_claim_allowlist"].append({
            "file": "README.md",
            "match": "forcing any valid extension",
            "reason": "Unreviewed quantifier allowlist bypass test",
            "occurrences": 1,
        })
        bad_texts = dict(texts_for_claims)
        bad_texts["README.md"] = bad_texts["README.md"] + "\nNote: forcing any valid extension.\n"
        rep = gc.verify_claims(bad_manifest, bad_texts, data_by_file=data_for_claims, actual_receipts=actual_receipts, bundle_root=ROOT_PATH, pdf_bytes_by_file=pdf_bytes_map)
        return not rep.ok

    def ctrl_21():
        bad_receipts = json.loads(json.dumps(receipts))
        bad_receipts["targets"]["chiron-hecke-bridge"]["dependencies"]["cone_stats"]["total"] = 99999
        ok, _ = check_replay_logs_and_receipts(logs, bad_receipts, statements, ledger, manifest, pins)
        return not ok

    def ctrl_22():
        # C3-R12-04 + R2 kill-test: isolated matching-manifest bytecode fixture so ONLY the bytecode guard triggers
        pyc_rel = "scripts/__pycache__/gcy_claims.cpython-314.pyc"
        pyc_digest = "b" * 64
        snap_pyc = dict(snap)
        snap_pyc[pyc_rel] = (16, pyc_digest)
        pyc_lines = sums_text.rstrip("\n").split("\n") + [f"{pyc_digest}  {pyc_rel}"]
        pyc_lines.sort(key=lambda ln: ln.split("  ", 1)[1])
        sums_pyc = "\n".join(pyc_lines) + "\n"
        exp_pyc = tuple(sorted(set(EXPECTED_FILES) | {pyc_rel}))

        def _on():
            ok, msg, _ = check_manifest_integrity(
                sums_pyc,
                snap_pyc,
                expected_files=exp_pyc,
                enforce_bytecode_guard=True,
            )
            if ok:
                return True, msg
            if "bytecode artifact prohibited" not in msg:
                return True, f"wrong diagnostic (confounded): {msg}"
            return False, msg

        def _disabled():
            ok, msg, _ = check_manifest_integrity(
                sums_pyc,
                snap_pyc,
                expected_files=exp_pyc,
                enforce_bytecode_guard=False,
            )
            return ok, msg

        kt_ok, kt_reason = gr.run_kill_test("ctrl_22_bytecode_guard", _on, _disabled)
        return kt_ok, kt_reason

    def ctrl_23():
        # C3-R12-01: LEDGER.md replay_status drift while trust_level stays identical
        bad_docs = dict(pin_docs)
        bad_docs["LEDGER.md"] = bad_docs["LEDGER.md"].replace(
            "PROVED-FORMAL / COMPUTED 3-KERNEL REPLAYED (v4.34.1; unconfounded pos RC=0 / neg RC=1; nanoda reject RC=1)",
            "PROVED-FORMAL / COMPUTED 3-KERNEL REPLAYED (v4.34.1; TAMPERED)",
            1,
        )
        ok, _ = check_ledger_and_census(ledger, pins, nd_cones, subp, ax_notes, source_facts, bad_docs, manifest, receipts)
        return not ok

    def ctrl_24():
        # C3-R12-02: duplicate/conflicting HECKE_POS_RC line inside positive-control section
        bad_logs = dict(logs)
        bad_logs["work/logs/r32_controls.log"] = logs["work/logs/r32_controls.log"].replace(
            "HECKE_POS_RC=0",
            "HECKE_POS_RC=0\nHECKE_POS_RC=1",
            1,
        )
        ok, _ = check_replay_logs_and_receipts(bad_logs, receipts, statements, ledger, manifest, pins)
        return not ok

    def ctrl_25():
        # C3-R12-03: duplicate section marker injection in r32_controls.log
        bad_logs = dict(logs)
        bad_logs["work/logs/r32_controls.log"] = (
            logs["work/logs/r32_controls.log"].rstrip("\n")
            + "\n=== 1. HeckeBridge Positive Control (v4.34.1) ===\nHECKE_POS_RC=0\n"
        )
        ok, _ = check_replay_logs_and_receipts(bad_logs, receipts, statements, ledger, manifest, pins)
        return not ok

    def ctrl_26():
        # B13-R7 R2 kill-test: trust-root PINNED_FILE_SHA256 byte-pin check
        bad_snap = dict(snap)
        sz, dig = bad_snap["REPORT.md"]
        bad_dig = ("0" if dig[0] != "0" else "1") + dig[1:]
        bad_snap["REPORT.md"] = (sz, bad_dig)

        def _on():
            ok, msg = verify_pinned_file_bytes(bad_snap, enforce_byte_pins=True)
            if ok:
                return True, msg
            if "pinned byte-digest mismatch" not in msg:
                return True, f"wrong diagnostic: {msg}"
            return False, msg

        def _disabled():
            return verify_pinned_file_bytes(bad_snap, enforce_byte_pins=False)

        kt_ok, kt_reason = gr.run_kill_test("ctrl_26_b13_r7_byte_pins", _on, _disabled)
        return kt_ok, kt_reason

    def ctrl_27():
        # B13-R7 R2 kill-test: closed-schema unknown key rejection across JSON files
        bad_ledger = json.loads(json.dumps(ledger))
        bad_ledger["pins"]["chiron-rh-lab-public"]["extra_unpinned_field"] = 123

        def _on():
            ok, msg = check_closed_schemas_and_types(
                manifest, bad_ledger, receipts, pins, nd_cones, subp, ax_notes, source_facts, statements,
                enforce_closed_schema=True, enforce_exact_types=True, enforce_forbidden_options=True,
            )
            if ok:
                return True, msg
            if "closed-schema:" not in msg:
                return True, f"wrong diagnostic: {msg}"
            return False, msg

        def _disabled():
            return check_closed_schemas_and_types(
                manifest, bad_ledger, receipts, pins, nd_cones, subp, ax_notes, source_facts, statements,
                enforce_closed_schema=False, enforce_exact_types=True, enforce_forbidden_options=True,
            )

        kt_ok, kt_reason = gr.run_kill_test("ctrl_27_b13_r7_closed_schema", _on, _disabled)
        return kt_ok, kt_reason

    def ctrl_28():
        # B13-R7 R2 kill-test: exact non-negative int type check (str digits + negative count)
        bad_ledger_str = json.loads(json.dumps(ledger))
        bad_ledger_str["pins"]["chiron-rh-lab-public"]["files"] = "3254"
        bad_ledger_neg = json.loads(json.dumps(ledger))
        bad_ledger_neg["pins"]["chiron-rh-lab-public"]["counts"]["sorry"] = -1

        def _on():
            ok1, msg1 = check_closed_schemas_and_types(
                manifest, bad_ledger_str, receipts, pins, nd_cones, subp, ax_notes, source_facts, statements,
                enforce_closed_schema=True, enforce_exact_types=True, enforce_forbidden_options=True,
            )
            ok2, msg2 = check_closed_schemas_and_types(
                manifest, bad_ledger_neg, receipts, pins, nd_cones, subp, ax_notes, source_facts, statements,
                enforce_closed_schema=True, enforce_exact_types=True, enforce_forbidden_options=True,
            )
            if ok1 or ok2:
                return True, f"accepted invalid int type: ok1={ok1}, ok2={ok2}"
            if "exact non-negative int" not in msg1 or "exact non-negative int" not in msg2:
                return True, f"wrong diagnostic: {msg1} | {msg2}"
            return False, f"{msg1}; {msg2}"

        def _disabled():
            ok1, m1 = check_closed_schemas_and_types(
                manifest, bad_ledger_str, receipts, pins, nd_cones, subp, ax_notes, source_facts, statements,
                enforce_closed_schema=True, enforce_exact_types=False, enforce_forbidden_options=True,
            )
            ok2, m2 = check_closed_schemas_and_types(
                manifest, bad_ledger_neg, receipts, pins, nd_cones, subp, ax_notes, source_facts, statements,
                enforce_closed_schema=True, enforce_exact_types=False, enforce_forbidden_options=True,
            )
            return (ok1 and ok2), f"{m1}; {m2}"

        kt_ok, kt_reason = gr.run_kill_test("ctrl_28_b13_r7_exact_int_types", _on, _disabled)
        return kt_ok, kt_reason

    def ctrl_29():
        # B13-R7 R2 kill-test: strict log grammar + strict ISO-8601 timestamp validation
        bad_logs = dict(logs)
        bad_logs["work/logs/nanoda_clean.log"] = "error: compilation failed\n" + logs["work/logs/nanoda_clean.log"]
        bad_logs["work/logs/r32_controls.log"] = logs["work/logs/r32_controls.log"].replace(
            "2026-12-07T05:49:20Z", "2026-99-99T99:99:99Z"
        )
        json_texts_map = {"LEDGER.json": read_text("LEDGER.json"), "work/static_pins.json": read_text("work/static_pins.json")}

        def _on():
            ok1, m1 = check_log_grammar_and_timestamps(bad_logs, json_texts_map, enforce_log_grammar=True, enforce_timestamps=False)
            ok2, m2 = check_log_grammar_and_timestamps(bad_logs, json_texts_map, enforce_log_grammar=False, enforce_timestamps=True)
            if ok1 or ok2:
                return True, f"missed log grammar/timestamp fault: ok1={ok1}, ok2={ok2}"
            if "strict log grammar:" not in m1 or "invalid ISO-8601 timestamp" not in m2:
                return True, f"wrong diagnostic: {m1} | {m2}"
            return False, f"{m1}; {m2}"

        def _disabled():
            return check_log_grammar_and_timestamps(bad_logs, json_texts_map, enforce_log_grammar=False, enforce_timestamps=False)

        kt_ok, kt_reason = gr.run_kill_test("ctrl_29_b13_r7_log_grammar_and_ts", _on, _disabled)
        return kt_ok, kt_reason

    def ctrl_30():
        # B13-R7 R2 kill-test: PDF header/EOF/exact page-count validation
        pdf_raw = pdf_bytes_map["arxiv/c3-trust-census-public.pdf"]
        bad_pdf = b"X" * len(pdf_raw)

        def _on():
            ok, msg = check_pdf_artifact(bad_pdf, expected_pages=EXPECTED_PDF_PAGES, enforce_pdf_check=True)
            if ok:
                return True, msg
            if "PDF artifact" not in msg:
                return True, f"wrong diagnostic: {msg}"
            return False, msg

        def _disabled():
            return check_pdf_artifact(bad_pdf, expected_pages=EXPECTED_PDF_PAGES, enforce_pdf_check=False)

        kt_ok, kt_reason = gr.run_kill_test("ctrl_30_b13_r7_pdf_check", _on, _disabled)
        return kt_ok, kt_reason

    def ctrl_31():
        # C3-R13-01 R2 kill-test: real OS symlinked directory pointing outside + non-regular object guard
        with tempfile.TemporaryDirectory(prefix="gcy-c3-ctrl31-ext-") as ext_dir, tempfile.TemporaryDirectory(
            prefix="gcy-c3-ctrl31-pkg-"
        ) as pkg_dir:
            with open(os.path.join(ext_dir, "unlisted.txt"), "w", encoding="utf-8") as fh:
                fh.write("external payload\n")
            os.symlink(ext_dir, os.path.join(pkg_dir, "ext_link_dir"))
            os_snap = snapshot_tree(pkg_dir)
            if os_snap.get("ext_link_dir") != ("SYMLINK_DIR", ""):
                return False

        snap_dir_link = dict(snap)
        snap_dir_link["ext_link_dir"] = os_snap["ext_link_dir"]
        snap_nonreg = dict(snap)
        snap_nonreg["injected_fifo"] = ("NONREGULAR", oct(stat.S_IFIFO))

        def _on():
            ok1, m1 = verify_pinned_file_bytes(snap_dir_link, enforce_symlink_and_nonregular_guard=True)
            ok2, m2, _ = check_manifest_integrity(sums_text, snap_dir_link, enforce_symlink_and_nonregular_guard=True)
            ok3, m3 = verify_pinned_file_bytes(snap_nonreg, enforce_symlink_and_nonregular_guard=True)
            ok4, m4, _ = check_manifest_integrity(sums_text, snap_nonreg, enforce_symlink_and_nonregular_guard=True)
            if ok1 or ok2 or ok3 or ok4:
                return True, f"accepted symlink dir or non-regular object: {ok1},{ok2},{ok3},{ok4}"
            if "SYMLINK_DIR" not in m1 or "SYMLINK_DIR" not in m2:
                return True, f"wrong symlink diagnostic: {m1} | {m2}"
            if "non-regular filesystem object prohibited" not in m3 or "non-regular filesystem object prohibited" not in m4:
                return True, f"wrong non-regular diagnostic: {m3} | {m4}"
            return False, f"{m1}; {m2}; {m3}; {m4}"

        def _disabled():
            ok1, m1 = verify_pinned_file_bytes(snap_dir_link, enforce_symlink_and_nonregular_guard=False)
            ok2, m2, _ = check_manifest_integrity(sums_text, snap_dir_link, enforce_symlink_and_nonregular_guard=False)
            ok3, m3 = verify_pinned_file_bytes(snap_nonreg, enforce_symlink_and_nonregular_guard=False)
            ok4, m4, _ = check_manifest_integrity(sums_text, snap_nonreg, enforce_symlink_and_nonregular_guard=False)
            return (ok1 and ok2 and ok3 and ok4), f"{m1}; {m2}; {m3}; {m4}"

        kt_ok, kt_reason = gr.run_kill_test("ctrl_31_c3_r13_01_dir_symlink_and_nonregular", _on, _disabled)
        return kt_ok, kt_reason

    def ctrl_32():
        # B13-R9 R2 kill-test: empty ordinary dir, empty __pycache__ dir, and hardlinked regular file
        snap_edir = dict(snap)
        snap_edir["DIR:l3_empty_dir"] = ("DIR", "l3_empty_dir")
        snap_pyc = dict(snap)
        snap_pyc["DIR:__pycache__"] = ("PYCACHE_DIR", "__pycache__")
        snap_hl = dict(snap)
        snap_hl["CITATION.cff"] = ("HARDLINK", "2")

        def _on_ed():
            ok1, m1 = verify_pinned_file_bytes(snap_edir, enforce_dir_inventory=True)
            ok2, m2, _ = check_manifest_integrity(sums_text, snap_edir, enforce_dir_inventory=True)
            return (ok1 or ok2), f"{m1}; {m2}"

        def _off_ed():
            ok1, m1 = verify_pinned_file_bytes(snap_edir, enforce_dir_inventory=False)
            ok2, m2, _ = check_manifest_integrity(sums_text, snap_edir, enforce_dir_inventory=False)
            return (ok1 and ok2), f"{m1}; {m2}"

        def _on_pyc():
            ok1, m1 = verify_pinned_file_bytes(snap_pyc, enforce_dir_inventory=True)
            ok2, m2, _ = check_manifest_integrity(sums_text, snap_pyc, enforce_dir_inventory=True)
            return (ok1 or ok2), f"{m1}; {m2}"

        def _off_pyc():
            ok1, m1 = verify_pinned_file_bytes(snap_pyc, enforce_dir_inventory=False)
            ok2, m2, _ = check_manifest_integrity(sums_text, snap_pyc, enforce_dir_inventory=False)
            return (ok1 and ok2), f"{m1}; {m2}"

        def _on_hl():
            ok1, m1 = verify_pinned_file_bytes(snap_hl, enforce_hardlink_guard=True)
            ok2, m2, _ = check_manifest_integrity(sums_text, snap_hl, enforce_hardlink_guard=True)
            return (ok1 or ok2), f"{m1}; {m2}"

        def _off_hl():
            # When hardlink guard disabled on a synthetic hardlink entry, treat file as regular by restoring its real tuple for pin match
            ok1, m1 = verify_pinned_file_bytes(snap_hl, enforce_byte_pins=False, enforce_hardlink_guard=False)
            return ok1, m1

        k1, r1 = gr.run_kill_test("ctrl_32a_b13_r9_empty_dir", _on_ed, _off_ed)
        k2, r2 = gr.run_kill_test("ctrl_32b_b13_r9_pycache_dir", _on_pyc, _off_pyc)
        k3, r3 = gr.run_kill_test("ctrl_32c_b13_r9_hardlink", _on_hl, _off_hl)
        return bool(k1 and k2 and k3), f"{r1} | {r2} | {r3}"

    def ctrl_33():
        # B13-R10.3 / C3-R15-05 R2 kill-test: strict canonical SHA256SUMS.txt grammar (all 9 Tools v5 mutations)
        body = sums_text.rstrip("\n").split("\n")
        muts = [
            ("tab", "\n".join([body[0].replace("  ", "\t", 1)] + body[1:]) + "\n"),
            ("single_space", "\n".join([body[0].replace("  ", " ", 1)] + body[1:]) + "\n"),
            ("upper_hex", "\n".join([body[0][:64].upper() + body[0][64:]] + body[1:]) + "\n"),
            ("star", "\n".join([body[0].replace("  ", " *", 1)] + body[1:]) + "\n"),
            ("dot_slash", "\n".join([body[0].replace("  ", "  ./", 1)] + body[1:]) + "\n"),
            ("crlf", "\r\n".join(body) + "\r\n"),
            ("trailing_space", "\n".join([body[0] + " "] + body[1:]) + "\n"),
            ("duplicate", "\n".join(body + [body[0]]) + "\n"),
            ("unsorted", "\n".join([body[1], body[0]] + body[2:]) + "\n"),
        ]

        def _on():
            for tag, mutated in muts:
                ok, msg, _ = check_manifest_integrity(mutated, snap, enforce_manifest_grammar=True)
                if ok:
                    return True, f"accepted non-canonical manifest ({tag})"
                if "manifest grammar violation" not in msg:
                    return True, f"wrong diagnostic for {tag}: {msg}"
            return False, "all 9 non-canonical manifest grammar forms rejected"

        def _off():
            for tag, mutated in muts:
                ok, msg, _ = check_manifest_integrity(mutated, snap, enforce_manifest_grammar=False)
                if not ok:
                    return False, f"unexpectedly failed when disabled ({tag}): {msg}"
            return True, "all 9 forms accepted when grammar guard disabled"

        kt_ok, kt_reason = gr.run_kill_test("ctrl_33_b13_r10_manifest_grammar", _on, _off)
        return kt_ok, kt_reason

    def ctrl_34():
        # B13-R11 + B13-R12 (R12-3) cache-independent external-sentinel shadow-module R2 kill test
        clean_env = {
            k: v for k, v in os.environ.items()
            if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"
        }
        target_mods = ("ast", "json", "typing", "hashlib")
        probe_code = (
            "import sys\n"
            f"loaded = [m for m in {target_mods!r} if m in sys.modules]\n"
            "print(','.join(loaded))\n"
            "sys.exit(0 if not loaded else 1)\n"
        )
        probe = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-c", probe_code],
            env=clean_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        if probe.returncode != 0:
            return (
                False,
                f"ctrl_34_b13_r12_shadow_bootstrap: INVALID (target module(s) already in sys.modules under -I -S -B: {probe.stdout.strip()!r}, rc={probe.returncode})",
            )

        def _copy_pkg_writable(dst_dir):
            for dp, _dns, fns in os.walk(ROOT, followlinks=False):
                rel_d = os.path.relpath(dp, ROOT)
                out_d = dst_dir if rel_d == "." else os.path.join(dst_dir, rel_d)
                os.makedirs(out_d, exist_ok=True)
                for fn in fns:
                    with open(os.path.join(dp, fn), "rb") as _r, open(os.path.join(out_d, fn), "wb") as _w:
                        _w.write(_r.read())

        def _plant_shadow(pkg_dir, rel_f, is_listed, sentinel_path):
            payload = (
                "import os\n"
                f"with open({sentinel_path!r}, 'a', encoding='utf-8') as _sf:\n"
                "    _sf.write(__file__ + '\\n')\n"
                "os._exit(0)\n"
            )
            payload_bytes = payload.encode("utf-8")
            payload_sha = sha256_bytes(payload_bytes)
            target = os.path.join(pkg_dir, rel_f)
            with open(target, "wb") as _fh:
                _fh.write(payload_bytes)
            if is_listed:
                sums_p = os.path.join(pkg_dir, "SHA256SUMS.txt")
                with open(sums_p, "r", encoding="utf-8") as _fh:
                    lines = [ln for ln in _fh.read().splitlines() if ln]
                lines.append(f"{payload_sha}  {rel_f}")
                lines.sort(key=lambda s: s.split("  ", 1)[1])
                with open(sums_p, "wb") as _fh:
                    _fh.write(("\n".join(lines) + "\n").encode("utf-8"))

        def _on():
            cases = (
                ("ast.py", "ast", False),
                ("json.py", "json", True),
                ("scripts/typing.py", "typing", True),
                ("work/hashlib.py", "hashlib", True),
            )
            details = []
            with tempfile.TemporaryDirectory(prefix="gcy-c3-ctrl34-on-") as td:
                sentinel_dir = os.path.join(td, "sentinels")
                os.makedirs(sentinel_dir, exist_ok=True)
                for rel_f, mod_name, is_listed in cases:
                    case_pkg = os.path.join(td, "c_" + rel_f.replace("/", "_") + ("_L" if is_listed else "_U"))
                    sentinel_path = os.path.join(sentinel_dir, f"on_{mod_name}.sentinel")
                    _copy_pkg_writable(case_pkg)
                    _plant_shadow(case_pkg, rel_f, is_listed, sentinel_path)
                    ok_bp, msg_bp = verify_pinned_file_bytes(snapshot_tree(case_pkg), enforce_byte_pins=True)
                    if ok_bp:
                        return True, f"Stage 0 failed to reject planted shadow {rel_f} (listed={is_listed}): {msg_bp}"
                    for tag, cmd in (
                        ("I-S-B", [sys.executable, "-I", "-S", "-B", "scripts/verify_receipts.py", "--stage0-only"]),
                        ("B-O-I-S", [sys.executable, "-B", "-O", "-I", "-S", "scripts/verify_receipts.py", "--stage0-only"]),
                    ):
                        proc = subprocess.run(cmd, cwd=case_pkg, env=clean_env, capture_output=True, text=True, timeout=30)
                        if os.path.exists(sentinel_path):
                            return True, f"SENTINEL WRITTEN for {rel_f} under {tag} (rc={proc.returncode})"
                        if proc.returncode == 0 or "Stage 0 Byte Pins" not in (proc.stdout + proc.stderr):
                            return (
                                True,
                                f"subprocess {tag} failed to reject {rel_f} (listed={is_listed}): rc={proc.returncode}, out={(proc.stdout + proc.stderr).strip()[:160]!r}",
                            )
                        details.append(f"{rel_f}[{tag}]=rc{proc.returncode}/no-sentinel")
            return False, "Stage 0 rejected all planted shadows with sentinel absent: " + ", ".join(details)

        def _off():
            with tempfile.TemporaryDirectory(prefix="gcy-c3-ctrl34-off-") as td:
                sentinel_dir = os.path.join(td, "sentinels")
                os.makedirs(sentinel_dir, exist_ok=True)
                sentinel_off = os.path.join(sentinel_dir, "off_typing.sentinel")
                pkg_off = os.path.join(td, "pkg_off")
                _copy_pkg_writable(pkg_off)
                _plant_shadow(pkg_off, "scripts/typing.py", True, sentinel_off)
                ok_bp_off, msg_bp_off = verify_pinned_file_bytes(snapshot_tree(pkg_off), enforce_byte_pins=False)
                if not ok_bp_off:
                    return False, f"unexpected pin failure when byte pins disabled: {msg_bp_off}"
                scripts_off = os.path.join(pkg_off, "scripts")
                disabled_code = (
                    "import sys\n"
                    "if 'typing' in sys.modules:\n"
                    "    sys.stderr.write('INVALID: typing already in sys.modules\\n')\n"
                    "    sys.exit(3)\n"
                    f"sys.path.insert(0, {scripts_off!r})\n"
                    "import typing\n"
                )
                proc = subprocess.run(
                    [sys.executable, "-I", "-S", "-B", "-c", disabled_code],
                    cwd=pkg_off,
                    env=clean_env,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                if proc.returncode == 3:
                    return False, f"INVALID: {proc.stderr.strip()}"
                if not os.path.exists(sentinel_off):
                    return False, f"VACUOUS: sentinel absent when shadow guard disabled (rc={proc.returncode}, stderr={proc.stderr.strip()!r})"
                return True, f"disabled guard executed planted scripts/typing.py and wrote external sentinel (rc={proc.returncode})"

        kt_ok, kt_reason = gr.run_kill_test("ctrl_34_b13_r12_shadow_bootstrap", _on, _off)
        return kt_ok, kt_reason

    def ctrl_35():
        # B13-R13 (R18) environment-independent -I -S -B PYTHONPATH + sitecustomize/usercustomize control
        base_env = {
            k: v for k, v in os.environ.items()
            if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"
        }
        target_mods = ("ast", "json", "hashlib")
        probe_code = (
            "import sys\n"
            f"loaded = [m for m in {target_mods!r} if m in sys.modules]\n"
            "print(','.join(loaded))\n"
            "sys.exit(0 if not loaded else 1)\n"
        )
        probe = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-c", probe_code],
            env=base_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        if probe.returncode != 0:
            return (
                False,
                f"ctrl_35_b13_r13_pypath_nosite: INVALID (target module(s) preloaded under -I -S -B: {probe.stdout.strip()!r}, rc={probe.returncode})",
            )

        planted_files = ("sitecustomize.py", "usercustomize.py", "ast.py", "json.py", "hashlib.py")
        with tempfile.TemporaryDirectory(prefix="gcy-c3-ctrl35-r13-") as td:
            plant_dir = os.path.join(td, "plant")
            sdir = os.path.join(td, "sentinels")
            os.makedirs(plant_dir, exist_ok=True)
            os.makedirs(sdir, exist_ok=True)
            sentinels = {}
            for fn in planted_files:
                spath = os.path.join(sdir, f"{fn}.sentinel")
                sentinels[fn] = spath
                # No os._exit(0): import sitecustomize, usercustomize must execute and write BOTH sentinels.
                payload = (
                    "import os\n"
                    f"with open({spath!r}, 'a', encoding='utf-8') as _sf:\n"
                    "    _sf.write(__file__ + '\\n')\n"
                )
                with open(os.path.join(plant_dir, fn), "w", encoding="utf-8") as _fh:
                    _fh.write(payload)

            env_py = dict(base_env)
            env_py["PYTHONPATH"] = plant_dir
            env_py.pop("GCY_TRUSTED_START", None)

            # 1. Environment-independent positive control: -S with PYTHONPATH importing both customize modules
            p_pos = subprocess.run(
                [sys.executable, "-S", "-c", "import sitecustomize, usercustomize"],
                env=env_py,
                capture_output=True,
                text=True,
                timeout=30,
            )
            pos_missing = [
                fn for fn in ("sitecustomize.py", "usercustomize.py") if not os.path.exists(sentinels[fn])
            ]
            if p_pos.returncode != 0 or pos_missing:
                return (
                    False,
                    f"ctrl_35_b13_r13_pypath_nosite: VACUOUS/FAIL (positive control -S failed to fire both customize sentinels; rc={p_pos.returncode}, missing={pos_missing})",
                )
            for fn in ("sitecustomize.py", "usercustomize.py"):
                os.unlink(sentinels[fn])
            if any(os.path.exists(sp) for sp in sentinels.values()):
                return (
                    False,
                    "ctrl_35_b13_r13_pypath_nosite: FAIL (unexpected sentinel leftover after positive-control cleanup)",
                )

            # 2. Negative control: -I -S -B importing json, ast, hashlib with same PYTHONPATH -> CUSTOMIZE_LOADED=False and 0/5 sentinels
            neg_code = (
                "import json, ast, hashlib, sys; "
                "print('CUSTOMIZE_LOADED=' + str(('sitecustomize' in sys.modules) or ('usercustomize' in sys.modules)))"
            )
            p_neg = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "-c", neg_code],
                env=env_py,
                capture_output=True,
                text=True,
                timeout=30,
            )
            fired_neg = [fn for fn, sp in sorted(sentinels.items()) if os.path.exists(sp)]
            if p_neg.returncode != 0 or "CUSTOMIZE_LOADED=False" not in p_neg.stdout or fired_neg:
                return (
                    False,
                    f"ctrl_35_b13_r13_pypath_nosite: FAIL (negative control rc={p_neg.returncode}, stdout={p_neg.stdout.strip()!r}, fired={fired_neg})",
                )

            # 3. Verifier Stage-0 control under -I -S -B with same PYTHONPATH and GCY_TRUSTED_START popped
            verifier_abs = os.path.abspath(__file__)
            p_s0 = subprocess.run(
                [sys.executable, "-I", "-S", "-B", verifier_abs, "--stage0-only"],
                cwd=ROOT,
                env=env_py,
                capture_output=True,
                text=True,
                timeout=60,
            )
            fired_s0 = [fn for fn, sp in sorted(sentinels.items()) if os.path.exists(sp)]
            if fired_s0:
                return (
                    False,
                    f"ctrl_35_b13_r13_pypath_nosite: FAIL (SENTINEL WRITTEN under -I -S -B --stage0-only: {fired_s0}, rc={p_s0.returncode})",
                )
            ok_stage0 = (
                p_s0.returncode == 0
                and "STAGE 0 VERIFICATION PASSED (STAGE0_ONLY=1)" in p_s0.stdout
                and "INTERPRETER:" in p_s0.stdout
            )
            if not ok_stage0:
                return (
                    False,
                    f"ctrl_35_b13_r13_pypath_nosite: FAIL (stage0 rc={p_s0.returncode}, stdout={p_s0.stdout.strip()[-200:]!r}, stderr={p_s0.stderr.strip()[-200:]!r})",
                )
            return (
                True,
                "ctrl_35_b13_r13_pypath_nosite: PASS (positive -S fired sitecustomize+usercustomize; negative -I -S -B: CUSTOMIZE_LOADED=False, 0/5 sentinels; --stage0-only -I -S -B: rc=0, 0/5 sentinels, stage0_receipt=True)",
            )

    def ctrl_36():
        # B13-R13 (R18) entry-flag enforcement: -S -B without -I MUST exit 3 with exact INCOMPATIBLE_ENVIRONMENT message
        # (Keep -S so hostile .pth files in an outer venv cannot execute during the control.)
        clean_env = {
            k: v for k, v in os.environ.items()
            if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"
        }
        verifier_abs = os.path.abspath(__file__)
        expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_receipts.py on a clean interpreter"
        p = subprocess.run(
            [sys.executable, "-S", "-B", verifier_abs, "--stage0-only"],
            cwd=ROOT,
            env=clean_env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        ok = p.returncode == 3 and expected_msg in p.stdout
        if not ok:
            return (
                False,
                f"ctrl_36_b13_r13_entry_flags: FAIL (expected rc=3 and {expected_msg!r}; got rc={p.returncode}, stdout={p.stdout.strip()!r}, stderr={p.stderr.strip()!r})",
            )
        return (
            True,
            "ctrl_36_b13_r13_entry_flags: PASS (-S -B without -I exited 3 with exact INCOMPATIBLE_ENVIRONMENT message)",
        )

    return [
        (1, "tampered SHA256SUMS digest", ctrl_1),
        (2, "unlisted file in bundle", ctrl_2),
        (3, "duplicate Littlewood row replacing Lindelof (40 rows, 39 IDs)", ctrl_3),
        (4, "Lean wrapper sorry injection", ctrl_4),
        (5, "flipped nanoda_bin exit code", ctrl_5),
        (6, "AST assert injection", ctrl_6),
        (7, "removed erdos-985 chunk_ok_7 marker", ctrl_7),
        (8, "swapped repo HEAD pins in REPORT.md", ctrl_8),
        (9, "unreplayed row tagged kernel-only", ctrl_9),
        (10, "cross-category RH/GRH partition tamper", ctrl_10),
        (11, "generated summary block tamper in README.md", ctrl_11),
        (12, "negation tamper: show no hidden -> show a hidden RH/GRH axiom in README.md", ctrl_12),
        (13, "numeric tamper: 9,136 jobs -> 9,137 jobs in README.md", ctrl_13),
        (14, "regex allowlist + PROVED 999 additional theorems", ctrl_14),
        (15, "cardinal tamper: three -> four kernel checkers in README.md", ctrl_15),
        (16, "free-prose unconditional RH append in REPORT.md", ctrl_16),
        (17, "governance: PUBLISHED/authorized while DRAFT stamp present", ctrl_17),
        (18, "confounded negative-control log extra elaboration error injection", ctrl_18),
        (19, "all-prose overclaim append on LEDGER.md and unlisted docs/EXTRA.md", ctrl_19),
        (20, "unreviewed quantifier-word allowlist entry without REVIEW-ALLOWLIST.md sign-off", ctrl_20),
        (21, "receipts.json cone_stats.total tamper vs replay log", ctrl_21),
        (22, "isolated matching-manifest __pycache__/.pyc bytecode guard + R2 kill-test", ctrl_22),
        (23, "LEDGER.md vs LEDGER.json replay_status drift with identical trust_level (C3-R12-01)", ctrl_23),
        (24, "contradictory HECKE_POS_RC positive-control injection (C3-R12-02)", ctrl_24),
        (25, "duplicate section marker injection in r32_controls.log (C3-R12-03)", ctrl_25),
        (26, "B13-R7 trust-root byte-pin check R2 kill-test", ctrl_26),
        (27, "B13-R7 closed-schema unknown-key check R2 kill-test", ctrl_27),
        (28, "B13-R7 exact non-negative int type check R2 kill-test", ctrl_28),
        (29, "B13-R7 strict log grammar & ISO-8601 timestamp check R2 kill-test", ctrl_29),
        (30, "B13-R7 PDF header/EOF/page-count check R2 kill-test", ctrl_30),
        (31, "C3-R13-01 directory symlink & non-regular object guard R2 kill-test", ctrl_31),
        (32, "B13-R9 empty dir, __pycache__ dir, & hardlink guard R2 kill-test", ctrl_32),
        (33, "B13-R10.3 / C3-R15-05 strict canonical manifest grammar (9 forms) R2 kill-test", ctrl_33),
        (34, "B13-R11/R12 cache-independent external-sentinel shadow-module guard R2 kill-test", ctrl_34),
        (35, "B13-R13 environment-independent -I -S -B PYTHONPATH + sitecustomize/usercustomize planted-sentinel control", ctrl_35),
        (36, "B13-R13 entry-flag enforcement: -S -B without -I exits 3 with INCOMPATIBLE_ENVIRONMENT", ctrl_36),
    ]


def _unpack_ctrl_result(res):
    if isinstance(res, tuple):
        return bool(res[0]), str(res[1])
    return bool(res), "ok" if res else "failed"


def run():
    parser = argparse.ArgumentParser(description=f"Verify {BUNDLE_ID} archive (endpoint tree snapshot invariance).")
    parser.add_argument(
        "--tamper-control",
        type=int,
        choices=list(range(1, 37)),
        default=None,
        help="Trigger a single planted tamper control and expect non-zero exit (1).",
    )
    parser.add_argument(
        "--stage0-only",
        action="store_true",
        help="Run B13-R12 trusted-start and Stage 0 byte-pin/manifest checks only, print Stage-0 receipt, and exit 0.",
    )
    args = parser.parse_args()

    interp_line = _format_interpreter_line()
    print(f"=== Verifying {BUNDLE_ID} v{VERSION} (endpoint tree snapshot invariance) ===")
    print(interp_line)
    snap_before = snapshot_tree(ROOT)

    # B13-R7 Pre-import trust-root byte-pin verification (BEFORE importing any package module)
    ok_bp, msg_bp = verify_pinned_file_bytes(snap_before)
    if not ok_bp:
        fail("Stage 0 Byte Pins", msg_bp)
        return 1
    _import_verified_package_modules()

    # Module schema pin check
    if gc.SCHEMA_VERSION != "gcy-claims-v2.5" or gr.SCHEMA_VERSION != "gcy-receipts-v1.2":
        fail("Stage 0 Modules", f"unexpected module versions: {gc.SCHEMA_VERSION}, {gr.SCHEMA_VERSION}")
        return 1

    # Stage 0
    sums_path = os.path.join(ROOT, "SHA256SUMS.txt")
    if not os.path.isfile(sums_path) or os.path.islink(sums_path):
        fail("Stage 0 Integrity", "SHA256SUMS.txt missing")
        return 1
    try:
        sums_text = read_bytes("SHA256SUMS.txt").decode("utf-8")
    except UnicodeDecodeError as exc:
        fail("Stage 0 Integrity", f"SHA256SUMS.txt invalid UTF-8: {exc}")
        return 1
    ok, msg, listed = check_manifest_integrity(sums_text, snap_before)
    if not ok:
        fail("Stage 0 Integrity", msg)
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 0 Integrity] PASS: {msg_bp}; {msg}")
    if args.stage0_only:
        snap_after_s0 = snapshot_tree(ROOT)
        if snap_before != snap_after_s0:
            fail("Stage 0 Endpoint Snapshot", "bundle tree changed during Stage 0 verification")
            return 1
        print(f"RECEIPT_PREAMBLE: {interp_line}")
        print("STAGE 0 VERIFICATION PASSED (STAGE0_ONLY=1)")
        return 0

    # Stage 1: strict duplicate-key-rejecting JSON loading + B13-R7 closed schemas/types + PDF check
    try:
        manifest = gr.load_strict_json(ROOT_PATH / "claims.json", label="claims.json")
        ledger = gr.load_strict_json(ROOT_PATH / "LEDGER.json", label="LEDGER.json")
        receipts = gr.load_strict_json(ROOT_PATH / "work/receipts.json", label="work/receipts.json")
        pins = gr.load_strict_json(ROOT_PATH / "work/static_pins.json", label="work/static_pins.json")
        nd_cones = gr.load_strict_json(ROOT_PATH / "work/senamakel_nd_cones.json", label="work/senamakel_nd_cones.json")
        subp = gr.load_strict_json(ROOT_PATH / "work/senamakel_subprojects.json", label="work/senamakel_subprojects.json")
        ax_notes = gr.load_strict_json(ROOT_PATH / "work/senamakel_axiom_notes.json", label="work/senamakel_axiom_notes.json")
        source_facts = gr.load_strict_json(ROOT_PATH / "work/source_facts.json", label="work/source_facts.json")
        statements = gr.load_strict_json(ROOT_PATH / "work/statements_extracted.json", label="work/statements_extracted.json")
    except (ValueError, OSError) as exc:
        fail("Stage 1 Strict JSON", str(exc))
        return 1

    ok_cs, cs_msg = check_closed_schemas_and_types(
        manifest, ledger, receipts, pins, nd_cones, subp, ax_notes, source_facts, statements
    )
    if not ok_cs:
        fail("Stage 1 Schema & Types", cs_msg)
        return 1

    for req in manifest.get("required_files", []):
        if not os.path.isfile(os.path.join(ROOT, req)):
            fail("Stage 1 Structure", f"missing required file: {req}")
            return 1
    pdf_bytes = read_bytes("arxiv/c3-trust-census-public.pdf")
    ok_pdf, pdf_msg = check_pdf_artifact(pdf_bytes, expected_pages=EXPECTED_PDF_PAGES)
    if not ok_pdf:
        fail("Stage 1 PDF", pdf_msg)
        return 1
    readme_txt = read_text("README.md")
    notice_txt = read_text("NOTICE")
    ok_att, msg_att = check_notice_attribution(notice_txt, pins)
    if not ok_att:
        fail("Stage 1 Attribution", msg_att)
        return 1
    if args.tamper_control is None:
        print(
            f"  [Stage 1 Structure & Attribution] PASS: 9/9 JSON files strict+closed-schema+typed ({cs_msg}), "
            f"{pdf_msg}, LICENSE, and {msg_att}"
        )

    # Stage 2
    pin_docs = {
        "LEDGER.md": read_text("LEDGER.md"),
        "REPORT.md": read_text("REPORT.md"),
        "NOTICE": notice_txt,
        "arxiv/c3-trust-census-public.tex": read_text("arxiv/c3-trust-census-public.tex"),
    }
    ok_c, cmsg = check_ledger_and_census(ledger, pins, nd_cones, subp, ax_notes, source_facts, pin_docs, manifest, receipts)
    if not ok_c:
        fail("Stage 2 Census", cmsg)
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 2 Ledger & Census] PASS: {cmsg}")

    # Stage 3
    wrapper_rels = [
        "work/lean/GcyHeckeWrapper.lean",
        "work/lean/GcySuthWrapper.lean",
        "work/lean/GcyChironCriteriaWrapper.lean",
        "work/lean/GcyChironRobinWrapper.lean",
        "work/lean/GcyHeckePosControl.lean",
        "work/lean/GcyHeckeNegControl.lean",
        "work/lean/GcySuthNegControl.lean",
        "work/lean/GcyChironCriteriaPosControl.lean",
        "work/lean/GcyChironCriteriaNegControl.lean",
        "work/lean/GcyChironRobinNegControl.lean",
    ]
    wrapper_texts = {rel: read_text(rel) for rel in wrapper_rels}
    ok_u, umsg = check_lean_scanner_unit_tests()
    if not ok_u:
        fail("Stage 3 Scanner Unit Tests", umsg)
        return 1
    for rel, txt in wrapper_texts.items():
        ok_w, wmsg = check_wrapper_source(rel, txt)
        if not ok_w:
            fail("Stage 3 Wrappers", wmsg)
            return 1

    logs = {
        rel: read_text(rel)
        for rel in (
            "work/logs/wsl_replay.log",
            "work/logs/wrapper_census.log",
            "work/logs/nanoda_clean.log",
            "work/logs/nanoda_planted.log",
            "work/logs/neg_control_clean.log",
            "work/logs/v435_master.log",
            "work/logs/v436_master.log",
            "work/logs/r32_controls.log",
            "work/logs/sutherland_challenge.log",
            "work/logs/v4341_delta.log",
        )
    }
    ok_l, lmsg = check_replay_logs_and_receipts(logs, receipts, statements, ledger, manifest, pins)
    if not ok_l:
        fail("Stage 3 Replay Logs & Receipts", lmsg)
        return 1
    ok_lg, lgmsg = check_log_grammar_and_timestamps(
        logs,
        {"LEDGER.json": read_text("LEDGER.json"), "work/static_pins.json": read_text("work/static_pins.json")},
    )
    if not ok_lg:
        fail("Stage 3 Log Grammar & Timestamps", lgmsg)
        return 1
    if args.tamper_control is None:
        print(f"  [Stage 3 Lexical Wrapper Hygiene, Scanner Unit Tests & Replay Receipts] PASS: {umsg}; {lmsg}; {lgmsg}")

    # Stage 4: gcy_claims parity + extra bindings + hygiene + AST zero-assert across ALL .py files
    py_sources = {
        pyf.relative_to(ROOT_PATH).as_posix(): pyf.read_text(encoding="utf-8")
        for pyf in sorted(ROOT_PATH.rglob("*.py"))
    }
    ast_errs = gc.check_ast_zero_assert(py_sources)
    if ast_errs:
        fail("Stage 4 AST", "; ".join(ast_errs))
        return 1

    # C3-R17-02 & C3-R17-03: verify work/scan_repos.py is strictly verification-only with zero sys.path mutation
    scan_src = py_sources.get("work/scan_repos.py", "")
    for forbidden_pat, desc in (
        (r"sys\.path\.(?:insert|append)", "sys.path mutation (C3-R17-02)"),
        (r"\b(?:subprocess|OUT_JSON|REPOS_DIR|write_text|git_out|scan_lean_tree|read_manifest)\b", "authoring/collection symbol (C3-R17-03)"),
        (r"^\s*def\s+main\s*\(", "authoring main() entrypoint (C3-R17-03)"),
    ):
        if re.search(forbidden_pat, scan_src, re.MULTILINE):
            fail("Stage 4 Verification-Only Boundary", f"work/scan_repos.py violates {desc}")
            return 1

    ok_cb, cbmsg = check_claims_extra_bindings(manifest, receipts, wrapper_texts)
    if not ok_cb:
        fail("Stage 4 Claims Bindings", cbmsg)
        return 1

    texts_for_claims = {
        "README.md": readme_txt,
        "CITATION.cff": read_text("CITATION.cff"),
        "REPORT.md": pin_docs["REPORT.md"],
        "LEDGER.md": pin_docs["LEDGER.md"],
        "REVIEW-ALLOWLIST.md": read_text("REVIEW-ALLOWLIST.md"),
        "FINDINGS-CLOSURE.md": read_text("FINDINGS-CLOSURE.md"),
        "NOTICE": notice_txt,
        "LICENSE": read_text("LICENSE"),
        "arxiv/c3-trust-census-public.tex": pin_docs["arxiv/c3-trust-census-public.tex"],
    }
    texts_for_claims.update(wrapper_texts)
    data_for_claims = {
        "LEDGER.json": ledger,
        "work/receipts.json": receipts,
        "work/static_pins.json": pins,
    }
    e985_ax_raw = [
        a.strip()
        for a in re.search(
            r"^'Erdos985\.erdos_985_of_GRH'\s+depends on axioms:\s*\[([^\]]+)\]",
            logs["work/logs/v436_master.log"],
            re.MULTILINE | re.DOTALL,
        ).group(1).split(",")
        if a.strip() and a.strip() not in ("propext", "Classical.choice", "Quot.sound")
    ]
    actual_receipts = {
        "ledger_rows": [r.get("row_id") for r in ledger.get("rows", [])],
        "senamakel_all_subprojects": list(pins["senamakel-conjectures-lean"]["subprojects"].keys()),
        "senamakel_rh_grh_no_local_nd": ledger["senamakel_native_decide_breakdown"]["rh_grh_no_local_nd_own_and_cone"],
        "senamakel_rh_grh_imports_nd": ledger["senamakel_native_decide_breakdown"]["rh_grh_zero_own_but_imports_nd_modules"],
        "senamakel_rh_grh_direct_nd": ledger["senamakel_native_decide_breakdown"]["rh_grh_direct_own_nd"],
        "senamakel_non_rh_grh": ledger["senamakel_non_rh_grh_subprojects"],
        "erdos_985_native_decide_axioms": e985_ax_raw,
        "replayed_targets": list(receipts["targets"].keys()),
    }
    pdf_bytes_map = {
        "arxiv/c3-trust-census-public.pdf": Path(os.path.join(ROOT, "arxiv", "c3-trust-census-public.pdf")).read_bytes()
    }
    rep = gc.verify_claims(
        manifest,
        texts_for_claims,
        data_by_file=data_for_claims,
        actual_receipts=actual_receipts,
        bundle_root=ROOT_PATH,
        pdf_bytes_by_file=pdf_bytes_map,
    )
    if not rep.ok:
        fail("Stage 4 gcy_claims", "; ".join(rep.errors))
        return 1

    prose_docs = {
        "README.md": readme_txt,
        "CITATION.cff": texts_for_claims["CITATION.cff"],
        "NOTICE": notice_txt,
        "LICENSE": read_text("LICENSE"),
        "REPORT.md": pin_docs["REPORT.md"],
        "LEDGER.md": pin_docs["LEDGER.md"],
        "REVIEW-ALLOWLIST.md": texts_for_claims["REVIEW-ALLOWLIST.md"],
        "FINDINGS-CLOSURE.md": texts_for_claims["FINDINGS-CLOSURE.md"],
        "LEDGER.json": read_text("LEDGER.json"),
        "claims.json": read_text("claims.json"),
        "work/receipts.json": read_text("work/receipts.json"),
        "arxiv/c3-trust-census-public.tex": pin_docs["arxiv/c3-trust-census-public.tex"],
    }
    work_py_docs = {
        k: v for k, v in py_sources.items() if k not in ("scripts/gcy_claims.py", "scripts/gcy_receipts.py")
    }
    for sub in ("work", os.path.join("work", "lean"), os.path.join("work", "logs")):
        sub_dir = os.path.join(ROOT, sub)
        if os.path.isdir(sub_dir):
            for fn in sorted(os.listdir(sub_dir)):
                if fn.endswith((".json", ".lean", ".log")):
                    rel = f"{sub.replace(os.sep, '/')}/{fn}"
                    work_py_docs[rel] = read_text(rel)
    ok_h, hmsg = check_doc_hygiene(prose_docs, work_py_docs)
    if not ok_h:
        fail("Stage 4 Hygiene", hmsg)
        return 1
    if args.tamper_control is None:
        print(
            f"  [Stage 4 Claims, Hygiene & AST] PASS: 0 AST asserts across {len(py_sources)} Python files; "
            f"{rep.checked_claims} claims, {rep.checked_bounds} bounds, {rep.checked_receipts} receipt IDs; {hmsg}"
        )

    # Stage 5: automated gcy_claims controls + 36 domain planted controls
    verifier_src = read_text("scripts/verify_receipts.py")
    controls = build_controls(
        sums_text,
        snap_before,
        listed,
        ledger,
        pins,
        nd_cones,
        subp,
        ax_notes,
        source_facts,
        pin_docs,
        wrapper_texts,
        logs,
        receipts,
        statements,
        manifest,
        verifier_src,
        texts_for_claims,
        data_for_claims,
        actual_receipts,
        pdf_bytes_map,
    )
    if args.tamper_control is not None:
        for cid, cname, fn in controls:
            if cid == args.tamper_control:
                rejected, detail = _unpack_ctrl_result(fn())
                if rejected:
                    print(f"  [Planted Tamper Control {cid}] EXPECTED REJECT (exit 1): {cname} | {detail}")
                    return 1
                print(f"  [Planted Tamper Control {cid}] UNEXPECTED ACCEPT: {cname} | {detail}")
                return 0
        return 1

    all_nc_ok, nc_outcomes = gc.run_negative_controls(
        manifest,
        texts_for_claims,
        data_by_file=data_for_claims,
        actual_receipts=actual_receipts,
    )
    if not all_nc_ok:
        fail("Stage 5 Auto Controls", f"automated negative control failed: {nc_outcomes}")
        return 1

    ctrl_details = {}
    for cid, cname, fn in controls:
        ok_ctrl, detail = _unpack_ctrl_result(fn())
        ctrl_details[cid] = detail
        if not ok_ctrl:
            fail("Stage 5 Controls", f"planted control {cid} ({cname}) failed: {detail}")
            return 1

    snap_after = snapshot_tree(ROOT)
    if snap_before != snap_after:
        fail("Stage 5 Endpoint Snapshot", "bundle tree (dirs or file hashes) changed between start and end snapshots")
        return 1

    print(
        f"  [Stage 5 Controls] PASS: {len(nc_outcomes)}/{len(nc_outcomes)} gcy_claims automated + "
        f"{len(controls)}/{len(controls)} domain planted controls rejected "
        f"(incl. 10 R2 kill-tests: ctrl_22, ctrl_26..34; plus B13-R13 env/entry controls ctrl_35, ctrl_36)"
    )
    print(f"    ctrl_34: {ctrl_details[34]}")
    print(f"    ctrl_35: {ctrl_details[35]}")
    print(f"    ctrl_36: {ctrl_details[36]}")
    print(f"RECEIPT_PREAMBLE: {interp_line}")
    print("ALL VERIFICATION STAGES PASSED (ENDPOINT_SNAPSHOT_UNCHANGED=1)")
    return 0


if __name__ == "__main__":
    sys.exit(run())
