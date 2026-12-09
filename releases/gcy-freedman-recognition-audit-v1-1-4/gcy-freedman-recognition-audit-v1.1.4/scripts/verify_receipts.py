#!/usr/bin/env python3
"""Offline verifier for gcy-freedman-recognition-audit-v1.1.4.

Pure Python 3 stdlib, zero AST assert statements, self-checked ZERO_WRITE=1.
Checks recorded kernel receipts, manifest integrity, normalized elaborated and
source statement fingerprints, exact axiom/edge/witness sets, claim parity,
release_state / PDF draft-stamp invariants, all-prose coverage (including docs/*.md,
NOTICE, and REVIEW-ALLOWLIST.md via gcy-claims-v2.2), documentation/log hygiene, and
automated + domain planted negative controls.

Honest residual & trust root (ISP-R8-03): automated verification covers
ledger-bound claims, anchored assertions, exact/interval bounds, Lean/TeX/receipt
invariants, generated summary blocks, normalized approved_text_digests outside
generated blocks, release-state/draft-stamp invariants, and configured
public-document coverage tokens; free prose outside ledger-bound anchors and
generated summary blocks is human-reviewed and locked by approved_text_digests.
Because claims.json resides inside the bundle archive, package-local checks alone
cannot detect coordinated edits to both claims.json and prose; cryptographic
trust rests on the external archive SHA-256 pinned on Zenodo and the
gocheckyourself.org manifest, verified out-of-band by trusted validate.py.

Usage:
  python3 -B -O -I -S scripts/verify_receipts.py
  python3 -B -O -I -S scripts/verify_receipts.py --fault <name>
  python3 -B -O -I -S scripts/verify_receipts.py --list-faults
"""

from __future__ import annotations

import os
import sys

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

import hashlib
import importlib.util
import re
import stat
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = Path(__file__).resolve().parent

SLUG = "gcy-freedman-recognition-audit-v1.1.4"

PINNED_DIRS = ("docs", "lean", "logs", "scripts", "upstream")
REQUIRED_FILES = [
    "CITATION.cff",
    "FINDINGS-CLOSURE.md",
    "LICENSE",
    "NOTICE",
    "README.md",
    "REVIEW-ALLOWLIST.md",
    "SHA256SUMS.txt",
    "claims.json",
    "docs/OAI-CONE-SIZE.md",
    "docs/OPENAI-WORDING-CHECK.md",
    "docs/STATEMENT-READ.md",
    "freedman-1982-audit-public.pdf",
    "freedman-1982-audit-public.tex",
    "lean/GcyFreedmanNegControl.lean",
    "lean/GcyFreedmanNonVacuity.lean",
    "lean/GcyFreedmanSmoothCheck.lean",
    "lean/GcyFreedmanWrapper.lean",
    "logs/freedman_3kernels.log",
    "logs/freedman_audit.log",
    "logs/freedman_wrapper_prints.log",
    "logs/leanchecker_freedman.log",
    "logs/neg_control_diffeo.log",
    "logs/non_vacuity.log",
    "logs/pdf_compile.log",
    "logs/smooth_poincare_bfs_dep.log",
    "scripts/gcy_claims.py",
    "scripts/verify_receipts.py",
    "upstream/EulerCharacteristic.lean",
    "upstream/SmoothSphere.lean",
]
PINNED_FILE_SHA256: dict[str, str] = {
    "CITATION.cff": "620756091effb302357badf97ac4ac99bc820785cb3c3ce001fbf5e1805c7a74",
    "FINDINGS-CLOSURE.md": "bd51f1709d03c9424a9f4870bc3c0487347897b7c4e25b4ba6022c02da0a7970",
    "LICENSE": "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4",
    "NOTICE": "e6afdc91e3b243de7d80d4d2ccde6a81d9fe4773f0ac8f9c0244a61b034fb91c",
    "README.md": "9d9f2fb4a7f682a2126ea35d20e1f349f3fba0e582105e50dfc1408e895023c2",
    "REVIEW-ALLOWLIST.md": "ef1b2c5edda2999177e9c48a9f308c2b573c2f598def398f244a7b2b30a5403c",
    "claims.json": "ddebeec0d7dd105bdd5a547d169aa7baf6bc090603683b73a5b3c4dafe211c2c",
    "docs/OAI-CONE-SIZE.md": "259c602d39eee1322eb0aaa779fad9c391545117fd0a7b298e7168121889d0ef",
    "docs/OPENAI-WORDING-CHECK.md": "98d95b2560f5ef4e8982652023f69e25c04a56827458e28f2d77494d1f68e2d8",
    "docs/STATEMENT-READ.md": "0653a3562b0cd5d7d020517ad2864f7e84f1e1e33a93623b36b66a26cf536bbd",
    "freedman-1982-audit-public.pdf": "38294b69c50de1cee22de42ce72c549ae1ed75a77e429973d1199c8b40671411",
    "freedman-1982-audit-public.tex": "fd31d83e3a53968107db9b498f96a790743a3d52aad0a8da1a878bc74e571546",
    "lean/GcyFreedmanNegControl.lean": "947115db491e17ed97c87c6f65101eabf34ba75213796a46a1be5986bdad54b3",
    "lean/GcyFreedmanNonVacuity.lean": "dd7c311471680337779933fdb0cbc637606e4b56afebd1d48d45831ddef0cab4",
    "lean/GcyFreedmanSmoothCheck.lean": "2daca24c2a6c14b4688a0c79de548d6e763a315e89eb58d2388cd5cd34099959",
    "lean/GcyFreedmanWrapper.lean": "6c9d6114a79e4e2e37f3f6d475412f07c9e4326cc764991bafb0220d1034a2e5",
    "logs/freedman_3kernels.log": "c7f4c13867faec1d87f51863d1ae9e38043fa5f776b572c7bc4e595985051c8f",
    "logs/freedman_audit.log": "401f6b88f0d55bb9798b0870e05044a8c9de3403fdfc529582b8d7c180a6bea3",
    "logs/freedman_wrapper_prints.log": "334a19447d9c13f31c6782f44b671c48650a99cddfcc08dc66ac715e49c98f89",
    "logs/leanchecker_freedman.log": "4bf8428f161707ccf26ec9f1d51d43ab86be7ed4f70dea207c26d7f0f1266352",
    "logs/neg_control_diffeo.log": "d719e0d77b6b54ddcdbd5fe73776ba2fef6b2000fc521c8ab9d6530ef6c5e4cd",
    "logs/non_vacuity.log": "18b332c2ccb97a44c74fdebb1aa4fa0868334fa4e8a4ff5d921d9301f1ea60e1",
    "logs/pdf_compile.log": "5cb6012522bc44c698883e5513b88ccb435fd855e8194364202e085b6756b719",
    "logs/smooth_poincare_bfs_dep.log": "90dc73936af02636a6523f4ada64d48392a137c9b4c0bff6fabb5fff07e4eda7",
    "scripts/gcy_claims.py": "029b81a9d3a1a13b146a0fe05913ad8905c66df593a5899e76e75006ec75ef3e",
    "upstream/EulerCharacteristic.lean": "bc6545b22cf581ec4f1818ff7f7a18f400551b2617ca1f939136db71383d8674",
    "upstream/SmoothSphere.lean": "e3f9bd77851928a6fd0f1d7051f0fbd486b856fc41a79066197cc5d7c4c75f71",
}


def _interp_flags() -> str:
    f = sys.flags
    parts = []
    if f.isolated:
        parts.append("I")
    if f.no_site:
        parts.append("S")
    if f.dont_write_bytecode:
        parts.append("B")
    if f.optimize:
        parts.append("O")
    return ",".join(parts)


print(f"INTERPRETER: {sys.version_info[0]}.{sys.version_info[1]}.{sys.version_info[2]} {sys.executable} flags={_interp_flags()}", flush=True)


def _sha256_early(p: Path) -> str:
    h_obj = hashlib.sha256()
    with p.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h_obj.update(chunk)
    return h_obj.hexdigest()


def _stage0_preimport() -> dict[str, tuple[int, str]]:
    if ROOT.is_symlink():
        # Root symlink alias allowed outside bundle; internal entries must not be symlinks
        pass
    actual_dirs: set[str] = set()
    disk_files: dict[str, tuple[int, str]] = {}
    root_str = str(ROOT)
    for dp, dns, fns in os.walk(root_str, followlinks=False):
        dns.sort()
        fns.sort()
        kept: list[str] = []
        for d in dns:
            full_d = os.path.join(dp, d)
            rel_d = Path(full_d).relative_to(ROOT).as_posix()
            if os.path.islink(full_d):
                sys.stderr.write(f"[FAIL] Stage 0: symlinked dir prohibited: {rel_d}\n")
                raise SystemExit(1)
            st_d = os.lstat(full_d)
            if not stat.S_ISDIR(st_d.st_mode):
                sys.stderr.write(f"[FAIL] Stage 0: non-dir prohibited: {rel_d}\n")
                raise SystemExit(1)
            if d == "__pycache__":
                sys.stderr.write(f"[FAIL] Stage 0: forbidden __pycache__: {rel_d}\n")
                raise SystemExit(1)
            actual_dirs.add(rel_d)
            kept.append(d)
        dns[:] = kept
        for fn in fns:
            full_f = os.path.join(dp, fn)
            rel_f = Path(full_f).relative_to(ROOT).as_posix()
            if os.path.islink(full_f):
                sys.stderr.write(f"[FAIL] Stage 0: symlinked file prohibited: {rel_f}\n")
                raise SystemExit(1)
            st_f = os.lstat(full_f)
            if not stat.S_ISREG(st_f.st_mode):
                sys.stderr.write(f"[FAIL] Stage 0: non-regular file prohibited: {rel_f}\n")
                raise SystemExit(1)
            if st_f.st_nlink != 1:
                sys.stderr.write(f"[FAIL] Stage 0: hardlinked file prohibited: {rel_f}\n")
                raise SystemExit(1)
            if fn.endswith((".pyc", ".pyo")):
                sys.stderr.write(f"[FAIL] Stage 0: bytecode file prohibited: {rel_f}\n")
                raise SystemExit(1)
            disk_files[rel_f] = (st_f.st_size, _sha256_early(Path(full_f)))

    if actual_dirs != set(PINNED_DIRS):
        sys.stderr.write(f"[FAIL] Stage 0: dir inventory mismatch: {sorted(actual_dirs)}\n")
        raise SystemExit(1)
    if set(disk_files.keys()) != set(REQUIRED_FILES):
        missing = sorted(set(REQUIRED_FILES) - set(disk_files.keys()))
        extra = sorted(set(disk_files.keys()) - set(REQUIRED_FILES))
        sys.stderr.write(f"[FAIL] Stage 0: file inventory mismatch missing={missing} extra={extra}\n")
        raise SystemExit(1)

    sums_path = ROOT / "SHA256SUMS.txt"
    sums_raw = sums_path.read_bytes()
    if b"\r" in sums_raw or not sums_raw.endswith(b"\n"):
        sys.stderr.write("[FAIL] Stage 0: SHA256SUMS.txt must use LF endings with trailing LF\n")
        raise SystemExit(1)
    sums_lines = sums_raw.decode("utf-8").split("\n")[:-1]
    line_re = re.compile(r"^([0-9a-f]{64})  (\S.*)$")
    listed: dict[str, str] = {}
    seen: list[str] = []
    for ln in sums_lines:
        m = line_re.fullmatch(ln)
        if not m or m.group(2) in listed:
            sys.stderr.write(f"[FAIL] Stage 0: invalid SHA256SUMS line: {ln!r}\n")
            raise SystemExit(1)
        listed[m.group(2)] = m.group(1)
        seen.append(m.group(2))
    if seen != sorted(seen):
        sys.stderr.write("[FAIL] Stage 0: SHA256SUMS.txt must be canonically sorted\n")
        raise SystemExit(1)
    expected_listed = sorted(r for r in REQUIRED_FILES if r != "SHA256SUMS.txt")
    if seen != expected_listed:
        sys.stderr.write("[FAIL] Stage 0: SHA256SUMS.txt entry set mismatch\n")
        raise SystemExit(1)
    for rel, exp_dig in listed.items():
        if disk_files[rel][1] != exp_dig:
            sys.stderr.write(f"[FAIL] Stage 0: SHA256SUMS mismatch for {rel}\n")
            raise SystemExit(1)
    if set(PINNED_FILE_SHA256.keys()) != {r for r in REQUIRED_FILES if r not in ("SHA256SUMS.txt", "scripts/verify_receipts.py")}:
        sys.stderr.write("[FAIL] Stage 0: PINNED_FILE_SHA256 inventory mismatch\n")
        raise SystemExit(1)
    for rel, pin_dig in PINNED_FILE_SHA256.items():
        if disk_files[rel][1] != pin_dig:
            sys.stderr.write(f"[FAIL] Stage 0: PINNED_FILE_SHA256 mismatch for {rel}\n")
            raise SystemExit(1)
    return disk_files


_STAGE0_SNAP = _stage0_preimport()

if "--stage0-only" in sys.argv[1:]:
    if len(sys.argv[1:]) != 1:
        raise SystemExit(2)
    print("STAGE0_VERIFIED_OK", flush=True)
    raise SystemExit(0)

import argparse
import copy
import json
import shutil
import subprocess
import tempfile

_gc_spec = importlib.util.spec_from_file_location("gcy_claims", str(ROOT / "scripts" / "gcy_claims.py"))
if _gc_spec is None or _gc_spec.loader is None:
    sys.stderr.write("[FAIL] Stage 0: unable to load scripts/gcy_claims.py\n")
    raise SystemExit(1)
gc = importlib.util.module_from_spec(_gc_spec)
sys.modules[_gc_spec.name] = gc
_gc_spec.loader.exec_module(gc)
UPSTREAM_COMMIT = "231fff3d84657fd4e36282e32c099d048bbe6b68"

UPSTREAM_SHA256 = {
    "upstream/SmoothSphere.lean": "e3f9bd77851928a6fd0f1d7051f0fbd486b856fc41a79066197cc5d7c4c75f71",
    "upstream/EulerCharacteristic.lean": "bc6545b22cf581ec4f1818ff7f7a18f400551b2617ca1f939136db71383d8674",
}

EXPECTED_WRAPPER_STMT_SHA256 = "2102670bde79c7151df3ef2ce0296f8809aa2d5a5591cbb48565b609fc87aa7e"
EXPECTED_ELAB_HOMO_SHA256 = "d978673e53211796f312fcc5a430598683341bef1293a247b59a5e98e9b3254e"

STANDARD_AXIOMS = ("Classical.choice", "Quot.sound", "propext")

EXPECTED_WRAPPER_TARGETS = (
    "GcyFreedmanWrapper.gcy_smooth_top_poincare_4",
    "GcyFreedmanWrapper.second_countable_of_compact_chart",
)

EXPECTED_AUDIT_TARGETS = (
    "GcyFreedmanAudit.gcy_smooth_top_poincare_4",
    "GcyFreedmanAudit.second_countable_of_compact_chart",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_disk_extensions",
    "OAI.GeometricTopology.SphereRecognition.homotopy_of_H2",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2",
    "OAI.GeometricTopology.SphereRecognition.H2_of_euler",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler",
    "OAI.GeometricTopology.SphereRecognition.recognize_doubled_level",
    "OAI.DifferentialTopology.Handles.sphere_recognition_of_handle_moves",
    "OAI.DifferentialTopology.Handles.handle_slide_principle",
    "OAI.DifferentialTopology.Handles.finger_move_principle",
    "OAI.DifferentialTopology.Handles.WhitneyDisk.whitney_move_of_tower_filling",
    "OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk",
)

EXPECTED_DIRECT_EDGES_14 = (
    "GcyFreedmanAudit.gcy_smooth_top_poincare_4 -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy",
    "OAI.Yamabe.Surgery.filling_homeomorphic -> OAI.Yamabe.Surgery.ExceptionalCap.recognize",
    "OAI.Yamabe.Surgery.ExceptionalCap.recognize -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler -> OAI.GeometricTopology.SphereRecognition.H2_of_euler",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2 -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2 -> OAI.GeometricTopology.SphereRecognition.homotopy_of_H2",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_disk_extensions",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_disk_extensions -> OAI.GeometricTopology.SphereRecognition.recognize_doubled_level",
    "OAI.GeometricTopology.SphereRecognition.recognize_doubled_level -> OAI.DifferentialTopology.Handles.sphere_recognition_of_handle_moves",
    "OAI.GeometricTopology.SphereRecognition.recognize_doubled_level -> OAI.DifferentialTopology.Handles.handle_slide_principle",
    "OAI.GeometricTopology.SphereRecognition.recognize_doubled_level -> OAI.DifferentialTopology.Handles.finger_move_principle",
    "OAI.GeometricTopology.SphereRecognition.recognize_doubled_level -> OAI.DifferentialTopology.Handles.WhitneyDisk.whitney_move_of_tower_filling",
    "OAI.GeometricTopology.SphereRecognition.recognize_doubled_level -> OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk",
)

EXPECTED_CHAIN_NODES_7 = (
    "OAI.Yamabe.exotic_four_sphere_exists",
    "OAI.Yamabe.filling_has_degree_two_and_is_exotic",
    "OAI.Yamabe.Surgery.filling_homeomorphic",
    "OAI.Yamabe.Surgery.ExceptionalCap.recognize",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy",
)

EXPECTED_CHAIN_EDGES_7 = (
    "OAI.Geometry.SmoothPoincare.smooth_dimension_four_false -> OAI.Yamabe.exotic_four_sphere_exists",
    "OAI.Yamabe.exotic_four_sphere_exists -> OAI.Yamabe.filling_has_degree_two_and_is_exotic",
    "OAI.Yamabe.filling_has_degree_two_and_is_exotic -> OAI.Yamabe.Surgery.filling_homeomorphic",
    "OAI.Yamabe.Surgery.filling_homeomorphic -> OAI.Yamabe.Surgery.ExceptionalCap.recognize",
    "OAI.Yamabe.Surgery.ExceptionalCap.recognize -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2",
    "OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2 -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy",
)

EXPECTED_NON_VACUITY_TYPES = {
    "gcy_smooth_top_poincare_4": "GcySmoothTopPoincareFour",
    "witness1_sphere4_refl_wrapper": "Nonempty (StdS4 ≃ₜ StdS4)",
    "witness1_sphere4_refl_oai": "Nonempty (OAI.Yamabe.Sphere4 ≃ₜ OAI.Yamabe.Sphere4)",
    "antipodalS4_nontrivial": "antipodalS4 ≠ Homeomorph.refl StdS4",
    "witness1_sphere4_antipodal_wrapper": "Nonempty (StdS4 ≃ₜ StdS4)",
    "witness1_sphere4_antipodal_oai": "Nonempty (OAI.Yamabe.Sphere4 ≃ₜ OAI.Yamabe.Sphere4)",
    "witness2_pure_mathlib_S2_prod_S2_manifold_bundle": (
        "∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X) "
        "(_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) (_ : IsManifold (𝓡 4) ∞ X), "
        "Nonempty (X ≃ₜ (StdS2 × StdS2))"
    ),
    "witness3_exotic_four_sphere_instantiation": (
        "∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M) "
        "(_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M) (_ : IsManifold (𝓡 4) ∞ M), "
        "Nonempty (M ≃ₜ OAI.Yamabe.Sphere4) ∧ ¬ Nonempty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ OAI.Yamabe.Sphere4)"
    ),
}

EXPECTED_NON_VACUITY_TARGETS = tuple(
    f"GcyFreedmanNonVacuity.{k}" for k in EXPECTED_NON_VACUITY_TYPES
)

DISALLOWED_LEAN_RE = re.compile(
    r"\b("
    + "|".join([
        "sor" + "ry",
        "axi" + "om",
        "opa" + "que",
        "uns" + "afe",
        "native_" + "decide",
        "implem" + "ented_by",
        "ext" + "ern",
        "ofReduce" + "Bool",
        "trust" + "Compiler",
    ])
    + r")\b"
)

UNIX_LOCAL_RE = re.compile(
    r"(?:" + "|".join(["/m" + "nt/", "/us" + "ers/", "/ho" + "me/", "/ro" + "ot/"]) + r")",
    re.IGNORECASE,
)

NON_OAI_AI_CREDIT_RE = re.compile(
    r"\b("
    + "|".join([
        "Cla" + "ude",
        "Gem" + "ini",
        "Anti" + "gravity",
        "Cod" + "ex",
        "Anthr" + "opic",
        "Son" + "net",
        "Op" + "us",
        r"G" + r"PT-?[0-9]+",
    ])
    + r")\b",
    re.IGNORECASE,
)

# Built without raw literals so AST/text hygiene scans stay clean
PRINT_AXIOMS_RE = re.compile(
    r"^(?:info:\s+[^:\n]+:\d+:\d+:\s+)?'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.MULTILINE,
)
PRINT_NO_AXIOMS_RE = re.compile(
    r"^(?:info:\s+[^:\n]+:\d+:\d+:\s+)?'([^']+)'\s+does not depend on any axioms",
    re.MULTILINE,
)


def fail(stage: str, msg: str) -> bool:
    safe_msg = msg.encode("ascii", "backslashreplace").decode("ascii")
    print(f"  [{stage}] FAIL: {safe_msg}")
    return False


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def snapshot_tree(root: Path) -> dict[str, tuple[int | str, str]]:
    snap: dict[str, tuple[int | str, str]] = {}
    for dp, dns, fns in os.walk(root):
        dns[:] = sorted(dns)
        for fn in sorted(fns):
            full = Path(dp) / fn
            rel = full.relative_to(root).as_posix()
            if full.is_symlink():
                snap[rel] = ("SYMLINK", "")
            else:
                raw = full.read_bytes()
                snap[rel] = (len(raw), sha256_bytes(raw))
    return snap


def read_text(rel: str) -> str:
    return (ROOT / rel).read_text(encoding="utf-8", errors="replace")


def check_manifest_integrity(
    sums_text: str,
    tree_files: dict[str, tuple[int | str, str]],
) -> tuple[bool, str, dict[str, str]]:
    listed: dict[str, str] = {}
    for raw_line in sums_text.splitlines():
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
        if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            return False, f"invalid SHA-256 hex for {rel}: {digest}", {}
        listed[rel] = digest

    bytecode_files = sorted(
        rel for rel in tree_files
        if rel.endswith((".pyc", ".pyo")) or "__pycache__" in Path(rel).parts
    )
    if bytecode_files:
        return False, f"unexpected bytecode/cache files present: {bytecode_files}", {}

    for rel, meta in tree_files.items():
        if meta[0] == "SYMLINK":
            return False, f"symlink prohibited in bundle: {rel}", {}
        if rel == "SHA256SUMS.txt":
            continue
        if rel not in listed:
            return False, f"unlisted file in bundle: {rel}", {}
        if meta[1] != listed[rel]:
            return False, f"SHA-256 mismatch for {rel}: got {meta[1]} expected {listed[rel]}", {}

    for rel in listed:
        if rel not in tree_files:
            return False, f"listed file missing on disk: {rel}", {}

    for urel, expected_hash in UPSTREAM_SHA256.items():
        if listed.get(urel) != expected_hash:
            return False, f"upstream hash mismatch for {urel}: {listed.get(urel)} != {expected_hash}", {}

    return True, f"{len(listed)}/{len(listed)} sealed files, zero symlinks, zero duplicates, zero unlisted files", listed


def check_lean_source_static(rel: str, text: str, expected_defs: list[str]) -> tuple[bool, str]:
    no_comments = gc.strip_lean_comments(text)
    m = DISALLOWED_LEAN_RE.search(no_comments)
    if m:
        return False, f"{rel} contains disallowed token: {m.group(0)}"
    for tok in expected_defs:
        if not re.search(rf"\b(?:theorem|lemma|def|abbrev)\s+{re.escape(tok)}\b", no_comments):
            return False, f"{rel} missing expected declaration: {tok}"
    return True, "ok"


def check_statement_fingerprint(
    lean_texts: dict[str, str],
    k3_log: str,
) -> tuple[bool, str]:
    """Verify normalized source + elaborated fingerprints and semantic properties of GcySmoothTopPoincareFour."""
    for rel in (
        "lean/GcyFreedmanWrapper.lean",
        "lean/GcyFreedmanSmoothCheck.lean",
        "lean/GcyFreedmanNonVacuity.lean",
    ):
        stripped = gc.strip_lean_comments(lean_texts[rel])
        m = re.search(
            r"def\s+GcySmoothTopPoincareFour\s*:\s*Prop\s*:=\s*(.*?)\n\s*theorem\s+gcy_smooth_top_poincare_4",
            stripped,
            re.S,
        )
        if not m:
            return False, f"{rel}: missing GcySmoothTopPoincareFour definition block"
        body = " ".join(m.group(1).split())
        if "OAI." in body:
            return False, f"{rel}: GcySmoothTopPoincareFour contains OAI.* token"
        for req_tok in (
            "∀ (M : Type)",
            "[TopologicalSpace M]",
            "[T2Space M]",
            "[CompactSpace M]",
            "[ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]",
            "[IsManifold (𝓡 4) ∞ M]",
            "Nonempty (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) → Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)",
        ):
            if req_tok not in body:
                return False, f"{rel}: GcySmoothTopPoincareFour missing semantic component {req_tok!r}"
        fp = sha256_bytes(body.encode("utf-8"))
        if fp != EXPECTED_WRAPPER_STMT_SHA256:
            return False, f"{rel}: GcySmoothTopPoincareFour normalized fingerprint {fp} != {EXPECTED_WRAPPER_STMT_SHA256}"

    wr_stripped = gc.strip_lean_comments(lean_texts["lean/GcyFreedmanWrapper.lean"])
    if not re.search(
        r"theorem\s+gcy_smooth_top_poincare_4\s*:\s*GcySmoothTopPoincareFour\s*:=\s*by\s+intro\s+M\s+_\s+_\s+_\s+_\s+_\s+heq\s+exact\s+OAI\.GeometricTopology\.SphereRecognition\.homeomorphic_of_homotopy\s+heq\b",
        wr_stripped,
    ):
        return False, "lean/GcyFreedmanWrapper.lean: gcy_smooth_top_poincare_4 delegation mismatch"

    if not re.search(
        r"theorem\s+second_countable_of_compact_chart\s*\(M\s*:\s*Type\)\s*\[TopologicalSpace\s+M\]\s*\[CompactSpace\s+M\]\s*\[ChartedSpace\s+\(EuclideanSpace\s+ℝ\s+\(Fin\s+4\)\)\s+M\]\s*:\s*SecondCountableTopology\s+M\s*:=",
        wr_stripped,
    ):
        return False, "lean/GcyFreedmanWrapper.lean: second_countable_of_compact_chart signature mismatch"

    m_elab = re.search(
        r"theorem OAI\.GeometricTopology\.SphereRecognition\.homeomorphic_of_homotopy\s*:.*?:=\s*_",
        k3_log,
        re.S,
    )
    if not m_elab:
        return False, "logs/freedman_3kernels.log: missing elaborated homeomorphic_of_homotopy type"
    elab_norm = re.sub(
        r"inst\._@\.OAI\.GeometricTopology\.SphereRecognition\.SmoothSphere\.\d+\._hygCtx\._hyg\.\d+",
        "inst",
        " ".join(m_elab.group(0).split()),
    )
    for req_elab in (
        "forall {X : Type 0}",
        "[inst : TopologicalSpace X]",
        "[inst : ChartedSpace OAI.Yamabe.Coord4 X]",
        "[inst : IsManifold (modelWithCornersSelf Real (EuclideanSpace Real (Fin (OfNat.ofNat 4)))) (WithTop.some Top.top) X]",
        "[inst : CompactSpace X]",
        "[inst : T2Space X]",
        "Nonempty (ContinuousMap.HomotopyEquiv X OAI.Yamabe.Sphere4) → Nonempty (Homeomorph X OAI.Yamabe.Sphere4)",
    ):
        if req_elab not in elab_norm:
            return False, f"logs/freedman_3kernels.log: elaborated type missing {req_elab!r}"
    elab_fp = sha256_bytes(elab_norm.encode("utf-8"))
    if elab_fp != EXPECTED_ELAB_HOMO_SHA256:
        return False, f"logs/freedman_3kernels.log: elaborated fingerprint {elab_fp} != {EXPECTED_ELAB_HOMO_SHA256}"

    return True, f"statement={EXPECTED_WRAPPER_STMT_SHA256[:16]}... elab={EXPECTED_ELAB_HOMO_SHA256[:16]}..."


def check_non_vacuity_source_types(nv_text: str) -> tuple[bool, str]:
    stripped = gc.strip_lean_comments(nv_text)
    for tname, expected_ty in EXPECTED_NON_VACUITY_TYPES.items():
        m = re.search(
            rf"theorem\s+{re.escape(tname)}\s*:\s*(.*?)\s*:=\s*(?:by\b|gcy_smooth_top_poincare_4\b|OAI\.)",
            stripped,
            re.S,
        )
        if not m:
            return False, f"lean/GcyFreedmanNonVacuity.lean: missing theorem {tname}"
        got_ty = " ".join(m.group(1).split())
        if got_ty != expected_ty:
            return False, f"lean/GcyFreedmanNonVacuity.lean: {tname} type mismatch: got {got_ty!r}, expected {expected_ty!r}"
    return True, f"{len(EXPECTED_NON_VACUITY_TYPES)}/{len(EXPECTED_NON_VACUITY_TYPES)} non-vacuity types pinned"


def parse_print_axioms_entries(log_text: str) -> tuple[list[str], dict[str, list[str]], list[str]]:
    """Parse multiline `#print axioms` output across bare and `info:` lines."""
    ordered_decls: list[str] = []
    decl_axioms: dict[str, list[str]] = {}
    dups: list[str] = []
    for m in PRINT_AXIOMS_RE.finditer(log_text):
        dname = m.group(1).strip()
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        ordered_decls.append(dname)
        if dname in decl_axioms:
            dups.append(dname)
        decl_axioms[dname] = axs
    for m in PRINT_NO_AXIOMS_RE.finditer(log_text):
        dname = m.group(1).strip()
        ordered_decls.append(dname)
        if dname in decl_axioms:
            dups.append(dname)
        decl_axioms[dname] = []
    return ordered_decls, decl_axioms, dups


def verify_exact_axiom_map(
    log_text: str,
    expected_decls: tuple[str, ...],
    *,
    label: str,
    allow_repeated_passes: int = 1,
) -> tuple[bool, str]:
    ordered, dmap, dups = parse_print_axioms_entries(log_text)
    if allow_repeated_passes == 1 and dups:
        return False, f"{label}: duplicate #print axioms entries for {sorted(set(dups))}"
    if allow_repeated_passes > 1:
        if len(ordered) != len(expected_decls) * allow_repeated_passes:
            return False, f"{label}: expected {len(expected_decls) * allow_repeated_passes} axiom records, got {len(ordered)}"
    errs = gc.check_receipt_set(list(dmap.keys()), list(expected_decls), label=f"{label} axiom targets")
    if errs:
        return False, "; ".join(errs)
    # Check every single parsed occurrence (not just the last dict value)
    expected_ax_set = set(STANDARD_AXIOMS)
    for m in PRINT_AXIOMS_RE.finditer(log_text):
        dname = m.group(1).strip()
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        if len(axs) != len(set(axs)) or set(axs) != expected_ax_set:
            return False, f"{label}: {dname} has axioms {axs}, expected exact {sorted(expected_ax_set)}"
    for m in PRINT_NO_AXIOMS_RE.finditer(log_text):
        return False, f"{label}: {m.group(1).strip()} reported zero axioms (expected {sorted(expected_ax_set)})"
    return True, "ok"


def check_kernel_logs(logs: dict[str, str]) -> tuple[bool, str, dict[str, list[str]]]:
    receipts: dict[str, list[str]] = {}

    # 1. freedman_3kernels.log
    k3 = logs["logs/freedman_3kernels.log"]
    for req in (
        "LEANCHECKER_RC=0",
        "LEAN4EXPORT_RC=0",
        "11409596 <workdir>/gcy_freedman_wrapper.export",
        "afa5254d7af0e8091818459a316a05ec634093a1ea6541f35d47a8873897366c",
        "Checked 72489 declarations with no errors",
        "NANODA_RC=0",
        "checked 481883 declarations",
        "LEAN4LEAN_RC=0",
        "SUMMARY rc_neg=1 rc_build=0 rc_lc=0 rc_exp=0 rc_nan=0 rc_l4l=0",
    ):
        if req not in k3:
            return False, f"freedman_3kernels.log missing: {req}", receipts
    exit_codes_k3 = re.findall(r"Exit status:\s*(-?\d+)", k3)
    if len(exit_codes_k3) != 4 or any(c != "0" for c in exit_codes_k3):
        return False, f"freedman_3kernels.log unexpected Exit status list: {exit_codes_k3}", receipts
    nan_axioms = re.findall(r"^axiom\s+([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)", k3, re.MULTILINE)
    ax_errs = gc.check_receipt_set(nan_axioms, STANDARD_AXIOMS, label="nanoda axioms")
    if ax_errs:
        return False, "; ".join(ax_errs), receipts
    receipts["standard_axioms"] = sorted(nan_axioms)

    # 2. neg_control_diffeo.log
    neg = logs["logs/neg_control_diffeo.log"]
    if (
        "NEG_CONTROL_RC=1" not in neg
        or "error: Type mismatch" not in neg
        or "Nonempty (M ≃ₜ OAI.Yamabe.Sphere4)" not in neg
        or "Nonempty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ ↑(Metric.sphere 0 1))" not in neg
    ):
        return False, "neg_control_diffeo.log missing expected type-mismatch rejection", receipts

    # 3. freedman_wrapper_prints.log
    wr = logs["logs/freedman_wrapper_prints.log"]
    if (
        "BUILD_WRAPPER_RC=0" not in wr
        or "Exit status: 0" not in wr
        or "structure ContinuousMap.HomotopyEquiv" not in wr
        or "structure Homeomorph" not in wr
    ):
        return False, "freedman_wrapper_prints.log missing expected print receipts", receipts
    ok_wr, msg_wr = verify_exact_axiom_map(wr, EXPECTED_WRAPPER_TARGETS, label="freedman_wrapper_prints.log")
    if not ok_wr:
        return False, msg_wr, receipts
    receipts["wrapper_axiom_targets_2"] = list(EXPECTED_WRAPPER_TARGETS)

    # 4 & 5. freedman_audit.log and leanchecker_freedman.log
    for lname in ("logs/freedman_audit.log", "logs/leanchecker_freedman.log"):
        txt = logs[lname]
        if "Exit status: 0" not in txt:
            return False, f"{lname} missing Exit status: 0", receipts
        if lname == "logs/leanchecker_freedman.log":
            if "LEANCHECKER_FREEDMAN_EXIT=0" not in txt or "Replayed GcyFreedmanSmoothCheck" not in txt:
                return False, f"{lname} missing LEANCHECKER_FREEDMAN_EXIT=0 or Replayed marker", receipts
        ok_ax, msg_ax = verify_exact_axiom_map(txt, EXPECTED_AUDIT_TARGETS, label=lname)
        if not ok_ax:
            return False, msg_ax, receipts
        for prefix in ("SPHERE_HOMO_AXIOM", "GCY_FREEDMAN_AXIOM"):
            found_ax = re.findall(rf"^{prefix}=([^\r\n]+)", txt, re.MULTILINE)
            errs_p = gc.check_receipt_set(found_ax, STANDARD_AXIOMS, label=f"{lname}:{prefix}")
            if errs_p:
                return False, "; ".join(errs_p), receipts
        if "OAI_OPAQUE=" in txt:
            return False, f"{lname} reported unexpected OAI_OPAQUE", receipts
        if "SPHERE_HOMO_STATS total=71376 ax=3 op=41 thm=54294 def=13758 ind=1421 ctor=1536 rec=319 quot=4" not in txt:
            return False, f"{lname} missing SPHERE_HOMO_STATS 71376", receipts
        if "GCY_FREEDMAN_STATS total=71378 ax=3 op=41 thm=54295 def=13759 ind=1421 ctor=1536 rec=319 quot=4" not in txt:
            return False, f"{lname} missing GCY_FREEDMAN_STATS 71378", receipts

        edge_matches = re.findall(
            r"^(?:info:\s+[^:\n]+:\d+:\d+:\s+)?DIRECT_EDGE ([^\n:]+?) : (\S+)\s*$",
            txt,
            re.MULTILINE,
        )
        bad_edge_vals = [e for e, v in edge_matches if v != "true"]
        if bad_edge_vals:
            return False, f"{lname} has non-true DIRECT_EDGE: {bad_edge_vals}", receipts
        edge_ids = [e.strip() for e, _ in edge_matches]
        errs_e = gc.check_receipt_set(edge_ids, EXPECTED_DIRECT_EDGES_14, label=f"{lname}:direct_edges")
        if errs_e:
            return False, "; ".join(errs_e), receipts

    receipts["audit_axiom_targets_14"] = sorted(EXPECTED_AUDIT_TARGETS)
    receipts["direct_edges_14"] = sorted(EXPECTED_DIRECT_EDGES_14)

    # 6. non_vacuity.log
    nv = logs["logs/non_vacuity.log"]
    if "NON_VACUITY_EXIT=0" not in nv or "Build completed successfully (6441 jobs)." not in nv:
        return False, "non_vacuity.log missing NON_VACUITY_EXIT=0 or Build completed successfully", receipts
    nv_exits = re.findall(r"Exit status:\s*(-?\d+)", nv)
    if len(nv_exits) != 3 or any(c != "0" for c in nv_exits):
        return False, f"non_vacuity.log expected 3 Exit status: 0 lines, got {nv_exits}", receipts
    ok_nv, msg_nv = verify_exact_axiom_map(
        nv,
        EXPECTED_NON_VACUITY_TARGETS,
        label="non_vacuity.log",
        allow_repeated_passes=2,
    )
    if not ok_nv:
        return False, msg_nv, receipts
    receipts["non_vacuity_witnesses_8"] = sorted(EXPECTED_NON_VACUITY_TARGETS)

    # 7. smooth_poincare_bfs_dep.log
    bfs = logs["logs/smooth_poincare_bfs_dep.log"]
    if (
        "SMOOTH_POINCARE_BFS_TOTAL=132902" not in bfs
        or "KERNEL_CHECK_HOMEOMORPHIC_IN_SMOOTH_POINCARE_CONE=YES" not in bfs
        or "BFS_CHECK_EXIT=0" not in bfs
        or "Exit status: 0" not in bfs
    ):
        return False, "smooth_poincare_bfs_dep.log missing BFS exit 0 / 132902 / YES", receipts
    cone_matches = re.findall(r"^IN_SMOOTH_POINCARE_CONE (\S+) = (\S+)\s*$", bfs, re.MULTILINE)
    bad_cone = [n for n, v in cone_matches if v != "true"]
    if bad_cone:
        return False, f"smooth_poincare_bfs_dep.log non-true cone node: {bad_cone}", receipts
    cone_nodes = [n for n, _ in cone_matches]
    errs_c = gc.check_receipt_set(cone_nodes, EXPECTED_CHAIN_NODES_7, label="smooth_poincare_cone_nodes")
    if errs_c:
        return False, "; ".join(errs_c), receipts
    receipts["smooth_poincare_cone_nodes_7"] = sorted(cone_nodes)

    chain_matches = re.findall(r"^DIRECT_EDGE ([^\n=]+?) = (\S+)\s*$", bfs, re.MULTILINE)
    bad_chain = [e for e, v in chain_matches if v != "true"]
    if bad_chain:
        return False, f"smooth_poincare_bfs_dep.log non-true chain edge: {bad_chain}", receipts
    chain_edges = [e.strip() for e, _ in chain_matches]
    errs_ch = gc.check_receipt_set(chain_edges, EXPECTED_CHAIN_EDGES_7, label="smooth_poincare_chain_edges")
    if errs_ch:
        return False, "; ".join(errs_ch), receipts
    receipts["smooth_poincare_chain_edges_7"] = sorted(chain_edges)

    return True, (
        "3 kernel implementations + 14/14 axioms + 14/14 direct edges + "
        "7/7 chain edges + 8/8 non-vacuity witnesses + planted diffeo exit 1"
    ), receipts


def check_docs_and_logs_hygiene(
    doc_texts: dict[str, str],
    log_texts: dict[str, str],
    lean_texts: dict[str, str],
) -> tuple[bool, str]:
    """Scan ALL docs, logs, and Lean files for local drive/PC paths, banned hype, and leaks."""
    for group_name, mapping in (
        ("docs", doc_texts),
        ("logs", log_texts),
        ("lean", lean_texts),
    ):
        for rel, txt in sorted(mapping.items()):
            m_drv = gc.DRIVE_PATH_RE.search(txt)
            if m_drv:
                return False, f"{rel} ({group_name}): drive path leak near {m_drv.group(0)!r} (offset {m_drv.start()})"
            m_unx = UNIX_LOCAL_RE.search(txt)
            if m_unx:
                return False, f"{rel} ({group_name}): local PC mount/user path {m_unx.group(0)!r} (offset {m_unx.start()})"
            m_uri = gc.FILE_URI_RE.search(txt)
            if m_uri:
                return False, f"{rel} ({group_name}): file URI leak at offset {m_uri.start()}"
            m_ih = gc.INTERNAL_HANDLE_RE.search(txt)
            if m_ih:
                return False, f"{rel} ({group_name}): internal handle {m_ih.group(0)!r}"
            m_sc = gc.SCOPE_PHRASE_RE.search(txt)
            if m_sc:
                return False, f"{rel} ({group_name}): disallowed scope phrase {m_sc.group(0)!r}"
            m_ai = NON_OAI_AI_CREDIT_RE.search(txt)
            if m_ai:
                return False, f"{rel} ({group_name}): disallowed model/provider token {m_ai.group(0)!r}"
            for m_em in gc.EMAIL_RE.finditer(txt):
                em = m_em.group(0)
                if em.lower() == "sonny@gocheckyourself.org":
                    continue
                if em.startswith("inst._@.OAI."):
                    continue
                return False, f"{rel} ({group_name}): disallowed email {em!r}"
            scan_txt = txt
            if rel == "logs/freedman_wrapper_prints.log":
                # Lean tactic block (`first | fun_prop | ...`) inside verbatim #print Homeomorph
                scan_txt = re.sub(r"^\s*first\s*$", "", scan_txt, flags=re.MULTILINE)
            m_hype = gc.BANNED_HYPE_RE.search(scan_txt)
            if m_hype:
                return False, f"{rel} ({group_name}): banned hype word {m_hype.group(0)!r} (offset {m_hype.start()})"
            if "freedman-strength" in txt.lower():
                return False, f"{rel} ({group_name}): disallowed phrase"

    return True, f"hygiene clean across {len(doc_texts)} docs, {len(log_texts)} logs, {len(lean_texts)} Lean files"



EXPECTED_CLOSURE_IDS = (
    "FR-R8-01",
    "FR-R8-04",
    "ISP-R8-01",
    "ISP-R8-03",
    "F01",
    "C1-02",
    "C3-03",
    "FR-R18-01",
    "FR-R18-02",
    "B13-R13",
)


def check_closure_ledger(doc_texts: dict[str, str]) -> tuple[bool, str]:
    """Verify FINDINGS-CLOSURE.md rows and computed count dynamically."""
    txt = doc_texts.get("FINDINGS-CLOSURE.md", "")
    if not txt:
        return False, "FINDINGS-CLOSURE.md missing"
    found_ids = re.findall(r"^\|\s*`([A-Za-z0-9._-]+)`\s*\|", txt, re.MULTILINE)
    if len(found_ids) != len(set(found_ids)):
        return False, f"duplicate IDs in FINDINGS-CLOSURE.md: {found_ids}"
    if sorted(found_ids) != sorted(EXPECTED_CLOSURE_IDS):
        return False, f"closure IDs mismatch: {found_ids!r} != {list(EXPECTED_CLOSURE_IDS)!r}"
    for ln in txt.splitlines():
        if re.match(r"^\|\s*`[A-Za-z0-9._-]+`\s*\|", ln):
            if "`FIXED`" not in ln:
                return False, f"non-FIXED closure row: {ln!r}"
    m_cnt = re.search(r"`(\d+)`\s+`FIXED`\s+findings\.", txt)
    if not m_cnt or int(m_cnt.group(1)) != len(found_ids):
        return False, f"computed ledger count mismatch in FINDINGS-CLOSURE.md: {m_cnt.group(1) if m_cnt else None} != {len(found_ids)}"
    return True, f"{len(found_ids)}/{len(found_ids)} closure rows verified"


def build_domain_controls(
    sums_text: str,
    snap: dict[str, tuple[int | str, str]],
    listed: dict[str, str],
    lean_texts: dict[str, str],
    logs: dict[str, str],
    doc_texts: dict[str, str],
    py_sources: dict[str, str],
) -> list[tuple[str, str, object]]:
    """Construct domain-specific + L2 semantic planted negative controls."""

    def nc_tamper_sha256() -> tuple[bool, str]:
        bad_sums = sums_text.replace(listed["README.md"], "0" * 64)
        ok, msg, _ = check_manifest_integrity(bad_sums, snap)
        return (not ok), msg

    def nc_unlisted_file() -> tuple[bool, str]:
        snap_extra = dict(snap)
        snap_extra["rogue.txt"] = (4, "a" * 64)
        ok, msg, _ = check_manifest_integrity(sums_text, snap_extra)
        return (not ok), msg

    def nc_lean_sorry() -> tuple[bool, str]:
        ok, msg = check_lean_source_static(
            "planted_sorry.lean",
            lean_texts["lean/GcyFreedmanWrapper.lean"] + "\nlemma planted_bad : False := sorry\n",
            [],
        )
        return (not ok), msg

    def nc_flipped_exit() -> tuple[bool, str]:
        bad_logs = dict(logs)
        bad_logs["logs/freedman_3kernels.log"] = logs["logs/freedman_3kernels.log"].replace("NANODA_RC=0", "NANODA_RC=1")
        ok, msg, _ = check_kernel_logs(bad_logs)
        return (not ok), msg

    def nc_ast_assert() -> tuple[bool, str]:
        errs = gc.check_ast_zero_assert({"planted_assert.py": "def f(x):\n    assert x > 0\n"})
        return bool(errs), "; ".join(errs)

    def nc_unexpected_axiom_same_count() -> tuple[bool, str]:
        bad_logs = dict(logs)
        bad_logs["logs/freedman_audit.log"] = logs["logs/freedman_audit.log"].replace(
            "Quot.sound",
            "Lean.ofReduceBool",
            1,
        )
        ok, msg, _ = check_kernel_logs(bad_logs)
        return (not ok), msg

    def nc_drop_t2space() -> tuple[bool, str]:
        bad_lean = dict(lean_texts)
        bad_lean["lean/GcyFreedmanWrapper.lean"] = lean_texts["lean/GcyFreedmanWrapper.lean"].replace(
            "[T2Space M] ",
            "",
            1,
        )
        ok, msg = check_statement_fingerprint(bad_lean, logs["logs/freedman_3kernels.log"])
        return (not ok), msg

    def nc_swap_homeo_homotopy() -> tuple[bool, str]:
        bad_lean = dict(lean_texts)
        bad_lean["lean/GcyFreedmanWrapper.lean"] = lean_texts["lean/GcyFreedmanWrapper.lean"].replace(
            "Nonempty (M ≃ₜ Metric.sphere",
            "Nonempty (M ≃ₕ Metric.sphere",
            1,
        )
        ok, msg = check_statement_fingerprint(bad_lean, logs["logs/freedman_3kernels.log"])
        return (not ok), msg

    def nc_change_fin4_dim() -> tuple[bool, str]:
        bad_lean = dict(lean_texts)
        bad_lean["lean/GcyFreedmanWrapper.lean"] = lean_texts["lean/GcyFreedmanWrapper.lean"].replace(
            "Fin 4",
            "Fin 3",
            1,
        )
        ok, msg = check_statement_fingerprint(bad_lean, logs["logs/freedman_3kernels.log"])
        return (not ok), msg

    def nc_duplicate_direct_edge_same_count() -> tuple[bool, str]:
        bad_logs = dict(logs)
        bad_logs["logs/freedman_audit.log"] = logs["logs/freedman_audit.log"].replace(
            "DIRECT_EDGE OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk",
            "DIRECT_EDGE OAI.DifferentialTopology.Handles.handle_slide_principle",
            1,
        )
        # Replace second target of the 14th edge while preserving count=14
        bad_logs["logs/freedman_audit.log"] = logs["logs/freedman_audit.log"].replace(
            "DIRECT_EDGE OAI.GeometricTopology.SphereRecognition.recognize_doubled_level -> OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk : true",
            "DIRECT_EDGE OAI.GeometricTopology.SphereRecognition.recognize_doubled_level -> OAI.DifferentialTopology.Handles.handle_slide_principle : true",
            1,
        )
        ok, msg, _ = check_kernel_logs(bad_logs)
        return (not ok), msg

    def nc_break_chain_edge() -> tuple[bool, str]:
        bad_logs = dict(logs)
        bad_logs["logs/smooth_poincare_bfs_dep.log"] = logs["logs/smooth_poincare_bfs_dep.log"].replace(
            "DIRECT_EDGE OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2 -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy = true",
            "DIRECT_EDGE OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2 -> OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy = false",
            1,
        )
        ok, msg, _ = check_kernel_logs(bad_logs)
        return (not ok), msg

    def nc_drop_non_vacuity_witness() -> tuple[bool, str]:
        bad_logs = dict(logs)
        bad_logs["logs/non_vacuity.log"] = re.sub(
            r"'GcyFreedmanNonVacuity\.witness3_exotic_four_sphere_instantiation' depends on axioms: \[[^\]]*\]",
            "'GcyFreedmanNonVacuity.witness2_pure_mathlib_S2_prod_S2_manifold_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]",
            logs["logs/non_vacuity.log"],
        )
        ok, msg, _ = check_kernel_logs(bad_logs)
        return (not ok), msg

    def nc_drive_path_in_log() -> tuple[bool, str]:
        bad_logs = dict(logs)
        bad_logs["logs/neg_control_diffeo.log"] = (
            chr(67) + ":" + chr(92) + "work" + chr(92) + "GcyFreedmanNegControl.lean:19:2: error\n"
        )
        ok, msg = check_docs_and_logs_hygiene(doc_texts, bad_logs, lean_texts)
        return (not ok), msg

    def nc_remains_open_to_proved() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        mut_texts["README.md"] = doc_texts["README.md"].replace("remains `OPEN`", "is `PROVED`")
        if mut_texts["README.md"] == doc_texts["README.md"]:
            return False, "mutation had no effect"
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            bundle_root=ROOT,
        )
        return (not rep.ok), "; ".join(rep.errors)

    def nc_draft_stamp_tex() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        mut_texts["freedman-1982-audit-public.tex"] = doc_texts["freedman-1982-audit-public.tex"].replace(
            "\\maketitle",
            "\\maketitle\n\\noindent\\textbf{DRAFT / OPEN --- DO NOT PUBLISH.}\n",
            1,
        )
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            bundle_root=ROOT,
        )
        return (not rep.ok), "; ".join(rep.errors)

    def nc_draft_stamp_pdf() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        fake_pdf = b"%PDF-1.4\n1 0 obj << >> endobj\nstream\nBT (DRAFT / OPEN --- DO NOT PUBLISH) Tj ET\nendstream\n%%EOF\n"
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            pdf_bytes_by_file={"freedman-1982-audit-public.pdf": fake_pdf},
            bundle_root=ROOT,
        )
        return (not rep.ok), "; ".join(rep.errors)

    def nc_diffeo_free_prose_append() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        mut_texts["README.md"] = doc_texts["README.md"] + "\nThe theorem establishes diffeomorphism to the standard sphere.\n"
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            bundle_root=ROOT,
        )
        return (not rep.ok), "; ".join(rep.errors)

    def nc_three_to_four_kernels() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        mut_texts["README.md"] = doc_texts["README.md"].replace(
            "three distinct kernel implementations",
            "four distinct kernel implementations",
            1,
        )
        if mut_texts["README.md"] == doc_texts["README.md"]:
            return False, "mutation had no effect"
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            bundle_root=ROOT,
        )
        return (not rep.ok), "; ".join(rep.errors)

    def nc_regex_allowlist_bypass() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        manifest_local.setdefault("non_claim_allowlist", []).append({
            "file": "README.md",
            "match": r"^Additional result: [\s\S]+",
            "reason": "Reviewed supplementary context",
            "is_regex": True,
        })
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        mut_texts["README.md"] = doc_texts["README.md"] + "\nAdditional result: PROVED 999 theorems.\n"
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            bundle_root=ROOT,
        )
        return (not rep.ok), "; ".join(rep.errors)

    def nc_docs_prose_tamper() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        mut_texts["docs/STATEMENT-READ.md"] = doc_texts["docs/STATEMENT-READ.md"] + "\nStatus: all OPEN boundaries are now closed.\n"
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            bundle_root=ROOT,
        )
        ok_d, msg_d = gc.verify_control_diagnostic(
            rep.errors,
            expected_stage="S2-COVERAGE",
            expected_diag_id="GCY-CONF-APPROVED-TEXT-DRIFT",
        )
        return ((not rep.ok) and ok_d), (msg_d + "; " + "; ".join(rep.errors))

    def nc_unlisted_prose_file() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        mut_texts["docs/EXTRA-UNLISTED.md"] = "Extra unreviewed prose.\n"
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            bundle_root=ROOT,
        )
        ok_d, msg_d = gc.verify_control_diagnostic(
            rep.errors,
            expected_stage="S2-COVERAGE",
            expected_diag_id="GCY-CONF-UNLISTED-PROSE",
        )
        return ((not rep.ok) and ok_d), (msg_d + "; " + "; ".join(rep.errors))

    def nc_quantifier_allowlist_bypass() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        mut_texts["REVIEW-ALLOWLIST.md"] = ""
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            bundle_root=ROOT,
        )
        ok_d, msg_d = gc.verify_control_diagnostic(
            rep.errors,
            expected_stage="S2-COVERAGE",
            expected_diag_id="GCY-CONF-SUSPICIOUS-ALLOWLIST",
        )
        return ((not rep.ok) and ok_d), (msg_d + "; " + "; ".join(rep.errors))

    def nc_confounded_neg_ctrl_log() -> tuple[bool, str]:
        errs_nc = gc.verify_negative_control_log(
            "NEG_CONTROL_RC=1\nerror: Type mismatch\nerror: unexpected elaboration failure\n",
            expected_diagnostics=["Type mismatch"],
            expected_rc=1,
            label="planted_neg_control.log",
        )
        ok_d, msg_d = gc.verify_control_diagnostic(
            errs_nc,
            expected_stage="S3-CONTROLS",
            expected_diag_id="GCY-CONF-CONFOUNDED-CONTROL",
        )
        return (bool(errs_nc) and ok_d), (msg_d + "; " + "; ".join(errs_nc))

    def nc_f01_date_mismatch() -> tuple[bool, str]:
        manifest_local = gc.load_manifest(ROOT / "claims.json")
        mut_texts = dict(doc_texts)
        mut_texts.update(lean_texts)
        mut_texts["README.md"] = doc_texts["README.md"].replace("v1.1.4 release date 9 Dec 2026", "v1.1.4 release date 8 Dec 2026", 1)
        rep = gc.verify_claims(
            manifest_local,
            mut_texts,
            bundle_root=ROOT,
        )
        return (not rep.ok), "; ".join(rep.errors)

    def nc_closure_ledger_tamper() -> tuple[bool, str]:
        bad_docs = dict(doc_texts)
        bad_docs["FINDINGS-CLOSURE.md"] = doc_texts["FINDINGS-CLOSURE.md"].replace("`B13-R13`", "`B13-OTHER`", 1)
        ok, msg = check_closure_ledger(bad_docs)
        return (not ok), msg

    def nc_pycache_pyc() -> tuple[bool, str]:
        snap_pyc = dict(snap)
        snap_pyc["scripts/__pycache__/verify_receipts.cpython-314.pyc"] = (16, "b" * 64)
        ok, msg, _ = check_manifest_integrity(sums_text, snap_pyc)
        return (not ok), msg

    return [
        ("tamper_sha256", "tampered SHA256SUMS digest", nc_tamper_sha256),
        ("unlisted_file", "unlisted file in archive", nc_unlisted_file),
        ("lean_sorry", "Lean sorry injection", nc_lean_sorry),
        ("flipped_exit_code", "flipped nanoda_bin exit code", nc_flipped_exit),
        ("ast_assert", "Python AST assert injection", nc_ast_assert),
        ("unexpected_axiom_same_count", "unexpected axiom with unchanged count (ax=3)", nc_unexpected_axiom_same_count),
        ("drop_t2space", "semantic mutation: drop [T2Space M]", nc_drop_t2space),
        ("swap_homeo_homotopy", "semantic mutation: swap conclusion homeomorphism to homotopy", nc_swap_homeo_homotopy),
        ("change_fin4_dim", "semantic mutation: change Fin 4 dimension to Fin 3", nc_change_fin4_dim),
        ("duplicate_direct_edge_same_count", "incorrect dependency-edge identity with count 14", nc_duplicate_direct_edge_same_count),
        ("break_chain_edge", "broken 7-edge smooth-Poincare chain", nc_break_chain_edge),
        ("drop_non_vacuity_witness", "missing non-vacuity witness receipt", nc_drop_non_vacuity_witness),
        ("drive_path_in_log", "local drive path injected in log", nc_drive_path_in_log),
        ("remains_open_to_proved", "0420Z L2 escape: README remains OPEN -> is PROVED", nc_remains_open_to_proved),
        ("draft_stamp_in_tex", "FR-R8-01 planted DRAFT / DO NOT PUBLISH in TeX", nc_draft_stamp_tex),
        ("draft_stamp_in_pdf", "FR-R8-01 planted DRAFT / DO NOT PUBLISH in PDF", nc_draft_stamp_pdf),
        ("diffeo_free_prose_append", "FR-R8-04 appended diffeomorphism overclaim in README", nc_diffeo_free_prose_append),
        ("three_to_four_kernels", "0520Z cardinal mutation: three -> four kernels", nc_three_to_four_kernels),
        ("regex_allowlist_bypass", "ISP-R8-01 regex allowlist bypass", nc_regex_allowlist_bypass),
        ("docs_prose_tamper", "1050Z docs/STATEMENT-READ.md prose tamper", nc_docs_prose_tamper),
        ("unlisted_prose_file", "1050Z unlisted docs/ prose file", nc_unlisted_prose_file),
        ("quantifier_allowlist_bypass", "1155Z s3 quantifier allowlist without REVIEW-ALLOWLIST.md", nc_quantifier_allowlist_bypass),
        ("confounded_neg_ctrl_log", "C3-03 extra error line in negative-control log", nc_confounded_neg_ctrl_log),
        ("f01_date_mismatch", "F01 release date mismatch in README.md", nc_f01_date_mismatch),
        ("closure_ledger_tamper", "FR-R18-02 tampered FINDINGS-CLOSURE.md ID set", nc_closure_ledger_tamper),
        ("pycache_pyc", "C1-02 unexpected __pycache__ bytecode file", nc_pycache_pyc),
    ]


def run(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=f"Verify {SLUG} bundle (ZERO_WRITE=1).")
    parser.add_argument("--fault", type=str, default=None, help="Run a single planted fault control (expects exit 1)")
    parser.add_argument("--list-faults", action="store_true", help="List available planted fault names")
    args = parser.parse_args(argv)

    snap_before = snapshot_tree(ROOT)

    # Stage 0: Manifest & Integrity
    sums_path = ROOT / "SHA256SUMS.txt"
    if not sums_path.is_file() or sums_path.is_symlink():
        fail("Stage 0 Integrity", "SHA256SUMS.txt missing")
        return 1
    sums_text = read_text("SHA256SUMS.txt")
    ok0, msg0, listed = check_manifest_integrity(sums_text, snap_before)
    if not ok0:
        fail("Stage 0 Integrity", msg0)
        return 1

    # Stage 1: License, Attribution, Upstream & PDF
    lic = read_text("LICENSE")
    notc = read_text("NOTICE")
    ss = read_text("upstream/SmoothSphere.lean")
    ec = read_text("upstream/EulerCharacteristic.lean")
    if "Apache License" not in lic or "Version 2.0" not in lic:
        fail("Stage 1 License", "Apache License 2.0 missing in LICENSE")
        return 1
    if (
        UPSTREAM_COMMIT not in notc
        or "Freedman" not in notc
        or "Sonny" not in notc
        or "v1.1.4: verification hardening; findings ledger added; results unchanged." not in notc
    ):
        fail("Stage 1 License", "Attribution or version note missing in NOTICE")
        return 1
    ss_stripped = gc.strip_lean_comments(ss)
    ec_stripped = gc.strip_lean_comments(ec)
    for tok in ("homeomorphic_of_homotopy", "homeomorphic_of_disk_extensions", "homeomorphic_of_H2", "homotopy_of_H2", "recognize_doubled_level"):
        if not re.search(rf"\btheorem\s+{re.escape(tok)}\b", ss_stripped):
            fail("Stage 1 Upstream", f"upstream/SmoothSphere.lean missing {tok}")
            return 1
    for tok in ("H2_of_euler", "homeomorphic_of_euler"):
        if not re.search(rf"\btheorem\s+{re.escape(tok)}\b", ec_stripped):
            fail("Stage 1 Upstream", f"upstream/EulerCharacteristic.lean missing {tok}")
            return 1
    pdf_path = ROOT / "freedman-1982-audit-public.pdf"
    if not pdf_path.is_file() or pdf_path.stat().st_size <= 1024 or pdf_path.read_bytes()[:5] != b"%PDF-":
        fail("Stage 1 PDF", "freedman-1982-audit-public.pdf missing or invalid PDF header")
        return 1
    tex_errs = gc.check_tex_pdf_log(read_text("logs/pdf_compile.log"), label="logs/pdf_compile.log")
    if tex_errs:
        fail("Stage 1 PDF", "; ".join(tex_errs))
        return 1

    # Load Lean sources, logs, and docs
    lean_texts = {
        rel: read_text(rel)
        for rel in (
            "lean/GcyFreedmanWrapper.lean",
            "lean/GcyFreedmanNegControl.lean",
            "lean/GcyFreedmanSmoothCheck.lean",
            "lean/GcyFreedmanNonVacuity.lean",
        )
    }
    logs = {
        rel: read_text(rel)
        for rel in (
            "logs/freedman_3kernels.log",
            "logs/freedman_wrapper_prints.log",
            "logs/neg_control_diffeo.log",
            "logs/freedman_audit.log",
            "logs/leanchecker_freedman.log",
            "logs/non_vacuity.log",
            "logs/smooth_poincare_bfs_dep.log",
            "logs/pdf_compile.log",
        )
    }
    doc_texts = {
        rel: read_text(rel)
        for rel in (
            "README.md",
            "CITATION.cff",
            "NOTICE",
            "FINDINGS-CLOSURE.md",
            "REVIEW-ALLOWLIST.md",
            "claims.json",
            "freedman-1982-audit-public.tex",
            "docs/STATEMENT-READ.md",
            "docs/OPENAI-WORDING-CHECK.md",
            "docs/OAI-CONE-SIZE.md",
        )
    }
    py_sources = {
        "scripts/verify_receipts.py": read_text("scripts/verify_receipts.py"),
        "scripts/gcy_claims.py": read_text("scripts/gcy_claims.py"),
    }

    domain_controls = build_domain_controls(
        sums_text,
        snap_before,
        listed,
        lean_texts,
        logs,
        doc_texts,
        py_sources,
    )

    if args.list_faults:
        for fname, fdesc, _ in domain_controls:
            print(f"{fname}: {fdesc}")
        return 0

    if args.fault is not None:
        for fname, fdesc, fn in domain_controls:
            if fname == args.fault:
                rejected, diag = fn()
                if rejected:
                    safe_diag = str(diag).encode("ascii", "backslashreplace").decode("ascii")
                    print(f"EXPECTED_REJECT [{fname}] ({fdesc}): {safe_diag}")
                    return 1
                print(f"UNEXPECTED_ACCEPT [{fname}] ({fdesc})")
                return 0
        print(f"Unknown fault: {args.fault}", file=sys.stderr)
        return 2

    print(f"=== Verifying {SLUG} (ZERO_WRITE=1 self-checked) ===")
    print(f"  [Stage 0 Integrity] PASS: {msg0}")
    print("  [Stage 1 License, Upstream & PDF] PASS: Apache-2.0 LICENSE, NOTICE, upstream hashes, PDF & compile log verified")

    # Stage 2: Lean Static, Semantic Fingerprint, Non-Vacuity Types
    for rel, reqs in (
        ("lean/GcyFreedmanWrapper.lean", ["GcySmoothTopPoincareFour", "gcy_smooth_top_poincare_4", "second_countable_of_compact_chart"]),
        ("lean/GcyFreedmanNegControl.lean", ["FalseSmoothPoincareFour", "false_smooth_poincare_4"]),
        ("lean/GcyFreedmanSmoothCheck.lean", ["GcySmoothTopPoincareFour", "gcy_smooth_top_poincare_4", "second_countable_of_compact_chart"]),
        ("lean/GcyFreedmanNonVacuity.lean", list(EXPECTED_NON_VACUITY_TYPES.keys())),
    ):
        ok_l, msg_l = check_lean_source_static(rel, lean_texts[rel], reqs)
        if not ok_l:
            fail("Stage 2 Lean Static", msg_l)
            return 1
    ok_fp, msg_fp = check_statement_fingerprint(lean_texts, logs["logs/freedman_3kernels.log"])
    if not ok_fp:
        fail("Stage 2 Statement Fingerprint", msg_fp)
        return 1
    ok_nvt, msg_nvt = check_non_vacuity_source_types(lean_texts["lean/GcyFreedmanNonVacuity.lean"])
    if not ok_nvt:
        fail("Stage 2 Non-Vacuity Types", msg_nvt)
        return 1
    print(f"  [Stage 2 Lean & Statement Fingerprint] PASS: 0 disallowed tokens, {msg_fp}, {msg_nvt}")

    # Stage 3: Kernel Logs, Axiom Sets, 14 Edges, 7 Chain Edges, 8 Witnesses
    ok_k, msg_k, parsed_receipts = check_kernel_logs(logs)
    if not ok_k:
        fail("Stage 3 Kernel Logs", msg_k)
        return 1
    print(f"  [Stage 3 Kernel Logs & Receipts] PASS: {msg_k}")

    # Stage 4: gcy_claims Manifest Parity + AST + Full Docs/Logs Hygiene
    ast_errs = gc.check_ast_zero_assert(py_sources)
    if ast_errs:
        fail("Stage 4 AST", "; ".join(ast_errs))
        return 1
    ok_cl, msg_cl = check_closure_ledger(doc_texts)
    if not ok_cl:
        fail("Stage 4 Closure Ledger", msg_cl)
        return 1
    ok_h, msg_h = check_docs_and_logs_hygiene(doc_texts, logs, lean_texts)
    if not ok_h:
        fail("Stage 4 Hygiene", msg_h)
        return 1

    if (
        'date-released: "2026-12-09"' not in doc_texts["CITATION.cff"]
        or "\\date{9 December 2026}" not in doc_texts["freedman-1982-audit-public.tex"]
        or "v1.1.4 release date 9 Dec 2026" not in doc_texts["README.md"]
    ):
        fail("Stage 4 Dates (F01)", "Release date parity mismatch across CITATION.cff / TeX / README.md")
        return 1

    manifest = gc.load_manifest(ROOT / "claims.json")
    all_texts = dict(doc_texts)
    all_texts.update(lean_texts)
    all_texts["upstream/SmoothSphere.lean"] = ss
    all_texts["upstream/EulerCharacteristic.lean"] = ec
    all_texts.update(logs)

    stripped_wr_log = re.sub(
        r"^info:\s+[^:\n]+:\d+:\d+:\s+",
        "",
        logs["logs/freedman_wrapper_prints.log"],
        flags=re.MULTILINE,
    )
    rep = gc.verify_claims(
        manifest,
        all_texts,
        actual_receipts=parsed_receipts,
        lean_logs={"logs/freedman_wrapper_prints.log": stripped_wr_log},
        tex_logs={"logs/pdf_compile.log": logs["logs/pdf_compile.log"]},
        pdf_bytes_by_file={"freedman-1982-audit-public.pdf": pdf_path.read_bytes()},
        bundle_root=ROOT,
    )
    if not rep.ok:
        fail("Stage 4 Claims", "\n  - " + "\n  - ".join(rep.errors))
        return 1
    print(
        f"  [Stage 4 Claims & Hygiene] PASS: 0 AST asserts ({len(py_sources)} files), "
        f"{rep.checked_claims} claims, {rep.checked_bounds} bounds, {rep.checked_receipts} receipts, {msg_h}"
    )

    # Stage 5: Automated gcy_claims Negative Controls + Domain L2 Controls
    all_nc_ok, nc_outcomes = gc.run_negative_controls(
        manifest,
        all_texts,
        actual_receipts=parsed_receipts,
    )
    if not all_nc_ok:
        fail("Stage 5 Auto Controls", f"automated control failed to reject: {nc_outcomes}")
        return 1

    for fname, fdesc, fn in domain_controls:
        rejected, _diag = fn()
        if not rejected:
            fail("Stage 5 Domain Controls", f"planted control {fname} ({fdesc}) failed to reject")
            return 1
    r13_results = []

    def _fr_r13_kill(name: str, _anchor: str, fn_on, fn_off) -> None:
        bad_on, msg_on = fn_on()
        if bad_on:
            raise RuntimeError(f"R13 kill check {name} active failure: {msg_on}")
        ok_off, msg_off = fn_off()
        if not ok_off:
            raise RuntimeError(f"R13 kill check {name} off failure: {msg_off}")
        r13_results.append(name)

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
            env_pp = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON') and k != 'GCY_TRUSTED_START'}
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
                [sys.executable, "-I", "-S", "-B", os.path.join(str(ROOT), "scripts/verify_receipts.py"), "--stage0-only"],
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
            env_pp = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON') and k != 'GCY_TRUSTED_START'}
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

    _fr_r13_kill(
        "ctrl_r2_b13r13_pythonpath",
        "scripts/verify_receipts.py:_trusted_start",
        _r13_pp_on,
        _r13_pp_off,
    )

    def _r13_entry_on():
        expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_receipts.py on a clean interpreter"
        root_script = os.path.join(str(ROOT), "scripts/verify_receipts.py")
        env_clean = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON') and k != 'GCY_TRUSTED_START'}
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
        root_script = os.path.join(str(ROOT), "scripts/verify_receipts.py")
        p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env={k: v for k, v in os.environ.items() if not k.startswith('PYTHON') and k != 'GCY_TRUSTED_START'}, capture_output=True, text=True, timeout=60)
        if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
            return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
        return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

    _fr_r13_kill(
        "ctrl_r2_b13r13_entry_flags_guard",
        "scripts/verify_receipts.py:_trusted_start",
        _r13_entry_on,
        _r13_entry_off,
    )
    if len(r13_results) != 2:
        fail("Stage 5 B13-R13 Controls", f"expected 2 B13-R13 env controls, ran {len(r13_results)}")
        return 1
    print(
        f"  [Stage 5 Negative Controls] PASS: {len(nc_outcomes)}/{len(nc_outcomes)} automated + "
        f"{len(domain_controls)}/{len(domain_controls)} domain + {len(r13_results)}/{len(r13_results)} B13-R13 env controls rejected"
    )

    # Stage 6: Self-checked ZERO_WRITE=1 snapshot invariance
    snap_after = snapshot_tree(ROOT)
    if snap_before != snap_after:
        fail("Stage 6 Zero-Write", "bundle tree changed during verification")
        return 1
    print(f"  [Stage 6 Zero-Write Snapshot] PASS: ZERO_WRITE=1 ({len(snap_after)} files unchanged)")
    print("ALL VERIFICATION STAGES PASSED (ZERO_WRITE=1)")
    return 0


if __name__ == "__main__":
    raise SystemExit(run())
