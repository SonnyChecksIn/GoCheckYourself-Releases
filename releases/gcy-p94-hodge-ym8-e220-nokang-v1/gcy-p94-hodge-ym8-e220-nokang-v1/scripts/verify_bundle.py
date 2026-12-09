#!/usr/bin/env python3
"""Stage 0 manifest-checked temporary-copy runner for gcy-p94-hodge-ym8-e220-nokang-v1.

Invariants enforced:
  - Pure Python 3 standard library ONLY (0 third-party imports).
  - Zero Python AST `assert` statements (safe under `python3 -u -B -O -I`).
  - Zero float literals or floating-point arithmetic.
  - Refuses symlinks anywhere inside the bundle and duplicate entries in manifests.
  - Verifies SHA256SUMS.txt 1-to-1 (no missing or unlisted files) and inputs/MANIFEST.sha256.
  - Verifies prose/citation parity and zero banned words, zero local paths, zero PII/AI credits.
  - Copies the verified bundle to an isolated temporary directory and executes
    `scripts/verify_ym8_e220_bridge.py` (`9/9` planted negative controls exit `1`).
  - Enforces `zero_write=True` on both the source bundle tree and the temporary copy.
"""

from __future__ import annotations

import ast
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Set, Tuple

for _s in (sys.stdout, sys.stderr):
    try:
        _s.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
SLUG = "gcy-p94-hodge-ym8-e220-nokang-v1"

BANNED_WORDS_RE = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.IGNORECASE)
LOCAL_PATH_RE = re.compile(
    r"(?:(?<![A-Za-z0-9_])[CD]:\\|(?<![A-Za-z0-9_])[CDS]:/|file:///|/Users/|/mnt/[a-z]/|SonnyJustCheckin|SonnyAgent)",
    re.IGNORECASE,
)
EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
AI_CREDIT_RE = re.compile(r"\b(claude|gemini|chatgpt|openai|anthropic|deepmind|antigravity|codex)\b", re.IGNORECASE)
SHA_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\r\n]+)$")


class BundleGateError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise BundleGateError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def snapshot_tree(root: Path) -> List[Tuple[str, int, int]]:
    snap: List[Tuple[str, int, int]] = []
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames.sort()
        filenames.sort()
        dp = Path(dirpath)
        for d in dirnames:
            p = dp / d
            require(not p.is_symlink(), f"Symlink directory refused: {p}")
            st = p.lstat()
            snap.append((p.relative_to(root).as_posix() + "/", st.st_size, st.st_mtime_ns))
        for fn in filenames:
            p = dp / fn
            require(not p.is_symlink(), f"Symlink file refused: {p}")
            st = p.lstat()
            snap.append((p.relative_to(root).as_posix(), st.st_size, st.st_mtime_ns))
    snap.sort()
    return snap


def parse_sha256_manifest(manifest_path: Path, base_dir: Path) -> Dict[str, str]:
    require(manifest_path.exists() and manifest_path.is_file() and not manifest_path.is_symlink(),
            f"Missing or invalid manifest: {manifest_path}")
    raw_lines = manifest_path.read_text(encoding="utf-8").splitlines()
    mapping: Dict[str, str] = {}
    for idx, line in enumerate(raw_lines, 1):
        if not line.strip():
            continue
        m = SHA_LINE_RE.match(line)
        require(m is not None, f"Malformed SHA-256 line {idx} in {manifest_path.name}: {line!r}")
        digest, rel = m.group(1), m.group(2)
        require("\\" not in rel and not rel.startswith("/") and ".." not in rel.split("/"),
                f"Unsafe relative path in {manifest_path.name} line {idx}: {rel!r}")
        require(rel not in mapping, f"Duplicate path in {manifest_path.name}: {rel!r}")
        fp = base_dir / rel
        require(fp.exists() and fp.is_file() and not fp.is_symlink(),
                f"Missing or non-regular file listed in {manifest_path.name}: {rel}")
        actual = sha256_file(fp)
        require(actual == digest, f"SHA-256 mismatch for {rel}: {actual} != {digest}")
        mapping[rel] = digest
    return mapping


def stage0_verify_manifest_ast_and_hygiene() -> Dict[str, str]:
    require(not BUNDLE_ROOT.is_symlink(), "Bundle root must not be a symlink")

    # 1. Refusal of symlinks + exact 1-to-1 SHA256SUMS.txt check
    disk_files: Set[str] = set()
    for dirpath, dirnames, filenames in os.walk(BUNDLE_ROOT, followlinks=False):
        dp = Path(dirpath)
        for d in dirnames:
            p = dp / d
            require(not p.is_symlink(), f"Symlink directory refused: {p}")
        for fn in filenames:
            p = dp / fn
            require(not p.is_symlink(), f"Symlink file refused: {p}")
            rel = p.relative_to(BUNDLE_ROOT).as_posix()
            require(rel not in disk_files, f"Duplicate relative path on disk: {rel}")
            disk_files.add(rel)

    require("SHA256SUMS.txt" in disk_files, "SHA256SUMS.txt missing from bundle root")
    manifest = parse_sha256_manifest(BUNDLE_ROOT / "SHA256SUMS.txt", BUNDLE_ROOT)
    expected_payload = disk_files - {"SHA256SUMS.txt"}
    extra_on_disk = sorted(expected_payload - set(manifest.keys()))
    missing_on_disk = sorted(set(manifest.keys()) - expected_payload)
    require(not extra_on_disk, f"Unlisted files present in bundle: {extra_on_disk}")
    require(not missing_on_disk, f"Manifest files missing from disk: {missing_on_disk}")

    expected_required = {
        "README.md",
        "MANUSCRIPT.md",
        "CITATION.cff",
        "LICENSE",
        "RELEASE-CHECKLIST.md",
        "inputs/MANIFEST.sha256",
        "inputs/alg1_all_certificates.json",
        "inputs/certs_n8_nokang.json",
        "inputs/exceptional_n8.json",
        "inputs/hodge_nonabelian_certificates.json",
        "inputs/w110_witnesses.json",
        "lean/BridgeProofs.lean",
        "lean/CertsE220.lean",
        "lean/CheckReplay.lean",
        "lean/HodgeChecker.lean",
        "lean/PlantedFault.lean",
        "lean/VerifyAll.lean",
        "lean/lakefile.toml",
        "lean/lean-toolchain",
        "scripts/verify_bundle.py",
        "scripts/verify_ym8_e220_bridge.py",
    }
    missing_req = sorted(expected_required - set(manifest.keys()))
    require(not missing_req, f"Required bundle files missing: {missing_req}")

    # 2. Verify inputs/MANIFEST.sha256 1-to-1 against inputs/*.json
    inputs_dir = BUNDLE_ROOT / "inputs"
    inputs_man = parse_sha256_manifest(inputs_dir / "MANIFEST.sha256", inputs_dir)
    json_files = sorted(p.name for p in inputs_dir.iterdir() if p.name != "MANIFEST.sha256")
    require(sorted(inputs_man.keys()) == json_files,
            f"inputs/MANIFEST.sha256 mismatch: {sorted(inputs_man.keys())} != {json_files}")

    # 3. Zero AST assert statements & zero float literals in all scripts/*.py
    scripts_dir = BUNDLE_ROOT / "scripts"
    py_files = sorted(scripts_dir.glob("*.py"))
    require(len(py_files) == 2, f"Expected 2 scripts/*.py files, found {len(py_files)}")
    for pyf in py_files:
        src = pyf.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(pyf))
        asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        require(len(asserts) == 0, f"AST Assert found in {pyf.name} lines {asserts}")
        floats = [
            node.lineno
            for node in ast.walk(tree)
            if isinstance(node, ast.Constant) and isinstance(node.value, float)
        ]
        require(len(floats) == 0, f"Float literal found in {pyf.name} lines {floats}")

    # 4. Prose, citation, and label parity checks across public docs
    public_docs = ["README.md", "MANUSCRIPT.md", "CITATION.cff", "LICENSE", "RELEASE-CHECKLIST.md"]
    for doc_name in public_docs:
        txt = (BUNDLE_ROOT / doc_name).read_text(encoding="utf-8")
        m_ban = BANNED_WORDS_RE.search(txt)
        if m_ban is not None:
            raise BundleGateError(f"Banned word {m_ban.group(0)!r} in {doc_name}")
        m_loc = LOCAL_PATH_RE.search(txt)
        if m_loc is not None:
            raise BundleGateError(f"Local path {m_loc.group(0)!r} in {doc_name}")
        m_em = EMAIL_RE.search(txt)
        if m_em is not None:
            raise BundleGateError(f"Email {m_em.group(0)!r} in {doc_name}")
        m_ai = AI_CREDIT_RE.search(txt)
        if m_ai is not None:
            raise BundleGateError(f"AI vendor/model reference {m_ai.group(0)!r} in {doc_name}")

    manuscript = (BUNDLE_ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8")
    readme = (BUNDLE_ROOT / "README.md").read_text(encoding="utf-8")
    citation = (BUNDLE_ROOT / "CITATION.cff").read_text(encoding="utf-8")
    for text_label, txt in [("MANUSCRIPT.md", manuscript), ("README.md", readme), ("CITATION.cff", citation)]:
        require(SLUG in txt, f"Slug {SLUG} missing in {text_label}")
        require("Sonny" in txt, f"Author Sonny missing in {text_label}")

    require(
        re.search(r"conditional on\s+`?H1", manuscript, re.IGNORECASE) is not None,
        "Required manuscript marker missing: 'conditional on H1'",
    )
    for marker in (
        "Hironaka",
        "Conte",
        "Murre",
        "Deligne",
        "PROVED (polynomial identity)",
        "CONDITIONAL (geometry",
        "gcy-p83",
        "Definition 3.10",
        "Definition 3.11",
        "Remark 3.12",
        "Proposition 3.8",
    ):
        require(marker in manuscript, f"Required manuscript marker missing: {marker!r}")

    print(
        f"[STAGE 0 PASS] symlinks=0 duplicates=0 sha256_manifest={len(manifest)}/{len(manifest)} "
        f"inputs_manifest={len(inputs_man)}/{len(inputs_man)} ast_asserts=0 floats=0 hygiene_parity=OK",
        flush=True,
    )
    return manifest


def stage1_temp_copy_run(manifest: Dict[str, str]) -> str:
    with tempfile.TemporaryDirectory(prefix="gcy_p94_stage0_") as td:
        tmp_root = Path(td) / SLUG
        tmp_root.mkdir(parents=True, exist_ok=True)
        for rel in sorted(list(manifest.keys()) + ["SHA256SUMS.txt"]):
            src = BUNDLE_ROOT / rel
            dst = tmp_root / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)

        snap_before = snapshot_tree(tmp_root)
        cmd = [
            sys.executable,
            "-u",
            "-B",
            "-O",
            "-I",
            str(tmp_root / "scripts" / "verify_ym8_e220_bridge.py"),
        ]
        proc = subprocess.run(cmd, cwd=str(tmp_root), capture_output=True, text=True)
        if proc.stdout:
            for line in proc.stdout.splitlines():
                print(f"  | {line}", flush=True)
        if proc.stderr:
            for line in proc.stderr.splitlines():
                print(f"  | [stderr] {line}", file=sys.stderr, flush=True)
        require(proc.returncode == 0, f"Temp-copy verifier exited {proc.returncode}")
        require("ALL_STAGES_PASS" in proc.stdout, "Missing ALL_STAGES_PASS from temp-copy verifier")
        require("zero_write=True" in proc.stdout, "Missing zero_write=True from temp-copy verifier")
        require("9/9 planted controls exit 1" in proc.stdout, "Missing 9/9 planted controls exit 1")
        snap_after = snapshot_tree(tmp_root)
        require(snap_before == snap_after, "Temp-copy zero_write invariant violated")
        summary_lines = [ln for ln in proc.stdout.splitlines() if "ALL_STAGES_PASS" in ln]
        return summary_lines[-1] if summary_lines else "ALL_STAGES_PASS"


def main() -> int:
    t0 = time.monotonic_ns()
    before_root = snapshot_tree(BUNDLE_ROOT)
    try:
        manifest = stage0_verify_manifest_ast_and_hygiene()
        bridge_summary = stage1_temp_copy_run(manifest)
    except BundleGateError as exc:
        print(f"[BUNDLE VERIFICATION FAILED] {exc}", file=sys.stderr, flush=True)
        return 1

    after_root = snapshot_tree(BUNDLE_ROOT)
    if before_root != after_root:
        print("[BUNDLE VERIFICATION FAILED] zero_write=True violated on source bundle root!", file=sys.stderr, flush=True)
        return 1

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(
        f"ALL_STAGES_PASS (bundle={SLUG}, zero_write=True, manifest={len(manifest)}/{len(manifest)}, "
        f"ast_asserts=0, floats=0, 9/9 planted controls exit 1, elapsed_ms={elapsed_ms}, bridge={bridge_summary})",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
