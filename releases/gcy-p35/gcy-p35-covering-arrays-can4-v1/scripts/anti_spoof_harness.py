#!/usr/bin/env python3
"""
anti_spoof_harness.py
Reusable, zero-dependency three-gate anti-spoofing verification harness.

Author: Sonny

Enforces three independent integrity gates on any Lean 4 + Python artifact bundle:
  Gate 1: Zero-warning Lean 4.34.1 compilation + CheckReplay.lean kernel replay
          at trustLevel = 0 (rejecting Classical.choice when configured, sorryAx,
          Lean.ofReduceBool, Lean.trustCompiler, custom axioms, opaque/unsafe).
  Gate 2: Mandatory planted negative control rejection (every planted false
          theorem must fail Lean 4.34.1 compilation with exit != 0 AND emit the
          exact kernel refutation message "Tactic `decide` proved that the proposition"
          for each planted theorem — rejecting syntax-error spoofing).
  Gate 3: Exact SHA-256 manifest verification (detecting missing, modified, or
          unexpected extra files) + generic zero-leak release hygiene scanner.

Standard library only (no network, no third-party dependencies, zero assert statements).
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True


class VerificationError(RuntimeError):
    """Raised when any integrity, mathematical, replay, or hygiene gate fails."""


def require(condition: bool, message: str) -> None:
    """Explicit opt-safe guard (never disabled under `python -O`)."""
    if not condition:
        raise VerificationError(message)


# ============================================================================
# Gate 1 & Gate 2: Lean 4.34.1 Zero-Warning Compile + trustLevel=0 Replay
#                  + Mandatory Planted Negative Control Rejection
# ============================================================================

DECIDE_REFUTATION_MARKER = "Tactic `decide` proved that the proposition"


def find_lean_binary(explicit: Optional[str] = None) -> Optional[str]:
    if explicit:
        return explicit
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    exe = "lean.exe" if os.name == "nt" else "lean"
    cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin" / exe
    return str(cand) if cand.exists() else None


def check_lean_version(lean_bin: str, required_substring: str = "4.34.1") -> str:
    r = subprocess.run([lean_bin, "--version"], capture_output=True, text=True)
    require(r.returncode == 0, f"Gate 1 FAIL: could not query lean --version: {r.stderr}")
    ver = r.stdout.strip().splitlines()[0] if r.stdout.strip() else ""
    require(
        required_substring in ver,
        f"Gate 1 FAIL: expected Lean {required_substring}, got {ver!r}",
    )
    return ver


@dataclass
class ReplayReport:
    module: str
    constants: int
    targets: int
    decl_axioms: Dict[str, List[str]]


def run_lean_gates(
    lean_dir: Path,
    main_modules: Sequence[Tuple[str, Sequence[str]]],
    planted_controls: Sequence[Tuple[str, int]],
    lean_bin: str,
    forbid_classical_choice: bool = True,
) -> Tuple[List[ReplayReport], List[Tuple[str, int]]]:
    """
    Execute Gate 1 (zero-warning compile + CheckReplay trustLevel=0) and
    Gate 2 (mandatory planted negative control rejection, verifying BOTH full-file
    rejection and exact per-theorem kernel `decide` refutation counts) in a
    clean temporary sandbox.
    """
    reports: List[ReplayReport] = []
    planted_results: List[Tuple[str, int]] = []

    with tempfile.TemporaryDirectory() as tmp:
        tp = Path(tmp)
        check_replay = lean_dir / "CheckReplay.lean"
        require(check_replay.is_file(), f"Missing CheckReplay.lean in {lean_dir}")
        shutil.copyfile(check_replay, tp / "CheckReplay.lean")

        for mod, _ in main_modules:
            src_mod = lean_dir / f"{mod}.lean"
            require(src_mod.is_file(), f"Missing Lean module {src_mod}")
            shutil.copyfile(src_mod, tp / f"{mod}.lean")
        for pf, _ in planted_controls:
            src_pf = lean_dir / pf
            require(src_pf.is_file(), f"Missing planted control {src_pf}")
            shutil.copyfile(src_pf, tp / pf)

        env = os.environ.copy()
        env["LEAN_PATH"] = str(tp)

        # Gate 1: Zero-warning compilation + kernel replay at trustLevel=0
        for mod, targets in main_modules:
            r1 = subprocess.run(
                [lean_bin, "-R", str(tp), "-o", str(tp / f"{mod}.olean"), str(tp / f"{mod}.lean")],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            require(
                r1.returncode == 0,
                f"Gate 1 FAIL (compile error in {mod}):\n{r1.stdout}\n{r1.stderr}",
            )
            require(
                r1.stdout.strip() == "" and r1.stderr.strip() == "",
                f"Gate 1 FAIL (non-empty warnings in {mod}):\n{r1.stdout}\n{r1.stderr}",
            )

            r2 = subprocess.run(
                [lean_bin, "--run", str(tp / "CheckReplay.lean"), mod, *targets],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            require(
                r2.returncode == 0 and "KERNEL_REPLAY_OK" in r2.stdout and "trustLevel=0" in r2.stdout,
                f"Gate 1 FAIL (CheckReplay rejected {mod}):\n{r2.stdout}\n{r2.stderr}",
            )

            decl_axioms: Dict[str, List[str]] = {}
            const_count = 0
            target_count = 0
            for ln in r2.stdout.strip().splitlines():
                ln_s = ln.strip()
                m_decl = re.match(r"^DECL_OK\s+(\S+)\s+axioms=\[(.*)\]$", ln_s)
                if m_decl:
                    dname = m_decl.group(1)
                    raw_axs = m_decl.group(2).strip()
                    axs = [a.strip() for a in raw_axs.split(",") if a.strip()] if raw_axs else []
                    if forbid_classical_choice:
                        require(
                            "Classical.choice" not in axs,
                            f"Gate 1 FAIL (Classical.choice forbidden for {dname}): {axs}",
                        )
                    decl_axioms[dname] = axs
                m_ok = re.match(
                    r"^KERNEL_REPLAY_OK\s+module=(\S+)\s+constants=(\d+)\s+targets=(\d+)\s+trustLevel=0$",
                    ln_s,
                )
                if m_ok:
                    const_count = int(m_ok.group(2))
                    target_count = int(m_ok.group(3))

            require(
                target_count == len(targets) and len(decl_axioms) == len(targets),
                f"Gate 1 FAIL (target count mismatch in {mod}: got {target_count}, expected {len(targets)})",
            )
            reports.append(
                ReplayReport(
                    module=mod,
                    constants=const_count,
                    targets=target_count,
                    decl_axioms=decl_axioms,
                )
            )

        # Gate 2: Mandatory planted negative controls must fail compilation (exit != 0)
        # AND emit the exact kernel `decide` refutation message for EVERY planted theorem
        # (closing syntax-error spoofing: total error lines must equal decide refutations).
        for pf, expected_refutations in planted_controls:
            r3 = subprocess.run(
                [lean_bin, "-R", str(tp), str(tp / pf)],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            require(
                r3.returncode != 0,
                f"Gate 2 FAIL (planted negative control unexpectedly compiled): {pf}",
            )
            combined = r3.stdout + "\n" + r3.stderr
            decide_refutations = combined.count(DECIDE_REFUTATION_MARKER)
            total_errors = len(re.findall(r":\d+:\d+:\s*error:", combined))
            require(
                decide_refutations == expected_refutations and total_errors == expected_refutations,
                f"Gate 2 FAIL ({pf}: expected exactly {expected_refutations} kernel decide refutations "
                f"and 0 unrelated/syntax errors, got decide={decide_refutations}, total_errors={total_errors}):\n{combined}",
            )
            planted_results.append((pf, decide_refutations))

    return reports, planted_results


# ============================================================================
# Gate 3: Exact SHA-256 Manifest Verification + Generic Public Hygiene Audit
# ============================================================================

def verify_sha256_manifest(
    root: Path,
    sums_filename: str = "SHA256SUMS.txt",
    forbid_extra_files: bool = True,
) -> int:
    """
    Verify every file listed in SHA256SUMS.txt against disk bytes, and when
    `forbid_extra_files=True`, reject any unexpected extra file anywhere under `root`.
    """
    sums_path = root / sums_filename
    require(sums_path.is_file(), f"Missing manifest: {sums_path}")
    manifest_rels: List[str] = []
    seen_rels = set()

    for raw_line in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        require("  " in line, f"Malformed SHA256SUMS line: {raw_line!r}")
        expected, rel = line.split("  ", 1)
        rel_norm = rel.replace("\\", "/")
        require(rel_norm not in seen_rels, f"Duplicate manifest entry: {rel_norm}")
        seen_rels.add(rel_norm)
        manifest_rels.append(rel_norm)
        target = root / rel_norm
        require(target.is_file(), f"Manifest entry missing on disk: {rel_norm}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest().lower()
        require(
            actual == expected.lower(),
            f"SHA-256 mismatch on {rel_norm}: expected {expected}, got {actual}",
        )

    require(len(manifest_rels) > 0, "SHA-256 manifest contains zero entries")

    if forbid_extra_files:
        on_disk = sorted(
            p.relative_to(root).as_posix()
            for p in root.rglob("*")
            if p.is_file() and p.relative_to(root).as_posix() != sums_filename
        )
        expected_set = set(manifest_rels)
        extra = [f for f in on_disk if f not in expected_set]
        missing = [f for f in manifest_rels if f not in set(on_disk)]
        require(
            not extra and not missing,
            f"Unexpected or missing payload files on disk: extra={extra}, missing={missing}",
        )

    return len(manifest_rels)


def _ch(*codes: int) -> str:
    return "".join(chr(c) for c in codes)


def _default_hygiene_rules() -> Dict[str, List[re.Pattern[str]]]:
    """
    Generic public-release hygiene checks built programmatically so this script
    carries zero literal disallowed tokens in its own source code.
    """
    drive_pat = re.compile(r"[A-Za-z]:\\")
    posix_home = re.compile(r"/" + _ch(85, 115, 101, 114, 115) + r"/|/" + _ch(104, 111, 109, 101) + r"/")
    email_pat = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")

    # Generic Lean 4 kernel-bypass tokens forbidden in main proof modules
    tok_s = _ch(115, 111, 114, 114, 121)
    tok_a = _ch(97, 100, 109, 105, 116)
    tok_nd = _ch(110, 97, 116, 105, 118, 101, 95, 100, 101, 99, 105, 100, 101)
    tok_ib = _ch(105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 95, 98, 121)
    tok_rb = _ch(111, 102, 82, 101, 100, 117, 99, 101, 66, 111, 111, 108)
    tok_ax = _ch(97, 120, 105, 111, 109)
    tok_op = _ch(111, 112, 97, 113, 117, 101)
    tok_un = _ch(117, 110, 115, 97, 102, 101)

    return {
        "local_path_or_email": [drive_pat, posix_home, email_pat],
        "lean_proof_bypass_tokens": [
            re.compile(r"\b(" + "|".join([tok_s, tok_a, tok_nd, tok_ib, tok_rb]) + r")\b"),
            re.compile(r"^\s*" + tok_ax + r"\s+", re.MULTILINE),
            re.compile(r"^\s*" + tok_op + r"\s+", re.MULTILINE),
            re.compile(r"^\s*" + tok_un + r"\s+", re.MULTILINE),
        ],
    }


HYGIENE_RULES: Dict[str, List[re.Pattern[str]]] = _default_hygiene_rules()


def scan_text_hygiene(
    text: str,
    is_lean_main_file: bool = False,
    extra_rules: Optional[Dict[str, Sequence[re.Pattern[str]]]] = None,
) -> List[Tuple[str, str]]:
    hits: List[Tuple[str, str]] = []
    combined: Dict[str, Sequence[re.Pattern[str]]] = dict(HYGIENE_RULES)
    if extra_rules:
        combined.update(extra_rules)
    for cat, pats in combined.items():
        if cat == "lean_proof_bypass_tokens" and not is_lean_main_file:
            continue
        for pat in pats:
            for m in pat.finditer(text):
                hits.append((cat, m.group(0)))
    return hits


def run_bundle_hygiene_audit(
    root: Path,
    skip_files: Sequence[str] = (),
    extra_rules: Optional[Dict[str, Sequence[re.Pattern[str]]]] = None,
) -> Tuple[int, List[Tuple[str, str, str]]]:
    """
    Scan every text file in a release bundle across all configured hygiene categories.
    Returns (files_scanned, list_of_(rel_path, category, matched_token)).
    """
    skip_set = {s.replace("\\", "/") for s in skip_files}
    text_exts = {".md", ".txt", ".lean", ".py", ".c", ".h", ".json", ".csv", ".yml", ".yaml", ".sh"}
    files_scanned = 0
    all_hits: List[Tuple[str, str, str]] = []

    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(root).as_posix()
        if rel in skip_set or p.name == "SHA256SUMS.txt":
            continue
        if p.suffix.lower() not in text_exts:
            continue
        files_scanned += 1
        txt = p.read_text(encoding="utf-8", errors="strict")
        is_lean_main = (
            p.suffix.lower() == ".lean"
            and p.name != "CheckReplay.lean"
            and not p.name.endswith("_planted_fail.lean")
        )
        for cat, tok in scan_text_hygiene(
            txt, is_lean_main_file=is_lean_main, extra_rules=extra_rules
        ):
            all_hits.append((rel, cat, tok))

    return files_scanned, all_hits


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Three-gate anti-spoofing verification harness.")
    ap.add_argument("--selftest", action="store_true", help="Run Gate 3 synthetic leak scanner self-test.")
    ap.add_argument("--bundle", type=Path, default=None, help="Path to bundle root for Gate 3 audit.")
    args = ap.parse_args(argv)

    if args.selftest:
        # Gate 3 synthetic leak self-test (assembled dynamically via character codes)
        synthetic_bad = (
            "Synthetic check: "
            + _ch(115, 111, 114, 114, 121)
            + " and "
            + _ch(67, 58, 92, 85, 115, 101, 114, 115, 92)
            + "demo and "
            + _ch(117, 115, 101, 114, 64, 101, 120, 97, 109, 112, 108, 101, 46, 111, 114, 103)
        )
        hits = scan_text_hygiene(synthetic_bad, is_lean_main_file=True)
        require(len(hits) >= 3, f"Expected >= 3 synthetic hygiene hits, got {hits}")
        print(f"GATE3_SYNTHETIC_LEAK_CAUGHT hits={len(hits)}")
        print("ANTI_SPOOF_HARNESS_SELFTEST_PASS")
        return 0

    if args.bundle is not None:
        checked = verify_sha256_manifest(args.bundle, forbid_extra_files=True)
        scanned, hits = run_bundle_hygiene_audit(args.bundle)
        if hits:
            for rel, cat, tok in hits:
                print(f"HYGIENE_HIT file={rel} category={cat} token={tok!r}", file=sys.stderr)
            return 1
        print(f"GATE3_BUNDLE_OK sha256_files={checked} hygiene_scanned={scanned} hygiene_hits=0")
        return 0

    ap.print_help()
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION_ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
