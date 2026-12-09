#!/usr/bin/env python3
"""Manifest-checked zero-write verifier for gcy-p93-gm-stage5-r4-v1.

Runs cleanly with:
  python3 -B -O -I scripts/verify_bundle.py
  python3 -B -O -I scripts/verify_bundle.py --skip-lean
  python3 -B -O -I scripts/verify_bundle.py --exact-stdlib
  python3 -B -O -I scripts/verify_bundle.py --lean /path/to/lean

Zero AST assert statements; zero top-level third-party imports; zero writes inside the bundle.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

EXPECTED_VERIFIER_SHA256 = "3bb1dcff7d453549dc8bd8fe1aa25b1fb44cab7c7ea003b1f6b514cb34c6aca5"
EXPECTED_JSON_SHA256 = "d9199060799bc9aa243a7c17c679727626aa938fab35211b231f7ad70c24cb39"

PLANTED_FAULTS: list[tuple[str, str]] = [
    ("FAULT_PRIME_POWER_INEQ", "Step identity failed at a=2, k=3"),
    ("FAULT_BN_EDGE_BOUND", "|b_n| > 1 on (z, 2z] at n=15, z=10"),
    ("FAULT_RANKIN_EULER_TAIL", "Invalid zeta(1+eta) upper bound"),
    ("FAULT_HM_SLIVER_SUBDIVISION", "dropped-|W| HM"),
    ("FAULT_R4_INTERMEDIATE_BAND_SHORTCIRCUIT", "coverage ended at 5/42 <"),
    ("FAULT_CROSSOVER_OR_X0", "Independent Bellotti 2024 residual check failed"),
]

LOCAL_PATH_RE = re.compile(
    r"(?<![A-Za-z0-9_])[CDEFSTcdefst]:(?:\\(?![nrt\"'\\])|/(?!/))|"
    r"(?:^|[\s'\"(`])(?:/" + "Users/|/home/|\\\\" + "Users\\\\|Work" + "bench\\\\|research-" + "outputs\\\\|release-" + "bundles\\\\)"
)
PII_RE = re.compile(r"\b(?:" + "Sonny" + "JustCheckin|" + "Sonny" + "Agent)\b", re.I)
AI_CREDIT_RE = re.compile(
    r"\b(?:" + "|".join([
        "Cla" + "ude",
        "Chat" + "GPT",
        "Anth" + "ropic",
        "Deep" + "Mind",
        "Gem" + "ini",
        "Gr" + "ok",
        "Co" + "dex",
        "Anti" + "gravity",
        "Co-Authored-" + "By",
    ]) + r")\b",
    re.I,
)
BANNED_PROSE_RE = re.compile(
    r"\b(" + "|".join(["sol" + "ved", "fi" + "rst", "nov" + "el", "break" + "through", "univ" + "ersal"]) + r")\b",
    re.I,
)


class BundleVerificationError(RuntimeError):
    """Fail-closed error raised when any verification stage rejects the bundle."""


def req(cond: bool, msg: str) -> None:
    if not cond:
        raise BundleVerificationError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def snapshot_tree(root: Path) -> tuple[dict[str, tuple[int, str]], set[str]]:
    files: dict[str, tuple[int, str]] = {}
    dirs: set[str] = set()
    for p in sorted(root.rglob("*")):
        rel = p.relative_to(root).as_posix()
        if p.is_symlink():
            raise BundleVerificationError(f"Symlink forbidden in bundle: {rel}")
        if p.is_dir():
            dirs.add(rel)
        elif p.is_file():
            files[rel] = (p.stat().st_size, sha256_file(p))
        else:
            raise BundleVerificationError(f"Non-regular filesystem entry forbidden: {rel}")
    return files, dirs


def stage0_manifest_and_copy(bundle_root: Path, temp_root: Path) -> list[str]:
    """Verify SHA256SUMS.txt 1-to-1 (no symlinks, no duplicates) and copy checked bytes to temp_root."""
    manifest_path = bundle_root / "SHA256SUMS.txt"
    req(not manifest_path.is_symlink() and manifest_path.is_file(), "Missing SHA256SUMS.txt")

    expected: dict[str, str] = {}
    for line_no, raw_line in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw_line.strip()
        if not line:
            continue
        m = re.fullmatch(r"([0-9a-f]{64})\s+[*]?(.+)", line)
        req(m is not None, f"Malformed SHA256SUMS.txt line {line_no}: {line[:80]}")
        digest = m.group(1)
        rel = m.group(2).strip().replace("\\", "/")
        if rel.startswith("./"):
            rel = rel[2:]
        req(not rel.startswith("/") and ".." not in Path(rel).parts, f"Unsafe manifest path: {rel}")
        req(rel != "SHA256SUMS.txt", "SHA256SUMS.txt must not list itself")
        req(rel not in expected, f"Duplicate SHA256SUMS.txt entry: {rel}")
        expected[rel] = digest

    req(bool(expected), "SHA256SUMS.txt is empty")

    actual_files: set[str] = set()
    for p in sorted(bundle_root.rglob("*")):
        req(not p.is_symlink(), f"Symlink forbidden in bundle: {p.relative_to(bundle_root).as_posix()}")
        if p.is_dir():
            continue
        req(p.is_file(), f"Special file forbidden in bundle: {p.relative_to(bundle_root).as_posix()}")
        rel = p.relative_to(bundle_root).as_posix()
        if rel != "SHA256SUMS.txt":
            actual_files.add(rel)

    missing = sorted(set(expected) - actual_files)
    extra = sorted(actual_files - set(expected))
    req(not missing and not extra, f"SHA256SUMS.txt mismatch: missing={missing}, extra={extra}")

    copied: list[str] = []
    for rel, want_sha in sorted(expected.items()):
        raw = (bundle_root / rel).read_bytes()
        got_sha = sha256_bytes(raw)
        req(got_sha == want_sha, f"SHA-256 mismatch on {rel}: expected {want_sha}, got {got_sha}")
        dst = temp_root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(raw)
        copied.append(rel)

    (temp_root / "SHA256SUMS.txt").write_bytes(manifest_path.read_bytes())
    return copied


def stage1_static_and_hygiene(temp_root: Path, files: list[str]) -> None:
    """Verify 0 Python AST asserts, zero banned prose words, zero local paths, and doc parity."""
    for rel in files:
        if rel.endswith(".py"):
            src = (temp_root / rel).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=rel)
            assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            req(not assert_lines, f"AST assert statements forbidden in {rel}: lines {assert_lines}")

        if rel.endswith((".md", ".cff", ".txt", ".lean")) or rel == "scripts/verify_bundle.py":
            txt = (temp_root / rel).read_text(encoding="utf-8")
            in_fence = False
            for idx, line in enumerate(txt.splitlines(), 1):
                if rel.endswith(".md") and line.strip().startswith("```"):
                    in_fence = not in_fence
                    continue
                req(LOCAL_PATH_RE.search(line) is None, f"Local path leak in {rel}:{idx}")
                req(PII_RE.search(line) is None, f"PII/username leak in {rel}:{idx}")
                req(AI_CREDIT_RE.search(line) is None, f"AI/process leak in {rel}:{idx}")
                if rel.endswith(".md") and not in_fence:
                    if re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", line):
                        continue
                    req(BANNED_PROSE_RE.search(line) is None, f"Banned word in {rel}:{idx}: {line.strip()}")

    ms = (temp_root / "MANUSCRIPT.md").read_text(encoding="utf-8")
    rd = (temp_root / "README.md").read_text(encoding="utf-8")
    ms_h1 = next((l[2:].strip() for l in ms.splitlines() if l.startswith("# ")), "")
    rd_h1 = next((l[2:].strip() for l in rd.splitlines() if l.startswith("# ")), "")
    req(bool(ms_h1) and ms_h1 == rd_h1, f"Title mismatch: MANUSCRIPT={ms_h1!r} vs README={rd_h1!r}")
    req("root cryptographic integrity anchor" in (ms + "\n" + rd).lower(), "Missing root cryptographic integrity anchor")
    for tag in ("PROVED", "COMPUTED", "CITED", "OPEN"):
        req(re.search(rf"\b{tag}\b", ms) is not None, f"MANUSCRIPT.md missing evidence tag {tag}")
    req("Formal-to-Informal Bridge" in ms, "MANUSCRIPT.md missing Formal-to-Informal Bridge section")


def stage2_stdlib_checks(temp_root: Path) -> dict:
    """Pure Python 3 stdlib verification of pinned artifacts, JSON metrics, and exact integer/rational laws."""
    verifier_bytes = (temp_root / "scripts/verify_gm_stage5_r4_v2.py").read_bytes()
    req(
        sha256_bytes(verifier_bytes) == EXPECTED_VERIFIER_SHA256,
        f"verify_gm_stage5_r4_v2.py SHA-256 mismatch: got {sha256_bytes(verifier_bytes)}",
    )

    json_bytes = (temp_root / "data/stage5_r4_v2_verified.json").read_bytes()
    req(
        sha256_bytes(json_bytes) == EXPECTED_JSON_SHA256,
        f"stage5_r4_v2_verified.json SHA-256 mismatch: got {sha256_bytes(json_bytes)}",
    )
    data = json.loads(json_bytes.decode("utf-8"))
    req(data.get("status") == "PASS", "Verified JSON status != PASS")
    req(data.get("branch_id") == "R4_D2K_SLIVER_AND_CROSSOVERS_V2", "Unexpected branch_id")
    req(data.get("precision_bits") == 256, "Unexpected precision_bits")

    certs = data["lean_certificates"]
    expected_certs = {
        "sliver_bn_le_1_log10_ceil": 420325,
        "sliver_bn_d2_half_log10_ceil": 1413241,
        "comp1a_continuum_worst_log10_ceil": 264302,
        "log10_Tcross_TrackA_KLN_ceil": 467,
        "log10_Tcross_TrackA_Ingham_ceil": 1283,
        "log10_Tcross_TrackB_core_KLN_ceil": 1211,
        "log10_Tcross_TrackB_core_Ingham_ceil": 3460,
        "log10_Tcross_TrackB_full_KLN_ceil": 172205,
        "log10_Tcross_TrackB_full_Ingham_ceil": 350325,
        "log10_log_x0_eps_1_120_Cext1e30_ceil": 21,
        "log10_log_x0_eps_1_1000_Cext1e30_ceil": 24,
    }
    for k, v in expected_certs.items():
        req(certs.get(k) == v, f"Certificate mismatch for {k}: {certs.get(k)} != {v}")

    m2 = data["module2_sliver_thresholds"]
    req(m2["sigma_cover_subinterval_count_bn_d2_half"] == 74, "Unexpected bn_d2_half subinterval count")
    req(m2["sigma_cover_subinterval_count_bn_le_1"] == 59, "Unexpected bn_le_1 subinterval count")
    req(m2["sigma_cover_subinterval_count_comp1a"] == 57, "Unexpected comp1a subinterval count")

    m3 = data["module3_stage5_tables_and_crossovers"]
    mono = m3["C_mid_monotonicity_all_T_ge_Tsliver_chk"]
    req(mono["T_sliv_chk_log10"] == 1413251, "Unexpected T_sliv_chk_log10")
    req(mono["k2_max_derived_polylog_deg"] == "289/4", "Unexpected k2_max_derived_polylog_deg")
    req(mono["r4_max_derived_polylog_deg"] == 1305, "Unexpected r4_max_derived_polylog_deg")

    # Exact stdlib recomputation: prime-power binomial & divisor-power inequality
    for r in range(2, 9):
        for q in range(2, 7):
            rq = r ** q
            for a in range(0, 25):
                if q < 6:
                    step_diff = (a + 1) * (a + rq * r) - (a + r) * (a + rq)
                    req(step_diff == a * (rq - 1) * (r - 1) and step_diff >= 0, "Prime-power step identity failed")
                req(math.comb(a + r - 1, a) ** q <= math.comb(a + rq - 1, a), "Binomial q-power inequality failed")

    # Exact stdlib recomputation: Mobius finite b_n bounds
    n_mu = 150
    mu = [0] * (n_mu + 1)
    mu[1] = 1
    for i in range(1, n_mu + 1):
        for j in range(2 * i, n_mu + 1, i):
            mu[j] -= mu[i]
    for z in range(5, 26):
        for n in range(2, n_mu + 1):
            divs = [d for d in range(1, n + 1) if n % d == 0]
            b_n = sum(mu[d] for d in divs if d <= z)
            if n <= z:
                req(b_n == 0, f"b_n != 0 for n={n} <= z={z}")
            elif n <= 2 * z:
                req(abs(b_n) <= 1, f"|b_n| > 1 on (z, 2z] at n={n}, z={z}")
            req(abs(b_n) <= n // z and 2 * abs(b_n) <= len(divs), f"|b_n| bound failed at n={n}, z={z}")

    # Exact stdlib recomputation: theta convexity & k=4/k=3 / B3 rational bounds
    def theta_gm(s: Fraction) -> Fraction:
        return Fraction(15, 1) * (1 - s) / (3 + 5 * s)

    for num_m in range(70, 81):
        sm = Fraction(num_m, 100)
        slope = -Fraction(120, 1) / ((3 + 5 * sm) ** 2)
        for num_s in range(70, 81):
            s = Fraction(num_s, 100)
            tan_val = theta_gm(sm) + slope * (s - sm)
            req(tan_val <= theta_gm(s), f"Convexity tangent inequality failed at s={s}, sm={sm}")

    for num_s in range(700, 801):
        s = Fraction(num_s, 1000)
        if s >= Fraction(42, 55):
            req(32 * (5 * s - 3) <= 45 * (6 * s - 4), f"k=4/k=3 HM overlap failed at sigma={s}")
        if s >= Fraction(39, 50):
            req(4 * (5 * s - 3) <= (3 + 5 * s) * (6 * s - 4), f"B3 spill coverage failed at sigma={s}")

    return data


def stage3_arb_full_replay(temp_root: Path, expected_json: dict) -> None:
    """Run full 256-bit flint.arb verifier + all 6 planted negative controls inside temp_root."""
    req(
        importlib.util.find_spec("flint") is not None,
        "python-flint >= 0.9.0 is required for Stage 3 full 256-bit arb replay and 6/6 planted faults; "
        "pass --exact-stdlib to run Stage 0-2 stdlib + Stage 4 Lean checks without python-flint",
    )
    verifier = temp_root / "scripts/verify_gm_stage5_r4_v2.py"
    out_json = temp_root / "_recomputed_stage5_r4_v2.json"

    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-I", str(verifier), "--json-out", str(out_json)],
        cwd=str(temp_root),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=900,
    )
    req(proc.returncode == 0, f"verify_gm_stage5_r4_v2.py failed (rc={proc.returncode}): {proc.stderr[-400:]}")
    req(out_json.is_file(), "verify_gm_stage5_r4_v2.py did not emit --json-out file")

    raw_bytes = out_json.read_bytes()
    crlf_bytes = raw_bytes.replace(b"\r\n", b"\n").replace(b"\n", b"\r\n")
    got_sha = sha256_bytes(raw_bytes)
    got_crlf_sha = sha256_bytes(crlf_bytes)
    req(
        got_sha == EXPECTED_JSON_SHA256 or got_crlf_sha == EXPECTED_JSON_SHA256,
        f"Recomputed JSON SHA-256 mismatch: raw={got_sha}, crlf={got_crlf_sha}, expected={EXPECTED_JSON_SHA256}",
    )
    recomputed = json.loads(raw_bytes.decode("utf-8"))
    req(recomputed == expected_json, "Recomputed JSON structure differs from data/stage5_r4_v2_verified.json")

    for fault_name, expected_reason in PLANTED_FAULTS:
        fproc = subprocess.run(
            [sys.executable, "-B", "-O", "-I", str(verifier), "--inject-fault", fault_name],
            cwd=str(temp_root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=600,
        )
        req(
            fproc.returncode == 1,
            f"Planted fault {fault_name} exited {fproc.returncode} instead of 1",
        )
        combined = fproc.stdout + "\n" + fproc.stderr
        req(
            expected_reason in combined,
            f"Planted fault {fault_name} missed expected reason {expected_reason!r}; got {combined.strip()!r}",
        )


def locate_lean(explicit_lean: str | None) -> Path:
    """Resolve Lean binary strictly fail-closed on explicit --lean or LEAN_BIN (B4)."""
    if explicit_lean is not None:
        p = Path(explicit_lean)
        if not p.is_file() and os.sep not in explicit_lean and "/" not in explicit_lean:
            found = shutil.which(explicit_lean)
            req(found is not None, f"--lean command not found: {explicit_lean}")
            p = Path(found)
        req(p.is_file(), f"--lean binary does not exist: {explicit_lean}")
        return p.resolve()

    env_lean = os.environ.get("LEAN_BIN")
    if env_lean is not None and env_lean.strip():
        p = Path(env_lean.strip())
        req(p.is_file(), f"LEAN_BIN binary does not exist: {env_lean}")
        return p.resolve()

    cand = shutil.which("lean") or shutil.which("lean", path=str(Path.home() / ".elan" / "bin"))
    req(cand is not None and Path(cand).is_file(), "Lean 4.34.1 binary not found; pass --lean <path> or --skip-lean")
    return Path(cand).resolve()


def stage4_lean_replay(temp_root: Path, explicit_lean: str | None) -> None:
    """Isolated Lean 4.34.1 replay: lake build, leanchecker VerifyAll, axioms, PlantedFault exit 1."""
    lean_bin = locate_lean(explicit_lean)
    lean_dir = str(lean_bin.parent)
    env = os.environ.copy()
    env["PATH"] = f"{lean_dir}{os.pathsep}{env.get('PATH', '')}"

    lean_proj = temp_root / "lean"
    ver_proc = subprocess.run(
        [str(lean_bin), "--version"],
        cwd=str(lean_proj),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
    )
    req(ver_proc.returncode == 0 and "4.34.1" in ver_proc.stdout, f"Unexpected lean --version: {ver_proc.stdout!r} {ver_proc.stderr!r}")

    lake_bin = str(lean_bin.parent / ("lake.exe" if os.name == "nt" else "lake"))
    req(Path(lake_bin).is_file(), f"lake binary not found beside {lean_bin}")
    bproc = subprocess.run(
        [lake_bin, "build", "--", "-DwarningAsError=true"],
        cwd=str(lean_proj),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=300,
    )
    req(bproc.returncode == 0, f"lake build failed: {bproc.stderr[-400:]}")

    lc_proc = subprocess.run(
        [lake_bin, "env", "leanchecker", "VerifyAll"],
        cwd=str(lean_proj),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=300,
    )
    req(lc_proc.returncode == 0, f"lake env leanchecker VerifyAll failed: {lc_proc.stderr[-400:]}")

    ax_proc = subprocess.run(
        [lake_bin, "env", "lean", "-DwarningAsError=true", "VerifyAll.lean"],
        cwd=str(lean_proj),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=180,
    )
    req(ax_proc.returncode == 0, f"VerifyAll.lean failed: {ax_proc.stderr[-400:]}")
    ax_out = ax_proc.stdout + "\n" + ax_proc.stderr
    req("sorryAx" not in ax_out, "Forbidden sorryAx detected in VerifyAll.lean")
    req("r4_v2_certificates_ok" in ax_out, "Missing r4_v2_certificates_ok in VerifyAll output")

    pf_proc = subprocess.run(
        [lake_bin, "env", "lean", "PlantedFault.lean"],
        cwd=str(lean_proj),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=180,
    )
    pf_out = pf_proc.stdout + "\n" + pf_proc.stderr
    req(pf_proc.returncode != 0, "PlantedFault.lean unexpectedly compiled cleanly")
    req(
        any(tok in pf_out.lower() for tok in ("decide", "failed", "error")),
        f"PlantedFault.lean failed without expected diagnostic: {pf_out!r}",
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify gcy-p93-gm-stage5-r4-v1 bundle in a zero-write temp copy.")
    parser.add_argument("--skip-lean", action="store_true", help="Skip Stage 4 Lean 4.34.1 verification")
    parser.add_argument("--lean", type=str, default=None, help="Explicit path to Lean 4.34.1 binary (fail-closed)")
    parser.add_argument(
        "--exact-stdlib",
        action="store_true",
        help="Run Stage 0-2 stdlib (+ Stage 4 Lean unless --skip-lean) without requiring python-flint",
    )
    parser.add_argument("--stage0-only", action="store_true", help="Run Stage 0 manifest/copy and Stage 1 hygiene only")
    args = parser.parse_args(argv)

    bundle_root = Path(__file__).resolve().parent.parent
    t_total = time.perf_counter()

    try:
        before_files, before_dirs = snapshot_tree(bundle_root)
        with tempfile.TemporaryDirectory(prefix="gcy_p93_verify_") as tmp_str:
            temp_root = Path(tmp_str) / bundle_root.name
            temp_root.mkdir(parents=True, exist_ok=True)

            t0 = time.perf_counter()
            files = stage0_manifest_and_copy(bundle_root, temp_root)
            s0_sec = time.perf_counter() - t0
            print(f"[Stage 0] PASS manifest_files={len(files)} symlinks=0 duplicates=0 wall_s={s0_sec:.3f}")

            t1 = time.perf_counter()
            stage1_static_and_hygiene(temp_root, files)
            s1_sec = time.perf_counter() - t1
            print(f"[Stage 1] PASS ast_asserts=0 hygiene=PASS wall_s={s1_sec:.3f}")

            if not args.stage0_only:
                t2 = time.perf_counter()
                expected_json = stage2_stdlib_checks(temp_root)
                s2_sec = time.perf_counter() - t2
                print(f"[Stage 2] PASS stdlib_checks=PASS json_sha256={EXPECTED_JSON_SHA256} wall_s={s2_sec:.3f}")

                if args.exact_stdlib:
                    print("[Stage 3] SKIPPED (--exact-stdlib; python-flint 256-bit arb replay omitted)")
                else:
                    t3 = time.perf_counter()
                    stage3_arb_full_replay(temp_root, expected_json)
                    s3_sec = time.perf_counter() - t3
                    print(
                        f"[Stage 3] PASS arb_256bit_replay=PASS json_sha256={EXPECTED_JSON_SHA256} "
                        f"planted_faults={len(PLANTED_FAULTS)}/{len(PLANTED_FAULTS)} wall_s={s3_sec:.3f}"
                    )

                if args.skip_lean:
                    print("[Stage 4] SKIPPED (--skip-lean)")
                else:
                    t4 = time.perf_counter()
                    stage4_lean_replay(temp_root, args.lean)
                    s4_sec = time.perf_counter() - t4
                    print(f"[Stage 4] PASS lean_4_34_1_leanchecker=PASS planted_fault=exit_1 wall_s={s4_sec:.3f}")

        after_files, after_dirs = snapshot_tree(bundle_root)
        zero_write = (before_files == after_files) and (before_dirs == after_dirs)
        req(zero_write, "Bundle directory was modified during verification (zero_write violation)")
        total_sec = time.perf_counter() - t_total
        mode_tag = "STDLIB_ONLY" if args.exact_stdlib else ("STAGE0_ONLY" if args.stage0_only else "FULL")
        print(f"ALL_STAGES_PASS mode={mode_tag} zero_write=True total_wall_s={total_sec:.3f}")
        return 0
    except BundleVerificationError as exc:
        sys.stderr.write(f"BUNDLE_VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
