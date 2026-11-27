#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the Exact Integer-Lattice Distance Ratio
(3D n = 14 and 2D n = 16) verification bundle.

All checks raise explicit `VerificationError` exceptions rather than using `assert`,
so every verification check remains fully active under `python -O -I`.
"""

import argparse
import copy
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


class VerificationError(RuntimeError):
    """Raised whenever any cryptographic, mathematical, Lean, or control check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


EXPECTED_PAYLOAD_FILES = (
    "DISTANCE-RATIO-3D14-2D16.md",
    "README.md",
    "certificates/minmax_dist_exact_certificates.json",
    "lean/CheckReplay.lean",
    "lean/MinMaxDistanceRatioCertified.lean",
    "lean/MinMaxDistanceRatioCertified_planted_fail.lean",
    "scripts/verify_bundle.py",
)

LEAN_TARGETS = (
    "MinMaxDistCertified.ratio_sandwich",
    "MinMaxDistCertified.listAll_sound",
    "MinMaxDistCertified.allPairsCheck_sound",
    "MinMaxDistCertified.pts3d14_len",
    "MinMaxDistCertified.lo3d14_pos",
    "MinMaxDistCertified.pts3d14_distinct",
    "MinMaxDistCertified.pts3d14_bounds",
    "MinMaxDistCertified.pts3d14_lo_attained",
    "MinMaxDistCertified.pts3d14_hi_attained",
    "MinMaxDistCertified.dist_3d_14_certified_ub",
    "MinMaxDistCertified.dist_3d_14_sqrt_ub_sq",
    "MinMaxDistCertified.dist_3d_14_lt_4_165783989",
    "MinMaxDistCertified.dist_3d_14_lt_4_165849767",
    "MinMaxDistCertified.pts2d16_len",
    "MinMaxDistCertified.lo2d16_pos",
    "MinMaxDistCertified.pts2d16_distinct",
    "MinMaxDistCertified.pts2d16_bounds",
    "MinMaxDistCertified.pts2d16_lo_attained",
    "MinMaxDistCertified.pts2d16_hi_attained",
    "MinMaxDistCertified.dist_2d_16_certified_ub",
    "MinMaxDistCertified.dist_2d_16_sqrt_ub_sq",
    "MinMaxDistCertified.dist_2d_16_lt_12_889230",
    "MinMaxDistCertified.dist_2d_16_lt_12_88924",
    "MinMaxDistCertified.dist_2d_16_lt_12_889246743",
    "MinMaxDistCertified.dist_2d_16_lt_12_889266112",
)

PLANTED_LEAN_THEOREMS = (
    "planted_false_3d14_ub_must_fail",
    "planted_false_3d14_sqrt_must_fail",
    "planted_false_2d16_ub_must_fail",
    "planted_false_2d16_sqrt_must_fail",
)


def dist2_int(a, b) -> int:
    return sum((x - y) * (x - y) for x, y in zip(a, b))


def exact_floor_dec18(num: int, den: int) -> str:
    scaled = (num * 10**18) // den
    return f"{scaled // 10**18}.{scaled % 10**18:018d}"


def exact_sqrt_floor_dec18(num: int, den: int) -> str:
    scaled = math.isqrt((num * 10**36) // den)
    require(
        scaled * scaled * den <= num * 10**36 < (scaled + 1) * (scaled + 1) * den,
        "exact_sqrt_floor_dec18 bracket sanity failed",
    )
    return f"{scaled // 10**18}.{scaled % 10**18:018d}"


def verify_no_floats(obj, path: str = "$") -> None:
    if isinstance(obj, float):
        raise VerificationError(f"Floating-point value forbidden in exact JSON at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            verify_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            verify_no_floats(v, f"{path}[{idx}]")


def verify_sha256(root: Path) -> None:
    sums_path = root / "SHA256SUMS.txt"
    require(sums_path.is_file(), "Missing SHA256SUMS.txt")
    listed = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        parts = s.split("  ", 1)
        require(len(parts) == 2, f"Malformed SHA256SUMS.txt line: {line!r}")
        digest, rel = parts
        require(len(digest) == 64 and all(c in "0123456789abcdef" for c in digest.lower()),
                f"Malformed SHA-256 hex digest for {rel}")
        require(rel not in listed, f"Duplicate manifest entry: {rel}")
        listed[rel] = digest.lower()

    expected_set = set(EXPECTED_PAYLOAD_FILES)
    require(
        set(listed.keys()) == expected_set,
        f"Manifest file set mismatch: expected {sorted(expected_set)}, got {sorted(listed.keys())}",
    )

    # Confirm 0 extra / unmanifested files exist inside the bundle directory
    actual_on_disk = set()
    for p in root.rglob("*"):
        if p.is_file():
            rel = p.relative_to(root).as_posix()
            if rel == "SHA256SUMS.txt":
                continue
            actual_on_disk.add(rel)
    require(
        actual_on_disk == expected_set,
        f"Unexpected or missing payload files on disk: extra={sorted(actual_on_disk - expected_set)}, "
        f"missing={sorted(expected_set - actual_on_disk)}",
    )

    for rel in EXPECTED_PAYLOAD_FILES:
        actual = hashlib.sha256((root / rel).read_bytes()).hexdigest().lower()
        require(actual == listed[rel], f"SHA-256 mismatch on {rel}: expected {listed[rel]}, got {actual}")
    print(f"  SHA256_OK ({len(EXPECTED_PAYLOAD_FILES)}/{len(EXPECTED_PAYLOAD_FILES)} exact + 0 extra)")


def verify_entry(entry: dict, label: str, ref_keys: tuple, check_coprime: bool = True) -> dict:
    verify_no_floats(entry, label)
    n = entry["n"]
    d = entry["d"]
    require(isinstance(n, int) and n >= 2 and isinstance(d, int) and d >= 2, f"{label}: invalid n or d")
    raw_pts = entry["points_int"]
    require(isinstance(raw_pts, list) and len(raw_pts) == n, f"{label}: point count mismatch")
    pts = []
    for idx, p in enumerate(raw_pts):
        require(
            isinstance(p, list) and len(p) == d and all(isinstance(c, int) and not isinstance(c, bool) for c in p),
            f"{label}: invalid integer coordinates at point {idx}",
        )
        pts.append(tuple(p))
    require(len(set(pts)) == n, f"{label}: duplicate points detected")

    dmin = None
    dmax = None
    min_pair = None
    max_pair = None
    dists = []
    for i in range(n):
        for j in range(i + 1, n):
            s = dist2_int(pts[i], pts[j])
            require(s > 0, f"{label}: zero squared distance at pair ({i}, {j})")
            dists.append(s)
            if dmin is None or s < dmin:
                dmin = s
                min_pair = [i, j]
            if dmax is None or s > dmax:
                dmax = s
                max_pair = [i, j]

    require(len(dists) == n * (n - 1) // 2 == entry["pairs_checked"], f"{label}: pair count mismatch")
    require(dmin == entry["dmin_sq"], f"{label}: dmin_sq mismatch (computed {dmin}, claimed {entry['dmin_sq']})")
    require(dmax == entry["dmax_sq"], f"{label}: dmax_sq mismatch (computed {dmax}, claimed {entry['dmax_sq']})")
    require(
        dist2_int(pts[entry["min_pair"][0]], pts[entry["min_pair"][1]]) == dmin,
        f"{label}: claimed min_pair {entry['min_pair']} does not attain dmin_sq",
    )
    require(
        dist2_int(pts[entry["max_pair"][0]], pts[entry["max_pair"][1]]) == dmax,
        f"{label}: claimed max_pair {entry['max_pair']} does not attain dmax_sq",
    )
    require(
        entry["exact_ratio_num"] == dmax and entry["exact_ratio_den"] == dmin,
        f"{label}: exact_ratio_num/den mismatch",
    )
    if check_coprime:
        require(math.gcd(dmax, dmin) == 1, f"{label}: expected coprime exact ratio numerator/denominator")

    dec18 = exact_floor_dec18(dmax, dmin)
    sqrt_dec18 = exact_sqrt_floor_dec18(dmax, dmin)
    require(dec18 == entry["exact_ratio_dec18"], f"{label}: exact_ratio_dec18 mismatch ({dec18})")
    require(sqrt_dec18 == entry["exact_sqrt_ratio_dec18"], f"{label}: exact_sqrt_ratio_dec18 mismatch ({sqrt_dec18})")

    ub_num, ub_den = entry["certified_ub_num"], entry["certified_ub_den"]
    require(ub_num > 0 and ub_den > 0, f"{label}: non-positive certified_ub")
    require(dmax * ub_den < ub_num * dmin, f"{label}: squared ratio bound check failed (exact >= certified_ub)")

    sq_num, sq_den = entry["certified_sqrt_ub_num"], entry["certified_sqrt_ub_den"]
    require(sq_num > 0 and sq_den > 0, f"{label}: non-positive certified_sqrt_ub")
    require(
        dmax * (sq_den * sq_den) < (sq_num * sq_num) * dmin,
        f"{label}: square-root ratio bound check failed (exact >= certified_sqrt_ub^2)",
    )

    exact_frac = Fraction(dmax, dmin)
    ub_frac = Fraction(ub_num, ub_den)
    for rk_num, rk_den in ref_keys:
        r_num, r_den = entry[rk_num], entry[rk_den]
        require(r_num > 0 and r_den > 0, f"{label}: non-positive reference {rk_num}/{rk_den}")
        ref_frac = Fraction(r_num, r_den)
        require(exact_frac < ub_frac < ref_frac, f"{label}: failed exact < certified_ub < {rk_num}")

    # Verify exact integer active-set counts at relative tolerance <= 10^-10:
    # (s - dmin) / dmin <= 10^-10  <=>  (s - dmin) * 10^10 <= dmin
    # (dmax - s) / dmax <= 10^-10  <=>  (dmax - s) * 10^10 <= dmax
    act_min = sum(1 for s in dists if (s - dmin) * 10**10 <= dmin)
    act_max = sum(1 for s in dists if (dmax - s) * 10**10 <= dmax)
    require(
        act_min == entry["active_min_count_1e_10"] and act_max == entry["active_max_count_1e_10"],
        f"{label}: active-set count mismatch (computed ({act_min}, {act_max}), "
        f"claimed ({entry['active_min_count_1e_10']}, {entry['active_max_count_1e_10']}))",
    )
    dof = d * n - (d + d * (d - 1) // 2 + 1)
    require(dof == entry["intrinsic_similarity_dof"], f"{label}: intrinsic DOF mismatch")

    print(
        f"  EXACT_INT_OK {label}: n={n} d={d} pairs={len(dists)} "
        f"R={dec18}...<{ub_num}/{ub_den} sqrt(R)={sqrt_dec18}...<{sq_num}/{sq_den} "
        f"active=({act_min},{act_max}) dof={dof}"
    )
    return {"dmin": dmin, "dmax": dmax, "min_pair": min_pair, "max_pair": max_pair}


def verify_json_lean_manuscript_parity(root: Path, certs: dict) -> None:
    lean_text = (root / "lean" / "MinMaxDistanceRatioCertified.lean").read_text(encoding="utf-8")

    m3 = re.search(r"def pts3d14 : List Pt3 := \[(.*?)\]", lean_text, re.S)
    require(m3 is not None, "Could not parse pts3d14 in Lean file")
    pts3_lean = [
        [int(x), int(y), int(z)]
        for x, y, z in re.findall(r"\u27e8\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*\u27e9", m3.group(1))
    ]
    require(pts3_lean == certs["d3_n14"]["points_int"], "Lean pts3d14 coordinates differ from JSON")

    m2 = re.search(r"def pts2d16 : List Pt2 := \[(.*?)\]", lean_text, re.S)
    require(m2 is not None, "Could not parse pts2d16 in Lean file")
    pts2_lean = [
        [int(x), int(y)]
        for x, y in re.findall(r"\u27e8\s*(-?\d+)\s*,\s*(-?\d+)\s*\u27e9", m2.group(1))
    ]
    require(pts2_lean == certs["d2_n16"]["points_int"], "Lean pts2d16 coordinates differ from JSON")

    for name, expected in (
        ("lo3d14", certs["d3_n14"]["dmin_sq"]),
        ("hi3d14", certs["d3_n14"]["dmax_sq"]),
        ("lo2d16", certs["d2_n16"]["dmin_sq"]),
        ("hi2d16", certs["d2_n16"]["dmax_sq"]),
    ):
        mm = re.search(rf"def {name} : Int := (\d+)", lean_text)
        require(mm is not None and int(mm.group(1)) == expected, f"Lean constant {name} mismatch")

    ms_text = (root / "DISTANCE-RATIO-3D14-2D16.md").read_text(encoding="utf-8")
    i32 = ms_text.find("### 3.2")
    i33 = ms_text.find("### 3.3")
    require(i32 != -1 and i33 != -1 and i32 < i33, "Could not locate Section 3.2/3.3 coordinate tables")
    rows3 = [
        [int(x), int(y), int(z)]
        for x, y, z in re.findall(
            r"\|\s*\$\d+\$\s*\|\s*`(-?\d+)`\s*\|\s*`(-?\d+)`\s*\|\s*`(-?\d+)`\s*\|", ms_text[i32:i33]
        )
    ]
    rows2 = [
        [int(x), int(y)]
        for x, y in re.findall(
            r"\|\s*\$\d+\$\s*\|\s*`(-?\d+)`\s*\|\s*`(-?\d+)`\s*\|", ms_text[i33:]
        )
    ]
    require(rows3 == certs["d3_n14"]["points_int"], "Manuscript 3D table differs from JSON")
    require(rows2 == certs["d2_n16"]["points_int"], "Manuscript 2D table differs from JSON")
    print("  JSON_LEAN_MANUSCRIPT_PARITY_OK (pts3d14=14, pts2d16=16, lo/hi exact match)")


def recompute_derived(entry: dict) -> dict:
    """Recompute all bookkeeping fields from mutated coordinates so mathematical gates are hit directly."""
    pts = entry["points_int"]
    n, d = entry["n"], entry["d"]
    dmin, dmax = None, None
    min_pair, max_pair = None, None
    dists = []
    for i in range(n):
        for j in range(i + 1, n):
            s = dist2_int(pts[i], pts[j])
            dists.append(s)
            if dmin is None or s < dmin:
                dmin, min_pair = s, [i, j]
            if dmax is None or s > dmax:
                dmax, max_pair = s, [i, j]
    entry["dmin_sq"] = dmin
    entry["dmax_sq"] = dmax
    entry["min_pair"] = min_pair
    entry["max_pair"] = max_pair
    entry["exact_ratio_num"] = dmax
    entry["exact_ratio_den"] = dmin
    entry["exact_ratio_dec18"] = exact_floor_dec18(dmax, dmin)
    entry["exact_sqrt_ratio_dec18"] = exact_sqrt_floor_dec18(dmax, dmin)
    entry["active_min_count_1e_10"] = sum(1 for s in dists if (s - dmin) * 10**10 <= dmin)
    entry["active_max_count_1e_10"] = sum(1 for s in dists if (dmax - s) * 10**10 <= dmax)
    return entry


def run_python_planted_controls(certs: dict) -> None:
    d3_refs = (
        ("reference_berthold_2025_num", "reference_berthold_2025_den"),
        ("reference_novikov_2025_num", "reference_novikov_2025_den"),
        ("reference_cantrell_2009_num", "reference_cantrell_2009_den"),
    )
    d2_refs = (
        ("reference_together_readme_6dec_num", "reference_together_readme_6dec_den"),
        ("reference_berthold_2026_tab1_num", "reference_berthold_2026_tab1_den"),
        ("reference_berthold_2025_num", "reference_berthold_2025_den"),
        ("reference_novikov_2025_num", "reference_novikov_2025_den"),
        ("reference_cantrell_2009_num", "reference_cantrell_2009_den"),
    )

    controls = []

    # NC1: Perturb 3D point 7 (min-pair endpoint) toward point 10 and recompute all derived fields -> hits UB gate
    e1 = copy.deepcopy(certs["d3_n14"])
    e1["points_int"][7][0] -= 50000
    recompute_derived(e1)
    controls.append(("NC1_3d14_coord_perturb_ub", e1, d3_refs, "squared ratio bound check failed"))

    # NC2: Perturb 2D point 6 (min-pair endpoint) toward point 10 and recompute all derived fields -> hits UB gate
    e2 = copy.deepcopy(certs["d2_n16"])
    e2["points_int"][6][0] -= 50000
    recompute_derived(e2)
    controls.append(("NC2_2d16_coord_perturb_ub", e2, d2_refs, "squared ratio bound check failed"))

    # NC3: Collapse two 3D points -> duplicate point rejection
    e3 = copy.deepcopy(certs["d3_n14"])
    e3["points_int"][13] = list(e3["points_int"][0])
    controls.append(("NC3_3d14_duplicate_point", e3, d3_refs, "duplicate points detected"))

    # NC4: Tamper claimed dmin_sq by +1 without changing coordinates -> recomputed dmin_sq mismatch
    e4 = copy.deepcopy(certs["d2_n16"])
    e4["dmin_sq"] += 1
    controls.append(("NC4_2d16_tampered_dmin_sq", e4, d2_refs, "dmin_sq mismatch"))

    # NC5: Tighten 3D certified squared UB by -1 ULP (4.1657834745) -> squared ratio bound check failed
    e5 = copy.deepcopy(certs["d3_n14"])
    e5["certified_ub_num"] = 41657834745
    controls.append(("NC5_3d14_tight_ub_1ulp", e5, d3_refs, "squared ratio bound check failed"))

    # NC6: Tighten 2D certified sqrt UB by -1 ULP (3.5901573653) -> square-root ratio bound check failed
    e6 = copy.deepcopy(certs["d2_n16"])
    e6["certified_sqrt_ub_num"] = 35901573653
    controls.append(("NC6_2d16_tight_sqrt_ub_1ulp", e6, d2_refs, "square-root ratio bound check failed"))

    passed = 0
    for name, mutated, refs, expected_substr in controls:
        try:
            verify_entry(mutated, name, refs, check_coprime=False)
        except VerificationError as exc:
            require(
                expected_substr in str(exc),
                f"Planted control {name} failed for unexpected reason: {exc!r} (expected {expected_substr!r})",
            )
            passed += 1
        else:
            raise VerificationError(f"Planted control {name} unexpectedly passed!")

    print(f"  PLANTED_PYTHON_FAULTS_REJECTED_OK ({passed}/{len(controls)})")


def find_lean(explicit):
    if explicit:
        return explicit
    pinned = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.34.1"
        / "bin"
        / ("lean.exe" if os.name == "nt" else "lean")
    )
    if pinned.exists():
        return str(pinned)
    on_path = shutil.which("lean")
    return on_path


def verify_lean(root: Path, lean_bin: str) -> None:
    rv = subprocess.run(
        [lean_bin, "--version"], capture_output=True, text=True, encoding="utf-8", errors="replace"
    )
    require(rv.returncode == 0, f"lean --version failed: {rv.stderr}")
    ver_line = rv.stdout.strip().splitlines()[0] if rv.stdout.strip() else ""
    require("4.34.1" in ver_line, f"Expected Lean 4.34.1, got: {ver_line!r}")
    print(f"  LEAN_VERSION_OK ({ver_line})")

    lean_dir = root / "lean"
    with tempfile.TemporaryDirectory() as tmp:
        tp = Path(tmp)
        for fn in (
            "MinMaxDistanceRatioCertified.lean",
            "MinMaxDistanceRatioCertified_planted_fail.lean",
            "CheckReplay.lean",
        ):
            shutil.copyfile(lean_dir / fn, tp / fn)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tp)

        r1 = subprocess.run(
            [
                lean_bin,
                "-R",
                str(tp),
                "-o",
                str(tp / "MinMaxDistanceRatioCertified.olean"),
                str(tp / "MinMaxDistanceRatioCertified.lean"),
            ],
            cwd=str(tp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        require(r1.returncode == 0, f"Lean compile error -- {r1.stdout} {r1.stderr}")
        require(r1.stdout.strip() == "" and r1.stderr.strip() == "", f"Lean warnings -- {r1.stdout} {r1.stderr}")
        print("  LEAN_COMPILE_OK (0 errors, 0 warnings)")

        r2 = subprocess.run(
            [lean_bin, "--run", str(tp / "CheckReplay.lean"), "MinMaxDistanceRatioCertified", *LEAN_TARGETS],
            cwd=str(tp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        require(
            r2.returncode == 0 and "KERNEL_REPLAY_OK" in r2.stdout and "trustLevel=0" in r2.stdout,
            f"CheckReplay failed -- {r2.stdout} {r2.stderr}",
        )
        require("Classical.choice" not in r2.stdout, f"Unexpected Classical.choice in replay output -- {r2.stdout}")
        require("Quot.sound" not in r2.stdout, f"Unexpected Quot.sound in replay output -- {r2.stdout}")
        for t in LEAN_TARGETS:
            require(f"DECL_OK {t} " in r2.stdout, f"Missing target confirmation for {t}")
        replay_summary = r2.stdout.strip().splitlines()[-1]
        print(f"  {replay_summary} (0 Classical.choice, 0 Quot.sound)")

        r3 = subprocess.run(
            [lean_bin, "-R", str(tp), str(tp / "MinMaxDistanceRatioCertified_planted_fail.lean")],
            cwd=str(tp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        require(r3.returncode != 0, "Planted Lean negative control compiled unexpectedly!")
        combined_err = r3.stdout + "\n" + r3.stderr
        # Confirm all 4 planted theorems produced kernel decide refutations
        false_hits = combined_err.count("Tactic `decide` proved that the proposition")
        require(
            false_hits == len(PLANTED_LEAN_THEOREMS) and combined_err.count("is false") >= len(PLANTED_LEAN_THEOREMS),
            f"Expected {len(PLANTED_LEAN_THEOREMS)} decide refutations, saw {false_hits} -- {combined_err}",
        )
        print(f"  PLANTED_LEAN_CONTROLS_REJECTED_OK ({false_hits}/{len(PLANTED_LEAN_THEOREMS)} refuted, exit={r3.returncode})")


def main() -> None:
    ap = argparse.ArgumentParser(description="Verify the 3D n=14 and 2D n=16 distance-ratio certificate bundle.")
    ap.add_argument("--lean", default=None, help="Explicit path to lean 4.34.1 executable")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 compilation and kernel replay")
    args = ap.parse_args()

    root = Path(__file__).resolve().parent.parent
    print(f"Verifying bundle: {root.name}")
    verify_sha256(root)

    certs = json.loads((root / "certificates" / "minmax_dist_exact_certificates.json").read_text(encoding="utf-8"))
    verify_entry(
        certs["d3_n14"],
        "3D n=14",
        (
            ("reference_berthold_2025_num", "reference_berthold_2025_den"),
            ("reference_novikov_2025_num", "reference_novikov_2025_den"),
            ("reference_cantrell_2009_num", "reference_cantrell_2009_den"),
        ),
    )
    verify_entry(
        certs["d2_n16"],
        "2D n=16",
        (
            ("reference_together_readme_6dec_num", "reference_together_readme_6dec_den"),
            ("reference_berthold_2026_tab1_num", "reference_berthold_2026_tab1_den"),
            ("reference_berthold_2025_num", "reference_berthold_2025_den"),
            ("reference_novikov_2025_num", "reference_novikov_2025_den"),
            ("reference_cantrell_2009_num", "reference_cantrell_2009_den"),
        ),
    )
    verify_json_lean_manuscript_parity(root, certs)
    run_python_planted_controls(certs)

    if not args.skip_lean:
        lean_bin = find_lean(args.lean)
        require(lean_bin is not None, "Lean 4.34.1 binary not found (pass --lean /path/to/lean)")
        verify_lean(root, lean_bin)

    print("ALL_BUNDLE_CHECKS_PASSED")


if __name__ == "__main__":
    try:
        main()
    except VerificationError as err:
        print(f"VERIFICATION_FAILED: {err}", file=sys.stderr)
        sys.exit(1)
