#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the Go Check Yourself release bundle
`gcy-p17-heilbronn-convex-13-14-v1`:
  Certified Exact Integer-Lattice Lower Bounds and Machine-Checked Lean 4 Proofs
  for Heilbronn's Problem in Convex Regions at n = 13 and n = 14.

Checks enforced (all via explicit VerificationError raises, safe under python -O):
  1. SHA256SUMS.txt cryptographic integrity over the exact 8-file sealed payload set
     (rejecting any missing, modified, duplicate, or unmanifested extra file).
  2. Independent exact arbitrary-precision integer and Fraction verification (ZERO floats)
     of both integer-lattice witnesses in certificates/heilbronn_13_14_exact_certificates.json:
     - strict integer types and exact dimensions
     - pairwise distinctness
     - strict CCW hull convexity (all h vertices)
     - positive fan triangulation and exact fan == shoelace == hull_area_x2 identity
     - closed half-plane containment of all n points inside conv(H) and strict interior containment
     - all C(n, 3) triangle areas positive, exact minimum and attaining triple matched,
       exact reduced Fraction and downward-truncated 20-digit decimal matched,
       and all certified rational lower bounds verified
  3. Direct bit-for-bit cross-consistency check between JSON witnesses and the literal
     definitions embedded in lean/HeilbronnConvex1314Certified.lean.
  4. Real Python planted negative controls (8/8): mutates genuine witnesses (including
     recomputed-derived-field controls that pass every bookkeeping equality and hit
     the mathematical bound gates directly) and confirms the real verifier rejects
     every fault for the expected reason.
  5. Pinned Lean 4.34.1 version check, standalone zero-Mathlib compilation (0 errors,
     0 warnings), Kernel.Environment.replay at trustLevel = 0 across all 27 target
     declarations with 0 Classical.choice, and rejection of both paired
     *_planted_fail_*.lean negative controls (exit != 0, decide refutation).
"""

import argparse
import copy
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

PINNED_LEAN_VERSION = "4.34.1"

EXPECTED_PAYLOAD_FILES = {
    "MANUSCRIPT.md",
    "README.md",
    "certificates/heilbronn_13_14_exact_certificates.json",
    "lean/CheckReplay.lean",
    "lean/HeilbronnConvex1314Certified.lean",
    "lean/HeilbronnConvex1314Certified_planted_fail_n13.lean",
    "lean/HeilbronnConvex1314Certified_planted_fail_n14.lean",
    "scripts/verify_bundle.py",
}

LEAN_TARGETS = [
    "HeilbronnConvex1314.convex_comb_in_halfplane",
    "HeilbronnConvex1314.fanArea2_eq_shoelace2",
    "HeilbronnConvex1314.isStrictConvexEdges_sound",
    "HeilbronnConvex1314.isPositiveFan_sound",
    "HeilbronnConvex1314.pts13_len",
    "HeilbronnConvex1314.hull13_len",
    "HeilbronnConvex1314.hull13_subset_pts13",
    "HeilbronnConvex1314.pts13_distinct",
    "HeilbronnConvex1314.hull13_area_exact",
    "HeilbronnConvex1314.hull13_strict_convex",
    "HeilbronnConvex1314.hull13_positive_fan",
    "HeilbronnConvex1314.pts13_in_hull13",
    "HeilbronnConvex1314.heilbronn_convex_13_exact_min",
    "HeilbronnConvex1314.heilbronn_convex_13_certified_lb",
    "HeilbronnConvex1314.heilbronn_convex_13_gt_0_030936889034895654",
    "HeilbronnConvex1314.pts14_len",
    "HeilbronnConvex1314.hull14_len",
    "HeilbronnConvex1314.hull14_subset_pts14",
    "HeilbronnConvex1314.pts14_distinct",
    "HeilbronnConvex1314.hull14_area_exact",
    "HeilbronnConvex1314.hull14_strict_convex",
    "HeilbronnConvex1314.hull14_positive_fan",
    "HeilbronnConvex1314.pts14_in_hull14",
    "HeilbronnConvex1314.heilbronn_convex_14_exact_min",
    "HeilbronnConvex1314.heilbronn_convex_14_certified_lb",
    "HeilbronnConvex1314.heilbronn_convex_14_gt_0_0278355715",
    "HeilbronnConvex1314.heilbronn_convex_14_gt_0_0278355805",
]

PLANTED_LEAN_FILES = [
    "HeilbronnConvex1314Certified_planted_fail_n13.lean",
    "HeilbronnConvex1314Certified_planted_fail_n14.lean",
]


class VerificationError(RuntimeError):
    """Explicit verification failure (never stripped under python -O)."""


def require(condition: bool, message: str):
    if not condition:
        raise VerificationError(message)


def is_exact_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def cross(a, b, c) -> int:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def fmt_trunc(num: int, den: int, digits: int = 20) -> str:
    scaled = (num * (10 ** digits)) // den
    whole, frac = divmod(scaled, 10 ** digits)
    return f"{whole}.{frac:0{digits}d}"


def verify_witness(entry: dict, label: str, quiet: bool = False):
    n = entry["n"]
    h = entry["hull_size"]
    interior_count = entry["interior_count"]
    raw_pts = entry["points_int"]
    require(is_exact_int(n) and n >= 3, f"{label}: invalid n")
    require(is_exact_int(h) and 3 <= h <= n, f"{label}: invalid hull_size")
    require(is_exact_int(interior_count) and interior_count == n - h, f"{label}: invalid interior_count")
    require(isinstance(raw_pts, list) and len(raw_pts) == n, f"{label}: length mismatch")

    pts = []
    for idx, p in enumerate(raw_pts):
        require(isinstance(p, list) and len(p) == 2, f"{label}: malformed point {idx}")
        require(is_exact_int(p[0]) and is_exact_int(p[1]), f"{label}: non-integer coordinate at point {idx}")
        pts.append((p[0], p[1]))

    require(len(set(pts)) == n, f"{label}: duplicate points")

    H = pts[:h]
    for r in range(h):
        c = cross(H[r], H[(r + 1) % h], H[(r + 2) % h])
        require(c > 0, f"{label}: non-convex at hull vertex {r}")

    fan = 0
    for r in range(1, h - 1):
        c = cross(H[0], H[r], H[r + 1])
        require(c > 0, f"{label}: non-positive fan triangle {r}")
        fan += c

    shoelace = sum(H[r][0] * H[(r + 1) % h][1] - H[r][1] * H[(r + 1) % h][0] for r in range(h))
    require(is_exact_int(entry["hull_area_x2"]), f"{label}: non-integer hull_area_x2")
    require(shoelace == fan == entry["hull_area_x2"] and shoelace > 0, f"{label}: hull area mismatch")

    for r in range(h):
        a, b = H[r], H[(r + 1) % h]
        for i, p in enumerate(pts):
            val = cross(a, b, p)
            require(val >= 0, f"{label}: point {i} outside hull edge {r}")
            if i >= h:
                require(val > 0, f"{label}: interior point {i} lies on hull boundary edge {r}")

    min_t2 = None
    min_ijk = None
    cnt = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                cnt += 1
                t2 = abs(cross(pts[i], pts[j], pts[k]))
                require(t2 > 0, f"{label}: collinear triple ({i},{j},{k})")
                if min_t2 is None or t2 < min_t2:
                    min_t2 = t2
                    min_ijk = [i, j, k]

    expected_triples = n * (n - 1) * (n - 2) // 6
    require(cnt == expected_triples == entry["triples_checked"], f"{label}: triple count mismatch")
    require(is_exact_int(entry["min_tri_area_x2"]) and min_t2 == entry["min_tri_area_x2"], f"{label}: min triangle area mismatch")
    require(min_ijk == entry["min_triple"], f"{label}: min triple mismatch")
    ti, tj, tk = entry["min_triple"]
    require(abs(cross(pts[ti], pts[tj], pts[tk])) == min_t2, f"{label}: min triple attainment mismatch")

    exact = Fraction(min_t2, shoelace)
    require(
        is_exact_int(entry["exact_ratio_num"]) and is_exact_int(entry["exact_ratio_den"])
        and exact.numerator == entry["exact_ratio_num"] and exact.denominator == entry["exact_ratio_den"],
        f"{label}: reduced exact fraction mismatch",
    )
    trunc20 = fmt_trunc(min_t2, shoelace, 20)
    require(trunc20 == entry["exact_ratio_dec20_trunc"], f"{label}: 20-digit truncated decimal mismatch")
    require(Fraction(int(trunc20.replace(".", "")), 10 ** 20) < exact, f"{label}: outward downward truncation check failed")

    cert_lb = Fraction(entry["certified_lb_num"], entry["certified_lb_den"])
    prior_2025 = Fraction(entry["prior_2025_num"], entry["prior_2025_den"])
    require(exact > cert_lb, f"{label}: certified lower bound failed")
    require(cert_lb > prior_2025, f"{label}: prior 2025 comparison failed")

    prior_2025_exact = None
    if "prior_2025_exact_num" in entry:
        prior_2025_exact = Fraction(entry["prior_2025_exact_num"], entry["prior_2025_exact_den"])
        require(prior_2025 > prior_2025_exact, f"{label}: prior 2025 exact ordering failed")
    if "display_2026_10dec_num" in entry:
        disp_2026 = Fraction(entry["display_2026_10dec_num"], entry["display_2026_10dec_den"])
        require(exact > cert_lb > disp_2026 > prior_2025, f"{label}: 2026 10-decimal display threshold ordering failed")

    if not quiet:
        margin_num = (exact - prior_2025).numerator
        margin_den = (exact - prior_2025).denominator
        if prior_2025_exact is not None:
            ex_margin = exact - prior_2025_exact
            margin_desc = (
                f"margin over exact 2025 ({fmt_trunc(entry['prior_2025_exact_num'], entry['prior_2025_exact_den'], 18)}): "
                f"+{fmt_trunc(ex_margin.numerator, ex_margin.denominator, 12)}...; "
                f"over rounded 2025 table value ({fmt_trunc(entry['prior_2025_num'], entry['prior_2025_den'], 10)}): "
                f"+{fmt_trunc(margin_num, margin_den, 12)}..."
            )
        else:
            margin_desc = (
                f"margin over exact 2025 ({fmt_trunc(entry['prior_2025_num'], entry['prior_2025_den'], 18)}): "
                f"+{fmt_trunc(margin_num, margin_den, 12)}..."
            )
        print(
            f"  EXACT_INT_OK {label}: n={n} hull={h} triples={cnt} "
            f"ratio={trunc20}... > {entry['certified_lb_num']}/{entry['certified_lb_den']} "
            f"({margin_desc})"
        )


def _extract_lean_pts(text: str, name: str):
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*List\s+Pt\s*:=\s*\[([^\]]*)\]", text, re.S)
    require(m is not None, f"Could not find Lean point list `{name}`")
    return [[int(a), int(b)] for a, b in re.findall(r"⟨\s*(-?\d+)\s*,\s*(-?\d+)\s*⟩", m.group(1))]


def _extract_lean_int(text: str, name: str) -> int:
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*Int\s*:=\s*(-?\d+)", text)
    require(m is not None, f"Could not find Lean Int definition `{name}`")
    return int(m.group(1))


def verify_json_lean_cross_consistency(root: Path, certs: dict):
    lean_text = (root / "lean" / "HeilbronnConvex1314Certified.lean").read_text(encoding="utf-8")
    require(_extract_lean_pts(lean_text, "pts13") == certs["n13"]["points_int"], "pts13 JSON/Lean mismatch")
    require(_extract_lean_int(lean_text, "hullArea2_13") == certs["n13"]["hull_area_x2"], "hullArea2_13 JSON/Lean mismatch")
    require(_extract_lean_int(lean_text, "minTriArea2_13") == certs["n13"]["min_tri_area_x2"], "minTriArea2_13 JSON/Lean mismatch")
    require(_extract_lean_pts(lean_text, "pts14") == certs["n14"]["points_int"], "pts14 JSON/Lean mismatch")
    require(_extract_lean_int(lean_text, "hullArea2_14") == certs["n14"]["hull_area_x2"], "hullArea2_14 JSON/Lean mismatch")
    require(_extract_lean_int(lean_text, "minTriArea2_14") == certs["n14"]["min_tri_area_x2"], "minTriArea2_14 JSON/Lean mismatch")
    print("  JSON_LEAN_WITNESS_MATCH_OK (HeilbronnConvex1314Certified.lean matches JSON bit-for-bit)")


def _recompute_derived_fields(entry: dict):
    pts = [tuple(p) for p in entry["points_int"]]
    n = entry["n"]
    h = entry["hull_size"]
    H = pts[:h]
    shoelace = sum(H[r][0] * H[(r + 1) % h][1] - H[r][1] * H[(r + 1) % h][0] for r in range(h))
    min_t2 = None
    min_ijk = None
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                t2 = abs(cross(pts[i], pts[j], pts[k]))
                if min_t2 is None or t2 < min_t2:
                    min_t2 = t2
                    min_ijk = [i, j, k]
    exact = Fraction(min_t2, shoelace)
    entry["hull_area_x2"] = shoelace
    entry["min_tri_area_x2"] = min_t2
    entry["min_triple"] = min_ijk
    entry["exact_ratio_num"] = exact.numerator
    entry["exact_ratio_den"] = exact.denominator
    entry["exact_ratio_dec20_trunc"] = fmt_trunc(min_t2, shoelace, 20)


def run_python_planted_negative_controls(certs: dict):
    cases = []

    # 1. n=13 duplicate point gate
    b1 = copy.deepcopy(certs["n13"])
    b1["points_int"][12] = list(b1["points_int"][0])
    cases.append(("n13_duplicate_point", "duplicate points", lambda: verify_witness(b1, "p1", quiet=True)))

    # 2. n=13 point outside hull gate
    b2 = copy.deepcopy(certs["n13"])
    b2["points_int"][12] = [-1, -1]
    cases.append(("n13_point_outside_hull", "outside hull edge", lambda: verify_witness(b2, "p2", quiet=True)))

    # 3. n=13 non-convex hull gate
    b3 = copy.deepcopy(certs["n13"])
    b3["points_int"][1] = [1000000000000, 1000000000000]
    cases.append(("n13_nonconvex_hull", "non-convex at hull vertex", lambda: verify_witness(b3, "p3", quiet=True)))

    # 4. n=13 bookkeeping tamper gate on min_tri_area_x2
    b4 = copy.deepcopy(certs["n13"])
    b4["min_tri_area_x2"] += 1
    cases.append(("n13_tampered_min_tri_plus_1", "min triangle area mismatch", lambda: verify_witness(b4, "p4", quiet=True)))

    # 5. n=13 mathematical lower-bound gate (interior point mutated + ALL derived fields recomputed)
    b5 = copy.deepcopy(certs["n13"])
    b5["points_int"][12][0] += 1000000
    _recompute_derived_fields(b5)
    cases.append(("n13_mutated_point_recomputed_fails_lb", "certified lower bound failed", lambda: verify_witness(b5, "p5", quiet=True)))

    # 6. n=14 point outside hull gate
    b6 = copy.deepcopy(certs["n14"])
    b6["points_int"][13] = [-1, -1]
    cases.append(("n14_point_outside_hull", "outside hull edge", lambda: verify_witness(b6, "p6", quiet=True)))

    # 7. n=14 bookkeeping tamper gate on hull_area_x2
    b7 = copy.deepcopy(certs["n14"])
    b7["hull_area_x2"] -= 1
    cases.append(("n14_tampered_hull_area", "hull area mismatch", lambda: verify_witness(b7, "p7", quiet=True)))

    # 8. n=14 mathematical lower-bound gate (interior point mutated + ALL derived fields recomputed)
    b8 = copy.deepcopy(certs["n14"])
    b8["points_int"][13][0] += 1000000
    _recompute_derived_fields(b8)
    cases.append(("n14_mutated_point_recomputed_fails_lb", "certified lower bound failed", lambda: verify_witness(b8, "p8", quiet=True)))

    rejected = 0
    for name, expected_reason, fn in cases:
        try:
            fn()
        except VerificationError as exc:
            require(
                expected_reason in str(exc),
                f"Planted Python fault `{name}` failed with unexpected reason: {exc}",
            )
            rejected += 1
        else:
            raise VerificationError(f"Planted Python fault unexpectedly passed: {name}")
    print(f"  PLANTED_PYTHON_FAULTS_REJECTED_OK ({rejected}/{len(cases)})")


def verify_sha256(root: Path):
    sums_path = root / "SHA256SUMS.txt"
    require(sums_path.is_file(), f"Missing {sums_path}")
    seen = set()
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        require("  " in line, f"Malformed SHA256SUMS line: {line}")
        expected, rel = line.split("  ", 1)
        require(rel not in seen, f"Duplicate SHA256SUMS entry: {rel}")
        seen.add(rel)
        target = root / rel
        require(target.is_file(), f"Missing manifest file: {rel}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest().lower()
        require(actual == expected.lower(), f"SHA256 mismatch on {rel}")
    require(
        len(seen) == len(EXPECTED_PAYLOAD_FILES),
        f"Expected exact {len(EXPECTED_PAYLOAD_FILES)} SHA256SUMS entries, got {len(seen)}",
    )
    require(seen == EXPECTED_PAYLOAD_FILES, f"SHA256SUMS file set mismatch: diff={seen ^ EXPECTED_PAYLOAD_FILES}")
    on_disk = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
    expected_on_disk = EXPECTED_PAYLOAD_FILES | {"SHA256SUMS.txt"}
    require(
        on_disk == expected_on_disk,
        f"Unexpected extra or missing files in bundle directory: diff={on_disk ^ expected_on_disk}",
    )
    print(f"  SHA256_OK ({len(seen)}/{len(EXPECTED_PAYLOAD_FILES)} exact payload files verified, 0 extra files)")


def find_lean(explicit):
    if explicit:
        return explicit
    cand = (
        Path.home()
        / ".elan"
        / "toolchains"
        / f"leanprover--lean4---v{PINNED_LEAN_VERSION}"
        / "bin"
        / ("lean.exe" if os.name == "nt" else "lean")
    )
    if cand.exists():
        return str(cand)
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    return None


def verify_lean(root: Path, lean_bin: str):
    rv = subprocess.run([lean_bin, "--version"], capture_output=True, text=True)
    require(rv.returncode == 0, f"Failed to query Lean version from {lean_bin}:\n{rv.stdout}\n{rv.stderr}")
    ver_line = rv.stdout.strip().splitlines()[0] if rv.stdout.strip() else ""
    require(
        PINNED_LEAN_VERSION in ver_line,
        f"Pinned Lean version {PINNED_LEAN_VERSION} required, found: {ver_line}",
    )
    print(f"  LEAN_VERSION_OK ({ver_line})")

    lean_dir = root / "lean"
    with tempfile.TemporaryDirectory() as tmp:
        tp = Path(tmp)
        for fn in (
            "HeilbronnConvex1314Certified.lean",
            "CheckReplay.lean",
            *PLANTED_LEAN_FILES,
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
                str(tp / "HeilbronnConvex1314Certified.olean"),
                str(tp / "HeilbronnConvex1314Certified.lean"),
            ],
            cwd=str(tp),
            env=env,
            capture_output=True,
            text=True,
        )
        require(r1.returncode == 0, f"Lean compile failure (rc={r1.returncode})\n{r1.stdout}\n{r1.stderr}")
        require(
            r1.stdout.strip() == "" and r1.stderr.strip() == "",
            f"Lean emitted warnings (non-empty output)\n{r1.stdout}\n{r1.stderr}",
        )
        print("  LEAN_COMPILE_OK HeilbronnConvex1314Certified (0 errors, 0 warnings)")

        r2 = subprocess.run(
            [lean_bin, "--run", str(tp / "CheckReplay.lean"), "HeilbronnConvex1314Certified", *LEAN_TARGETS],
            cwd=str(tp),
            env=env,
            capture_output=True,
            text=True,
        )
        require(
            r2.returncode == 0 and "KERNEL_REPLAY_OK" in r2.stdout and "trustLevel=0" in r2.stdout,
            f"Kernel replay failure (rc={r2.returncode})\n{r2.stdout}\n{r2.stderr}",
        )
        require("Classical.choice" not in r2.stdout, f"Unexpected Classical.choice detected\n{r2.stdout}")
        decl_lines = [ln.strip() for ln in r2.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
        require(
            len(decl_lines) == len(LEAN_TARGETS),
            f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}",
        )
        axioms_seen = set()
        for ln in decl_lines:
            m_ax = re.search(r"axioms=\[([^\]]*)\]", ln)
            if m_ax and m_ax.group(1).strip():
                for ax in m_ax.group(1).split(","):
                    axioms_seen.add(ax.strip())
        ax_summary = ", ".join(sorted(axioms_seen))
        print(f"  {r2.stdout.strip().splitlines()[-1]} axioms=[{ax_summary}]")

        for pf in PLANTED_LEAN_FILES:
            r3 = subprocess.run(
                [lean_bin, "-R", str(tp), str(tp / pf)],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            combined = r3.stdout + "\n" + r3.stderr
            require(r3.returncode != 0, f"Planted negative control compiled unexpectedly: {pf}")
            require("is false" in combined, f"Planted negative control failed for wrong reason ({pf}):\n{combined}")
            print(f"  PLANTED_NEGATIVE_CONTROL_REJECTED_OK {pf} (exit={r3.returncode}, decide refuted)")


def main():
    ap = argparse.ArgumentParser(
        description="End-to-end offline verifier for gcy-p17-heilbronn-convex-13-14-v1."
    )
    ap.add_argument("--lean", default=None, help=f"Path to Lean {PINNED_LEAN_VERSION} executable")
    ap.add_argument("--skip-lean", action="store_true")
    args = ap.parse_args()

    root = Path(__file__).resolve().parent.parent
    print(f"Verifying gcy-p17-heilbronn-convex-13-14-v1 bundle at {root}")
    verify_sha256(root)

    certs = json.loads(
        (root / "certificates" / "heilbronn_13_14_exact_certificates.json").read_text(encoding="utf-8")
    )
    verify_witness(certs["n13"], "n=13")
    verify_witness(certs["n14"], "n=14")
    verify_json_lean_cross_consistency(root, certs)
    run_python_planted_negative_controls(certs)

    if not args.skip_lean:
        lean_bin = find_lean(args.lean)
        require(lean_bin is not None, f"Lean {PINNED_LEAN_VERSION} binary not found; pass --lean /path/to/lean")
        verify_lean(root, lean_bin)

    print("ALL_BUNDLE_CHECKS_PASSED")


if __name__ == "__main__":
    main()
