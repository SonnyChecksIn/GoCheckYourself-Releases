#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the Go Check Yourself release bundle
`gcy-p34-littlewood-c1-unit-square-13-v1`:
  - Theorem 1: Flat Littlewood Polynomials (N = 71, degree 70, exact Fejer-Riesz SOS)
  - Theorem 2: Autocorrelation Inequality C1 (n = 2,880 Lean + n = 77,760 exact Python)
  - Theorem 3: Heilbronn's Problem in the Unit Square (n = 13, lattice S = 10^12)

Checks enforced:
  1. SHA256SUMS.txt cryptographic integrity over the exact 11-file sealed payload set
     (rejecting any missing, modified, duplicate, or unmanifested extra file).
  2. Independent exact arbitrary-precision integer/Fraction verification (ZERO floats)
     of all 4 witnesses in certificates/exact_certificates.json.
  3. Direct cross-consistency check confirming bit-for-bit equality between JSON
     witnesses and the literal constants embedded in all 3 Lean 4 modules.
  4. Real Python planted negative controls (7/7): mutates genuine witnesses (including
     recomputed-derived-field controls that pass all bookkeeping checks and reach the
     mathematical inequality gates directly) and confirms the real verifier functions
     reject every fault for the expected reason.
  5. Pinned Lean 4.34.1 version check, standalone zero-Mathlib compilation (0 errors,
     0 warnings), Kernel.Environment.replay at trustLevel = 0 across all 31 target
     declarations with 0 Classical.choice, and rejection of all 3 paired
     *_planted_fail.lean negative controls (exit != 0, decide refutation).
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
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

getcontext().prec = 40

PINNED_LEAN_VERSION = "4.34.1"

EXPECTED_PAYLOAD_FILES = {
    "MANUSCRIPT.md",
    "README.md",
    "certificates/exact_certificates.json",
    "lean/AutocorrelationC1Certified.lean",
    "lean/AutocorrelationC1Certified_planted_fail.lean",
    "lean/CheckReplay.lean",
    "lean/FlatLittlewoodFejerRiesz.lean",
    "lean/FlatLittlewoodFejerRiesz_planted_fail.lean",
    "lean/HeilbronnSquare13Certified.lean",
    "lean/HeilbronnSquare13Certified_planted_fail.lean",
    "scripts/verify_bundle.py",
}

MAIN_MODULES = [
    (
        "FlatLittlewoodFejerRiesz",
        "FlatLittlewoodFejerRiesz_planted_fail.lean",
        [
            "FlatLittlewoodSOS.unitPow_norm_one",
            "FlatLittlewoodSOS.uCos_abs_le_one",
            "FlatLittlewoodSOS.autocorrList_getD_eq_sum",
            "FlatLittlewoodSOS.polyNormSq_eq_autocorr",
            "FlatLittlewoodSOS.fejer_riesz_sos_bound",
            "FlatLittlewoodSOS.g71_length",
            "FlatLittlewoodSOS.g71_is_littlewood",
            "FlatLittlewoodSOS.flat_littlewood_n71_sos_bound",
            "FlatLittlewoodSOS.flat_littlewood_n71_lt_1_285249",
            "FlatLittlewoodSOS.flat_littlewood_n71_lt_1_3016",
            "FlatLittlewoodSOS.flat_littlewood_n71_lt_1_340925",
        ],
    ),
    (
        "AutocorrelationC1Certified",
        "AutocorrelationC1Certified_planted_fail.lean",
        [
            "AutocorrelationC1.linear_interp_bound_nat",
            "AutocorrelationC1.step_autoconv_continuous_bound_c1",
            "AutocorrelationC1.listConv_getD_eq_convSum",
            "AutocorrelationC1.polyEval_listConv",
            "AutocorrelationC1.kronecker_cert_convSum_eq",
            "AutocorrelationC1.c1_witness_conv_bound",
            "AutocorrelationC1.c1_witness_certified_ub",
            "AutocorrelationC1.c1_witness_lt_1_505",
            "AutocorrelationC1.c1_witness_lt_1_5053",
            "AutocorrelationC1.c1_witness_lt_1_5098",
            "AutocorrelationC1.c1_witness_continuous_certified_ub",
        ],
    ),
    (
        "HeilbronnSquare13Certified",
        "HeilbronnSquare13Certified_planted_fail.lean",
        [
            "HeilbronnSquare13.allInSquare_implies_get",
            "HeilbronnSquare13.allTriAreaGe_implies_forall_triple",
            "HeilbronnSquare13.pts13_length",
            "HeilbronnSquare13.heilbronn_sq13_in_unit_square",
            "HeilbronnSquare13.heilbronn_sq13_all_286_triangles_ge",
            "HeilbronnSquare13.heilbronn_sq13_certified_lb",
            "HeilbronnSquare13.heilbronn_sq13_exceeds_0_027",
            "HeilbronnSquare13.heilbronn_sq13_exceeds_karpov_2011_initial",
            "HeilbronnSquare13.heilbronn_sq13_exceeds_0_0270199",
        ],
    ),
]


class VerificationError(RuntimeError):
    """Explicit verification failure (never stripped under python -O)."""


def require(condition: bool, message: str):
    if not condition:
        raise VerificationError(message)


def fmt_trunc(num: int, den: int, digits: int = 14) -> str:
    scaled = (num * (10 ** digits)) // den
    whole, frac = divmod(scaled, 10 ** digits)
    return f"{whole}.{frac:0{digits}d}"


def exact_autocorr_int(a):
    n = len(a)
    return [sum(a[j] * a[j + k] for j in range(n - k)) for k in range(n)]


def exact_conv_nonneg(A):
    n = len(A)
    if n == 0:
        return []
    mx = max(A)
    if mx == 0:
        return [0] * (2 * n - 1)
    max_conv = n * mx * mx
    limb_bytes = (max_conv.bit_length() + 8) // 8
    buf = bytearray(n * limb_bytes)
    for i, v in enumerate(A):
        if v:
            buf[i * limb_bytes : (i + 1) * limb_bytes] = v.to_bytes(limb_bytes, "little")
    Q = int.from_bytes(buf, "little") ** 2
    m = 2 * n - 1
    out_bytes = Q.to_bytes(m * limb_bytes + limb_bytes, "little")
    return [int.from_bytes(out_bytes[k * limb_bytes : (k + 1) * limb_bytes], "little") for k in range(m)]


def verify_flat_littlewood(entry, quiet: bool = False):
    n = entry["n"]
    coeffs = entry["coeffs"]
    H_int = entry["H_int"]
    D = entry["D"]
    K = entry["K_bound"]
    require(n == 71 and len(coeffs) == n and len(H_int) == n, "Invalid Littlewood witness dimensions")
    require(
        all(isinstance(x, int) and not isinstance(x, bool) and x in (-1, 1) for x in coeffs),
        "Not a Littlewood polynomial",
    )
    require(all(isinstance(x, int) and not isinstance(x, bool) for x in H_int), "Non-integer Fejer-Riesz factor")
    require(isinstance(D, int) and not isinstance(D, bool) and D > 0, "Invalid scale D")
    require(isinstance(K, int) and not isinstance(K, bool), "Invalid K_bound")
    r_c = exact_autocorr_int(coeffs)
    r_H = exact_autocorr_int(H_int)
    require(r_c == entry["r_c"] and r_H == entry["r_H"], "Autocorrelation mismatch")
    D2 = D * D
    delta_0 = K - D2 * r_c[0] - r_H[0]
    deltas_off = [-D2 * r_c[k] - r_H[k] for k in range(1, n)]
    two_sum_abs = 2 * sum(abs(x) for x in deltas_off)
    require(delta_0 == entry["delta_0"] and two_sum_abs == entry["two_sum_abs_delta"], "Residual mismatch")
    require(delta_0 - two_sum_abs == entry["slack"], "Slack bookkeeping mismatch")
    require(delta_0 >= two_sum_abs and entry["slack"] >= 1, "Fejer-Riesz diagonal dominance failed")
    ub_sq = Fraction(entry["certified_ub_num"], entry["certified_ub_den"]) ** 2
    ref_sq = Fraction(entry["context_deg69_ref_num"], entry["context_deg69_ref_den"]) ** 2
    cert_sq = Fraction(K, n * D2)
    require(cert_sq < ub_sq, "Certified Flat Littlewood rational upper bound failed")
    require(ub_sq < ref_sq, "Context reference threshold ordering failed")
    if not quiet:
        cplus_str = str((Decimal(K) / Decimal(n * D2)).sqrt())[:15]
        print(
            f"  EXACT_INT_OK Flat Littlewood N={n} Fejer-Riesz SOS: "
            f"C+ <= sqrt({K}/({n}*{D}^2)) = {cplus_str}... < {entry['certified_ub_num']}/{entry['certified_ub_den']} "
            f"(slack={delta_0 - two_sum_abs})"
        )


def verify_c1_entry(entry, label: str, quiet: bool = False):
    A = entry["A"]
    n = entry["n"]
    require(len(A) == n and n > 0, f"{label}: invalid witness length")
    require(
        all(isinstance(x, int) and not isinstance(x, bool) and x >= 0 for x in A),
        f"{label}: negative or non-int weight",
    )
    S = sum(A)
    require(S == entry["sum"] and S > 0, f"{label}: Weight sum mismatch")
    conv = exact_conv_nonneg(A)
    M = max(conv)
    require(M == entry["max_conv"], f"{label}: Max autoconvolution mismatch")
    k_max = conv.index(M)
    for k in (0, 1, n // 2, n - 1, k_max, 2 * n - 2):
        lo = max(0, k - n + 1)
        hi = min(k, n - 1)
        require(
            sum(A[i] * A[k - i] for i in range(lo, hi + 1)) == conv[k],
            f"{label}: direct sum mismatch at k={k}",
        )
    num = 2 * n * M
    den = S * S
    require(num == entry["exact_num"] and den == entry["exact_den"], f"{label}: Exact fraction mismatch")
    exact = Fraction(num, den)
    cert_ub = Fraction(entry["certified_ub_num"], entry["certified_ub_den"])
    novikov = Fraction(entry["benchmark_novikov_2025_num"], entry["benchmark_novikov_2025_den"])
    mv = Fraction(entry["benchmark_matolcsi_vinuesa_num"], entry["benchmark_matolcsi_vinuesa_den"])
    require(exact < cert_ub < novikov < mv, f"{label}: rational benchmark chain failed")
    if "threshold_1_505_num" in entry:
        t1505 = Fraction(entry["threshold_1_505_num"], entry["threshold_1_505_den"])
        require(exact < cert_ub < t1505 < novikov < mv, f"{label}: sub-1.5050 threshold failed")
    if not quiet:
        print(
            f"  EXACT_INT_OK {label}: n={n} C1={num}/{den} = {fmt_trunc(num, den, 14)}... "
            f"< {entry['certified_ub_num']}/{entry['certified_ub_den']} < 1.5053 (Novikov 2025) < 1.5098 (Matolcsi-Vinuesa 2010)"
        )


def verify_heilbronn_sq13(entry, quiet: bool = False):
    n = entry["n"]
    S = entry["S"]
    pts = entry["points_int"]
    require(n == 13 and len(pts) == 13 and isinstance(S, int) and not isinstance(S, bool) and S > 0, "Invalid Heilbronn header")
    for x, y in pts:
        require(isinstance(x, int) and not isinstance(x, bool), "Non-int x coordinate")
        require(isinstance(y, int) and not isinstance(y, bool), "Non-int y coordinate")
        require(0 <= x <= S and 0 <= y <= S, "Point outside [0, S]^2")
    min_d2 = None
    tri_count = 0
    for i in range(13):
        xi, yi = pts[i]
        for j in range(i + 1, 13):
            xj, yj = pts[j]
            for k in range(j + 1, 13):
                xk, yk = pts[k]
                d2 = abs((xj - xi) * (yk - yi) - (yj - yi) * (xk - xi))
                if min_d2 is None or d2 < min_d2:
                    min_d2 = d2
                tri_count += 1
    require(tri_count == 286 and min_d2 == entry["min_doubled_area_int"], "Min triangle area mismatch")
    exact = Fraction(min_d2, 2 * S * S)
    require(exact.numerator == entry["exact_num"] and exact.denominator == entry["exact_den"], "Exact fraction mismatch")
    lb = Fraction(entry["certified_lb_num"], entry["certified_lb_den"])
    k7 = Fraction(entry["benchmark_karpov_7digit_num"], entry["benchmark_karpov_7digit_den"])
    k11 = Fraction(entry["benchmark_karpov_2011_initial_num"], entry["benchmark_karpov_2011_initial_den"])
    require(exact > lb > k7 > k11 > Fraction(27, 1000), "Certified Heilbronn inequality chain failed")
    if not quiet:
        print(
            f"  EXACT_INT_OK Heilbronn Unit Square n=13: 286/286 triangles >= {min_d2}/(2*{S}^2) "
            f"= {fmt_trunc(min_d2, 2 * S * S, 24)} > {entry['certified_lb_num']}/{entry['certified_lb_den']} "
            f"> 0.0270199 > 0.02701927224"
        )


def _extract_lean_int_list(text: str, name: str):
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*List\s+(?:Int|Nat)\s*:=\s*\[([^\]]*)\]", text, re.S)
    require(m is not None, f"Could not find Lean list definition `{name}`")
    return [int(tok) for tok in re.findall(r"-?\d+", m.group(1))]


def _extract_lean_scalar(text: str, name: str) -> int:
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*(?:Int|Nat)\s*:=\s*(-?\d+)", text)
    require(m is not None, f"Could not find Lean scalar definition `{name}`")
    return int(m.group(1))


def _extract_lean_pts(text: str, name: str):
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*List\s+Pt\s*:=\s*\[([^\]]*)\]", text, re.S)
    require(m is not None, f"Could not find Lean point list `{name}`")
    return [[int(a), int(b)] for a, b in re.findall(r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", m.group(1))]


def verify_json_lean_cross_consistency(root: Path, certs: dict):
    lean_dir = root / "lean"
    fl_text = (lean_dir / "FlatLittlewoodFejerRiesz.lean").read_text(encoding="utf-8")
    require(_extract_lean_int_list(fl_text, "g71") == certs["flat_littlewood_n71_sos"]["coeffs"], "g71 JSON/Lean mismatch")
    require(_extract_lean_int_list(fl_text, "H71") == certs["flat_littlewood_n71_sos"]["H_int"], "H71 JSON/Lean mismatch")
    require(_extract_lean_scalar(fl_text, "D71") == certs["flat_littlewood_n71_sos"]["D"], "D71 JSON/Lean mismatch")
    require(_extract_lean_scalar(fl_text, "K71") == certs["flat_littlewood_n71_sos"]["K_bound"], "K71 JSON/Lean mismatch")

    c1_text = (lean_dir / "AutocorrelationC1Certified.lean").read_text(encoding="utf-8")
    require(_extract_lean_int_list(c1_text, "wA") == certs["c1_compact_n2880"]["A"], "wA JSON/Lean mismatch")
    require(_extract_lean_scalar(c1_text, "wM") == certs["c1_compact_n2880"]["max_conv"], "wM JSON/Lean mismatch")

    hb_text = (lean_dir / "HeilbronnSquare13Certified.lean").read_text(encoding="utf-8")
    require(_extract_lean_pts(hb_text, "pts13") == certs["heilbronn_square_n13"]["points_int"], "pts13 JSON/Lean mismatch")
    require(_extract_lean_scalar(hb_text, "S13") == certs["heilbronn_square_n13"]["S"], "S13 JSON/Lean mismatch")
    require(_extract_lean_scalar(hb_text, "T13") == certs["heilbronn_square_n13"]["min_doubled_area_int"], "T13 JSON/Lean mismatch")
    print("  JSON_LEAN_WITNESS_MATCH_OK (all 3 Lean modules match exact_certificates.json bit-for-bit)")


def run_python_planted_negative_controls(certs: dict):
    cases = []

    # 1. Flat Littlewood: non-binary coefficient gate
    bad1 = copy.deepcopy(certs["flat_littlewood_n71_sos"])
    bad1["coeffs"][0] = 0
    cases.append((
        "flat_littlewood_non_binary_coeff",
        "Not a Littlewood polynomial",
        lambda: verify_flat_littlewood(bad1, quiet=True),
    ))

    # 2. Flat Littlewood: mathematical inequality gate (all derived fields recomputed consistently)
    bad2 = copy.deepcopy(certs["flat_littlewood_n71_sos"])
    bad2["K_bound"] -= 2
    bad2["delta_0"] -= 2
    bad2["slack"] -= 2
    cases.append((
        "flat_littlewood_tightened_K_minus_2_recomputed",
        "Fejer-Riesz diagonal dominance failed",
        lambda: verify_flat_littlewood(bad2, quiet=True),
    ))

    # 3. C1 n=2880: tampering gate on max_conv
    bad3 = copy.deepcopy(certs["c1_compact_n2880"])
    bad3["max_conv"] -= 1
    cases.append((
        "c1_n2880_tightened_max_conv_minus_1",
        "Max autoconvolution mismatch",
        lambda: verify_c1_entry(bad3, "planted_c1_2880", quiet=True),
    ))

    # 4. C1 n=2880: mathematical inequality gate (witness mutated + EVERY derived field recomputed)
    bad4 = copy.deepcopy(certs["c1_compact_n2880"])
    bad4["A"][len(bad4["A"]) // 2] += 10000
    bad4["sum"] = sum(bad4["A"])
    bad4["max_conv"] = max(exact_conv_nonneg(bad4["A"]))
    bad4["exact_num"] = 2 * bad4["n"] * bad4["max_conv"]
    bad4["exact_den"] = bad4["sum"] * bad4["sum"]
    cases.append((
        "c1_n2880_mutated_witness_recomputed_fails_ub",
        "rational benchmark chain failed",
        lambda: verify_c1_entry(bad4, "planted_c1_2880_recomp", quiet=True),
    ))

    # 5. C1 n=77760: tampering gate on weight bin 0
    bad5 = copy.deepcopy(certs["c1_highres_n77760"])
    bad5["A"][0] += 1
    cases.append((
        "c1_n77760_corrupted_weight_bin0",
        "Weight sum mismatch",
        lambda: verify_c1_entry(bad5, "planted_c1_77760", quiet=True),
    ))

    # 6. Heilbronn n=13: tampering gate on min_doubled_area_int
    bad6 = copy.deepcopy(certs["heilbronn_square_n13"])
    bad6["min_doubled_area_int"] += 1
    cases.append((
        "heilbronn_n13_tightened_min_area_plus_1",
        "Min triangle area mismatch",
        lambda: verify_heilbronn_sq13(bad6, quiet=True),
    ))

    # 7. Heilbronn n=13: mathematical inequality gate (point perturbed + EVERY derived field recomputed)
    bad7 = copy.deepcopy(certs["heilbronn_square_n13"])
    bad7["points_int"][12][0] += 10000
    pts7 = bad7["points_int"]
    min_d2_7 = min(
        abs((pts7[j][0] - pts7[i][0]) * (pts7[k][1] - pts7[i][1]) - (pts7[j][1] - pts7[i][1]) * (pts7[k][0] - pts7[i][0]))
        for i in range(13)
        for j in range(i + 1, 13)
        for k in range(j + 1, 13)
    )
    S7 = bad7["S"]
    exact7 = Fraction(min_d2_7, 2 * S7 * S7)
    bad7["min_doubled_area_int"] = min_d2_7
    bad7["exact_num"] = exact7.numerator
    bad7["exact_den"] = exact7.denominator
    cases.append((
        "heilbronn_n13_mutated_point_recomputed_fails_lb",
        "Certified Heilbronn inequality chain failed",
        lambda: verify_heilbronn_sq13(bad7, quiet=True),
    ))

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
    require(sums_path.exists(), f"Missing {sums_path}")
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
    require(len(seen) == len(EXPECTED_PAYLOAD_FILES), f"Expected exact {len(EXPECTED_PAYLOAD_FILES)} SHA256SUMS entries, got {len(seen)}")
    require(seen == EXPECTED_PAYLOAD_FILES, f"SHA256SUMS file set mismatch: diff={seen ^ EXPECTED_PAYLOAD_FILES}")
    on_disk = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
    expected_on_disk = EXPECTED_PAYLOAD_FILES | {"SHA256SUMS.txt"}
    require(on_disk == expected_on_disk, f"Unexpected extra or missing files in bundle directory: diff={on_disk ^ expected_on_disk}")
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
        shutil.copyfile(lean_dir / "CheckReplay.lean", tp / "CheckReplay.lean")
        for mod, planted, _ in MAIN_MODULES:
            shutil.copyfile(lean_dir / f"{mod}.lean", tp / f"{mod}.lean")
            shutil.copyfile(lean_dir / planted, tp / planted)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tp)

        total_targets = 0
        for mod, planted, targets in MAIN_MODULES:
            r1 = subprocess.run(
                [lean_bin, "-R", str(tp), "-o", str(tp / f"{mod}.olean"), str(tp / f"{mod}.lean")],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            require(r1.returncode == 0, f"Lean compile error in {mod}:\n{r1.stdout}\n{r1.stderr}")
            require(
                r1.stdout.strip() == "" and r1.stderr.strip() == "",
                f"Lean warnings in {mod}:\n{r1.stdout}\n{r1.stderr}",
            )
            print(f"  LEAN_COMPILE_OK {mod} (0 errors, 0 warnings)")

            r2 = subprocess.run(
                [lean_bin, "--run", str(tp / "CheckReplay.lean"), mod, *targets],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            require(
                r2.returncode == 0 and "KERNEL_REPLAY_OK" in r2.stdout and "trustLevel=0" in r2.stdout,
                f"CheckReplay failed for {mod}:\n{r2.stdout}\n{r2.stderr}",
            )
            require("Classical.choice" not in r2.stdout, f"Unexpected Classical.choice in {mod}:\n{r2.stdout}")
            decl_lines = [ln.strip() for ln in r2.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
            require(
                len(decl_lines) == len(targets),
                f"Expected {len(targets)} DECL_OK lines in {mod}, got {len(decl_lines)}",
            )
            axioms_seen = set()
            for ln in decl_lines:
                m_ax = re.search(r"axioms=\[([^\]]*)\]", ln)
                if m_ax and m_ax.group(1).strip():
                    for ax in m_ax.group(1).split(","):
                        axioms_seen.add(ax.strip())
            ax_summary = ", ".join(sorted(axioms_seen))
            print(f"  {r2.stdout.strip().splitlines()[-1]} axioms=[{ax_summary}]")
            total_targets += len(targets)

            r3 = subprocess.run(
                [lean_bin, "-R", str(tp), str(tp / planted)],
                cwd=str(tp),
                env=env,
                capture_output=True,
                text=True,
            )
            combined = r3.stdout + "\n" + r3.stderr
            require(r3.returncode != 0, f"Planted negative control compiled unexpectedly: {planted}")
            require("is false" in combined, f"Planted negative control failed for wrong reason ({planted}):\n{combined}")
            print(f"  PLANTED_NEGATIVE_CONTROL_REJECTED_OK {planted} (exit={r3.returncode}, decide refuted)")

        print(
            f"  LEAN_ALL_MODULES_OK ({len(MAIN_MODULES)}/{len(MAIN_MODULES)} modules, "
            f"{total_targets}/{total_targets} targets, 0 Classical.choice, "
            f"{len(MAIN_MODULES)}/{len(MAIN_MODULES)} planted controls rejected)"
        )


def main():
    ap = argparse.ArgumentParser(
        description="End-to-end offline verifier for gcy-p34-littlewood-c1-unit-square-13-v1."
    )
    ap.add_argument("--lean", default=None, help=f"Path to Lean {PINNED_LEAN_VERSION} executable")
    ap.add_argument("--skip-lean", action="store_true")
    args = ap.parse_args()

    root = Path(__file__).resolve().parent.parent
    print(f"Verifying gcy-p34-littlewood-c1-unit-square-13-v1 bundle at {root}")
    verify_sha256(root)

    certs = json.loads((root / "certificates" / "exact_certificates.json").read_text(encoding="utf-8"))
    verify_flat_littlewood(certs["flat_littlewood_n71_sos"])
    verify_c1_entry(certs["c1_compact_n2880"], "C1 compact n=2880")
    verify_c1_entry(certs["c1_highres_n77760"], "C1 high-res n=77760")
    verify_heilbronn_sq13(certs["heilbronn_square_n13"])
    verify_json_lean_cross_consistency(root, certs)
    run_python_planted_negative_controls(certs)

    if not args.skip_lean:
        lean_bin = find_lean(args.lean)
        require(lean_bin is not None, f"Lean {PINNED_LEAN_VERSION} binary not found; pass --lean /path/to/lean")
        verify_lean(root, lean_bin)

    print("ALL_BUNDLE_CHECKS_PASSED")


if __name__ == "__main__":
    main()
