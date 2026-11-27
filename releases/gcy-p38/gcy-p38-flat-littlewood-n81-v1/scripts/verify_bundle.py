#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for GCY-1 bundle (gcy-p38-flat-littlewood-n81-v1):
  Exact Zero-Float Fejer-Riesz SOS Certification for High-Degree Flat Littlewood Polynomials
  (N = 81 primary witness C+ < 1.266864, N = 73 compact prime C+ < 1.274103, N = 105 C+ < 1.279819).

Checks:
  1. SHA256SUMS.txt integrity over all 8 sealed payload files.
  2. Independent exact arbitrary-precision integer verification (ZERO floats) of all 3 PROVED witnesses.
  3. Independent verification of all supplementary COMPUTED sweep witnesses and 71-length scaling curve.
  4. 5/5 genuine Python planted negative controls rejected by verify_witness with expected failure reasons.
  5. Standalone zero-Mathlib Lean 4.34.1 compilation (0 errors, 0 warnings),
     Kernel.Environment.replay at trustLevel = 0 across all 30 target declarations
     (0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 custom axioms),
     and rejection of the paired Lean planted negative control by decide (exit != 0).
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
import tempfile
from fractions import Fraction
from pathlib import Path


MAIN_MODULES = [
    (
        "FlatLittlewoodSOS",
        "FlatLittlewoodSOS_planted_fail.lean",
        [
            "FlatLittlewoodSOS.unitPow_norm_one",
            "FlatLittlewoodSOS.uCos_abs_le_one",
            "FlatLittlewoodSOS.autocorrList_getD_eq_sum",
            "FlatLittlewoodSOS.polyNormSq_eq_autocorr",
            "FlatLittlewoodSOS.fejer_riesz_sos_bound",
            "FlatLittlewoodSOS.isLittlewood_implies_pm_one",
            "FlatLittlewoodSOS.g81_length",
            "FlatLittlewoodSOS.g81_is_littlewood",
            "FlatLittlewoodSOS.g81_coeffs_pm_one",
            "FlatLittlewoodSOS.g81_is_skew_symmetric",
            "FlatLittlewoodSOS.flat_littlewood_n81_sos_bound",
            "FlatLittlewoodSOS.flat_littlewood_n81_lt_1_266864",
            "FlatLittlewoodSOS.flat_littlewood_n81_lt_1_280727",
            "FlatLittlewoodSOS.flat_littlewood_n81_lt_1_340925",
            "FlatLittlewoodSOS.g73_length",
            "FlatLittlewoodSOS.g73_is_littlewood",
            "FlatLittlewoodSOS.g73_coeffs_pm_one",
            "FlatLittlewoodSOS.g73_is_skew_symmetric",
            "FlatLittlewoodSOS.flat_littlewood_n73_sos_bound",
            "FlatLittlewoodSOS.flat_littlewood_n73_lt_1_274103",
            "FlatLittlewoodSOS.flat_littlewood_n73_lt_1_280727",
            "FlatLittlewoodSOS.flat_littlewood_n73_lt_1_340925",
            "FlatLittlewoodSOS.g105_length",
            "FlatLittlewoodSOS.g105_is_littlewood",
            "FlatLittlewoodSOS.g105_coeffs_pm_one",
            "FlatLittlewoodSOS.g105_is_skew_symmetric",
            "FlatLittlewoodSOS.flat_littlewood_n105_sos_bound",
            "FlatLittlewoodSOS.flat_littlewood_n105_lt_1_279819",
            "FlatLittlewoodSOS.flat_littlewood_n105_lt_1_280727",
            "FlatLittlewoodSOS.flat_littlewood_n105_lt_1_340925",
        ],
    ),
]


def _resolve_lean_bin(requested: str) -> str:
    if requested != "lean" and Path(requested).exists():
        return requested
    found = shutil.which(requested)
    if found:
        return found
    exe_name = "lean.exe" if os.name == "nt" else "lean"
    for cand in [
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin" / exe_name,
        Path.home() / ".elan" / "bin" / exe_name,
    ]:
        if cand.exists():
            return str(cand)
    return requested


def exact_autocorr_int(a):
    n = len(a)
    return [sum(a[j] * a[j + k] for j in range(n - k)) for k in range(n)]


def is_odd_skew_symmetric(coeffs) -> bool:
    n = len(coeffs)
    if n % 2 != 1:
        return False
    k = (n - 1) // 2
    return all(coeffs[n - 1 - j] == ((-1) ** (k - j)) * coeffs[j] for j in range(k))


def verify_sha256(root: Path):
    manifest = root / "SHA256SUMS.txt"
    assert manifest.exists(), "Missing SHA256SUMS.txt"
    lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) > 0, "Empty SHA256SUMS.txt"
    checked = 0
    for ln in lines:
        parts = ln.split(None, 1)
        assert len(parts) == 2, f"Bad manifest line: {ln}"
        expected, rel = parts[0].lower(), parts[1].strip().lstrip("*")
        fp = root / rel
        assert fp.exists(), f"Missing manifest file: {rel}"
        actual = hashlib.sha256(fp.read_bytes()).hexdigest().lower()
        assert actual == expected, f"SHA256 mismatch for {rel}: {actual} != {expected}"
        checked += 1
    print(f"[1/5] SHA256SUMS_OK ({checked} files verified)")


def verify_witness(label: str, entry: dict, quiet: bool = False):
    n = entry["n"]
    coeffs = entry["coeffs"]
    H_int = entry["H_int"]
    D = entry["D"]
    K = entry["K_bound"]
    assert isinstance(n, int) and n > 0, f"{label}: invalid n"
    assert len(coeffs) == n and len(H_int) == n, f"{label}: length mismatch"
    assert all(isinstance(x, int) and x in (-1, 1) for x in coeffs), f"{label}: non-Littlewood coefficient"
    assert all(isinstance(x, int) for x in H_int), f"{label}: non-integer H"
    assert isinstance(D, int) and D > 0 and isinstance(K, int) and K > 0, f"{label}: invalid D or K"
    if entry.get("is_skew_symmetric"):
        assert is_odd_skew_symmetric(coeffs), f"{label}: skew-symmetry check failed"

    r_c = exact_autocorr_int(coeffs)
    r_H = exact_autocorr_int(H_int)
    assert r_c == entry["r_c"], f"{label}: r_c mismatch"
    assert r_H == entry["r_H"], f"{label}: r_H mismatch"

    D2 = D * D
    delta_0 = K - D2 * r_c[0] - r_H[0]
    deltas_off = [-D2 * r_c[k] - r_H[k] for k in range(1, n)]
    two_sum_abs = 2 * sum(abs(x) for x in deltas_off)
    assert delta_0 == entry["delta_0"], f"{label}: delta_0 mismatch"
    assert two_sum_abs == entry["two_sum_abs_delta"], f"{label}: two_sum_abs mismatch"
    assert delta_0 > two_sum_abs, f"{label}: Fejer-Riesz diagonal dominance failed"

    cert_sq = Fraction(K, n * D2)
    ub_sq = Fraction(entry["certified_ub_num"], entry["certified_ub_den"]) ** 2
    ea_sq = Fraction(entry["benchmark_einsteinarena_deg69_num"], entry["benchmark_einsteinarena_deg69_den"]) ** 2
    ggstw_sq = Fraction(entry["benchmark_ggstw2025_p628_num"], entry["benchmark_ggstw2025_p628_den"]) ** 2
    assert cert_sq < ub_sq < ea_sq < ggstw_sq, f"{label}: benchmark ordering failed"

    if not quiet:
        print(
            f"  EXACT_INT_OK {label} (N={n}, deg={n-1}): "
            f"C+^2 = {K}/({n}*{D}^2) < ({entry['certified_ub_num']}/{entry['certified_ub_den']})^2 "
            f"< (1280727/1000000)^2 < (1340925/1000000)^2 "
            f"(slack={delta_0 - two_sum_abs})"
        )


def verify_exact_certs(root: Path):
    cert_file = root / "certificates" / "exact_sos_certificates.json"
    data = json.loads(cert_file.read_text(encoding="utf-8"))
    print("[2/5] Verifying exact zero-float integer Fejer-Riesz SOS witnesses...")
    verify_witness("PrimaryWitness_g81", data["primary_witness"])
    verify_witness("CompactPrime_g73", data["compact_prime_witness"])
    verify_witness("DegreeOver100_g105", data["degree_over_100_witness"])
    return data


def _dense_newton_peak_sq(coeffs, grid_m: int = 8192) -> float:
    n = len(coeffs)
    r = exact_autocorr_int(coeffs)
    nz_lags = [(k, r[k]) for k in range(1, n) if r[k] != 0]
    best_val = 0.0
    best_th = 0.0
    for idx in range(grid_m + 1):
        th = math.pi * idx / grid_m
        val = r[0] + 2.0 * sum(rk * math.cos(k * th) for k, rk in nz_lags)
        if val > best_val:
            best_val = val
            best_th = th
    th = best_th
    for _ in range(15):
        fp = -2.0 * sum(k * rk * math.sin(k * th) for k, rk in nz_lags)
        fpp = -2.0 * sum(k * k * rk * math.cos(k * th) for k, rk in nz_lags)
        if abs(fpp) < 1e-15:
            break
        step = fp / fpp
        th -= step
        if abs(step) < 1e-14:
            break
    val = r[0] + 2.0 * sum(rk * math.cos(k * th) for k, rk in nz_lags)
    return max(best_val, val)


def verify_sweep_witnesses(root: Path, cert_data: dict):
    sweep_file = root / "certificates" / "sweep_witnesses.json"
    sdata = json.loads(sweep_file.read_text(encoding="utf-8"))
    curve = sdata["scaling_curve_71_lengths"]
    assert len(curve) == 71, f"Expected 71 scaling curve entries, got {len(curve)}"
    curve_by_n = {row["n"]: row for row in curve}
    assert len(curve_by_n) == len(curve), "Duplicate lengths N in scaling_curve_71_lengths"
    odd_lt_ea = [row["n"] for row in curve if row["n"] % 2 == 1 and row["n"] >= 73 and row["c_plus_best"] < 1.280727]
    assert odd_lt_ea == [73, 75, 81, 83, 85, 87, 105], f"Unexpected sub-1.280727 odd lengths: {odd_lt_ea}"

    witnesses = sdata["supplementary_computed_witnesses"]
    assert len(witnesses) >= 9, f"Expected >= 9 supplementary COMPUTED witnesses, got {len(witnesses)}"
    for w in witnesses:
        n = w["n"]
        coeffs = w["coeffs"]
        assert len(coeffs) == n, f"N={n}: coeffs length mismatch"
        assert all(isinstance(x, int) and x in (-1, 1) for x in coeffs), f"N={n}: non-Littlewood coefficient"
        if w["is_skew"]:
            assert is_odd_skew_symmetric(coeffs), f"N={n}: skew symmetry mismatch"
        psq = _dense_newton_peak_sq(coeffs)
        cp_exact = math.sqrt(psq / n)
        assert abs(cp_exact - w["c_plus_sqrtn"]) < 1e-8, (
            f"N={n}: peak mismatch recomputed={cp_exact:.12f} vs recorded={w['c_plus_sqrtn']:.12f}"
        )
        if "c_plus_sqrt71" in w and w["c_plus_sqrt71"] is not None:
            cp_71 = math.sqrt(psq / 71.0)
            assert abs(cp_71 - w["c_plus_sqrt71"]) < 1e-8, (
                f"N={n}: /sqrt(71) mismatch recomputed={cp_71:.12f} vs recorded={w['c_plus_sqrt71']:.12f}"
            )
        assert n in curve_by_n, f"N={n}: supplementary witness missing from scaling_curve_71_lengths"
        curve_cp = curve_by_n[n]["c_plus_best"]
        assert abs(curve_cp - w["c_plus_sqrtn"]) < 1e-12, (
            f"N={n}: scaling curve c_plus_best={curve_cp:.15f} contradicts witness c_plus_sqrtn={w['c_plus_sqrtn']:.15f}"
        )

    for key in ("primary_witness", "compact_prime_witness", "degree_over_100_witness"):
        e = cert_data[key]
        n = e["n"]
        assert n in curve_by_n, f"Exact witness {key} (N={n}) missing from scaling_curve_71_lengths"
        curve_cp = curve_by_n[n]["c_plus_best"]
        cert_ub = math.sqrt(e["K_bound"] / (n * (e["D"] ** 2)))
        assert curve_cp <= cert_ub, (
            f"Exact witness {key} (N={n}): scaling curve c_plus_best={curve_cp:.15f} exceeds certified bound {cert_ub:.15f}"
        )
        psq_exact = _dense_newton_peak_sq(e["coeffs"])
        cp_exact = math.sqrt(psq_exact / n)
        assert abs(curve_cp - cp_exact) < 1e-8, (
            f"Exact witness {key} (N={n}): scaling curve c_plus_best={curve_cp:.15f} vs peak={cp_exact:.15f}"
        )

    print(
        f"[3/5] SWEEP_WITNESSES_OK (71 scaling curve lengths, "
        f"{len(witnesses)}/{len(witnesses)} supplementary COMPUTED witnesses independently re-evaluated, "
        f"curve-vs-witness cross-check OK)"
    )


def verify_planted_python_controls(cert_data: dict):
    base = cert_data["primary_witness"]

    def make_non_littlewood(e):
        e["coeffs"][0] = 2

    def make_tightened_k(e):
        e["K_bound"] -= 2
        e["delta_0"] -= 2

    def make_perturbed_h(e):
        e["H_int"][0] += 1
        e["r_H"] = exact_autocorr_int(e["H_int"])
        e["delta_0"] = e["K_bound"] - (e["D"] ** 2) * e["r_c"][0] - e["r_H"][0]
        e["two_sum_abs_delta"] = 2 * sum(
            abs(-(e["D"] ** 2) * e["r_c"][k] - e["r_H"][k]) for k in range(1, e["n"])
        )

    def make_bad_rc(e):
        e["r_c"][2] += 1

    def make_forged_ub(e):
        e["certified_ub_num"] = 1266863  # True C+ = 1.266863005495... > 1.266863

    faults = [
        ("non_littlewood_coeff", make_non_littlewood, "non-Littlewood coefficient"),
        ("tightened_K_slack_neg1", make_tightened_k, "diagonal dominance failed"),
        ("perturbed_spectral_factor_H", make_perturbed_h, "diagonal dominance failed"),
        ("corrupted_autocorr_rc", make_bad_rc, "r_c mismatch"),
        ("forged_tighter_ub_1_266863", make_forged_ub, "benchmark ordering failed"),
    ]
    rejected = 0
    for name, mutator, expected_err in faults:
        mutated = copy.deepcopy(base)
        mutator(mutated)
        caught_msg = None
        try:
            verify_witness(f"PlantedFault_{name}", mutated, quiet=True)
        except AssertionError as exc:
            caught_msg = str(exc)
        assert caught_msg is not None, f"Planted Python fault {name} unexpectedly passed!"
        assert expected_err in caught_msg, (
            f"Planted Python fault {name} failed with unexpected error: {caught_msg!r} (expected {expected_err!r})"
        )
        rejected += 1
    print(f"[4/5] PLANTED_PYTHON_CONTROLS_REJECTED_OK ({rejected}/{len(faults)})")


def verify_lean(root: Path, lean_bin: str):
    lean_dir = root / "lean"
    print(f"[5/5] Verifying standalone zero-Mathlib Lean 4 modules with {lean_bin}...")
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        for fp in lean_dir.glob("*.lean"):
            shutil.copy2(fp, tmp_path / fp.name)

        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp_path)

        total_targets = 0
        total_planted = 0
        for mod_name, planted_file, targets in MAIN_MODULES:
            lean_file = tmp_path / f"{mod_name}.lean"
            olean_file = tmp_path / f"{mod_name}.olean"
            res = subprocess.run(
                [lean_bin, "-R", str(tmp_path), "-o", str(olean_file), str(lean_file)],
                cwd=str(tmp_path),
                env=env,
                capture_output=True,
                text=True,
            )
            assert res.returncode == 0, f"Lean compile failed for {mod_name}:\n{res.stdout}\n{res.stderr}"
            assert not res.stdout.strip() and not res.stderr.strip(), (
                f"Lean emitted warnings/output for {mod_name}:\n{res.stdout}\n{res.stderr}"
            )

            rep = subprocess.run(
                [lean_bin, "--run", str(tmp_path / "CheckReplay.lean"), mod_name] + targets,
                cwd=str(tmp_path),
                env=env,
                capture_output=True,
                text=True,
            )
            assert rep.returncode == 0, f"Kernel replay failed for {mod_name}:\n{rep.stdout}\n{rep.stderr}"
            assert "KERNEL_REPLAY_OK" in rep.stdout, f"Missing KERNEL_REPLAY_OK in output - {rep.stdout}"
            assert "Classical.choice" not in rep.stdout, f"Unexpected Classical.choice in {mod_name}:\n{rep.stdout}"
            assert "Quot.sound" not in rep.stdout, f"Unexpected Quot.sound in {mod_name}:\n{rep.stdout}"
            assert "sorryAx" not in rep.stdout, f"Unexpected sorryAx in {mod_name}:\n{rep.stdout}"

            decl_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("DECL_OK")]
            assert len(decl_lines) == len(targets), f"Expected {len(targets)} DECL_OK lines, got {len(decl_lines)}"
            axioms_seen = set()
            for dl in decl_lines:
                m = re.search(r"axioms=\[(.*)\]", dl)
                assert m is not None, f"Could not parse axioms from {dl}"
                raw = m.group(1).strip()
                if raw:
                    for ax in raw.split(","):
                        axioms_seen.add(ax.strip())
            assert axioms_seen.issubset({"propext"}), f"Unexpected axiom set {axioms_seen}"
            kr_line = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")][0]
            print(f"  {kr_line} axioms={sorted(axioms_seen)}")
            total_targets += len(targets)

            pf = subprocess.run(
                [lean_bin, "-R", str(tmp_path), str(tmp_path / planted_file)],
                cwd=str(tmp_path),
                env=env,
                capture_output=True,
                text=True,
            )
            assert pf.returncode != 0, f"Planted negative control {planted_file} unexpectedly succeeded!"
            pf_out = (pf.stdout + "\n" + pf.stderr)
            assert "Tactic `decide` proved that the proposition" in pf_out and "is false" in pf_out, (
                f"Planted negative control {planted_file} failed for unexpected reason -\n{pf_out}"
            )
            print(f"  PLANTED_NEGATIVE_CONTROL_REJECTED_OK {planted_file} (exit={pf.returncode}, decide refutation confirmed)")
            total_planted += 1

        print(
            f"  LEAN_ALL_MODULES_OK ({len(MAIN_MODULES)}/{len(MAIN_MODULES)} modules, "
            f"{total_targets}/{total_targets} targets, 0 Classical.choice, 0 Quot.sound, "
            f"{total_planted}/{total_planted} planted controls rejected)"
        )


def main():
    parser = argparse.ArgumentParser(description="Verify GCY-1 flat Littlewood bundle (gcy-p38-flat-littlewood-n81-v1)")
    parser.add_argument("--lean", default="lean", help="Path to lean 4.34.1 binary")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    verify_sha256(root)
    cert_data = verify_exact_certs(root)
    verify_sweep_witnesses(root, cert_data)
    verify_planted_python_controls(cert_data)
    verify_lean(root, _resolve_lean_bin(args.lean))
    print("ALL_BUNDLE_CHECKS_PASSED")


if __name__ == "__main__":
    main()
