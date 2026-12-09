#!/usr/bin/env python3
"""Standalone offline verifier for gcy-mlkem-family-v1.2.4 (ML-KEM-512, 768, C10C, 1024).

Runs in Python 3.11+ standard library only with ZERO_WRITE=1 on a temporary copy.
By default verifies 1-to-1 SHA256SUMS.txt integrity, all four pinned inner bundle
digests, and absence of symlinks or duplicate manifest entries.

Pass --run-all to unpack and execute all four inner bundles (768 replay, C10C cert,
1024 replay, and 512 dt-proof v1.2 CC BY 4.0), plus family-level arithmetic/interval
consistency checks (including verifying that <= 2^-138.0355 passes while
<= 2^-138.036 is rejected for the 512 adaptive bound), 512 --skip-cpp separation
checks, and production-path negative controls (routing 768 c1/c4/c5 and 512
NC5/NC6 through the actual production verification paths on temporary copies
without altering any sealed archive).
"""
from __future__ import annotations

import argparse
import hashlib
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

PINNED_INNER_ZIPS = {
    "gcy-mlkem768-dt-replay.zip": "f2345cffa1275259fe1612a76a712cef7e4b3ffb6eae8050576fd97993bea08f",
    "gcy-mlkem768-c10c-cert.zip": "9c4a840107c38ebc92ff792427e946932053d00323ece37872e374f23d6c7921",
    "gcy-mlkem1024-dt-replay.zip": "c767af305bd2e2b52b6c6281f98c9f4b4dff234a0d4b513f7fb701a0e3db34ac",
    "gcy-mlkem512-dt-proof-v1.2.zip": "fcaa5aa2a60b5948509c4ca79dec673584645aec9acf58841f71fda2f9a42d89",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def tree_sha256(root: pathlib.Path) -> str:
    entries = []
    for p in sorted(root.rglob("*"), key=lambda x: x.relative_to(root).as_posix()):
        if p.is_file() and "__pycache__" not in p.parts:
            rel = p.relative_to(root).as_posix()
            entries.append(f"{sha256_bytes(p.read_bytes())}  {rel}\n".encode("utf-8"))
    return hashlib.sha256(b"".join(entries)).hexdigest()


def verify_manifest_1to1(bundle_dir: pathlib.Path) -> dict[str, str]:
    for entry in bundle_dir.rglob("*"):
        if entry.is_symlink() or (not entry.is_file() and not entry.is_dir()):
            raise RuntimeError(f"FAIL_NON_REGULAR_ENTRY: {entry}")
    manifest_path = bundle_dir / "SHA256SUMS.txt"
    if manifest_path.is_symlink() or not manifest_path.is_file():
        raise RuntimeError("FAIL_MISSING_SHA256SUMS")
    listed: dict[str, str] = {}
    for raw in manifest_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or not re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]):
            raise RuntimeError(f"FAIL_MALFORMED_MANIFEST_LINE: {line[:80]}")
        digest, rel = parts
        if rel.startswith("./"):
            rel = rel[2:]
        if rel in listed:
            raise RuntimeError(f"FAIL_DUPLICATE_MANIFEST_ENTRY: {rel}")
        listed[rel] = digest.lower()
    present = {
        p.relative_to(bundle_dir).as_posix()
        for p in bundle_dir.rglob("*")
        if p.is_file()
        and p.relative_to(bundle_dir).as_posix() != "SHA256SUMS.txt"
        and "__pycache__" not in p.parts
    }
    if set(listed) != present:
        missing = sorted(set(listed) - present)
        extra = sorted(present - set(listed))
        raise RuntimeError(f"FAIL_MANIFEST_NOT_1_TO_1 missing={missing} extra={extra}")
    for rel, expected in sorted(listed.items()):
        got = sha256_bytes((bundle_dir / rel).read_bytes())
        if got != expected:
            raise RuntimeError(f"FAIL_SHA256_MISMATCH {rel}: expected={expected} got={got}")
    for zname, zsha in PINNED_INNER_ZIPS.items():
        if listed.get(zname) != zsha:
            raise RuntimeError(f"FAIL_PINNED_INNER_ZIP {zname}: expected={zsha} got={listed.get(zname)}")
    return listed


def reseal_dir_manifest(bundle_dir: pathlib.Path) -> None:
    lines = []
    for p in sorted(bundle_dir.rglob("*"), key=lambda x: x.relative_to(bundle_dir).as_posix()):
        if (
            p.is_file()
            and p.relative_to(bundle_dir).as_posix() != "SHA256SUMS.txt"
            and "__pycache__" not in p.parts
        ):
            rel = p.relative_to(bundle_dir).as_posix()
            lines.append(f"{sha256_bytes(p.read_bytes())}  {rel}\n")
    (bundle_dir / "SHA256SUMS.txt").write_text("".join(lines), encoding="utf-8", newline="\n")


def run_cmd(cmd: list[str], cwd: pathlib.Path, env: dict[str, str] | None = None) -> None:
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed (exit={proc.returncode}): {' '.join(cmd)}")


def expect_cmd_fail(
    label: str,
    cmd: list[str],
    cwd: pathlib.Path,
    expected_substr: str,
    env: dict[str, str] | None = None,
    *,
    require_controlled_nonzero: bool = False,
) -> None:
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode == 0:
        raise RuntimeError(f"Production negative control {label} exited 0 unexpectedly")
    if require_controlled_nonzero and proc.returncode < 0:
        raise RuntimeError(
            f"Production negative control {label} crashed/aborted via signal rc={proc.returncode} instead of controlled nonzero exit"
        )
    if expected_substr not in combined:
        raise RuntimeError(
            f"Production negative control {label} failed for wrong reason: expected {expected_substr!r}, got {combined.strip()[:300]!r}"
        )
    print(f"  PROD_CTRL_REJECTED {label}: rc={proc.returncode} matched={expected_substr!r}", flush=True)


def run_family_boundary_and_production_controls(
    tmp: pathlib.Path, d768: pathlib.Path, d512: pathlib.Path, cxx: str, ubsan: bool
) -> None:
    print("\n=== [5/5] ARITHMETIC CONSISTENCY CHECKS, SEPARATED CONTROLS & PRODUCTION GUARDS ===", flush=True)

    # 1. Arithmetic boundary checks on ML-KEM-512 adaptive & fixed bounds
    boundary_code = r"""
import fractions, json, pathlib, sys
sys.set_int_max_str_digits(0)
d512 = pathlib.Path(sys.argv[1])
sys.path.insert(0, str(d512 / "scripts"))
import verify_phases as vp, common

def parse_ball_exact(ball_str: str) -> tuple[fractions.Fraction, fractions.Fraction]:
    parts = ball_str.strip("[]").split("+/-")
    if len(parts) != 2:
        raise ValueError(f"Malformed interval string: {ball_str!r}")
    return fractions.Fraction(parts[0].strip()), fractions.Fraction(parts[1].strip())

def check_sealed_adaptive_ball(ball_str: str) -> None:
    mid, rad = parse_ball_exact(ball_str)
    lo_exp = mid - rad
    hi_exp = mid + rad
    if not (fractions.Fraction(1380355, 10000) < lo_exp and hi_exp < fractions.Fraction(138036, 1000)):
        raise RuntimeError(f"Sealed JSON P_adaptive_neglog2 endpoints outside (138.0355, 138.036): [{lo_exp}, {hi_exp}]")
    # Also enforce exact sealed midpoint/radius equality against pinned JSON interval [138.0355275389255234827 +/- 1.76e-20]
    expected_mid = fractions.Fraction("138.0355275389255234827")
    expected_rad = fractions.Fraction("1.76e-20")
    if mid != expected_mid or rad != expected_rad:
        raise RuntimeError(f"Sealed JSON interval mismatch: got {mid} +/- {rad}, expected {expected_mid} +/- {expected_rad}")

ctx = vp.verify_all_phases(d512 / "data", full_spectral=False)
p_adap_port = ctx["P_adaptive_hi"]
w1_hi = 1 + (common.Q - 1) * common.ceil_grid(ctx["delta_cert"] ** 128, 260)
t1_w8 = ctx["T1_hi"] * ((w1_hi ** 8 - 1) / (w1_hi ** 4 - 1))
delta_w8 = t1_w8 + ctx["T2_hi"] + ctx["T3_hi"] + ctx["T4_hi"] + ctx["p0_512"]
p_adap_w8_reconstruct = ctx["B0_graph_hi"] + ctx["B1_graph_hi"] + delta_w8
if not common.le_pow2_neg(p_adap_port, 1380355, 10000):
    raise RuntimeError("Portable W^4 P_adaptive failed <= 2^-138.0355")
if common.le_pow2_neg(p_adap_port, 138036, 1000):
    raise RuntimeError("Portable W^4 P_adaptive unexpectedly passed <= 2^-138.036")
if not common.le_pow2_neg(p_adap_w8_reconstruct, 1380355, 10000):
    raise RuntimeError("W^8 reconstruction with portable enclosures failed <= 2^-138.0355")
if common.le_pow2_neg(p_adap_w8_reconstruct, 138036, 1000):
    raise RuntimeError("W^8 reconstruction with portable enclosures unexpectedly passed <= 2^-138.036")
cert_json = json.loads((d512 / "data" / "mlkem512_dt_proof_cert.json").read_text(encoding="utf-8"))
check_sealed_adaptive_ball(cert_json["adaptive_corollary_b0_plus_b1"]["P_adaptive_neglog2"])
# Negative control: reject a truncated/mismatched midpoint or mismatched radius
for bad_ball in ("[138.0355275389255235 +/- 1.76e-20]", "[138.0355275389255234827 +/- 1.77e-20]"):
    try:
        check_sealed_adaptive_ball(bad_ball)
    except RuntimeError as exc:
        if "Sealed JSON interval mismatch" not in str(exc):
            raise
    else:
        raise RuntimeError(f"Mismatched sealed interval unexpectedly accepted: {bad_ball}")
if not common.le_pow2_neg(ctx["P_total_cert"], 138941, 1000):
    raise RuntimeError("Pinned fixed P_total failed <= 2^-138.941")
if common.le_pow2_neg(ctx["P_total_cert"], 13895, 100):
    raise RuntimeError("Pinned fixed P_total unexpectedly passed <= 2^-138.95")
print(
    "ARITH_BOUNDARY_PASS portable_w4<=2^-138.0355=True w8_reconstruct_portable_enclosures<=2^-138.0355=True "
    "sealed_json_w8_interval_in_(138.0355,138.036)=True all<=2^-138.036=False fixed<=2^-138.941=True fixed<=2^-138.95=False"
)
"""
    run_cmd([sys.executable, "-B", "-I", "-c", boundary_code, str(d512)], tmp)

    # 2. Production-path negative controls for 768 (c1, c4, c5)
    c1_dir = tmp / "prod_768_c1"
    shutil.copytree(d768, c1_dir)
    sfile = c1_dir / "data" / "dt768_summary.json"
    stxt = sfile.read_text(encoding="utf-8")
    sfile.write_text(stxt.replace("31565511365591025", "31565511365591026", 1), encoding="utf-8")
    expect_cmd_fail(
        "PROD_768_C1_STAGE0_DIGEST",
        [sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", "--exact-stdlib"],
        c1_dir,
        "SHA256 mismatch",
    )

    c4_dir = tmp / "prod_768_c4"
    shutil.copytree(d768, c4_dir)
    v768 = c4_dir / "scripts" / "verify_bundle.py"
    vtxt = v768.read_text(encoding="utf-8")
    if "du = du_error_counts(D_U)" not in vtxt:
        raise RuntimeError("Expected anchor not found in 768 verify_bundle.py for PROD_768_C4")
    v768.write_text(vtxt.replace("du = du_error_counts(D_U)", "du = du_error_counts(11)", 1), encoding="utf-8")
    reseal_dir_manifest(c4_dir)
    expect_cmd_fail(
        "PROD_768_C4_DU_11_IN_STAGE2",
        [sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", "--exact-stdlib"],
        c4_dir,
        "Unexpected d_u counts",
    )

    c5_dir = tmp / "prod_768_c5"
    shutil.copytree(d768, c5_dir)
    v768_5 = c5_dir / "scripts" / "verify_bundle.py"
    vtxt5 = v768_5.read_text(encoding="utf-8")
    anchor5 = "qz2, aq2 = build_primitive_via_t()"
    if anchor5 not in vtxt5:
        raise RuntimeError("Expected anchor not found in 768 verify_bundle.py for PROD_768_C5")
    v768_5.write_text(
        vtxt5.replace(anchor5, anchor5 + "\n    qz1.pop(next(iter(qz1)))\n    qz2.pop(next(iter(qz2)))", 1),
        encoding="utf-8",
    )
    reseal_dir_manifest(c5_dir)
    expect_cmd_fail(
        "PROD_768_C5_DROPPED_STATE_IN_STAGE2",
        [sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", "--exact-stdlib"],
        c5_dir,
        "Unexpected primitive size/den",
    )

    # 3. Production-path negative controls for 512 C++ phase_c3_full (NC5, NC6)
    san_flags = ["-fsanitize=undefined", "-fno-sanitize-recover=all", "-g"] if ubsan else []
    gmp_flags = os.environ.get("GMP_FLAGS", "").split()
    c3_src = (d512 / "cpp" / "phase_c3_full.cpp").read_text(encoding="utf-8")

    nc5_cpp = tmp / "prod_512_nc5.cpp"
    anchor_nc5 = "auto G = bareiss_gso(B, expected_det2);"
    if anchor_nc5 not in c3_src:
        raise RuntimeError("Expected anchor not found in 512 phase_c3_full.cpp for PROD_512_NC5")
    nc5_cpp.write_text(c3_src.replace(anchor_nc5, anchor_nc5 + "\n            B[0][5] += 1;", 1), encoding="utf-8")
    nc5_bin = tmp / "prod_512_nc5"
    run_cmd([cxx, "-O3", "-std=c++17", *san_flags, *gmp_flags, str(nc5_cpp), "-lgmpxx", "-lgmp", "-pthread", "-o", str(nc5_bin)], tmp)
    expect_cmd_fail(
        "PROD_512_NC5_BASIS_ROW_IN_PHASE_C3",
        [str(nc5_bin), "--D", "2942489", "--spot-only"],
        tmp,
        "basis row not in L_T",
        require_controlled_nonzero=True,
    )

    nc6_cpp = tmp / "prod_512_nc6.cpp"
    anchor_nc6 = "lll_std(B);"
    if anchor_nc6 not in c3_src:
        raise RuntimeError("Expected anchor not found in 512 phase_c3_full.cpp for PROD_512_NC6")
    nc6_cpp.write_text(
        c3_src.replace(anchor_nc6, anchor_nc6 + "\n            for (int c = 0; c < DIM; ++c) B[4][c] *= 2;", 1),
        encoding="utf-8",
    )
    nc6_bin = tmp / "prod_512_nc6"
    run_cmd([cxx, "-O3", "-std=c++17", *san_flags, *gmp_flags, str(nc6_cpp), "-lgmpxx", "-lgmp", "-pthread", "-o", str(nc6_bin)], tmp)
    expect_cmd_fail(
        "PROD_512_NC6_SUBLATTICE_DET_IN_PHASE_C3",
        [str(nc6_bin), "--D", "2942489", "--spot-only"],
        tmp,
        "determinant mismatch: basis does not span L_T",
        require_controlled_nonzero=True,
    )

    # 4. Verify 512 --skip-cpp runs NC1-NC4 and explicitly reports C++ controls SKIPPED, and rejects --skip-cpp --regenerate
    skip_proc = subprocess.run(
        [sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", "--skip-cpp"],
        cwd=str(d512),
        capture_output=True,
        text=True,
    )
    if skip_proc.returncode != 0 or "num_controls=4/4 cpp_controls=SKIPPED" not in skip_proc.stdout:
        raise RuntimeError(f"512 --skip-cpp check failed: rc={skip_proc.returncode} out={skip_proc.stdout[-400:]}")
    print("  SKIP_CPP_SEPARATION_PASS: num_controls=4/4 cpp_controls=SKIPPED", flush=True)
    expect_cmd_fail(
        "PROD_512_SKIP_CPP_WITH_REGENERATE_REJECTED",
        [sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", "--skip-cpp", "--regenerate"],
        d512,
        "Cannot combine --skip-cpp with --regenerate",
        require_controlled_nonzero=True,
    )
    print("CONTROLS_SUMMARY num_controls=4/4 cpp_controls=2/2 e2e_tamper=3/3 prod_controls=6/6", flush=True)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify gcy-mlkem-family-v1.2.4 offline (all 4 inner bundles + family controls).")
    parser.add_argument(
        "--run-all",
        action="store_true",
        help="Unpack and execute all 4 inner bundles (768, C10C, 1024, 512) plus consistency & production-path controls.",
    )
    parser.add_argument(
        "--anc",
        type=pathlib.Path,
        default=None,
        help="Optional path to unpacked Duriez-Tommasini V8 anc/ directory (checked on 768, C10C, 1024).",
    )
    parser.add_argument(
        "--threads",
        type=int,
        default=min(12, os.cpu_count() or 8),
        help="Thread count for C10C and 512 C++ verifiers (default min(12, cpu_count)).",
    )
    parser.add_argument(
        "--cxx",
        type=str,
        default="g++",
        help="C++ compiler for C10C and 512 verifiers (e.g. g++, g++-13, clang++-18).",
    )
    parser.add_argument(
        "--ubsan",
        action="store_true",
        help="Enable UBSan (-fsanitize=undefined -fno-sanitize-recover=all) on shipped-cert paths (does not force C10C regeneration).",
    )
    parser.add_argument(
        "--regenerate-c10c",
        action="store_true",
        help="Regenerate 768 C10C certificate from scratch and require byte parity with shipped SHA-256 0ff8fc6b...7566 (Linux x86-64 reference build).",
    )
    parser.add_argument(
        "--full-spectral-512",
        action="store_true",
        help="Also run full 3,328-mode pure-stdlib spectral audit inside ML-KEM-512.",
    )
    parser.add_argument(
        "--regenerate-512",
        action="store_true",
        help="Also run full 83,392-orbit C10D regeneration + byte-parity check inside ML-KEM-512.",
    )
    args = parser.parse_args()

    bundle_root = pathlib.Path(__file__).resolve().parent
    before_tree = tree_sha256(bundle_root)

    with tempfile.TemporaryDirectory(prefix="gcy_mlkem_family_") as tmp_str:
        tmp = pathlib.Path(tmp_str)
        checked_copy = tmp / "bundle"
        shutil.copytree(bundle_root, checked_copy, symlinks=True)
        listed = verify_manifest_1to1(checked_copy)
        print(f"STAGE0_FAMILY_MANIFEST_OK files={len(listed)} inner_zips=4/4", flush=True)

        if args.run_all:
            anc_args = ["--anc", str(args.anc.resolve())] if args.anc else []

            print("\n=== [1/4] ML-KEM-768 REPLAY + E2E TAMPER ===", flush=True)
            with zipfile.ZipFile(checked_copy / "gcy-mlkem768-dt-replay.zip") as zf:
                zf.extractall(tmp / "r768")
            d768 = tmp / "r768" / "gcy-mlkem768-dt-replay"
            run_cmd([sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", "--exact-stdlib", *anc_args], d768)
            run_cmd([sys.executable, "-B", "-I", "scripts/test_e2e_manifest_tamper.py"], d768)

            print("\n=== [2/4] C10C CERTIFICATE VERIFIER ===", flush=True)
            with zipfile.ZipFile(checked_copy / "gcy-mlkem768-c10c-cert.zip") as zf:
                zf.extractall(tmp / "c10c")
            dc10c = tmp / "c10c" / "gcy-mlkem768-c10c-cert"
            env_c10c = dict(os.environ)
            env_c10c["CXX"] = args.cxx
            if args.ubsan:
                env_c10c["C10C_UBSAN"] = "1"
            if args.regenerate_c10c:
                env_c10c["C10C_REGENERATE"] = "1"
            c10c_cmd = ["bash", "scripts/verify_c10c_cert.sh", str(args.threads)]
            if args.anc:
                c10c_cmd.append(str(args.anc.resolve()))
            try:
                run_cmd(c10c_cmd, dc10c, env=env_c10c)
            except RuntimeError as exc:
                if args.regenerate_c10c:
                    print(
                        "NOTE (--regenerate-c10c): Byte-identical C10C regeneration "
                        "(expected SHA-256 0ff8fc6b0a1f2c44e60ffbeb4b51952dacbd48f89da29fbf9bbf74140b1a7566) "
                        "targets the reference Linux x86-64 build; precision and -ffp-contract differ on macOS ARM64.",
                        flush=True,
                    )
                raise

            print("\n=== [3/4] ML-KEM-1024 REPLAY + E2E TAMPER ===", flush=True)
            with zipfile.ZipFile(checked_copy / "gcy-mlkem1024-dt-replay.zip") as zf:
                zf.extractall(tmp / "r1024")
            d1024 = tmp / "r1024" / "gcy-mlkem1024-dt-replay"
            run_cmd([sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", *anc_args], d1024)
            run_cmd([sys.executable, "-B", "-I", "scripts/test_e2e_manifest_tamper.py"], d1024)

            print("\n=== [4/4] ML-KEM-512 DT PROOF v1.2 (CC BY 4.0) + E2E TAMPER ===", flush=True)
            if args.anc:
                print(
                    "NOTE (--anc): V8 capsule anc/ checks apply to 768, C10C, and 1024; "
                    "512 uses independent CBD_3 C10C/C10D certificates and pinned FIPS 203/q/zeta constants.",
                    flush=True,
                )
            with zipfile.ZipFile(checked_copy / "gcy-mlkem512-dt-proof-v1.2.zip") as zf:
                zf.extractall(tmp / "r512")
            d512 = tmp / "r512" / "gcy-mlkem512-dt-proof-v1.2"
            env_512 = dict(os.environ)
            env_512["CXX"] = args.cxx
            if args.ubsan:
                env_512["MLKEM512_UBSAN"] = "1"
            cmd_512 = [sys.executable, "-B", "-I", "-O", "scripts/verify_bundle.py", "--threads", str(args.threads)]
            if args.full_spectral_512:
                cmd_512.append("--full-spectral")
            if args.regenerate_512:
                cmd_512.append("--regenerate")
            run_cmd(cmd_512, d512, env=env_512)
            run_cmd([sys.executable, "-B", "-I", "scripts/test_e2e_manifest_tamper.py"], d512)

            run_family_boundary_and_production_controls(tmp, d768, d512, args.cxx, args.ubsan)

    after_tree = tree_sha256(bundle_root)
    if before_tree != after_tree:
        raise RuntimeError(f"FAIL_ZERO_WRITE before={before_tree} after={after_tree}")
    print(f"\nPASS_GCY_MLKEM_FAMILY_V1_2_4 zero_write=1 inner_bundles=4/4 tree_sha={after_tree}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
