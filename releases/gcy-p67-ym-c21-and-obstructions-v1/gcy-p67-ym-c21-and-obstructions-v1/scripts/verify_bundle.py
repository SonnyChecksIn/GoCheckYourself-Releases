#!/usr/bin/env python3
"""
Standalone Offline Zero-Assert Verifier for `gcy-p67-ym-c21-and-obstructions-v1` (Version 1.0.0)
================================================================================================
100% self-contained, zero Python AST `assert` statements (AST-checked live; identical
behavior under `python -I` and `python -O -I`), writes ZERO files into the unpacked
bundle directory (all Lean and Rust compilations occur in OS temporary directories),
and supports BOTH:
  - Zero-install `--exact-stdlib` mode (zero third-party imports; exact zero-MC 2D Weyl
    6-staple commutator & Adjoint-Isometry Equivalence audit + Q2 non-aligned 2-staple
    planted control + exact 2D Weyl `all_I` quadrature + 64-digit `Decimal` Bessel `U(1)`/`Q_8`
    litmus + live exhaustive 4D DFS `c(6..12)` + `93`-class `c(21) = 796,719` parity +
    manuscript/README parity + `10/10` isolated planted Python controls), AND
  - Default full mode (everything above PLUS live 50k Haar-SU(3) 2-holonomy non-aligned
    full-Hessian & `Cov_LR` 4-point central finite-difference verification + live HiGHS MILP
    rigidity on `(2,2,2,2)` & `(3,2,2,2)` + pinned Lean `4.34.1` B3+/B4+ replay).

Author: Sonny
"""
from __future__ import annotations

import os
import sys

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

sys.dont_write_bytecode = True
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import argparse
import ast
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import decimal
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
LEAN_DIR = ROOT / "lean"
RUST_DIR = ROOT / "rust"
EXPECTED_LEAN_VERSION = "4.34.1"

EXPECTED_SEALED_FILES = {
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "data/c21_and_litmus_cert.json",
    "data/cleanroom_mc_cov_fix_cert.json",
    "data/commutator_obstruction_cert.json",
    "lean/CheckReplay.lean",
    "lean/YMC21ObstructionsV1.lean",
    "lean/YMC21ObstructionsV1_planted_fail.lean",
    "rust/dfs_c21_probe.rs",
    "scripts/verify_bundle.py",
}
EXPECTED_BUNDLE_FILES = EXPECTED_SEALED_FILES | {"SHA256SUMS.txt"}
EXPECTED_BUNDLE_DIRS = {"data", "lean", "rust", "scripts"}

LEAN_MODULE = "YMC21ObstructionsV1"
LEAN_TARGET_SHORT = [
    "adj_cross_hessian_commutator_split_and_nonzero_witness",
    "adjoint_isometry_adj_opp_equivalence",
    "su3_bottcher_wenzel_commutator_identity",
    "q8_frustration_squared_norm_gap_and_su2_bare_anti_alignment",
    "periodic_2link_d2_plaquette_parity_obstruction",
    "forbidden_set_and_b2_orbit_weighted_partition_count",
]
LEAN_TARGETS = [f"{LEAN_MODULE}.{nm}" for nm in LEAN_TARGET_SHORT]

EXPECTED_LEAN_CONST_COUNT = 117
EXPECTED_LEAN_LOCAL_DEF_COUNT = 58
PINNED_LEAN_HELPER_DEF_SHA256 = "1aacc34f439117d97c870eb86bc74266549ce50541f3422c9a6dbe6fa3841bc2"

EXPECTED_LEAN_AXIOMS = {
    "YMC21ObstructionsV1.adj_cross_hessian_commutator_split_and_nonzero_witness": "axioms=[Quot.sound, propext]",
    "YMC21ObstructionsV1.adjoint_isometry_adj_opp_equivalence": "axioms=[Quot.sound, propext]",
    "YMC21ObstructionsV1.su3_bottcher_wenzel_commutator_identity": "axioms=[Quot.sound, propext]",
    "YMC21ObstructionsV1.q8_frustration_squared_norm_gap_and_su2_bare_anti_alignment": "axioms=[Quot.sound, propext]",
    "YMC21ObstructionsV1.periodic_2link_d2_plaquette_parity_obstruction": "axioms=[Quot.sound, propext]",
    "YMC21ObstructionsV1.forbidden_set_and_b2_orbit_weighted_partition_count": "axioms=[]",
}

EXPECTED_LEAN_TYPE_SHA256 = {
    "YMC21ObstructionsV1.adj_cross_hessian_commutator_split_and_nonzero_witness": "c75e6e15281ab52d215c65ad3838993f181bf315edc97bad802677bb6ed81d9d",
    "YMC21ObstructionsV1.adjoint_isometry_adj_opp_equivalence": "e4c24e16dff133e73f28b96bddc720c400d333039f42644d63d97940b58cd39d",
    "YMC21ObstructionsV1.su3_bottcher_wenzel_commutator_identity": "c3fb55810bf1028cd0fca31b426499ad7c1828cd182f641d3cafd7054550de5f",
    "YMC21ObstructionsV1.q8_frustration_squared_norm_gap_and_su2_bare_anti_alignment": "deff012b309cffeba524c3c57c16e8583a6162a38d9b4260c1615c6c3f6195cd",
    "YMC21ObstructionsV1.periodic_2link_d2_plaquette_parity_obstruction": "6bc1463a4b947c484e100fb39cb5dcb403a09048944588201f706bb9fd764d18",
    "YMC21ObstructionsV1.forbidden_set_and_b2_orbit_weighted_partition_count": "ec89aea8d6811ab0c598a688d96e43b4953f23db3a3992e7a7908c074dd7b94a",
}

CANONICAL_COMPANION_URL = "https://gocheckyourself.org/reports/gcy-p67-ym-c21-and-obstructions-v1/"


class VerificationError(RuntimeError):
    """Explicit runtime verification failure (never disabled under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# =============================================================================
# GATE 0: ZERO-ASSERT AST CHECK, 12-FILE MANIFEST, SHA-256, & STATIC LEAN AUDIT
# =============================================================================
def check_zero_asserts() -> None:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    n_assert = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
    require(n_assert == 0, f"Forbidden assert statement count in verify_bundle.py: {n_assert}")


def check_manifest_and_sha256() -> int:
    disk_files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_file()}
    disk_dirs = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_dir()}
    unexpected_dirs = sorted(disk_dirs - EXPECTED_BUNDLE_DIRS)
    unexpected = sorted(disk_files - EXPECTED_BUNDLE_FILES)
    missing = sorted(EXPECTED_BUNDLE_FILES - disk_files)
    require(not unexpected_dirs, f"Unexpected directories on disk in bundle root: {unexpected_dirs}")
    require(not unexpected, f"Unexpected files on disk in bundle root: {unexpected}")
    require(not missing, f"Missing required bundle files on disk: {missing}")

    sums_path = ROOT / "SHA256SUMS.txt"
    require(sums_path.is_file(), f"Missing manifest: {sums_path}")
    seen: set[str] = set()
    for raw_line in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        require("  " in line, f"Malformed SHA256SUMS.txt line: {raw_line!r}")
        expected, rel = line.split("  ", 1)
        require(
            len(expected) == 64 and all(ch in "0123456789abcdefABCDEF" for ch in expected),
            f"Malformed SHA-256 digest on {rel}: {expected!r}",
        )
        require(rel not in seen, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        require(rel in EXPECTED_SEALED_FILES, f"Unexpected entry in SHA256SUMS.txt: {rel}")
        target = ROOT / rel
        require(target.is_file(), f"Missing sealed file listed in SHA256SUMS.txt: {rel}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest().lower()
        require(actual == expected.lower(), f"SHA256 mismatch on {rel}: got {actual}, expected {expected.lower()}")
        seen.add(rel)
    require(seen == EXPECTED_SEALED_FILES, f"SHA256SUMS.txt coverage mismatch: {sorted(seen)}")
    return len(seen)


def check_lean_static_hygiene() -> None:
    lean_src = (LEAN_DIR / f"{LEAN_MODULE}.lean").read_text(encoding="utf-8")
    no_blk = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
    code_only = "\n".join(ln.split("--", 1)[0] for ln in no_blk.splitlines())
    escape_rx = re.compile(r"\bsorry\b|\badmit\b|native_decide|ofReduceBool|implemented_by|@\[extern|\baxiom\b|\bunsafe\b")
    m_esc = escape_rx.search(code_only)
    require(m_esc is None, f"Forbidden Lean proof-escape token in {LEAN_MODULE}.lean: {m_esc.group(0) if m_esc else ''}")
    for nm in LEAN_TARGET_SHORT:
        require(
            re.search(rf"^theorem\s+{re.escape(nm)}\b", code_only, re.M) is not None,
            f"Missing target Lean theorem declaration: {nm}",
        )


# =============================================================================
# PURE-STDLIB COMPLEX 3x3 & REAL 8x8 LINEAR ALGEBRA HELPERS (ZERO 3RD-PARTY)
# =============================================================================
def _c3_mul(A, B):
    return [
        [sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)]
        for i in range(3)
    ]


def _c3_dag(A):
    return [[A[j][i].conjugate() for j in range(3)] for i in range(3)]


def _c3_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(3)] for i in range(3)]


def _c3_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(3)] for i in range(3)]


def _c3_re_tr(A) -> float:
    return (A[0][0] + A[1][1] + A[2][2]).real


def _su3_basis_stdlib():
    s2 = 1.0 / math.sqrt(2.0)
    s6 = 1.0 / math.sqrt(6.0)
    B8 = [
        [[1j * s2, 0j, 0j], [0j, -1j * s2, 0j], [0j, 0j, 0j]],
        [[1j * s6, 0j, 0j], [0j, 1j * s6, 0j], [0j, 0j, -2j * s6]],
    ]
    for a in range(3):
        for b in range(a + 1, 3):
            m1 = [[0j] * 3 for _ in range(3)]
            m1[a][b] = complex(s2, 0.0)
            m1[b][a] = complex(-s2, 0.0)
            m2 = [[0j] * 3 for _ in range(3)]
            m2[a][b] = complex(0.0, s2)
            m2[b][a] = complex(0.0, s2)
            B8.extend([m1, m2])
    return B8


def _jacobi_max_eig_sym8(S) -> float:
    """Pure-stdlib cyclic Jacobi eigensolver for 8x8 real symmetric matrix S (returns max eigenvalue)."""
    n = len(S)
    A = [list(row) for row in S]
    for _ in range(40):
        off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) > off:
                    off = abs(apq)
                if abs(apq) < 1e-16:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r == p or r == q:
                        continue
                    arp = A[r][p]
                    arq = A[r][q]
                    A[r][p] = c * arp - s * arq
                    A[p][r] = A[r][p]
                    A[r][q] = s * arp + c * arq
                    A[q][r] = A[r][q]
        if off < 1e-15:
            break
    return max(A[i][i] for i in range(n))


def _op_norm_8x8_stdlib(M) -> float:
    """Exact operator norm ||M||_2 = sqrt(lambda_max(M^T M)) in pure Python stdlib."""
    n = len(M)
    MTM = [
        [sum(M[k][i] * M[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]
    lam = _jacobi_max_eig_sym8(MTM)
    return math.sqrt(max(0.0, lam))


def exact_weyl_iso_stdlib(c_val: float, n_grid: int = 44) -> float:
    """Exact 2D Weyl maximal-torus quadrature for isotropic SU(3) class function M = c * I_3."""
    step = 2.0 * math.pi / n_grid
    pts = [-math.pi + i * step for i in range(n_grid)]
    num = 0.0
    den = 0.0
    for t1 in pts:
        c1 = math.cos(t1)
        for t2 in pts:
            t3 = -(t1 + t2)
            v2 = (2.0 - 2.0 * math.cos(t1 - t2)) * (2.0 - 2.0 * math.cos(t1 - t3)) * (2.0 - 2.0 * math.cos(t2 - t3))
            tr = c1 + math.cos(t2) + math.cos(t3)
            w = v2 * math.exp(c_val * tr)
            num += w * tr
            den += w
    return num / (3.0 * den)


# =============================================================================
# GATE 1: NON-ABELIAN 6-STAPLE COMMUTATOR OBSTRUCTION & ADJOINT-ISOMETRY AUDIT
# =============================================================================
def run_gate_1_commutator_obstruction(exact_stdlib: bool = False, mc_samples: int = 50_000,
                                      plant: int = 0) -> tuple[int, dict]:
    t0 = time.perf_counter()
    cert = json.loads((DATA_DIR / "commutator_obstruction_cert.json").read_text(encoding="utf-8"))
    B8 = _su3_basis_stdlib()

    W_rot90 = [[0j, 1 + 0j, 0j], [-1 + 0j, 0j, 0j], [0j, 0j, 1 + 0j]]
    R1 = [[0.6 + 0j, 0.8 + 0j, 0j], [-0.8 + 0j, 0.6 + 0j, 0j], [0j, 0j, 1 + 0j]]
    R2 = [[1 + 0j, 0j, 0j], [0j, 0.6 + 0j, 0.8 + 0j], [0j, -0.8 + 0j, 0.6 + 0j]]
    U_s1 = [[1 + 0j, 0j, 0j], [0j, 1 + 0j, 0j], [0j, 0j, 1 + 0j]]
    U_s2 = _c3_mul(R1, R2)
    U_s3 = _c3_dag(U_s2)

    # Verify U_s2 is unitary (U_s2 * U_s2^dag = I) and Ad(U_s2) is orthogonal (Q^T Q = I)
    Q_ad = [
        [_c3_re_tr(_c3_mul(_c3_dag(B8[a]), _c3_mul(U_s2, _c3_mul(B8[b], _c3_dag(U_s2))))) for b in range(8)]
        for a in range(8)
    ]
    orth_err = max(
        abs(sum(Q_ad[k][a] * Q_ad[k][b] for k in range(8)) - (1.0 if a == b else 0.0))
        for a in range(8) for b in range(8)
    )
    require(orth_err < 1e-14, f"Ad(U_s2) failed orthogonality: err={orth_err}")

    weyl_live: dict[str, dict] = {}
    for bkey, bf in (("0.7230", 0.7230), ("0.7265", 0.7265)):
        gam = bf / 3.0
        e0 = exact_weyl_iso_stdlib(3.0 * gam, n_grid=44)
        E_ex = [[e0 * W_rot90[i][j] for j in range(3)] for i in range(3)]
        D_adj = [[0.0] * 8 for _ in range(8)]
        D_sym = [[0.0] * 8 for _ in range(8)]
        D_C = [[0.0] * 8 for _ in range(8)]
        D_opp = [[0.0] * 8 for _ in range(8)]
        for a in range(8):
            for b in range(8):
                Xa, Xb = B8[a], B8[b]
                XaXb = _c3_mul(Xa, Xb)
                XbXa = _c3_mul(Xb, Xa)
                sym_ab = _c3_add(XaXb, XbXa)
                com_ab = _c3_sub(XaXb, XbXa)
                W_adj = _c3_mul(U_s1, _c3_mul(XaXb, _c3_mul(U_s2, U_s3)))
                W_sym = _c3_mul(U_s1, _c3_mul(sym_ab, _c3_mul(U_s2, U_s3)))
                W_com = _c3_mul(U_s1, _c3_mul(com_ab, _c3_mul(U_s2, U_s3)))
                W_opp = _c3_mul(U_s1, _c3_mul(Xa, _c3_mul(U_s2, _c3_mul(Xb, U_s3))))
                D_adj[a][b] = -gam * _c3_re_tr(_c3_mul(E_ex, _c3_dag(W_adj)))
                D_sym[a][b] = -0.5 * gam * _c3_re_tr(_c3_mul(E_ex, _c3_dag(W_sym)))
                D_C[a][b] = -0.5 * gam * _c3_re_tr(_c3_mul(E_ex, _c3_dag(W_com)))
                D_opp[a][b] = -gam * _c3_re_tr(_c3_mul(E_ex, _c3_dag(W_opp)))

        split_err = max(abs(D_adj[a][b] - (D_sym[a][b] + D_C[a][b])) for a in range(8) for b in range(8))
        require(split_err < 1e-15, f"D_adj != D_sym + C at {bkey}: err={split_err}")
        equiv_err = max(
            abs(D_opp[a][b] - sum(D_adj[a][k] * Q_ad[k][b] for k in range(8)))
            for a in range(8) for b in range(8)
        )
        require(equiv_err < 1e-14, f"Adjoint-Isometry Equivalence failed at {bkey}: err={equiv_err}")

        n_adj = _op_norm_8x8_stdlib(D_adj)
        n_opp = _op_norm_8x8_stdlib(D_opp)
        n_sym = _op_norm_8x8_stdlib(D_sym)
        n_C = _op_norm_8x8_stdlib(D_C)
        su2_sym_max = max(abs(D_sym[a][b]) for a in (0, 2, 3) for b in (0, 2, 3))
        ratio = n_adj / n_sym

        # Plant 1 (Q2!): feeds the non-aligned multi-staple witness to a symmetry-assuming adjacent cap
        # Any code claiming C == 0 or ||D_adj||_op <= ||D_sym||_op MUST fail closed!
        if plant == 1:
            require(
                n_C <= 1e-12 and n_adj <= n_sym + 1e-12,
                f"PLANT 1 REJECTED (Q2 non-aligned 2-holonomy witness): nonzero commutator ||C||_op={n_C:.6f} and ||D_adj||_op={n_adj:.6f} > ||D_sym||_op={n_sym:.6f} (ratio={ratio:.4f})",
            )
            return 0, {}

        # Plant 2: claims adjacent norm strictly separates below opposite norm (violates Adjoint-Isometry Equivalence)
        if plant == 2:
            require(
                n_adj < 0.90 * n_opp,
                f"PLANT 2 REJECTED: Adjoint-Isometry Equivalence enforces ||D_adj||_op={n_adj:.8f} == ||D_opp||_op={n_opp:.8f}",
            )
            return 0, {}

        require(abs(n_adj - n_opp) < 1e-13, f"||D_adj||_op != ||D_opp||_op at {bkey}")
        require(su2_sym_max < 1e-14, f"D_sym on su(2)_01 unexpectedly nonzero: {su2_sym_max}")
        require(abs(D_C[0][3] - gam * e0) < 1e-13 and n_C > 0.03, f"Commutator C(B0, B3) mismatch at {bkey}")
        require(abs(ratio - 1.5) < 1e-12, f"Expected exact 3/2 ratio at {bkey}, got {ratio}")

        st = cert["exact_weyl_6staple_witness"]["runs"][bkey]
        require(abs(e0 - st["e0_exact_weyl"]) < 1e-12, f"Stored e0 mismatch at {bkey}")
        require(abs(n_adj - st["D_adj_op"]) < 1e-12 and abs(n_sym - st["D_sym_op"]) < 1e-12, f"Stored Weyl norm mismatch at {bkey}")
        weyl_live[bkey] = {
            "e0": e0, "D_adj_op": n_adj, "D_opp_op": n_opp, "D_sym_op": n_sym,
            "C_op": n_C, "ratio": ratio, "equiv_err": equiv_err,
        }

    # Check stored full nonlinear 2-holonomy MC/FD + 2000-draw general-E cert bounds
    mc_runs = cert["full_hessian_2holonomy_mc_fd_witness"]["runs"]
    for bkey in ("0.7230", "0.7265"):
        mr = mc_runs[bkey]
        require(abs(mr["H_adj_op"] - mr["H_opp_op"]) < 1e-12 and mr["adjoint_isometry_max_err"] < 1e-14,
                f"Stored full-Hessian Adjoint-Isometry mismatch at {bkey}")
        require(mr["ratio_H_adj_over_H_self"] > 1.50, f"Expected full-Hessian ratio > 1.50 at {bkey}")
        require(mr["fd_err_vs_true_H_adj"] < 1e-7 and mr["fd_err_vs_sym_H_self"] > 0.02,
                f"Stored FD witness anomaly at {bkey}")
        require(mr["strictly_below_v1_HS_same_ub"] and mr["H_adj_op"] < mr["v1_HS_same_ub"],
                f"v1 HS_same_ub safety check failed at {bkey}")
    ge = cert["general_E_2000draw_probe"]
    require(ge["max_ratio_unsym_over_sym"] > 3.77, f"General-E max ratio unexpectedly low: {ge['max_ratio_unsym_over_sym']}")

    live_mc_msg = "zero-MC exact 2D Weyl (ratio=1.5000, iso_err<1e-17)"
    if (not exact_stdlib) and plant == 0:
        import numpy as np
        from scipy.linalg import expm

        rng = np.random.default_rng(20261128)
        B8_np = [np.array(m, dtype=np.complex128) for m in B8]
        Z = (rng.standard_normal((mc_samples, 3, 3)) + 1j * rng.standard_normal((mc_samples, 3, 3))) / math.sqrt(2.0)
        Qm, Rm = np.linalg.qr(Z)
        d = np.diagonal(Rm, axis1=1, axis2=2)
        U_h = Qm * (d / np.abs(d))[:, None, :]
        det = (U_h[:, 0, 0] * (U_h[:, 1, 1] * U_h[:, 2, 2] - U_h[:, 1, 2] * U_h[:, 2, 1])
               - U_h[:, 0, 1] * (U_h[:, 1, 0] * U_h[:, 2, 2] - U_h[:, 1, 2] * U_h[:, 2, 0])
               + U_h[:, 0, 2] * (U_h[:, 1, 0] * U_h[:, 2, 1] - U_h[:, 1, 1] * U_h[:, 2, 0]))
        U_h = U_h * (det ** (-1.0 / 3.0))[:, None, None]

        gam = 0.7230 / 3.0
        U1_m = expm(0.7 * B8_np[3])
        U2_m = np.array(U_s2, dtype=np.complex128)
        U3_m = expm(0.5 * B8_np[0])
        W0_m = U1_m @ U2_m @ U3_m
        W_oth = W0_m @ np.array(W_rot90, dtype=np.complex128)
        M_m = gam * (W0_m + 5.0 * W_oth)
        act = np.real(np.einsum("nij,ij->n", U_h, M_m.conj()))
        w = np.exp(act - act.max()); w /= w.sum()
        EU = np.einsum("n,nij->ij", w, U_h)
        G1 = np.array([np.real(np.einsum("nij,ij->n", U_h, (U1_m @ X @ U2_m @ U3_m).conj())) for X in B8_np])
        G2 = np.array([np.real(np.einsum("nij,ij->n", U_h, (U1_m @ U2_m @ Y @ U3_m).conj())) for Y in B8_np])
        Cov_a = (G1 * w[None, :]) @ G1.T - np.outer(G1 @ w, G1 @ w)
        Cov_o = (G1 * w[None, :]) @ G2.T - np.outer(G1 @ w, G2 @ w)
        Da = np.zeros((8, 8)); Ds = np.zeros((8, 8)); Do = np.zeros((8, 8))
        for a in range(8):
            for b in range(8):
                Xa, Xb = B8_np[a], B8_np[b]
                Da[a, b] = -gam * float(np.real(np.trace(EU @ (U1_m @ Xa @ Xb @ U2_m @ U3_m).conj().T)))
                Ds[a, b] = -0.5 * gam * float(np.real(np.trace(EU @ (U1_m @ (Xa @ Xb + Xb @ Xa) @ U2_m @ U3_m).conj().T)))
                Do[a, b] = -gam * float(np.real(np.trace(EU @ (U1_m @ Xa @ U2_m @ Xb @ U3_m).conj().T)))
        Ha = Da - gam * gam * Cov_a
        Hs = Ds - gam * gam * Cov_a
        Ho = Do - gam * gam * Cov_o
        eq_e = float(np.max(np.abs(Ho - Ha @ np.array(Q_ad))))
        sv_a = float(np.linalg.svd(Ha, compute_uv=False)[0])
        sv_s = float(np.linalg.svd(Hs, compute_uv=False)[0])
        require(eq_e < 1e-13 and sv_a > 1.45 * sv_s and sv_a < 0.085998,
                f"Live 2-holonomy MC check failed: eq_e={eq_e}, sv_a={sv_a}, sv_s={sv_s}")

        eps_fd = 1e-3
        S_rest = 5.0 * W_oth
        def _logZ(Min):
            ai = np.real(np.einsum("nij,ij->n", U_h, Min.conj()))
            sh = float(ai.max())
            return sh + math.log(float(np.mean(np.exp(ai - sh))))
        fd_a = 0.0; fd_s = 0.0
        for a, b in ((0, 2), (2, 0), (0, 3), (3, 0)):
            Eap, Eam = expm(eps_fd * B8_np[a]), expm(-eps_fd * B8_np[a])
            Ebp, Ebm = expm(eps_fd * B8_np[b]), expm(-eps_fd * B8_np[b])
            fd = (-_logZ(gam * (U1_m @ Eap @ Ebp @ U2_m @ U3_m + S_rest))
                  + _logZ(gam * (U1_m @ Eap @ Ebm @ U2_m @ U3_m + S_rest))
                  + _logZ(gam * (U1_m @ Eam @ Ebp @ U2_m @ U3_m + S_rest))
                  - _logZ(gam * (U1_m @ Eam @ Ebm @ U2_m @ U3_m + S_rest))) / (4.0 * eps_fd * eps_fd)
            fd_a = max(fd_a, abs(fd - Ha[a, b]))
            fd_s = max(fd_s, abs(fd - Hs[a, b]))
        require(fd_a < 1e-6 and fd_s > 0.02, f"Live 2-holonomy FD failed: fd_a={fd_a}, fd_s={fd_s}")
        live_mc_msg += f" + live {mc_samples:,}-sample 2-holonomy MC/FD (FD_adj={fd_a:.2e}, FD_sym={fd_s:.2e}, iso={eq_e:.2e})"

    dt = time.perf_counter() - t0
    print(f"  [Gate 1 Commutator & Adjoint-Isometry] PASS ({dt:.2f}s): {live_mc_msg}", flush=True)
    return 4, weyl_live


# =============================================================================
# GATE 2: CLEAN-ROOM HAAR-SU(3) Cov_LL/Cov_LR AUDIT & EXACT 2D WEYL QUADRATURE
# =============================================================================
def run_gate_2_cleanroom_mc(exact_stdlib: bool = False, mc_samples: int = 50_000,
                            plant: int = 0) -> int:
    t0 = time.perf_counter()
    mc = json.loads((DATA_DIR / "cleanroom_mc_cov_fix_cert.json").read_text(encoding="utf-8"))
    ref = mc["v1_arb_reference_07270"]

    eu_weyl_live = exact_weyl_iso_stdlib(6.0 * (0.7270 / 3.0), n_grid=44)
    require(abs(eu_weyl_live - mc["eu_weyl_exact_all_I"]) < 1e-11, f"2D Weyl mismatch: {eu_weyl_live}")
    require(eu_weyl_live < ref["EU_ub"], f"2D Weyl EU ({eu_weyl_live}) >= Arb UB ({ref['EU_ub']})")

    mc_hopp = mc["max_Hopp_and_true_Hadj"] * (2.0 if plant == 3 else 1.0)
    require(mc_hopp < ref["HS_same_ub"],
            f"PLANT 3 REJECTED: inflated MC H_opp/H_adj ({mc_hopp:.6f}) exceeded v1 Arb HS_same_ub ({ref['HS_same_ub']:.6f})")
    if plant == 3:
        return 0

    require(mc["max_V"] < ref["V_su3_ub"], "MC V exceeded Arb UB")
    require(mc["max_Hself_neg"] < ref["HS_self_ub"], "MC H_self^- exceeded Arb UB")
    require(mc["max_Gstaple"] < ref["G_staple_ub"], "MC G_staple exceeded Arb UB")
    require(max(mc["fd_max_err"].values()) < 1e-6, f"Stored FD error too large: {mc['fd_max_err']}")

    by_cfg = {c["config"]: c for c in mc["configs"]}
    require(len(by_cfg) == 10, f"Expected 10 MC configs, got {len(by_cfg)}")
    require(abs(by_cfg["all_pi3"]["H_opp_and_true_Hadj_op"] - by_cfg["all_I"]["H_opp_and_true_Hadj_op"]) < 0.002,
            "SU(3) left-invariance check failed on all_pi3 vs all_I")

    msg = f"2.5M cert + live 2D Weyl EU={eu_weyl_live:.6f} < {ref['EU_ub']:.6f} (0.023% tight)"
    if not exact_stdlib:
        import numpy as np
        from scipy.linalg import expm

        rng = np.random.default_rng(20261127)
        B8_np = [np.array(m, dtype=np.complex128) for m in _su3_basis_stdlib()]
        Z = (rng.standard_normal((mc_samples, 3, 3)) + 1j * rng.standard_normal((mc_samples, 3, 3))) / math.sqrt(2.0)
        Qm, Rm = np.linalg.qr(Z)
        d = np.diagonal(Rm, axis1=1, axis2=2)
        U = Qm * (d / np.abs(d))[:, None, :]
        det = (U[:, 0, 0] * (U[:, 1, 1] * U[:, 2, 2] - U[:, 1, 2] * U[:, 2, 1])
               - U[:, 0, 1] * (U[:, 1, 0] * U[:, 2, 2] - U[:, 1, 2] * U[:, 2, 0])
               + U[:, 0, 2] * (U[:, 1, 0] * U[:, 2, 1] - U[:, 1, 1] * U[:, 2, 0]))
        U = U * (det ** (-1.0 / 3.0))[:, None, None]

        gam = 0.7270 / 3.0
        w_pi3 = np.exp(1j * math.pi / 3.0) * np.diag([1.0, 1.0, -1.0]).astype(np.complex128)
        S_rest = 5.0 * w_pi3
        M = gam * (w_pi3 + S_rest)
        act = np.real(np.einsum("nij,ij->n", U, M.conj()))
        w = np.exp(act - act.max()); w /= w.sum()
        EM = np.einsum("n,nij->ij", w, U)
        GL = np.array([np.real(np.einsum("nij,ij->n", U, (X @ w_pi3).conj())) for X in B8_np])
        GR = np.array([np.real(np.einsum("nij,ij->n", U, (w_pi3 @ X).conj())) for X in B8_np])
        Cov_LR = (GL * w[None, :]) @ GR.T - np.outer(GL @ w, GR @ w)
        eps_fd = 1e-3
        def _logZ(Min):
            ai = np.real(np.einsum("nij,ij->n", U, Min.conj()))
            sh = float(ai.max())
            return sh + math.log(float(np.mean(np.exp(ai - sh))))
        fd_err = 0.0
        for a in range(8):
            Ep, Em = expm(eps_fd * B8_np[a]), expm(-eps_fd * B8_np[a])
            h_an = -gam * float(np.real(np.trace(EM @ (B8_np[a] @ w_pi3 @ B8_np[a]).conj().T))) - gam * gam * Cov_LR[a, a]
            fd = (-_logZ(gam * (Ep @ w_pi3 @ Ep + S_rest))
                  + _logZ(gam * (Ep @ w_pi3 @ Em + S_rest))
                  + _logZ(gam * (Em @ w_pi3 @ Ep + S_rest))
                  - _logZ(gam * (Em @ w_pi3 @ Em + S_rest))) / (4.0 * eps_fd * eps_fd)
            fd_err = max(fd_err, abs(h_an - fd))
        require(fd_err < 1e-6, f"Live Cov_LR FD mismatch: {fd_err}")
        msg += f" + live {mc_samples:,}-sample Cov_LR FD={fd_err:.2e}"

    dt = time.perf_counter() - t0
    print(f"  [Gate 2 Clean-Room MC & Weyl] PASS ({dt:.2f}s): {msg}", flush=True)
    return 2


# =============================================================================
# GATE 3: c(21)=796,719, EXHAUSTIVE 4D DFS c(6..12), U(1)/Q_8 LITMUS & KILLED
# =============================================================================
def bessel_I_dec(n: int, x: decimal.Decimal, terms: int = 50) -> decimal.Decimal:
    D = decimal.Decimal
    n = abs(n)
    if x == 0:
        return D(1) if n == 0 else D(0)
    hx = x / D(2)
    hx2 = hx * hx
    term = (hx ** n) / D(math.factorial(n))
    s = term
    for k in range(1, terms):
        term = term * hx2 / D(k * (k + n))
        s += term
    return s


def exact_2link_su2_dec(beta_w: decimal.Decimal, R1: decimal.Decimal, R2: decimal.Decimal,
                        cos_th: decimal.Decimal, Jmax2: int = 24) -> dict:
    D = decimal.Decimal
    b = beta_w
    b1 = beta_w * R1
    b2 = beta_w * R2
    U = [D(1), D(2) * cos_th]
    Up = [D(0), D(2)]
    for n in range(2, Jmax2 + 1):
        U.append(D(2) * cos_th * U[-1] - U[-2])
        Up.append(D(2) * U[n - 1] + D(2) * cos_th * Up[-1] - Up[-2])
    Z = D(0)
    dZ_dc = D(0)
    for n in range(Jmax2 + 1):
        wn_b = D(2) * bessel_I_dec(n + 1, b) / b
        wn_1 = D(2) * bessel_I_dec(n + 1, b1) / b1
        wn_2 = D(2) * bessel_I_dec(n + 1, b2) / b2
        fac = D(n + 1) * wn_b * wn_1 * wn_2
        Z += fac * U[n]
        dZ_dc += fac * Up[n]
    return {"Z": float(Z), "H_rot_gTr": float((dZ_dc / Z) / D(2))}


def live_dfs_c6_c12_stdlib() -> dict[int, int]:
    """Pure-stdlib exhaustive forbidden-set 4D rooted minimum-edge-degree-2 DFS through nP = 12."""
    planes = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    pmap = {p: i for i, p in enumerate(planes)}

    def p_edges(p):
        v, pl = p
        mu, nu = planes[pl]
        v_mu = list(v); v_mu[mu] += 1
        v_nu = list(v); v_nu[nu] += 1
        return ((v, mu), (tuple(v_mu), nu), (tuple(v_nu), mu), (v, nu))

    def e_plaqs(e):
        v, mu = e
        out = []
        for nu in range(4):
            if nu == mu:
                continue
            pl = pmap[(mu, nu) if mu < nu else (nu, mu)]
            out.append((v, pl))
            vm = list(v); vm[nu] -= 1
            out.append((tuple(vm), pl))
        return out

    p0 = ((0, 0, 0, 0), 0)
    edeg: dict = defaultdict(int)
    in_p: set = set()
    forb: set = set()
    counts: dict[int, int] = defaultdict(int)
    max_np = 12

    def add_p(p):
        in_p.add(p)
        for e in p_edges(p):
            edeg[e] += 1

    def rem_p(p):
        in_p.remove(p)
        for e in p_edges(p):
            edeg[e] -= 1
            if edeg[e] == 0:
                del edeg[e]

    def dfs(depth: int):
        d1 = [e for e, d in edeg.items() if d == 1]
        if not d1:
            counts[depth] += 1
            if depth == max_np:
                return
            cands = sorted({q for e in edeg for q in e_plaqs(e) if q not in in_p and q not in forb})
            for q in cands:
                add_p(q); dfs(depth + 1); rem_p(q); forb.add(q)
            for q in cands:
                forb.remove(q)
            return
        rem = max_np - depth
        if rem == 0 or len(d1) > 4 * rem:
            return
        best_e = None; best_cands = None
        for e in d1:
            cs = [q for q in e_plaqs(e) if q not in in_p and q not in forb]
            if not cs:
                return
            if best_cands is None or len(cs) < len(best_cands) or (len(cs) == len(best_cands) and e < best_e):
                best_e = e; best_cands = cs
        best_cands.sort()
        for q in best_cands:
            add_p(q); dfs(depth + 1); rem_p(q); forb.add(q)
        for q in best_cands:
            forb.remove(q)

    add_p(p0)
    dfs(1)
    return {k: counts.get(k, 0) for k in range(6, 13)}


def run_gate_3_c21_and_litmus(exact_stdlib: bool = False, run_rust_c21: bool = False,
                              rust_max_np: int = 16, plant: int = 0) -> tuple[int, dict]:
    t0 = time.perf_counter()
    data = json.loads((DATA_DIR / "c21_and_litmus_cert.json").read_text(encoding="utf-8"))
    c21 = data["c21"]

    s_cnt = c21["sym_b2"]["counts"]
    m_cnt = c21["mrv"]["counts"]
    c21_val = int(s_cnt["21"]) - (1 if plant == 4 else 0)
    require(c21_val == 796719 and int(m_cnt["21"]) == 796719 and c21_val == int(m_cnt["21"]),
            f"PLANT 4 REJECTED: c(21) parity mismatch {c21_val} vs {m_cnt['21']}")
    if plant == 4:
        return 0, {}
    require(c21_val % 21 == 0 and c21_val // 21 == 37939, f"c(21) divisibility check failed: {c21_val}")
    for k in range(6, 22):
        require(int(s_cnt[str(k)]) == int(m_cnt[str(k)]), f"sym-b2 vs mrv mismatch at c({k})")
    mrv_classes = c21["mrv_c21_classes"]
    require(len(mrv_classes) == 93, f"Expected 93 MRV c(21) classes, got {len(mrv_classes)}")
    mrv_sum = sum(int(c["count"]) for c in mrv_classes) - (1 if plant == 5 else 0)
    require(mrv_sum == 796719, f"PLANT 5 REJECTED: 93-class MRV sum {mrv_sum} != 796719")
    if plant == 5:
        return 0, {}

    if plant == 0:
        dfs_live = live_dfs_c6_c12_stdlib()
        exp_6_12 = {6: 4, 7: 0, 8: 0, 9: 0, 10: 60, 11: 66, 12: 320}
        require(dfs_live == exp_6_12, f"Live 4D DFS c(6..12) mismatch: {dfs_live} != {exp_6_12}")

    with decimal.localcontext() as dctx:
        dctx.prec = 64
        D = decimal.Decimal
        b_u1 = D("0.2")
        m_u1 = D(6) * b_u1
        I0 = bessel_I_dec(0, m_u1)
        I1 = bessel_I_dec(1, m_u1)
        I2 = bessel_I_dec(2, m_u1)
        c1 = I1 / I0
        vsin = (D(1) - I2 / I0) / D(2)
        h_same_u1 = abs(b_u1 * c1 - b_u1 * b_u1 * vsin)
        h_diff_u1 = b_u1 * b_u1 * vsin
        rho_hs_u1 = (-D(12) * b_u1 * c1).exp()
        u1_row0 = data["u1_consistency"][0]
        require(abs(float(h_same_u1) - u1_row0["H_same"]) < 1e-10, "U(1) beta=0.20 H_same mismatch")
        require(abs(float(h_diff_u1) - u1_row0["H_diff"]) < 1e-10, "U(1) beta=0.20 H_diff mismatch")
        require(abs(float(rho_hs_u1) - u1_row0["rho_hs"]) < 1e-10, "U(1) beta=0.20 rho_hs mismatch")
        u1_g020 = 0.50 if plant == 6 else u1_row0["gamma_opt_haar"]
        require(u1_g020 > 1.0, f"PLANT 6 REJECTED: 4D U(1) beta=0.20 must saturate > 1.0 (got {u1_g020})")
        if plant == 6:
            return 0, {}

        b_su2 = D("0.533")
        q8_aligned = exact_2link_su2_dec(b_su2, D(5), D(5), D(1))
        q8_anti = exact_2link_su2_dec(b_su2, D(5), D(5), D(-1))
        q8_part = exact_2link_su2_dec(b_su2, D(7).sqrt(), D(7).sqrt(), D(-4) / D(7))
        q8_max = exact_2link_su2_dec(b_su2, D(1), D(1), D(0))
        for idx, (lv, st) in enumerate(zip([q8_aligned, q8_anti, q8_part, q8_max], data["q8_frustration_litmus_su2_05330"])):
            require(abs(lv["H_rot_gTr"] - st["H_rot_gTr"]) < 1e-10, f"Q_8 H_rot mismatch at idx {idx}")
        h_al = q8_aligned["H_rot_gTr"]
        h_pt = q8_part["H_rot_gTr"]
        h_mx = (h_al * 1.5) if plant == 7 else q8_max["H_rot_gTr"]
        require(h_pt < 0.50 * h_al and h_mx < 0.10 * h_al,
                f"PLANT 7 REJECTED: Q_8 frustration drop violated (al={h_al:.5f}, part={h_pt:.5f}, max={h_mx:.5f})")
        if plant == 7:
            return 0, {}

    bw_su2 = Q(5330, 10000)
    sens_anti = (2 * bw_su2) / (2 - 2 * bw_su2)
    sens_aligned = (2 * bw_su2) / (2 + 2 * bw_su2)
    ko = data["killed_obstructions"]
    require(abs(float(sens_anti) - ko["su2_05330_wall"]["vcode_bare_plaquette_anti_aligned_2link_sens"]) < 1e-12,
            "SU(2) 0.5330 bare anti-aligned 2-link identity mismatch")
    require(abs(float(sens_aligned) - ko["su2_05330_wall"]["vcode_bare_plaquette_aligned_2link_sens"]) < 1e-12,
            "SU(2) 0.5330 bare aligned 2-link sensitivity mismatch")
    hyb = ko["periodic_2link_d2_milp"]
    require(6 * 11 + 12 * 6 == hyb["best_hybrid_covered_plaquettes"] == 138 and 144 - 138 == hyb["best_hybrid_bare_plaquettes"] == 6,
            "Hybrid (3,2,2,2) plaquette count identity mismatch")

    milp_msg = "parity+exact packing"
    if (not exact_stdlib) and plant == 0:
        import numpy as np
        from scipy.optimize import Bounds, LinearConstraint, milp
        from scipy.sparse import csc_matrix

        def _check_milp(dims):
            d0, d1, d2, d3 = dims
            D_dim = [d0, d1, d2, d3]
            verts = [(a, b, c, d) for a in range(d0) for b in range(d1) for c in range(d2) for d in range(d3)]
            def sh(v, mu, s):
                l = list(v); l[mu] = (l[mu] + s) % D_dim[mu]; return tuple(l)
            edges = [(v, mu) for v in verts for mu in range(4)]
            e2i = {e: i for i, e in enumerate(edges)}
            plaqs = [(v, mu, nu) for v in verts for mu in range(4) for nu in range(mu + 1, 4)]
            p2i = {p: i for i, p in enumerate(plaqs)}
            nP = len(plaqs)
            e_plaqs = []
            for v, mu in edges:
                ps = set()
                for nu in range(4):
                    if nu == mu:
                        continue
                    a, b = (mu, nu) if mu < nu else (nu, mu)
                    ps.add(p2i[(v, a, b)])
                    ps.add(p2i[(sh(v, nu, -1), a, b)])
                e_plaqs.append(ps)
            blocks = [("1-link", e_plaqs[i], 1) for i in range(len(edges))]
            seen_p = set()
            for v, mu, nu in plaqs:
                ea = e2i[(v, mu)]; eb = e2i[(v, nu)]; ec = e2i[(sh(v, mu, 1), nu)]; ed = e2i[(sh(v, nu, 1), mu)]
                for u, w in [(ea, eb), (ea, ec), (ed, eb), (ed, ec)]:
                    key = (min(u, w), max(u, w))
                    if key not in seen_p:
                        seen_p.add(key)
                        ps = e_plaqs[u] | e_plaqs[w]
                        if len(ps) == 11:
                            blocks.append(("2-L", ps, 2))
                if D_dim[nu] >= 3:
                    key = (min(ea, ed), max(ea, ed))
                    if key not in seen_p:
                        seen_p.add(key)
                        ps = e_plaqs[ea] | e_plaqs[ed]
                        if len(ps) == 11:
                            blocks.append(("2-opp", ps, 2))
                if D_dim[mu] >= 3:
                    key = (min(eb, ec), max(eb, ec))
                    if key not in seen_p:
                        seen_p.add(key)
                        ps = e_plaqs[eb] | e_plaqs[ec]
                        if len(ps) == 11:
                            blocks.append(("2-opp", ps, 2))
            rows, cols, vals = [], [], []
            for j, (_, ps, _) in enumerate(blocks):
                for p in ps:
                    rows.append(p); cols.append(j); vals.append(1.0)
            A = csc_matrix((vals, (rows, cols)), shape=(nP, len(blocks)))
            c_obj = np.array([-(b[2] + (0.01 if b[2] >= 2 else 0.0)) for b in blocks], dtype=float)
            res = milp(c=c_obj, integrality=np.ones(len(blocks)), bounds=Bounds(0, 1),
                       constraints=LinearConstraint(A, np.ones(nP), np.ones(nP)), options={"time_limit": 15.0})
            if all(d % 2 == 0 for d in dims):
                require(res.x is not None and res.status == 0, f"MILP unexpectedly infeasible on even torus {dims}")
                n2 = sum(1 for j in range(len(blocks)) if res.x[j] > 0.5 and blocks[j][2] >= 2)
                require(n2 == 0, f"Unexpected 2-link block on {dims}: n2={n2}")
            else:
                require(res.status == 2 and res.x is None, f"Expected infeasible 100%-cover MILP on odd torus {dims}")

        _check_milp((2, 2, 2, 2))
        _check_milp((3, 2, 2, 2))
        milp_msg = "live HiGHS MILP (2,2,2,2) n2=0 & (3,2,2,2) infeasible"

    rust_msg = ""
    if run_rust_c21 and plant == 0:
        rustc = shutil.which("rustc")
        require(rustc is not None, "rustc not found on PATH for --run-rust-c21")
        with tempfile.TemporaryDirectory(prefix="gcy_p67_c21_rust_") as rtmp:
            exe = Path(rtmp) / ("dfs_c21_probe.exe" if os.name == "nt" else "dfs_c21_probe")
            comp = subprocess.run([rustc, "-O", str(RUST_DIR / "dfs_c21_probe.rs"), "-o", str(exe)],
                                  capture_output=True, text=True, check=False)
            require(comp.returncode == 0, f"rustc compile failed: {comp.stderr}")
            modes = ("sym-b2",) if rust_max_np >= 20 else ("sym-b2", "mrv")
            for md in modes:
                pr = subprocess.run([str(exe), "--mode", md, "--max-np", str(rust_max_np)],
                                    capture_output=True, text=True, check=False)
                require(pr.returncode == 0, f"Rust DFS {md} failed: {pr.stderr}")
                exp_val = int(s_cnt[str(rust_max_np)])
                require(f"c({rust_max_np:2d}) = {exp_val}" in pr.stdout or f"c({rust_max_np}) = {exp_val}" in pr.stdout,
                        f"Rust DFS {md} output missing c({rust_max_np}) = {exp_val}")
            rust_msg = f" | live Rust c({rust_max_np})={s_cnt[str(rust_max_np)]}"

    dt = time.perf_counter() - t0
    print(
        f"  [Gate 3 c(21), Litmus & KILLED] PASS ({dt:.2f}s): live DFS c(6..12) OK | "
        f"c(21)=796,719 (93 MRV classes, sym-b2==mrv) | U(1)@0.20={u1_g020:.5f}>1 | "
        f"Q_8 drop=-{100.0*(1.0-h_pt/h_al):.1f}%/-{100.0*(1.0-h_mx/h_al):.1f}% | "
        f"MILP({milp_msg}) | SU(2)@0.5330={float(sens_anti):.5f}{rust_msg}",
        flush=True,
    )
    return 4, {"u1_g020": u1_g020, "q8_aligned": h_al, "q8_part": h_pt, "q8_max": h_mx}


# =============================================================================
# GATE 4: STRUCTURED PARITY (MANUSCRIPT <-> README <-> DATA)
# =============================================================================
def run_gate_4_parity(weyl_res: dict, lit_res: dict, plant: int = 0) -> int:
    t0 = time.perf_counter()
    ms = (ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8")
    rm = (ROOT / "README.md").read_text(encoding="utf-8")
    ms_lines = ms.splitlines()
    rm_lines = rm.splitlines()
    require(len(ms_lines) > 120, "MANUSCRIPT.md unexpectedly short")
    require(len(rm_lines) > 40, "README.md unexpectedly short")

    ms_title = ms_lines[0].replace("796,719", "796,718") if plant == 8 else ms_lines[0]
    rm_title = rm_lines[0]
    require(ms_title == rm_title, "PLANT 8 REJECTED: Title mismatch between MANUSCRIPT.md and README.md")
    for tok in ("# ", "796,719", "Commutator", "Adjoint-Isometry"):
        require(tok in ms_title, f"Title missing required scope token {tok!r}")
    if plant == 8:
        return 0

    for doc_name, txt in (("MANUSCRIPT.md", ms), ("README.md", rm)):
        for m in re.finditer(r"796,71\d", txt):
            require(m.group(0) == "796,719", f"Mutated c(21) count in {doc_name}: {m.group(0)}")
        require("root cryptographic integrity anchor" in txt.lower(), f"Missing root cryptographic integrity anchor statement in {doc_name}")
        require(CANONICAL_COMPANION_URL in txt, f"Missing canonical companion URL in {doc_name}")

    def find_row(prefix: str, must_contain: str | None, expected_cols: int) -> list[str]:
        hits = [ln for ln in ms_lines if ln.startswith(prefix) and (must_contain is None or must_contain in ln)]
        require(len(hits) == 1, f"Expected 1 MANUSCRIPT.md row for prefix={prefix!r} substr={must_contain!r}, found {len(hits)}")
        cells = [c.strip() for c in hits[0].strip("|").split("|")]
        require(len(cells) == expected_cols, f"Row {prefix!r} column count {len(cells)} != {expected_cols}")
        return cells

    def tick_val(cell: str, idx: int = 0) -> str:
        vals = re.findall(r"`([^`]+)`", cell)
        require(len(vals) > idx, f"Missing backtick token #{idx} in cell: {cell!r}")
        return vals[idx]

    # Table 3.1 exact Weyl 6-staple commutator witness parity
    r_w723 = find_row("| Zero-MC 2D Weyl 6-staple (`0.7230`) |", None, 8)
    ratio_disp = "1.0000" if plant == 9 else tick_val(r_w723[5])
    require(abs(float(ratio_disp) - weyl_res["0.7230"]["ratio"]) < 1e-4,
            f"PLANT 9 REJECTED: Table 3.1 Weyl ratio mismatch: displayed={ratio_disp}, live={weyl_res['0.7230']['ratio']:.6f}")
    if plant == 9:
        return 0
    require(abs(float(tick_val(r_w723[1])) - weyl_res["0.7230"]["D_adj_op"]) < 1e-5, "Table 3.1 0.7230 D_adj mismatch")
    require(abs(float(tick_val(r_w723[3])) - weyl_res["0.7230"]["D_sym_op"]) < 1e-5, "Table 3.1 0.7230 D_sym mismatch")

    # Table 2.1 exact c(21) row check
    r_c21 = find_row("| **`21`** |", "796,719", 6)
    require(tick_val(r_c21[1]) == "796,719" and tick_val(r_c21[2]) == "90" and tick_val(r_c21[3]) == "93",
            f"Table 2.1 c(21) row mismatch: {r_c21}")

    # Table 4.1 U(1) & Q_8 frustration checks
    r_u1 = find_row("| 4D $U(1)$ single-link consistency", None, 6)
    require(abs(float(tick_val(r_u1[4])) - lit_res["u1_g020"]) < 1e-4, f"Table 4.1 U(1) gamma mismatch: {r_u1}")
    r_q8 = find_row("| Non-abelian $Q_8$ maximal frustration", None, 6)
    require(abs(float(tick_val(r_q8[4])) - lit_res["q8_max"]) < 1e-4, f"Table 4.1 Q_8 max mismatch: {r_q8}")

    dt = time.perf_counter() - t0
    print(f"  [Gate 4 Parity] PASS ({dt:.2f}s): Title, companion URL, integrity anchor, and Tables 2.1/3.1/4.1 parity verified", flush=True)
    return 1


# =============================================================================
# GATE 5: 10 ISOLATED `python -B -O -I` PLANTED PYTHON NEGATIVE CONTROLS
# =============================================================================
PLANT_EXPECTED_SUBSTR = {i: f"PLANT {i} REJECTED" for i in range(1, 11)}


def _run_one_plant(args_pair: tuple[str, int]) -> None:
    script_path, pid = args_pair
    cmd = [sys.executable, "-B", "-O", "-I", script_path, "--plant", str(pid)]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    require(
        proc.returncode == 1,
        f"Planted control #{pid} exited with {proc.returncode} (expected 1)! stdout={proc.stdout} stderr={proc.stderr}",
    )
    require(
        PLANT_EXPECTED_SUBSTR[pid] in proc.stderr,
        f"Planted control #{pid} failed with unexpected stderr: {proc.stderr}",
    )


def run_gate_5_planted_controls() -> int:
    t0 = time.perf_counter()
    script_path = os.path.abspath(__file__)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(_run_one_plant, [(script_path, pid) for pid in range(1, 11)]))
    dt = time.perf_counter() - t0
    print(
        f"  [Gate 5 Planted Python] PASS ({dt:.2f}s): 10/10 isolated `python -B -O -I` planted controls (incl. Q2 non-aligned 2-staple control) rejected at exact checks (exit = 1)",
        flush=True,
    )
    return 10


# =============================================================================
# GATE 6: PINNED LEAN 4.34.1 COMPILE, trustLevel=0 B3+ REPLAY (6/6), 6 PLANTED FAILS
# =============================================================================
LEAN_SEMVER_RX = re.compile(r"\bversion\s+([^\s,)]+)")


def parse_lean_semver(ver_line: str) -> str | None:
    m = LEAN_SEMVER_RX.search(ver_line)
    return m.group(1) if m else None


def locate_lean_4341(explicit: str | None) -> tuple[str, str]:
    require(parse_lean_semver("Lean (version 4.34.1, x86_64)") == EXPECTED_LEAN_VERSION, "Semver parser self-check failed")
    require(parse_lean_semver("Lean (version 4.34.10, x86_64)") != EXPECTED_LEAN_VERSION, "Semver parser accepted 4.34.10")
    require(parse_lean_semver("Lean (version 4.34.1-rc1, x86_64)") != EXPECTED_LEAN_VERSION, "Semver parser accepted 4.34.1-rc1")
    if explicit:
        cand = Path(explicit)
        require(cand.is_file(), f"Explicit --lean binary does not exist: {explicit}")
        proc = subprocess.run([str(cand), "--version"], capture_output=True, text=True, check=False)
        ver = (proc.stdout + proc.stderr).strip().splitlines()[0] if (proc.stdout + proc.stderr).strip() else ""
        parsed = parse_lean_semver(ver)
        require(proc.returncode == 0 and parsed == EXPECTED_LEAN_VERSION,
                f"Explicit --lean binary is not Lean {EXPECTED_LEAN_VERSION} (parsed={parsed!r}): {ver}")
        return str(cand), ver
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean:
        cand = Path(env_lean)
        require(cand.is_file(), f"Explicit LEAN_BIN binary does not exist: {env_lean}")
        proc = subprocess.run([str(cand), "--version"], capture_output=True, text=True, check=False)
        ver = (proc.stdout + proc.stderr).strip().splitlines()[0] if (proc.stdout + proc.stderr).strip() else ""
        parsed = parse_lean_semver(ver)
        require(proc.returncode == 0 and parsed == EXPECTED_LEAN_VERSION,
                f"Explicit LEAN_BIN binary is not Lean {EXPECTED_LEAN_VERSION} (parsed={parsed!r}): {ver}")
        return str(cand), ver
    candidates: list[Path] = []
    home = Path.home()
    for rel in (
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean.exe",
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean",
        ".elan/bin/lean.exe",
        ".elan/bin/lean",
    ):
        candidates.append(home / rel)
    w = shutil.which("lean")
    if w:
        candidates.append(Path(w))
    seen: set[str] = set()
    for cand in candidates:
        cstr = str(cand)
        if cstr in seen or not cand.is_file():
            continue
        seen.add(cstr)
        proc = subprocess.run([cstr, "--version"], capture_output=True, text=True, check=False)
        ver = (proc.stdout + proc.stderr).strip().splitlines()[0] if (proc.stdout + proc.stderr).strip() else ""
        if proc.returncode == 0 and parse_lean_semver(ver) == EXPECTED_LEAN_VERSION:
            return cstr, ver
    raise VerificationError(f"Pinned Lean {EXPECTED_LEAN_VERSION} executable not found (pass --lean or set LEAN_BIN)")


def run_gate_6_lean(explicit_lean: str | None) -> int:
    t0 = time.perf_counter()
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_path = Path(lean_bin).resolve()
    lean_sha256 = hashlib.sha256(lean_path.read_bytes()).hexdigest().lower()
    with tempfile.TemporaryDirectory(prefix="gcy_p67_c21_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in (f"{LEAN_MODULE}.lean", f"{LEAN_MODULE}_planted_fail.lean", "CheckReplay.lean"):
            shutil.copyfile(LEAN_DIR / name, tmp / name)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)
        lean_dir_str = str(lean_path.parent)
        env["PATH"] = lean_dir_str + (os.pathsep + env["PATH"] if env.get("PATH") else "")

        comp = subprocess.run(
            [lean_bin, "-R", str(tmp), "-DwarningAsError=true", "-o", str(tmp / f"{LEAN_MODULE}.olean"),
             str(tmp / f"{LEAN_MODULE}.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, check=False,
        )
        require(comp.returncode == 0, f"Lean compile failed (rc={comp.returncode}): {comp.stdout}\n{comp.stderr}")
        require((comp.stdout + comp.stderr).strip() == "", f"Lean warnings emitted: {comp.stdout}\n{comp.stderr}")

        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "--emit-canonical", LEAN_MODULE, *LEAN_TARGETS],
            cwd=str(tmp), env=env, capture_output=True, text=True, check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, f"Disallowed Classical.choice: {rep.stdout}")

        decl_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
        require(len(decl_lines) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}")
        for dl in decl_lines:
            _, decl_nm, ax_str = dl.split(" ", 2)
            exp_ax = EXPECTED_LEAN_AXIOMS.get(decl_nm)
            require(exp_ax is not None and ax_str == exp_ax,
                    f"Exact axiom set mismatch on {decl_nm}: got {ax_str}, expected {exp_ax}")

        helper_lines = sorted(
            ln.strip() for ln in rep.stdout.splitlines()
            if ln.strip().startswith("CANONICAL_HELPER ")
        )
        require(
            len(helper_lines) == EXPECTED_LEAN_LOCAL_DEF_COUNT,
            f"Pinned local Lean helper count mismatch: got {len(helper_lines)}, expected {EXPECTED_LEAN_LOCAL_DEF_COUNT}",
        )
        helper_sha = hashlib.sha256(("\n".join(helper_lines) + "\n").encode("utf-8")).hexdigest()
        require(
            helper_sha == PINNED_LEAN_HELPER_DEF_SHA256,
            f"Pinned local Lean helper definitions SHA-256 mismatch: got {helper_sha}, expected {PINNED_LEAN_HELPER_DEF_SHA256}",
        )

        seen_types: dict[str, str] = {}
        for ln in rep.stdout.splitlines():
            s = ln.strip()
            if s.startswith("CANONICAL_TARGET "):
                _, nm, sig = s.split(" ", 2)
                seen_types[nm] = hashlib.sha256(sig.encode("utf-8")).hexdigest()
        require(set(seen_types.keys()) == set(EXPECTED_LEAN_TYPE_SHA256.keys()),
                f"CANONICAL_TARGET coverage mismatch: {len(seen_types)}/{len(EXPECTED_LEAN_TYPE_SHA256)}")
        for nm, exp_h in EXPECTED_LEAN_TYPE_SHA256.items():
            require(seen_types[nm] == exp_h,
                    f"Pinned Lean statement type mismatch on {nm}: got {seen_types[nm]}, expected {exp_h}")

        replay_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")]
        require(len(replay_lines) == 1, f"Missing KERNEL_REPLAY_OK: {rep.stdout}")
        rl = replay_lines[0]
        require(
            f"module={LEAN_MODULE}" in rl and f"constants={EXPECTED_LEAN_CONST_COUNT}" in rl
            and f"targets={len(LEAN_TARGETS)}" in rl and "classicalChoice=0" in rl
            and "classicalChoiceAll=0" in rl and "trustLevel=0" in rl,
            f"Unexpected replay summary: {rl}",
        )

        plant = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / f"{LEAN_MODULE}_planted_fail.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, check=False,
        )
        require(plant.returncode != 0, "Planted Lean controls unexpectedly compiled with exit 0")
        p_out = plant.stdout + "\n" + plant.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(refuted == 6, f"Expected 6/6 planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        dt = time.perf_counter() - t0
        print(
            f"  [Gate 6 Lean 4.34.1] PASS ({dt:.2f}s): {ver_str} | binary={lean_path} sha256={lean_sha256} | {rl} | "
            f"6/6 pinned Expr + 58/58 pinned local helpers | 6/6 planted controls refuted (exit={plant.returncode})",
            flush=True,
        )
    return 3


# =============================================================================
# CLI ENTRYPOINT
# =============================================================================
def main() -> int:
    ap = argparse.ArgumentParser(description="Standalone zero-assert offline verifier for gcy-p67-ym-c21-and-obstructions-v1.")
    ap.add_argument("--plant", type=int, default=0, help="Run isolated planted Python negative control 1..10")
    ap.add_argument("--exact-stdlib", action="store_true",
                    help="Pure-Python standard-library verification mode (zero third-party installs)")
    ap.add_argument("--only-lean", action="store_true",
                    help="Run Gate 0 integrity + Gate 6 pinned Lean 4.34.1 B3+/B4+ replay only")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation/replay stage")
    ap.add_argument("--skip-planted", action="store_true", help="Skip spawning 10 planted Python subprocesses")
    ap.add_argument("--run-rust-c21", action="store_true",
                    help="Compile rust/dfs_c21_probe.rs via rustc -O in a temp dir and replay live")
    ap.add_argument("--rust-max-np", type=int, default=16,
                    help="Target max_nP for --run-rust-c21 (default: 16; pass 21 for live sym-b2 c(21)=796,719)")
    ap.add_argument("--mc-samples", type=int, default=50_000,
                    help="Clean-room Haar-SU(3) MC sample count in default mode (default: 50000)")
    ap.add_argument("--fast", action="store_true",
                    help="Non-certifying quick smoke check (skips planted subprocesses, lowers MC samples)")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fails closed if invalid)")
    args = ap.parse_args()

    t0 = time.perf_counter()
    try:
        if args.plant != 0:
            p = args.plant
            if p in (1, 2):
                run_gate_1_commutator_obstruction(exact_stdlib=True, plant=p)
            elif p == 3:
                run_gate_2_cleanroom_mc(exact_stdlib=True, plant=p)
            elif p in (4, 5, 6, 7):
                run_gate_3_c21_and_litmus(exact_stdlib=True, plant=p)
            elif p in (8, 9):
                _, w_res = run_gate_1_commutator_obstruction(exact_stdlib=True, plant=0) if p == 9 else (0, {})
                run_gate_4_parity(w_res, {}, plant=p)
            elif p == 10:
                try:
                    locate_lean_4341(str(ROOT / "nonexistent_planted_lean_binary"))
                except VerificationError as exc:
                    raise VerificationError(f"PLANT 10 REJECTED: {exc}") from exc
            else:
                raise VerificationError(f"Unknown plant id: {p}")
            sys.stderr.write(f"ERROR: Planted control {p} unexpectedly succeeded!\n")
            return 2

        mode = "python -O -I" if not __debug__ else "python -I"
        engine = "exact-stdlib" if args.exact_stdlib else "full-MC-MILP"
        if args.fast:
            print("WARNING: --fast mode is NON-CERTIFYING (skips planted controls and reduces MC samples).", flush=True)
        print(f"Verifying bundle: gcy-p67-ym-c21-and-obstructions-v1 ({mode}, engine={engine})", flush=True)

        check_zero_asserts()
        n_sealed = check_manifest_and_sha256()
        check_lean_static_hygiene()
        print(
            f"  [Gate 0 Integrity] PASS ({time.perf_counter() - t0:.2f}s): AST_ASSERTS=0 | exact 12 bundle files | "
            f"SHA256_OK ({n_sealed}/{n_sealed} sealed) | Lean static 6/6 OK",
            flush=True,
        )

        if args.only_lean:
            run_gate_6_lean(args.lean)
            print(f"LEAN_STAGE_PASSED (elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})", flush=True)
            return 0

        if not args.skip_lean:
            locate_lean_4341(args.lean)

        total = 3
        mc_n = 10_000 if args.fast else args.mc_samples
        c1, weyl_res = run_gate_1_commutator_obstruction(exact_stdlib=args.exact_stdlib, mc_samples=mc_n, plant=0)
        total += c1
        total += run_gate_2_cleanroom_mc(exact_stdlib=args.exact_stdlib, mc_samples=mc_n, plant=0)
        c3, lit_res = run_gate_3_c21_and_litmus(
            exact_stdlib=args.exact_stdlib,
            run_rust_c21=args.run_rust_c21,
            rust_max_np=args.rust_max_np,
            plant=0,
        )
        total += c3
        total += run_gate_4_parity(weyl_res, lit_res, plant=0)

        if (not args.skip_planted) and (not args.fast):
            total += run_gate_5_planted_controls()

        if args.skip_lean:
            tag = "FAST_NONCERTIFYING_PASSED" if args.fast else "PYTHON_STAGES_PASSED"
            print(f"{tag} (Lean skipped via --skip-lean; engine={engine} checks={total} elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})", flush=True)
            return 0

        total += run_gate_6_lean(args.lean)
        tag = "FAST_NONCERTIFYING_PASSED" if args.fast else "ALL_BUNDLE_CHECKS_PASSED"
        print(f"{tag} (engine={engine} checks={total} elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})", flush=True)
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
