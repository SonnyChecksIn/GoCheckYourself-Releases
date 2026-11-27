#!/usr/bin/env python3
"""
verify_suite.py
Standalone, zero-assert Python independent verification suite for
`gcy-p35-covering-arrays-can4-v1`.

Author: Sonny

Verifies directly against the sealed Lean 4 source files, archived certificates,
pinned ca-tools index CSV, manuscript, and README:
  1. Part A (GF(2^12) DQI Reversible MBUC Inverter):
     - Parses all 6 forward stages (694 gates: 66 Toffolis + 628 CNOTs) and the
       94-block reverse MBUC netlist (64 CNOTs, 30 HMR, 219 CZ, 6 Z, 0 Toffolis)
       directly from `lean/QuantumDQIGF212Inverter.lean`.
     - Verifies basis-change matrices (`mPolyToTowerCols`, `mTowerToPolyCols`),
       exact ring isomorphism to GF(2)[a]/(a^12+a^6+a^4+a+1) (`0x1053`) on all
       4,096 elements and all 144 basis products, and linear basis-change CNOT counts.
     - Replays all 4,096 inputs bit-by-bit (0 -> 0, x * inv(x) = 1 in BOTH tower
       and polynomial bases, inputs intact, 0 dirty ancillas, 0 phase errors).
     - Runs 3 real planted Python negative controls (dropped Toffoli, dirty ancilla,
       corrupted MBUC CZ phase polynomial) and confirms all 3 are caught.
  2. Part B (Strength-4 Binary Covering Arrays CAN(4, k, 2)):
     - Parses all 5 Lean showcase arrays and the 15-array frontier ledger from
       `lean/CoveringArrayCAN4Cert.lean`, verifying 100% of 1,985 showcase
       four-tuples and exact 5,599,451,567 four-subset volume.
     - Independently recomputes ALL live-table and external inherited-width upper
       bounds across all 77 covered widths directly from
       `certificates/can4/pinned_ca_table_t4v2_index.csv` and checks exact parity
       against `manifest.json` and `CoveringArrayCAN4Cert.lean`.
     - Verifies all 15 archived full-width maximal covering arrays (`k = 200..382`):
       exact SHA-256, dimensions, binary validity, 12-column Lean/file parity for
       `k206-N145`, `k348-N170`, `k382-N174`, AND BY DEFAULT exhaustively checks
       EVERY C(k, 4) four-subset across ALL 15 / 15 archived arrays
       (`5,599,451,567` four-subsets) using a multi-process bit-packed uint64
       vectorized NumPy verifier (with automatic pure-Python fallback if NumPy is
       absent, or `--quick` for flagship-only replay).
     - Verifies exact manuscript-table and headline-number parity across BOTH
       `COVERING-ARRAYS-CAN4-AND-DQI-CERTIFIED.md` and `README.md`.
     - Runs 2 real planted Python negative controls (1-bit flip in `CA(24; 4, 12, 2)`
       and archived 1-bit flipped `k348-N170_one_flip.txt` control at 0-based
       (row 55, col 10), confirming exact hole (1, 4, 6, 10) : `1000`).
  3. Part C (Anti-Spoofing Harness Self-Test):
     - Runs the Gate 3 synthetic hygiene-leak catch self-test (>= 3 hits).

Zero assert statements (safe under `python -O -I`); zero network access.
"""

from __future__ import annotations

import os

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
import csv
import hashlib
import itertools
import json
import math
import random
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Dict, List, Optional, Tuple

sys.dont_write_bytecode = True
SCRIPT_DIR = Path(__file__).resolve().parent
BUNDLE_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import anti_spoof_harness as ash  # noqa: E402
from anti_spoof_harness import VerificationError, require  # noqa: E402

try:
    import numpy as np  # type: ignore

    HAS_NUMPY = True
except Exception:
    np = None  # type: ignore
    HAS_NUMPY = False


# ============================================================================
# Part A: Independent GF(2^12) Composite-Tower & 66-Toffoli Netlist Replay
# ============================================================================

POLY_MOD_12 = 0x1053


def poly12_mul(a: int, b: int) -> int:
    raw = 0
    for i in range(12):
        if (b >> i) & 1:
            raw ^= a << i
    for k in range(22, 11, -1):
        if (raw >> k) & 1:
            raw ^= POLY_MOD_12 << (k - 12)
    return raw & 0xFFF


def gf4_mul(a: int, b: int) -> int:
    a0, a1 = a & 1, (a >> 1) & 1
    b0, b1 = b & 1, (b >> 1) & 1
    p0 = a0 & b0
    p1 = a1 & b1
    p2 = (a0 ^ a1) & (b0 ^ b1)
    return (p0 ^ p1) | ((p2 ^ p0) << 1)


def gf4_scale_u(a: int) -> int:
    a0, a1 = a & 1, (a >> 1) & 1
    return a1 | ((a0 ^ a1) << 1)


def gf64_mul(a: int, b: int) -> int:
    a0, a1, a2 = a & 3, (a >> 2) & 3, (a >> 4) & 3
    b0, b1, b2 = b & 3, (b >> 2) & 3, (b >> 4) & 3
    d0 = gf4_mul(a0, b0)
    d1 = gf4_mul(a0, b1) ^ gf4_mul(a1, b0)
    d2 = gf4_mul(a0, b2) ^ gf4_mul(a1, b1) ^ gf4_mul(a2, b0)
    d3 = gf4_mul(a1, b2) ^ gf4_mul(a2, b1)
    d4 = gf4_mul(a2, b2)
    return (d0 ^ d3) | ((d1 ^ d3 ^ d4) << 2) | ((d2 ^ d4) << 4)


def gf64_scale_u(x: int) -> int:
    return (
        gf4_scale_u(x & 3)
        | (gf4_scale_u((x >> 2) & 3) << 2)
        | (gf4_scale_u((x >> 4) & 3) << 4)
    )


def tower12_mul(a: int, b: int) -> int:
    a0, a1 = a & 0x3F, (a >> 6) & 0x3F
    b0, b1 = b & 0x3F, (b >> 6) & 0x3F
    p0 = gf64_mul(a0, b0)
    p1 = gf64_mul(a1, b1)
    p2 = gf64_mul(a0 ^ a1, b0 ^ b1)
    return (p0 ^ gf64_scale_u(p1)) | ((p2 ^ p0) << 6)


def parse_dqi_lean_netlist(lean_path: Path):
    txt = lean_path.read_text(encoding="utf-8")

    def extract_block(name: str) -> str:
        m = re.search(rf"def\s+{name}\s*:\s*[^=]+:=\s*\[(.*?)\n\]", txt, re.S)
        require(m is not None, f"Could not parse block {name} from {lean_path}")
        return m.group(1)

    stage_names = [
        "stage1Norm15T",
        "stage2M3_6T",
        "stage3M3Inv3T",
        "stage4NInv12T",
        "stage5aSpInvLo15T",
        "stage5bSpInvHi15T",
    ]
    fwd_ops: List[Tuple] = []
    stage_toffolis: List[int] = []
    for sname in stage_names:
        blk = extract_block(sname)
        t_cnt = 0
        for line in blk.splitlines():
            line = line.strip().rstrip(",")
            if not line:
                continue
            m_cx = re.match(r"^\.cx\s+(\d+)\s+(\d+)$", line)
            m_ccx = re.match(r"^\.ccx\s+(\d+)\s+(\d+)\s+(\d+)$", line)
            if m_cx:
                fwd_ops.append(("cx", int(m_cx.group(1)), int(m_cx.group(2))))
            elif m_ccx:
                fwd_ops.append(("ccx", int(m_ccx.group(1)), int(m_ccx.group(2)), int(m_ccx.group(3))))
                t_cnt += 1
            else:
                raise VerificationError(f"Unrecognized forward gate line: {line!r}")
        stage_toffolis.append(t_cnt)

    rev_blk = extract_block("reverseMBUC0TNetlist")
    rev_ops: List[Tuple] = []
    for line in rev_blk.splitlines():
        line = line.strip().rstrip(",")
        if not line:
            continue
        m_cx = re.match(r"^\.cx\s+(\d+)\s+(\d+)$", line)
        m_hmr = re.match(r"^\.hmr\s+(\d+)\s+\[(.*?)\]\s+\[(.*?)\]$", line)
        if m_cx:
            rev_ops.append(("cx", int(m_cx.group(1)), int(m_cx.group(2))))
        elif m_hmr:
            q = int(m_hmr.group(1))
            zs = [int(x) for x in re.findall(r"\d+", m_hmr.group(2))]
            czs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m_hmr.group(3))]
            rev_ops.append(("hmr", q, zs, czs))
        else:
            raise VerificationError(f"Unrecognized reverse op line: {line!r}")

    m_p2t = re.search(r"def\s+mPolyToTowerCols\s*:\s*List Nat\s*:=\s*\[(.*?)\]", txt)
    m_t2p = re.search(r"def\s+mTowerToPolyCols\s*:\s*List Nat\s*:=\s*\[(.*?)\]", txt)
    require(m_p2t is not None and m_t2p is not None, "Missing basis-change matrices in Lean file")
    p2t = [int(x) for x in re.findall(r"\d+", m_p2t.group(1))]
    t2p = [int(x) for x in re.findall(r"\d+", m_t2p.group(1))]
    return fwd_ops, rev_ops, stage_toffolis, p2t, t2p


def _run_mbuc_pass(rev_ops: List[Tuple], wires: List[int], meas_fn) -> Tuple[int, int]:
    """Execute MBUC reverse pass; returns (phase_mask_xor, worst_case_mismatch_mask)."""
    phase_mask = 0
    exact_mismatch_union = 0
    for o in rev_ops:
        if o[0] == "cx":
            wires[o[2]] ^= wires[o[1]]
        elif o[0] == "hmr":
            _, q, zs, czs = o
            q_val = wires[q]
            wires[q] = 0
            poly = 0
            for zw in zs:
                poly ^= wires[zw]
            for a, b in czs:
                poly ^= wires[a] & wires[b]
            diff = q_val ^ poly
            exact_mismatch_union |= diff
            meas = meas_fn()
            phase_mask ^= meas & diff
    return phase_mask, exact_mismatch_union


def run_dqi_verification() -> None:
    lean_path = BUNDLE_ROOT / "lean" / "QuantumDQIGF212Inverter.lean"
    fwd_ops, rev_ops, stage_toffolis, p2t, t2p = parse_dqi_lean_netlist(lean_path)

    require(stage_toffolis == [15, 6, 3, 12, 15, 15], f"Unexpected stage Toffolis: {stage_toffolis}")
    require(sum(stage_toffolis) == 66, f"Expected 66 forward Toffolis, got {sum(stage_toffolis)}")
    require(len(fwd_ops) == 694, f"Expected 694 forward gates, got {len(fwd_ops)}")
    require(sum(1 for o in rev_ops if o[0] == "cx") == 64, "Expected 64 reverse CNOTs")
    require(sum(1 for o in rev_ops if o[0] == "hmr") == 30, "Expected 30 reverse HMR blocks")
    require(sum(len(o[2]) for o in rev_ops if o[0] == "hmr") == 6, "Expected 6 Z fixups")
    require(sum(len(o[3]) for o in rev_ops if o[0] == "hmr") == 219, "Expected 219 CZ fixups")
    require(sum(c.bit_count() for c in p2t) == 56, "Unexpected out-of-place CNOT weight for p2t")
    require(sum(c.bit_count() for c in t2p) == 63, "Unexpected out-of-place CNOT weight for t2p")

    def apply_mat(cols: List[int], x: int) -> int:
        out = 0
        for j in range(12):
            if (x >> j) & 1:
                out ^= cols[j]
        return out

    for x in range(4096):
        require(apply_mat(t2p, apply_mat(p2t, x)) == x, f"t2p(p2t({x})) != {x}")
        require(apply_mat(p2t, apply_mat(t2p, x)) == x, f"p2t(t2p({x})) != {x}")
    for i in range(12):
        for j in range(12):
            ei, ej = 1 << i, 1 << j
            require(
                apply_mat(p2t, poly12_mul(ei, ej)) == tower12_mul(apply_mat(p2t, ei), apply_mat(p2t, ej)),
                f"Homomorphism mismatch at basis ({i}, {j})",
            )

    def init_wires() -> List[int]:
        w = [0] * 42
        for i in range(12):
            h = 1 << i
            p = h << 1
            w[i] = (((1 << 4096) - 1) // ((1 << p) - 1)) * ((1 << h) - 1) << h
        return w

    def run_fwd(ops: List[Tuple], wires: List[int]) -> None:
        for o in ops:
            if o[0] == "cx":
                wires[o[2]] ^= wires[o[1]]
            else:
                wires[o[3]] ^= wires[o[1]] & wires[o[2]]

    wires = init_wires()
    init_in = wires[:12]
    run_fwd(fwd_ops, wires)

    require(wires[:12] == init_in, "Input wires not preserved by forward pass")
    for x in range(4096):
        inv_x = sum((((wires[30 + b] >> x) & 1) << b) for b in range(12))
        if x == 0:
            require(inv_x == 0, f"Zero input mapped to {inv_x}")
        else:
            require(tower12_mul(x, inv_x) == 1, f"Tower inversion failed at x={x}: inv={inv_x}")
            require(
                poly12_mul(apply_mat(t2p, x), apply_mat(t2p, inv_x)) == 1,
                f"Polynomial-basis (0x1053) inversion failed at x={x}",
            )

    rng = random.Random(20261126)
    phase_mask, exact_mismatch = _run_mbuc_pass(rev_ops, wires, lambda: rng.getrandbits(4096))
    require(exact_mismatch == 0, f"MBUC exact phase polynomial mismatch on {exact_mismatch.bit_count()} inputs")
    require(phase_mask == 0, f"MBUC randomized phase mask nonzero on {phase_mask.bit_count()} inputs")
    require(wires[:12] == init_in, "Input wires altered by MBUC reverse pass")
    require(all(wires[q] == 0 for q in range(12, 42)), "Dirty ancilla remained after MBUC pass")

    # Planted Fault A1: drop leading CCX (65 Toffolis) -> MUST break inversion
    bad_fwd = list(fwd_ops)
    drop_idx = next(idx for idx, o in enumerate(bad_fwd) if o[0] == "ccx")
    bad_fwd.pop(drop_idx)
    w_bad = init_wires()
    run_fwd(bad_fwd, w_bad)
    failures_a1 = sum(
        1
        for x in range(1, 4096)
        if tower12_mul(x, sum((((w_bad[30 + b] >> x) & 1) << b) for b in range(12))) != 1
    )
    require(failures_a1 == 1024, f"Expected 1024 failures on planted fault A1, got {failures_a1}")

    # Planted Fault A2: flip ancilla wire 12 before HMR uncomputation -> MUST produce phase error
    w_bad2 = init_wires()
    run_fwd(fwd_ops, w_bad2)
    w_bad2[12] ^= (1 << 4096) - 1
    _, mismatch_a2 = _run_mbuc_pass(rev_ops, w_bad2, lambda: (1 << 4096) - 1)
    require(mismatch_a2 == (1 << 4096) - 1, f"Planted fault A2 not caught cleanly: {mismatch_a2.bit_count()}")

    # Planted Fault A3: drop 1 CZ pair from leading HMR block -> MUST fail phase check
    bad_rev = list(rev_ops)
    hmr_idx = next(idx for idx, o in enumerate(bad_rev) if o[0] == "hmr")
    _, q0, zs0, czs0 = bad_rev[hmr_idx]
    bad_rev[hmr_idx] = ("hmr", q0, zs0, czs0[1:])
    w_bad3 = init_wires()
    run_fwd(fwd_ops, w_bad3)
    _, mismatch_a3 = _run_mbuc_pass(bad_rev, w_bad3, lambda: (1 << 4096) - 1)
    require(mismatch_a3.bit_count() == 1036, f"Planted fault A3 unexpected error count: {mismatch_a3.bit_count()}")

    print(
        f"  PART_A_DQI_OK toffolis=66 rev_toffolis=0 exact_inputs=4096/4096 "
        f"dirty_ancillas=0 phase_errors=0 planted_A1_fails={failures_a1} "
        f"planted_A2_errs={mismatch_a2.bit_count()} planted_A3_errs={mismatch_a3.bit_count()}"
    )


# ============================================================================
# Part B: Independent Strength-4 Covering Array Verification & Archive Audit
# ============================================================================

def read_binary_array(path: Path) -> List[str]:
    raw = path.read_bytes()
    require(b"\r" not in raw, f"Non-LF carriage return in {path}")
    require(raw.endswith(b"\n"), f"Missing final LF in {path}")
    rows = raw.decode("ascii").splitlines()
    require(len(rows) > 0 and len(rows[0]) >= 4, f"Empty or under-sized array: {path}")
    width = len(rows[0])
    for idx, r in enumerate(rows):
        require(len(r) == width, f"Jagged or blank row {idx} in {path}: len={len(r)} != {width}")
        require(set(r) <= {"0", "1"}, f"Non-binary symbol at row {idx} in {path}")
    return rows


def array_cols_to_ints(rows: List[str], max_cols: Optional[int] = None) -> List[int]:
    n, k = len(rows), len(rows[0])
    use_k = k if max_cols is None else min(k, max_cols)
    return [sum((rows[r][c] == "1") << r for r in range(n)) for c in range(use_k)]


def check_ca4_quads_direct(n: int, cols: List[int]) -> Tuple[bool, int]:
    """Direct tuple-by-tuple strength-4 checker for small/medium column counts."""
    mask = (1 << n) - 1
    require(all(0 <= c <= mask for c in cols), "Column integer exceeds 2^N - 1")
    checked = 0
    for a, b, c, d in itertools.combinations(cols, 4):
        checked += 1
        na, nb, nc, nd = mask ^ a, mask ^ b, mask ^ c, mask ^ d
        for x in (a, na):
            for y in (b, nb):
                xy = x & y
                for z in (c, nc):
                    xyz = xy & z
                    if (xyz & d) == 0 or (xyz & nd) == 0:
                        return False, checked
    return True, checked


def _exact_missing_pattern_on_quad(A, subset: Tuple[int, int, int, int]) -> str:
    a, b, c, d = subset
    vals = (A[:, a] << 3) | (A[:, b] << 2) | (A[:, c] << 1) | A[:, d]
    seen = set(int(v) for v in np.unique(vals))
    for p in range(16):
        if p not in seen:
            return f"{p:04b}"
    raise VerificationError(f"Internal checker inconsistency on {subset}")


def _numpy_check_ca4_worker(task: Tuple[str, bytes, int, int, List[int]]):
    """
    Exact vectorized bit-packed uint64 strength-4 covering-array worker.
    Checks EVERY quadruple (a, b, c, d) with `a in a_list` and `a < b < c < d < k`
    across all 16 binary quadruples (exact bit-packed uint64 when m <= 64,
    exact float32/float64 integer Gram matrix when m > 64).
    Returns None iff every checked quadruple covers all 16 patterns; otherwise
    returns (cert_id, (a, b, c, d), missing_word).
    """
    cert_id, raw_bytes, n_rows, k_cols, a_list = task
    A = np.frombuffer(raw_bytes, dtype=np.uint8).reshape(n_rows, k_cols)
    buf_and = np.empty((k_cols, k_cols), dtype=np.uint64)
    buf_or = np.empty((k_cols, k_cols), dtype=np.uint64)
    pad = np.zeros((64, k_cols), dtype=np.uint8)

    for a in a_list:
        col_a = A[:, a]
        for va in (0, 1):
            sub_A = A[col_a == va]
            for b in range(a + 1, k_cols - 2):
                col_b = sub_A[:, b]
                L = k_cols - 1 - b
                and_v = buf_and[:L, :L]
                or_v = buf_or[:L, :L]
                for vb in (0, 1):
                    X = sub_A[col_b == vb, b + 1 :]
                    m = int(X.shape[0])
                    if m < 4:
                        subset = (a, b, b + 1, b + 2)
                        return (cert_id, subset, _exact_missing_pattern_on_quad(A, subset))
                    if m <= 64:
                        p = pad[:, :L]
                        p[:m] = X
                        p[m:] = 0
                        u = np.ascontiguousarray(
                            np.packbits(p, axis=0, bitorder="little").T
                        ).view(np.uint64).ravel()
                        mask_m = (
                            (np.uint64(1) << np.uint64(m)) - np.uint64(1)
                            if m < 64
                            else ~np.uint64(0)
                        )
                        bad_single = np.where((u == 0) | (u == mask_m))[0]
                        if bad_single.size > 0:
                            i = int(bad_single[0])
                            c = b + 1 + i
                            d = b + 2 if i == 0 else b + 1
                            if c > d:
                                c, d = d, c
                            subset = (a, b, c, d)
                            return (cert_id, subset, _exact_missing_pattern_on_quad(A, subset))
                        np.bitwise_and(u[:, None], u[None, :], out=and_v)
                        np.fill_diagonal(and_v, np.uint64(1))
                        if not and_v.all():
                            pos = np.argwhere(and_v == 0)
                            i, j = int(pos[0, 0]), int(pos[0, 1])
                            if i > j:
                                i, j = j, i
                            subset = (a, b, b + 1 + i, b + 1 + j)
                            return (cert_id, subset, _exact_missing_pattern_on_quad(A, subset))
                        np.bitwise_or(u[:, None], u[None, :], out=or_v)
                        if (or_v == mask_m).any():
                            pos = np.argwhere(or_v == mask_m)
                            i, j = int(pos[0, 0]), int(pos[0, 1])
                            if i > j:
                                i, j = j, i
                            subset = (a, b, b + 1 + i, b + 1 + j)
                            return (cert_id, subset, _exact_missing_pattern_on_quad(A, subset))
                        np.fill_diagonal(or_v, mask_m)
                        if (or_v == u[:, None]).any():
                            pos = np.argwhere(or_v == u[:, None])
                            i, j = int(pos[0, 0]), int(pos[0, 1])
                            if i > j:
                                i, j = j, i
                            subset = (a, b, b + 1 + i, b + 1 + j)
                            return (cert_id, subset, _exact_missing_pattern_on_quad(A, subset))
                    else:
                        # Exact integer Gram matrix (float32 exact up to 2^24, float64 up to 2^53)
                        dt = np.float32 if m <= 16_000_000 else np.float64
                        Xf = X.astype(dt)
                        s = Xf.sum(axis=0)
                        if float(s.min()) < 2.0 or float(s.max()) > float(m - 2):
                            i = int(np.where((s < 2.0) | (s > float(m - 2)))[0][0])
                            c = b + 1 + i
                            d = b + 2 if i == 0 else b + 1
                            if c > d:
                                c, d = d, c
                            subset = (a, b, c, d)
                            return (cert_id, subset, _exact_missing_pattern_on_quad(A, subset))
                        G = Xf.T @ Xf
                        lo = np.maximum(dt(1.0), s[:, None] + s[None, :] - dt(m - 1))
                        hi = np.minimum(s[:, None], s[None, :]) - dt(1.0)
                        np.fill_diagonal(G, lo.diagonal())
                        if not ((G >= lo).all() and (G <= hi).all()):
                            pos = np.argwhere((G < lo) | (G > hi))
                            i, j = int(pos[0, 0]), int(pos[0, 1])
                            if i > j:
                                i, j = j, i
                            subset = (a, b, b + 1 + i, b + 1 + j)
                            return (cert_id, subset, _exact_missing_pattern_on_quad(A, subset))
    return None


def find_uncovered_ca4_pure_python(rows: List[str]) -> Optional[Tuple[Tuple[int, int, int, int], str]]:
    """
    Pure-Python bit-parallel fallback exhaustive strength-4 verifier (stdlib only).
    Checks ALL C(k, 4) four-column subsets across all 16 binary quadruples.
    """
    n, k = len(rows), len(rows[0])
    columns = array_cols_to_ints(rows)
    w = n + 1
    unit = ((1 << (w * k)) - 1) // ((1 << w) - 1)
    low = ((1 << n) - 1) * unit
    high = (1 << n) * unit
    ones = sum(v << (w * (k - 1 - c)) for c, v in enumerate(columns))
    zeros = low ^ ones
    repeated = [v * unit for v in columns]
    suffix = []
    for c in range(k - 1):
        limit = (1 << (w * (k - 1 - c))) - 1
        suffix.append((low & limit, high & limit, ones & limit, zeros & limit, limit))
    for a in range(k - 3):
        aa = repeated[a]
        for b in range(a + 1, k - 2):
            bb = repeated[b]
            pairs = (low ^ (aa | bb), bb & (low ^ aa), aa & (low ^ bb), aa & bb)
            for c in range(b + 1, k - 1):
                lo, hi, one, zero, limit = suffix[c]
                cc = repeated[c] & limit
                bad = 0
                for pair in pairs:
                    pp = pair & limit
                    yes = pp & cc
                    no = pp ^ yes
                    bad |= (
                        ~((yes & one) + lo)
                        | ~((yes & zero) + lo)
                        | ~((no & one) + lo)
                        | ~((no & zero) + lo)
                    ) & hi
                if bad:
                    d = k - 1 - (bad.bit_length() - 1) // w
                    subset = (a, b, c, d)
                    seen = {"".join(r[j] for j in subset) for r in rows}
                    word = next(
                        "".join(v)
                        for v in itertools.product("01", repeat=4)
                        if "".join(v) not in seen
                    )
                    return subset, word
    return None


def verify_arrays_exhaustive_batch(
    items: List[Tuple[str, List[str]]],
) -> Dict[str, Optional[Tuple[Tuple[int, int, int, int], str]]]:
    """
    Exhaustively verify a batch of binary covering arrays.
    Uses a single multi-process NumPy uint64 bit-packed worker pool when NumPy is
    available; otherwise falls back automatically to pure-Python bit-parallel replay.
    Returns {cert_id: None or (earliest_subset, missing_word)}.
    """
    results: Dict[str, Optional[Tuple[Tuple[int, int, int, int], str]]] = {cid: None for cid, _ in items}
    if not HAS_NUMPY:
        for cid, rows in items:
            results[cid] = find_uncovered_ca4_pure_python(rows)
        return results

    n_workers = min(12, max(1, (os.cpu_count() or 4)))
    tasks: List[Tuple[str, bytes, int, int, List[int]]] = []
    # Dispatch larger arrays ahead of smaller ones so workers stay balanced with zero idle tail
    ordered = sorted(items, key=lambda it: len(it[1][0]), reverse=True)
    for cid, rows in ordered:
        n_rows, k_cols = len(rows), len(rows[0])
        arr_bytes = (
            np.frombuffer("".join(rows).encode("ascii"), dtype=np.uint8) - np.uint8(48)
        ).tobytes()
        # Split a = 0..k-4 into fine interleaved chunks across workers
        n_chunks = min(n_workers * 2, max(1, k_cols - 3))
        for w in range(n_chunks):
            a_list = list(range(w, k_cols - 3, n_chunks))
            if a_list:
                tasks.append((cid, arr_bytes, n_rows, k_cols, a_list))

    holes_by_id: Dict[str, List[Tuple[Tuple[int, int, int, int], str]]] = {}
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        for res in ex.map(_numpy_check_ca4_worker, tasks):
            if res is not None:
                cid, subset, word = res
                holes_by_id.setdefault(cid, []).append((subset, word))

    for cid, hlist in holes_by_id.items():
        results[cid] = min(hlist, key=lambda x: x[0])
    return results


def verify_pinned_csv_index(manifest: dict) -> None:
    """
    Independently recompute EVERY live-table and external inherited-width upper bound
    across all 77 covered widths directly from `certificates/can4/pinned_ca_table_t4v2_index.csv`
    (closing offline lookup tampering between pinned index rows, manifest, and Lean ledger).
    """
    snap = manifest["pinned_benchmark_snapshot"]
    idx_path = BUNDLE_ROOT / snap["pinned_index_file"]
    require(idx_path.is_file(), f"Missing pinned CSV index: {idx_path}")
    idx_sha = hashlib.sha256(idx_path.read_bytes()).hexdigest()
    require(
        idx_sha == snap["pinned_index_sha256"],
        f"Pinned CSV index SHA-256 mismatch: {idx_sha} != {snap['pinned_index_sha256']}",
    )

    rows = []
    with idx_path.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        for r in reader:
            rows.append({
                "csv_line": int(r["csv_line"]),
                "t": int(r["t"]),
                "v": int(r["v"]),
                "k": int(r["k"]),
                "N": int(r["N"]),
                "tier": r["tier"],
                "source_id": r["source_id"],
                "is_author_pr46": r["is_author_pr46"] == "true",
            })
    require(len(rows) == snap["pinned_index_row_count"], "Pinned index row count mismatch")
    require(all(r["t"] == 4 and r["v"] == 2 for r in rows), "Non-(t=4,v=2) row in pinned index")

    def lookup(k: int, exclude_pr46: bool) -> Tuple[int, int, int]:
        cands = [
            (r["N"], r["k"], r["csv_line"])
            for r in rows
            if r["tier"] in ("CITED", "VERIFIED")
            and r["k"] >= k
            and (not exclude_pr46 or not r["is_author_pr46"])
        ]
        require(len(cands) > 0, f"No pinned table row with width >= {k}")
        return min(cands, key=lambda x: (x[0], x[1]))

    for c in manifest["certificates"]:
        kmin, kmax, n_runs = c["covered_width_min"], c["covered_width_max"], c["rows"]
        b_all = lookup(kmax, exclude_pr46=False)
        b_ext = lookup(kmax, exclude_pr46=True)
        require(
            (b_all[0], b_all[1], b_all[2])
            == (
                c["live_table_upper_bound_at_kmax"],
                c["live_table_inherited_width"],
                c["live_table_csv_row"],
            ),
            f"Live table lookup mismatch on {c['id']}: csv={b_all} vs manifest",
        )
        require(
            (b_ext[0], b_ext[1], b_ext[2])
            == (
                c["external_upper_bound_at_kmax"],
                c["external_inherited_width"],
                c["external_csv_row"],
            ),
            f"External table lookup mismatch on {c['id']}: csv={b_ext} vs manifest",
        )
        strict_live = sum(1 for w in range(kmin, kmax + 1) if n_runs < lookup(w, False)[0])
        match_pr46 = sum(1 for w in range(kmin, kmax + 1) if n_runs == lookup(w, False)[0])
        strict_ext = sum(1 for w in range(kmin, kmax + 1) if n_runs < lookup(w, True)[0])
        require(
            strict_live == c["strictly_below_live_table_widths"]
            and match_pr46 == c["matching_author_pr46_widths"]
            and strict_ext == (kmax - kmin + 1),
            f"Per-width live/external comparison mismatch on {c['id']}",
        )


def verify_manuscript_and_readme_parity(manifest: dict) -> None:
    """
    Parse COVERING-ARRAYS-CAN4-AND-DQI-CERTIFIED.md and README.md and enforce exact
    numerical parity with manifest.json and math.comb(k, 4) (closing B2 and m9).
    """
    ms_path = BUNDLE_ROOT / "COVERING-ARRAYS-CAN4-AND-DQI-CERTIFIED.md"
    rd_path = BUNDLE_ROOT / "README.md"
    require(ms_path.is_file(), f"Missing manuscript: {ms_path}")
    require(rd_path.is_file(), f"Missing README: {rd_path}")
    ms = ms_path.read_text(encoding="utf-8")
    rd = rd_path.read_text(encoding="utf-8")

    snap = manifest["pinned_benchmark_snapshot"]
    tot_vol_str = f"{manifest['total_four_subsets']:,}"

    # 1. Exact manuscript frontier table parsing (all 15 rows!)
    table_rows: Dict[str, Tuple[int, int, int, int, int, int, int]] = {}
    row_rx = re.compile(
        r"^\|\s*`(\d+)(?:\.\.(\d+))?`\s*\|\s*`(\d+)`\s*\|\s*`(\d+)`[^|]*\|\s*`(\d+)`[^|]*\|\s*`([0-9,]+)`\s*\|\s*[^|]*\|\s*`(certificates/can4/[^`]+\.txt)`\s*\|$"
    )
    for ln in ms.splitlines():
        m = row_rx.match(ln.strip())
        if m:
            kmin = int(m.group(1))
            kmax = int(m.group(2)) if m.group(2) else kmin
            n_runs = int(m.group(3))
            live_ub = int(m.group(4))
            ext_ub = int(m.group(5))
            four_sub = int(m.group(6).replace(",", ""))
            fpath = m.group(7)
            require(fpath not in table_rows, f"Duplicate manuscript table row for {fpath}")
            table_rows[fpath] = (kmin, kmax, n_runs, live_ub, ext_ub, four_sub, math.comb(kmax, 4))

    require(
        len(table_rows) == len(manifest["certificates"]),
        f"Manuscript frontier table row count mismatch: parsed {len(table_rows)}, expected {len(manifest['certificates'])}",
    )
    for c in manifest["certificates"]:
        fpath = c["file"]
        require(fpath in table_rows, f"Missing manuscript table row for {fpath}")
        kmin, kmax, n_runs, live_ub, ext_ub, four_sub, exact_comb = table_rows[fpath]
        require(
            (kmin, kmax, n_runs, live_ub, ext_ub, four_sub)
            == (
                c["covered_width_min"],
                c["covered_width_max"],
                c["rows"],
                c["live_table_upper_bound_at_kmax"],
                c["external_upper_bound_at_kmax"],
                exact_comb,
            ),
            f"Manuscript table mismatch on {c['id']}: parsed={table_rows[fpath]}",
        )

    # 2. Exact headline numbers in BOTH manuscript and README
    required_in_both = [
        snap["commit"],
        tot_vol_str,
        "`66`",
        "`694`",
        "`4,096`",
        "4.7727",
        "4.3875",
        "`15`",
        "`77`",
        "`48`",
        "`29`",
    ]
    for tok in required_in_both:
        require(tok in ms, f"Manuscript missing required verified value {tok!r}")
        require(tok in rd, f"README missing required verified value {tok!r}")

    # Specific exact values in manuscript
    require(snap["full_file_sha256"] in ms, "Manuscript missing full pinned ca_table.csv SHA-256")
    require("`99` to `126`" in ms, "Manuscript missing exact recursive lower-bound gap range `99` to `126`")
    require("20.989279" in ms, "Manuscript missing exact 20.989279... digits")
    require("20.989287" not in ms, "Manuscript contains stale mistyped 20.989287 digits")
    require("`56`" in ms and "`63`" in ms, "Manuscript missing basis-change CNOT accounting")


def run_can4_verification(quick: bool = False) -> None:
    lean_path = BUNDLE_ROOT / "lean" / "CoveringArrayCAN4Cert.lean"
    txt = lean_path.read_text(encoding="utf-8")

    def parse_cols(name: str) -> List[int]:
        m = re.search(rf"def\s+{name}\s*:\s*List Nat\s*:=\s*\[(.*?)\]", txt, re.S)
        require(m is not None, f"Could not parse {name} from {lean_path}")
        return [int(x) for x in re.findall(r"\d+", m.group(1))]

    # 1. Independently verify all 5 Lean showcase arrays (1,985 four-tuples)
    showcase = [
        ("ca16_5_cols", 16, 5),
        ("ca24_12_cols", 24, 12),
        ("public_k206_N145_slice12", 145, 12),
        ("public_k348_N170_slice12", 170, 12),
        ("public_k382_N174_slice12", 174, 12),
    ]
    lean_slices: Dict[str, List[int]] = {}
    total_showcase_quads = 0
    for name, n_rows, k_exp in showcase:
        cols = parse_cols(name)
        lean_slices[name] = cols
        require(len(cols) == k_exp, f"{name}: expected {k_exp} cols, got {len(cols)}")
        ok, cnt = check_ca4_quads_direct(n_rows, cols)
        require(ok and cnt == math.comb(k_exp, 4), f"{name} failed strength-4 check")
        total_showcase_quads += cnt

    # Planted Fault B1: flip (row 0, col 0) in CA(24; 4, 12, 2) -> MUST fail
    ca24_bad = [lean_slices["ca24_12_cols"][0] ^ 1] + lean_slices["ca24_12_cols"][1:]
    ok_b1, _ = check_ca4_quads_direct(24, ca24_bad)
    require(not ok_b1, "Planted fault B1 (1-bit flip in CA24) was NOT caught")

    # 2. Parse Lean 15-array frontier ledger
    m_led = re.search(r"def\s+publicCAN4FrontierLedger\s*:\s*[^=]+:=\s*\[(.*?)\n\]\.map", txt, re.S)
    require(m_led is not None, "Could not parse publicCAN4FrontierLedger from Lean file")
    lean_ledger = [
        tuple(int(x) for x in grp)
        for grp in re.findall(
            r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)",
            m_led.group(1),
        )
    ]
    require(len(lean_ledger) == 15, f"Expected 15 frontier ledger entries, got {len(lean_ledger)}")

    # 3. Verify manifest + pinned ca-tools index CSV + all 15 archived arrays
    manifest_path = BUNDLE_ROOT / "certificates" / "can4" / "manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    verify_pinned_csv_index(manifest)

    certs = manifest["certificates"]
    require(len(certs) == 15, f"Expected 15 certificates in manifest, got {len(certs)}")

    lean_slice_map = {
        "k206-N145": "public_k206_N145_slice12",
        "k348-N170": "public_k348_N170_slice12",
        "k382-N174": "public_k382_N174_slice12",
    }
    manifest_ledger = []
    manifest_vol = 0
    all_rows_by_id: Dict[str, List[str]] = {}
    to_check_exhaustive: List[Tuple[str, List[str]]] = []

    for c in certs:
        arr_path = BUNDLE_ROOT / c["file"]
        raw = arr_path.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        require(sha == c["sha256"], f"SHA-256 mismatch on {c['id']}: {sha} != {c['sha256']}")
        rows = read_binary_array(arr_path)
        n, k = len(rows), len(rows[0])
        require((n, k) == (c["rows"], c["columns"]), f"Dimensions mismatch on {c['id']}")
        vol = math.comb(k, 4)
        require(vol == c["four_subsets"], f"four_subsets mismatch on {c['id']}")
        require(
            c["live_table_margin_at_kmax"] == c["live_table_upper_bound_at_kmax"] - n
            and c["live_table_margin_at_kmax"] >= 0,
            f"Invalid live margin on {c['id']}",
        )
        require(
            c["external_margin_at_kmax"] == c["external_upper_bound_at_kmax"] - n
            and c["external_margin_at_kmax"] >= 1,
            f"Invalid external margin on {c['id']}",
        )
        manifest_vol += vol
        manifest_ledger.append((
            c["covered_width_min"],
            c["covered_width_max"],
            n,
            c["live_table_upper_bound_at_kmax"],
            c["live_table_inherited_width"],
            c["external_upper_bound_at_kmax"],
            c["external_inherited_width"],
            c["strictly_below_live_table_widths"],
            c["matching_author_pr46_widths"],
        ))
        if c["id"] in lean_slice_map:
            slice12 = array_cols_to_ints(rows, 12)
            require(
                slice12 == lean_slices[lean_slice_map[c["id"]]],
                f"12-column Lean projection mismatch on {c['id']}",
            )
        all_rows_by_id[c["id"]] = rows
        if (not quick) or c["id"] == "k348-N170":
            to_check_exhaustive.append((c["id"], rows))

    require(
        manifest_vol == manifest["total_four_subsets"] == 5599451567,
        f"Sum of manifest 4-subsets mismatch: {manifest_vol}",
    )
    require(
        manifest_ledger == lean_ledger,
        "Manifest 15-array frontier ledger does not match Lean publicCAN4FrontierLedger",
    )

    # 4. Planted Fault B2: archived 1-bit flipped k348-N170 full-width control -> MUST fail
    ctrl = manifest["planted_control"]
    ctrl_path = BUNDLE_ROOT / ctrl["file"]
    ctrl_raw = ctrl_path.read_bytes()
    require(
        hashlib.sha256(ctrl_raw).hexdigest() == ctrl["sha256"],
        "SHA-256 mismatch on planted control k348-N170_one_flip.txt",
    )
    ctrl_rows = read_binary_array(ctrl_path)
    base_rows = all_rows_by_id[ctrl["base_certificate_id"]]
    require(
        len(ctrl_rows) == len(base_rows) and len(ctrl_rows[0]) == len(base_rows[0]),
        "Planted control B2 dimensions differ from base array",
    )
    diffs = [
        (r, col)
        for r in range(len(base_rows))
        for col in range(len(base_rows[0]))
        if base_rows[r][col] != ctrl_rows[r][col]
    ]
    require(
        diffs == [(ctrl["flipped_row_0based"], ctrl["flipped_col_0based"])],
        f"Planted control B2 diff mismatch: got {diffs}",
    )

    # Run exhaustive strength-4 check on ALL selected arrays + planted control B2 in one pool!
    batch_items = list(to_check_exhaustive) + [("__PLANTED_B2__", ctrl_rows)]
    batch_res = verify_arrays_exhaustive_batch(batch_items)

    full_exhaustive_checked = 0
    full_exhaustive_quads = 0
    for cid, rows in to_check_exhaustive:
        hole = batch_res[cid]
        require(hole is None, f"Exhaustive CA4 check failed on {cid}: {hole}")
        full_exhaustive_checked += 1
        full_exhaustive_quads += math.comb(len(rows[0]), 4)

    hole_b2 = batch_res["__PLANTED_B2__"]
    require(hole_b2 is not None, "Planted control B2 (1-bit flipped k348-N170) was NOT caught")
    subset_b2, word_b2 = hole_b2
    require(
        list(subset_b2) == ctrl["expected_uncovered_cols_0based"]
        and word_b2 == ctrl["expected_missing_quadruple"],
        f"Planted control B2 hole mismatch: got {hole_b2}",
    )
    seen_b2 = {"".join(r[j] for j in subset_b2) for r in ctrl_rows}
    require(word_b2 not in seen_b2, "Reported missing quadruple actually present in control array")

    # 5. Manuscript & README exact table and headline parity check (closes B2 and m9)
    verify_manuscript_and_readme_parity(manifest)

    backend = "numpy-uint64-mp" if HAS_NUMPY else "pure-python-bitparallel"
    print(
        f"  PART_B_CAN4_OK showcase_arrays=5/5 showcase_quads={total_showcase_quads}/{total_showcase_quads} "
        f"archived_arrays=15/15 covered_widths=77 lean_slice_parity=3/3 pinned_csv_lookup=OK "
        f"manuscript_table_parity=15/15 public_15cert_4subsets={manifest_vol} "
        f"full_exhaustive={full_exhaustive_checked}/15 ({full_exhaustive_quads}_quads, backend={backend}) "
        f"planted_B1_CA24_rejected=True planted_B2_k348_1bit_rejected={list(subset_b2)}:{word_b2}"
    )


# ============================================================================
# Part C: Anti-Spoofing Harness Self-Test
# ============================================================================

def run_harness_selftest() -> None:
    synthetic_bad = (
        "Synthetic check: "
        + ash._ch(115, 111, 114, 114, 121)
        + " and "
        + ash._ch(67, 58, 92, 85, 115, 101, 114, 115, 92)
        + "demo and "
        + ash._ch(117, 115, 101, 114, 64, 101, 120, 97, 109, 112, 108, 101, 46, 111, 114, 103)
    )
    hits = ash.scan_text_hygiene(synthetic_bad, is_lean_main_file=True)
    require(len(hits) >= 3, f"Synthetic hygiene leak self-test missed leaks: {hits}")
    print(f"  PART_C_HARNESS_OK synthetic_hygiene_hits={len(hits)}")


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Independent Python replay suite (zero assert).")
    ap.add_argument(
        "--quick",
        action="store_true",
        help="Skip full exhaustive replay of non-flagship arrays (default checks all 15/15 exhaustively).",
    )
    args = ap.parse_args(argv)
    run_dqi_verification()
    run_can4_verification(quick=args.quick)
    run_harness_selftest()
    print("VERIFICATION_SUITE_ALL_PASS")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION_ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
