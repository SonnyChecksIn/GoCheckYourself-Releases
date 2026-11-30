#!/usr/bin/env python3
"""
Offline zero-write, zero-assert verification suite for:
  gcy-p88-erdos77-ramsey-v1 (The GCY Standard, gcy-standard/2026, Gates G1-G11).

Modes:
  - Default (`python -B -O -I scripts/verify_bundle.py`):
      Stage 0 integrity + Stage 1 parity/hygiene + Stage 2 pure-Python 3 stdlib
      160-bit QBall verification of Stages 1-5 & literature counterexamples +
      Stage 3 (17/17 planted Python controls) + Stage 4 (Lean 4.34.1 B3+/B4+).
  - `--exact-stdlib`: Enforces pure Python 3 stdlib only (forbids third-party imports).
  - `--with-arb`: Also runs 256-bit flint.arb verification (lazy import) and cross-checks
      that 256-bit Arb and 160-bit QBall agree within <= 1e-28 across all 5 stages.
  - `--skip-lean`: Runs Stages 0-3 without Lean 4.34.1.
  - `--only-lean`: Runs Stage 0 integrity & Stage 4 Lean B3+/B4+ only.
  - `--lean <path>`: Explicit path to Lean 4.34.1 binary (strictly fail-closed, PATH-prepended).

Zero Python AST `assert` statements. Writes 0 bytes inside the unpacked bundle directory.
Author: Sonny (https://gocheckyourself.org)
"""

from __future__ import annotations

import argparse
import ast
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
import time
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
BUNDLE_ID = "gcy-p88-erdos77-ramsey-v1"
EXPECTED_TITLE = (
    "Globally Smooth C-Infinity Bootstrap Upper Bound (<= 3.77075571912726269050) "
    "for Erd\u0151s Problem #77 via Dual Pure-Stdlib / 256-Bit Arb Certification "
    "and Lean 4.34.1 Kernel Replay"
)
EXPECTED_KEYWORDS = [
    "Go Check Yourself",
    "The GCY Standard",
    "Lean 4",
    "formal verification",
    "computer-assisted proof",
    "reproducible mathematics",
    "Erd\u0151s Problem 77",
    "diagonal Ramsey numbers",
    "extremal combinatorics",
    "interval arithmetic",
    "bootstrap optimization",
]
PREDICTIONS_SHA256 = "78e823a9e8aab72d67e3dbacee8021f13aa4caa6ef3fd29da776c5a2c525616d"

KNOWN_THIRD_PARTY = {
    "flint", "numpy", "scipy", "sympy", "mpmath", "gmpy2", "cvxpy",
    "torch", "jax", "z3", "networkx", "pandas", "matplotlib", "ortools",
    "pulp", "highspy", "scs", "clarabel", "cvxopt",
}

EXPECTED_THEOREMS = [
    "Erdos77RamseyCertified.theorem1_concave_endpoint_min",
    "Erdos77RamseyCertified.theorem2_convex_tangent_lower_bound",
    "Erdos77RamseyCertified.theorem3_two_sided_region_symmetry_reduction",
    "Erdos77RamseyCertified.theorem4_es_positivity_and_domain_guard",
    "Erdos77RamseyCertified.theorem5_tail_denominator_sign_flip_guard",
    "Erdos77RamseyCertified.theorem6_alt_series_monotonicity",
    "Erdos77RamseyCertified.theorem6_poly_remainder_envelope",
    "Erdos77RamseyCertified.theorem7_analytic_tail_concavity_and_positivity",
    "Erdos77RamseyCertified.theorem8_horizon3696_and_v1_lemma14_counterexamples",
    "Erdos77RamseyCertified.theorem9_stage5_exact_bound_from_coefficients",
    "Erdos77RamseyCertified.theorem10_strict_record_improvement_chain",
    "Erdos77RamseyCertified.theorem11_gap_free_node_mesh_soundness",
]

NO_AXIOM_TARGETS = {
    "Erdos77RamseyCertified.theorem4_es_positivity_and_domain_guard",
    "Erdos77RamseyCertified.theorem7_analytic_tail_concavity_and_positivity",
    "Erdos77RamseyCertified.theorem9_stage5_exact_bound_from_coefficients",
    "Erdos77RamseyCertified.theorem10_strict_record_improvement_chain",
}
EXPECTED_AXIOMS = {
    t: ([] if t in NO_AXIOM_TARGETS else ["Quot.sound", "propext"])
    for t in EXPECTED_THEOREMS
}

PINNED_LEAN_TARGET_TYPE: dict[str, str] = {
    "Erdos77RamseyCertified.theorem1_concave_endpoint_min": "11d86dfbcc9bc0e6d5158395d1d042fd869d20f646ab9cfcb391d0720d0f7248",
    "Erdos77RamseyCertified.theorem2_convex_tangent_lower_bound": "3b119cf0ca388b09195c399823d1c0c924c71717a20c83fdc7e5f6afe819e575",
    "Erdos77RamseyCertified.theorem3_two_sided_region_symmetry_reduction": "e5e529ecf574389f85314b6085343a259b5e3c3a2b0445aa6c914416b9860fa3",
    "Erdos77RamseyCertified.theorem4_es_positivity_and_domain_guard": "c20d0f00eea59ea31b5ca60eab0c379f3b14c82e784315119c64b30a000816ac",
    "Erdos77RamseyCertified.theorem5_tail_denominator_sign_flip_guard": "cb6c0fe9262f90014613f297995575ec07592f9f93c34e025efbd78969b9c3ae",
    "Erdos77RamseyCertified.theorem6_alt_series_monotonicity": "bed7041212d1ba516dd169eb17535d6896813f1eb2a9c6890e7fa603f7909b51",
    "Erdos77RamseyCertified.theorem6_poly_remainder_envelope": "9035ebcc32197fa0e3d4a73bb6fad8e62d82bc175e1c33d7011c30217610ae48",
    "Erdos77RamseyCertified.theorem7_analytic_tail_concavity_and_positivity": "7d0fc60e0f39c6b583a1a40db0934c4cf6db7c0610c6c291167d8b622693af00",
    "Erdos77RamseyCertified.theorem8_horizon3696_and_v1_lemma14_counterexamples": "2ae75cea192b720c3aa47e8a3c2c314edb8402e213483fa91eee6d3f59557f54",
    "Erdos77RamseyCertified.theorem9_stage5_exact_bound_from_coefficients": "36cc4dcd25093565fe08083303fd1bb466307c1ce1756fb274e7be1ce569222a",
    "Erdos77RamseyCertified.theorem10_strict_record_improvement_chain": "42a69166530bf087d2522a04f417c74fccafd3e04d3925588a2bbf95242f4b98",
    "Erdos77RamseyCertified.theorem11_gap_free_node_mesh_soundness": "170a16af3811fabe9a19759c7ec519c5d5f32cb33269138ebb3938ad2992827d",
}

PINNED_LEAN_HELPER: dict[str, str] = {
    "Erdos77RamseyCertified.absInt": "98835f35c2793fce292ae5b8d3b3ed7c80d2e1944d150a00c4e9f080b2956d17",
    "Erdos77RamseyCertified.altSum": "8c4735323ed9d2fa23f1b007f70ffa7c529a92cf8056b4c2f240159c6f582bb6",
    "Erdos77RamseyCertified.altSum._f": "1791d3071133ba949467aedf0fc087aa96c9209b05918e2f395807cf5cef6e2d",
    "Erdos77RamseyCertified.altSum._sunfold": "696c6a24fc42167b8bb8e46875441af37e05f62780ea4ed707fbc883260c4689",
    "Erdos77RamseyCertified.altSum.match_1": "ff8b110aa322558359c057547400a61fbb0cb0b310c3bb9a2ed1f5d4fc5c47ea",
    "Erdos77RamseyCertified.expPos_aux": "b46e41a33ff254d2ebb2af20dfa3f5b36ad8b7ec9cd4a8fff8953a99132c7b30",
    "Erdos77RamseyCertified.expPos_aux._f": "ae0a318947a79a4e1228c240a3b7751c3635f5a94bcf08f36d71d100f19bae79",
    "Erdos77RamseyCertified.expPos_aux._sunfold": "61b7b370108cbd4328d3548f410f0d28b0313747ea27b1087bec621db73d583d",
    "Erdos77RamseyCertified.expPos_aux.match_1": "25ab668ae41976c8ba9091ad3f4161594f05bf66c6f5dead8fbe0b3f096d17dc",
    "Erdos77RamseyCertified.expPos_ub18": "5ab43b0f0c50970f2a917c980b6bb440c74004128be3afe419d1d49ff80bf9f4",
    "Erdos77RamseyCertified.gnnwThm1Bound12": "004ca056f546f610afc7a7b019d9cbddbd6798e84a86acd2fc7ddadc741a4e5d",
    "Erdos77RamseyCertified.grinsztajnBound12": "e2319aa35d7189f9ce5e521cd147e4f701c36b780eaeb8e586ff5b482baad0b8",
    "Erdos77RamseyCertified.invE_lb18": "b26de7ff3af7616c341414276b649e1380dd5727227a174165a74b39d06688f9",
    "Erdos77RamseyCertified.invE_series_aux": "aeb14e5843f46e0c0c568cc0724ba42f9fbed213bda8f9c4c34aec3cb6a811a7",
    "Erdos77RamseyCertified.invE_series_aux._f": "ec405ca4d7ed52bd0db56dbf1bfeaf2e6acbfe867df4d1ef57b67cb8d4563edf",
    "Erdos77RamseyCertified.invE_series_aux._sunfold": "9874864a31e119f1fe67103a66c8b614bf00b6787db4dac723304033ca361e75",
    "Erdos77RamseyCertified.invE_series_aux.match_1": "81f82962c8419294f1d7313c21c265c39d86bf6a86ea553c46e69357d6639a78",
    "Erdos77RamseyCertified.invE_series_aux.match_3": "d7f961da13cb793f2dbf2a580b1192656b86287b536efce7810ba329cd050e54",
    "Erdos77RamseyCertified.invE_ub18": "d130bdf580857666db2bc44413881a164b22063b4028eaf77e959a02b39ae332",
    "Erdos77RamseyCertified.isGapFreeCells": "1dd4a32394d22744626d42c55e32d06e5d13ac5731d648111e2302a0379838be",
    "Erdos77RamseyCertified.isGapFreeCells._f": "717d8493338623c9d66584e2c3da7b929582f26708e1603ed39826400d515fec",
    "Erdos77RamseyCertified.isGapFreeCells._sunfold": "2977a16c17968707933d699d828f7a523d6df08569061f967c0d20d3b6cf8ce4",
    "Erdos77RamseyCertified.isGapFreeCells.match_1": "38baac31f35a1aa26556711622e40d938cab63cb8c401ff425e766bce3d63247",
    "Erdos77RamseyCertified.priorStage1Ub12": "2b88757676599beae7f6db199ae8eeaf6f5c147bceabf7e7514a69858f0db068",
    "Erdos77RamseyCertified.priorStage3Ub12": "ce64531f3347a341731f02da4a3daf311d0bc07e4a3044472e24167c58ef730c",
    "Erdos77RamseyCertified.s5_c1": "f10c08d9525ef72d572032ffaa7c3acffc9320fc2fce11764405470289a9d2a7",
    "Erdos77RamseyCertified.s5_c2": "c5ebe59f3f01b1dd88994ad4625693ba901f7c89735600ad338a52bdcb254f4b",
    "Erdos77RamseyCertified.s5_c3": "351f4060195a5d6de437ad3747556d2d39cc2e0f88e16a0ca7efa0e85a73b723",
    "Erdos77RamseyCertified.s5_c4": "f35895fef9741974c95b0ddde02d48a755354c43a5a7f16306ba603a5b65c3d5",
    "Erdos77RamseyCertified.s5_c5": "d21619bd27adbc8d7348f8800693f32a33dbdc259f5988b88d033c2fd1d4f74e",
    "Erdos77RamseyCertified.s5_c6": "212f5343dcf36f8547c6d65f88ee0e0f6b671d2437980b109a1adf3e60054fc4",
    "Erdos77RamseyCertified.s5_c7": "3c0571123e72a8b227745aa91f1286b1a1c23fec2eb1a3eea1aa8b974b41a39b",
    "Erdos77RamseyCertified.s5_cM": "f59a1f0e9f14caf9e7f09eb4b53e685450dee54cc5743146be9ce74c597a601b",
    "Erdos77RamseyCertified.s5_gammaY": "e17f7d608f1f8d30f9641732e130b679dd411e3807a8136f684991645969ea74",
    "Erdos77RamseyCertified.s5_l0_inv": "46848fe2fbd920f7f001e2a3c733eb6f5a20e49630aec00c99eb2cdf4309f7b7",
    "Erdos77RamseyCertified.s5_p1": "3e0eec611d2ccd0a22ddc0e2d9a5eb1884c124f5305500a60879e5c9d6c65a2c",
    "Erdos77RamseyCertified.s5_p2": "46f412f8c741028b1f5c0254967bb22d0a523a6b16525a2e58b1646705d7383e",
    "Erdos77RamseyCertified.s5_p3": "0d4146c4a569a8f52faacfc04904b9513faf5b76cfff925a33afbc93665e7b69",
    "Erdos77RamseyCertified.s5_p4": "7a4d2780fe396538f69b1663c7d9d8cac2ddf60d573633b3a9a4373f24bbe8a1",
    "Erdos77RamseyCertified.s5_p5": "cd925a11b09fe96893e423ed02999f49dc7038152d93d4957682267cc3381d15",
    "Erdos77RamseyCertified.scale10": "9c5e65f42850f305e274f56e7bfb3ecff4ba5b205be0e7674afa2d2577c542b3",
    "Erdos77RamseyCertified.scale12": "c37b1e684458845e2285f00b171a5f26ab685ce78394e29c4e9f1f6d33970611",
    "Erdos77RamseyCertified.scale18": "9379d62b188279604f92ae704c2ca564b76804d4d082c694574ef197cc2e027e",
    "Erdos77RamseyCertified.smoothStage1Ub12": "d200439fd26abaca6ceeaac2bbc652f8d1f4f7c7d65ab2f12d38a78c084c9b12",
    "Erdos77RamseyCertified.smoothStage2Ub12": "1bcbf3725eb493724d915a631209ce2a10d69f88e4d788bde73dd48b578b8560",
    "Erdos77RamseyCertified.smoothStage3Ub12": "467c5496a15b3fada6171979bdd1f6115ca0259e162f058bb51f6c1af4265684",
    "Erdos77RamseyCertified.smoothStage4Ub12": "e374dea1eb8c71d7ba396d49812e707c0b05f629bc8ca18c885d9f176c9c676a",
    "Erdos77RamseyCertified.smoothStage5Ub12": "7ef0c7f822af4d557498d3167dd7d80b124d3e7226b10196fd2bae482e6d0c5f",
    "Erdos77RamseyCertified.sq18_hi": "4228c293294aa08f5b86f2b3089ed8a7855db72936c8275732a52cae774ef633",
    "Erdos77RamseyCertified.sq18_lo": "e217f90185df41d8b5b71370721a5f04fdbf552c21b0a55d2ee1097ea02d6b39",
    "Erdos77RamseyCertified.stage5_F1_iv18": "30f9acbcb43087b61415e00fe36ebc00a8a5cb899bae5bcb6b5c6305562db35e",
    "Erdos77RamseyCertified.stage5_expF1_ub12": "11ae2da27275f89f133d10fb7bd4a17f3d6a34f4fe73c3196f3725c550ce74c7",
    "_private.Erdos77RamseyCertified.0.Erdos77RamseyCertified.isGapFreeCells.match_1.splitter": "d0ee8cd0688daed6d8e1fc3096cef38c2faeea7d71a5e6f80ef643d54aaac54e",
}

BIBLIOGRAPHY_ANCHORS = {
    1: ("Ramsey", "1930"),
    2: ("Szekeres", "1935"),
    3: ("Erd", "1947"),
    4: ("Sah", "2023"),
    5: ("Campos", "2026"),
    6: ("2407.19026v1", "2024"),
    7: ("2407.19026v2", "2026"),
    8: ("2603.15617v2", "2026"),
    9: ("Grinsztajn", "2026"),
    10: ("Balister", "2026"),
    11: ("Bloom", "2026"),
    12: ("Moura", "2026"),
    13: ("Johansson", "2026"),
    14: ("Sonny", "2026"),
}

P_BITS = 160
ONE_I = 1 << P_BITS
FACT14 = 87178291200


class VerificationError(RuntimeError):
    """Explicit fail-closed runtime failure (immune to python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest().lower()


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest().lower()


def parse_fraction_strict(val: object, name: str) -> Fraction:
    if isinstance(val, bool) or val is None:
        raise VerificationError(f"Invalid rational {name}: {val!r}")
    s = str(val).strip()
    try:
        if "/" in s:
            return Fraction(s)
        return Fraction(Decimal(s))
    except Exception as exc:
        raise VerificationError(f"Failed parsing rational {name}={val!r}: {exc}") from exc


def snapshot_tree(root: Path) -> dict[str, tuple[int, int]]:
    snap: dict[str, tuple[int, int]] = {}
    for p in sorted(root.rglob("*")):
        if "__pycache__" in p.parts:
            continue
        try:
            st = p.stat()
            snap[p.relative_to(root).as_posix()] = (st.st_size, st.st_mtime_ns)
        except OSError as exc:
            raise VerificationError(f"Unable to stat {p}: {exc}") from exc
    return snap


# ==============================================================================
# Stage 0: Archive Digest Integrity & Zero-Write Audit
# ==============================================================================

def stage0_integrity_and_zero_write(bundle_root: Path | None = None) -> dict[str, Any]:
    t0 = time.perf_counter()
    root = bundle_root or BUNDLE_ROOT
    sums_p = root / "SHA256SUMS.txt"
    man_p = root / "MANIFEST.json"
    require(sums_p.is_file() and man_p.is_file(), "Missing SHA256SUMS.txt or MANIFEST.json")

    raw_sums = sums_p.read_bytes()
    require(not raw_sums.startswith(b"\xef\xbb\xbf") and b"\r" not in raw_sums, "SHA256SUMS.txt not LF-only UTF-8")
    listed: dict[str, str] = {}
    for line in raw_sums.decode("utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        m = re.match(r"^([0-9a-f]{64})\s+\*?(.+)$", s)
        require(m is not None, f"Malformed SHA256SUMS.txt line: {s}")
        rel = m.group(2).strip().replace("\\", "/")
        require(rel not in listed and rel != "SHA256SUMS.txt", f"Invalid or duplicate SHA256SUMS entry: {rel}")
        listed[rel] = m.group(1)

    actual_files = {
        p.relative_to(root).as_posix(): p
        for p in sorted(root.rglob("*"))
        if p.is_file() and "__pycache__" not in p.parts
    }
    expected_sealed = {k for k in actual_files if k != "SHA256SUMS.txt"}
    require(set(listed.keys()) == expected_sealed, f"SHA256SUMS coverage mismatch: diff={sorted(set(listed) ^ expected_sealed)}")
    for rel, digest in sorted(listed.items()):
        got = sha256_bytes(actual_files[rel].read_bytes())
        require(got == digest, f"SHA256SUMS mismatch on {rel}: {got} != {digest}")

    man = json.loads(man_p.read_text(encoding="utf-8"))
    require(man.get("schema") == "gcy-standard-manifest/1", "Unexpected MANIFEST.json schema")
    require(man.get("standard") == "gcy-standard/2026", "Unexpected MANIFEST.json standard")
    require(man.get("bundle_id") == BUNDLE_ID, "Unexpected MANIFEST.json bundle_id")
    require(man.get("title") == EXPECTED_TITLE, "MANIFEST.json title mismatch")
    man_files = {ent["path"]: ent for ent in man.get("files", [])}
    expected_payload = {k for k in actual_files if k not in ("MANIFEST.json", "SHA256SUMS.txt")}
    require(set(man_files.keys()) == expected_payload, "MANIFEST.json file set mismatch")
    require(man.get("file_count_excluding_manifest_and_checksums") == len(expected_payload), "MANIFEST payload count mismatch")
    require(man.get("total_archive_member_count") == len(actual_files), "MANIFEST total count mismatch")
    for rel, ent in man_files.items():
        raw = actual_files[rel].read_bytes()
        require(ent["bytes"] == len(raw) and ent["sha256"] == sha256_bytes(raw), f"MANIFEST mismatch on {rel}")

    el = time.perf_counter() - t0
    return {"pass": True, "sealed_files": len(listed), "manifest_files": len(man_files), "elapsed_sec": round(el, 3)}


# ==============================================================================
# Pure-Python 3 Stdlib 160-Bit Outward-Rounded Interval Engine (QBall)
# ==============================================================================

def _build_exact_tables() -> tuple[tuple[int, int], tuple[list[int], list[int]], tuple[dict[int, int], dict[int, int]]]:
    """Compute exact 160-bit outward enclosures for ln(2), ln(1 + i/64), and exp(i/256) via Fraction."""
    s = Fraction(0)
    pow3 = 3
    for j in range(65):
        s += Fraction(1, (2 * j + 1) * pow3)
        pow3 *= 9
    rem = Fraction(1, (2 * 65 + 1) * pow3) / Fraction(8, 9)
    s2 = 2 * s
    s2_hi = 2 * (s + rem)
    ln2_lo = (s2.numerator * ONE_I) // s2.denominator
    ln2_hi = -((-s2_hi.numerator * ONE_I) // s2_hi.denominator)

    ln_tab_lo = [0] * 65
    ln_tab_hi = [0] * 65
    for i in range(1, 65):
        u = Fraction(i, 128 + i)
        u2 = u * u
        p = u
        acc = Fraction(0)
        for j in range(60):
            acc += p / (2 * j + 1)
            p *= u2
        r_tail = p / ((2 * 60 + 1) * (1 - u2))
        v_lo = 2 * acc
        v_hi = 2 * (acc + r_tail)
        ln_tab_lo[i] = (v_lo.numerator * ONE_I) // v_lo.denominator
        ln_tab_hi[i] = -((-v_hi.numerator * ONE_I) // v_hi.denominator)

    exp_tab_lo: dict[int, int] = {}
    exp_tab_hi: dict[int, int] = {}
    fact36 = Fraction(math.factorial(36))
    for i in range(-96, 97):
        x = Fraction(i, 256)
        term = Fraction(1)
        acc = Fraction(1)
        for n in range(1, 36):
            term = term * x / n
            acc += term
        err = Fraction(2, 1) * (abs(x) ** 36) / fact36
        v_lo = acc - err
        v_hi = acc + err
        exp_tab_lo[i] = (v_lo.numerator * ONE_I) // v_lo.denominator
        exp_tab_hi[i] = -((-v_hi.numerator * ONE_I) // v_hi.denominator)

    return (ln2_lo, ln2_hi), (ln_tab_lo, ln_tab_hi), (exp_tab_lo, exp_tab_hi)


(LN2_LO, LN2_HI), (LN_TAB_LO, LN_TAB_HI), (EXP_TAB_LO, EXP_TAB_HI) = _build_exact_tables()
LN2_MID = (LN2_LO + LN2_HI) >> 1
STEP256 = ONE_I >> 8


class QBall:
    """Outward-rounded 160-bit fixed-point rational interval [lo / 2^160, hi / 2^160]."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int | None = None) -> None:
        if hi is None:
            hi = lo
        if lo > hi:
            raise VerificationError(f"Inverted QBall interval: {lo} > {hi}")
        self.lo = lo
        self.hi = hi

    @classmethod
    def from_int(cls, n: int) -> QBall:
        v = n << P_BITS
        return cls(v, v)

    @classmethod
    def from_fraction(cls, fr: Fraction) -> QBall:
        num, den = fr.numerator, fr.denominator
        lo = (num * ONE_I) // den
        hi = -((-num * ONE_I) // den)
        return cls(lo, hi)

    def __add__(self, o: QBall) -> QBall:
        return QBall(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: QBall) -> QBall:
        return QBall(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self) -> QBall:
        return QBall(-self.hi, -self.lo)

    def __mul__(self, o: QBall) -> QBall:
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        return QBall(min(p1, p2, p3, p4) >> P_BITS, -((-max(p1, p2, p3, p4)) >> P_BITS))

    def mul_int(self, m: int) -> QBall:
        if m >= 0:
            return QBall(self.lo * m, self.hi * m)
        return QBall(self.hi * m, self.lo * m)

    def div_int_pos(self, d: int) -> QBall:
        require(d > 0, f"Non-positive integer divisor: {d}")
        return QBall(self.lo // d, -((-self.hi) // d))

    def __truediv__(self, o: QBall) -> QBall:
        if not (o.lo > 0 or o.hi < 0):
            raise VerificationError("QBall division by interval containing 0")
        q_lo = None
        q_hi = None
        for a in (self.lo, self.hi):
            for b in (o.lo, o.hi):
                num = a << P_BITS
                if b < 0:
                    num = -num
                    den = -b
                else:
                    den = b
                q, r = divmod(num, den)
                hi_v = q if r == 0 else q + 1
                if q_lo is None or q < q_lo:
                    q_lo = q
                if q_hi is None or hi_v > q_hi:
                    q_hi = hi_v
        return QBall(q_lo, q_hi)  # type: ignore[arg-type]

    def abs_upper(self) -> QBall:
        v = max(abs(self.lo), abs(self.hi))
        return QBall(v, v)

    def square_pos(self) -> QBall:
        return QBall((self.lo * self.lo) >> P_BITS, -((-(self.hi * self.hi)) >> P_BITS))

    def gt_zero(self) -> bool:
        return self.lo > 0

    def lt_zero(self) -> bool:
        return self.hi < 0

    def lt_one(self) -> bool:
        return self.hi < ONE_I

    def to_decimal_str(self, digits: int = 30, upper: bool = False) -> str:
        scale = 10 ** digits
        val = self.hi if upper else self.lo
        if upper:
            k = -((-val * scale) // ONE_I)
        else:
            k = (val * scale) // ONE_I
        sign = "-" if k < 0 else ""
        ak = abs(k)
        ip, fp = divmod(ak, scale)
        return f"{sign}{ip}.{fp:0{digits}d}"


QB_ZERO = QBall.from_int(0)
QB_ONE = QBall.from_int(1)


def qb_min(a: QBall, b: QBall) -> QBall:
    return QBall(min(a.lo, b.lo), min(a.hi, b.hi))


def qb_max(a: QBall, b: QBall) -> QBall:
    return QBall(max(a.lo, b.lo), max(a.hi, b.hi))


def _exp_pt(x: int) -> tuple[int, int]:
    k = (x + (LN2_MID >> 1)) // LN2_MID if x >= 0 else -((-x + (LN2_MID >> 1)) // LN2_MID)
    if k >= 0:
        rlo = x - k * LN2_HI
        rhi = x - k * LN2_LO
    else:
        rlo = x - k * LN2_LO
        rhi = x - k * LN2_HI
    rmid = (rlo + rhi) >> 1
    if rmid >= 0:
        i = (rmid + (STEP256 >> 1)) // STEP256
    else:
        i = -((-rmid + (STEP256 >> 1)) // STEP256)
    if i < -96:
        i = -96
    elif i > 96:
        i = 96
    shift_i = i * STEP256
    dlo = rlo - shift_i
    dhi = rhi - shift_i
    abs_d = max(abs(dlo), abs(dhi))
    require(abs_d < STEP256, f"exp table range exceeded: {abs_d}")

    acc_lo = ONE_I
    acc_hi = ONE_I
    if dlo >= 0:
        for n in range(13, 0, -1):
            plo = (dlo * acc_lo) >> P_BITS
            phi = -((-(dhi * acc_hi)) >> P_BITS)
            acc_lo = ONE_I + (plo // n)
            acc_hi = ONE_I + (-((-phi) // n))
    elif dhi <= 0:
        for n in range(13, 0, -1):
            plo = (dlo * acc_hi) >> P_BITS
            phi = -((-(dhi * acc_lo)) >> P_BITS)
            acc_lo = ONE_I + (plo // n)
            acc_hi = ONE_I + (-((-phi) // n))
    else:
        for n in range(13, 0, -1):
            p1 = dlo * acc_lo
            p2 = dlo * acc_hi
            p3 = dhi * acc_lo
            p4 = dhi * acc_hi
            plo = min(p1, p2, p3, p4) >> P_BITS
            phi = -((-max(p1, p2, p3, p4)) >> P_BITS)
            acc_lo = ONE_I + (plo // n)
            acc_hi = ONE_I + (-((-phi) // n))

    rem_ulps = 1 + (2 * (abs_d ** 14)) // (FACT14 * (ONE_I ** 13))
    acc_lo = max(0, acc_lo - rem_ulps)
    acc_hi += rem_ulps

    elo = EXP_TAB_LO[i]
    ehi = EXP_TAB_HI[i]
    res_lo = (acc_lo * elo) >> P_BITS
    res_hi = -((-(acc_hi * ehi)) >> P_BITS)

    if k >= 0:
        return res_lo << k, res_hi << k
    return res_lo >> (-k), -((-res_hi) >> (-k))


def qb_exp(x: QBall) -> QBall:
    lo, _ = _exp_pt(x.lo)
    _, hi = _exp_pt(x.hi)
    return QBall(max(0, lo), hi)


def _ln_pt(x: int) -> tuple[int, int]:
    require(x > 0, f"ln of non-positive integer {x}")
    k = x.bit_length() - 1 - P_BITS
    if k >= 0:
        mlo = x >> k
        mhi = -((-x) >> k)
    else:
        mlo = x << (-k)
        mhi = mlo
    i = ((mlo - ONE_I) * 64 + (ONE_I >> 1)) >> P_BITS
    if i < 0:
        i = 0
    elif i > 64:
        i = 64
    s_scaled = ((64 + i) * ONE_I) >> 6
    u_iv = QBall(mlo - s_scaled, mhi - s_scaled) / QBall(mlo + s_scaled, mhi + s_scaled)
    ulo, uhi = u_iv.lo, u_iv.hi
    abs_u = max(abs(ulo), abs(uhi))
    require(abs_u * 120 <= ONE_I, f"ln range reduction exceeded bound: {abs_u}")
    u2_iv = u_iv * u_iv
    u2_lo, u2_hi = u2_iv.lo, u2_iv.hi

    acc_lo = ONE_I // 21
    acc_hi = -((-ONE_I) // 21)
    for denom in range(19, 0, -2):
        plo = (u2_lo * acc_lo) >> P_BITS
        phi = -((-(u2_hi * acc_hi)) >> P_BITS)
        acc_lo = (ONE_I // denom) + plo
        acc_hi = -((-ONE_I) // denom) + phi

    res_iv = u_iv * QBall(acc_lo, acc_hi)
    res_lo = res_iv.lo * 2
    res_hi = res_iv.hi * 2
    rem_ulps = 1 + (2 * (abs_u ** 23) * 15) // (23 * 14 * (ONE_I ** 22))
    res_lo -= rem_ulps
    res_hi += rem_ulps

    if k >= 0:
        res_lo += k * LN2_LO + LN_TAB_LO[i]
        res_hi += k * LN2_HI + LN_TAB_HI[i]
    else:
        res_lo += k * LN2_HI + LN_TAB_LO[i]
        res_hi += k * LN2_LO + LN_TAB_HI[i]
    return res_lo, res_hi


def qb_ln(x: QBall) -> QBall:
    require(x.lo > 0, "ln of interval not strictly positive")
    lo, _ = _ln_pt(x.lo)
    _, hi = _ln_pt(x.hi)
    return QBall(lo, hi)


def eval_poly_qb(coeffs: list[QBall], x: QBall) -> QBall:
    acc = QB_ZERO
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


class SmoothPerturbedHStdlib:
    """F(lam) = (1+lam)ln(1+lam) - lam ln(lam) + p(lam) e^{-lam}, p(0)=0."""

    def __init__(self, p1_plus_a_strs: list[str], name: str = "F03") -> None:
        self.name = name
        self.cs_q = [parse_fraction_strict(s, f"{name}.c[{i}]") for i, s in enumerate(p1_plus_a_strs)]
        self.p_q = [Fraction(0)] + self.cs_q
        self.dp_q = [Fraction(j) * self.p_q[j] for j in range(1, len(self.p_q))]
        self.ddp_q = [Fraction(j) * self.dp_q[j] for j in range(1, len(self.dp_q))]
        n = max(len(self.p_q), len(self.dp_q), len(self.ddp_q))
        def getq(lst: list[Fraction], idx: int) -> Fraction:
            return lst[idx] if idx < len(lst) else Fraction(0)
        self.p_qb = [QBall.from_fraction(c) for c in self.p_q]
        self.v_q = [getq(self.dp_q, j) - getq(self.p_q, j) for j in range(n)]
        self.v_qb = [QBall.from_fraction(c) for c in self.v_q]
        self.r_q = [getq(self.ddp_q, j) - 2 * getq(self.dp_q, j) + getq(self.p_q, j) for j in range(n)]
        self.r_qb = [QBall.from_fraction(c) for c in self.r_q]
        self.cs_f = [float(c) for c in self.cs_q]
        self._fp1_f = self.fp_float(1.0)
        self._g1_f = self.f_float(1.0) - self._fp1_f

    def F(self, lam: QBall) -> QBall:
        one_p_l = QB_ONE + lam
        h = one_p_l * qb_ln(one_p_l) - lam * qb_ln(lam)
        return h + eval_poly_qb(self.p_qb, lam) * qb_exp(-lam)

    def Fp(self, lam: QBall) -> QBall:
        return qb_ln(QB_ONE + QB_ONE / lam) + eval_poly_qb(self.v_qb, lam) * qb_exp(-lam)

    def F_and_Fp(self, lam: QBall) -> tuple[QBall, QBall]:
        one_p_l = QB_ONE + lam
        ln_1pl = qb_ln(one_p_l)
        ln_l = qb_ln(lam)
        em = qb_exp(-lam)
        f_val = one_p_l * ln_1pl - lam * ln_l + eval_poly_qb(self.p_qb, lam) * em
        fp_val = (ln_1pl - ln_l) + eval_poly_qb(self.v_qb, lam) * em
        return f_val, fp_val

    def r_centered_hi(self, a_q: Fraction, b_q: Fraction) -> QBall:
        m_q = (a_q + b_q) / 2
        rad_q = max(b_q - m_q, m_q - a_q)
        m = QBall.from_fraction(m_q)
        rad = QBall.from_fraction(rad_q)
        n = len(self.r_qb)
        mpow = [QB_ONE]
        for _ in range(n):
            mpow.append(mpow[-1] * m)
        t0 = QB_ZERO
        for j in range(n):
            if self.r_q[j] != 0:
                t0 = t0 + self.r_qb[j] * mpow[j]
        tail_abs = QB_ZERO
        rad_pow = QB_ONE
        for k in range(1, n):
            rad_pow = rad_pow * rad
            tk = QB_ZERO
            for j in range(k, n):
                if self.r_q[j] != 0:
                    tk = tk + self.r_qb[j].mul_int(math.comb(j, k)) * mpow[j - k]
            tail_abs = tail_abs + tk.abs_upper() * rad_pow
        v = t0 + tail_abs
        return QBall(v.hi, v.hi)

    def verify_concave_on_interval(self, a_q: Fraction, b_q: Fraction) -> tuple[bool, QBall]:
        a = QBall.from_fraction(a_q)
        b = QBall.from_fraction(b_q)
        hpp_hi = (-QB_ONE) / (b * (QB_ONE + b))
        r_hi = self.r_centered_hi(a_q, b_q)
        if r_hi.hi > 0:
            em_a = qb_exp(-a)
            bound = QBall((hpp_hi + r_hi * QBall(em_a.hi, em_a.hi)).hi)
        else:
            em_b = qb_exp(-b)
            bound = QBall((hpp_hi + r_hi * QBall(em_b.lo, em_b.lo)).hi)
        return bound.lt_zero(), bound

    def verify_strictly_concave_on_0_to_1(self, n_sub: int = 800) -> tuple[bool, QBall, str]:
        b0_q = Fraction(1, n_sub)
        b0 = QBall.from_fraction(b0_q)
        hpp0_hi = (-QB_ONE) / (b0 * (QB_ONE + b0))
        r0_hi = self.r_centered_hi(Fraction(0), b0_q)
        if r0_hi.hi > 0:
            bound0 = QBall((hpp0_hi + r0_hi).hi)
        else:
            em_b0 = qb_exp(-b0)
            bound0 = QBall((hpp0_hi + r0_hi * QBall(em_b0.lo, em_b0.lo)).hi)
        if not bound0.lt_zero():
            return False, bound0, f"Concavity failed on (0, 1/{n_sub}]"
        worst = bound0
        for k in range(1, n_sub):
            ok, fpp_hi = self.verify_concave_on_interval(Fraction(k, n_sub), Fraction(k + 1, n_sub))
            if fpp_hi.hi > worst.hi:
                worst = fpp_hi
            if not ok:
                return False, worst, f"Concavity failed on [{k}/{n_sub}, {(k+1)}/{n_sub}]"
        return True, worst, "OK"

    def fp_float(self, m: float) -> float:
        p = sum(c * (m ** (j + 1)) for j, c in enumerate(self.cs_f))
        dp = sum((j + 1) * c * (m ** j) for j, c in enumerate(self.cs_f))
        return math.log1p(1.0 / m) + (dp - p) * math.exp(-m)

    def f_float(self, m: float) -> float:
        p = sum(c * (m ** (j + 1)) for j, c in enumerate(self.cs_f))
        return (1.0 + m) * math.log1p(m) - m * math.log(m) + p * math.exp(-m)

    def root_fp_float(self, target: float, hint: float | None = None) -> float:
        if target <= self._fp1_f:
            return 1.0
        if hint is not None and 0.0 < hint <= 1.0:
            lo = max(1e-300, hint * 0.999)
            hi = min(1.0, hint * 1.001)
            if self.fp_float(lo) > target >= self.fp_float(hi):
                for _ in range(28):
                    mid = 0.5 * (lo + hi)
                    if self.fp_float(mid) > target:
                        lo = mid
                    else:
                        hi = mid
                return hi
        lo, hi = 1e-300, 1.0
        for _ in range(56):
            mid = math.sqrt(lo) * math.sqrt(hi) if hi / lo > 4.0 else 0.5 * (lo + hi)
            if self.fp_float(mid) > target:
                lo = mid
            else:
                hi = mid
        return hi

    def suggest_witness_float(self, x_val: float) -> tuple[float, float, float]:
        w = -math.log(x_val)
        mB = self.root_fp_float(w)
        vB = -(self.f_float(mB) - mB * w)
        if w >= self._g1_f:
            mA = 1.0
        else:
            lo, hi = 1e-300, 1.0
            for _ in range(56):
                mid = math.sqrt(lo) * math.sqrt(hi) if hi / lo > 4.0 else 0.5 * (lo + hi)
                if (self.f_float(mid) - mid * self.fp_float(mid)) < w:
                    lo = mid
                else:
                    hi = mid
            mA = hi
        vA = (w - self.f_float(mA)) / mA
        ly = max(min(vA, vB, 0.0), math.log1p(-x_val))
        return ly, mA, mB

    def tail_A_reg_ub(self, mu0_q: Fraction) -> QBall:
        mu0 = QBall.from_fraction(mu0_q)
        p1 = QBall.from_fraction(self.cs_q[0])
        require(self.cs_q[0] < 0, "F03 p1 must be < 0")
        extra = QB_ZERO
        for j, cq in enumerate(self.cs_q[1:], start=2):
            extra = extra + QBall.from_fraction(abs(cq) * (mu0_q ** (j - 1)))
        v = QB_ONE + mu0.div_int_pos(2) + p1 * qb_exp(-mu0) + extra
        return QBall(v.hi, v.hi)


class SmoothExpPolyFStdlib:
    """Globally C^inf F(lam) = lam*ln(1/lam) + sum_{k=1}^d p_k lam^k + sum_{j=1}^r c_j(1 - e^{-a_j lam})."""

    def __init__(self, p_strs: list[str], c_strs: list[str], alpha_strs: list[str], name: str = "F") -> None:
        self.name = name
        require(len(c_strs) == len(alpha_strs), f"{name}: len(c_exp) != len(alphas)")
        require(len(p_strs) >= 1, f"{name}: empty polynomial coefficients")
        self.p_q = [parse_fraction_strict(s, f"{name}.p[{i}]") for i, s in enumerate(p_strs)]
        self.c_q = [parse_fraction_strict(s, f"{name}.c_exp[{i}]") for i, s in enumerate(c_strs)]
        self.al_q = [parse_fraction_strict(s, f"{name}.alphas[{i}]") for i, s in enumerate(alpha_strs)]
        for j, aq in enumerate(self.al_q):
            require(aq > 0, f"{name}.alphas[{j}] must be > 0")

        self.d = len(self.p_q)
        self.r = len(self.c_q)
        self.p_qb = [QBall.from_fraction(q) for q in self.p_q]
        self.dp_qb = [QBall.from_fraction(Fraction(k + 1) * self.p_q[k]) for k in range(self.d)]
        self.ddp_q = [Fraction((k + 1) * k) * self.p_q[k] for k in range(1, self.d)]
        self.ddp_qb = [QBall.from_fraction(q) for q in self.ddp_q]
        self.c_qb = [QBall.from_fraction(q) for q in self.c_q]
        self.al_qb = [QBall.from_fraction(q) for q in self.al_q]
        self.ca_qb = [QBall.from_fraction(self.c_q[j] * self.al_q[j]) for j in range(self.r)]
        self.ca2_qb = [QBall.from_fraction(self.c_q[j] * (self.al_q[j] ** 2)) for j in range(self.r)]
        self.ca3_qb = [QBall.from_fraction(self.c_q[j] * (self.al_q[j] ** 3)) for j in range(self.r)]
        self.ca4_abs_qb = [QBall.from_fraction(abs(self.c_q[j]) * (self.al_q[j] ** 4)) for j in range(self.r)]
        self.is_pow2_chain = (self.al_q == [Fraction(1 << j) for j in range(self.r)])

        self.g1_q = self.p_q[0] + sum((self.c_q[j] * self.al_q[j] for j in range(self.r)), Fraction(0))
        self.s0_q = self.g1_q - 1
        self.gpp0_q = (2 * self.p_q[1] if self.d >= 2 else Fraction(0)) - sum(
            (self.c_q[j] * (self.al_q[j] ** 2) for j in range(self.r)), Fraction(0)
        )

        self.p_f = [float(q) for q in self.p_q]
        self.c_f = [float(q) for q in self.c_q]
        self.al_f = [float(q) for q in self.al_q]
        self._fp1_f = self.fp_float(1.0)
        self._g1_f = self.f_float(1.0) - self._fp1_f

    def _eval_exps(self, lam: QBall) -> list[QBall]:
        if self.is_pow2_chain and self.r >= 1:
            e1 = qb_exp(-lam)
            out = [e1]
            for _ in range(1, self.r):
                out.append(out[-1].square_pos())
            return out
        return [qb_exp(-(a * lam)) for a in self.al_qb]

    def F_and_Fp(self, lam: QBall) -> tuple[QBall, QBall]:
        exps = self._eval_exps(lam)
        ln_inv = qb_ln(QB_ONE / lam)
        f_acc = lam * ln_inv + lam * eval_poly_qb(self.p_qb, lam)
        fp_acc = ln_inv - QB_ONE + eval_poly_qb(self.dp_qb, lam)
        for j in range(self.r):
            f_acc = f_acc + self.c_qb[j] * (QB_ONE - exps[j])
            fp_acc = fp_acc + self.ca_qb[j] * exps[j]
        return f_acc, fp_acc

    def F(self, lam: QBall) -> QBall:
        return self.F_and_Fp(lam)[0]

    def Fp(self, lam: QBall) -> QBall:
        return self.F_and_Fp(lam)[1]

    def verify_concave_on_tail(self, l0_q: Fraction) -> tuple[bool, QBall]:
        r_gpp_q = sum(
            (Fraction((k + 1) * k) * abs(self.p_q[k]) * (l0_q ** (k - 2)) for k in range(2, self.d)),
            Fraction(0),
        ) + sum((abs(self.c_q[j]) * (self.al_q[j] ** 3) for j in range(self.r)), Fraction(0))
        l0 = QBall.from_fraction(l0_q)
        v = (-QB_ONE) / l0 + QBall.from_fraction(self.gpp0_q) + QBall.from_fraction(r_gpp_q) * l0
        bound = QBall(v.hi, v.hi)
        return bound.lt_zero(), bound

    def verify_concave_on_interval(self, a_q: Fraction, b_q: Fraction) -> tuple[bool, QBall]:
        m_q = (a_q + b_q) / 2
        rad_q = max(b_q - m_q, m_q - a_q)
        a = QBall.from_fraction(a_q)
        b = QBall.from_fraction(b_q)
        m = QBall.from_fraction(m_q)
        rad = QBall.from_fraction(rad_q)

        n_ddp = len(self.ddp_qb)
        mpow = [QB_ONE]
        for _ in range(n_ddp):
            mpow.append(mpow[-1] * m)
        t0 = QB_ZERO
        for j in range(n_ddp):
            t0 = t0 + self.ddp_qb[j] * mpow[j]
        poly_tail = QB_ZERO
        rad_pow = QB_ONE
        for k in range(1, n_ddp):
            rad_pow = rad_pow * rad
            tk = QB_ZERO
            for j in range(k, n_ddp):
                tk = tk + self.ddp_qb[j].mul_int(math.comb(j, k)) * mpow[j - k]
            poly_tail = poly_tail + tk.abs_upper() * rad_pow
        poly_ddp_hi = QBall((t0 + poly_tail).hi)

        exps_m = self._eval_exps(m)
        exps_a = self._eval_exps(a)
        e_dd_m = QB_ZERO
        e_ddd_m = QB_ZERO
        e_dddd_sup = QB_ZERO
        for j in range(self.r):
            e_dd_m = e_dd_m - self.ca2_qb[j] * exps_m[j]
            e_ddd_m = e_ddd_m + self.ca3_qb[j] * exps_m[j]
            e_dddd_sup = e_dddd_sup + self.ca4_abs_qb[j] * QBall(exps_a[j].hi)
        rad2_half = rad.square_pos().div_int_pos(2)
        exp_dd_hi = QBall((e_dd_m + e_ddd_m.abs_upper() * rad + e_dddd_sup * rad2_half).hi)

        bound = QBall(((-QB_ONE) / b + poly_ddp_hi + exp_dd_hi).hi)
        return bound.lt_zero(), bound

    def verify_strictly_concave_on_0_to_1(self, l0_q: Fraction) -> tuple[bool, QBall, str]:
        ok_tail, fpp_tail = self.verify_concave_on_tail(l0_q)
        if not ok_tail:
            return False, fpp_tail, f"Concavity failed on (0, {l0_q}]"
        worst = fpp_tail
        segments = []
        s1 = Fraction(1, 50)
        s2 = Fraction(1, 10)
        if l0_q < s1:
            segments.append((l0_q, s1, 50))
            segments.append((s1, s2, 160))
            segments.append((s2, Fraction(1), 600))
        elif l0_q < s2:
            segments.append((l0_q, s2, 160))
            segments.append((s2, Fraction(1), 600))
        else:
            segments.append((l0_q, Fraction(1), 600))

        for lo_q, hi_q, n_seg in segments:
            step = (hi_q - lo_q) / n_seg
            for k in range(n_seg):
                ok, fpp_hi = self.verify_concave_on_interval(lo_q + k * step, lo_q + (k + 1) * step)
                if fpp_hi.hi > worst.hi:
                    worst = fpp_hi
                if not ok:
                    return False, worst, f"Concavity failed near {float(lo_q + k*step):.6f}"
        return True, worst, "OK"

    def tail_A_reg_ub(self, mu0_q: Fraction) -> QBall:
        """Rigorous supremum upper bound for (F(mu) - mu*ln(1/mu))/mu over ALL mu in (0, mu0]."""
        r_g_q = sum(
            (abs(self.p_q[k]) * (mu0_q ** (k - 2)) for k in range(2, self.d)), Fraction(0)
        ) + sum((abs(self.c_q[j]) * (self.al_q[j] ** 3) for j in range(self.r)), Fraction(0)) / 6
        slope_ub = self.gpp0_q / 2 + r_g_q * mu0_q
        val_q = self.g1_q + (slope_ub * mu0_q if slope_ub > 0 else Fraction(0))
        v = QBall.from_fraction(val_q)
        return QBall(v.hi, v.hi)

    def f_float(self, m: float) -> float:
        acc = m * math.log(1.0 / m)
        for k, pk in enumerate(self.p_f, 1):
            acc += pk * (m ** k)
        for cj, aj in zip(self.c_f, self.al_f):
            acc += cj * (-math.expm1(-aj * m))
        return acc

    def fp_float(self, m: float) -> float:
        acc = math.log(1.0 / m) - 1.0
        for k, pk in enumerate(self.p_f, 1):
            acc += k * pk * (m ** (k - 1))
        for cj, aj in zip(self.c_f, self.al_f):
            acc += cj * aj * math.exp(-aj * m)
        return acc

    def root_fp_float(self, target: float, hint: float | None = None) -> float:
        if target <= self._fp1_f:
            return 1.0
        if hint is not None and 0.0 < hint <= 1.0:
            lo = max(1e-300, hint * 0.999)
            hi = min(1.0, hint * 1.001)
            if self.fp_float(lo) > target >= self.fp_float(hi):
                for _ in range(28):
                    mid = 0.5 * (lo + hi)
                    if self.fp_float(mid) > target:
                        lo = mid
                    else:
                        hi = mid
                return hi
        lo, hi = 1e-300, 1.0
        for _ in range(56):
            mid = math.sqrt(lo) * math.sqrt(hi) if hi / lo > 4.0 else 0.5 * (lo + hi)
            if self.fp_float(mid) > target:
                lo = mid
            else:
                hi = mid
        return hi

    def suggest_witness_float(self, x_val: float) -> tuple[float, float, float]:
        w = -math.log(x_val)
        mB = self.root_fp_float(w)
        vB = -(self.f_float(mB) - mB * w)
        if w >= self._g1_f:
            mA = 1.0
        else:
            lo, hi = 1e-300, 1.0
            for _ in range(56):
                mid = math.sqrt(lo) * math.sqrt(hi) if hi / lo > 4.0 else 0.5 * (lo + hi)
                if (self.f_float(mid) - mid * self.fp_float(mid)) < w:
                    lo = mid
                else:
                    hi = mid
            mA = hi
        vA = (w - self.f_float(mA)) / mA
        ly = max(min(vA, vB, 0.0), math.log1p(-x_val))
        return ly, mA, mB


def log_X_qb(s: QBall, one_minus_m: QBall, ln_one_minus_m: QBall) -> QBall:
    one_m_es = QB_ONE - qb_exp(-s)
    require(one_m_es.gt_zero(), "1 - e^{-s} not > 0")
    return qb_ln(one_m_es) / one_minus_m + ln_one_minus_m


def convex_inf_lb_qb(reg: Any, alpha: QBall, beta: QBall, witness_m: float) -> QBall:
    m_f = min(1.0, max(1e-300, float(witness_m)))
    mf = Fraction(m_f)
    if mf <= 0:
        mf = Fraction(1, 10 ** 300)
    if mf > 1:
        mf = Fraction(1, 1)
    mu = QBall.from_fraction(mf)
    f_val, fp_val = reg.F_and_Fp(mu)
    G_val = alpha + beta * mu - f_val
    Gp_val = beta - fp_val
    if mf == 1:
        gp_pos = Gp_val.hi if Gp_val.hi > 0 else 0
        return QBall(G_val.lo - gp_pos)
    width = qb_max(mu, QB_ONE - mu)
    err = Gp_val.abs_upper() * width
    return QBall(G_val.lo - err.hi)


def verify_pair_in_region_qb(
    reg: Any, x: QBall, y: QBall, mA_hint: float | None = None, mB_hint: float | None = None
) -> tuple[bool, str, QBall]:
    """Strict 0 < x < 1 AND 0 < y < 1 domain check before ES or envelope checks."""
    if not (x.gt_zero() and x.lt_one() and y.gt_zero() and y.lt_one()):
        return False, "domain_error", QBall.from_int(-1)
    es_rem = QB_ONE - x - y
    if es_rem.lo >= 0:
        return True, "ES", QBall(es_rem.lo)
    if reg is None:
        return False, "ES_only", QBall(es_rem.lo)
    lx = qb_ln(x)
    ly = qb_ln(y)
    mA = reg.root_fp_float(-(ly.lo / ONE_I), hint=mA_hint)
    mB = mB_hint if mB_hint is not None else reg.root_fp_float(-(lx.lo / ONE_I))
    vA = convex_inf_lb_qb(reg, -lx, -ly, mA)
    vB = convex_inf_lb_qb(reg, -ly, -lx, mB)
    margin = qb_min(vA, vB)
    return (vA.gt_zero() and vB.gt_zero()), "env", QBall(margin.lo)


def build_region_stdlib(reg_spec: dict | None) -> Any:
    if reg_spec is None:
        return None
    if reg_spec.get("kind") == "F03":
        return SmoothPerturbedHStdlib(["-0.25", "0.03", "0.08"], name="F03_Thm1")
    if reg_spec.get("schema") == "e77_smooth_cert_v1":
        return SmoothExpPolyFStdlib(
            reg_spec["p"], reg_spec["c_exp"], reg_spec["alphas"], name=f"Stage{reg_spec['stage']}_reg"
        )
    return SmoothPerturbedHStdlib([reg_spec["P1"]] + list(reg_spec["a"]), name="legacy_reg")


# ==============================================================================
# Stage 1: AST Zero-Check, Hygiene & Cross-Document Parity
# ==============================================================================

def verify_markdown_parity(bundle_root: Path) -> int:
    """Verify title/keywords/bib parity plus live cert-derived headline bounds across all bundle docs."""
    rd = (bundle_root / "README.md").read_text(encoding="utf-8")
    ms = (bundle_root / "MANUSCRIPT.md").read_text(encoding="utf-8")
    ee = (bundle_root / "EXPLAINER_EVERYONE.md").read_text(encoding="utf-8")
    ek = (bundle_root / "EXPLAINER_KIDS.md").read_text(encoding="utf-8")
    pr = (bundle_root / "PROVENANCE.md").read_text(encoding="utf-8")
    cff = (bundle_root / "CITATION.cff").read_text(encoding="utf-8")

    require(f"# {EXPECTED_TITLE}" in rd and f"# {EXPECTED_TITLE}" in ms, "H1 title mismatch in README/MANUSCRIPT")
    require(f'title: "{EXPECTED_TITLE}"' in cff, "Title mismatch in CITATION.cff")
    for kw in EXPECTED_KEYWORDS:
        require(f'"{kw}"' in cff, f"CITATION.cff missing keyword {kw!r}")

    require(
        "root cryptographic integrity anchor" in rd.lower() and "root cryptographic integrity anchor" in ms.lower(),
        "Missing root cryptographic integrity anchor notice",
    )
    for tag in ("PROVED", "PAPER PROOF", "COMPUTED", "CITED", "OPEN"):
        require(tag in ms and tag in rd, f"Missing claim taxonomy tag {tag}")
    for thm in EXPECTED_THEOREMS:
        short_nm = thm.split(".", 1)[1]
        require(short_nm in ms, f"Lean theorem {short_nm} missing from MANUSCRIPT.md Formal-to-Informal Bridge")

    ms_refs: dict[int, str] = {}
    for line in ms.splitlines():
        m = re.match(r"^\[(\d+)\]\s+(.+)$", line.strip())
        if m:
            ms_refs[int(m.group(1))] = m.group(2)
    require(set(ms_refs.keys()) == set(BIBLIOGRAPHY_ANCHORS.keys()), f"Bibliography numbering mismatch: {sorted(ms_refs)}")
    for idx_r, (tok, yr) in BIBLIOGRAPHY_ANCHORS.items():
        line_txt = ms_refs[idx_r]
        require(tok in line_txt and yr in line_txt, f"Reference [{idx_r}] missing ({tok}, {yr})")
    require("[1]" in pr and f"[{len(BIBLIOGRAPHY_ANCHORS)}]" in pr, "PROVENANCE.md bibliography attribution incomplete")

    pred = json.loads((bundle_root / "data" / "study_predictions_archive.json").read_text(encoding="utf-8"))
    require(pred.get("external_timestamp_authority") is False, "study_predictions_archive must set external_timestamp_authority=false")
    require(PREDICTIONS_SHA256 in json.dumps(pred), "Missing pre-registered predictions SHA-256")

    # Compute live 30d/20d/16d/6d ceilings directly from data/smooth_stage1..5_cert.json
    stage_ceil30: list[str] = []
    stage_floor30: list[str] = []
    stage_ceil20: list[str] = []
    stage_ceil16: list[str] = []
    stage_ceil6: list[str] = []
    s5_dict: dict[str, Any] = {}
    for st in range(1, 6):
        cert = json.loads((bundle_root / "data" / f"smooth_stage{st}_cert.json").read_text(encoding="utf-8"))
        if st == 5:
            s5_dict = cert
        fc = SmoothExpPolyFStdlib(cert["p"], cert["c_exp"], cert["alphas"], name=f"ParityStage{st}")
        ef1 = qb_exp(fc.F(QB_ONE))
        stage_ceil30.append(ef1.to_decimal_str(30, upper=True))
        stage_floor30.append(ef1.to_decimal_str(30, upper=False))
        stage_ceil20.append(ef1.to_decimal_str(20, upper=True))
        stage_ceil16.append(ef1.to_decimal_str(16, upper=True))
        stage_ceil6.append(ef1.to_decimal_str(6, upper=True))

    s5_c30 = stage_ceil30[4]
    s5_c20 = stage_ceil20[4]
    s5_c16 = stage_ceil16[4]
    s5_c6 = stage_ceil6[4]
    lean_s5_ub12 = "3.770755719128"
    gnnw_base = "3.7992027396"
    grin_base = "3.7919937"
    grin_full = "3.791993699438612"
    hm_base = "3.6960839126"

    required_by_doc: dict[str, tuple[str, tuple[str, ...]]] = {
        "README.md": (rd, (s5_c30, s5_c20, lean_s5_ub12, stage_ceil30[0], stage_ceil30[1], stage_ceil30[2], stage_ceil30[3], gnnw_base, grin_base)),
        "MANUSCRIPT.md": (ms, (s5_c30, s5_c20, lean_s5_ub12, stage_ceil30[0], stage_ceil30[1], stage_ceil30[2], stage_ceil30[3], gnnw_base, grin_full, hm_base) + tuple(s5_dict["p"]) + tuple(s5_dict["c_exp"])),
        "EXPLAINER_EVERYONE.md": (ee, (s5_c30, s5_c6, gnnw_base, grin_base)),
        "EXPLAINER_KIDS.md": (ek, (s5_c16, s5_c6, gnnw_base[:6], grin_base[:6])),
        "PROVENANCE.md": (pr, (s5_c30, s5_c20, lean_s5_ub12, stage_ceil30[0], gnnw_base, grin_full, PREDICTIONS_SHA256)),
    }
    for doc_name, (doc_txt, reqs) in required_by_doc.items():
        for needle in reqs:
            require(needle in doc_txt, f"Headline bound/coefficient parity missing {needle!r} in {doc_name}")

    allowed_bounds = set(stage_ceil30 + stage_floor30 + stage_ceil20 + stage_ceil16 + stage_ceil6) | {
        lean_s5_ub12,
        "3.781161", "3.772312", "3.771178", "3.770807", "3.770756", "3.7707557",
        "3.7707", "3.7708", "3.7709", "3.771", "3.772", "3.7725", "3.7729317",
        "3.779126123854700817", "3.779126", "3.7791", "3.779277162782840647", "3.7793",
        "3.788508263759093155", "3.788508", "3.78233", "3.7825", "3.78018",
        gnnw_base, "3.799202739615937197", "3.79920273961593719717", "3.79920273961593719718", "3.7992027397", "3.7992",
        grin_base, grin_full, "3.792", "3.7919",
        hm_base, "3.69608", "3.6961", "3.696",
        "3.770",
    }
    for doc_name, (doc_txt, _reqs) in required_by_doc.items():
        for tok in re.findall(r"(?<![.\d])3\.(?:7[0-9]{2,}|69[0-9]{1,})(?![0-9]*[eE][+-])", doc_txt):
            require(tok in allowed_bounds, f"Unverified/tampered headline bound {tok!r} in {doc_name}")

    return len(ms_refs)


def stage1_ast_hygiene_and_parity(exact_stdlib: bool) -> dict[str, Any]:
    t0 = time.perf_counter()
    v_path = Path(__file__).resolve()
    v_src = v_path.read_text(encoding="utf-8")
    tree = ast.parse(v_src, filename="scripts/verify_bundle.py")
    assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(len(assert_lines) == 0, f"Forbidden AST assert nodes found at lines: {assert_lines}")

    top_third_party: list[str] = []
    if isinstance(tree, ast.Module):
        for stmt in tree.body:
            if isinstance(stmt, ast.Import):
                for al in stmt.names:
                    root = al.name.split(".")[0]
                    if root in KNOWN_THIRD_PARTY:
                        top_third_party.append(root)
            elif isinstance(stmt, ast.ImportFrom) and stmt.level == 0:
                root = (stmt.module or "").split(".")[0]
                if root in KNOWN_THIRD_PARTY:
                    top_third_party.append(root)
    require(len(top_third_party) == 0, f"Third-party top-level import forbidden: {top_third_party}")

    if exact_stdlib:
        loaded_third = sorted(m for m in sys.modules if m.split(".")[0] in KNOWN_THIRD_PARTY)
        require(len(loaded_third) == 0, f"--exact-stdlib loaded third-party modules: {loaded_third}")

    text_exts = {".md", ".txt", ".py", ".lean", ".json", ".cff", ".toml"}
    forbidden_token_prefixes = {
        "10f6eb1e43c6",
        "10ff296f74d9",
        "11376b7e2acf",
        "2f442bbb7173",
        "44eb92b46360",
        "4e773c5857d5",
        "50648a3dbf3c",
        "54a85d2ae7b0",
        "57de4cf40144",
        "5d72436256ad",
        "60965168ce76",
        "76c6fa1f38a8",
        "7d3194f79e64",
        "90642c3dd333",
        "94a168d2da57",
        "9bc8a6801158",
        "ac0a3dfd6ddd",
        "add92b9cde2b",
        "b6eb1fde00f4",
        "c70eca6b0f88",
        "c857d09db23e",
        "d64d7197dff2",
        "fc52fabe94c0",
    }
    bad_hype = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.I)
    local_path_rx = re.compile(
        r"(?<![A-Za-z0-9_])[A-Za-z]:(?:\\(?!(?:[nrt\"'\\]|"
        r"(?:mathbb|mathbf|mathrm|mathcal|mathfrak|operatorname|text|left|right)\b))|/(?!/))|"
        r"(?:^|[\s'\"(`])(?:/Users/|/home/|\\Users\\|Workbench\\|research" + r"-outputs\\|release-bundles\\)"
    )
    email_rx = re.compile(r"\b([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,})\b")

    checked_text = 0
    for p in sorted(BUNDLE_ROOT.rglob("*")):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        rel = p.relative_to(BUNDLE_ROOT).as_posix()
        if p.suffix.lower() in text_exts or p.name == "lean-toolchain":
            raw = p.read_bytes()
            require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {rel}")
            require(b"\r" not in raw, f"CR/CRLF found in {rel}")
            txt = raw.decode("utf-8")
            checked_text += 1
            for tok in re.findall(r"[A-Za-z0-9_-]{3,}", txt):
                h_tok = hashlib.sha256(tok.lower().encode("utf-8")).hexdigest()[:12]
                require(h_tok not in forbidden_token_prefixes, f"Forbidden token hash {h_tok} in {rel}")
            for em in email_rx.finditer(txt):
                addr = em.group(1).lower()
                require(addr == "hello@gocheckyourself.org", f"Disallowed email address {addr!r} in {rel}")
            require(local_path_rx.search(txt) is None, f"Drive or workspace path leak in {rel}")
            if rel.endswith(".md"):
                in_fence = False
                for idx_l, line in enumerate(txt.splitlines(), 1):
                    if line.strip().startswith("```"):
                        in_fence = not in_fence
                        continue
                    if in_fence or re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", line):
                        continue
                    for rm in bad_hype.finditer(line):
                        w = rm.group(1).lower()
                        tail = line[rm.end():rm.end() + 18].lower()
                        if w == "first" and tail.startswith(("-order", " order", "-principles", " principles")):
                            continue
                        if w == "universal" and tail.startswith((" quantifier", " covering", " property", " enveloping")):
                            continue
                        raise VerificationError(f"Restricted word {rm.group(1)!r} at {rel}:{idx_l}")

    bib_count = verify_markdown_parity(BUNDLE_ROOT)
    el = time.perf_counter() - t0
    return {"pass": True, "ast_asserts": 0, "text_files_scanned": checked_text, "bib_count": bib_count, "elapsed_sec": round(el, 3)}


# ==============================================================================
# Stage 2: Smooth 5-Stage Bootstrap Verification + Literature Checks
# ==============================================================================

def verify_smooth_cert_stdlib(cert_dict: dict[str, Any], reg_spec: dict[str, Any] | None, stage_label: str) -> dict[str, Any]:
    t0 = time.perf_counter()
    try:
        require(cert_dict.get("schema") == "e77_smooth_cert_v1", "Unexpected schema")
        Fc = SmoothExpPolyFStdlib(cert_dict["p"], cert_dict["c_exp"], cert_dict["alphas"], name=stage_label)

        l0_q = parse_fraction_strict(cert_dict["l0"], "l0")
        cM_q = parse_fraction_strict(cert_dict["c_M"], "c_M")
        gY_q = parse_fraction_strict(cert_dict["gamma_Y"], "gamma_Y")
        require(0 < l0_q < 1, "l0 out of (0,1)")
        require(cM_q > 0 and cM_q * l0_q < 1, "c_M*l0 out of (0,1)")
        require(gY_q > 0 and gY_q * l0_q < 1, "gamma_Y*l0 out of (0,1)")

        ok_out, out_fpp_worst, msg_out = Fc.verify_strictly_concave_on_0_to_1(l0_q)
        require(ok_out, f"Output concavity failed: {msg_out}")

        reg = build_region_stdlib(reg_spec)
        if reg is not None:
            if isinstance(reg, SmoothExpPolyFStdlib):
                reg_l0 = parse_fraction_strict(reg_spec["l0"], "reg.l0")  # type: ignore[index]
                ok_reg, _, msg_reg = reg.verify_strictly_concave_on_0_to_1(reg_l0)
            else:
                ok_reg, _, msg_reg = reg.verify_strictly_concave_on_0_to_1(800)
            require(ok_reg, f"Region concavity failed: {msg_reg}")
            require(reg.Fp(QB_ONE).gt_zero(), "Region F'(1) <= 0")

        nodes_q = [parse_fraction_strict(s, f"nodes[{i}]") for i, s in enumerate(cert_dict["nodes"])]
        require(len(cert_dict["M"]) == len(nodes_q), "len(M) != len(nodes)")
        require(nodes_q[0] == l0_q and nodes_q[-1] == 1, "Invalid node endpoints")
        for i in range(len(nodes_q) - 1):
            require(nodes_q[i] < nodes_q[i + 1], f"Nodes not strictly increasing at {i}")
        require(cert_dict["M"][0] is None, "Expected M[0] is null")
        M_q = [cM_q * l0_q] + [parse_fraction_strict(s, f"M[{i}]") for i, s in enumerate(cert_dict["M"][1:], 1)]

        # Analytic tail on (0, l0]
        R_g_q = sum(
            (abs(Fc.p_q[k]) * (l0_q ** (k - 2)) for k in range(2, Fc.d)), Fraction(0)
        ) + sum((abs(Fc.c_q[j]) * (Fc.al_q[j] ** 3) for j in range(Fc.r)), Fraction(0)) / 6
        R_gp_q = sum(
            (Fraction(k + 1) * abs(Fc.p_q[k]) * (l0_q ** (k - 2)) for k in range(2, Fc.d)), Fraction(0)
        ) + sum((abs(Fc.c_q[j]) * (Fc.al_q[j] ** 3) for j in range(Fc.r)), Fraction(0)) / 2
        Asum_q = abs(Fc.gpp0_q) / 2 + R_g_q * l0_q
        Bsum_q = abs(Fc.gpp0_q) + R_gp_q * l0_q

        l0 = QBall.from_fraction(l0_q)
        s0 = QBall.from_fraction(Fc.s0_q)
        Asum = QBall.from_fraction(Asum_q)
        Bsum = QBall.from_fraction(Bsum_q)
        cM = QBall.from_fraction(cM_q)
        gY = QBall.from_fraction(gY_q)

        ln_inv_l0 = qb_ln(QB_ONE / l0)
        tf = ln_inv_l0 + QB_ONE + s0 - Asum * l0
        tfp = ln_inv_l0 + s0 - Bsum * l0
        require(tf.gt_zero() and tfp.gt_zero(), "Tail F/F' positivity failed")

        E1 = qb_exp(-s0 + Bsum * l0)
        E3 = qb_exp(-s0 - Bsum * l0)
        denom_E1 = QB_ONE - l0 * E1
        denom_c = QB_ONE - cM * l0
        require(denom_E1.gt_zero() and denom_c.gt_zero(), "Tail denominator <= 0")
        E2 = E1 / (denom_E1 * denom_c)
        c2 = cM / denom_c
        gamma_arg = QB_ONE - (l0 * (E2 + c2)).div_int_pos(2)
        require(gamma_arg.gt_zero(), "Tail 1 - l0*(E2+c2)/2 <= 0")

        require(reg is not None, "ES-only region cannot certify gamma_Y*lam tail")
        w_min = E3 + cM
        mu0_q = Fraction(1, 500)
        require(l0_q < mu0_q, "Require l0 < mu0=1/500")
        mu0 = QBall.from_fraction(mu0_q)
        A_reg = reg.tail_A_reg_ub(mu0_q)
        sideA_small = w_min - gY * qb_exp(A_reg - QB_ONE)
        Freg_mu0 = reg.F(mu0)
        Freg_1 = reg.F(QB_ONE)
        ln_inv_gYl0 = qb_ln(QB_ONE / (gY * l0))
        sideA_big = ln_inv_gYl0 - Freg_mu0 / mu0
        sideB = ln_inv_gYl0 - Freg_1
        require(sideA_small.gt_zero() and sideA_big.gt_zero() and sideB.gt_zero(), "Tail region containment failed")

        Kt = QB_ONE + s0 - Asum * l0 - (E2 + c2).div_int_pos(2) + (qb_ln(cM) + qb_ln(gY)).div_int_pos(2)
        require(Kt.gt_zero(), "Tail K_tail <= 0")

        n_cells = len(nodes_q) - 1
        min_rel_slack = None
        min_reg_margin = None
        n_es = 0
        n_env = 0

        def eval_node(idx: int):
            lam = QBall.from_fraction(nodes_q[idx])
            fv, fpv = Fc.F_and_Fp(lam)
            mv = QBall.from_fraction(M_q[idx])
            require(mv.gt_zero() and mv.lt_one(), f"M out of (0,1) at node {idx}")
            om = QB_ONE - mv
            return lam, fv, fpv, mv, om, qb_ln(mv), qb_ln(om)

        a, Fa, Fpa, Ma, oma, ln_Ma, ln_1mMa = eval_node(0)
        F0_val = Fa
        for i in range(n_cells):
            b, Fb, Fpb, Mb, omb, ln_Mb, ln_1mMb = eval_node(i + 1)
            Mlo = qb_min(Ma, Mb)
            Mhi = qb_max(Ma, Mb)
            require(Fpb.gt_zero() and Fa.gt_zero(), f"F<=0 or F'<=0 at cell {i}")

            om_lo = QB_ONE - Mlo
            om_hi = QB_ONE - Mhi
            ln_Mlo = qb_min(ln_Ma, ln_Mb)
            ln_1mM_for_Mlo = qb_max(ln_1mMa, ln_1mMb)
            ln_1mM_for_Mhi = qb_min(ln_1mMa, ln_1mMb)

            Xmax_pt = QBall(qb_exp(log_X_qb(Fpa, om_lo, ln_1mM_for_Mlo)).hi)
            require(Xmax_pt.lt_one(), f"Xmax >= 1 at cell {i}")
            lx_min = log_X_qb(Fpb, om_hi, ln_1mM_for_Mhi)

            x_f = Xmax_pt.hi / ONE_I
            ly_num, mA_hint, mB_hint = reg.suggest_witness_float(x_f)
            y0_f = math.exp(ly_num)
            ok_r = False
            kind = "none"
            reg_margin = QBall.from_int(-1)
            y_qb = QB_ZERO
            for shrink in (1.0 - 1e-10, 1.0 - 1e-9, 1.0 - 1e-8, 1.0 - 1e-6, 1.0 - 1e-4):
                y_cand = QBall.from_fraction(parse_fraction_strict(repr(y0_f * shrink), "y_cand"))
                ok_r, kind, reg_margin = verify_pair_in_region_qb(
                    reg, Xmax_pt, y_cand, mA_hint=mA_hint, mB_hint=mB_hint
                )
                if ok_r:
                    y_qb = y_cand
                    break
            require(ok_r, f"Region membership failed at cell {i}")
            if kind == "ES":
                n_es += 1
            else:
                n_env += 1
            if min_reg_margin is None or reg_margin.lo < min_reg_margin:
                min_reg_margin = reg_margin.lo

            lmy = ln_Mlo + qb_ln(y_qb)
            require(lmy.lt_zero(), f"ln(Mlo*y) not < 0 at cell {i}")
            phi_a = Fa + (a * lmy).div_int_pos(2)
            phi_b = Fb + (b * lmy).div_int_pos(2)
            psi_lb_iv = qb_min(phi_a, phi_b) + lx_min.div_int_pos(2)
            require(psi_lb_iv.gt_zero(), f"Cell psi <= 0 at cell {i}")
            rel = (QBall(psi_lb_iv.lo) / a).lo
            if min_rel_slack is None or rel < min_rel_slack:
                min_rel_slack = rel

            a, Fa, Fpa, Ma, oma, ln_Ma, ln_1mMa = b, Fb, Fpb, Mb, omb, ln_Mb, ln_1mMb

        require(Fpa.gt_zero() and F0_val.gt_zero(), "Endpoint positivity failed")
        F1_iv = Fa
        expF1_iv = qb_exp(F1_iv)
        return {
            "stage": stage_label,
            "pass": True,
            "elapsed_s": round(time.perf_counter() - t0, 3),
            "cells": n_cells,
            "n_ES": n_es,
            "n_env": n_env,
            "out_fpp_max_hi": out_fpp_worst.to_decimal_str(12, upper=True),
            "tail_K_lo": Kt.to_decimal_str(18, upper=False),
            "min_cell_rel_slack_lo": QBall(min_rel_slack).to_decimal_str(18, upper=False),  # type: ignore[arg-type]
            "min_region_margin_lo": QBall(min_reg_margin).to_decimal_str(18, upper=False),  # type: ignore[arg-type]
            "F1_lo": F1_iv.to_decimal_str(30, upper=False),
            "F1_hi": F1_iv.to_decimal_str(30, upper=True),
            "expF1_lo": expF1_iv.to_decimal_str(30, upper=False),
            "expF1_hi": expF1_iv.to_decimal_str(30, upper=True),
            "expF1_lo_i": expF1_iv.lo,
            "expF1_hi_i": expF1_iv.hi,
        }
    except VerificationError as exc:
        return {
            "stage": stage_label,
            "pass": False,
            "reason": str(exc),
            "elapsed_s": round(time.perf_counter() - t0, 3),
        }


def verify_legacy_cert_stdlib(cert_dict: dict[str, Any], reg_spec: dict[str, Any] | None, stage_label: str) -> dict[str, Any]:
    t0 = time.perf_counter()
    try:
        cs_strs = [cert_dict["P1"]] + list(cert_dict["a"])
        Fc = SmoothPerturbedHStdlib(cs_strs, name=stage_label)
        ok_out, _, msg_out = Fc.verify_strictly_concave_on_0_to_1(800)
        require(ok_out, f"Output concavity failed: {msg_out}")
        reg = build_region_stdlib(reg_spec)
        if reg is not None:
            ok_reg, _, msg_reg = reg.verify_strictly_concave_on_0_to_1(800)
            require(ok_reg, f"Region concavity failed: {msg_reg}")

        c_q = parse_fraction_strict(cert_dict["c"], "c")
        nodes_q = [parse_fraction_strict(s, f"nodes[{i}]") for i, s in enumerate(cert_dict["nodes"])]
        l0_q = nodes_q[0]
        require(len(cert_dict["M"]) == len(nodes_q) and l0_q > 0 and nodes_q[-1] == 1, "Bad nodes/M")
        for i in range(len(nodes_q) - 1):
            require(nodes_q[i] < nodes_q[i + 1], "Nodes not strictly increasing")
        P1_q = parse_fraction_strict(cert_dict["P1"], "P1")
        require(P1_q < 0 and c_q > 0 and c_q * l0_q < 1, "Tail P1 or c*l0 invalid")

        Asum_q = Fraction(0)
        B_q = abs(P1_q)
        for j, a_str in enumerate(cert_dict["a"]):
            q_exp = j + 2
            aq = abs(parse_fraction_strict(a_str, f"a[{j}]"))
            Asum_q += aq * (l0_q ** (q_exp - 2))
            B_q += aq * (Fraction(q_exp) * (l0_q ** (q_exp - 2)) + (l0_q ** (q_exp - 1)))
        l0 = QBall.from_fraction(l0_q)
        P1 = QBall.from_fraction(P1_q)
        B = QBall.from_fraction(B_q)
        Asum = QBall.from_fraction(Asum_q)
        c_qb = QBall.from_fraction(c_q)
        require((P1 + B * l0).lt_zero(), "P1 + B*l0 < 0 failed")
        E1 = qb_exp(-P1 + B * l0)
        denom_E1 = QB_ONE - l0 * E1
        denom_c = QB_ONE - c_qb * l0
        require(denom_E1.gt_zero() and denom_c.gt_zero(), "Tail denominator <= 0")
        E2 = E1 / (denom_E1 * denom_c)
        c2 = c_qb / denom_c
        E3 = (QB_ONE / (QB_ONE + l0)) * qb_exp(-(P1 + B * l0) * qb_exp(-l0))
        gamma_arg = QB_ONE - (l0 * (E2 + c2)).div_int_pos(2)
        require((E3 + c_qb).gt_zero() and gamma_arg.gt_zero(), "Tail gamma_arg <= 0")
        Kt = QB_ONE + P1 - Asum * l0 - (E2 + c2).div_int_pos(2) + (qb_ln(c_qb) + qb_ln((E3 + c_qb) * gamma_arg)).div_int_pos(2)
        tf = qb_ln(QB_ONE / l0) + QB_ONE + P1 - Asum * l0
        tfp = qb_ln(QB_ONE / l0) + P1 - B * l0
        require(Kt.gt_zero() and tf.gt_zero() and tfp.gt_zero(), "Tail inequality failed")
        return {"stage": stage_label, "pass": True, "elapsed_s": round(time.perf_counter() - t0, 3)}
    except VerificationError as exc:
        return {"stage": stage_label, "pass": False, "reason": str(exc), "elapsed_s": round(time.perf_counter() - t0, 3)}


def _check_poly_fails_two_sided_f03_qb(coeffs: list[str], lam_str: str, f03_reg: SmoothPerturbedHStdlib) -> tuple[bool, str]:
    """Verify via outward-rounded QBall adaptive branch-and-bound that sup_{M in (0,1)} psi(lam)/lam < 0 under R(F03)."""
    fc = SmoothPerturbedHStdlib(coeffs, name="lit_poly")
    lam_q = parse_fraction_strict(lam_str, "lam")
    lam = QBall.from_fraction(lam_q)
    fv, fpv = fc.F_and_Fp(lam)
    require(fpv.gt_zero(), f"F'(lam) <= 0 at {lam_str}")

    ln_1m_efp = qb_ln(QB_ONE - qb_exp(-fpv))
    require(ln_1m_efp.lt_zero(), f"Expected ln(1 - e^(-F')) < 0 at {lam_str}")

    # Branch 1: Left tail M in (0, M0] where M0 = 1e-25. Since X(M) <= 1 - e^{-F'}, ln M <= ln M0, ln Y <= 0.
    m0_q = Fraction(1, 10 ** 25)
    psi_left = fv + (ln_1m_efp + lam * qb_ln(QBall.from_fraction(m0_q))).div_int_pos(2)
    best_hi = (psi_left / lam).hi

    # Branch 3: Right tail M in [M1, 1) where M1 = 1 - 1e-6.
    # Because d/dM L_x(s, M) = ln(1-e^-s)/(1-M)^2 - 1/(1-M) < 0, L_x(s, M) <= L_x(s, M1), and ln M <= 0, ln Y <= 0.
    m1_q = Fraction(999999, 1000000)
    om1 = QB_ONE - QBall.from_fraction(m1_q)
    lx_right = log_X_qb(fpv, om1, qb_ln(om1))
    psi_right = fv + lx_right.div_int_pos(2)
    best_hi = max(best_hi, (psi_right / lam).hi)

    # Branch 2: Compact interior [M0, M1] via adaptive outward-rounded QBall bisection.
    def eval_box(mlo_q: Fraction, mhi_q: Fraction) -> int:
        mlo = QBall.from_fraction(mlo_q)
        mhi = QBall.from_fraction(mhi_q)
        om_lo = QB_ONE - mlo
        om_hi = QB_ONE - mhi
        lx_ub = log_X_qb(fpv, om_lo, qb_ln(om_lo))
        lx_lb = log_X_qb(fpv, om_hi, qb_ln(om_hi))
        x_lo = QBall(qb_exp(lx_lb).lo)
        require(lx_ub.lt_zero(), f"Expected ln X < 0 on [{mlo_q}, {mhi_q}] at lam={lam_str}")
        lx_mid_f = max(-690.0, min(-1e-12, 0.5 * (lx_lb.lo + lx_ub.hi) / ONE_I))
        x_mid = math.exp(lx_mid_f)
        _, mA_w, mB_w = f03_reg.suggest_witness_float(min(1.0 - 1e-12, max(1e-300, x_mid)))
        ly_ub = QB_ZERO
        for mw in (Fraction(mA_w), Fraction(mB_w), Fraction(1, 100), Fraction(1, 2), Fraction(1, 1)):
            mw_clamped = min(Fraction(1, 1), max(Fraction(1, 10 ** 30), mw))
            mu_qb = QBall.from_fraction(mw_clamped)
            f_mu = f03_reg.F(mu_qb)
            ly_ub = qb_min(ly_ub, qb_min((-lx_lb - f_mu) / mu_qb, -f_mu - mu_qb * lx_lb))
        if x_lo.lt_one():
            ly_ub = qb_max(ly_ub, qb_ln(QB_ONE - x_lo))
        psi_ub = fv + (lx_ub + lam * (qb_ln(mhi) + ly_ub)).div_int_pos(2)
        return (psi_ub / lam).hi

    stack: list[tuple[Fraction, Fraction, int]] = [(m0_q, Fraction(1, 1000), 0), (Fraction(1, 1000), m1_q, 0)]
    steps = 0
    while stack:
        a_q, b_q, depth = stack.pop()
        steps += 1
        require(steps <= 4000, f"Exceeded bisection budget at lam={lam_str}")
        r_hi = eval_box(a_q, b_q)
        if r_hi < 0:
            if r_hi > best_hi:
                best_hi = r_hi
        else:
            require(depth < 35, f"Bisection could not certify psi/lam < 0 near M in [{float(a_q)}, {float(b_q)}] at lam={lam_str}")
            mid_q = (a_q + b_q) / 2
            stack.append((mid_q, b_q, depth + 1))
            stack.append((a_q, mid_q, depth + 1))

    require(best_hi < 0, f"Expected max psi/lam < 0 at lam={lam_str}, got {best_hi}")
    return True, QBall(best_hi).to_decimal_str(8, upper=True)


def verify_literature_counterexamples_qb(lit: dict[str, Any]) -> dict[str, Any]:
    f03_reg = SmoothPerturbedHStdlib(["-0.25", "0.03", "0.08"], name="F03_lit")
    hm = lit["horizonmath_3696"]
    hm_pair = hm["counterexample_pair"]
    x696 = QBall.from_fraction(parse_fraction_strict(hm_pair["x"], "hm.x"))
    y696 = QBall.from_fraction(parse_fraction_strict(hm_pair["y"], "hm.y"))
    ok_696, _, m696 = verify_pair_in_region_qb(f03_reg, x696, y696)
    require(not ok_696, "HorizonMath 3.696 pair unexpectedly inside R(F03)")
    rc = hm_pair["random_coloring_witness"]
    nu = QBall.from_fraction(parse_fraction_strict(rc["nu"], "hm.nu"))
    p_696 = QBall.from_fraction(parse_fraction_strict(rc["p"], "hm.p"))
    lhs_696 = -(nu * qb_ln(x696)) - qb_ln(y696)
    rhs_rand = qb_min(-(nu * qb_ln(p_696)), -qb_ln(QB_ONE - p_696)).div_int_pos(2)
    require(lhs_696.hi < rhs_rand.lo, "HorizonMath 3.696 random-coloring refutation failed")
    hm_poly_fails = {
        lam_s: _check_poly_fails_two_sided_f03_qb(hm["p_coeffs"], lam_s, f03_reg)[1]
        for lam_s in hm["sound_two_sided_f03_fail_lambdas"]
    }

    gr = lit["grinsztajn_37919937"]
    al_grin = QBall.from_fraction(Fraction(gr["alpha_num"], gr["alpha_den"])) * qb_exp(-QB_ONE)
    x_v1a = QBall.from_fraction(parse_fraction_strict(gr["v1_lemma14_claim1_counterexample"]["x"], "gr.x1"))
    y_v1a = qb_exp(al_grin) * (QB_ONE - x_v1a)
    mu_v1a = x_v1a / (QB_ONE - x_v1a)
    F_v1_mu = (QB_ONE + mu_v1a) * qb_ln(QB_ONE + mu_v1a) - mu_v1a * qb_ln(mu_v1a) - al_grin * mu_v1a
    gap_v1a = -qb_ln(y_v1a) - mu_v1a * qb_ln(x_v1a) - F_v1_mu
    require(gap_v1a.lt_zero(), "v1 Lemma 14 Claim 1 counterexample check failed")

    c2 = gr["v1_lemma14_claim2_counterexample"]
    x_v1b = QBall.from_fraction(parse_fraction_strict(c2["x"], "gr.x2"))
    y_v1b = QB_ONE - x_v1b * qb_exp(-al_grin)
    ok_v1b, _, m_v1b = verify_pair_in_region_qb(f03_reg, x_v1b, y_v1b)
    require(not ok_v1b, "v1 Lemma 14 Claim 2 pair unexpectedly inside R(F03)")
    nu_b = QBall.from_fraction(parse_fraction_strict(c2["random_coloring_witness"]["nu"], "gr.nu"))
    p_b = QBall.from_fraction(parse_fraction_strict(c2["random_coloring_witness"]["p"], "gr.p"))
    lhs_b = -qb_ln(x_v1b) - nu_b * qb_ln(y_v1b)
    rhs_b = qb_min(-(nu_b * qb_ln(p_b)), -qb_ln(QB_ONE - p_b)).div_int_pos(2)
    require(lhs_b.hi < rhs_b.lo, "v1 Lemma 14 Claim 2 random-coloring refutation failed")
    gr_poly_fails = {
        lam_s: _check_poly_fails_two_sided_f03_qb(gr["coefficients"], lam_s, f03_reg)[1]
        for lam_s in gr["sound_two_sided_f03_fail_lambdas"]
    }

    return {
        "hm_3696_pair_margin_hi": m696.to_decimal_str(8, upper=True),
        "hm_3696_rand_gap_lo": (rhs_rand - lhs_696).to_decimal_str(8, upper=False),
        "hm_3696_poly_max_psi_lam_ub": hm_poly_fails,
        "grin_v1_claim1_gap_hi": gap_v1a.to_decimal_str(8, upper=True),
        "grin_v1_claim2_margin_hi": m_v1b.to_decimal_str(8, upper=True),
        "grin_poly_max_psi_lam_ub": gr_poly_fails,
    }


def verify_with_arb_crosscheck(smooth_certs: list[dict[str, Any]], stdlib_stages: list[dict[str, Any]], lit: dict[str, Any]) -> dict[str, Any]:
    """Lazily import flint and verify all 5 stages + literature counterexamples at 256-bit Arb precision."""
    import flint  # noqa: PLC0415

    flint.ctx.prec = 256
    arb = flint.arb
    fmpq = flint.fmpq

    def to_fmpq(val: object, nm: str) -> Any:
        fr = parse_fraction_strict(val, nm)
        return fmpq(fr.numerator, fr.denominator)

    def eval_poly_arb(coeffs: list[Any], x: Any) -> Any:
        acc = arb(0)
        for c in reversed(coeffs):
            acc = acc * x + c
        return acc

    class ArbPerturbedH:
        def __init__(self, cs_strs: list[str]) -> None:
            self.cs_q = [to_fmpq(s, "c") for s in cs_strs]
            self.p_q = [fmpq(0)] + self.cs_q
            self.dp_q = [fmpq(j) * self.p_q[j] for j in range(1, len(self.p_q))]
            self.ddp_q = [fmpq(j) * self.dp_q[j] for j in range(1, len(self.dp_q))]
            n = max(len(self.p_q), len(self.dp_q), len(self.ddp_q))
            def gq(lst: list[Any], idx: int) -> Any:
                return lst[idx] if idx < len(lst) else fmpq(0)
            self.p = [arb(c) for c in self.p_q]
            self.v = [arb(gq(self.dp_q, j) - gq(self.p_q, j)) for j in range(n)]
            self.r_q = [gq(self.ddp_q, j) - fmpq(2) * gq(self.dp_q, j) + gq(self.p_q, j) for j in range(n)]
            self.r = [arb(c) for c in self.r_q]
            self.cs_f = [float(Fraction(int(c.p), int(c.q))) for c in self.cs_q]

        def F(self, lam: Any) -> Any:
            one = arb(1)
            return (one + lam) * (one + lam).log() - lam * lam.log() + eval_poly_arb(self.p, lam) * (-lam).exp()

        def Fp(self, lam: Any) -> Any:
            one = arb(1)
            return (one + one / lam).log() + eval_poly_arb(self.v, lam) * (-lam).exp()

        def verify_strictly_concave_on_0_to_1(self, n_sub: int = 2000) -> bool:
            def r_hi(a: Any, b: Any) -> Any:
                m = arb(((a + b) / arb(2)).mid())
                rad = arb.max((b - m).abs_upper(), (m - a).abs_upper())
                n = len(self.r)
                mpow = [arb(1)]
                for _ in range(n):
                    mpow.append(mpow[-1] * m)
                t0 = sum((self.r[j] * mpow[j] for j in range(n) if self.r_q[j] != 0), arb(0))
                tail = arb(0)
                rp = arb(1)
                for k in range(1, n):
                    rp *= rad
                    tk = sum((self.r[j] * arb(math.comb(j, k)) * mpow[j - k] for j in range(k, n) if self.r_q[j] != 0), arb(0))
                    tail += tk.abs_upper() * rp
                return (t0 + tail).upper()

            b0 = arb(fmpq(1, n_sub))
            h0 = (-arb(1) / (b0 * (arb(1) + b0))).upper()
            r0 = r_hi(arb(0), b0)
            if not ((h0 + (r0 if r0 > 0 else r0 * (-b0).exp())).upper() < 0):
                return False
            for k in range(1, n_sub):
                a, b = arb(fmpq(k, n_sub)), arb(fmpq(k + 1, n_sub))
                hk = (-arb(1) / (b * (arb(1) + b))).upper()
                rk = r_hi(a, b)
                if not ((hk + (rk * (-a).exp() if rk > 0 else rk * (-b).exp())).upper() < 0):
                    return False
            return True

        def tail_A_reg_ub(self, mu0_q: Any) -> Any:
            mu0 = arb(mu0_q)
            extra = sum((arb(abs(cq)) * (mu0 ** (j - 1)) for j, cq in enumerate(self.cs_q[1:], start=2)), arb(0))
            return (arb(1) + mu0 / arb(2) + arb(self.cs_q[0]) * (-mu0).exp() + extra).upper()

        def fp_f(self, m: float) -> float:
            p = sum(c * (m ** (j + 1)) for j, c in enumerate(self.cs_f))
            dp = sum((j + 1) * c * (m ** j) for j, c in enumerate(self.cs_f))
            return math.log1p(1.0 / m) + (dp - p) * math.exp(-m)

        def f_f(self, m: float) -> float:
            p = sum(c * (m ** (j + 1)) for j, c in enumerate(self.cs_f))
            return (1.0 + m) * math.log1p(m) - m * math.log(m) + p * math.exp(-m)

        def root_fp_f(self, target: float) -> float:
            if target <= self.fp_f(1.0):
                return 1.0
            lo, hi = 1e-300, 1.0
            for _ in range(95):
                mid = math.sqrt(lo) * math.sqrt(hi) if hi / lo > 4.0 else 0.5 * (lo + hi)
                if self.fp_f(mid) > target:
                    lo = mid
                else:
                    hi = mid
            return hi

        def suggest_logy_f(self, xv: float) -> float:
            w = -math.log(xv)
            mB = self.root_fp_f(w)
            vB = -(self.f_f(mB) - mB * w)
            lo, hi = 1e-300, 1.0
            if w >= self.f_f(1.0) - self.fp_f(1.0):
                mA = 1.0
            else:
                for _ in range(95):
                    mid = math.sqrt(lo) * math.sqrt(hi) if hi / lo > 4.0 else 0.5 * (lo + hi)
                    if (self.f_f(mid) - mid * self.fp_f(mid)) < w:
                        lo = mid
                    else:
                        hi = mid
                mA = hi
            return max(min((w - self.f_f(mA)) / mA, vB, 0.0), math.log1p(-xv))

    class ArbSmoothExpPolyF:
        def __init__(self, p_strs: list[str], c_strs: list[str], a_strs: list[str]) -> None:
            self.p_q = [to_fmpq(s, "p") for s in p_strs]
            self.c_q = [to_fmpq(s, "c") for s in c_strs]
            self.al_q = [to_fmpq(s, "a") for s in a_strs]
            self.d, self.r = len(self.p_q), len(self.c_q)
            self.p_a = [arb(q) for q in self.p_q]
            self.c_a = [arb(q) for q in self.c_q]
            self.al_a = [arb(q) for q in self.al_q]
            self.is_pow2 = (self.al_q == [fmpq(1 << j) for j in range(self.r)])
            self.g1_q = self.p_q[0] + sum((self.c_q[j] * self.al_q[j] for j in range(self.r)), fmpq(0))
            self.s0_q = self.g1_q - fmpq(1)
            self.gpp0_q = (fmpq(2) * self.p_q[1] if self.d >= 2 else fmpq(0)) - sum(
                (self.c_q[j] * self.al_q[j] * self.al_q[j] for j in range(self.r)), fmpq(0)
            )
            self.p_f = [float(Fraction(int(q.p), int(q.q))) for q in self.p_q]
            self.c_f = [float(Fraction(int(q.p), int(q.q))) for q in self.c_q]
            self.al_f = [float(Fraction(int(q.p), int(q.q))) for q in self.al_q]

        def _exps(self, lam: Any) -> list[Any]:
            if self.is_pow2 and self.r >= 1:
                out = [(-lam).exp()]
                for _ in range(1, self.r):
                    out.append(out[-1] * out[-1])
                return out
            return [(-a * lam).exp() for a in self.al_a]

        def F(self, lam: Any) -> Any:
            one = arb(1)
            exps = self._exps(lam)
            acc = lam * (one / lam).log() + lam * eval_poly_arb(self.p_a, lam)
            for j in range(self.r):
                acc += self.c_a[j] * (one - exps[j])
            return acc

        def Fp(self, lam: Any) -> Any:
            one = arb(1)
            exps = self._exps(lam)
            dp = [arb(fmpq(k + 1) * self.p_q[k]) for k in range(self.d)]
            acc = (one / lam).log() - one + eval_poly_arb(dp, lam)
            for j in range(self.r):
                acc += self.c_a[j] * self.al_a[j] * exps[j]
            return acc

        def verify_strictly_concave_on_0_to_1(self, l0_q: Any) -> bool:
            r_gpp = sum((fmpq((k + 1) * k) * abs(self.p_q[k]) * (l0_q ** (k - 2)) for k in range(2, self.d)), fmpq(0)) + sum(
                (abs(self.c_q[j]) * (self.al_q[j] ** 3) for j in range(self.r)), fmpq(0)
            )
            if not ((-arb(1) / arb(l0_q) + arb(self.gpp0_q) + arb(r_gpp) * arb(l0_q)).upper() < 0):
                return False
            ddp = [arb(fmpq((k + 1) * k) * self.p_q[k]) for k in range(1, self.d)]
            n_ddp = len(ddp)
            segs = [(l0_q, fmpq(1, 50), 100), (fmpq(1, 50), fmpq(1), 1960)] if l0_q < fmpq(1, 50) else [(l0_q, fmpq(1), 1960)]
            for lo_q, hi_q, n_seg in segs:
                st = (hi_q - lo_q) / fmpq(n_seg)
                for k in range(n_seg):
                    a, b = arb(lo_q + fmpq(k) * st), arb(lo_q + fmpq(k + 1) * st)
                    m = arb(((a + b) / arb(2)).mid())
                    rad = arb.max((b - m).abs_upper(), (m - a).abs_upper())
                    mpow = [arb(1)]
                    for _ in range(n_ddp):
                        mpow.append(mpow[-1] * m)
                    t0 = sum((ddp[j] * mpow[j] for j in range(n_ddp)), arb(0))
                    pt = arb(0)
                    rp = arb(1)
                    for kk in range(1, n_ddp):
                        rp *= rad
                        tk = sum((ddp[j] * arb(math.comb(j, kk)) * mpow[j - kk] for j in range(kk, n_ddp)), arb(0))
                        pt += tk.abs_upper() * rp
                    em, ea = self._exps(m), self._exps(a)
                    edd = -sum((self.c_a[j] * self.al_a[j] * self.al_a[j] * em[j] for j in range(self.r)), arb(0))
                    eddd = sum((self.c_a[j] * (self.al_a[j] ** 3) * em[j] for j in range(self.r)), arb(0))
                    ed4 = sum((self.c_a[j].abs_upper() * (self.al_a[j] ** 4) * ea[j].upper() for j in range(self.r)), arb(0))
                    bound = (-arb(1) / b + (t0 + pt).upper() + (edd + eddd.abs_upper() * rad + arb(fmpq(1, 2)) * ed4 * rad * rad).upper()).upper()
                    if not (bound < 0):
                        return False
            return True

        def tail_A_reg_ub(self, mu0_q: Any) -> Any:
            r_g = sum((abs(self.p_q[k]) * (mu0_q ** (k - 2)) for k in range(2, self.d)), fmpq(0)) + sum(
                (abs(self.c_q[j]) * (self.al_q[j] ** 3) for j in range(self.r)), fmpq(0)
            ) / fmpq(6)
            slope_ub = self.gpp0_q / fmpq(2) + r_g * mu0_q
            val_q = self.g1_q + (slope_ub * mu0_q if slope_ub > 0 else fmpq(0))
            return arb(val_q).upper()

        def f_f(self, m: float) -> float:
            return m * math.log(1.0 / m) + sum(pk * (m ** k) for k, pk in enumerate(self.p_f, 1)) + sum(
                cj * (-math.expm1(-aj * m)) for cj, aj in zip(self.c_f, self.al_f)
            )

        def fp_f(self, m: float) -> float:
            return math.log(1.0 / m) - 1.0 + sum(k * pk * (m ** (k - 1)) for k, pk in enumerate(self.p_f, 1)) + sum(
                cj * aj * math.exp(-aj * m) for cj, aj in zip(self.c_f, self.al_f)
            )

        def root_fp_f(self, target: float) -> float:
            if target <= self.fp_f(1.0):
                return 1.0
            lo, hi = 1e-300, 1.0
            for _ in range(95):
                mid = math.sqrt(lo) * math.sqrt(hi) if hi / lo > 4.0 else 0.5 * (lo + hi)
                if self.fp_f(mid) > target:
                    lo = mid
                else:
                    hi = mid
            return hi

        def suggest_logy_f(self, xv: float) -> float:
            w = -math.log(xv)
            mB = self.root_fp_f(w)
            vB = -(self.f_f(mB) - mB * w)
            lo, hi = 1e-300, 1.0
            if w >= self.f_f(1.0) - self.fp_f(1.0):
                mA = 1.0
            else:
                for _ in range(95):
                    mid = math.sqrt(lo) * math.sqrt(hi) if hi / lo > 4.0 else 0.5 * (lo + hi)
                    if (self.f_f(mid) - mid * self.fp_f(mid)) < w:
                        lo = mid
                    else:
                        hi = mid
                mA = hi
            return max(min((w - self.f_f(mA)) / mA, vB, 0.0), math.log1p(-xv))

    t0 = time.perf_counter()
    one = arb(1)
    max_diff = 0.0
    reg: Any = ArbPerturbedH(["-0.25", "0.03", "0.08"])
    require(reg.verify_strictly_concave_on_0_to_1(2000), "Arb F03 concavity failed")
    reg_spec_prev: dict[str, Any] | None = None

    for idx, (cert, st_std) in enumerate(zip(smooth_certs, stdlib_stages)):
        Fc = ArbSmoothExpPolyF(cert["p"], cert["c_exp"], cert["alphas"])
        l0_q = to_fmpq(cert["l0"], "l0")
        cM_q = to_fmpq(cert["c_M"], "c_M")
        gY_q = to_fmpq(cert["gamma_Y"], "gamma_Y")
        require(Fc.verify_strictly_concave_on_0_to_1(l0_q), f"Arb concavity failed at stage {idx+1}")
        if reg_spec_prev is not None:
            require(reg.verify_strictly_concave_on_0_to_1(to_fmpq(reg_spec_prev["l0"], "reg.l0")), "Arb reg concavity failed")
        require(reg.Fp(one) > 0, "Arb reg F'(1) <= 0")

        R_g_q = sum((abs(Fc.p_q[k]) * (l0_q ** (k - 2)) for k in range(2, Fc.d)), fmpq(0)) + sum(
            (abs(Fc.c_q[j]) * (Fc.al_q[j] ** 3) for j in range(Fc.r)), fmpq(0)
        ) / fmpq(6)
        R_gp_q = sum((fmpq(k + 1) * abs(Fc.p_q[k]) * (l0_q ** (k - 2)) for k in range(2, Fc.d)), fmpq(0)) + sum(
            (abs(Fc.c_q[j]) * (Fc.al_q[j] ** 3) for j in range(Fc.r)), fmpq(0)
        ) / fmpq(2)
        Asum = arb(abs(Fc.gpp0_q) / fmpq(2) + R_g_q * l0_q)
        Bsum = arb(abs(Fc.gpp0_q) + R_gp_q * l0_q)
        l0, s0, cM, gY = arb(l0_q), arb(Fc.s0_q), arb(cM_q), arb(gY_q)
        tf = (one / l0).log() + one + s0 - Asum * l0
        tfp = (one / l0).log() + s0 - Bsum * l0
        require(tf > 0 and tfp > 0, "Arb tail F/F' positivity failed")
        E1 = (-s0 + Bsum * l0).exp()
        E3 = (-s0 - Bsum * l0).exp()
        d_E1, d_c = one - l0 * E1, one - cM * l0
        require(d_E1 > 0 and d_c > 0, "Arb tail denom <= 0")
        E2, c2 = E1 / (d_E1 * d_c), cM / d_c
        require(one - l0 * (E2 + c2) / arb(2) > 0, "Arb gamma_arg <= 0")
        mu0_q = fmpq(1, 500)
        A_reg = reg.tail_A_reg_ub(mu0_q)
        require((E3 + cM) - gY * (A_reg - one).exp() > 0, "Arb tail sideA_small failed")
        require((one / (gY * l0)).log() - reg.F(arb(mu0_q)) / arb(mu0_q) > 0, "Arb tail sideA_big failed")
        require((one / (gY * l0)).log() - reg.F(one) > 0, "Arb tail sideB failed")
        Kt = one + s0 - Asum * l0 - (E2 + c2) / arb(2) + (cM.log() + gY.log()) / arb(2)
        require(Kt > 0, "Arb tail Kt <= 0")

        nodes_a = [arb(to_fmpq(s, "n")) for s in cert["nodes"]]
        M_a = [arb(cM_q * l0_q)] + [arb(to_fmpq(s, "M")) for s in cert["M"][1:]]
        Fv = [Fc.F(lam) for lam in nodes_a]
        Fpv = [Fc.Fp(lam) for lam in nodes_a]
        for i in range(len(nodes_a) - 1):
            a, b = nodes_a[i], nodes_a[i + 1]
            Mlo, Mhi = arb.min(M_a[i], M_a[i + 1]), arb.max(M_a[i], M_a[i + 1])
            Xmax_pt = ((one - (-Fpv[i]).exp()).log() / (one - Mlo) + (one - Mlo).log()).exp().upper()
            require(Xmax_pt < 1, f"Arb Xmax >= 1 at cell {i}")
            ly_num = reg.suggest_logy_f(float(Xmax_pt.mid()))
            y0_f = math.exp(ly_num)
            ok_r = False
            y_a = arb(0)
            for shrink in (1.0 - 1e-12, 1.0 - 1e-10, 1.0 - 1e-8, 1.0 - 1e-6, 1.0 - 1e-4):
                yc = arb(to_fmpq(repr(y0_f * shrink), "yc"))
                if Xmax_pt + yc <= one:
                    ok_r, y_a = True, yc
                    break
                lx, ly = Xmax_pt.log(), yc.log()
                mA = reg.root_fp_f(-float(ly.mid()))
                mB = reg.root_fp_f(-float(lx.mid()))
                def cinf(al: Any, be: Any, wm: float) -> Any:
                    mf = Fraction(min(1.0, max(1e-300, wm)))
                    mu = arb(fmpq(mf.numerator, mf.denominator))
                    Gv = al + be * mu - reg.F(mu)
                    Gpv = be - reg.Fp(mu)
                    if mf == 1:
                        return (Gv - arb.max(Gpv.upper(), arb(0))).lower()
                    return (Gv - Gpv.abs_upper() * arb.max(mu, one - mu)).lower()
                if cinf(-lx, -ly, mA) > 0 and cinf(-ly, -lx, mB) > 0:
                    ok_r, y_a = True, yc
                    break
            require(ok_r, f"Arb region membership failed at cell {i}")
            lmy = Mlo.log() + y_a.log()
            phi_a, phi_b = Fv[i] + a * lmy / arb(2), Fv[i + 1] + b * lmy / arb(2)
            lx_min = (one - (-Fpv[i + 1]).exp()).log() / (one - Mhi) + (one - Mhi).log()
            require((arb.min(phi_a, phi_b) + lx_min / arb(2)).lower() > 0, f"Arb cell psi <= 0 at {i}")

        eF1_a = Fv[-1].exp()
        eF1_dec = Decimal(eF1_a.upper().str(45, radius=False))
        std_dec = Decimal(st_std["expF1_hi"])
        diff = float(abs(eF1_dec - std_dec))
        if diff > max_diff:
            max_diff = diff
        require(diff <= 1e-28, f"Arb vs QBall mismatch at stage {idx+1}: {diff}")
        reg = Fc
        reg_spec_prev = cert

    # Also verify HorizonMath 3.696 random-coloring violation in 256-bit Arb
    hm_rc = lit["horizonmath_3696"]["counterexample_pair"]
    x696, y696 = arb(to_fmpq(hm_rc["x"], "x")), arb(to_fmpq(hm_rc["y"], "y"))
    nu, p696 = arb(to_fmpq(hm_rc["random_coloring_witness"]["nu"], "nu")), arb(to_fmpq(hm_rc["random_coloring_witness"]["p"], "p"))
    require((-nu * x696.log() - y696.log()) < arb.min(-nu * p696.log(), -(one - p696).log()) / arb(2), "Arb 3.696 refutation failed")

    return {"pass": True, "precision_bits": 256, "max_abs_diff_vs_qball": max_diff, "elapsed_sec": round(time.perf_counter() - t0, 3)}


def stage2_smooth_bootstrap_and_lit(with_arb: bool) -> dict[str, Any]:
    t0 = time.perf_counter()
    data_dir = BUNDLE_ROOT / "data"
    certs = [json.loads((data_dir / f"smooth_stage{s}_cert.json").read_text(encoding="utf-8")) for s in range(1, 6)]
    lit = json.loads((data_dir / "literature_counterexamples.json").read_text(encoding="utf-8"))

    reg_spec: dict[str, Any] = {"kind": "F03"}
    stage_results: list[dict[str, Any]] = []
    for idx, cert in enumerate(certs, 1):
        require(cert.get("stage") == idx, f"Unexpected stage number {cert.get('stage')}")
        res = verify_smooth_cert_stdlib(cert, reg_spec, f"Smooth Stage {idx}")
        require(res["pass"], f"Smooth Stage {idx} FAILED pure-stdlib QBall verification: {res.get('reason')}")
        stage_results.append(res)
        reg_spec = cert

    # Strict monotonic stage chain and convergence < 1e-4 at Stage 5
    for idx in range(4):
        require(stage_results[idx + 1]["expF1_hi_i"] < stage_results[idx]["expF1_lo_i"], f"Stage {idx+1} -> {idx+2} did not strictly improve")
    s4_hi = parse_fraction_strict(stage_results[3]["expF1_hi"], "s4")
    s5_hi = parse_fraction_strict(stage_results[4]["expF1_hi"], "s5")
    require(s4_hi - s5_hi < Fraction(1, 10000), "Stage 4 -> 5 gain not < 1e-4")
    require(stage_results[4]["expF1_hi"] == "3.770755719127262690495232969344", f"Unexpected Stage 5 bound: {stage_results[4]['expF1_hi']}")
    require(s5_hi <= Fraction("3.770755719128"), "Stage 5 bound exceeds Lean theorem9 ceiling")

    lit_res = verify_literature_counterexamples_qb(lit)
    arb_res = verify_with_arb_crosscheck(certs, stage_results, lit) if with_arb else None

    return {
        "pass": True,
        "stages": stage_results,
        "lit": lit_res,
        "arb": arb_res,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


# ==============================================================================
# Stage 3: >= 17 Isolated Planted Python Negative Controls
# ==============================================================================

def _reseal_temp_bundle(bundle_dir: Path) -> None:
    payload = sorted(
        p.relative_to(bundle_dir).as_posix()
        for p in bundle_dir.rglob("*")
        if p.is_file() and p.name not in ("MANIFEST.json", "SHA256SUMS.txt") and "__pycache__" not in p.parts
    )
    man = json.loads((bundle_dir / "MANIFEST.json").read_text(encoding="utf-8"))
    man["files"] = [
        {"path": rel, "bytes": (bundle_dir / rel).stat().st_size, "sha256": sha256_bytes((bundle_dir / rel).read_bytes())}
        for rel in payload
    ]
    (bundle_dir / "MANIFEST.json").write_bytes((json.dumps(man, indent=2) + "\n").encode("utf-8"))
    sums = sorted(
        p.relative_to(bundle_dir).as_posix()
        for p in bundle_dir.rglob("*")
        if p.is_file() and p.name != "SHA256SUMS.txt" and "__pycache__" not in p.parts
    )
    (bundle_dir / "SHA256SUMS.txt").write_bytes(
        ("\n".join(f"{sha256_bytes((bundle_dir / rel).read_bytes())}  {rel}" for rel in sums) + "\n").encode("utf-8")
    )


def stage3_planted_python_controls() -> dict[str, Any]:
    t0 = time.perf_counter()
    data_dir = BUNDLE_ROOT / "data"
    certs = [json.loads((data_dir / f"smooth_stage{s}_cert.json").read_text(encoding="utf-8")) for s in range(1, 6)]
    lit = json.loads((data_dir / "literature_counterexamples.json").read_text(encoding="utf-8"))
    f03_spec = {"kind": "F03"}
    f03_reg = build_region_stdlib(f03_spec)
    controls: list[dict[str, Any]] = []

    def record(cid: str, desc: str, rejected: bool, detail: str) -> None:
        require(rejected, f"PLANTED CONTROL {cid} ({desc}) FAILED TO REJECT!")
        controls.append({"id": cid, "desc": desc, "rejected": True, "detail": detail[:120]})

    t1 = copy.deepcopy(certs[0])
    t1["p"][0] = str(Decimal(t1["p"][0]) - Decimal("0.005"))
    r1 = verify_smooth_cert_stdlib(t1, f03_spec, "NC01")
    record("NC01", "Smooth Stage 1 p[0] perturbed by -0.005", not r1["pass"], r1.get("reason", ""))

    r2 = verify_smooth_cert_stdlib(certs[1], f03_spec, "NC02")
    record("NC02", "Smooth Stage 2 checked on Thm 1 F03 alone", not r2["pass"], r2.get("reason", ""))

    t3 = copy.deepcopy(certs[1])
    t3["c_exp"][0] = str(Decimal(t3["c_exp"][0]) - Decimal("0.005"))
    r3 = verify_smooth_cert_stdlib(t3, certs[0], "NC03")
    record("NC03", "Smooth Stage 2 c_exp[0] perturbed by -0.005", not r3["pass"], r3.get("reason", ""))

    r4 = verify_legacy_cert_stdlib(lit["legacy_negative_fixtures"]["nonconcave_poly12"], f03_spec, "NC04")
    record("NC04", "Non-concave unconstrained poly12 fixture", not r4["pass"], r4.get("reason", ""))

    r5 = verify_smooth_cert_stdlib(certs[0], None, "NC05")
    record("NC05", "Smooth Stage 1 with ES-only region", not r5["pass"], r5.get("reason", ""))

    r6 = verify_legacy_cert_stdlib(lit["legacy_negative_fixtures"]["spoof_tail"], f03_spec, "NC06")
    record("NC06", "Hostile spoof_tail fixture", not r6["pass"], r6.get("reason", ""))

    ok_neg, kind_neg, _ = verify_pair_in_region_qb(f03_reg, QBall.from_fraction(Fraction(1, 2)), QBall.from_fraction(Fraction(-1, 2)))
    record("NC07", "in_region(0.5, -0.5) negative y domain spoof", not ok_neg, f"kind={kind_neg}")

    hm = lit["horizonmath_3696"]
    x696 = QBall.from_fraction(parse_fraction_strict(hm["counterexample_pair"]["x"], "x"))
    y696 = QBall.from_fraction(parse_fraction_strict(hm["counterexample_pair"]["y"], "y"))
    ok_696, _, m696 = verify_pair_in_region_qb(f03_reg, x696, y696)
    record("NC08", "HorizonMath 3.696 pair (0.25, 0.9988) rejected by R(F03)", not ok_696, f"margin_hi={m696.to_decimal_str(8, True)}")

    gr = lit["grinsztajn_37919937"]
    al_grin = QBall.from_fraction(Fraction(gr["alpha_num"], gr["alpha_den"])) * qb_exp(-QB_ONE)
    x_v1a = QBall.from_fraction(parse_fraction_strict(gr["v1_lemma14_claim1_counterexample"]["x"], "x1"))
    y_v1a = qb_exp(al_grin) * (QB_ONE - x_v1a)
    mu_v1a = x_v1a / (QB_ONE - x_v1a)
    gap_v1a = -qb_ln(y_v1a) - mu_v1a * qb_ln(x_v1a) - ((QB_ONE + mu_v1a) * qb_ln(QB_ONE + mu_v1a) - mu_v1a * qb_ln(mu_v1a) - al_grin * mu_v1a)
    record("NC09", "v1 Lemma 14 Claim 1 (x=0.25 < 1/2) fails k<l", gap_v1a.lt_zero(), f"gap_hi={gap_v1a.to_decimal_str(8, True)}")

    x_v1b = QBall.from_fraction(parse_fraction_strict(gr["v1_lemma14_claim2_counterexample"]["x"], "x2"))
    y_v1b = QB_ONE - x_v1b * qb_exp(-al_grin)
    ok_v1b, _, m_v1b = verify_pair_in_region_qb(f03_reg, x_v1b, y_v1b)
    record("NC10", "v1 Lemma 14 Claim 2 (x=1-1e-5) outside R(F03)", not ok_v1b, f"margin_hi={m_v1b.to_decimal_str(8, True)}")

    t11 = copy.deepcopy(certs[1])
    t11["gamma_Y"] = str(Decimal(t11["gamma_Y"]) * Decimal("1.25"))
    r11 = verify_smooth_cert_stdlib(t11, certs[0], "NC11")
    record("NC11", "Tail gamma_Y inflated 1.25x breaks two-sided region", not r11["pass"], r11.get("reason", ""))

    t12 = copy.deepcopy(certs[0])
    t12["p"][1] = str(Decimal(t12["p"][1]) + Decimal("6000"))
    r12 = verify_smooth_cert_stdlib(t12, f03_spec, "NC12")
    record("NC12", "Tail (0, l0] concavity break (p[1] += 6000)", not r12["pass"], r12.get("reason", ""))

    ok_gr13, gr13_ub = _check_poly_fails_two_sided_f03_qb(gr["coefficients"], "0.01", f03_reg)
    record("NC13", "Grinsztajn deg-14 poly fails two-sided R(F03) at lam=0.01", ok_gr13, f"psi/lam<={gr13_ub}")

    ok_hm14, hm14_ub = _check_poly_fails_two_sided_f03_qb(hm["p_coeffs"], "0.8", f03_reg)
    record("NC14", "HorizonMath 3.696 quintic fails two-sided R(F03) at lam=0.8", ok_hm14, f"psi/lam<={hm14_ub}")

    # NC15: Resealed README.md 1-digit headline spoof (Probe D)
    with tempfile.TemporaryDirectory(prefix="gcy_p88_nc15_") as td_str:
        td_b = Path(td_str) / BUNDLE_ID
        shutil.copytree(BUNDLE_ROOT, td_b)
        rd_p = td_b / "README.md"
        rd_txt = rd_p.read_text(encoding="utf-8")
        old_s = "3.770755719127262690495232969344"
        new_s = "3.770755719127262690495232969343"
        require(old_s in rd_txt, "NC15 target headline string missing in README.md")
        rd_p.write_bytes(rd_txt.replace(old_s, new_s, 1).encode("utf-8"))
        _reseal_temp_bundle(td_b)
        stage0_integrity_and_zero_write(td_b)
        nc15_rej = False
        nc15_msg = ""
        try:
            verify_markdown_parity(td_b)
        except VerificationError as exc:
            nc15_rej = True
            nc15_msg = str(exc)
        record("NC15_resealed_readme_headline_digit_spoof", "Resealed README 1-digit spoof", nc15_rej, nc15_msg)

    # NC16: Resealed Stage 5 data tamper
    with tempfile.TemporaryDirectory(prefix="gcy_p88_nc16_") as td_str:
        td_b = Path(td_str) / BUNDLE_ID
        shutil.copytree(BUNDLE_ROOT, td_b)
        s5_p = td_b / "data" / "smooth_stage5_cert.json"
        s5_d = json.loads(s5_p.read_text(encoding="utf-8"))
        s5_d["p"][0] = str(Decimal(s5_d["p"][0]) - Decimal("0.005"))
        s5_p.write_bytes((json.dumps(s5_d, indent=2) + "\n").encode("utf-8"))
        _reseal_temp_bundle(td_b)
        stage0_integrity_and_zero_write(td_b)
        r16 = verify_smooth_cert_stdlib(s5_d, certs[3], "NC16")
        record("NC16_resealed_stage5_data_tamper", "Resealed Stage 5 p[0] tamper", not r16["pass"], r16.get("reason", ""))

    # NC17: Direct tail denominator sign-flip guard check (1 - l0*E1 <= 0)
    l0_sp = QBall.from_fraction(Fraction(1, 20))
    E1_sp = qb_exp(QBall.from_fraction(Fraction(3, 1)))
    denom_sp = QB_ONE - l0_sp * E1_sp
    record("NC17_tail_denom_sign_flip_guard", "Direct 1 - l0*E1 <= 0 guard", not denom_sp.gt_zero(), f"denom_hi={denom_sp.to_decimal_str(6, True)}")

    return {"pass": True, "rejected_count": len(controls), "controls": controls, "elapsed_sec": round(time.perf_counter() - t0, 3)}


# ==============================================================================
# Stage 4: Fail-Closed Lean 4.34.1 B3+/B4+ Replay & 12 Planted Lean Controls
# ==============================================================================

def locate_lean_binary(explicit_lean: str | None) -> Path:
    if explicit_lean:
        cand = Path(explicit_lean)
        if not cand.is_file() and "/" not in explicit_lean and "\\" not in explicit_lean:
            found = shutil.which(explicit_lean)
            require(found is not None, f"Explicit --lean binary not found: {explicit_lean}")
            cand = Path(found)
        require(cand.is_file(), f"Explicit --lean path does not exist or is not a file: {explicit_lean}")
        return cand.resolve()

    env_bin = os.environ.get("LEAN_BIN", "").strip()
    if env_bin:
        p_env = Path(env_bin)
        if not p_env.is_file() and "/" not in env_bin and "\\" not in env_bin:
            found = shutil.which(env_bin)
            require(found is not None, f"LEAN_BIN command not found: {env_bin}")
            p_env = Path(found)
        require(p_env.is_file(), f"LEAN_BIN does not point to an existing file: {env_bin}")
        return p_env.resolve()

    which_lean = shutil.which("lean")
    if which_lean and Path(which_lean).is_file():
        return Path(which_lean).resolve()

    elan_cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    require(elan_cand.is_file(), "Could not locate Lean 4.34.1 binary via --lean, LEAN_BIN, PATH, or .elan")
    return elan_cand.resolve()


def stage4_lean_b3_b4(explicit_lean: str | None) -> dict[str, Any]:
    t0 = time.perf_counter()
    lean_bin = locate_lean_binary(explicit_lean)
    lean_dir = lean_bin.resolve().parent
    env = os.environ.copy()
    old_path = env.get("PATH", "")
    env["PATH"] = f"{lean_dir}{os.pathsep}{old_path}" if old_path else str(lean_dir)

    ver_proc = subprocess.run(
        [str(lean_bin), "--version"], env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False
    )
    require(ver_proc.returncode == 0, f"lean --version failed: {ver_proc.stderr}")
    require(bool(re.search(r"\b4\.34\.1\b", ver_proc.stdout)), f"Expected Lean 4.34.1, got: {ver_proc.stdout.strip()}")

    lc_name = "leanchecker.exe" if os.name == "nt" else "leanchecker"
    leanchecker_bin = lean_dir / lc_name
    if not leanchecker_bin.is_file():
        lc_which = shutil.which("leanchecker", path=env["PATH"])
        require(lc_which is not None, "leanchecker binary not found next to lean or on PATH")
        leanchecker_bin = Path(lc_which)

    src_lean_dir = BUNDLE_ROOT / "lean"
    mod_name = "Erdos77RamseyCertified"
    mod_file = src_lean_dir / f"{mod_name}.lean"
    checker_src = src_lean_dir / "CheckReplay.lean"
    pins_file = src_lean_dir / "b3_expr_pins.json"
    pf_file = src_lean_dir / f"{mod_name}_planted_fail.lean"
    for reqp in (mod_file, checker_src, pins_file, pf_file):
        require(reqp.is_file(), f"Missing Lean file: {reqp}")

    lean_raw = mod_file.read_text(encoding="utf-8")
    lean_code = re.sub(r"/-.*?-/", "", lean_raw, flags=re.DOTALL)
    lean_code = re.sub(r"--[^\n]*", "", lean_code)
    for esc in ("sorry", "admit", "native_decide", "axiom ", "opaque ", "Classical.choice", "unsafe ", "implemented_by", "@[extern", "set_option"):
        require(esc not in lean_code, f"Forbidden Lean token {esc!r} in {mod_name}.lean")

    with tempfile.TemporaryDirectory(prefix="gcy_p88_lean_") as td_str:
        td = Path(td_str)
        env["LEAN_PATH"] = str(td)
        (td / "CheckReplay.lean").write_bytes(checker_src.read_bytes())
        (td / f"{mod_name}.lean").write_bytes(mod_file.read_bytes())
        (td / pins_file.name).write_bytes(pins_file.read_bytes())

        cmp_proc = subprocess.run(
            [str(lean_bin), "-j", "2", "-DwarningAsError=true", "-o", f"{mod_name}.olean", f"{mod_name}.lean"],
            cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(cmp_proc.returncode == 0, f"Lean compile failed on {mod_name}:\n{cmp_proc.stderr}\n{cmp_proc.stdout}")

        rep_proc = subprocess.run(
            [str(lean_bin), "--run", "CheckReplay.lean", mod_name] + EXPECTED_THEOREMS,
            cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(rep_proc.returncode == 0, f"CheckReplay failed:\n{rep_proc.stderr}\n{rep_proc.stdout}")
        require("trustLevel=0" in rep_proc.stdout and "classicalChoice=0" in rep_proc.stdout, f"Replay check missing trustLevel=0: {rep_proc.stdout}")
        require("constants=138" in rep_proc.stdout and "localDefs=53" in rep_proc.stdout, f"Constant/helper count mismatch: {rep_proc.stdout}")

        lc_proc = subprocess.run(
            [str(leanchecker_bin), mod_name],
            cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(lc_proc.returncode == 0, f"leanchecker failed rc={lc_proc.returncode}:\n{lc_proc.stdout}\n{lc_proc.stderr}")

        seen_axioms: dict[str, list[str]] = {}
        decl_type_hashes: dict[str, str] = {}
        local_decl_hashes: dict[str, str] = {}
        for line in rep_proc.stdout.splitlines():
            s = line.strip()
            if s.startswith("DECL_OK "):
                m_ok = re.match(r"^DECL_OK\s+(\S+)\s+axioms=\[(.*?)\]$", s)
                require(m_ok is not None, f"Malformed DECL_OK line: {s}")
                dname, ax_str = m_ok.group(1), m_ok.group(2).strip()
                seen_axioms[dname] = sorted(a.strip() for a in ax_str.split(",") if a.strip()) if ax_str else []
            elif s.startswith("DECL_TYPE "):
                nm, payload = s[len("DECL_TYPE "):].split(" ", 1)
                decl_type_hashes[nm] = sha256_str(payload)
            elif s.startswith("LOCAL_DECL "):
                nm, payload = s[len("LOCAL_DECL "):].split(" ", 1)
                local_decl_hashes[nm] = sha256_str(payload)

        file_pins = json.loads(pins_file.read_text(encoding="utf-8"))
        require(seen_axioms == EXPECTED_AXIOMS, f"Axiom mismatch: {seen_axioms} != {EXPECTED_AXIOMS}")
        require(decl_type_hashes == PINNED_LEAN_TARGET_TYPE == file_pins.get("decl_type_sha256"),
                "B3 target DECL_TYPE SHA-256 pin mismatch")
        require(local_decl_hashes == PINNED_LEAN_HELPER == file_pins.get("local_decl_sha256"),
                "B3+ helper LOCAL_DECL SHA-256 pin mismatch")

        # Tampered pin verification self-test
        bad_pins = dict(PINNED_LEAN_TARGET_TYPE)
        bad_pins[EXPECTED_THEOREMS[0]] = "0" * 64
        require(decl_type_hashes != bad_pins, "Tampered B3 pin self-test failed")

        # Individual planted_fail Lean negative controls (stderr diagnostics check)
        pf_txt = pf_file.read_text(encoding="utf-8")
        blocks = re.split(r"(?=-- CONTROL_\d+:)", pf_txt)
        ctrls = [b for b in blocks if b.strip().startswith("-- CONTROL_")]
        require(len(ctrls) >= 12, f"Expected >= 12 planted_fail Lean controls, found {len(ctrls)}")
        for idx, blk in enumerate(ctrls, 1):
            snippet = f"import {mod_name}\nopen {mod_name}\n\n{blk.strip()}\n"
            fp = td / f"pf_{idx:02d}.lean"
            fp.write_text(snippet, encoding="utf-8")
            pf_proc = subprocess.run(
                [str(lean_bin), "-DwarningAsError=true", fp.name],
                cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
            )
            p_out = pf_proc.stdout + "\n" + pf_proc.stderr
            require(pf_proc.returncode != 0, f"Planted false planted_fail Lean control #{idx} unexpectedly compiled!")
            require(
                "error:" in p_out and any(tok in p_out for tok in ("decide", "omega", "rfl", "failed to synthesize", "Type mismatch", "unsolved")),
                f"Planted planted_fail control #{idx} lacked expected kernel diagnostic in p_out: {p_out[:200]}",
            )

    el = time.perf_counter() - t0
    return {
        "pass": True,
        "lean_bin": str(lean_bin),
        "lean_version": "4.34.1",
        "constants": 138,
        "targets_verified": len(PINNED_LEAN_TARGET_TYPE),
        "pinnedHelpers": len(PINNED_LEAN_HELPER),
        "leanchecker_rc": 0,
        "planted_lean_rejected": len(ctrls),
        "elapsed_sec": round(el, 3),
    }


def main(argv: list[str] | None = None) -> int:
    t_all = time.perf_counter()
    parser = argparse.ArgumentParser(description=f"Offline verifier for {BUNDLE_ID} (The GCY Standard)")
    parser.add_argument("--skip-lean", action="store_true", help="Run archive & Python verification only (skip Lean 4.34.1)")
    parser.add_argument("--only-lean", action="store_true", help="Run Stage 0 integrity & Stage 4 Lean B3+/B4+ only")
    parser.add_argument("--exact-stdlib", action="store_true", help="Enforce pure Python 3 stdlib only (no third-party imports)")
    parser.add_argument("--with-arb", action="store_true", help="Also cross-check against 256-bit flint.arb")
    parser.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (strictly fail-closed)")
    args = parser.parse_args(argv)

    require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")
    require(not (args.exact_stdlib and args.with_arb), "Cannot combine --exact-stdlib and --with-arb")
    require(not (args.only_lean and args.with_arb), "Cannot combine --only-lean and --with-arb")

    snap_before = snapshot_tree(BUNDLE_ROOT)

    s0 = stage0_integrity_and_zero_write()
    print(f"[STAGE 0 PASS] {s0['sealed_files']} SHA256SUMS, {s0['manifest_files']} MANIFEST files ({s0['elapsed_sec']:.3f}s)", flush=True)

    if not args.skip_lean:
        locate_lean_binary(args.lean)

    if not args.only_lean:
        s1 = stage1_ast_hygiene_and_parity(args.exact_stdlib)
        print(
            f"[STAGE 1 PASS] AST asserts={s1['ast_asserts']}, {s1['text_files_scanned']} text files clean, "
            f"{s1['bib_count']} [1..{len(BIBLIOGRAPHY_ANCHORS)}] refs ({s1['elapsed_sec']:.3f}s)",
            flush=True,
        )

        s2 = stage2_smooth_bootstrap_and_lit(args.with_arb)
        s5 = s2["stages"][4]
        arb_msg = f", arb_max_diff={s2['arb']['max_abs_diff_vs_qball']:.2e}" if s2["arb"] else ""
        print(
            f"[STAGE 2 PASS] 5-stage smooth C^inf bootstrap: Stage 5 expF1_ub={s5['expF1_hi']}, "
            f"Kt>={s5['tail_K_lo']}, lit counterexamples verified{arb_msg} ({s2['elapsed_sec']:.3f}s)",
            flush=True,
        )

        s3 = stage3_planted_python_controls()
        print(
            f"[STAGE 3 PASS] {s3['rejected_count']}/17 isolated planted Python negative controls REJECTED ({s3['elapsed_sec']:.3f}s)",
            flush=True,
        )

    if not args.skip_lean:
        s4 = stage4_lean_b3_b4(args.lean)
        print(
            f"[STAGE 4 PASS] Lean {s4['lean_version']} trustLevel=0, classicalChoice=0, leanchecker rc={s4['leanchecker_rc']} | "
            f"{s4['constants']} consts, {s4['targets_verified']}/12 pinned targets, "
            f"{s4['pinnedHelpers']}/53 helpers, {s4['planted_lean_rejected']}/12 planted Lean REJECTED ({s4['elapsed_sec']:.3f}s)",
            flush=True,
        )

    snap_after = snapshot_tree(BUNDLE_ROOT)
    require(snap_before == snap_after, "Filesystem mutation detected inside bundle root (violates zero_write=True)")
    total_el = time.perf_counter() - t_all
    print(f"\nALL SELECTED VERIFICATION STAGES PASSED in {total_el:.3f}s (zero_write=True).", flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
