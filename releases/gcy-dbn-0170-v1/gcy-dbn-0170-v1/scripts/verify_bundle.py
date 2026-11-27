#!/usr/bin/env python3
"""
Standalone zero-dependency offline verifier for gcy-dbn-0170-v1.

Hardened verification contract:
  - Uses Python 3 standard library only (zero third-party packages).
  - Contains zero `assert` statements; every check raises explicit VerificationError,
    so behavior is identical under both `python -I` and `python -O -I`.
  - Verifies exact payload SHA-256 manifest (zero missing, zero extra files on disk)
    and exact historical digests for all 42 immutable legacy certificate files.
  - Verifies all 6 exact-rational verification recipes, 95-digit outward-rounded
    interval recomputation of CORRECTION-CAP.json (with Machin pi and strict convexity),
    block-charge H4 small-amplitude bounds and exact subset-product counts, exact wall
    geometry box-count re-derivation, certificate-to-Lean exact list parity and
    headline values & counts parity in MANUSCRIPT.md, 6/6 genuine planted Python
    negative controls, pinned Lean 4.34.1 compilation, trustLevel=0 kernel replay
    (CheckReplay.lean), and 4/4 planted Lean negative controls (pass --skip-lean
    to run all Python stages and planted Python controls without Lean).
"""

import argparse
import ast
import copy
import csv
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from bisect import bisect_right
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path


class VerificationError(RuntimeError):
    """Explicit error raised on any verification defect (safe under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


ROOT = Path(__file__).resolve().parent.parent
CERTS = ROOT / "certificates"
LEAN_DIR = ROOT / "lean"

PLATT_TRUDGIAN_H = 3000175332800
EXPECTED_X = 6000350665532
EXPECTED_N_START = 691008
BOUNDS = ("0p170", "0p1715", "0p172")
EXPECTED_WALL_DIMS = {"0p170": (13, 6, 32, 6912), "0p1715": (13, 6, 32, 6496), "0p172": (13, 6, 32, 6272)}

HISTORICAL_CERT_SHA256 = {
    "0p170/CORRECTION-CAP.json": "2e4300e2d44f48138db045920b6aa0738b40ee9a7ecf4706ed96ed56c43f8f0d",
    "0p170/GATES.json": "5932eb775103910ea510fba1be7d0c808545107b70bdd4461cb6e7912779f577",
    "0p170/HEIGHT.json": "47f45060c1c2e939653273ff847597e00293128dcbe2f41c88f8c7ca614333be",
    "0p170/STEP3.json": "2d2a70cac62f9f6df7dea64f4bdbf42f206c7b38f425838fdfc881126a41112e",
    "0p170/STEP4.json": "acd20d7fc85f9ce7becb73a70f8545f11cc88de00d5f4fc4f99d01a63bb1a688",
    "0p170/STEP5B.json": "c4aa1cf9d87ec16a2bef0be785bc9dc705a0adbe4796f0932618d9cbdc0947fe",
    "0p170/STEP6.json": "a213eeb58ad1a40a1bf637a807ecbba84f7942e0534680dc9089e58dc47a588b",
    "0p170/STEP7.json": "5fe49c4d0d7ea35c189aa072fa23ae98dbdc090ec0d7e4202e0c68303051e762",
    "0p170/height-k2-directed.csv": "dc6d6eb6f8d8feb5969a65c4f8708b574077bf1d565e4561f1127f2026db1ee7",
    "0p170/height-k2-hex.csv": "f22f38819a7ce99b21cd84b538e8fc774a0789f39e62b21c45195862eddbfa86",
    "0p170/height-k6-directed.csv": "6d1d9f52e2887b278eef7f2fc133c455b3e40e3083bd792f6a2b3b05db534d6d",
    "0p170/height-k6-hex.csv": "ed2860526648f30755e75c211a25b2b42d0cc2a41f044114500b80405a3cb585",
    "0p170/tuple.json": "8bebeac91fcc59d3d6d56dc52772bf8f83f281af6cda9e9953922ce02cb5f126",
    "0p1715/CORRECTION-CAP.json": "1ad0be5f4e8ff53f8a400e92d52c20f4a5f1f1d66c103dec05e6ccf6222c3641",
    "0p1715/GATES.json": "9809048d19a86d958a3411bfd020344703290811be175bd7a45213f43a6a02cd",
    "0p1715/HEIGHT.json": "36dce83c9caa587a88d2526b13720ca244314a506dfb686cd80b1ed961b45eb9",
    "0p1715/STEP3.json": "0878f4a4ab42bf1841df15f323d4e7eb0bc13d85ad625366c675ef6c146ce7f7",
    "0p1715/STEP4.json": "cc45b3470c838f3107cfee175bea7130f058a4c45b603e6ba68fb1cade490876",
    "0p1715/STEP5.json": "cb18e3dd3abd91c246680e1cba7986dd9842f559e51768b74bb3f431a9312e53",
    "0p1715/STEP6.json": "392ccfcd34fac34d76d874178b8dbf4c3f038d966f0e11ab4ee729dca0f6850b",
    "0p1715/STEP7.json": "fa59e502573574598c7b15371bf47b5eb6ae84b9c0ff3c86740d36e3c8740dca",
    "0p1715/height-k2-directed.csv": "29e3e8773ac5a9a4071f6bca6971a9e58b252f006ccccaa543b2526896effbdd",
    "0p1715/height-k2-hex.csv": "7ad917f07a33cc876d3f09b6d112c172d4ed99b1eb4e20ef4a3de36ddb429458",
    "0p1715/height-k6-directed.csv": "f9e2ba156dbd6cef91caacc63ec842c61c7bf95f7785b49bf4a96f54c4cf2826",
    "0p1715/height-k6-hex.csv": "c3c7565375fbd5de41fa1f7b750a6530be1ec193125896d4f065e530852fe568",
    "0p1715/tuple.json": "2f1d63a649a2d74488c1b32485f1254776819cd48000fe7f50f92527ef084c29",
    "0p172/CORRECTION-CAP.json": "255b4c4be5b551c6ad266bb4349aeb8fc1ca92221683777d2deb083b7c59b23f",
    "0p172/GATES.json": "cf280e8b32140c362c007b3335950e3e5a5fef23d1cce92421ca3a76b4c685c2",
    "0p172/HEIGHT.json": "592cc84e8aae16d9a9c76521dfd1f935d656fb6d3fbaab555f88982e37ae3d69",
    "0p172/STEP3.json": "bf0d1d2e258e2b6eea5058b51a0078a130c48bf0655f9a9bc6272ca02b17a854",
    "0p172/STEP4.json": "1f0de51c80efddcec936de6e3a361fd043f1c5d586d0ecfc6fd4139c72a83d91",
    "0p172/STEP5.json": "0f7e71f827d99d01cee8226dc6271d6586d2eda79b1823ab68ea7c4e5c4b2057",
    "0p172/STEP6.json": "d0b5a4d71174661090bf64c9e1b57e31beaacc384d050aa047ae500ae1b8197b",
    "0p172/STEP7.json": "38308317e5e1da4aee6b726f70e98610bec2918bcd5e4ea15a26cb8d87319967",
    "0p172/height-k2-directed.csv": "8d75c6b50da57aa10f02abfd62275033c292efa3a5fa36d653e54453ff1d449a",
    "0p172/height-k2-hex.csv": "c94baa8604858519654652f0f334e6e9ab31d53eb8404c4b8df3ecee99488f1d",
    "0p172/height-k6-directed.csv": "0fc0666012ab93b982e74697f4186bc3007df7307705a8c07f483b61398d7b74",
    "0p172/height-k6-hex.csv": "f9cf7862e030b8cf2eb5b9a15e31591fcd545bcf4cb9e7865f58c71b98ca4244",
    "0p172/tuple.json": "4c0d3a6f0d66cc162491ee32f1624226c6037b993801dbd7115347a45a554a84",
    "directed/ALL-GATE-MARGINS.csv": "01507cdff3288b0953fac317ff7f1addb6abdecc1c5f09aec515205ac6498c12",
    "directed/DIRECTED-EXPORTS.json": "2c7d3ce79bc04664280b7e2e6f09bb29d271faf131ea779f985c737a4db8b61c",
    "directed/WRONG-DIRECTION-CONTROL.json": "b0d79cd675d36152aec8d94d5124685bb55560f2fc0de57a16a2a8c764a30a9b",
}

LEAN_TARGETS = [
    "DeBruijnNewmanCertified.listAll_sound",
    "DeBruijnNewmanCertified.directed_floor_export_le",
    "DeBruijnNewmanCertified.directed_ceil_export_ge",
    "DeBruijnNewmanCertified.no_common_phase_credit_preserves_lower",
    "DeBruijnNewmanCertified.correction_cap_transfer_core",
    "DeBruijnNewmanCertified.r2_transfer_theta_mono_core",
    "DeBruijnNewmanCertified.mobius_plus_branch_part_a",
    "DeBruijnNewmanCertified.mobius_plus_branch_part_b",
    "DeBruijnNewmanCertified.frozen_block_charge_domination",
    "DeBruijnNewmanCertified.frozen_radius_all_domain_gt_8192N",
    "DeBruijnNewmanCertified.frozen_radius_all_domain_gt_25_24_N",
    "DeBruijnNewmanCertified.exp_one_twentyfifth_taylor_lt_25_24",
    "DeBruijnNewmanCertified.tuple_0p170_exact",
    "DeBruijnNewmanCertified.tuple_0p1715_exact",
    "DeBruijnNewmanCertified.tuple_0p172_exact",
    "DeBruijnNewmanCertified.bounds_strict_ordering",
    "DeBruijnNewmanCertified.height_cover_all_three_exact",
    "DeBruijnNewmanCertified.platt_trudgian_height_margin",
    "DeBruijnNewmanCertified.wall_time_and_canopy_geometry",
    "DeBruijnNewmanCertified.frozen_radius_15_count",
    "DeBruijnNewmanCertified.frozen_radius_all_15_sound",
    "DeBruijnNewmanCertified.directed_exports_42_count",
    "DeBruijnNewmanCertified.directed_exports_all_42_sound",
    "DeBruijnNewmanCertified.wrong_direction_control_exact",
    "DeBruijnNewmanCertified.final_gates_76_count",
    "DeBruijnNewmanCertified.final_gates_all_76_positive",
    "DeBruijnNewmanCertified.plain_margins_all_3_recomposed",
    "DeBruijnNewmanCertified.block_low_margins_all_2_recomposed",
    "DeBruijnNewmanCertified.r2_subshards_15_count",
    "DeBruijnNewmanCertified.r2_subshards_all_15_sound",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_zero_asserts() -> None:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    n_assert = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
    require(n_assert == 0, f"Forbidden assert statement count in verify_bundle.py: {n_assert}")


def check_sha256_manifest() -> int:
    manifest = ROOT / "SHA256SUMS.txt"
    require(manifest.is_file(), "Missing SHA256SUMS.txt")
    expected = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        require(len(parts) == 2, f"Malformed SHA256SUMS line: {line!r}")
        digest, rel = parts
        require(len(digest) == 64 and all(c in "0123456789abcdef" for c in digest), f"Bad hash: {digest}")
        require(rel not in expected, f"Duplicate manifest entry: {rel}")
        expected[rel] = digest

    actual_files = sorted(
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*")
        if p.is_file() and p.relative_to(ROOT).as_posix() != "SHA256SUMS.txt"
    )
    missing = sorted(set(expected) - set(actual_files))
    extra = sorted(set(actual_files) - set(expected))
    require(not missing and not extra, f"Payload file mismatch: missing={missing} extra={extra}")
    for rel, digest in expected.items():
        require(not rel.endswith(".tab"), f"Held .tab file must not be shipped: {rel}")
        got = sha256_file(ROOT / rel)
        require(got == digest, f"SHA-256 mismatch on {rel}: got={got} expected={digest}")

    for rel, hist in HISTORICAL_CERT_SHA256.items():
        full_rel = f"certificates/{rel}"
        require(full_rel in expected, f"Historical certificate missing from manifest: {full_rel}")
        require(expected[full_rel] == hist, f"Historical SHA-256 mismatch on {full_rel}")
    return len(expected)


def load_all_bundle_data() -> dict:
    data = {"bounds": {}, "directed": {}}
    for b in BOUNDS:
        bdir = CERTS / b
        tup = json.loads((bdir / "tuple.json").read_text(encoding="utf-8"))
        hname = tup["height_file"]
        data["bounds"][b] = {
            "tuple": tup,
            "step3": json.loads((bdir / "STEP3.json").read_text(encoding="utf-8")),
            "step4": json.loads((bdir / "STEP4.json").read_text(encoding="utf-8")),
            "step5": json.loads((bdir / hname).read_text(encoding="utf-8")),
            "step6": json.loads((bdir / "STEP6.json").read_text(encoding="utf-8")),
            "step7": json.loads((bdir / "STEP7.json").read_text(encoding="utf-8")),
            "cap": json.loads((bdir / "CORRECTION-CAP.json").read_text(encoding="utf-8")),
            "height": json.loads((bdir / "HEIGHT.json").read_text(encoding="utf-8")),
            "gates": json.loads((bdir / "GATES.json").read_text(encoding="utf-8")),
            "csv_hex": {
                k: list(csv.DictReader((bdir / f"height-k{k}-hex.csv").open(encoding="utf-8")))
                for k in (6, 2)
            },
            "csv_dir": {
                k: list(csv.DictReader((bdir / f"height-k{k}-directed.csv").open(encoding="utf-8")))
                for k in (6, 2)
            },
        }
    ddir = CERTS / "directed"
    data["directed"]["exports"] = json.loads((ddir / "DIRECTED-EXPORTS.json").read_text(encoding="utf-8"))
    data["directed"]["wrong_control"] = json.loads((ddir / "WRONG-DIRECTION-CONTROL.json").read_text(encoding="utf-8"))
    data["directed"]["all_gates_csv"] = list(
        csv.DictReader((ddir / "ALL-GATE-MARGINS.csv").open(encoding="utf-8"))
    )
    return data


def sqrt_upper(q: F, places: int = 60) -> F:
    scale = 10 ** places
    lower = isqrt(q.numerator * scale * scale // q.denominator)
    return F(lower if F(lower * lower, scale * scale) == q else lower + 1, scale)


def exp_small_upper(x: F, terms: int = 40) -> F:
    term = F(1)
    s = F(1)
    for j in range(1, terms + 1):
        term = term * x / j
        s += term
    omitted = term * x / (terms + 1)
    return s + omitted / (1 - x / F(terms + 2))


def root_upper(q: F, degree: int, places: int = 40) -> F:
    require(0 < q < 1, "root_upper requires 0 < q < 1")
    scale = 10 ** places
    target = q.numerator * (scale ** degree)
    lo, hi = 0, scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if (mid ** degree) * q.denominator <= target:
            lo = mid
        else:
            hi = mid
    if (lo ** degree) * q.denominator == target:
        return F(lo, scale)
    return F(hi, scale)


# --- Recipe 1: Tuples, Height Cover, Platt-Trudgian Height, Wall Overhang ---

def verify_recipe1_tuples(data: dict) -> None:
    expected_bounds = {"0p170": F(17, 100), "0p1715": F(343, 2000), "0p172": F(43, 250)}
    for b in BOUNDS:
        bd = data["bounds"][b]
        tup = bd["tuple"]
        T = F(tup["T"])
        y0 = F(tup["y0"])
        Y = F(tup["Y"])
        X = int(tup["X"])
        J = int(tup["J"])
        N_start = int(tup["N_start"])
        bound_q = F(tup["bound"])

        require(bound_q == expected_bounds[b], f"{b}: unexpected declared bound {bound_q}")
        require(T + y0 * y0 / 2 == bound_q, f"{b}: T + y0^2/2 != bound")
        require(Y * Y > 1 - 2 * T, f"{b}: Y^2 <= 1 - 2*T")
        require(X == EXPECTED_X and N_start == EXPECTED_N_START, f"{b}: X or N_start mismatch")
        require(X + 1 <= 2 * PLATT_TRUDGIAN_H, f"{b}: (X+1)/2 exceeds Platt-Trudgian H")
        needed_h = (F(X) + sqrt_upper(1 - y0 * y0)) / 2
        require(needed_h < F(PLATT_TRUDGIAN_H), f"{b}: (X+sqrt(1-y0^2))/2 >= H")
        require(T + F(1, 2 ** 30) < F(1, 2), f"{b}: T + 2^-30 >= 1/2")

        # Cross-stage tuple consistency
        dec = bd["step6"]["declared_tuple"]
        require(
            F(dec["T"]) == T and F(dec["y0"]) == y0 and F(dec["Y"]) == Y and int(dec["J"]) == J,
            f"{b}: STEP6 declared_tuple mismatch",
        )
        ht = bd["height"]["tuple"]
        require(
            F(ht["T"]) == T and F(ht["y0"]) == y0 and F(ht["Y"]) == Y and int(ht["J"]) == J,
            f"{b}: HEIGHT.json tuple mismatch",
        )
        require(
            F(bd["step5"]["lower"]) == y0 and F(bd["step5"]["upper"]) == Y,
            f"{b}: STEP5/5B lower/upper mismatch",
        )
        cap_dom = bd["cap"]["domain"]
        require(
            cap_dom["N"] == [N_start, J]
            and F(cap_dom["t"]) == T
            and F(cap_dom["y"][0]) == y0
            and F(cap_dom["y"][1]) == Y,
            f"{b}: CORRECTION-CAP domain mismatch",
        )


# --- Recipe 2: Finite Shards Tiling, Handover, Floors, Minima ---

def verify_recipe2_finite_shards(data: dict) -> int:
    total_shards = 0
    for b in BOUNDS:
        bd = data["bounds"][b]
        tup = bd["tuple"]
        s4 = bd["step4"]
        J = int(tup["J"])
        N_start = int(tup["N_start"])
        handover = int(tup["handover"])

        require(s4["status"] == "PASS", f"{b}: STEP4 status != PASS")
        plain_shards = list(s4["finite"])
        block_shards = list(s4.get("block_subshards", []))
        all_shards = sorted(plain_shards + block_shards, key=lambda s: int(s["lo"]))
        total_shards += len(all_shards)
        require(len(all_shards) > 0, f"{b}: empty shard list")
        require(int(all_shards[0]["lo"]) == N_start, f"{b}: shard start != {N_start}")
        require(int(all_shards[-1]["hi"]) == J, f"{b}: shard end != {J}")

        for idx, sh in enumerate(all_shards):
            require(sh["status"] == "PASS", f"{b}: shard {sh.get('name')} status != PASS")
            if "uncert_rows" in sh:
                require(int(sh["uncert_rows"]) == 0, f"{b}: shard {sh.get('name')} has uncert_rows != 0")
            lo, hi, rows = int(sh["lo"]), int(sh["hi"]), int(sh["rows"])
            require(rows == hi - lo + 1 and rows > 0, f"{b}: shard row count mismatch at [{lo},{hi}]")
            if idx > 0:
                prev_hi = int(all_shards[idx - 1]["hi"])
                require(prev_hi + 1 == lo, f"{b}: shard gap/overlap between {prev_hi} and {lo}")
            env = sh["command"]["environment"]
            require(env.get("SG_GROUP_OFF") == "1", f"{b}: SG_GROUP_OFF != 1 on {sh.get('name')}")
            mtype = int(sh["mtype"])
            if mtype == 7:
                require(hi < handover, f"{b}: mtype 7 shard [{lo},{hi}] reaches handover {handover}")
            elif mtype == 3:
                require(lo >= handover, f"{b}: mtype 3 shard [{lo},{hi}] below handover {handover}")
            else:
                raise VerificationError(f"{b}: unexpected mtype {mtype}")
            fl = F(sh["floor"])
            require(fl > 0, f"{b}: nonpositive shard floor at [{lo},{hi}]")
            min_n = int(sh["minimum_N"])
            require(lo <= min_n <= hi, f"{b}: shard minimum_N {min_n} outside [{lo},{hi}]")

        expected_total_rows = J - N_start + 1
        require(int(s4["rows"]) == expected_total_rows, f"{b}: STEP4 rows != J - N_start + 1")
        require(sum(int(s["rows"]) for s in all_shards) == expected_total_rows, f"{b}: sum(shard rows) mismatch")
        require(int(tup["rows"]) == expected_total_rows, f"{b}: tuple.json rows mismatch")

        # Minimum plain floor
        min_plain = min(plain_shards, key=lambda s: F(s["floor"]))
        require(F(min_plain["floor"]) == F(s4["minimum_floor"]), f"{b}: plain minimum_floor mismatch")
        require(int(min_plain["minimum_N"]) == int(s4["minimum_N"]), f"{b}: plain minimum_N mismatch")

        if block_shards:
            plain_sum = sum(int(s["rows"]) for s in plain_shards)
            block_sum = sum(int(s["rows"]) for s in block_shards)
            require(plain_sum == int(s4["plain_rows"]) and block_sum == int(s4["block_rows"]), f"{b}: plain/block row split mismatch")
            require(plain_sum + block_sum == expected_total_rows, f"{b}: plain+block != total")
            min_blk = min(block_shards, key=lambda s: F(s["floor"]))
            require(F(min_blk["floor"]) == F(s4["minimum_block_floor"]), f"{b}: minimum_block_floor mismatch")
            require(int(min_blk["minimum_N"]) == int(s4["minimum_block_N"]), f"{b}: minimum_block_N mismatch")
            for typ_str, rng in s4["block_shards"].items():
                typ = int(typ_str)
                ts = sorted([s for s in block_shards if int(s["mtype"]) == typ], key=lambda s: int(s["lo"]))
                require(ts and int(ts[0]["lo"]) == int(rng[0]) and int(ts[-1]["hi"]) == int(rng[1]), f"{b}: block_shards range mismatch for type {typ}")
                for s_a, s_b in zip(ts, ts[1:]):
                    require(int(s_a["hi"]) + 1 == int(s_b["lo"]), f"{b}: block subshard gap for type {typ}")
    return total_shards


# --- Recipe 3: 95-Digit Outward-Rounded Interval Recomputation of K_cap + H4 Block Guards ---

PREC = 95


def d_calc(fn, mode):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = mode
        return +fn()


def frac_to_dec(q: F, mode) -> D:
    q = F(q)
    return d_calc(lambda: D(q.numerator) / D(q.denominator), mode)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = lo if isinstance(lo, D) else frac_to_dec(lo, ROUND_FLOOR)
        if hi is None:
            self.hi = lo if isinstance(lo, D) else frac_to_dec(lo, ROUND_CEILING)
        else:
            self.hi = hi if isinstance(hi, D) else frac_to_dec(hi, ROUND_CEILING)
        require(self.lo <= self.hi, "Reversed interval enclosure")

    def __add__(self, other):
        o = to_iv(other)
        return Interval(d_calc(lambda: self.lo + o.lo, ROUND_FLOOR), d_calc(lambda: self.hi + o.hi, ROUND_CEILING))

    __radd__ = __add__

    def __neg__(self):
        return Interval(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + (-to_iv(other))

    def __rsub__(self, other):
        return to_iv(other) + (-self)

    def __mul__(self, other):
        o = to_iv(other)
        pairs = list(product((self.lo, self.hi), (o.lo, o.hi)))
        return Interval(
            min(d_calc(lambda x=x, y=y: x * y, ROUND_FLOOR) for x, y in pairs),
            max(d_calc(lambda x=x, y=y: x * y, ROUND_CEILING) for x, y in pairs),
        )

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = to_iv(other)
        require(not (o.lo <= 0 <= o.hi), "Interval division spans zero")
        return self * Interval(
            d_calc(lambda: D(1) / o.hi, ROUND_FLOOR),
            d_calc(lambda: D(1) / o.lo, ROUND_CEILING),
        )

    def __rtruediv__(self, other):
        return to_iv(other) / self

    def unary_mono_inc(self, method: str):
        with localcontext() as ctx:
            ctx.prec = PREC
            # One adjacent decimal ulp outward guards Decimal ln/exp conservatively.
            lo = getattr(self.lo, method)().next_minus()
            hi = getattr(self.hi, method)().next_plus()
        return Interval(lo, hi)

    def ln(self):
        return self.unary_mono_inc("ln")

    def exp(self):
        return self.unary_mono_inc("exp")


def to_iv(x) -> Interval:
    return x if isinstance(x, Interval) else Interval(x)


def compute_pi_interval() -> Interval:
    def atan_inv(q_int: int) -> Interval:
        x = F(1, q_int)
        s = sum((((-1) ** j) * (x ** (2 * j + 1)) / F(2 * j + 1) for j in range(180)), F(0))
        tail = (x ** 361) / F(361)
        return Interval(s - tail, s + tail)
    return 16 * atan_inv(5) - 4 * atan_inv(239)


def primes_above_13(limit_count: int = 3000) -> list:
    bound = 60001
    sieve = bytearray(b"\x01") * bound
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p * p :: p] = b"\x00" * ((bound - 1 - p * p) // p + 1)
    ps = [p for p in range(17, bound) if sieve[p]]
    require(len(ps) >= limit_count, "Prime sieve too small")
    return ps[:limit_count]


def find_piece_by_prefix(pieces: dict, prefix: str):
    for k, v in pieces.items():
        if k.startswith(prefix):
            return v
    raise VerificationError(f"Missing piece starting with {prefix!r}")


def verify_recipe3_caps_and_h4(data: dict, pi_iv: Interval, block_primes: list) -> dict:
    h4_max = {}
    for b in BOUNDS:
        bd = data["bounds"][b]
        tup = bd["tuple"]
        cap = bd["cap"]
        s6 = bd["step6"]
        g = bd["gates"]
        T = F(tup["T"])
        y0 = F(tup["y0"])
        Y = F(tup["Y"])
        J = int(tup["J"])

        require(cap["status"] == "PASS_EXACT_RATIONAL_INTERVAL", f"{b}: CORRECTION-CAP status invalid")
        pieces = cap["pieces"]
        head_lo_q, head_hi_q = map(F, find_piece_by_prefix(pieces, "head_sum"))
        tail_up_q = F(find_piece_by_prefix(pieces, "tail_upper"))
        e0_lo_q = F(find_piece_by_prefix(pieces, "e0_lower"))
        g0_up_q = F(find_piece_by_prefix(pieces, "gamma0_upper"))
        k0_up_q = F(find_piece_by_prefix(pieces, "k0_upper"))
        kcap_up_q = F(cap["K_cap_upper"])

        # (a) Exact rational formula check on stored pieces
        require(head_lo_q < head_hi_q, f"{b}: reversed head_sum enclosure")
        require(g0_up_q * k0_up_q * Y * (head_hi_q + tail_up_q) <= kcap_up_q, f"{b}: K_cap_upper < stored piece product")
        require(F(s6["K_cap_upper"]) == kcap_up_q, f"{b}: STEP6 K_cap_upper mismatch")
        require(F(g["correction_cap_upper_exact"]) == kcap_up_q, f"{b}: GATES K_cap_upper mismatch")

        # (b) 95-digit outward-rounded interval recomputation using stored e0, gamma0, k0 (Recipe 3 exact spec)
        rate_stored = Interval(e0_lo_q - k0_up_q * Y)
        t_iv = Interval(T)

        def f_term(m: int, rate_iv: Interval) -> Interval:
            ell = Interval(m).ln()
            return ell * (t_iv * ell * ell / 4 - rate_iv * ell).exp()

        head_stored_iv = Interval(0)
        for m in range(2, 2001):
            head_stored_iv += f_term(m, rate_stored)
        tol = F(1, 10 ** 55)
        require(
            head_lo_q - tol <= F(head_stored_iv.lo) and F(head_stored_iv.hi) <= head_hi_q + tol,
            f"{b}: Recipe 3 head_sum out of stored enclosure",
        )
        t2000 = f_term(2000, rate_stored)
        tJ = f_term(J, rate_stored)
        tail_stored_hi = F(J - 2000) * max(F(t2000.hi), F(tJ.hi))
        require(tail_stored_hi <= tail_up_q + tol, f"{b}: Recipe 3 tail_upper exceeded")

        # (c) Independent full 95-digit outward-rounded derivation of q0, x0, e0, gamma0, k0, convexity, and K_cap
        q0_iv = Interval(EXPECTED_N_START ** 2) - t_iv / 16
        x0_iv = 4 * pi_iv * q0_iv
        g0_iv = ((Interval(F(1, 50)) - q0_iv.ln() / 2) * Interval(y0)).exp()
        k0_iv = t_iv / (2 * (x0_iv - 6))
        e0_iv = (1 - Interval(Y)) / 2 + t_iv * q0_iv.ln() / 4 - t_iv / (2 * x0_iv * x0_iv)
        require(F(e0_iv.lo) >= e0_lo_q - tol, f"{b}: fresh e0 lower disagrees with stored e0_lower")
        require(F(g0_iv.hi) <= g0_up_q + tol, f"{b}: fresh gamma0 upper disagrees with stored gamma0_upper")
        require(F(k0_iv.hi) <= k0_up_q + tol, f"{b}: fresh k0 upper disagrees with stored k0_upper")

        convex_iv = t_iv / 2 - 1 / (Interval(2000).ln() * Interval(2000).ln())
        require(convex_iv.lo > 0, f"{b}: correction-cap log-f convexity failed")

        rate_fresh = e0_iv - k0_iv * Interval(Y)
        head_fresh = Interval(0)
        for m in range(2, 2001):
            head_fresh += f_term(m, rate_fresh)
        f_left, f_right = f_term(2000, rate_fresh), f_term(J, rate_fresh)
        tail_fresh = (J - 2000) * Interval(max(f_left.lo, f_right.lo), max(f_left.hi, f_right.hi))
        kcap_fresh = g0_iv * k0_iv * Interval(Y) * (head_fresh + tail_fresh)
        require(F(kcap_fresh.hi) < kcap_up_q, f"{b}: stored K_cap_upper fails to contain fresh 95-digit upper bound")

        # (d) Block-charge H4 small-amplitude bound and exact subset-product counts
        s4 = bd["step4"]
        if s4.get("block_subshards"):
            worst_h4 = D(0)
            for typ in (7, 3):
                shards = [s for s in s4["block_subshards"] if int(s["mtype"]) == typ]
                require(len(shards) > 0, f"{b}: missing block subshards for mtype {typ}")
                kval = int(shards[0]["command"]["environment"]["SG_BLOCK_K"])
                lo_all = min(int(s["lo"]) for s in shards)
                hi_all = max(int(s["hi"]) for s in shards)
                qb = Interval(lo_all * lo_all) - t_iv / 16
                xb = 4 * pi_iv * qb
                gb = ((Interval(F(1, 50)) - qb.ln() / 2) * Interval(y0)).exp()
                sigb = (1 + Interval(y0)) / 2 + t_iv * qb.ln() / 4 - t_iv / (2 * xb * xb)
                h4_u = D(0)
                for p in block_primes[:kval]:
                    ell = Interval(p).ln()
                    amp = (t_iv * ell * ell / 4 - sigb * ell).exp() * (1 + gb * (ell * F(1, 8)).exp())
                    if amp.hi > h4_u:
                        h4_u = amp.hi
                require(h4_u < D(1), f"{b} mtype={typ}: H4 small-amplitude bound >= 1 ({h4_u})")
                if h4_u > worst_h4:
                    worst_h4 = h4_u

                # Exact subset-product enumeration verifying subshard start and end counts
                vals = []
                def visit(idx: int, cur: int) -> None:
                    for j in range(idx, kval):
                        p = block_primes[j]
                        if cur > hi_all // p:
                            break
                        nxt = cur * p
                        vals.append(nxt)
                        visit(j + 1, nxt)
                visit(0, 1)
                vals.sort()
                require(len(vals) == len(set(vals)), f"{b} mtype={typ}: duplicate subset product")
                for sh in shards:
                    exp_lo_cnt = bisect_right(vals, int(sh["lo"])) + 1
                    exp_hi_cnt = bisect_right(vals, int(sh["hi"])) + 1
                    lo_keys = [k for k in sh if k.startswith("present_") and k != "present_last"]
                    require(len(lo_keys) == 1, f"{b} shard {sh['name']}: missing start present count key")
                    require(
                        exp_lo_cnt == int(sh[lo_keys[0]]) and exp_hi_cnt == int(sh["present_last"]),
                        f"{b} shard {sh['name']}: subset count mismatch",
                    )
            h4_max[b] = str(worst_h4)[:12]
    return h4_max


# --- Recipe 4: Final Margins, Band Mass, R2 Subshards and Provisos ---

def verify_recipe4_final_margins(data: dict) -> int:
    r2_checked = 0
    for b in BOUNDS:
        bd = data["bounds"][b]
        tup = bd["tuple"]
        s4 = bd["step4"]
        s5 = bd["step5"]
        s6 = bd["step6"]
        ht = bd["height"]
        g = bd["gates"]

        require(s6["status"] == "PASS", f"{b}: STEP6 status != PASS")
        require(g["gate_status"] == "PASS", f"{b}: GATES status != PASS")

        E = F(s6["error_upper"])
        K = F(s6["K_cap_upper"])
        piece_max = max(F(p["total_error"][1]) for p in s6["pieces"])
        require(E == piece_max, f"{b}: error_upper != max piece total_error upper")
        require(E == F(g["error_upper_exact"]), f"{b}: GATES error_upper_exact mismatch")

        band_dict = s6.get("band_mass_upper", {})
        I_band = max([F(0)] + [F(v) for v in band_dict.values()])
        require(I_band == F(0), f"{b}: expected zero band_mass_upper, got {I_band}")
        require(I_band == F(g["band_mass_upper_exact"]), f"{b}: GATES band_mass_upper_exact mismatch")
        sub = E + K + I_band
        require(sub == F(g["required_subtraction_exact"]), f"{b}: GATES required_subtraction_exact mismatch")

        min_plain_floor = F(s4["minimum_floor"])
        if "plain" in s6:
            require(F(s6["plain"]["finite_floor"]) == min_plain_floor, f"{b}: STEP6 plain floor mismatch")
            plain_margin = min_plain_floor - sub
            require(plain_margin == F(s6["plain"]["margin"]) and plain_margin > 0, f"{b}: plain margin mismatch/nonpositive")
        else:
            require(F(s6["finite_floor"]) == min_plain_floor, f"{b}: STEP6 finite_floor mismatch")
            plain_margin = min_plain_floor - sub
            require(plain_margin == F(s6["post_error_margin"]) and plain_margin > 0, f"{b}: post_error_margin mismatch/nonpositive")

        if s4.get("block_subshards"):
            min_blk_floor = F(s4["minimum_block_floor"])
            blk_section = s6["block_rows_y0_to_y1"]
            require(F(blk_section["block_floor"]) == min_blk_floor, f"{b}: STEP6 block_floor mismatch")
            blk_margin = min_blk_floor - sub
            require(blk_margin == F(blk_section["margin"]) and blk_margin > 0, f"{b}: block margin mismatch/nonpositive")

            y0 = F(tup["y0"])
            y1 = F(tup["y1"])
            dy = y1 - y0
            require(y1 == F(1, 8) and dy > 0, f"{b}: unexpected y1={y1}")

            r2_subs = s6["block_rows_y1_to_Y"]["subshards"]
            require(sum(int(ss["rows"]) for ss in r2_subs) == int(s4["block_rows"]), f"{b}: R2 subshards row count mismatch")
            worst_r2 = None
            for ss in r2_subs:
                lo, hi = int(ss["subshard"][0]), int(ss["subshard"][1])
                key = "6" if lo < 1000000 else "2"
                theta = F(ss["theta_lower"])
                require(theta == F(s5["legs"][key]["block_shard"]["theta_lower"]), f"{b}: R2 theta mismatch with STEP5")
                require(theta == F(ht["legs"][key]["block"]["theta_lower_below_y1"]), f"{b}: R2 theta mismatch with HEIGHT.json")
                fn = F(ss["floor_noblock_at_worst"])
                mu = F(ss["M_upper_at_worst"])
                require(mu > 0, f"{b}: M_upper_at_worst <= 0")
                recomp = fn + theta * dy / mu - sub
                require(recomp == F(ss["worst_R2_margin"]) and recomp > 0, f"{b}: R2 margin mismatch at [{lo},{hi}]")
                P = mu * fn + theta * dy
                prov = F(ss["proviso_at_worst"])
                min_prov = F(ss["minimum_proviso"])
                require(prov >= 0 and min_prov >= 0 and min_prov <= prov, f"{b}: negative/inconsistent proviso at [{lo},{hi}]")
                if fn < 0:
                    require(prov == P, f"{b}: proviso != P for fn < 0 at [{lo},{hi}]")
                else:
                    require(prov <= P, f"{b}: proviso > P for fn >= 0 at [{lo},{hi}]")
                worst_r2 = recomp if worst_r2 is None else min(worst_r2, recomp)
                r2_checked += 1
            require(worst_r2 == F(s6["block_rows_y1_to_Y"]["worst_margin"]), f"{b}: R2 worst_margin mismatch")
    return r2_checked


# --- Recipe 5: Wall, Height, Tail, Wall Geometry Re-derivation, Frozen Radius ---

def rederive_wall_box_count(T: F, y0: F, ns: int, nt: int, nx: int) -> int:
    yb, tu, top = F(1809, 10000), F(129, 800), F(1029, 1250)
    start = T - (yb * yb - y0 * y0) / 2
    require(0 < start < tu < T < F(1, 2), "Wall time geometry violation")
    require(top * top >= 1 - 2 * tu, "Wall canopy violation")
    count = 0
    for ta, tb, n, upper in ((start, tu, ns, yb), (tu, T, nt, top)):
        for j in range(n):
            hi = ta + (tb - ta) * F(j + 1, n)
            q = y0 * y0 + 2 * (T - hi)
            bottom = F(isqrt(q.numerator * (10 ** 24) // q.denominator), 10 ** 12)
            require(bottom * bottom <= q < (bottom + F(1, 10 ** 12)) ** 2, "Wall lower edge rounding check failed")
            edges = [bottom]
            while edges[-1] < upper:
                cur = edges[-1]
                step = F(1, 100) if cur < F(1, 5) else F(1, 50) if cur < F(2, 5) else F(1, 25)
                edges.append(min(cur + step, upper))
            count += (len(edges) - 1) * nx
    return count


def verify_recipe5_wall_height_tail_frozen(data: dict) -> int:
    eu = exp_small_upper(F(1, 25))
    require(eu < F(25, 24), "exp(1/25) upper bound >= 25/24")
    fr_count = 0
    for b in BOUNDS:
        bd = data["bounds"][b]
        tup = bd["tuple"]
        T, y0, Y, J = F(tup["T"]), F(tup["y0"]), F(tup["Y"]), int(tup["J"])

        # Wall
        s3 = bd["step3"]
        require(s3["status"] == "PASS", f"{b}: wall status != PASS")
        require(int(s3["boxes"]) == int(s3["leaves"]) and int(s3["split_boxes"]) == 0, f"{b}: wall boxes/splits invalid")
        require(F(s3["minimum_wall_floor"]) > 0, f"{b}: wall floor nonpositive")
        if "tuple" in s3:
            require(F(s3["tuple"]["T"]) == T and F(s3["tuple"]["y0"]) == y0, f"{b}: wall tuple mismatch")
        ns, nt, nx, exp_boxes = EXPECTED_WALL_DIMS[b]
        got_boxes = rederive_wall_box_count(T, y0, ns, nt, nx)
        require(got_boxes == exp_boxes == int(s3["boxes"]), f"{b}: wall box count mismatch ({got_boxes} vs {s3['boxes']})")

        # Height
        s5 = bd["step5"]
        ht = bd["height"]
        require(s5["status"] == "PASS" and ht["gate_status"] == "PASS", f"{b}: height status != PASS")
        require(s5["pair_branch"] == "REMOVED", f"{b}: pair_branch != REMOVED")
        cell_sum = 0
        for k in ("6", "2"):
            leg_ht = ht["legs"][k]
            tot = leg_ht["total"]
            require(F(tot["ylo"]) <= y0 and F(tot["yhi"]) >= Y, f"{b} k={k}: height y cover does not contain [y0,Y]")
            require(F(tot["R_upper_worst"]) < 0, f"{b} k={k}: TOTAL R_upper_worst >= 0")
            cell_sum += int(tot["cells"])
            if leg_ht["block"] is not None:
                blk = leg_ht["block"]
                require(F(blk["ylo"]) <= y0 and F(blk["yhi"]) >= F(tup["y1"]), f"{b} k={k}: BLOCK y cover failed")
                require(F(blk["R_upper_worst"]) < 0, f"{b} k={k}: BLOCK R_upper_worst >= 0")
                require(F(blk["theta_lower_below_y1"]) > 0, f"{b} k={k}: BLOCK theta_lower <= 0")
                cell_sum += int(blk["cells"])
            # Match directed CSV against HEIGHT.json
            dir_rows = bd["csv_dir"][int(k)]
            for row in dir_rows:
                sect = leg_ht["total"] if row["type"] == "TOTAL" else leg_ht["block"]
                require(sect is not None, f"{b} k={k}: missing HEIGHT.json section for {row['type']}")
                require(row["ylo"] == sect["ylo"] and row["yhi"] == sect["yhi"], f"{b} k={k}: CSV ylo/yhi mismatch")
                require(row["R_upper_worst"] == sect["R_upper_worst"], f"{b} k={k}: CSV R_upper_worst mismatch")
                if row["theta_lower_below_y1"]:
                    require(row["theta_lower_below_y1"] == sect["theta_lower_below_y1"], f"{b} k={k}: CSV theta mismatch")
        require(cell_sum == int(s5["cells"]), f"{b}: total height cells count mismatch")

        # Tail
        s7 = bd["step7"]
        require(s7["status"] == "PASS", f"{b}: tail status != PASS")
        require(F(s7["T"]) == T and int(s7["J"]) == J, f"{b}: tail T/J mismatch")
        require(F(s7["lower_y_squared"]) == y0 * y0, f"{b}: tail lower_y_squared != y0^2")
        require(int(s7["interval_gates"]) == 48, f"{b}: tail interval_gates != 48")
        require(0 < F(s7["D_upper"]) < 1, f"{b}: tail D_upper not in (0, 1)")
        require(F(s7["post_error_lower"]) > 0, f"{b}: tail post_error_lower <= 0")

        # Frozen-radius exact recomputation
        for item in bd["gates"]["frozen_radius"]:
            a_v, b_v = int(item["a"]), int(item["b"])
            q_ex = F(a_v * a_v) - T / 16
            sep = q_ex - F(25, 24) * b_v
            require(q_ex == F(item["q_exact"]) and sep == F(item["q_minus_25b_over_24"]) and sep > 0, f"{b}: frozen radius exact mismatch at a={a_v}")
            base_q = eu * b_v / q_ex
            rad_up = root_upper(base_q ** y0.numerator, y0.denominator)
            require(rad_up == F(item["radius_at_y0_upper"]) and rad_up < 1, f"{b}: frozen radius y0 upper mismatch at a={a_v}")
            require(1 - rad_up == F(item["margin_at_y0_lower"]), f"{b}: frozen radius margin mismatch at a={a_v}")
            fr_count += 1
    return fr_count


# --- Recipe 6: Directed Exports, 76 Final Gates, Wrong-Direction Control ---

def verify_recipe6_directed_and_gates(data: dict) -> tuple:
    dexp = data["directed"]["exports"]
    exports = dexp["exports"]
    require(len(exports) == 44, f"Expected 44 entries in DIRECTED-EXPORTS.json, got {len(exports)}")

    finite_count = 0
    sentinel_count = 0
    for item in exports:
        b = item["bound"]
        leg_k = int(item["leg"])
        rtype = item["type"]
        field = item["field"]
        bd = data["bounds"][b]
        if "binary64_exact" not in item:
            require(item.get("stored") == "inf" and "unused sentinel" in item.get("classification", ""), f"Unexpected non-finite entry: {item}")
            sentinel_count += 1
            continue

        role = item["direction"]
        require(role in ("lower", "upper"), f"Unknown direction: {role}")
        hx_val = float.fromhex(item["binary64_hex"])
        require(math.isfinite(hx_val), f"Non-finite hex float: {item['binary64_hex']}")
        ex_q = F(item["binary64_exact"])
        require(F(hx_val) == ex_q, f"Hex float {item['binary64_hex']} != binary64_exact {ex_q}")
        dd_q = F(item["directed_decimal"])
        if role == "lower":
            require(dd_q <= ex_q, f"Inward lower directed export on {b} leg={leg_k} {rtype} {field}")
        else:
            require(dd_q >= ex_q, f"Inward upper directed export on {b} leg={leg_k} {rtype} {field}")

        # Verify presence in directed CSV and hex CSV
        dir_row = next(r for r in bd["csv_dir"][leg_k] if r["type"] == rtype)
        hex_row = next(r for r in bd["csv_hex"][leg_k] if r["type"] == rtype)
        require(dir_row[field] == item["directed_decimal"], f"Directed decimal absent from CSV: {b} k={leg_k} {rtype} {field}")
        require(hex_row[field] == item["binary64_hex"], f"Binary64 hex absent from CSV: {b} k={leg_k} {rtype} {field}")
        finite_count += 1

    require(finite_count == 42 and sentinel_count == 2, f"Expected 42 finite + 2 sentinels, got {finite_count}+{sentinel_count}")

    # Verify all 76 gates in ALL-GATE-MARGINS.csv and parity with GATES.json
    csv_rows = data["directed"]["all_gates_csv"]
    require(len(csv_rows) == 76, f"Expected 76 gate rows in ALL-GATE-MARGINS.csv, got {len(csv_rows)}")
    gates_by_key = {}
    for b in BOUNDS:
        for gt in data["bounds"][b]["gates"]["gates"]:
            gates_by_key[(b, gt["gate"])] = gt
    require(len(gates_by_key) == 76, f"Expected 76 gates across GATES.json files, got {len(gates_by_key)}")

    for row in csv_rows:
        key = (row["bound"], row["gate"])
        require(key in gates_by_key, f"CSV gate {key} missing from GATES.json")
        gt = gates_by_key[key]
        m_csv = F(row["margin_exact"])
        m_json = F(gt["margin_exact"])
        require(m_csv == m_json and m_csv > 0, f"Gate {key} mismatch or nonpositive")
        require(row["positive"] == "True" and gt["positive"] is True, f"Gate {key} not flagged positive")

    # Verify WRONG-DIRECTION-CONTROL.json
    wdc = data["directed"]["wrong_control"]
    w_exact = F(wdc["binary64_exact"])
    w_wrong = F(wdc["deliberately_wrong_decimal"])
    w_corr = F(wdc["correct_decimal"])
    w_exc = F(wdc["excess_over_binary64_exact"])
    require(wdc["role"] == "lower" and wdc["rejected"] is True, "Wrong-direction control metadata invalid")
    require(w_wrong > w_exact and w_wrong - w_exact == w_exc and w_exc > 0, "Wrong-direction control excess mismatch")
    require(w_corr <= w_exact, "Correct decimal in control is inward")
    return finite_count, sentinel_count, len(csv_rows)


# --- Certificate-to-Lean-to-Manuscript Exact Parity ---

def parse_lean_list(lean_text: str, def_name: str) -> list:
    m = re.search(rf"def\s+{re.escape(def_name)}\b[^=]*:=\s*\[(.*?)\n\]", lean_text, re.S)
    require(m is not None, f"Could not locate Lean definition {def_name}")
    body = m.group(1)
    rows = []
    for ln in body.splitlines():
        s = ln.strip().rstrip(",")
        if not s:
            continue
        require(s.startswith("(") and s.endswith(")"), f"Malformed Lean tuple line in {def_name}: {s}")
        inner = s[1:-1]
        parts = [p.strip() for p in inner.split(",")]
        parsed = []
        for p in parts:
            if p == "true":
                parsed.append(True)
            elif p == "false":
                parsed.append(False)
            else:
                pm = re.fullmatch(r"\((-?\d+)\s*:\s*Int\)", p)
                if pm:
                    parsed.append(int(pm.group(1)))
                else:
                    parsed.append(int(p))
        rows.append(tuple(parsed))
    return rows


def verify_cert_lean_manuscript_parity(data: dict) -> None:
    lean_text = (LEAN_DIR / "DeBruijnNewmanCertified.lean").read_text(encoding="utf-8")

    # 1. 42 directed exports parity
    lean_dexp = parse_lean_list(lean_text, "directedExports42")
    cert_dexp = [
        (e["direction"] == "lower", F(e["directed_decimal"]).numerator, F(e["directed_decimal"]).denominator,
         F(e["binary64_exact"]).numerator, F(e["binary64_exact"]).denominator)
        for e in data["directed"]["exports"]["exports"]
        if "binary64_exact" in e
    ]
    require(lean_dexp == cert_dexp, "Lean directedExports42 differs from DIRECTED-EXPORTS.json")

    # 2. 76 gates parity
    lean_gates = parse_lean_list(lean_text, "finalGates76")
    cert_gates = [
        (F(r["margin_exact"]).numerator, F(r["margin_exact"]).denominator)
        for r in data["directed"]["all_gates_csv"]
    ]
    require(lean_gates == cert_gates, "Lean finalGates76 differs from ALL-GATE-MARGINS.csv")

    # 3. 15 frozen-radius subshards parity
    lean_fr = parse_lean_list(lean_text, "frozenRadiusSubshards")
    cert_fr = []
    for b in ("0p170", "0p1715"):
        t_q = F(data["bounds"][b]["tuple"]["T"])
        for it in data["bounds"][b]["gates"]["frozen_radius"]:
            q_ex = F(it["q_exact"])
            sep = F(it["q_minus_25b_over_24"])
            cert_fr.append((int(it["a"]), int(it["b"]), t_q.numerator, t_q.denominator,
                            q_ex.numerator, q_ex.denominator, sep.numerator, sep.denominator))
    require(lean_fr == cert_fr, "Lean frozenRadiusSubshards differs from GATES.json")

    # 4. 15 R2 subshards parity
    lean_r2 = parse_lean_list(lean_text, "r2SubshardRecomp")
    cert_r2 = []
    for b in ("0p170", "0p1715"):
        tup = data["bounds"][b]["tuple"]
        s6 = data["bounds"][b]["step6"]
        g = data["bounds"][b]["gates"]
        dy = F(tup["y1"]) - F(tup["y0"])
        sub = F(s6["error_upper"]) + F(s6["K_cap_upper"]) + F(g["band_mass_upper_exact"])
        for ss in s6["block_rows_y1_to_Y"]["subshards"]:
            fn = F(ss["floor_noblock_at_worst"])
            th = F(ss["theta_lower"])
            mu = F(ss["M_upper_at_worst"])
            wm = F(ss["worst_R2_margin"])
            pv = F(ss["proviso_at_worst"])
            cert_r2.append((fn.numerator, fn.denominator, th.numerator, th.denominator,
                            dy.numerator, dy.denominator, mu.numerator, mu.denominator,
                            sub.numerator, sub.denominator, wm.numerator, wm.denominator,
                            pv.numerator, pv.denominator))
    require(lean_r2 == cert_r2, "Lean r2SubshardRecomp differs from STEP6.json")

    # 5. Headline values & counts parity in MANUSCRIPT.md
    ms = (ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8")
    ms_lines = ms.splitlines()
    require(len(ms_lines) > 350, "MANUSCRIPT.md unexpectedly short")

    def fmt_tex_int(val: int) -> str:
        return f"{val:,}".replace(",", "{,}")

    def frac_str(q: F) -> str:
        return f"{q.numerator}/{q.denominator}"

    # 5a. Title line headline bounds
    b_exact = {b: F(data["bounds"][b]["tuple"]["bound"]) for b in BOUNDS}
    title_line = ms_lines[0]
    require(title_line.startswith("# "), "MANUSCRIPT.md title line missing")
    for b in BOUNDS:
        require(frac_str(b_exact[b]) in title_line, f"Title missing exact bound {frac_str(b_exact[b])}")

    # 5b. Global guard: every fraction after \Lambda \le in MANUSCRIPT.md must be valid
    allowed_lambda_fracs = {"1/2"} | {frac_str(b_exact[b]) for b in BOUNDS}
    for m in re.finditer(r"\\Lambda\s*\\le\s*(\d+/\d+)", ms):
        require(m.group(1) in allowed_lambda_fracs, f"Unexpected rational bound after \\Lambda \\le in MANUSCRIPT.md: {m.group(1)}")

    # 5c. Abstract tuple table rows (decimal, exact rational, T, y0, Y, N_start, J, rows)
    dec_labels = {"0p170": "0.170", "0p1715": "0.1715", "0p172": "0.172"}
    for b in BOUNDS:
        tup = data["bounds"][b]["tuple"]
        s4 = data["bounds"][b]["step4"]
        prefix = f"| **$\\Lambda \\le {dec_labels[b]}$**"
        matching = [ln for ln in ms_lines if ln.startswith(prefix)]
        require(len(matching) == 1, f"Abstract table row missing or duplicated for {b}")
        cells = [c.strip() for c in matching[0].strip("|").split("|")]
        require(len(cells) == 8, f"Abstract table row column count invalid for {b}")
        require(cells[1] == f"${tup['bound']}$", f"Abstract table exact bound mismatch for {b}: {cells[1]}")
        require(cells[2] == f"${tup['T']}$", f"Abstract table T mismatch for {b}: {cells[2]}")
        require(cells[3] == f"${tup['y0']}$", f"Abstract table y0 mismatch for {b}: {cells[3]}")
        require(cells[4] == f"${tup['Y']}$", f"Abstract table Y mismatch for {b}: {cells[4]}")
        exp_n_cell = f"${fmt_tex_int(int(tup['N_start']))} \\dots {fmt_tex_int(int(tup['J']))}$ (${fmt_tex_int(int(s4['rows']))}$)"
        require(cells[5] == exp_n_cell, f"Abstract table N/rows mismatch for {b}: {cells[5]}")

    # 5d. Section 2.2 exact tuple identities and Platt-Trudgian verified height
    require(f"X = {fmt_tex_int(EXPECTED_X)}" in ms, "MANUSCRIPT.md missing exact X in Section 2.2")
    require(f"N_{{\\mathrm{{start}}}} = {fmt_tex_int(EXPECTED_N_START)}" in ms, "MANUSCRIPT.md missing exact N_start in Section 2.2")
    require(f"H = {fmt_tex_int(PLATT_TRUDGIAN_H)}" in ms, "MANUSCRIPT.md missing Platt-Trudgian H")
    for b in BOUNDS:
        tup = data["bounds"][b]["tuple"]
        T_q, y0_q, Y_q, bd_q = F(tup["T"]), F(tup["y0"]), F(tup["Y"]), F(tup["bound"])
        J_v = int(tup["J"])
        sec22_head = f"**`{dec_labels[b]}`:** $T = {tup['T']}$, $y_0 = {tup['y0']}$, $Y = {tup['Y']}$, $J = {fmt_tex_int(J_v)}$"
        require(sec22_head in ms, f"Section 2.2 tuple line mismatch for {b}")
        require(f"= \\frac{{{bd_q.numerator}}}{{{bd_q.denominator}}} = {dec_labels[b]}$." in ms, f"Section 2.2 T+y0^2/2 identity mismatch for {b}")
        hc_diff = (Y_q * Y_q - (1 - 2 * T_q)) * (10 ** 12)
        require(hc_diff.denominator == 1, f"Unexpected height-cover denominator for {b}")
        require(f"$Y^2 - (1 - 2T) = \\frac{{{fmt_tex_int(hc_diff.numerator)}}}{{10^{{12}}}} > 0$." in ms, f"Section 2.2 height-cover excess mismatch for {b}")

    # 5e. Section 2.3 stored stage metrics table (shards, rows, wall, height, margins, tail, gates)
    def table_row_cells(label_prefix: str) -> list:
        hits = [ln for ln in ms_lines if ln.startswith(f"| {label_prefix}")]
        require(len(hits) == 1, f"Section 2.3 metric row missing or duplicated: {label_prefix}")
        cells = [c.strip() for c in hits[0].strip("|").split("|")]
        require(len(cells) == 4, f"Section 2.3 metric row column count invalid: {label_prefix}")
        return cells[1:]

    hdr_cells = table_row_cells("Metric |")
    for idx, b in enumerate(BOUNDS):
        require(f"`{dec_labels[b]}` (${frac_str(b_exact[b])}$)" == hdr_cells[idx], f"Section 2.3 header mismatch for {b}")

    shard_counts = {b: len(data["bounds"][b]["step4"]["finite"]) + len(data["bounds"][b]["step4"].get("block_subshards", [])) for b in BOUNDS}
    total_shards_exp = sum(shard_counts.values())
    total_rows_exp = sum(int(data["bounds"][b]["step4"]["rows"]) for b in BOUNDS)
    gate_counts = {b: len(data["bounds"][b]["gates"]["gates"]) for b in BOUNDS}
    total_gates_exp = sum(gate_counts.values())
    finite_exp_cnt = len(cert_dexp)

    row_cov = table_row_cells("Finite rows covered (all positive) |")
    row_wall = table_row_cells("Wall boxes settled (0 splits) |")
    row_hcells = table_row_cells("Height cells, worst")
    row_plain = table_row_cells("Plain margin (lower) |")
    row_sblk = table_row_cells("Short-block margin on")
    row_r2 = table_row_cells("Worst $R_2$ margin on")
    row_tail_d = table_row_cells("Tail ratio $D$ at $J$")
    row_tail_pe = table_row_cells("Tail post-error at $J$")
    row_gates = table_row_cells("Strict positive final gates in `GATES.json` |")

    for idx, b in enumerate(BOUNDS):
        bd = data["bounds"][b]
        s3, s4, s5, s6, s7 = bd["step3"], bd["step4"], bd["step5"], bd["step6"], bd["step7"]
        require(
            row_cov[idx] == f"${fmt_tex_int(int(s4['rows']))}$ (`{shard_counts[b]}` shards)",
            f"Section 2.3 rows/shards mismatch for {b}: {row_cov[idx]}",
        )
        require(row_wall[idx] == f"${fmt_tex_int(int(s3['boxes']))}$", f"Section 2.3 wall boxes mismatch for {b}: {row_wall[idx]}")
        require(row_hcells[idx].startswith(f"${int(s5['cells'])}$,"), f"Section 2.3 height cells mismatch for {b}: {row_hcells[idx]}")
        require(row_gates[idx] == f"${gate_counts[b]}$", f"Section 2.3 gate count mismatch for {b}: {row_gates[idx]}")

        # Parse and check displayed decimal bounds against exact rational margins (outward direction)
        p_txt = row_plain[idx].strip("$")
        p_exact = F(s6["plain"]["margin"]) if "plain" in s6 else F(s6["post_error_margin"])
        require(F(p_txt) <= p_exact and (p_exact - F(p_txt)) < F(1, 10 ** 6), f"Section 2.3 plain margin mismatch for {b}: {p_txt}")

        td_txt = row_tail_d[idx].strip("$")
        td_exact = F(s7["D_upper"])
        require(F(td_txt) >= td_exact and (F(td_txt) - td_exact) < F(1, 10 ** 4), f"Section 2.3 tail D mismatch for {b}: {td_txt}")

        tpe_txt = row_tail_pe[idx].strip("$")
        tpe_exact = F(s7["post_error_lower"])
        require(F(tpe_txt) <= tpe_exact and (tpe_exact - F(tpe_txt)) < F(1, 10 ** 4), f"Section 2.3 tail post-error mismatch for {b}: {tpe_txt}")

        if s4.get("block_subshards"):
            sb_txt = row_sblk[idx].strip("$")
            sb_exact = F(s6["block_rows_y0_to_y1"]["margin"])
            require(F(sb_txt) <= sb_exact and (sb_exact - F(sb_txt)) < F(1, 10 ** 5), f"Section 2.3 short-block margin mismatch for {b}: {sb_txt}")

            r2_txt = row_r2[idx].strip("$")
            r2_exact = F(s6["block_rows_y1_to_Y"]["worst_margin"])
            require(F(r2_txt) <= r2_exact and (r2_exact - F(r2_txt)) < F(1, 10 ** 5), f"Section 2.3 R2 margin mismatch for {b}: {r2_txt}")
        else:
            require(row_sblk[idx] == "not used" and row_r2[idx] == "not used", f"Section 2.3 expected 'not used' for {b}")

    # 5f. Evidence bullets, Section 3.10, Section 4, Section 5 ledger, Section 6 protocol exact counts & values
    required_phrases = [
        "`64` constants, `30/30` target declarations",
        "`4/4` genuine planted negative controls",
        "T + y_0^2/2 \\in \\{17/100, 343/2000, 43/250\\}",
        f"`{len(cert_fr)}/{len(cert_fr)}` frozen-radius subshards",
        f"`{finite_exp_cnt}/{finite_exp_cnt}` finite directed binary64-to-decimal exports",
        f"`{total_gates_exp}/{total_gates_exp}` final gate exact rationals",
        f"The `{len(HISTORICAL_CERT_SHA256)}` immutable stage/gate/export certificate files",
        f"`{len(HISTORICAL_CERT_SHA256)}/{len(HISTORICAL_CERT_SHA256)}` historical SHA-256 hashes",
        "(`6912`, `6496`, `6272`)",
        "The three headline bounds $\\Lambda \\le 17/100$, $\\Lambda \\le 343/2000$, and $\\Lambda \\le 43/250$.",
        f"All `44` endpoint/sentinel fields",
        f"**`{finite_exp_cnt}` finite endpoints**",
        f"Every single one of the `{total_gates_exp}` final gates across all three bounds (`{gate_counts['0p170']}` at `0.170`, `{gate_counts['0p1715']}` at `0.1715`, `{gate_counts['0p172']}` at `0.172`)",
        "1.6172943298374978",
        "Conditional bound $\\Lambda \\le 43/250 = 0.172$",
        f"all `{gate_counts['0p172']}` gates Lean-proved",
        "Conditional bound $\\Lambda \\le 343/2000 = 0.1715$",
        f"all `{gate_counts['0p1715']}` gates Lean-proved",
        "Conditional bound $\\Lambda \\le 17/100 = 0.170$",
        f"all `{gate_counts['0p170']}` gates Lean-proved",
        f"All `{len(HISTORICAL_CERT_SHA256)}/{len(HISTORICAL_CERT_SHA256)}` immutable certificate files",
        f"(`{total_gates_exp}` gates, `{finite_exp_cnt}` exports)",
        f"all `{total_shards_exp}` shards across all `3` bounds",
        f"all `{finite_exp_cnt}` exports + `{total_gates_exp}` gates",
        f"all `{finite_exp_cnt}` finite exports",
        f"all `{total_gates_exp}` gates Lean-proved",
        f"historical `{len(HISTORICAL_CERT_SHA256)}/{len(HISTORICAL_CERT_SHA256)}` legacy certificate hash",
        f"`{total_shards_exp}` finite shards across `{fmt_tex_int(total_rows_exp)}` total rows",
        f"`{total_gates_exp}`-gate CSV/JSON exact match",
        "0.00021738", "0.00073740", "0.0038103",
        "0.00077030", "0.0057199", "0.0052569", "0.0051348",
        "0.99558", "0.95080", "0.87283",
        "0.002856", "0.031663", "0.081802",
    ]
    for phrase in required_phrases:
        require(phrase in ms, f"Verified headline value or count missing from MANUSCRIPT.md: {phrase}")

    # Guard against partial edits leaving stale total-gate-count mutations alongside intact mentions
    bad_gate_ref = re.findall(r"`(\d+)/76`\s+final\s+gate|`76/(\d+)`\s+final\s+gate|`(\d+)`-gate\s+CSV/JSON|`(\d+)`\s+final\s+gates", ms)
    for grp in bad_gate_ref:
        num = next(x for x in grp if x)
        require(int(num) == total_gates_exp, f"Corrupted total gate count in MANUSCRIPT.md: {num} != {total_gates_exp}")


# --- Genuine Planted Python Negative Controls (6/6) ---

def run_planted_python_controls(data: dict, pi_iv: Interval, block_primes: list) -> int:
    def must_reject(name: str, fn) -> None:
        try:
            fn()
        except VerificationError:
            return
        raise VerificationError(f"Planted Python negative control escaped rejection: {name}")

    # Plant 1: Inward theta directed export (real WRONG-DIRECTION-CONTROL mutation)
    m1 = copy.deepcopy(data)
    for item in m1["directed"]["exports"]["exports"]:
        if item["bound"] == "0p170" and item["leg"] == 6 and item["type"] == "BLOCK" and item["field"] == "theta_lower_below_y1":
            item["directed_decimal"] = m1["directed"]["wrong_control"]["deliberately_wrong_decimal"]
            break
    must_reject("plant1_inward_theta_export", lambda: verify_recipe6_directed_and_gates(m1))

    # Plant 2: Drop a finite shard (breaks tiling continuity)
    m2 = copy.deepcopy(data)
    m2["bounds"]["0p170"]["step4"]["finite"].pop(0)
    must_reject("plant2_dropped_finite_shard", lambda: verify_recipe2_finite_shards(m2))

    # Plant 3: Inflate error_upper breaking STEP6 plain margin equality/positivity
    m3 = copy.deepcopy(data)
    m3["bounds"]["0p170"]["step6"]["error_upper"] = "1/100"
    must_reject("plant3_inflated_error_upper", lambda: verify_recipe4_final_margins(m3))

    # Plant 4: Lower K_cap_upper below fresh 95-digit outward upper bound
    m4 = copy.deepcopy(data)
    m4["bounds"]["0p172"]["cap"]["K_cap_upper"] = "1/100000000000"
    m4["bounds"]["0p172"]["step6"]["K_cap_upper"] = "1/100000000000"
    m4["bounds"]["0p172"]["gates"]["correction_cap_upper_exact"] = "1/100000000000"
    must_reject("plant4_tightened_kcap_upper", lambda: verify_recipe3_caps_and_h4(m4, pi_iv, block_primes))

    # Plant 5: Mutate tuple T breaking T + y0^2/2 = 17/100
    m5 = copy.deepcopy(data)
    m5["bounds"]["0p170"]["tuple"]["T"] = "3280/20000"
    must_reject("plant5_mutated_tuple_T", lambda: verify_recipe1_tuples(m5))

    # Plant 6: Flip sign of one gate in ALL-GATE-MARGINS.csv
    m6 = copy.deepcopy(data)
    m6["directed"]["all_gates_csv"][0]["margin_exact"] = "-" + m6["directed"]["all_gates_csv"][0]["margin_exact"]
    must_reject("plant6_negated_gate_margin", lambda: verify_recipe6_directed_and_gates(m6))

    return 6


# --- Pinned Lean 4.34.1 Compile + trustLevel=0 Replay + Planted Lean Fail ---

def locate_lean_4341() -> tuple:
    candidates = []
    if os.environ.get("LEAN_BIN"):
        candidates.append(Path(os.environ["LEAN_BIN"]))
    home = Path.home()
    for rel in (
        ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean.exe",
        ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean",
        ".elan/bin/lean.exe",
        ".elan/bin/lean",
    ):
        candidates.append(home / rel)
    w = shutil.which("lean")
    if w:
        candidates.append(Path(w))

    seen = set()
    for cand in candidates:
        cstr = str(cand)
        if cstr in seen or not cand.is_file():
            continue
        seen.add(cstr)
        proc = subprocess.run([cstr, "--version"], capture_output=True, text=True, check=False)
        ver = (proc.stdout + proc.stderr).strip()
        if proc.returncode == 0 and "4.34.1" in ver:
            return cstr, ver
    raise VerificationError("Pinned Lean 4.34.1 executable not found (set LEAN_BIN or install elan toolchain v4.34.1)")


def verify_lean_4341() -> tuple:
    lean_bin, ver_str = locate_lean_4341()
    with tempfile.TemporaryDirectory(prefix="gcy_dbn_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in (
            "DeBruijnNewmanCertified.lean",
            "DeBruijnNewmanCertified_planted_fail.lean",
            "CheckReplay.lean",
        ):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)

        # 1. Compile main Lean module with zero errors and zero warnings
        comp = subprocess.run(
            [lean_bin, "-R", str(tmp), "-o", str(tmp / "DeBruijnNewmanCertified.olean"), str(tmp / "DeBruijnNewmanCertified.lean")],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(comp.returncode == 0, f"Lean compile failed (rc={comp.returncode}): {comp.stdout}\n{comp.stderr}")
        combined = (comp.stdout + comp.stderr).strip()
        require(combined == "", f"Lean compile emitted unexpected output or warnings: {combined}")

        # 2. Replay through CheckReplay.lean at trustLevel = 0
        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "DeBruijnNewmanCertified", *LEAN_TARGETS],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        replay_line = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")]
        require(len(replay_line) == 1, f"Missing KERNEL_REPLAY_OK line: {rep.stdout}")
        require(f"targets={len(LEAN_TARGETS)}" in replay_line[0] and "trustLevel=0" in replay_line[0], f"Unexpected replay summary: {replay_line[0]}")

        # 3. Compile planted negative controls and verify all 4 are refuted by kernel decide (exit != 0)
        plant = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "DeBruijnNewmanCertified_planted_fail.lean")],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(plant.returncode != 0, "Planted Lean negative controls unexpectedly compiled with exit 0")
        p_out = plant.stdout + "\n" + plant.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(refuted == 4, f"Expected 4/4 planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        return ver_str, replay_line[0], refuted, plant.returncode


def main(argv=None) -> None:
    parser = argparse.ArgumentParser(
        description="Offline verifier for gcy-dbn-0170-v1 (Python stdlib + pinned Lean 4.34.1)."
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help="Run all 9 Python stages and planted Python controls without invoking Lean 4.34.1.",
    )
    args = parser.parse_args(argv)

    print("Verifying bundle: gcy-dbn-0170-v1")
    check_zero_asserts()
    n_files = check_sha256_manifest()
    print(f"  SHA256_OK ({n_files}/{n_files} exact + 0 extra; 42/42 historical certificate hashes matched)")

    data = load_all_bundle_data()
    verify_recipe1_tuples(data)
    print("  RECIPE1_TUPLES_AND_HEIGHT_OK (0.170=17/100, 0.1715=343/2000, 0.172=43/250; Y^2>1-2T; H margin >= 33.5)")

    n_shards = verify_recipe2_finite_shards(data)
    print(f"  RECIPE2_FINITE_SHARDS_OK ({n_shards} shards tiling 13,808,993 / 11,308,993 / 11,308,993 rows; handover & floors OK)")

    pi_iv = compute_pi_interval()
    block_primes = primes_above_13(3000)
    h4_max = verify_recipe3_caps_and_h4(data, pi_iv, block_primes)
    print(f"  RECIPE3_CORRECTION_CAP_AND_H4_OK (95-digit outward Machin pi + convexity + K_cap containment; H4_max={h4_max})")

    n_r2 = verify_recipe4_final_margins(data)
    print(f"  RECIPE4_FINAL_MARGINS_OK (3 plain + 2 short-block + {n_r2} R2 subshards + provisos exact match > 0)")

    n_fr = verify_recipe5_wall_height_tail_frozen(data)
    print(f"  RECIPE5_WALL_HEIGHT_TAIL_FROZEN_OK (wall 6912/6496/6272 boxes re-derived; height 106/116/95 cells; tail 48 gates; {n_fr} frozen-radius subshards)")

    n_fin, n_sent, n_gates = verify_recipe6_directed_and_gates(data)
    print(f"  RECIPE6_DIRECTED_EXPORTS_AND_GATES_OK ({n_fin} finite exports + {n_sent} unused sentinels; {n_gates}/76 gates > 0; wrong-direction control rejected)")

    verify_cert_lean_manuscript_parity(data)
    print("  CERT_LEAN_MANUSCRIPT_PARITY_OK (42 exports, 76 gates, 15 frozen-radius, 15 R2; headline values & counts parity in MANUSCRIPT.md)")

    n_py_plants = run_planted_python_controls(data, pi_iv, block_primes)
    print(f"  PLANTED_PYTHON_FAULTS_REJECTED_OK ({n_py_plants}/{n_py_plants})")

    if args.skip_lean:
        print("PYTHON_STAGES_PASSED (Lean skipped via --skip-lean)")
        return

    ver_str, replay_line, n_lean_plants, plant_rc = verify_lean_4341()
    print(f"  LEAN_VERSION_OK ({ver_str})")
    print("  LEAN_COMPILE_OK (0 errors, 0 warnings)")
    print(f"  {replay_line} (0 Classical.choice, 0 Quot.sound)")
    print(f"  PLANTED_LEAN_CONTROLS_REJECTED_OK ({n_lean_plants}/{n_lean_plants} refuted, exit={plant_rc})")
    print("ALL_BUNDLE_CHECKS_PASSED")


if __name__ == "__main__":
    try:
        main()
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
