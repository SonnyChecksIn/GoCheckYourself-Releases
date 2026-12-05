#!/usr/bin/env python3
"""Standalone zero-assert, zero-dependency exact-stdlib offline verifier for gcy-erdos128-0253-v1.

Verifies the unconditional Erdős Problem #128 sparse-half bound beta = 253/10000 = 0.0253
(kappa = 2*beta = 253/5000):
  - Stage 0: AST assert count == 0, exact bundle file/directory manifest, SHA256SUMS.txt,
             and pinned certificate SHA-256.
  - Stage 1: Complete triangle-free graph census through order 8 (1,1,2,3,7,14,38,107,410),
             exact root-type coverage (1,2,7,38 = 48 blocks), exhaustive partition of all
             57 rooted flag families (229,766 labelled graphs), sign verification of all
             3,421 multipliers and 1,885 exact rational SOS weights across all 61 PSD
             matrices (48 blocks + 13 localisers), plus live exact fraction-free Bareiss
             symmetric elimination on 59/61 matrices (dim <= 81; all 61/61 with --bareiss-all-61).
  - Stage 2: Direct from-scratch exact integer/rational evaluation of all 410 eight-vertex
             triangle-free hosts with coherent C/N pair-bucket aggregation, exact 819-case
             weighted-half polynomial identity corroboration (including 216 cases at s = 1/2),
             exact C5 pipage downward-vs-upward rounding check, and threshold ordering.
  - Stage 3: Strict parity across computed certificate quantities, Lean target axioms,
             Lean source header/docstrings, MANUSCRIPT.md, and README.md.
  - Stage 4: 9/9 isolated `python -O -I` planted negative controls rejected (exit 1).
  - Stage 5: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true),
             trustLevel = 0 kernel replay (CheckReplay.lean), independent Python SHA-256
             verification of all 12 pinned theorem types and 41 pinned local helper
             definitions, live bridge axiom cross-check, and 6/6 planted Lean controls
             individually refuted by kernel `decide`.

Standard library only; 0 Python AST assert statements; writes 0 bytes inside unpacked bundle.
"""

import argparse
import ast
from collections import defaultdict
import copy
from fractions import Fraction as F
import hashlib
from itertools import combinations, permutations, product
import json
from math import comb, factorial, perm, prod
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

sys.set_int_max_str_digits(0)

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = BUNDLE_ROOT / "data"
LEAN_DIR = BUNDLE_ROOT / "lean"
CERT_PATH = DATA_DIR / "cert_full_0253.json"
MANUSCRIPT_PATH = BUNDLE_ROOT / "MANUSCRIPT.md"
README_PATH = BUNDLE_ROOT / "README.md"
SHA256SUMS_PATH = BUNDLE_ROOT / "SHA256SUMS.txt"

HOST_ORDER = 8
EXPECTED_CENSUS_COUNTS = [1, 1, 2, 3, 7, 14, 38, 107, 410]
EXPECTED_CERT_SHA256 = "d832965c232e40e2001afddd3d4a7fd6641cae86c4c65becd6bd71e76d3045a8"
EXPECTED_MAX_HOST_INDEX = 61
EXPECTED_MAX_TOTAL_NUM = -15162574515000158283235844852570943
EXPECTED_MAX_TOTAL_DEN = 700000000000000000000000000000000000000000
EXPECTED_MAX_TOTAL_STR = f"{EXPECTED_MAX_TOTAL_NUM}/{EXPECTED_MAX_TOTAL_DEN}"
EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 172

SCALE_D = 10**12
SCALE_V = 10**12
SCALE_Q = 10**36
DEFAULT_BAREISS_DIM_CAP = 81

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/cert_full_0253.json",
    "lean/CheckReplay.lean",
    "lean/Erdos128Certified.lean",
    "lean/Erdos128Certified_planted_fail.lean",
    "scripts/independent_eval.py",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

LEAN_TARGETS = [
    "Erdos128Certified.threshold_chain_and_gaps",
    "Erdos128Certified.cardinality_threshold_equiv_floor_half",
    "Erdos128Certified.vertex_and_edge_padding_halves_valid",
    "Erdos128Certified.cside_pair_halves_validity_and_cleared_algebra",
    "Erdos128Certified.nside_pair_half_validity_and_boundary_tie",
    "Erdos128Certified.sum_of_squares_psd_nonneg",
    "Erdos128Certified.coherent_pair_bucket_max_dominance",
    "Erdos128Certified.weighted_host_average_strictly_negative",
    "Erdos128Certified.finite_blowup_collision_contradiction",
    "Erdos128Certified.pipage_concavity_and_odd_downward_rounding",
    "Erdos128Certified.sampling_denominators_and_census_cert",
    "Erdos128Certified.large_degree_independent_half_and_dichotomy",
]

LEAN_TARGETS_EMPTY_AXIOMS = {
    "Erdos128Certified.threshold_chain_and_gaps",
    "Erdos128Certified.sampling_denominators_and_census_cert",
}

PINNED_LEAN_TARGET_TYPE_SHA256 = {
    "Erdos128Certified.threshold_chain_and_gaps":
        "764415d7d27cb67fb9b986a66cd2e8aac243903fc37031e52364c180437344d4",
    "Erdos128Certified.cardinality_threshold_equiv_floor_half":
        "bba9ab011375a998190c1e41d5a15ffe1f4a13ea56addfeb559aea3d6a21d14a",
    "Erdos128Certified.vertex_and_edge_padding_halves_valid":
        "557d3dcb1ab511501b1e6b6d158d0f1ccd6f6a9e2b8c53a7ea0f8a2f95e9920a",
    "Erdos128Certified.cside_pair_halves_validity_and_cleared_algebra":
        "150b7b3aab5664acd15abe5369acb8f34026ee3f56b7465f9a5607aa90b4b93c",
    "Erdos128Certified.nside_pair_half_validity_and_boundary_tie":
        "c8d45facac8418c2abe7d617f7be396e6a072c19337192dfed98a574dabebeb6",
    "Erdos128Certified.sum_of_squares_psd_nonneg":
        "607c1e71fbe36e30d07620dc3bdba4f0cd863ccce4491d5f3a859ae3952c6af9",
    "Erdos128Certified.coherent_pair_bucket_max_dominance":
        "555d3ddf8d5a04aa21bf119a5e1427a2fe0b4b6a4c9c838af3a580d7768979b1",
    "Erdos128Certified.weighted_host_average_strictly_negative":
        "780c8db7b30b6416ceea54dc2fa59ab3388963d1b54bac858c1503588d2687a1",
    "Erdos128Certified.finite_blowup_collision_contradiction":
        "a99d4ab0d6a583d97a093d960dfe73d825cf824e74d4041e30aa9a1e3a7344bd",
    "Erdos128Certified.pipage_concavity_and_odd_downward_rounding":
        "d324bd87ac5653792d30ef6b6a3dcedff6d1e4983c261d29d9531a44091b8ede",
    "Erdos128Certified.sampling_denominators_and_census_cert":
        "d1d4d6055ac504f1893b166a14a9d6b6a93cc0237040558441fa5d926281e3ce",
    "Erdos128Certified.large_degree_independent_half_and_dichotomy":
        "db7baa37305259f179dfa0cae2ed600bf654be7aba16a76532ef32a444cce555",
}

PINNED_LEAN_HELPER_DEF_SHA256 = {
    "Erdos128Certified.PairBucket":
        "041e2f29f87ad5a5b1cd91e9eeaa5217c4a5e4ac6c14047d976aef9dc5a682d4",
    "Erdos128Certified.PairBucket.cVal":
        "fbbe5605e1c0e1d4f0093479fb9fc1c4bf20ba804afbe321e9524ea3d8a0d3a9",
    "Erdos128Certified.PairBucket.chooseC":
        "3727141169a3e601d0994ce08cfe3ab80c33e661d2cbfa0b2660515aac925887",
    "Erdos128Certified.PairBucket.mk":
        "bb8e6fbc129bf5d0d4b1c1aa585264a6301ec6f805555b8773a637a2a2949943",
    "Erdos128Certified.PairBucket.nVal":
        "cbe4851159bc46c012fc040a06cf0283a9a541bf6a05d98681af81aab2206801",
    "Erdos128Certified.binom":
        "84a6c1764e54bb9f00a55c001a203258164f71b77a4807b731ed4a7d46e47f23",
    "Erdos128Certified.binom._f":
        "c67789b82806006d461f9ed0640658dcf3d89f6b07b03d6b92bddae4bb7b71d2",
    "Erdos128Certified.bucketMax":
        "2219ff47b2f82d0196adf150e420e78e56dc32165fa452ef2ae72c8413a9f76a",
    "Erdos128Certified.bucketSelected":
        "13bae79ce1208ef695a09cebef3cc0738a8b937055f275941ab3f626d2bfdf12",
    "Erdos128Certified.c5Edges":
        "b7ececdffe54c751e5c8f204be17829677b7571d3c9f7fde9cbd9ec12843b375",
    "Erdos128Certified.c5EveryCeilingHalfHasEdge":
        "a2f40cbce46ace84f462606d8125776d2777423cf7e2ead2c319da43f9e7abaa",
    "Erdos128Certified.c5FloorHalfStats":
        "2d758e60bab96abab7a04e6da6c508cff47dd7bf3102bdab30dd736430f83c4f",
    "Erdos128Certified.c5Size":
        "ea911a547a737b1e27d54b46a75afd455490b2fcd5f229c1ecaad2b1ae6e0a9b",
    "Erdos128Certified.dotVec":
        "a2c73e04358d064da59440adf239fe5f29467f38d23eb8caa97b0045991e08de",
    "Erdos128Certified.dotVec._f":
        "8d02cdd45052ee2560d1f83de4f2edfc55b3f5670a9903514cf5e3f203883440",
    "Erdos128Certified.dotVec.match_1":
        "a1750269981c6d961bfba30cf27c93a1d00741423ab8b42ae62c1895533a62a2",
    "Erdos128Certified.fact":
        "2ac91e20e600ef457b5745f77d254ed49538c8832ad2e666bdc6c6df8500434b",
    "Erdos128Certified.fact._f":
        "486a69ddc57ec5d263a6b2d3b29f6f153c902add26d2ab746cfc057d91c88981",
    "Erdos128Certified.fact.match_1":
        "8325bf0d914e4f57da0396c77ad99c67e173f26f324cbaabe11cf3bcdf6c516e",
    "Erdos128Certified.fallingFact":
        "1a1c9243aafd16e4ecab840fa1681a368a8ed5ebad8cae930cefb4c98dc2b20b",
    "Erdos128Certified.fallingFact._f":
        "58d6e3a9fe973c17f43cd72a0e9d76687eeedbce0fd2c1bad8a8b36a4ff602a0",
    "Erdos128Certified.fallingFact.match_1":
        "525a2bbc77d882dd207ec5bd4918283a0f5338b1bc0b1e309b16a70736fb3a2b",
    "Erdos128Certified.intMax":
        "08c0aa1741930a1cb688cb41dc25e542e522325202aef939d3e555430d5d7db9",
    "Erdos128Certified.intMin":
        "e450a447a2f7cf751617fed36273c167ce84223e038a8bca30d133d6f3f5a6c0",
    "Erdos128Certified.locDenom":
        "463afc0c650b2e3ee3116e727e7b02106b7a0db3facfb292e552ecaae935330d",
    "Erdos128Certified.multDenom":
        "3e6cb0ab50f5bea14f2ee5fe51a6c29349e1511568726fc028807622f6dbcd7e",
    "Erdos128Certified.pipageDelta":
        "c9629072252d50768acff5167942b71e82cc23465eba497326deafb40342925b",
    "Erdos128Certified.sosEval":
        "a099ec1b488c7a3b91b1435d5dda9af2823003b1d6f20508da17944fce363533",
    "Erdos128Certified.sosEval._f":
        "e05830bdd1f48bbb3953613348299160746fb09362f4f05f9756a0e073306571",
    "Erdos128Certified.sosEval.match_1":
        "dd97a8a4e9641e42bb1d282e34c2ba83e7f56766a249539da4383909ea23c45f",
    "Erdos128Certified.squareDenom":
        "3015e0e33a3bc666cec16517499894d8ba253f37186f6b1bb0e3e12fd7515557",
    "Erdos128Certified.sumBucketMax":
        "cb1dc4c01983a6c922a61b451d95440a17adea8da297a6f20344494816eb795c",
    "Erdos128Certified.sumBucketMax._f":
        "cdf7cf485a7aee5c09f172362cf670a99fccbe5c669d800af4e861e15f0c2282",
    "Erdos128Certified.sumSelected":
        "3033c38af0ffb45ed39e0658f3836dd09373a838c238fa877372e8821bd10fa4",
    "Erdos128Certified.sumSelected._f":
        "0c1aa1577e802e548fc7f7273a5e1ef511f919c8d80dd955d9c4d0fde99c7898",
    "Erdos128Certified.sumSelected.match_1":
        "4de08a48f01faf9c5f98e189d0c56247187f221f2f99e39ba552c236f1cadd05",
    "Erdos128Certified.totalWeight":
        "b898e9846fb2df88b5dc74391735f9a9646c3678d4b501600adb315c6c019705",
    "Erdos128Certified.totalWeight._f":
        "5dd91b52326af0ad25aaeac405c135faaa5520cf67f317b68041b6763b61ca7d",
    "Erdos128Certified.weightedSum":
        "75d9253ef9f7a42d2d1079d7104cd9ba7702b6d6b44094caec3c019bb1926f93",
    "Erdos128Certified.weightedSum._f":
        "133bd1a20c5e6ae7a3365f05030b872c150bfa90e9f9a8502e7a2a1d166b4ce5",
    "Erdos128Certified.weightedSum.match_1":
        "7df9e094cb7546082dfdee3ff47adb991e740bb0948ab04b687ec2b55b81194b",
}


class VerificationError(RuntimeError):
    """Raised whenever any verification check fails (never disabled by -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Stage 0: Zero AST Asserts, Disk Manifest, SHA256SUMS.txt
# ---------------------------------------------------------------------------

def check_zero_asserts() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(Path(__file__).name))
    assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(not assert_lines, f"Verifier contains Python AST assert statement(s) at lines {assert_lines}")


def check_manifest_and_sha256(plant: int = 0) -> int:
    actual_files: list[str] = []
    actual_dirs: list[str] = []
    for dirpath, dirnames, filenames in os.walk(BUNDLE_ROOT):
        dp = Path(dirpath)
        for d in dirnames:
            actual_dirs.append(str((dp / d).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
        for fn in filenames:
            actual_files.append(str((dp / fn).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
    actual_files.sort()
    actual_dirs.sort()
    require(actual_dirs == EXPECTED_DIRS, f"Bundle directory manifest mismatch: got {actual_dirs}, expected {EXPECTED_DIRS}")
    require(actual_files == EXPECTED_FILES, f"Bundle file manifest mismatch: got {actual_files}, expected {EXPECTED_FILES}")

    require(SHA256SUMS_PATH.is_file(), "Missing SHA256SUMS.txt")
    listed: dict[str, str] = {}
    for line_no, raw_line in enumerate(SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines(), 1):
        s = raw_line.strip()
        if not s:
            continue
        m = re.match(r"^([0-9a-f]{64})\s+(.+)$", s)
        require(m is not None, f"Malformed SHA256SUMS.txt line {line_no}: {s!r}")
        digest, rel = m.group(1), m.group(2).strip().replace("\\", "/")
        require(rel not in listed, f"Duplicate SHA256SUMS.txt entry: {rel}")
        listed[rel] = digest

    expected_sealed = sorted(f for f in EXPECTED_FILES if f != "SHA256SUMS.txt")
    require(sorted(listed) == expected_sealed, f"SHA256SUMS.txt coverage mismatch: {sorted(listed)} vs {expected_sealed}")

    for rel, want in sorted(listed.items()):
        got = sha256_file(BUNDLE_ROOT / rel)
        if plant == 7 and rel == "data/cert_full_0253.json":
            # NC7: simulate single-byte certificate tamper
            raw = (BUNDLE_ROOT / rel).read_bytes()
            tampered = raw[:-1] + (b"X" if raw[-1:] != b"X" else b"Y")
            got = hashlib.sha256(tampered).hexdigest()
        require(got == want, f"SHA-256 mismatch on {rel}: expected {want}, got {got}")

    cert_hash = listed["data/cert_full_0253.json"]
    require(cert_hash == EXPECTED_CERT_SHA256, f"Certificate SHA-256 mismatch: {cert_hash} != {EXPECTED_CERT_SHA256}")
    return len(listed)


# ---------------------------------------------------------------------------
# Graph & Polynomial Primitives (Pure Python Stdlib, Exact Integer Arithmetic)
# ---------------------------------------------------------------------------

def edge_bit(i: int, j: int) -> int:
    if i > j:
        i, j = j, i
    return 1 << (j * (j - 1) // 2 + i)


def encode_edges(edges: list, n: int) -> int:
    res = 0
    for e in edges:
        require(isinstance(e, list) and len(e) == 2, f"Malformed edge: {e!r}")
        a, b = e
        require(isinstance(a, int) and isinstance(b, int) and 0 <= a < b < n, f"Invalid edge endpoints: {e!r}")
        bit = edge_bit(a, b)
        require((res & bit) == 0, f"Duplicate edge: {e!r}")
        res |= bit
    return res


def adjacency(code: int, n: int) -> tuple[int, ...]:
    rows = [0] * n
    for j in range(n):
        base = j * (j - 1) // 2
        for i in range(j):
            if code & (1 << (base + i)):
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return tuple(rows)


def independent(mask: int, rows: tuple[int, ...]) -> bool:
    for v in range(len(rows)):
        if (mask & (1 << v)) and (rows[v] & mask):
            return False
    return True


def triangle_free(rows: tuple[int, ...]) -> bool:
    n = len(rows)
    for i in range(n):
        ri = rows[i]
        for j in range(i):
            if (ri & (1 << j)) and (ri & rows[j]):
                return False
    return True


def code_on(rows: tuple[int, ...], vertices: tuple[int, ...]) -> int:
    out = 0
    for j, vj in enumerate(vertices):
        r = rows[vj]
        base = j * (j - 1) // 2
        for i in range(j):
            if r & (1 << vertices[i]):
                out |= 1 << (base + i)
    return out


def vertex_signatures(rows: tuple[int, ...]) -> tuple:
    n = len(rows)
    deg = [r.bit_count() for r in rows]
    return tuple(
        (deg[v], tuple(sorted(deg[w] for w in range(n) if rows[v] & (1 << w))))
        for v in range(n)
    )


def isomorphic(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...] | None:
    n = len(left)
    if n != len(right):
        return None
    a, b = vertex_signatures(left), vertex_signatures(right)
    if sorted(a) != sorted(b):
        return None
    choices = [[w for w in range(n) if a[v] == b[w]] for v in range(n)]
    image = [-1] * n

    def extend(used: int) -> tuple[int, ...] | None:
        rem = [v for v in range(n) if image[v] < 0]
        if not rem:
            return tuple(image)
        v = min(
            rem,
            key=lambda z: (
                sum(not (used & (1 << w)) for w in choices[z]),
                -sum(image[x] >= 0 and bool(left[z] & (1 << x)) for x in range(n)),
            ),
        )
        for w in choices[v]:
            if used & (1 << w):
                continue
            if any(
                image[x] >= 0 and bool(left[v] & (1 << x)) != bool(right[w] & (1 << image[x]))
                for x in range(n)
            ):
                continue
            image[v] = w
            ans = extend(used | (1 << w))
            if ans is not None:
                return ans
            image[v] = -1
        return None

    ans = extend(0)
    if ans is not None:
        require(len(set(ans)) == n, "Isomorphism not bijective")
        require(code_on(right, ans) == code_on(left, tuple(range(n))), "Isomorphism adjacency mismatch")
    return ans


def build_triangle_free_census(max_order: int) -> dict[int, list[tuple[int, ...]]]:
    levels: dict[int, list[tuple[int, ...]]] = {0: [()]}
    for n in range(max_order):
        buckets: dict[tuple, list[tuple[int, ...]]] = defaultdict(list)
        for old in levels[n]:
            for nb in range(1 << n):
                if not independent(nb, old):
                    continue
                rows = tuple((old[i] | ((1 << n) if (nb & (1 << i)) else 0)) for i in range(n)) + (nb,)
                sig = tuple(sorted(vertex_signatures(rows)))
                bucket = buckets[sig]
                if not any(isomorphic(rows, other) is not None for other in bucket):
                    require(triangle_free(rows), "Census generated a triangle")
                    bucket.append(rows)
        levels[n + 1] = sorted(
            (r for b in buckets.values() for r in b),
            key=lambda r: code_on(r, tuple(range(n + 1))),
        )
    counts = [len(levels[i]) for i in range(max_order + 1)]
    require(counts == EXPECTED_CENSUS_COUNTS, f"Triangle-free census counts {counts} != {EXPECTED_CENSUS_COUNTS}")
    return levels


def all_labelled_extensions(type_code: int, k: int, m: int) -> set[int]:
    universe = {type_code}
    for size in range(k, m):
        enlarged: set[int] = set()
        shift = size * (size - 1) // 2
        for old in universe:
            rows = adjacency(old, size)
            for nb in range(1 << size):
                if independent(nb, rows):
                    enlarged.add(old | (nb << shift))
        universe = enlarged
    return universe


def build_flag_family(k: int, m: int, type_code: int, flags: list) -> tuple[dict[int, int], tuple[int, ...], int]:
    lookup: dict[int, int] = {}
    flag_codes: list[int] = []
    rels = list(permutations(range(k, m)))
    base_k = tuple(range(k))
    root_mask = (1 << (k * (k - 1) // 2)) - 1
    for idx, edges in enumerate(flags):
        code = encode_edges(edges, m)
        require((code & root_mask) == type_code, f"Flag {idx} has wrong root type")
        adj = adjacency(code, m)
        require(triangle_free(adj), f"Flag {idx} contains a triangle")
        flag_codes.append(code)
        for p in rels:
            renamed = code_on(adj, base_k + p)
            prev = lookup.setdefault(renamed, idx)
            require(prev == idx, f"Two supplied flags share rooted orbit {renamed}")
    generated = all_labelled_extensions(type_code, k, m)
    require(set(lookup) == generated, f"Flag family ({k},{m},{type_code}) does not partition all labelled extensions")
    return lookup, tuple(flag_codes), len(generated)


def _term(c: int, factors: list[tuple[int, str]] = (), edge: tuple[int, int] | None = None):
    return c, tuple(factors), edge


# Exact integer polynomials for 4*N and 4*D (half features hX = 1 - 2*X).
HALF_SPECS = {
    "V_deg": (1, 1, None, [_term(2, [(0, "hu")])], []),
    "V_pad": (
        1, 4, None,
        [
            _term(4, [(0, "hu"), (1, "ru"), (2, "u"), (3, "ru")], (2, 3)),
            _term(1, [(0, "hu"), (1, "hu"), (2, "ru"), (3, "ru")], (2, 3)),
        ],
        [_term(4, [(0, "ru"), (1, "ru")])],
    ),
    "C_reg": (2, 1, "C", [_term(-2, [(0, "hs")])], []),
    "N_reg": (2, 1, "N", [_term(2, [(0, "hs")])], []),
    "C_shr_u": (2, 3, "C", [_term(4, [(0, "hu"), (1, "u"), (2, "b")], (1, 2))], [_term(4, [(0, "b")])]),
    "C_shr_w": (2, 3, "C", [_term(4, [(0, "hw"), (1, "w"), (2, "a")], (1, 2))], [_term(4, [(0, "a")])]),
    "C_shr_sym": (
        2, 4, "C",
        [_term(2, [(0, "hc"), (1, "hc"), (2, "a"), (3, "b")], (2, 3))],
        [_term(4, [(0, "xor"), (1, "xor")])],
    ),
    "C_hom": (2, 2, "C", [_term(4, [(0, "s"), (1, "s")], (0, 1))], [_term(16, [(0, "s"), (1, "s")])]),
    "N_pad": (
        2, 4, "N",
        [
            _term(4, [(0, "r"), (1, "r"), (2, "s"), (3, "s")], (2, 3)),
            _term(4, [(0, "hs"), (1, "r"), (2, "s"), (3, "r")], (2, 3)),
            _term(1, [(0, "hs"), (1, "hs"), (2, "r"), (3, "r")], (2, 3)),
        ],
        [_term(4, [(0, "r"), (1, "r")])],
    ),
    "C_sq": (2, 0, "C", [_term(4)], []),
    "N_sq": (2, 0, "N", [_term(4)], []),
    "E_mu1": (
        2, 4, None,
        [
            _term(4, [(0, "hu"), (1, "r"), (2, "u"), (3, "r")], (2, 3)),
            _term(1, [(0, "hu"), (1, "hu"), (2, "r"), (3, "r")], (2, 3)),
        ],
        [_term(4, [(0, "r"), (1, "r")])],
    ),
    "E_mu2": (
        2, 4, None,
        [
            _term(4, [(0, "hw"), (1, "r"), (2, "w"), (3, "r")], (2, 3)),
            _term(1, [(0, "hw"), (1, "hw"), (2, "r"), (3, "r")], (2, 3)),
        ],
        [_term(4, [(0, "r"), (1, "r")])],
    ),
}


def compute_features(rows: tuple[int, ...], roots: tuple[int, ...]) -> list[dict[str, int]]:
    out: list[dict[str, int]] = []
    has_two = len(roots) == 2
    r0 = rows[roots[0]]
    r1 = rows[roots[1]] if has_two else 0
    for v in range(len(rows)):
        u = 1 if (r0 & (1 << v)) else 0
        w = 1 if (has_two and (r1 & (1 << v))) else 0
        c = u * w
        s = 1 if (u or w) else 0
        out.append({
            "u": u, "w": w, "ru": 1 - u, "a": u * (1 - w), "b": w * (1 - u),
            "c": c, "s": s, "r": 1 - s, "xor": u + w - 2 * c,
            "hu": 1 - 2 * u, "hw": 1 - 2 * w, "hc": 1 - 2 * c, "hs": 1 - 2 * s,
        })
    return out


def eval_poly(poly: list, rows: tuple[int, ...], vals: list[dict[str, int]], roles: tuple[int, ...]) -> int:
    ans = 0
    for coeff, factors, edge in poly:
        if edge is not None and not (rows[roles[edge[0]]] & (1 << roles[edge[1]])):
            continue
        val = coeff
        for pos, feat in factors:
            val *= vals[roles[pos]][feat]
            if not val:
                break
        ans += val
    return ans


def parse_scaled_rational(raw: str, scale: int) -> int:
    require(isinstance(raw, str) and bool(raw.strip()), f"Non-string rational: {raw!r}")
    if "/" in raw:
        parts = raw.split("/")
        require(len(parts) == 2, f"Malformed rational string: {raw!r}")
        num, den = int(parts[0]), int(parts[1])
        require(den > 0, f"Non-positive denominator in {raw!r}")
    else:
        num, den = int(raw), 1
    q, rem = divmod(scale, den)
    require(rem == 0, f"Denominator {den} does not divide exact scale {scale}")
    return num * q


def assemble_sos_matrix(squares: list[dict], dim: int, label: str) -> tuple[list[list[int]], int]:
    """Verify every exact rational weight d_r > 0 and assemble exact integer 10^36 * Q = sum D_r V_r V_r^T."""
    require(len(squares) > 0, f"{label}: empty square list")
    qmat = [[0] * dim for _ in range(dim)]
    for idx, sq in enumerate(squares):
        d_int = parse_scaled_rational(sq["d"], SCALE_D)
        require(d_int > 0, f"{label}: non-positive SOS weight at square {idx}: {sq['d']!r}")
        v_raw = sq["v"]
        require(isinstance(v_raw, list) and len(v_raw) == dim, f"{label}: square {idx} vector dimension mismatch")
        v_int = [parse_scaled_rational(x, SCALE_V) for x in v_raw]
        for i in range(dim):
            vi = v_int[i]
            if not vi:
                continue
            dvi = d_int * vi
            row = qmat[i]
            for j in range(i, dim):
                row[j] += dvi * v_int[j]
    for i in range(dim):
        require(qmat[i][i] > 0, f"{label}: non-positive Gram diagonal at {i}")
        for j in range(i):
            qmat[i][j] = qmat[j][i]
    return qmat, len(squares)


def bareiss_psd(matrix: list[list[int]], label: str) -> tuple[int, int, int]:
    """Exact fraction-free symmetric Bareiss elimination; rejects negative pivots and nonzero remainders."""
    n = len(matrix)
    work = [row[:] for row in matrix]
    prev = 1
    pos_pivots = 0
    zero_pivots = 0
    divs = 0
    for k in range(n):
        piv = work[k][k]
        if piv < 0:
            raise VerificationError(f"PSD negative pivot in {label} at position {k}")
        if piv == 0:
            require(all(work[k][j] == 0 for j in range(k, n)), f"PSD zero pivot with nonzero row in {label} at {k}")
            zero_pivots += 1
            continue
        pos_pivots += 1
        rk = work[k]
        for i in range(k + 1, n):
            col = work[i][k]
            row = work[i]
            for j in range(i, n):
                q, rem = divmod(piv * row[j] - col * rk[j], prev)
                require(rem == 0, f"Non-exact Bareiss division in {label} at ({k},{i},{j})")
                row[j] = q
                work[j][i] = q
                divs += 1
        prev = piv
    return pos_pivots, zero_pivots, divs


# ---------------------------------------------------------------------------
# Stage 1: Certificate Structure, Flag Universes, & PSD Matrices
# ---------------------------------------------------------------------------

def run_stage_1_prepare(
    cert: dict,
    levels: dict[int, list[tuple[int, ...]]],
    bareiss_all_61: bool = False,
    plant: int = 0,
    run_bareiss: bool = True,
) -> dict:
    require(cert.get("level") == HOST_ORDER, f"Unexpected certificate level: {cert.get('level')!r}")
    kappa = F(cert["kappa"])
    beta = F(cert["beta_claim"])
    require(kappa == F(253, 5000), f"Unexpected kappa: {kappa}")
    require(beta == F(253, 10000) and kappa == 2 * beta, f"Unexpected beta normalization: beta={beta}, kappa={kappa}")

    families: dict[tuple[int, int, int], tuple[dict[int, int], tuple[int, ...], int]] = {}

    def get_family(k: int, m: int, tc: int, flags: list) -> dict[int, int]:
        key = (k, m, tc)
        if key not in families:
            families[key] = build_flag_family(k, m, tc, flags)
        else:
            codes = tuple(encode_edges(e, m) for e in flags)
            require(families[key][1] == codes, f"Inconsistent flag ordering on {key}")
        return families[key][0]

    bareiss_cap = (10**6 if bareiss_all_61 else DEFAULT_BAREISS_DIM_CAP) if run_bareiss else -1
    bareiss_mats = 0
    bareiss_pos = 0
    bareiss_divs = 0
    total_squares = 0

    blocks: list[dict] = []
    types_by_k: dict[int, list[tuple[int, ...]]] = defaultdict(list)

    for bi, b in enumerate(cert["blocks"]):
        k, m = b["k"], b["m"]
        require(k in (0, 2, 4, 6) and 2 * m - k == HOST_ORDER, f"Invalid block {bi} layout: k={k}, m={m}")
        tc = encode_edges(b["type_edges"], k)
        types_by_k[k].append(adjacency(tc, k))
        fam = get_family(k, m, tc, b["flags"])
        dim = len(b["flags"])
        squares = b["squares"]
        if plant == 2 and bi == 0:
            # NC2: flip one SOS weight negative
            squares = copy.deepcopy(squares)
            squares[0]["d"] = "-1/500000000000"
        qmat, nsq = assemble_sos_matrix(squares, dim, f"block-{bi}")
        total_squares += nsq

        if plant == 1 and bi == 0:
            # NC1: mutate reconstructed Gram entry Q[0][0] = -scale and verify Bareiss rejects it
            bad = [row[:] for row in qmat]
            bad[0][0] = -SCALE_Q
            bareiss_psd(bad, "planted-block-0-negative-pivot")

        if dim <= bareiss_cap:
            pos_p, zero_p, divs = bareiss_psd(qmat, f"block-{bi}")
            require(zero_p == 0 and pos_p == dim, f"block-{bi} unexpected pivot counts: pos={pos_p}, zero={zero_p}")
            bareiss_mats += 1
            bareiss_pos += pos_p
            bareiss_divs += divs

        a = m - k
        den = perm(HOST_ORDER, k) * comb(HOST_ORDER - k, a) * comb(HOST_ORDER - k - a, a)
        blocks.append({"index": bi, "k": k, "m": m, "a": a, "tc": tc, "fam": fam, "q": qmat, "den": den})

    # Verify exact root-type coverage at k = 0, 2, 4, 6
    for k in (0, 2, 4, 6):
        require(
            len(types_by_k[k]) == len(levels[k]),
            f"Root-type count mismatch at k={k}: got {len(types_by_k[k])}, expected {len(levels[k])}",
        )
        for h in levels[k]:
            matches = sum(isomorphic(h, t) is not None for t in types_by_k[k])
            require(matches == 1, f"Root type at k={k} matched {matches} times (expected 1)")

    cons: list[dict] = []
    locs: list[dict] = []
    total_multipliers = 0

    for group in ("cons", "loc"):
        for ci, c in enumerate(cert[group]):
            name = c["name"]
            require(name in HALF_SPECS, f"Unknown half polynomial: {name!r}")
            k, d, side, _, _ = HALF_SPECS[name]
            require(c["k"] == k and c["d"] == d, f"{group}[{ci}] arity mismatch for {name}")
            branch = c["branch"]
            if plant == 5 and group == "cons" and name == "C_shr_u":
                # NC5: corrupt C-side pair half branch label to N
                branch = "N"
            require(c["pair"] == (side is not None) and branch == side, f"{group}[{ci}] wrong C/N branch label for {name}")
            tc = encode_edges(c["type_edges"], k)
            expected_root = 1 if name.startswith("E_") else 0
            require(tc == expected_root, f"{group}[{ci}] wrong root type {tc} != {expected_root}")
            if group == "cons":
                a = c["mprime"]
                require(k + d + a <= HOST_ORDER, f"cons[{ci}] exceeds host size")
                fam = get_family(k, k + a, tc, c["mult_flags"])
                lam_raw = c["lam"]
                require(len(lam_raw) == len(c["mult_flags"]), f"cons[{ci}] multiplier length mismatch")
                lam = [parse_scaled_rational(x, SCALE_D) for x in lam_raw]
                require(all(x >= 0 for x in lam), f"cons[{ci}] contains negative multiplier")
                total_multipliers += len(lam)
                den = 4 * factorial(d) * perm(HOST_ORDER, k) * comb(HOST_ORDER - k, d) * comb(HOST_ORDER - k - d, a)
                cons.append({"index": ci, "name": name, "k": k, "d": d, "a": a, "side": side, "tc": tc, "fam": fam, "lam": lam, "den": den})
            else:
                a = (HOST_ORDER - k) // 2 if d == 0 else c["ml"]
                require(k + d + 2 * a <= HOST_ORDER, f"loc[{ci}] exceeds host size")
                fam = get_family(k, k + a, tc, c["flags"])
                dim = len(c["flags"])
                qmat, nsq = assemble_sos_matrix(c["squares"], dim, f"localiser-{ci}")
                total_squares += nsq
                if dim <= bareiss_cap:
                    pos_p, zero_p, divs = bareiss_psd(qmat, f"localiser-{ci}")
                    require(zero_p == 0 and pos_p == dim, f"localiser-{ci} unexpected pivot counts")
                    bareiss_mats += 1
                    bareiss_pos += pos_p
                    bareiss_divs += divs
                den = (
                    4 * factorial(d) * perm(HOST_ORDER, k) * comb(HOST_ORDER - k, d)
                    * comb(HOST_ORDER - k - d, a) * comb(HOST_ORDER - k - d - a, a)
                )
                locs.append({"index": ci, "name": name, "k": k, "d": d, "a": a, "side": side, "tc": tc, "fam": fam, "q": qmat, "den": den})

    require(len(blocks) == 48 and len(cons) == 15 and len(locs) == 13, "Unexpected block/cons/loc counts")
    require(len(families) == 57, f"Expected 57 flag families, got {len(families)}")
    labelled_total = sum(v[2] for v in families.values())
    require(labelled_total == 229766, f"Expected 229,766 labelled flag instances, got {labelled_total}")
    require(total_squares == 1885, f"Expected 1,885 SOS squares, got {total_squares}")
    require(total_multipliers == 3421, f"Expected 3,421 multipliers, got {total_multipliers}")

    return {
        "kappa": kappa,
        "beta": beta,
        "blocks": blocks,
        "cons": cons,
        "locs": locs,
        "families_count": len(families),
        "labelled_total": labelled_total,
        "total_squares": total_squares,
        "total_multipliers": total_multipliers,
        "bareiss_mats": bareiss_mats,
        "bareiss_pos": bareiss_pos,
        "bareiss_divs": bareiss_divs,
    }


# ---------------------------------------------------------------------------
# Stage 2: Direct Exact 410-Host Evaluation, Half Identities & C5 Rounding
# ---------------------------------------------------------------------------

FULL_MASK = (1 << HOST_ORDER) - 1
VERTICES_BY_MASK = {m: tuple(i for i in range(HOST_ORDER) if m & (1 << i)) for m in range(1 << HOST_ORDER)}
TWO_BITS = {m: VERTICES_BY_MASK[m] for m in range(1 << HOST_ORDER) if m.bit_count() == 2}
SUBSETS = {
    (m, sz): tuple(sum(1 << i for i in c) for c in combinations(VERTICES_BY_MASK[m], sz))
    for m in range(1 << HOST_ORDER)
    for sz in range(HOST_ORDER + 1)
}
SUBSET_VERTS = {
    (m, sz): tuple((s, VERTICES_BY_MASK[s]) for s in SUBSETS[(m, sz)])
    for m in range(1 << HOST_ORDER)
    for sz in range(HOST_ORDER + 1)
}


def make_moment_evaluator(kn: int, kd: int):
    cache: dict[tuple[str, int], int] = {}

    def get_moment_val(name: str, code: int) -> int:
        key = (name, code)
        v = cache.get(key)
        if v is not None:
            return v
        k, d, _side, num_p, den_p = HALF_SPECS[name]
        rows = adjacency(code, k + d)
        vals = compute_features(rows, tuple(range(k)))
        nn = 0
        dd = 0
        for roles in permutations(range(k, k + d)):
            nn += eval_poly(num_p, rows, vals, roles)
            dd += eval_poly(den_p, rows, vals, roles)
        res = kd * nn - kn * dd
        cache[key] = res
        return res

    return get_moment_val


def evaluate_single_host(
    rows: tuple[int, ...],
    blocks_by_kt: dict,
    cons_by_kt: dict,
    locs_by_kt: dict,
    k4_codes: set[int],
    k4_p3: set[int],
    k6_codes: set[int],
    k6_p3: set[int],
    k6_p4: set[int],
    k6_p5: set[int],
    get_moment_val,
    kd: int,
) -> F:
    base = F(0)
    branches: dict[tuple[int, int], list[F]] = defaultdict(lambda: [F(0), F(0)])

    # k = 0 block (a = 4, m = 4)
    for b in blocks_by_kt.get((0, 0), ()):
        fam, q, den = b["fam"], b["q"], b["den"]
        fid = {x: fam[code_on(rows, vs)] for x, vs in SUBSET_VERTS[(FULL_MASK, 4)]}
        acc = 0
        for x, i in fid.items():
            acc += q[i][fid[FULL_MASK ^ x]]
        if acc:
            base += F(acc, den * SCALE_Q)

    # k = 1 cons and locs (tc = 0)
    k1_cons = cons_by_kt.get((1, 0), ())
    k1_locs = locs_by_kt.get((1, 0), ())
    if k1_cons or k1_locs:
        for u in range(HOST_ORDER):
            avail = FULL_MASK ^ (1 << u)
            bit_u = 1 << u
            codes_by_sz: dict[int, dict[int, int]] = {}
            for sz in (1, 3, 4, 6):
                dmap: dict[int, int] = {}
                for s, vs in SUBSET_VERTS[(avail, sz)]:
                    out = 0
                    for j_idx, vj in enumerate(vs):
                        j = j_idx + 1
                        base_j = j * (j - 1) // 2
                        rv = rows[vj]
                        if rv & bit_u:
                            out |= 1 << base_j
                        for i_idx in range(j_idx):
                            if rv & (1 << vs[i_idx]):
                                out |= 1 << (base_j + i_idx + 1)
                    dmap[s] = out
                codes_by_sz[sz] = dmap
            for c in k1_cons:
                d, a, fam, lam, den = c["d"], c["a"], c["fam"], c["lam"], c["den"]
                lam_a = {s: lam[fam[cd]] for s, cd in codes_by_sz[a].items()}
                acc = 0
                for x, cd in codes_by_sz[d].items():
                    mv = get_moment_val(c["name"], cd)
                    if not mv:
                        continue
                    rest = avail ^ x
                    s_lam = 0
                    for y in SUBSETS[(rest, a)]:
                        s_lam += lam_a[y]
                    acc += mv * s_lam
                if acc:
                    base += F(acc, kd * den * SCALE_D)
            for c in k1_locs:
                d, a, fam, q, den = c["d"], c["a"], c["fam"], c["q"], c["den"]
                fid_a = {s: fam[cd] for s, cd in codes_by_sz[a].items()}
                acc = 0
                for x, cd in codes_by_sz[d].items():
                    mv = get_moment_val(c["name"], cd)
                    if not mv:
                        continue
                    rest = avail ^ x
                    s_q = 0
                    for y in SUBSETS[(rest, a)]:
                        qrow = q[fid_a[y]]
                        for z in SUBSETS[(rest ^ y, a)]:
                            s_q += qrow[fid_a[z]]
                    acc += mv * s_q
                if acc:
                    base += F(acc, kd * den * SCALE_Q)

    # k = 2 blocks, cons, locs (tc in {0, 1})
    for u in range(HOST_ORDER):
        ru = rows[u]
        bit_u = 1 << u
        for w in range(HOST_ORDER):
            if u == w:
                continue
            bit_w = 1 << w
            tc = 1 if (ru & bit_w) else 0
            avail = FULL_MASK ^ bit_u ^ bit_w
            pair = (u, w) if u < w else (w, u)
            need_sz = (1, 2, 3, 4, 5) if tc == 0 else (1, 2, 3, 4)
            codes_by_sz = {0: {0: tc}}
            for sz in need_sz:
                dmap = {}
                for s, vs in SUBSET_VERTS[(avail, sz)]:
                    out = tc
                    for j_idx, vj in enumerate(vs):
                        j = j_idx + 2
                        base_j = j * (j - 1) // 2
                        rv = rows[vj]
                        if rv & bit_u:
                            out |= 1 << base_j
                        if rv & bit_w:
                            out |= 1 << (base_j + 1)
                        for i_idx in range(j_idx):
                            if rv & (1 << vs[i_idx]):
                                out |= 1 << (base_j + i_idx + 2)
                    dmap[s] = out
                codes_by_sz[sz] = dmap

            for b in blocks_by_kt.get((2, tc), ()):
                fam, q, den = b["fam"], b["q"], b["den"]
                fid3 = {s: fam[cd] for s, cd in codes_by_sz[3].items()}
                acc = 0
                for x, i in fid3.items():
                    acc += q[i][fid3[avail ^ x]]
                if acc:
                    base += F(acc, den * SCALE_Q)

            fid_cache: dict[int, dict[int, int]] = {}
            for c in cons_by_kt.get((2, tc), ()):
                d, a, side, fam, lam, den = c["d"], c["a"], c["side"], c["fam"], c["lam"], c["den"]
                fid_a = fid_cache.get(a)
                if fid_a is None:
                    fid_a = {s: fam[cd] for s, cd in codes_by_sz[a].items()}
                    fid_cache[a] = fid_a
                lam_a = {s: lam[fi] for s, fi in fid_a.items()}
                acc = 0
                for x, cd in codes_by_sz[d].items():
                    mv = get_moment_val(c["name"], cd)
                    if not mv:
                        continue
                    rest = avail ^ x
                    s_lam = 0
                    for y in SUBSETS[(rest, a)]:
                        s_lam += lam_a[y]
                    acc += mv * s_lam
                if acc:
                    val = F(acc, kd * den * SCALE_D)
                    if side is None:
                        base += val
                    else:
                        branches[pair][0 if side == "C" else 1] += val

            for c in locs_by_kt.get((2, tc), ()):
                d, a, side, fam, q, den = c["d"], c["a"], c["side"], c["fam"], c["q"], c["den"]
                fid_a = fid_cache.get(a)
                if fid_a is None:
                    fid_a = {s: fam[cd] for s, cd in codes_by_sz[a].items()}
                    fid_cache[a] = fid_a
                acc = 0
                for x, cd in codes_by_sz[d].items():
                    mv = get_moment_val(c["name"], cd)
                    if not mv:
                        continue
                    rest = avail ^ x
                    s_q = 0
                    for y in SUBSETS[(rest, a)]:
                        qrow = q[fid_a[y]]
                        for z in SUBSETS[(rest ^ y, a)]:
                            s_q += qrow[fid_a[z]]
                    acc += mv * s_q
                if acc:
                    val = F(acc, kd * den * SCALE_Q)
                    if side is None:
                        base += val
                    else:
                        branches[pair][0 if side == "C" else 1] += val

    # Prefix-pruned k = 4 and k = 6 blocks (exact same sum over all ordered tuples)
    k4_acc: dict[int, int] = defaultdict(int)
    k6_acc: dict[int, int] = defaultdict(int)
    for t0v in range(HOST_ORDER):
        b0 = 1 << t0v
        for t1v in range(HOST_ORDER):
            if t1v == t0v:
                continue
            b1 = b0 | (1 << t1v)
            e01 = 1 if (rows[t1v] & b0) else 0
            for t2v in range(HOST_ORDER):
                if b1 & (1 << t2v):
                    continue
                b2 = b1 | (1 << t2v)
                r2 = rows[t2v]
                tc3 = e01 | ((1 if (r2 & b0) else 0) << 1) | ((1 if (r2 & (1 << t1v)) else 0) << 2)
                in4 = tc3 in k4_p3
                in6 = tc3 in k6_p3
                if not (in4 or in6):
                    continue
                for t3v in range(HOST_ORDER):
                    if b2 & (1 << t3v):
                        continue
                    b3 = b2 | (1 << t3v)
                    r3 = rows[t3v]
                    tc4 = (
                        tc3
                        | ((1 if (r3 & b0) else 0) << 3)
                        | ((1 if (r3 & (1 << t1v)) else 0) << 4)
                        | ((1 if (r3 & (1 << t2v)) else 0) << 5)
                    )
                    if in4 and tc4 in k4_codes:
                        b_info = blocks_by_kt[(4, tc4)][0]
                        fam, q = b_info["fam"], b_info["q"]
                        v0, v1, v2, v3 = VERTICES_BY_MASK[FULL_MASK ^ b3]
                        rv0, rv1, rv2, rv3 = rows[v0], rows[v1], rows[v2], rows[v3]
                        bit1, bit2, bit3 = 1 << t1v, 1 << t2v, 1 << t3v
                        n0 = (1 if rv0 & b0 else 0) | ((1 if rv0 & bit1 else 0) << 1) | ((1 if rv0 & bit2 else 0) << 2) | ((1 if rv0 & bit3 else 0) << 3)
                        n1 = (1 if rv1 & b0 else 0) | ((1 if rv1 & bit1 else 0) << 1) | ((1 if rv1 & bit2 else 0) << 2) | ((1 if rv1 & bit3 else 0) << 3)
                        n2 = (1 if rv2 & b0 else 0) | ((1 if rv2 & bit1 else 0) << 1) | ((1 if rv2 & bit2 else 0) << 2) | ((1 if rv2 & bit3 else 0) << 3)
                        n3 = (1 if rv3 & b0 else 0) | ((1 if rv3 & bit1 else 0) << 1) | ((1 if rv3 & bit2 else 0) << 2) | ((1 if rv3 & bit3 else 0) << 3)
                        c01 = tc4 | (n0 << 6) | (n1 << 10) | ((1 << 14) if rv1 & (1 << v0) else 0)
                        c23 = tc4 | (n2 << 6) | (n3 << 10) | ((1 << 14) if rv3 & (1 << v2) else 0)
                        c02 = tc4 | (n0 << 6) | (n2 << 10) | ((1 << 14) if rv2 & (1 << v0) else 0)
                        c13 = tc4 | (n1 << 6) | (n3 << 10) | ((1 << 14) if rv3 & (1 << v1) else 0)
                        c03 = tc4 | (n0 << 6) | (n3 << 10) | ((1 << 14) if rv3 & (1 << v0) else 0)
                        c12 = tc4 | (n1 << 6) | (n2 << 10) | ((1 << 14) if rv2 & (1 << v1) else 0)
                        k4_acc[tc4] += 2 * (q[fam[c01]][fam[c23]] + q[fam[c02]][fam[c13]] + q[fam[c03]][fam[c12]])
                    if in6 and tc4 in k6_p4:
                        bit1, bit2, bit3 = 1 << t1v, 1 << t2v, 1 << t3v
                        for t4v in range(HOST_ORDER):
                            if b3 & (1 << t4v):
                                continue
                            b4 = b3 | (1 << t4v)
                            r4 = rows[t4v]
                            tc5 = (
                                tc4
                                | ((1 if r4 & b0 else 0) << 6)
                                | ((1 if r4 & bit1 else 0) << 7)
                                | ((1 if r4 & bit2 else 0) << 8)
                                | ((1 if r4 & bit3 else 0) << 9)
                            )
                            if tc5 not in k6_p5:
                                continue
                            bit4 = 1 << t4v
                            for t5v in range(HOST_ORDER):
                                if b4 & (1 << t5v):
                                    continue
                                b5 = b4 | (1 << t5v)
                                r5 = rows[t5v]
                                tc6 = (
                                    tc5
                                    | ((1 if r5 & b0 else 0) << 10)
                                    | ((1 if r5 & bit1 else 0) << 11)
                                    | ((1 if r5 & bit2 else 0) << 12)
                                    | ((1 if r5 & bit3 else 0) << 13)
                                    | ((1 if r5 & bit4 else 0) << 14)
                                )
                                if tc6 not in k6_codes:
                                    continue
                                bit5 = 1 << t5v
                                u, v = TWO_BITS[FULL_MASK ^ b5]
                                ru, rv = rows[u], rows[v]
                                cu = tc6 | (((1 if ru & b0 else 0) | ((1 if ru & bit1 else 0) << 1) | ((1 if ru & bit2 else 0) << 2) | ((1 if ru & bit3 else 0) << 3) | ((1 if ru & bit4 else 0) << 4) | ((1 if ru & bit5 else 0) << 5)) << 15)
                                cv = tc6 | (((1 if rv & b0 else 0) | ((1 if rv & bit1 else 0) << 1) | ((1 if rv & bit2 else 0) << 2) | ((1 if rv & bit3 else 0) << 3) | ((1 if rv & bit4 else 0) << 4) | ((1 if rv & bit5 else 0) << 5)) << 15)
                                b_info = blocks_by_kt[(6, tc6)][0]
                                fam, q = b_info["fam"], b_info["q"]
                                k6_acc[tc6] += 2 * q[fam[cu]][fam[cv]]

    for tc, acc in k4_acc.items():
        if acc:
            base += F(acc, blocks_by_kt[(4, tc)][0]["den"] * SCALE_Q)
    for tc, acc in k6_acc.items():
        if acc:
            base += F(acc, blocks_by_kt[(6, tc)][0]["den"] * SCALE_Q)

    return base + sum(max(c_val, n_val) for c_val, n_val in branches.values())


def _index_prepared(prep: dict):
    blocks_by_kt: dict[tuple[int, int], list[dict]] = defaultdict(list)
    for b in prep["blocks"]:
        blocks_by_kt[(b["k"], b["tc"])].append(b)
    cons_by_kt: dict[tuple[int, int], list[dict]] = defaultdict(list)
    for c in prep["cons"]:
        cons_by_kt[(c["k"], c["tc"])].append(c)
    locs_by_kt: dict[tuple[int, int], list[dict]] = defaultdict(list)
    for c in prep["locs"]:
        locs_by_kt[(c["k"], c["tc"])].append(c)
    k4_codes = {tc for (k, tc) in blocks_by_kt if k == 4}
    k4_p3 = {tc & 7 for tc in k4_codes}
    k6_codes = {tc for (k, tc) in blocks_by_kt if k == 6}
    k6_p3 = {tc & 7 for tc in k6_codes}
    k6_p4 = {tc & 63 for tc in k6_codes}
    k6_p5 = {tc & 1023 for tc in k6_codes}
    return blocks_by_kt, cons_by_kt, locs_by_kt, k4_codes, k4_p3, k6_codes, k6_p3, k6_p4, k6_p5


def run_stage_2_hosts_and_identities(
    prep: dict,
    levels: dict[int, list[tuple[int, ...]]],
    plant: int = 0,
) -> dict:
    # Threshold comparison checks
    beta_conj = F(1, 50)
    beta_clebsch = F(6, 256)
    beta_ours = prep["beta"]
    beta_sarid = F(131, 5000)
    beta_razborov = F(27, 1024)
    require(
        beta_conj < beta_clebsch < beta_ours < beta_sarid < beta_razborov,
        "Threshold ordering violation",
    )

    if plant == 3:
        # NC3: drop k=2 non-edge block (block 1) and verify host 1 becomes strictly positive!
        altered = dict(prep)
        altered["blocks"] = [b for b in prep["blocks"] if b["index"] != 1]
        bkt, ckt, lkt, k4c, k4p3, k6c, k6p3, k6p4, k6p5 = _index_prepared(altered)
        get_mv = make_moment_evaluator(prep["kappa"].numerator, prep["kappa"].denominator)
        host1_tot = evaluate_single_host(levels[HOST_ORDER][1], bkt, ckt, lkt, k4c, k4p3, k6c, k6p3, k6p4, k6p5, get_mv, prep["kappa"].denominator)
        require(host1_tot < 0, f"NC3 dropped block-1 produced strictly positive host 1 total: {host1_tot}")

    if plant == 4:
        # NC4: lower kappa to 252/5000 (beta = 252/10000 < 253/10000) and evaluate worst host 61 -> positive!
        bkt, ckt, lkt, k4c, k4p3, k6c, k6p3, k6p4, k6p5 = _index_prepared(prep)
        bad_kappa = F(252, 5000)
        get_mv = make_moment_evaluator(bad_kappa.numerator, bad_kappa.denominator)
        host61_tot = evaluate_single_host(levels[HOST_ORDER][EXPECTED_MAX_HOST_INDEX], bkt, ckt, lkt, k4c, k4p3, k6c, k6p3, k6p4, k6p5, get_mv, bad_kappa.denominator)
        require(host61_tot < 0, f"NC4 lowered threshold beta=252/10000 produced positive host 61 total: {host61_tot}")

    bkt, ckt, lkt, k4c, k4p3, k6c, k6p3, k6p4, k6p5 = _index_prepared(prep)
    kn, kd = prep["kappa"].numerator, prep["kappa"].denominator
    get_mv = make_moment_evaluator(kn, kd)

    totals: list[F] = []
    for rows in levels[HOST_ORDER]:
        tot = evaluate_single_host(rows, bkt, ckt, lkt, k4c, k4p3, k6c, k6p3, k6p4, k6p5, get_mv, kd)
        totals.append(tot)

    require(len(totals) == 410, f"Expected 410 host totals, got {len(totals)}")
    nonneg = [idx for idx, val in enumerate(totals) if val >= 0]
    require(not nonneg, f"Nonnegative host totals found at indices: {nonneg[:10]}")

    max_val = max(totals)
    max_idx = totals.index(max_val)
    expected_max = F(EXPECTED_MAX_TOTAL_NUM, EXPECTED_MAX_TOTAL_DEN)
    require(max_val == expected_max, f"Maximum host total mismatch: got {max_val}, expected {expected_max}")
    require(max_idx == EXPECTED_MAX_HOST_INDEX, f"Maximum host index mismatch: got {max_idx}, expected {EXPECTED_MAX_HOST_INDEX}")

    # Exact 819-case weighted-half polynomial identity corroboration (including s = 1/2 boundary)
    id_checks, boundary_checks = verify_half_identities()

    # Exact C5 pipage rounding check (downward vs upward)
    verify_c5_pipage_rounding(plant=plant)

    return {
        "hosts_checked": len(totals),
        "nonnegative_hosts": len(nonneg),
        "max_total": max_val,
        "max_host_index": max_idx,
        "identity_checks": id_checks,
        "boundary_checks": boundary_checks,
    }


def verify_half_identities() -> tuple[int, int]:
    """Exact with-replacement checks of all 13 half polynomials on weighted cycles (819 cases, 216 at s = 1/2)."""
    def cycle(n: int) -> tuple[int, ...]:
        return tuple((1 << ((v - 1) % n)) | (1 << ((v + 1) % n)) for v in range(n))

    checked = 0
    boundary = 0
    models = [
        ("C5-uniform", [1] * 5),
        ("C7-uniform", [1] * 7),
        ("C8-uniform-boundary", [1] * 8),
        ("C7-weighted", [2, 3, 2, 3, 2, 3, 2]),
    ]
    for label, weights in models:
        n = len(weights)
        total = sum(weights)
        rows = cycle(n)
        p = [F(w, total) for w in weights]

        def integral(f: list[F]) -> F:
            return sum(
                (p[i] * p[j] * f[i] * f[j] for i in range(n) for j in range(n) if rows[i] & (1 << j)),
                F(0),
            )

        def measure(f: list[F]) -> F:
            return sum((p[i] * f[i] for i in range(n)), F(0))

        for name, (k, d, side, num_p, den_p) in HALF_SPECS.items():
            roots_list = [(u,) for u in range(n)] if k == 1 else list(product(range(n), repeat=2))
            for th in roots_list:
                if k == 2:
                    is_edge = bool(rows[th[0]] & (1 << th[1]))
                    if is_edge != name.startswith("E_"):
                        continue
                vals = compute_features(rows, th)
                u = [F(z["u"]) for z in vals]
                w = [F(z["w"]) for z in vals]
                a = [F(z["a"]) for z in vals]
                b = [F(z["b"]) for z in vals]
                c = [F(z["c"]) for z in vals]
                s = [F(z["s"]) for z in vals]
                outside = [1 - z for z in s]
                du, dw, av, bv, cv, sv = map(measure, (u, w, a, b, c, s))
                if side == "C" and sv < F(1, 2):
                    continue
                if side == "N" and sv > F(1, 2):
                    continue
                nn = 0
                dd = 0
                for roles in product(range(n), repeat=d):
                    wt = prod(weights[x] for x in roles)
                    nn += wt * eval_poly(num_p, rows, vals, roles)
                    dd += wt * eval_poly(den_p, rows, vals, roles)
                actual_n = F(nn, 4 * (total**d))
                actual_d = F(dd, 4 * (total**d))
                half: list[F] | None = None
                if name == "V_deg":
                    exp_n, exp_d = F(1, 2) - du, F(0)
                elif name in ("C_reg", "N_reg"):
                    exp_n = (sv - F(1, 2)) * (1 if name == "C_reg" else -1)
                    exp_d = F(0)
                elif name in ("C_sq", "N_sq"):
                    exp_n, exp_d = F(1), F(0)
                else:
                    if name == "V_pad":
                        extra = [1 - z for z in u]
                        mass = 1 - du
                        half = [u[i] + (F(1, 2) - du) * extra[i] / mass for i in range(n)]
                        exp_d = mass * mass
                    elif name.startswith("E_"):
                        own, deg = (u, du) if name == "E_mu1" else (w, dw)
                        mass = measure(outside)
                        half = [own[i] + (F(1, 2) - deg) * outside[i] / mass for i in range(n)]
                        exp_d = mass * mass
                    elif name == "C_shr_u":
                        half = [u[i] + (F(1, 2) - du) * b[i] / bv for i in range(n)]
                        exp_d = bv
                    elif name == "C_shr_w":
                        half = [w[i] + (F(1, 2) - dw) * a[i] / av for i in range(n)]
                        exp_d = av
                    elif name == "C_shr_sym":
                        half = [c[i] + (F(1, 2) - cv) * (a[i] + b[i]) / (av + bv) for i in range(n)]
                        exp_d = (av + bv) ** 2
                    elif name == "C_hom":
                        half = [z / (2 * sv) for z in s]
                        exp_d = 4 * sv * sv
                    elif name == "N_pad":
                        half = [s[i] + (F(1, 2) - sv) * outside[i] / (1 - sv) for i in range(n)]
                        exp_d = (1 - sv) ** 2
                    else:
                        raise VerificationError(f"Unhandled half polynomial: {name}")
                    require(measure(half) == F(1, 2), f"Half mass != 1/2 on {label} {name}")
                    require(all(0 <= x <= 1 for x in half), f"Half weight outside [0,1] on {label} {name}")
                    exp_n = exp_d * integral(half)
                require(actual_n == exp_n and actual_d == exp_d, f"Half identity mismatch on {label} {name} {th}")
                checked += 1
                if sv == F(1, 2) and name.startswith(("C_", "N_")):
                    boundary += 1
    require(checked == 819 and boundary == 216, f"Unexpected half identity counts: checked={checked}, boundary={boundary}")
    return checked, boundary


def verify_c5_pipage_rounding(plant: int = 0) -> None:
    c5 = (
        (1 << 1) | (1 << 4),
        (1 << 0) | (1 << 2),
        (1 << 1) | (1 << 3),
        (1 << 2) | (1 << 4),
        (1 << 3) | (1 << 0),
    )

    def count_edges(chosen: list[int]) -> int:
        return sum(1 for i, j in combinations(sorted(chosen), 2) if c5[i] & (1 << j))

    def obj(x: list[F]) -> F:
        return sum((x[i] * x[j] for i, j in combinations(range(5), 2) if c5[i] & (1 << j)), F(0))

    x = [F(1), F(0), F(1), F(0), F(1, 2)]
    bound = F(253, 10000) * 25  # 253/400
    require(sum(x) == F(5, 2) and obj(x) == F(1, 2) and obj(x) <= bound, "C5 fractional baseline failed")

    direction = "up" if plant == 6 else "down"
    rounded = [i for i, v in enumerate(x) if (v == 1) or (0 < v < 1 and direction == "up")]
    require(len(rounded) == 2, f"Wrong rounded cardinality on C5: got {len(rounded)} (expected floor(5/2)=2)")
    require(count_edges(rounded) <= bound, f"Rounded edge count {count_edges(rounded)} exceeds bound {bound}")

    floor_min = min(count_edges(list(s)) for s in combinations(range(5), 2))
    ceil_min = min(count_edges(list(s)) for s in combinations(range(5), 3))
    require(floor_min == 0 and ceil_min == 1 and ceil_min > bound, "C5 exhaustive rounding witness mismatch")


# ---------------------------------------------------------------------------
# Stage 3: Manuscript, README & Bridge Axiom Parity
# ---------------------------------------------------------------------------

def check_lean_header_axiom_parity(
    lean_src: str,
    expected_empty_count: int,
    expected_pq_count: int,
) -> None:
    """Enforce that lean/Erdos128Certified.lean's header comment agrees with the actual axiom breakdown."""
    m = re.search(r"/-(.*?)-/", lean_src, re.S)
    require(m is not None, "lean/Erdos128Certified.lean missing leading /- ... -/ header comment")
    header = m.group(1)
    require(
        bool(re.search(r"(?:zero|0)\s+`?Classical\.choice`?", header, re.I)),
        "lean/Erdos128Certified.lean header missing explicit zero Classical.choice statement",
    )
    if expected_pq_count > 0:
        require(
            not re.search(r"(?:zero|0)\s+`?Quot\.sound`?", header, re.I),
            "lean/Erdos128Certified.lean header falsely claims zero Quot.sound while "
            f"{expected_pq_count} target theorem(s) depend on [propext, Quot.sound]",
        )
        require(
            f"{expected_empty_count} targets axiom-free" in header
            and f"{expected_pq_count} targets `[propext, Quot.sound]`" in header,
            "lean/Erdos128Certified.lean header missing exact axiom breakdown "
            f"({expected_empty_count} axiom-free, {expected_pq_count} [propext, Quot.sound])",
        )


def run_stage_3_parity(prep: dict, s2: dict, plant: int = 0) -> dict[str, str]:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    lean_src = (LEAN_DIR / "Erdos128Certified.lean").read_text(encoding="utf-8")

    if plant == 8:
        # NC8: simulate prose verdict/constant drift in MANUSCRIPT.md
        ms = ms.replace("253/10000", "252/10000", 1)
    elif plant == 9:
        # NC9: inject false "zero Quot.sound" claim into Lean file header comment
        lean_src = lean_src.replace(
            "zero `Classical.choice`; 2 targets axiom-free (`[]`), 10 targets `[propext, Quot.sound]`",
            "zero `Classical.choice`, zero `Quot.sound`",
            1,
        )
    elif plant == 10:
        # NC10: mutate Clebsch gap 149/80000 -> 148/80000 in the threshold_chain_and_gaps row
        lines_out = []
        mutated = False
        for ln in ms.splitlines():
            if not mutated and ln.strip().startswith("| `threshold_chain_and_gaps` |"):
                ln2, nsub = re.subn(r"\$149/80000\$", "$148/80000$", ln, count=1)
                require(nsub == 1, "NC10 setup failed to find $149/80000$ in threshold_chain_and_gaps row")
                lines_out.append(ln2)
                mutated = True
            else:
                lines_out.append(ln)
        require(mutated, "NC10 setup failed to locate threshold_chain_and_gaps row")
        ms = "\n".join(lines_out) + ("\n" if ms.endswith("\n") else "")

    # Exact rational threshold gap parity gate anchored on threshold_chain_and_gaps row
    b_raz = F(27, 1024)
    b_sar = F(131, 5000)
    b_claim = F(253, 10000)
    b_conj = F(1, 50)
    b_clebsch = F(6, 256)
    expected_gaps = [
        ("Razborov gap", b_raz - b_claim, F(683, 640000)),
        ("Sarid gap", b_sar - b_claim, F(9, 10000)),
        ("Conjecture gap", b_claim - b_conj, F(53, 10000)),
        ("Clebsch gap", b_claim - b_clebsch, F(149, 80000)),
    ]
    gap_rows = [
        ln for ln in ms.splitlines()
        if ln.strip().startswith("| `threshold_chain_and_gaps` |")
    ]
    require(
        len(gap_rows) == 1,
        f"MANUSCRIPT.md must contain exactly 1 threshold_chain_and_gaps row, found {len(gap_rows)}",
    )
    row_cells = [c.strip() for c in gap_rows[0].strip().strip("|").split("|")]
    require(len(row_cells) >= 3, f"Malformed threshold_chain_and_gaps row: {gap_rows[0]!r}")
    gap_clause = re.search(r"exact\s+gap\s+numerators\s*\(([^)]+)\)", row_cells[2], re.I)
    require(
        gap_clause is not None,
        f"threshold_chain_and_gaps row missing 'exact gap numerators (...)' clause: {row_cells[2]!r}",
    )
    gap_tokens = re.findall(r"\$(\d+/\d+)\$", gap_clause.group(1))
    require(
        len(gap_tokens) == 4,
        f"Expected 4 exact $a/b$ gap fractions in threshold_chain_and_gaps row, got {gap_tokens!r}",
    )
    for (gname, gcomp, gpinned), tok in zip(expected_gaps, gap_tokens):
        require(gcomp == gpinned, f"Internal exact Fraction gap mismatch for {gname}: {gcomp} != {gpinned}")
        parsed = F(tok)
        exact_str = f"{gcomp.numerator}/{gcomp.denominator}"
        require(
            parsed == gcomp and tok == exact_str,
            f"MANUSCRIPT.md threshold_chain_and_gaps {gname} mismatch: got {tok!r} ({parsed}), expected {exact_str!r}",
        )
    require("119/64000" not in ms, "MANUSCRIPT.md still contains stale Clebsch gap 119/64000")

    for label, txt in (("MANUSCRIPT.md", ms), ("README.md", rd)):
        for tok in (
            "253/10000",
            "253/5000",
            "410",
            "61",
            "1,885",
            "3,421",
            "27/1024",
            "131/5000",
            "1/50",
            "6/256",
            EXPECTED_CERT_SHA256,
            str(EXPECTED_MAX_TOTAL_NUM),
            str(EXPECTED_MAX_TOTAL_DEN),
            "PROVED",
            "COMPUTED",
            "CITED",
            "OPEN",
        ):
            require(tok in txt, f"{label} missing required constant/tag {tok!r}")
        require(
            bool(re.search(r"root\s+cryptographic(?:\s+integrity)?\s+anchor", txt, re.I)),
            f"{label} missing root cryptographic integrity anchor statement",
        )

    # Enforce H1 title parity and guard against claimed-bound drift in H1 / Abstract
    ms_h1 = next((ln for ln in ms.splitlines() if ln.startswith("# ")), "")
    rd_h1 = next((ln for ln in rd.splitlines() if ln.startswith("# ")), "")
    require(bool(ms_h1) and ms_h1 == rd_h1, f"H1 title mismatch between MANUSCRIPT.md and README.md: {ms_h1!r} vs {rd_h1!r}")
    require("253/10000" in ms_h1 and "252/10000" not in ms_h1, f"MANUSCRIPT.md H1 bound drift detected: {ms_h1!r}")

    # Parse Formal-to-Informal Bridge table axioms for all 12 Lean targets
    bridge_axioms: dict[str, str] = {}
    for line in ms.splitlines():
        if not line.strip().startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 4:
            continue
        for tname in LEAN_TARGETS:
            short = tname.split(".", 1)[1]
            if f"`{short}`" in cells[0] or f"`{tname}`" in cells[0]:
                ax_cell = None
                for c in cells[1:]:
                    m = re.search(r"\[([^\]]*)\]", c)
                    if m is not None:
                        ax_cell = m.group(1).strip()
                        break
                require(ax_cell is not None, f"Bridge row for {tname} missing [...] axiom declaration")
                bridge_axioms[tname] = ax_cell

    require(
        set(bridge_axioms) == set(LEAN_TARGETS),
        f"MANUSCRIPT.md Bridge table parsed {len(bridge_axioms)}/{len(LEAN_TARGETS)} targets: "
        f"missing={sorted(set(LEAN_TARGETS) - set(bridge_axioms))}",
    )

    bridge_empty = sum(1 for v in bridge_axioms.values() if v == "")
    bridge_pq = sum(1 for v in bridge_axioms.values() if v == "propext, Quot.sound")
    require(
        bridge_empty == 2 and bridge_pq == 10,
        f"MANUSCRIPT.md Bridge axiom breakdown mismatch: empty={bridge_empty}, propext+Quot.sound={bridge_pq}",
    )
    check_lean_header_axiom_parity(lean_src, bridge_empty, bridge_pq)
    return bridge_axioms


# ---------------------------------------------------------------------------
# Stage 4: Planted Python Negative Controls (Isolated `python -O -I`)
# ---------------------------------------------------------------------------

def run_stage_4_planted_python() -> int:
    total_controls = 10
    for pid in range(1, total_controls + 1):
        proc = subprocess.run(
            [sys.executable, "-O", "-I", str(Path(__file__).resolve()), "--plant", str(pid), "--skip-lean"],
            cwd=str(BUNDLE_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
            timeout=120,
        )
        require(
            proc.returncode == 1,
            f"Planted Python control NC{pid} did not fail with exit 1 (got rc={proc.returncode}): "
            f"{(proc.stdout + proc.stderr).strip()[:200]}",
        )
    return total_controls


# ---------------------------------------------------------------------------
# Stage 5: Standalone Zero-Mathlib Lean 4.34.1 Kernel Replay (B3+ & B4+)
# ---------------------------------------------------------------------------

def build_lean_env(lean_bin: str, tmp_dir: Path) -> dict[str, str]:
    env = os.environ.copy()
    lean_dir = str(Path(lean_bin).resolve().parent)
    existing_path = env.get("PATH", "")
    env["PATH"] = f"{lean_dir}{os.pathsep}{existing_path}" if existing_path else lean_dir
    env["LEAN_PATH"] = str(tmp_dir)
    pref = subprocess.run(
        [lean_bin, "--print-prefix"],
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
        timeout=30,
    )
    if pref.returncode == 0 and pref.stdout.strip():
        env["LEAN_SYSROOT"] = pref.stdout.strip()
    return env


def _verify_lean_binary(cand: Path, source_label: str) -> tuple[str, str]:
    require(cand.is_file(), f"{source_label} Lean binary does not exist: {cand}")
    cstr = str(cand.resolve())
    env = os.environ.copy()
    cdir = str(Path(cstr).parent)
    env["PATH"] = f"{cdir}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else cdir
    try:
        proc = subprocess.run(
            [cstr, "--version"],
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
            timeout=30,
        )
    except OSError as exc:
        raise VerificationError(f"{source_label} Lean binary failed to execute ({cstr}): {exc}") from exc
    out = (proc.stdout + proc.stderr).strip()
    ver = out.splitlines()[0] if out else ""
    require(
        proc.returncode == 0 and EXPECTED_LEAN_VERSION in ver,
        f"{source_label} Lean binary at {cstr} failed version check "
        f"(expected {EXPECTED_LEAN_VERSION}, rc={proc.returncode}, output={ver!r})",
    )
    return cstr, ver


def locate_lean_4341(explicit: str | None) -> tuple[str, str]:
    if explicit is not None:
        require(bool(explicit.strip()), "Explicit --lean path must not be empty")
        return _verify_lean_binary(Path(explicit), "Explicit --lean")

    env_bin = os.environ.get("LEAN_BIN")
    if env_bin is not None:
        require(bool(env_bin.strip()), "Environment LEAN_BIN is set but empty")
        return _verify_lean_binary(Path(env_bin), "Environment LEAN_BIN")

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
        if not cand.is_file():
            continue
        cstr = str(cand.resolve())
        if cstr in seen:
            continue
        seen.add(cstr)
        try:
            return _verify_lean_binary(Path(cstr), "Discovered")
        except VerificationError:
            continue
    raise VerificationError(f"Pinned Lean {EXPECTED_LEAN_VERSION} executable not found (pass --lean or set LEAN_BIN)")


def verify_lean_4341(explicit_lean: str | None, bridge_axioms: dict[str, str]) -> None:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_sha = sha256_file(Path(lean_bin))
    print(f"  [Stage 5 Lean] LEAN_VERSION_OK ({ver_str} | sha256={lean_sha[:16]}...)")

    with tempfile.TemporaryDirectory(prefix="gcy_erdos128_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in ("Erdos128Certified.lean", "Erdos128Certified_planted_fail.lean", "CheckReplay.lean"):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = build_lean_env(lean_bin, tmp)

        comp = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "Erdos128Certified.olean"),
                str(tmp / "Erdos128Certified.lean"),
            ],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(comp.returncode == 0, f"Lean compile failed (rc={comp.returncode}): {comp.stdout}\n{comp.stderr}")
        require(
            (comp.stdout + comp.stderr).strip() == "",
            f"Lean compile emitted unexpected warnings/output: {comp.stdout}\n{comp.stderr}",
        )
        print("  [Stage 5 Lean] LEAN_COMPILE_OK (0 errors, 0 warnings)")

        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "--emit-canonical", "Erdos128Certified", *LEAN_TARGETS],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, f"Unexpected Classical.choice in replay output: {rep.stdout}")

        decl_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
        require(len(decl_lines) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}")

        empty_cnt = 0
        pq_cnt = 0
        seen_decls: set[str] = set()
        for dl in decl_lines:
            m = re.fullmatch(r"DECL_OK (\S+) axioms=\[(.*?)\] type_sha256=([0-9a-f]{64})", dl)
            require(m is not None, f"Malformed DECL_OK line: {dl}")
            decl_name, ax_str, type_hash = m.group(1), m.group(2), m.group(3)
            require(decl_name in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected target declaration: {decl_name}")
            require(
                type_hash == PINNED_LEAN_TARGET_TYPE_SHA256[decl_name],
                f"Pinned type hash mismatch on {decl_name}: got {type_hash}, expected {PINNED_LEAN_TARGET_TYPE_SHA256[decl_name]}",
            )
            expected_ax = "" if decl_name in LEAN_TARGETS_EMPTY_AXIOMS else "propext, Quot.sound"
            require(
                ax_str == expected_ax,
                f"Exact axiom set mismatch on {decl_name}: live DECL_OK has [{ax_str}], expected [{expected_ax}]",
            )
            require(
                decl_name in bridge_axioms and ax_str == bridge_axioms[decl_name],
                f"Live DECL_OK axioms [{ax_str}] != MANUSCRIPT.md Bridge axioms "
                f"[{bridge_axioms.get(decl_name, '<missing>')}] on {decl_name}",
            )
            seen_decls.add(decl_name)
            if ax_str == "":
                empty_cnt += 1
            else:
                pq_cnt += 1

        require(seen_decls == set(LEAN_TARGETS), f"Target set mismatch: {sorted(seen_decls)}")
        require(empty_cnt == 2 and pq_cnt == 10, f"Unexpected axiom breakdown: empty={empty_cnt}, propext+Quot.sound={pq_cnt}")
        check_lean_header_axiom_parity((LEAN_DIR / "Erdos128Certified.lean").read_text(encoding="utf-8"), empty_cnt, pq_cnt)

        # Independent Python SHA-256 verification of emitted CANONICAL_TARGET and CANONICAL_HELPER expressions
        seen_canon_targets: set[str] = set()
        seen_canon_helpers: set[str] = set()
        for raw_ln in rep.stdout.splitlines():
            ln = raw_ln.strip()
            if ln.startswith("CANONICAL_TARGET "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected canonical target: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                require(
                    py_h == PINNED_LEAN_TARGET_TYPE_SHA256[nm],
                    f"Python canonical target SHA-256 mismatch on {nm}: got {py_h}",
                )
                seen_canon_targets.add(nm)
            elif ln.startswith("CANONICAL_HELPER "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_HELPER_DEF_SHA256, f"Unexpected canonical helper: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                require(
                    py_h == PINNED_LEAN_HELPER_DEF_SHA256[nm],
                    f"Python canonical helper SHA-256 mismatch on {nm}: got {py_h}",
                )
                seen_canon_helpers.add(nm)

        require(
            seen_canon_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256),
            f"Missing canonical targets: {sorted(set(PINNED_LEAN_TARGET_TYPE_SHA256) - seen_canon_targets)}",
        )
        require(
            seen_canon_helpers == set(PINNED_LEAN_HELPER_DEF_SHA256),
            f"Missing canonical helpers: {sorted(set(PINNED_LEAN_HELPER_DEF_SHA256) - seen_canon_helpers)}",
        )

        replay_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")]
        require(len(replay_lines) == 1, f"Missing KERNEL_REPLAY_OK in replay output: {rep.stdout}")
        rl = replay_lines[0]
        require(
            f"constants={EXPECTED_LEAN_CONSTANTS}" in rl
            and "targets=12" in rl
            and "pinnedTypes=12" in rl
            and "pinnedHelpers=41" in rl
            and "classicalChoice=0" in rl
            and "trustLevel=0" in rl,
            f"Unexpected replay summary: {rl}",
        )
        print(
            f"  [Stage 5 Lean] {rl} (2 axioms=[], 10 axioms=[propext, Quot.sound], "
            f"bridge axiom cross-check 12/12 OK, Python SHA-256 cross-check 12+41/53 OK)"
        )

        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "Erdos128Certified_planted_fail.lean")],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(plant_proc.returncode != 0, "Planted Lean controls unexpectedly compiled with exit 0")
        p_out = plant_proc.stdout + "\n" + plant_proc.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(refuted == 6, f"Expected 6/6 standalone planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        print(f"  [Stage 5 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (6/6 standalone controls refuted, exit={plant_proc.returncode})")


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert pure-Python stdlib + Lean 4.34.1 offline verifier for gcy-erdos128-0253-v1."
    )
    ap.add_argument("--exact-stdlib", action="store_true", help="Explicitly confirm pure-Python stdlib exact mode (always active)")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation and kernel replay stage")
    ap.add_argument("--skip-planted", action="store_true", help="Skip spawning isolated planted Python negative controls")
    ap.add_argument("--bareiss-all-61", action="store_true", help="Also run Bareiss strict-PD elimination on block-4 (110x110) and block-3 (177x177)")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fails closed if invalid)")
    ap.add_argument("--plant", type=int, default=0, help="Run isolated planted Python negative control 1..10")
    args = ap.parse_args()

    t0 = time.perf_counter()
    try:
        if args.plant != 0:
            p = args.plant
            if p == 7:
                check_manifest_and_sha256(plant=7)
            elif p in (1, 2, 5):
                levels = build_triangle_free_census(HOST_ORDER)
                cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
                run_stage_1_prepare(cert, levels, bareiss_all_61=False, plant=p, run_bareiss=False)
            elif p in (3, 4):
                levels = build_triangle_free_census(HOST_ORDER)
                cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
                prep = run_stage_1_prepare(cert, levels, bareiss_all_61=False, plant=0, run_bareiss=False)
                run_stage_2_hosts_and_identities(prep, levels, plant=p)
            elif p == 6:
                verify_c5_pipage_rounding(plant=6)
            elif p in (8, 9, 10):
                run_stage_3_parity({}, {}, plant=p)
            else:
                raise VerificationError(f"Unknown planted control id: {p}")
            sys.stderr.write(f"ERROR: Planted control NC{p} unexpectedly succeeded\n")
            return 2

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-erdos128-0253-v1 ({mode}, exact-stdlib=True)")

        ts = time.perf_counter()
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256(plant=0)
        dt0 = time.perf_counter() - ts
        print(
            f"  [Stage 0 Integrity] PASS ({dt0:.2f}s): AST_ASSERTS=0 | exact {len(EXPECTED_FILES)} files & "
            f"{len(EXPECTED_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed} sealed) | cert_sha256={EXPECTED_CERT_SHA256[:16]}..."
        )

        ts = time.perf_counter()
        levels = build_triangle_free_census(HOST_ORDER)
        cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
        prep = run_stage_1_prepare(cert, levels, bareiss_all_61=args.bareiss_all_61, plant=0)
        dt1 = time.perf_counter() - ts
        print(
            f"  [Stage 1 Census, Flags & PSD] PASS ({dt1:.2f}s): census={EXPECTED_CENSUS_COUNTS} | "
            f"57/57 flag families ({prep['labelled_total']:,} labelled) | "
            f"61/61 PSD exact SOS ({prep['total_squares']:,} d>0 squares, {prep['total_multipliers']:,} lam>=0) | "
            f"live Bareiss {prep['bareiss_mats']}/61 ({prep['bareiss_pos']:,} pos pivots, {prep['bareiss_divs']:,} exact divs)"
        )

        ts = time.perf_counter()
        s2 = run_stage_2_hosts_and_identities(prep, levels, plant=0)
        dt2 = time.perf_counter() - ts
        print(
            f"  [Stage 2 410-Host Replay & Identities] PASS ({dt2:.2f}s): 410/410 hosts strictly < 0 | "
            f"max host #{s2['max_host_index']} = {s2['max_total']} (~{float(s2['max_total']):.6e}) | "
            f"{s2['identity_checks']}/819 half identities ({s2['boundary_checks']} at s=1/2) | C5 rounding OK"
        )

        ts = time.perf_counter()
        bridge_axioms = run_stage_3_parity(prep, s2, plant=0)
        dt3 = time.perf_counter() - ts
        print(
            f"  [Stage 3 Parity] PASS ({dt3:.2f}s): Computed <-> Lean header & axioms <-> MANUSCRIPT.md <-> README.md exact parity "
            f"({len(bridge_axioms)}/12 bridge axioms parsed)"
        )

        n_planted = 0
        dt4 = 0.0
        if not args.skip_planted:
            ts = time.perf_counter()
            n_planted = run_stage_4_planted_python()
            dt4 = time.perf_counter() - ts
            print(
                f"  [Stage 4 Planted Python] PASS ({dt4:.2f}s): {n_planted}/{n_planted} isolated "
                f"`python -O -I` planted controls rejected (exit=1)"
            )

        if args.skip_lean:
            print(
                f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; exact_stdlib=1 planted={n_planted} "
                f"elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
            )
            return 0

        ts = time.perf_counter()
        verify_lean_4341(args.lean, bridge_axioms)
        dt5 = time.perf_counter() - ts
        print(
            f"ALL_BUNDLE_CHECKS_PASSED (exact_stdlib=1 planted_python={n_planted} planted_lean=6 "
            f"lean_sec={dt5:.2f}s elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
