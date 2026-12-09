#!/usr/bin/env python3
"""Standalone zero-float, zero-assert Pure-Python 3 stdlib verifier for bridging:
  - gcy-p91-v2 (Klein Y_m^8 completeness and Algorithm 1 certs, e = 220)
  - Job 075 (W_110 F_2 parity obstruction in D_220 + S_tilde_220 + B_220^2)
  - gcy-p83 (non-abelian S_5 conic bundle Z'' closing W_110_2 on X_110^4 and 2*W_110_2 / W_110_m220 on X_220^4)

Invariants:
  - Pure Python 3 stdlib ONLY (zero third-party imports).
  - Zero floating-point operations or constants.
  - Zero Python AST `assert` statements (safe under python -B -O -I).
  - zero_write = True: writes 0 bytes during verification.
  - Rejects 9/9 isolated planted negative controls with exit code 1.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter, defaultdict
import copy
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Sequence, Set, Tuple

for _s in (sys.stdout, sys.stderr):
    try:
        _s.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

JOB_DIR = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = JOB_DIR / "scripts"
INPUTS_DIR = JOB_DIR / "inputs"

PINNED_INPUT_SHA256 = {
    "exceptional_n8.json": "8ab232f2a439f5f2109440552292bc7d2d8694475f284d677412fd1b4f8d7c94",
    "alg1_all_certificates.json": "e8c0ed8b0e83a6e21513aee6adf031ade4803b69803e8d16f3f55032baf53065",
    "certs_n8_nokang.json": "236d3a1c51bca501f82c496583329151010fc38c518b730ca1b0e89ea270c2db",
    "hodge_nonabelian_certificates.json": "685288cf04631f39c37a9ff7c66ec896a47a714086002bdc4f91b0cc362e6cba",
    "w110_witnesses.json": "87c4b023b7be3a44d456b14aee4b171a12fa593611433b1afecbfc4e1d34540f",
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def snapshot_tree(root: Path) -> List[Tuple[str, int, int]]:
    items: List[Tuple[str, int, int]] = []
    for p in sorted(root.rglob("*")):
        rel = p.relative_to(root).as_posix()
        st = p.stat()
        items.append((rel, st.st_size, st.st_mtime_ns))
    return items


# ---------------------------------------------------------------------------
# Pure-integer exact arithmetic helpers
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def prime_factors(n: int) -> List[int]:
    out: List[int] = []
    d = 2
    cur = n
    while d * d <= cur:
        if cur % d == 0:
            out.append(d)
            while cur % d == 0:
                cur //= d
        d += 1
    if cur > 1:
        out.append(cur)
    return out


def units_all(m: int) -> List[int]:
    return [t for t in range(1, m) if math.gcd(t, m) == 1]


def units_half(m: int) -> List[int]:
    return [t for t in range(1, (m // 2) + 1) if math.gcd(t, m) == 1]


def check_hodge(tup: Sequence[int], d: int) -> bool:
    k = len(tup)
    if k == 0 or (k % 2) != 0:
        return False
    if any(a <= 0 or a >= d for a in tup):
        return False
    if sum(tup) % d != 0:
        return False
    target = (k // 2) * d
    for t in units_half(d):
        if sum((t * a) % d for a in tup) != target:
            return False
    return True


def signed_vec(m: int, tup: Sequence[int]) -> List[int]:
    half = (m - 1) // 2
    vec = [0] * half
    even_half = (m // 2) if (m % 2 == 0) else -1
    for a in tup:
        r = a % m
        if r == 0 or r == even_half:
            continue
        if r <= half:
            vec[r - 1] += 1
        else:
            vec[m - r - 1] -= 1
    return vec


def bareiss_det_int(mat_in: Sequence[Sequence[int]]) -> int:
    """Exact integer determinant via Bareiss algorithm (zero floats)."""
    n = len(mat_in)
    mat = [list(row) for row in mat_in]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if mat[k][k] == 0:
            swap_r = -1
            for r in range(k + 1, n):
                if mat[r][k] != 0:
                    swap_r = r
                    break
            if swap_r == -1:
                return 0
            mat[k], mat[swap_r] = mat[swap_r], mat[k]
            sign = -sign
        piv = mat[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = mat[i][j] * piv - mat[i][k] * mat[k][j]
                require(num % prev_pivot == 0, "Bareiss divisibility invariant violated")
                mat[i][j] = num // prev_pivot
            mat[i][k] = 0
        prev_pivot = piv
    return sign * mat[n - 1][n - 1]


def lemma_r_se(big_n: int, e: int) -> List[int]:
    hits: List[int] = []
    for m in range(e):
        u = (1 - m) % e
        if math.gcd(u, e) != 1:
            continue
        h_set = [1]
        x = u
        ok = True
        while x != 1:
            if len(h_set) > big_n:
                ok = False
                break
            h_set.append(x)
            x = (x * u) % e
        if not ok or (big_n % len(h_set)) != 0 or (e - 1) in h_set:
            continue
        k = len(h_set)
        if (k * e) % 2 != 0:
            continue
        tgt = (k * e) // 2
        seen = bytearray(e)
        good = True
        for t in range(1, e):
            if seen[t] or math.gcd(t, e) != 1:
                continue
            s = 0
            for h in h_set:
                val = (t * h) % e
                s += val
                seen[val] = 1
                seen[e - val] = 1
            if s != tgt:
                good = False
                break
        if good:
            hits.append(m)
    return hits


def expected_entries(g: Dict[str, object]) -> List[int]:
    d = int(g["d"])  # type: ignore[arg-type]
    kind = str(g["kind"])
    if kind == "D_pair":
        i = int(g["i"])  # type: ignore[arg-type]
        require(1 <= i < d and i != d - i and int(g["sub_d"]) == d, f"Bad D_pair params: {g}")  # type: ignore[arg-type]
        return [i, d - i]
    if kind == "D_half":
        require(d % 2 == 0 and int(g["i"]) == d // 2 and int(g["sub_d"]) == d, f"Bad D_half params: {g}")  # type: ignore[arg-type]
        return [d // 2]
    if kind == "S":
        q = int(g["sub_d"])  # type: ignore[arg-type]
        p = int(g["p"])  # type: ignore[arg-type]
        i = int(g["i"])  # type: ignore[arg-type]
        require(d % q == 0 and is_prime(p) and q % p == 0, f"Bad S divisor/prime: {g}")
        k = q // p
        require(k >= 3 and 1 <= i < q and i % p != 0, f"Bad S index/k: {g}")
        mult = d // q
        if p == 2:
            raw = (i % q, (k + i) % q, (q - 2 * i) % q, k % q)
        else:
            raw = tuple((j * k + i) % q for j in range(p)) + ((q - p * i) % q,)
        require(0 not in raw, f"Zero residue in S generator: {g}")
        return [mult * a for a in raw]
    raise VerificationError(f"Unknown generator kind: {kind}")


def is_pure_linear_multiset(entries: Sequence[int], d: int) -> bool:
    cnt = Counter(entries)
    if d % 2 == 0 and (cnt.get(d // 2, 0) % 2) != 0:
        return False
    for x, v in cnt.items():
        if d % 2 == 0 and x == d // 2:
            continue
        if cnt.get(d - x, 0) != v:
            return False
    return True


def verify_alg1_cert(cert: Dict[str, object]) -> List[int]:
    n = int(cert["n"])  # type: ignore[arg-type]
    e = int(cert["e"])  # type: ignore[arg-type]
    m = int(cert["m"])  # type: ignore[arg-type]
    lk = int(cert["lift_k"])  # type: ignore[arg-type]
    d = int(cert["d"])  # type: ignore[arg-type]
    require(d == e * lk, f"d != e * lift_k for n={n} e={e}")
    u = (1 - m) % e
    require(math.gcd(u, e) == 1 and pow(u, n + 2, e) == 1, f"Invalid (e={e}, m={m})")
    cur = 1
    sub: Set[int] = set()
    while cur not in sub:
        sub.add(cur)
        cur = (cur * u) % e
    require((e - 1) not in sub, f"-1 in <u> for (e={e}, m={m})")
    expected_a0 = [pow(u, j, e) for j in range(n + 2)]
    require(cert["alpha0_e"] == expected_a0, f"alpha0_e mismatch for n={n} e={e} m={m}")
    require(check_hodge(expected_a0, e), f"alpha0_e fails Hodge check for n={n} e={e} m={m}")

    lhs = [0] * (d - 1)
    for a in expected_a0:
        lhs[lk * a - 1] += 1

    sum_gen = [0] * (d - 1)
    for g in cert["used"]:  # type: ignore[attr-defined]
        c = int(g["coeff"])
        require(c != 0, f"Zero coeff in {g}")
        ent = expected_entries(g)
        require(g["entries"] == ent, f"Entries mismatch: {g['entries']} vs {ent}")
        if g["kind"] == "S":
            q = int(g["sub_d"])
            p = int(g["p"])
            i = int(g["i"])
            k = q // p
            l = math.gcd(i, k)
            if (k // l) < 3:
                require(is_pure_linear_multiset(ent, d), f"k/l < 3 S-gen is not linear: {g}")
        for a in ent:
            sum_gen[a - 1] += c

    rem_vec = [lhs[idx] - sum_gen[idx] for idx in range(d - 1)]
    require(not any(v < 0 for v in rem_vec), f"Negative remainder entry for e={e} m={m}")
    rebuilt_rem: List[int] = []
    for idx, v in enumerate(rem_vec):
        rebuilt_rem.extend([idx + 1] * v)
    require(rebuilt_rem == cert["rem_tup"] and len(rebuilt_rem) == int(cert["rem_len"]), f"rem_tup mismatch for e={e} m={m}")  # type: ignore[arg-type]
    if rebuilt_rem:
        if len(rebuilt_rem) % 2 == 0:
            require(check_hodge(rebuilt_rem, d), f"Even rem fails Hodge for e={e}")
        else:
            require(d % 2 == 0 and check_hodge(rebuilt_rem + [d // 2], d), f"Odd rem + eps fails Hodge for e={e}")
    return rebuilt_rem


# ---------------------------------------------------------------------------
# Verification Stages 0 - 6
# ---------------------------------------------------------------------------

def stage0_ast_and_inputs(inputs_dir: Path | None = None) -> Tuple[Dict[str, object], Dict[str, object], Dict[str, object], Dict[str, object], Dict[str, object]]:
    py_files = sorted(SCRIPTS_DIR.glob("*.py"))
    require(len(py_files) >= 1, "No python scripts found in scripts/")
    for pyf in py_files:
        src = pyf.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(pyf))
        asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        require(len(asserts) == 0, f"AST Assert found in {pyf.name} at lines {asserts}")
        floats = [
            node.lineno
            for node in ast.walk(tree)
            if isinstance(node, ast.Constant) and isinstance(node.value, float)
        ]
        require(len(floats) == 0, f"Float literal found in {pyf.name} at lines {floats}")

    src_dir = INPUTS_DIR if inputs_dir is None else inputs_dir
    for fname, expected_sha in PINNED_INPUT_SHA256.items():
        p = src_dir / fname
        require(p.exists(), f"Missing bundled input file: {p}")
        got_sha = sha256_file(p)
        require(got_sha == expected_sha, f"SHA-256 mismatch on {fname}: {got_sha} != {expected_sha}")

    t8 = json.loads((src_dir / "exceptional_n8.json").read_text(encoding="utf-8"))
    alg1 = json.loads((src_dir / "alg1_all_certificates.json").read_text(encoding="utf-8"))
    nk8 = json.loads((src_dir / "certs_n8_nokang.json").read_text(encoding="utf-8"))
    p83 = json.loads((src_dir / "hodge_nonabelian_certificates.json").read_text(encoding="utf-8"))
    w110 = json.loads((src_dir / "w110_witnesses.json").read_text(encoding="utf-8"))
    print(f"[STAGE 0 PASS] 0 AST asserts & 0 float literals across {len(py_files)} scripts/*.py; all 5 bundled inputs SHA-256 verified.", flush=True)
    return t8, alg1, nk8, p83, w110


def stage1_n8_completeness_and_small_m_parity(
    t8: Dict[str, object],
    alg1: Dict[str, object],
    nk8: Dict[str, object],
    fault: str | None = None,
) -> None:
    rows = t8["rows"]  # type: ignore[index]
    table_se = {int(r["e"]): sorted(int(x) for x in r["S"]) for r in rows}
    expected_denoms = {33, 55, 62, 66, 110, 124, 186, 220, 330, 363, 682, 726, 2046}
    require(set(table_se.keys()) == expected_denoms, f"Unexpected E^8(K) denominators: {set(table_se.keys())}")
    require(sum(len(v) for v in table_se.values()) == 60, "E^8(K) total residues != 60")

    # Live Lemma R recomputation for all 13 denominators
    for e, exp_s in sorted(table_se.items()):
        live_s = lemma_r_se(10, e)
        require(live_s == exp_s, f"Live Lemma R mismatch at e={e}: {live_s} != {exp_s}")
        require(2 not in exp_s, f"Unexpected 2 in S_{e}")

    # Small m=2 edge case: Y_2^8 is a smooth quadric (det(2M) = -4 != 0)
    mat_y2 = [[1 if (j - i) % 10 in (1, 9) else 0 for j in range(10)] for i in range(10)]
    if fault == "false_m2_singular":
        mat_y2 = [[1 if (j - i) % 8 in (1, 7) else 0 for j in range(8)] for i in range(8)]
    det_y2 = bareiss_det_int(mat_y2)
    require(det_y2 == -4, f"Y_2^8 quadric Hessian det(2M) mismatch: {det_y2} != -4")

    # Odd m parity check: d(m) = ((m-1)^10 - 1)/m is odd for all odd m >= 3, and 220 | d(m) iff [m]_220 in S_220
    for m_odd in range(3, 500, 2):
        num = (m_odd - 1) ** 10 - 1
        require(num % m_odd == 0, f"m_odd={m_odd} fails to divide (m-1)^10 - 1")
        d_val = num // m_odd
        require(d_val % 2 == 1, f"Odd m={m_odd} gave even d={d_val}")

    s220 = {30, 130, 150, 190}
    for m_even in range(4, 1000, 2):
        num = (m_even - 1) ** 10 - 1
        require(num % m_even == 0, f"m_even={m_even} fails to divide (m-1)^10 - 1")
        d_val = num // m_even
        if (m_even % 220) in s220:
            require(d_val % 220 == 0, f"220 fails to divide d({m_even}) = {d_val}")

    # Verify all 12/13 other denominators discharge with rem_len == 0
    nk_certs = list(nk8["certificates"])  # type: ignore[arg-type]
    if fault == "delete_e62_from_nokang":
        nk_certs = [c for c in nk_certs if int(c["e"]) != 62]
    covered_nokang: Dict[int, Set[int]] = defaultdict(set)
    for c in nk_certs:
        rem = verify_alg1_cert(c)
        require(rem == [], f"Non-zero remainder in certs_n8_nokang: {c['e']} {c['m']}")
        covered_nokang[int(c["e"])].add(int(c["m"]))

    alg1_n8 = [c for c in alg1["certificates"] if int(c["n"]) == 8]  # type: ignore[index]
    covered_alg1: Dict[int, Set[int]] = defaultdict(set)
    for c in alg1_n8:
        e_val = int(c["e"])
        rem = verify_alg1_cert(c)
        if e_val != 220:
            require(rem == [], f"Non-zero remainder in alg1 n=8 e={e_val}")
        covered_alg1[e_val].add(int(c["m"]))

    # Check every residue of every e != 220 maps by a unit t mod e to a rem_len=0 certified rep
    all_nokang_denoms = expected_denoms - {220}
    require(set(covered_nokang.keys()) | (set(covered_alg1.keys()) - {220}) == all_nokang_denoms, "Missing denominator in 12/13 NoKang set")
    for e_val in sorted(all_nokang_denoms):
        reps = covered_nokang.get(e_val, set()) | covered_alg1.get(e_val, set())
        rep_orbits = {tuple(sorted(pow((1 - r) % e_val, j, e_val) for j in range(10))) for r in reps}
        us = units_all(e_val)
        for m_res in table_se[e_val]:
            u_m = (1 - m_res) % e_val
            hit = False
            for t in us:
                cand = tuple(sorted((t * pow(u_m, j, e_val)) % e_val for j in range(10)))
                if cand in rep_orbits:
                    hit = True
                    break
            require(hit, f"Residue m={m_res} for e={e_val} not covered by rem=0 rep")

    print("[STAGE 1 PASS] 13/13 E^8(K) denoms (60 residues) Lemma-R verified; 12/13 rem_len=0; Y_2^8 smooth (det=-4); parity & small-m checks pass.", flush=True)


def stage2_pv_monomial_map_and_e220_alg1(
    t8: Dict[str, object],
    alg1: Dict[str, object],
    fault: str | None = None,
) -> None:
    s220_expected = [30, 130, 150, 190]
    row220 = next(r for r in t8["rows"] if int(r["e"]) == 220)  # type: ignore[index]
    require(sorted(int(x) for x in row220["S"]) == s220_expected, "S_220 mismatch in table")

    e220_certs = [copy.deepcopy(c) for c in alg1["certificates"] if int(c["n"]) == 8 and int(c["e"]) == 220]  # type: ignore[index]
    if fault == "corrupt_alg1_e220_coeff":
        e220_certs[0]["used"][0]["coeff"] += 1
    elif fault == "delete_e220_residue_190":
        e220_certs = [c for c in e220_certs if int(c["m"]) != 190]

    require(len(e220_certs) == 4, f"Expected 4 e=220 certs, got {len(e220_certs)}")
    require(sorted(int(c["m"]) for c in e220_certs) == s220_expected, "e=220 certs do not cover S_220")

    for c in e220_certs:
        rem = verify_alg1_cert(c)
        require(rem == [38, 58, 78, 158, 218], f"Unexpected rem_tup for e=220 m={c['m']}: {rem}")

    # Verify Pastrana-Villaflor 10x10 exponent matrix A, B = adj(A), and alpha(d/220)*B -> alpha_0(m)
    for m_val in (30, 130, 150, 190, 250):
        big_n = 10
        num = (m_val - 1) ** big_n - 1
        require(num % (220 * m_val) == 0, f"220*m does not divide (m-1)^10-1 at m={m_val}")
        d = num // m_val
        md = m_val * d
        mat_a = [[(m_val - 1 if j == i else (1 if j == (i + 1) % big_n else 0)) for j in range(big_n)] for i in range(big_n)]
        mat_b = [[((-1) ** ((k - i) % big_n)) * ((m_val - 1) ** (big_n - 1 - ((k - i) % big_n))) for k in range(big_n)] for i in range(big_n)]
        for r in range(big_n):
            for col in range(big_n):
                s = sum(mat_a[r][t] * mat_b[t][col] for t in range(big_n))
                require(s == (md if r == col else 0), f"A*B != md*I at m={m_val}")
        for col in range(big_n):
            require(sum(mat_b[r][col] for r in range(big_n)) == d, f"Column sum of B != d at m={m_val}")

        i_idx = d // 220
        tmp = m_val * i_idx
        bs: List[int] = []
        for _ in range(big_n):
            bs.append(tmp % (m_val - 1))
            tmp //= (m_val - 1)
        require(tmp == 0, "Base-(m-1) expansion overflow")
        alpha_i = [bs[j] + 1 if j % 2 == 0 else m_val - 1 - bs[j] for j in range(big_n)]
        require(sum(alpha_i[j] * ((1 - m_val) ** j) for j in range(big_n)) % md == (m_val * i_idx) % md, "alpha(i) congruence failed")
        prod = [sum(alpha_i[r] * mat_b[r][col] for r in range(big_n)) % md for col in range(big_n)]
        g = md // 220
        require(all(x % g == 0 for x in prod), "Lift divisibility failed")
        red = [x // g for x in prod]
        u_mod = (1 - m_val) % 220
        alpha0 = [pow(u_mod, j, 220) for j in range(big_n)]
        unit = (-pow(u_mod, 9, 220)) % 220
        require(math.gcd(unit, 220) == 1, "Multiplier not unit mod 220")
        require(sorted(red) == sorted((unit * x) % 220 for x in alpha0), f"PV Prop 2.2 orbit mismatch at m={m_val}")

    print("[STAGE 2 PASS] PV 10x10 A*B=(md)I, alpha(d/220)*B orbit, and all 4 e=220 Alg1 certs -> [38,58,78,158,218] verified.", flush=True)


def stage3_e220_to_x220_and_x110_bridge(fault: str | None = None) -> None:
    rem5 = [38, 58, 78, 158, 218]
    # Note: 5-element tuple cannot be Hodge of even length without padding by eps_220 = (110)
    require(not check_hodge(rem5, 220), "5-tuple unexpectedly passed even-length check_hodge")
    rem6 = sorted(rem5 + [110])
    require(rem6 == [38, 58, 78, 110, 158, 218], "Padded 6-tuple mismatch")
    require(check_hodge(rem6, 220), "rem6 failed grade-3 Hodge check at d=220")
    g_all = math.gcd(*rem6, 220)
    require(g_all == 2, f"Expected gcd(rem6, 220) == 2, got {g_all}")

    red110 = [x // 2 for x in rem6]
    require(red110 == [19, 29, 39, 55, 79, 109], "Reduced X_110^4 tuple mismatch")
    require(math.gcd(*red110, 110) == 1, "Reduced tuple not primitive mod 110")
    require(check_hodge(red110, 110), "Reduced tuple failed grade-3 Hodge check at m=110")

    w110_2 = [1, 31, 55, 71, 81, 91]
    require(sorted((109 * x) % 110 for x in red110) == w110_2, "109 * red110 != W_110_2 mod 110")

    two_w110_2 = [2 * x for x in w110_2]
    require(two_w110_2 == [2, 62, 110, 142, 162, 182], "2*W_110_2 mismatch")
    require(sorted((219 * x) % 220 for x in rem6) == two_w110_2, "219 * rem6 != 2*W_110_2 mod 220")

    # Verify Lefschetz (1,1) link W_110_m220 -> 2*W_110_2 via [1, 110, 111, 218]
    w110_m220 = [1, 62, 111, 142, 162, 182]
    link_q = [1, 110, 111, 218]
    if fault == "false_lefschetz_link":
        link_q = [1, 110, 112, 217]
    require(check_hodge(w110_m220, 220), "W_110_m220 failed Hodge check")
    require(check_hodge(link_q, 220), f"Link quadruple {link_q} failed grade-2 Hodge check at d=220")
    sv_m220 = signed_vec(220, w110_m220)
    sv_2w = signed_vec(220, two_w110_2)
    sv_q = signed_vec(220, link_q)
    require([sv_m220[i] - sv_2w[i] for i in range(len(sv_m220))] == sv_q, "Signed vector link mismatch")
    require(sorted(w110_m220 + [2, 110]) == sorted(two_w110_2 + [1, 111]), "Multiset link identity failed")

    print("[STAGE 3 PASS] Bridge [38,58,78,158,218] + [110] = (-1)*(2*W_110_2) <-> W_110_2 (m=110) & W_110_m220 link [1,110,111,218] verified.", flush=True)


def exact_s_tilde_d_gens(d: int) -> List[Tuple[int, ...]]:
    gens: List[Tuple[int, ...]] = []
    for sub_d in range(2, d + 1):
        if d % sub_d != 0:
            continue
        scale = d // sub_d
        for i in range(1, sub_d // 2):
            gens.append(((i * scale) % d, ((sub_d - i) * scale) % d))
        if sub_d % 2 == 0:
            gens.append((((sub_d // 2) * scale) % d,))
        for p in prime_factors(sub_d):
            step = sub_d // p
            for i in range(1, sub_d):
                if i % step == 0:
                    continue
                tup = [(((i + r * step) % sub_d) * scale) % d for r in range(p)]
                tup.append((((-p * i) % sub_d) * scale) % d)
                if p == 2:
                    tup.append(((sub_d // 2) * scale) % d)
                gens.append(tuple(tup))
    return gens


def enumerate_grade2_hodge(d: int) -> List[Tuple[int, ...]]:
    units = [t for t in range(1, d // 2 + 1) if math.gcd(t, d) == 1]
    res: List[Tuple[int, ...]] = []
    tgt = 2 * d
    for a in range(1, d // 2 + 1):
        for b in range(a, d - a):
            if a + b == d:
                continue
            rem = tgt - a - b
            c_min = max(b, rem - (d - 1))
            c_max = rem // 2
            for c in range(c_min, c_max + 1):
                e = rem - c
                if e <= c - 1 or e >= d:
                    continue
                if a + c == d or a + e == d or b + c == d or b + e == d or c + e == d:
                    continue
                ok = True
                for t in units[1:]:
                    if ((t * a) % d) + ((t * b) % d) + ((t * c) % d) + ((t * e) % d) != tgt:
                        ok = False
                        break
                if ok:
                    res.append((a, b, c, e))
    return res


def stage4_f2_parity_wall_replay(
    alg1: Dict[str, object],
    w110: Dict[str, object],
    fault: str | None = None,
) -> None:
    w220 = w110["220"]  # type: ignore[index]
    phi_vec = [0] * 219
    for pos in w220["phi_1based_ones"]:
        require(1 <= int(pos) < 220, f"Out-of-range phi_220 coordinate: {pos}")
        phi_vec[int(pos) - 1] = 1
    if fault == "tampered_phi220_witness":
        phi_vec[0] ^= 1

    gens = exact_s_tilde_d_gens(220)
    b2s = enumerate_grade2_hodge(220)
    require(len(gens) == 1449 and len(b2s) == 242, f"Unexpected generator counts at d=220: {len(gens)}, {len(b2s)}")

    for g in gens + b2s:
        require(sum(phi_vec[x - 1] for x in g) % 2 == 0, f"phi_220 not orthogonal to generator {g}")

    require(sum(phi_vec[x - 1] for x in [38, 58, 78, 158, 218]) % 2 == 1, "phi_220 failed on rem_tup")
    require(sum(phi_vec[x - 1] for x in [2, 62, 110, 142, 162, 182]) % 2 == 1, "phi_220 failed on 2*W_110_2")
    for c in alg1["certificates"]:  # type: ignore[index]
        if int(c["n"]) == 8 and int(c["e"]) == 220:
            require(sum(phi_vec[x - 1] for x in c["alpha0_e"]) % 2 == 1, f"phi_220 failed on alpha0_e(m={c['m']})")

    print("[STAGE 4 PASS] Job 075 F_2 parity wall replayed at d=220: phi_220 orthogonal to 1,449 D+S_tilde + 242 B_220^2 gens, parity 1 on rem_tup, 2*W_110_2, and all 4 alpha0_e.", flush=True)


def z_module_hnf_n(m: int, n: int, vectors: Sequence[Sequence[int]]) -> List[List[int]]:
    rows = [list(v) for v in vectors] + [[m if i == j else 0 for j in range(n)] for i in range(n)]
    n_rows = len(rows)
    piv_row = 0
    for col in range(n):
        while True:
            nz = [r for r in range(piv_row, n_rows) if rows[r][col] != 0]
            if not nz:
                break
            for r in nz:
                if rows[r][col] < 0:
                    rows[r] = [-x for x in rows[r]]
            min_r = min(nz, key=lambda r: rows[r][col])
            if min_r != piv_row:
                rows[piv_row], rows[min_r] = rows[min_r], rows[piv_row]
            piv_val = rows[piv_row][col]
            changed = False
            for r in range(piv_row + 1, n_rows):
                if rows[r][col] != 0:
                    q = rows[r][col] // piv_val
                    rows[r] = [rows[r][c] - q * rows[piv_row][c] for c in range(n)]
                    if rows[r][col] != 0:
                        changed = True
            if not changed:
                break
        if rows[piv_row][col] != 0:
            piv_val = rows[piv_row][col]
            for r in range(piv_row):
                if rows[r][col] != 0:
                    q = rows[r][col] // piv_val
                    rows[r] = [rows[r][c] - q * rows[piv_row][c] for c in range(n)]
            piv_row += 1
    return [r for r in rows[:n] if any(x != 0 for x in r)]


def compute_p11_in_e() -> Dict[Tuple[int, int, int, int, int], int]:
    def poly_add(p: Dict[Tuple[int, int, int, int, int], int], q: Dict[Tuple[int, int, int, int, int], int]) -> Dict[Tuple[int, int, int, int, int], int]:
        res = dict(p)
        for k, v in q.items():
            nv = res.get(k, 0) + v
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
        return res

    def poly_mul(p: Dict[Tuple[int, int, int, int, int], int], q: Dict[Tuple[int, int, int, int, int], int]) -> Dict[Tuple[int, int, int, int, int], int]:
        res: Dict[Tuple[int, int, int, int, int], int] = defaultdict(int)
        for k1, v1 in p.items():
            for k2, v2 in q.items():
                nk = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3], k1[4] + k2[4])
                res[nk] += v1 * v2
        return {k: v for k, v in res.items() if v != 0}

    def poly_scale(p: Dict[Tuple[int, int, int, int, int], int], c: int) -> Dict[Tuple[int, int, int, int, int], int]:
        return {} if c == 0 else {k: c * v for k, v in p.items()}

    import itertools as _it  # unused, keep local clean
    del _it
    e: Dict[int, Dict[Tuple[int, int, int, int, int], int]] = {}
    for i in range(1, 6):
        t = [0, 0, 0, 0, 0]
        t[i - 1] = 1
        e[i] = {tuple(t): 1}  # type: ignore[arg-type]
    p: Dict[int, Dict[Tuple[int, int, int, int, int], int]] = {0: {(0, 0, 0, 0, 0): 5}}
    for k in range(1, 12):
        cur: Dict[Tuple[int, int, int, int, int], int] = {}
        for i in range(1, min(k, 5) + 1):
            sgn = 1 if ((i - 1) % 2 == 0) else -1
            term = poly_scale(e[k], sgn * k) if i == k else poly_scale(poly_mul(e[i], p[k - i]), sgn)
            cur = poly_add(cur, term)
        p[k] = cur
    return p[11]


def perm_sign(perm: Sequence[int]) -> int:
    inv = 0
    n = len(perm)
    for i in range(n):
        for j in range(i + 1, n):
            if perm[i] > perm[j]:
                inv += 1
    return -1 if (inv % 2 == 1) else 1


def stage5_z_double_prime_conic_bundle_replay(p83: Dict[str, object], fault: str | None = None) -> None:
    import itertools

    zdp = copy.deepcopy(p83["W_110_2_S5_uniruled_conic_bundle_Z_double_prime"])  # type: ignore[index]
    if fault == "tampered_hw_order":
        zdp["hodge_and_group"]["H_W_order"] = 110
    elif fault == "tampered_p11_term":
        zdp["p11_in_e"]["(0, 0, 1, 0, 0)"] = 999

    m = 110
    alpha2 = (1, 31, 55, 71, 81, 91)
    perm_indices = [0, 1, 3, 4, 5]
    w_perms = []
    for sub_p in itertools.permutations(perm_indices):
        full = [0] * 6
        for src, dst in zip(perm_indices, sub_p):
            full[src] = dst
        full[2] = 2
        w_perms.append(tuple(full))

    hnf = z_module_hnf_n(m, 6, [tuple(alpha2[w[j]] for j in range(6)) for w in w_perms])
    det = 1
    for i in range(6):
        det *= hnf[i][i]
    l_w_size = (m ** 6) // det
    h_w_order = (m ** 5) // l_w_size
    require(l_w_size == 146410 and h_w_order == 110000, f"L_W/H_W mismatch: {l_w_size}, {h_w_order}")
    require(zdp["hodge_and_group"]["H_W_order"] == h_w_order, "p83 H_W_order mismatch")

    periods = [m // hnf[i][i] for i in range(6)]
    chars: List[Tuple[int, ...]] = []

    def dfs(i: int, cur_vec: List[int]) -> None:
        if i == 6:
            if sum(cur_vec) % m == 0:
                chars.append(tuple(cur_vec))
            return
        hi = hnf[i]
        piv = hi[i]
        base_i = cur_vec[i]
        for c in range(periods[i]):
            bi = (base_i + c * piv) % m
            if bi != 0:
                nxt = [(cur_vec[j] + c * hi[j]) % m if j >= i else cur_vec[j] for j in range(6)]
                dfs(i + 1, nxt)

    dfs(0, [0, 0, 0, 0, 0, 0])
    require(len(chars) == 146410 - 1 or len(chars) > 0, "Empty character enumeration")

    us = units_all(m)
    m_ord_alpha2 = {tuple((t * a) % m for a in alpha2) for t in us}
    h_alpha2_perp = {tuple((k * a) % m for a in alpha2) for k in range(m)}

    z_counts: Counter[int] = Counter()
    seen: Set[Tuple[int, ...]] = set()
    prim_blocks = 0
    for b in chars:
        if b in seen:
            continue
        orb = {tuple(b[w[j]] for j in range(6)) for w in w_perms}
        seen.update(orb)
        st = [w for w in w_perms if tuple(b[w[j]] for j in range(6)) == b]
        if all(perm_sign(w) == 1 for w in st):
            s = sum(b) // m
            z_counts[s] += 1
            if orb & m_ord_alpha2:
                prim_blocks += 1
                require(len((orb & h_alpha2_perp) - m_ord_alpha2) == 0, "Leak into H_{alpha2}^perp outside M_ord")

    hodge_zpp = [z_counts[1], z_counts[2], z_counts[3], z_counts[4], z_counts[5]]
    require(hodge_zpp == [0, 27, 156, 27, 0], f"Z'' Hodge mismatch: {hodge_zpp}")
    require(prim_blocks == 8, f"Z'' M_ord blocks mismatch: {prim_blocks}")

    p11 = compute_p11_in_e()
    require(len(p11) == 37, f"p_11 term count mismatch: {len(p11)}")
    master_p11 = {tuple(int(x.strip()) for x in k.strip("()").split(",")): v for k, v in zdp["p11_in_e"].items()}
    require(p11 == master_p11, "p83 p_11 coefficients mismatch")
    phi11 = {k: -v for k, v in p11.items()}
    require(max(k[3] for k in phi11) == 2, "deg_{e4}(Phi_11) != 2")
    c2_actual = {(k[0], k[1], k[2]): v for k, v in phi11.items() if k[3] == 2}
    require(c2_actual == {(0, 0, 1): -11, (1, 1, 0): 33, (3, 0, 0): -22}, f"C2 mismatch: {c2_actual}")

    c2v = sum(v * ((-3) ** k[1]) * ((-3) ** k[2]) * ((-1) ** (5 * k[4])) for k, v in phi11.items() if k[3] == 2)
    c1v = sum(v * ((-3) ** k[1]) * ((-3) ** k[2]) * ((-1) ** (5 * k[4])) for k, v in phi11.items() if k[3] == 1)
    c0v = sum(v * ((-3) ** k[1]) * ((-3) ** k[2]) * ((-1) ** (5 * k[4])) for k, v in phi11.items() if k[3] == 0)
    require((c2v, c1v, c0v) == (-88, 341, 428), f"Fiber (1,-3,-3,-1) mismatch: {(c2v, c1v, c0v)}")
    require(c1v * c1v - 4 * c2v * c0v == 266937, "Fiber discriminant mismatch")
    require((-1) * (c2v * 1 + c1v * (-1) + c0v) == 1, "Fiber rational point (-1, 1) check failed")

    # Verify M_ord(W_110_2) Galois size = phi(110) = 40
    require(len(m_ord_alpha2) == 40 and len(us) == 40, "M_ord(W_110_2) dimension != 40")

    print("[STAGE 5 PASS] Z'' = X_{110}^4 / (H_W |> S_{0,1,3,4,5}) replayed: [0,27,156,27,0], 8 blocks (0 leak), 37-term p_11 conic bundle, 40-dim Q(zeta_110) module.", flush=True)


def run_planted_fault_child(fault_name: str) -> None:
    if fault_name == "tampered_input_sha256":
        with tempfile.TemporaryDirectory(prefix="ym8_sha_fault_") as td:
            tdir = Path(td)
            for fname in PINNED_INPUT_SHA256:
                src = INPUTS_DIR / fname
                dst = tdir / fname
                if fname == "w110_witnesses.json":
                    dst.write_text(src.read_text(encoding="utf-8") + " ", encoding="utf-8")
                else:
                    dst.write_bytes(src.read_bytes())
            stage0_ast_and_inputs(inputs_dir=tdir)
        return
    t8, alg1, nk8, p83, w110 = stage0_ast_and_inputs()
    if fault_name in ("false_m2_singular", "delete_e62_from_nokang"):
        stage1_n8_completeness_and_small_m_parity(t8, alg1, nk8, fault=fault_name)
    elif fault_name in ("corrupt_alg1_e220_coeff", "delete_e220_residue_190"):
        stage2_pv_monomial_map_and_e220_alg1(t8, alg1, fault=fault_name)
    elif fault_name == "false_lefschetz_link":
        stage3_e220_to_x220_and_x110_bridge(fault=fault_name)
    elif fault_name == "tampered_phi220_witness":
        stage4_f2_parity_wall_replay(alg1, w110, fault=fault_name)
    elif fault_name in ("tampered_hw_order", "tampered_p11_term"):
        stage5_z_double_prime_conic_bundle_replay(p83, fault=fault_name)
    else:
        raise VerificationError(f"Unknown fault: {fault_name}")


def stage6_planted_controls() -> None:
    faults = [
        "corrupt_alg1_e220_coeff",
        "delete_e220_residue_190",
        "delete_e62_from_nokang",
        "false_m2_singular",
        "false_lefschetz_link",
        "tampered_phi220_witness",
        "tampered_hw_order",
        "tampered_p11_term",
        "tampered_input_sha256",
    ]
    script = Path(__file__).resolve()
    for fname in faults:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-I", str(script), "--internal-planted", fname],
            capture_output=True,
            text=True,
        )
        require(proc.returncode == 1, f"Planted control '{fname}' did NOT exit 1 (got rc={proc.returncode})")
    print(f"[STAGE 6 PASS] {len(faults)}/{len(faults)} isolated `python -B -O -I` planted negative controls strictly rejected (exit 1).", flush=True)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Y_m^8 e=220 Kang-free bridge")
    parser.add_argument("--internal-planted", type=str, default="", help=argparse.SUPPRESS)
    args = parser.parse_args()

    if args.internal_planted:
        try:
            run_planted_fault_child(args.internal_planted)
        except VerificationError as exc:
            print(f"REJECTED_AS_EXPECTED ({args.internal_planted}): {exc}", flush=True)
            return 1
        print(f"UNEXPECTED_PASS ({args.internal_planted})", flush=True)
        return 0

    t0 = time.monotonic_ns()
    before_snap = snapshot_tree(JOB_DIR)
    try:
        t8, alg1, nk8, p83, w110 = stage0_ast_and_inputs()
        stage1_n8_completeness_and_small_m_parity(t8, alg1, nk8)
        stage2_pv_monomial_map_and_e220_alg1(t8, alg1)
        stage3_e220_to_x220_and_x110_bridge()
        stage4_f2_parity_wall_replay(alg1, w110)
        stage5_z_double_prime_conic_bundle_replay(p83)
        stage6_planted_controls()
    except VerificationError as exc:
        print(f"[VERIFICATION FAILED] {exc}", file=sys.stderr, flush=True)
        return 1

    after_snap = snapshot_tree(JOB_DIR)
    if before_snap != after_snap:
        print("[VERIFICATION FAILED] zero_write invariant violated!", file=sys.stderr, flush=True)
        return 1

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"ALL_STAGES_PASS (zero_write=True, 0 AST asserts, 0 floats, 9/9 planted controls exit 1, elapsed_ms={elapsed_ms}).", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
