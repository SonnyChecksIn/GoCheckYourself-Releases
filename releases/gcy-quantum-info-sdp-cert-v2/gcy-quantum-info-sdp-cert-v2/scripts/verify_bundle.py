#!/usr/bin/env python3
"""Standalone zero-float pure-stdlib verifier for gcy_quantum_npa_sdp_v1.

Independently checks from first principles:
  1. Canonical operator algebra A_x^2 = I, B_y^2 = I, [A_x, B_y] = 0, and real-part Hermitian
     equivalence classes of every matrix entry (u, v) -> canon(u^dagger v).
  2. Exact affine dual SOS identity over ALL equivalence classes:
       For every class g != I: sum_{(u,v) in g} M_int[u, v] == -bell_coeff(g) * D_SCALE,
       and exact upper bound = bell_coeff(I) + sum_{(u,v) in class(I)} M_int[u, v] / D_SCALE.
  3. Exact integer congruence SPD certification:
       P_int lower-triangular with P_int[i, i] > 0, M_int symmetric, and
       B = P_int * M_int * P_int^T strictly diagonally dominant (Gershgorin > 0).
  4. Quantitative physical bounds & strict monotonic hierarchy tightening on I_{3322}.
  5. Optional SHA256SUMS.txt 1-to-1 manifest check (--check-manifest) and 10/10 planted faults (--self-test).
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


def reduce_party(ops: tuple[int, ...]) -> tuple[int, ...]:
    st: list[int] = []
    for x in ops:
        if st and st[-1] == x:
            st.pop()
        else:
            st.append(x)
    return tuple(st)


def canon_sym(w: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    a, b = w
    rev = (a[::-1], b[::-1])
    return w if w <= rev else rev


def word_mul_conj(
    u: tuple[tuple[int, ...], tuple[int, ...]],
    v: tuple[tuple[int, ...], tuple[int, ...]],
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    a = reduce_party(u[0][::-1] + v[0])
    b = reduce_party(u[1][::-1] + v[1])
    return canon_sym((a, b))


def verify_single_cert(c: dict) -> dict:
    name = c["name"]
    dim = int(c["dim"])
    D_SCALE = int(c["D_SCALE"])
    S_P = int(c["S_P"])
    if dim <= 0 or D_SCALE <= 0 or S_P <= 0:
        raise ValueError(f"{name}: non-positive parameter")

    basis = [(tuple(w[0]), tuple(w[1])) for w in c["basis"]]
    if len(basis) != dim or len(set(basis)) != dim:
        raise ValueError(f"{name}: malformed basis")
    if basis[0] != ((), ()):
        raise ValueError(f"{name}: basis[0] must be identity ((), ())")

    # Reconstruct equivalence classes from first principles
    id_word = ((), ())
    eq_classes: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {id_word: 0}
    class_pairs: list[list[tuple[int, int]]] = [[]]
    for u in range(dim):
        for v in range(dim):
            w = word_mul_conj(basis[u], basis[v])
            if w not in eq_classes:
                eq_classes[w] = len(eq_classes)
                class_pairs.append([])
            class_pairs[eq_classes[w]].append((u, v))

    if len(eq_classes) != int(c["n_classes"]):
        raise ValueError(f"{name}: class count mismatch {len(eq_classes)} != {c['n_classes']}")

    # Parse Bell operator terms
    bell_by_gid: dict[int, Fraction] = {}
    for w_raw, num_s, den_s in c["bell_terms"]:
        w = canon_sym((tuple(w_raw[0]), tuple(w_raw[1])))
        if w not in eq_classes:
            raise ValueError(f"{name}: Bell word {w} not in moment matrix")
        gid = eq_classes[w]
        bell_by_gid[gid] = bell_by_gid.get(gid, Fraction(0)) + Fraction(int(num_s), int(den_s))

    M = c["M_int"]
    P = c["P_int"]
    if len(M) != dim or len(P) != dim:
        raise ValueError(f"{name}: M/P dimension mismatch")
    for i in range(dim):
        if len(M[i]) != dim or len(P[i]) != dim:
            raise ValueError(f"{name}: M/P row width mismatch")
        if not isinstance(P[i][i], int) or P[i][i] <= 0:
            raise ValueError(f"{name}: non-positive P diagonal at {i}")
        for j in range(i + 1, dim):
            if P[i][j] != 0:
                raise ValueError(f"{name}: P not lower triangular at ({i},{j})")
            if M[i][j] != M[j][i]:
                raise ValueError(f"{name}: M not symmetric at ({i},{j})")

    # Verify exact affine SOS constraints on every non-identity equivalence class
    for gid in range(1, len(eq_classes)):
        rhs_frac = -bell_by_gid.get(gid, Fraction(0)) * D_SCALE
        if rhs_frac.denominator != 1:
            raise ValueError(f"{name}: non-integer scaled Bell coefficient at class {gid}")
        target = rhs_frac.numerator
        lhs = sum(int(M[u][v]) for u, v in class_pairs[gid])
        if lhs != target:
            raise ValueError(f"{name}: class {gid} affine SOS mismatch: {lhs} != {target}")

    # Verify exact integer bound on identity class
    id_sum = sum(int(M[u][v]) for u, v in class_pairs[0])
    exact_ub = bell_by_gid.get(0, Fraction(0)) + Fraction(id_sum, D_SCALE)
    claimed_ub = Fraction(int(c["bound_num"]), int(c["bound_den"]))
    if exact_ub != claimed_ub:
        raise ValueError(f"{name}: bound mismatch {exact_ub} != {claimed_ub}")

    # Exact integer B = P * M * P^T and strict Gershgorin diagonal dominance
    PM = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        Pi = P[i]
        for j in range(dim):
            s = 0
            for l in range(i + 1):
                if Pi[l]:
                    s += Pi[l] * int(M[l][j])
            PM[i][j] = s

    min_margin = None
    for i in range(dim):
        Pi = P[i]
        PMi = PM[i]
        diag = 0
        for l in range(i + 1):
            diag += PMi[l] * Pi[l]
        off = 0
        for j in range(dim):
            if j == i:
                continue
            Pj = P[j]
            g_ij = 0
            for l in range(j + 1):
                g_ij += PMi[l] * Pj[l]
            off += abs(g_ij)
        margin = diag - off
        if margin <= 0:
            raise ValueError(f"{name}: Gershgorin margin failed row {i}: {margin}")
        if min_margin is None or margin < min_margin:
            min_margin = margin

    return {
        "name": name,
        "dim": dim,
        "n_classes": len(eq_classes),
        "exact_ub": exact_ub,
        "min_margin": min_margin,
    }


def verify_bundle(bundle: dict) -> dict[str, dict]:
    if bundle.get("schema") != "gcy_quantum_npa_sdp_v1":
        raise ValueError(f"Bad schema: {bundle.get('schema')}")
    res: dict[str, dict] = {}
    for c in bundle["certificates"]:
        info = verify_single_cert(c)
        res[c["name"]] = info

    # Cross-check exact physical milestones with zero-float Fraction comparisons
    chsh = res["CHSH_L1"]["exact_ub"]
    if not (chsh * chsh > 8 and chsh < Fraction(2828428, 1000000)):
        raise ValueError(f"CHSH out of exact Tsirelson window: {chsh}")

    t_l1 = res["Tilted_CHSH_a0.5_L1"]["exact_ub"]
    t_l1ab = res["Tilted_CHSH_a0.5_L1AB"]["exact_ub"]
    if not (t_l1 > Fraction(33, 10) and t_l1ab * t_l1ab > Fraction(17, 2) and t_l1ab < Fraction(2915477, 1000000)):
        raise ValueError(f"Tilted-CHSH NPA gap check failed: L1={t_l1}, L1AB={t_l1ab}")

    i1 = res["I3322_L1AB"]["exact_ub"]
    i2 = res["I3322_L2"]["exact_ub"]
    i2a = res["I3322_L2AAB"]["exact_ub"]
    i3 = res["I3322_L3"]["exact_ub"]
    if not (i1 > i2 > i2a >= i3 and i3 < Fraction(250877, 1000000)):
        raise ValueError(f"I3322 monotonicity/bound check failed: {i1}, {i2}, {i2a}, {i3}")

    return res


def check_manifest(bundle_root: Path) -> int:
    sums_path = bundle_root / "SHA256SUMS.txt"
    recorded = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        dig, rel = line.split("  ", 1)
        recorded[rel] = dig.lower()
    actual = {}
    for p in sorted(bundle_root.rglob("*")):
        if p.is_file():
            rel = p.relative_to(bundle_root).as_posix()
            if rel != "SHA256SUMS.txt":
                actual[rel] = hashlib.sha256(p.read_bytes()).hexdigest().lower()
    if set(recorded.keys()) != set(actual.keys()):
        raise ValueError("SHA256SUMS file inventory mismatch")
    for rel, exp in recorded.items():
        if actual[rel] != exp:
            raise ValueError(f"SHA-256 mismatch on {rel}")
    return len(recorded)


def run_self_test(bundle: dict) -> None:
    def expect_fail(label: str, fn) -> None:
        try:
            fn()
        except Exception as exc:
            print(f"  [PASS NC] {label}: rejected ({exc})")
            return
        raise AssertionError(f"Negative control FAILED to reject: {label}")

    b1 = copy.deepcopy(bundle)
    b1["certificates"][0]["M_int"][0][1] += 1
    expect_fail("NC1_asymmetric_M_int", lambda: verify_bundle(b1))

    b2 = copy.deepcopy(bundle)
    b2["certificates"][0]["P_int"][0][0] = 0
    expect_fail("NC2_zero_P_diag", lambda: verify_bundle(b2))

    b3 = copy.deepcopy(bundle)
    b3["certificates"][0]["P_int"][0][1] = 1
    expect_fail("NC3_upper_triangle_P", lambda: verify_bundle(b3))

    b4 = copy.deepcopy(bundle)
    # Alter diagonal in M_int while preserving class 0 sum? Wait: flip sign on [0,0] -> breaks affine / Gershgorin!
    b4["certificates"][0]["M_int"][0][0] = -abs(b4["certificates"][0]["M_int"][0][0]) - 1
    expect_fail("NC4_gershgorin_negative", lambda: verify_bundle(b4))

    b5 = copy.deepcopy(bundle)
    # Shift M_int[0,1] by +1 and M_int[1,0] by +1 (symmetric, but violates affine Bell class constraint!)
    b5["certificates"][0]["M_int"][0][1] += 1
    b5["certificates"][0]["M_int"][1][0] += 1
    expect_fail("NC5_bell_class_constraint_violated", lambda: verify_bundle(b5))

    b6 = copy.deepcopy(bundle)
    b6["certificates"][0]["bound_num"] = str(int(b6["certificates"][0]["bound_num"]) - 1)
    expect_fail("NC6_forged_tighter_bound", lambda: verify_bundle(b6))

    b7 = copy.deepcopy(bundle)
    b7["certificates"][0]["basis"][1] = b7["certificates"][0]["basis"][0]
    expect_fail("NC7_duplicate_basis_word", lambda: verify_bundle(b7))

    b8 = copy.deepcopy(bundle)
    b8["certificates"][0]["bell_terms"][0][1] = "999999"
    expect_fail("NC8_tampered_bell_coeff", lambda: verify_bundle(b8))

    b9 = copy.deepcopy(bundle)
    # Break Tsirelson physical sanity window if someone lowers M_int[0,0] cleanly without altering class >0
    # Wait: if we subtract 10^12 from class 0 entry [0,0], claimed bound drops below 2*sqrt(2) -> impossible quantum violation rejected!
    d0 = int(b9["certificates"][0]["D_SCALE"])
    b9["certificates"][0]["M_int"][0][0] -= d0
    new_num = Fraction(int(b9["certificates"][0]["bound_num"]), int(b9["certificates"][0]["bound_den"])) - 1
    b9["certificates"][0]["bound_num"] = str(new_num.numerator)
    b9["certificates"][0]["bound_den"] = str(new_num.denominator)
    expect_fail("NC9_sub_tsirelson_quantum_violation", lambda: verify_bundle(b9))

    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        (tp / "x.txt").write_text("npa", encoding="utf-8")
        (tp / "SHA256SUMS.txt").write_text(("0" * 64) + "  x.txt\n", encoding="utf-8")
        expect_fail("NC10_manifest_sha_tamper", lambda: check_manifest(tp))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", default=None)
    ap.add_argument("--check-manifest", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    bundle_root = Path(__file__).resolve().parent.parent
    cert_path = Path(args.cert) if args.cert else (bundle_root / "data" / "npa_certs.json")
    bundle = json.loads(cert_path.read_text(encoding="utf-8"))

    res = verify_bundle(bundle)
    for k, info in res.items():
        print(
            f"CERT_OK {k}: dim={info['dim']} classes={info['n_classes']} "
            f"ub={info['exact_ub']} min_margin={info['min_margin']}"
        )

    if args.check_manifest:
        n = check_manifest(bundle_root)
        print(f"MANIFEST_OK entries={n}")

    if args.self_test:
        run_self_test(bundle)
        print("SELF_TEST_OK 10/10 negative controls rejected")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
