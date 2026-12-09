#!/usr/bin/env python3
"""Standalone pure-stdlib zero-float verifier for gcy_zk_poseidon2_audit_v3.

Independently checks (with zero third-party packages and zero floats):
  1. Exact 6 expected upstream-pinned instance names (BabyBear, KoalaBear, Goldilocks t=8/12, BN254 t=3/4).
  2. Exact S-box permutation bijection gcd(d, p-1) = 1 via Bezout identity.
  3. Exact internal matrix M_I = J + diag(mu) mod p reconstruction.
  4. Exact Cayley-Hamilton check chi_{M_I}(M_I) == 0 mod p and chi_{M_sub}(M_sub) == 0 mod p.
  5. Exact polynomial factorization check: product(chi_factors_Fp) == chi_{M_I} mod p and
     Rabin irreducibility of every factor in F_p[X], plus square-freeness and GRS gcd == 1.
  6. Exact Krylov matrix K(M_I, e_0) full rank == t via Gaussian elimination mod p.
  7. Pure-integer round-degree arithmetic check via bit-bracketing 2^(m-1) <= d^(1000*(R_F+R_P)) <= 2^(m+1).
  8. Exact MDS branch number = dim + 1 AND pinned upstream external matrix match (MDSMat4 vs M4 vs circ3).
  9. Verification of constructive weak-diagonal GRS witness (eigenvector in e_0^perp + Krylov rank < t).
 10. Manifest SHA256SUMS.txt 1-to-1 check (--check-manifest) and 12/12 negative controls (--self-test).
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import itertools
import json
import math
import tempfile
from pathlib import Path

EXPECTED_NAMES = {
    "BabyBear_t16_d7",
    "KoalaBear_t16_d3",
    "Goldilocks_t8_d7",
    "Goldilocks_t12_d7",
    "BN254_t3_d5",
    "BN254_t4_d5",
}


MDS_MAT4_PLONKY3 = [
    [2, 3, 1, 1],
    [1, 2, 3, 1],
    [1, 1, 2, 3],
    [3, 1, 1, 2],
]
CIRC3_BN254 = [
    [2, 1, 1],
    [1, 2, 1],
    [1, 1, 2],
]
M4_HORIZEN = [
    [5, 7, 1, 3],
    [4, 6, 1, 1],
    [1, 3, 5, 7],
    [1, 1, 4, 6],
]
EXPECTED_EXTERNAL_MATRICES = {
    "BabyBear_t16_d7": MDS_MAT4_PLONKY3,
    "KoalaBear_t16_d3": MDS_MAT4_PLONKY3,
    "Goldilocks_t8_d7": MDS_MAT4_PLONKY3,
    "Goldilocks_t12_d7": MDS_MAT4_PLONKY3,
    "BN254_t3_d5": CIRC3_BN254,
    "BN254_t4_d5": M4_HORIZEN,
}


def parse_scaled_1000(val: str | int) -> int:
    s = str(val).strip()
    if "." not in s:
        return int(s) * 1000
    whole, frac = s.split(".", 1)
    padded = (frac + "0000")[:4]
    base = int(whole) * 1000 + int(padded[:3])
    if int(padded[3]) >= 5:
        base += 1
    return base


def mod_mat_mul(A: list[list[int]], B: list[list[int]], p: int) -> list[list[int]]:
    n, m, k_len = len(A), len(B[0]), len(B)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        for k in range(k_len):
            aik = A[i][k]
            if aik:
                for j in range(m):
                    out[i][j] = (out[i][j] + aik * B[k][j]) % p
    return out


def mod_mat_vec(A: list[list[int]], v: list[int], p: int) -> list[int]:
    return [sum(row[j] * v[j] for j in range(len(v))) % p for row in A]


def mat_eval_poly(coeffs: list[int], A: list[list[int]], p: int) -> list[list[int]]:
    """Evaluate sum_k coeffs[k] * A^k mod p via Horner's rule."""
    t = len(A)
    res = [[coeffs[-1] % p if i == j else 0 for j in range(t)] for i in range(t)]
    for k in range(len(coeffs) - 2, -1, -1):
        res = mod_mat_mul(res, A, p)
        ck = coeffs[k] % p
        for i in range(t):
            res[i][i] = (res[i][i] + ck) % p
    return res


def poly_trim(a: list[int], p: int) -> list[int]:
    b = [x % p for x in a]
    while b and b[-1] == 0:
        b.pop()
    return b


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_deriv(a: list[int], p: int) -> list[int]:
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def poly_rem(a: list[int], b: list[int], p: int) -> list[int]:
    r = poly_trim(a, p)
    b = poly_trim(b, p)
    if not b:
        raise ZeroDivisionError("Zero polynomial divisor")
    db = len(b) - 1
    inv_lc = pow(b[-1], -1, p)
    while len(r) - 1 >= db and r:
        shift = (len(r) - 1) - db
        fac = (r[-1] * inv_lc) % p
        for i in range(db + 1):
            r[shift + i] = (r[shift + i] - fac * b[i]) % p
        r = poly_trim(r, p)
    return r


def poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        a, b = b, poly_rem(a, b, p)
    if a:
        inv_lc = pow(a[-1], -1, p)
        a = [(x * inv_lc) % p for x in a]
    return a


def poly_pow_mod(base: list[int], exp: int, mod_p: list[int], p: int) -> list[int]:
    res = [1]
    cur = poly_rem(base, mod_p, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_rem(poly_mul(res, cur, p), mod_p, p)
        e >>= 1
        if e:
            cur = poly_rem(poly_mul(cur, cur, p), mod_p, p)
    return res


def prime_factors(n: int) -> list[int]:
    out = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        out.append(x)
    return out


def is_irreducible_mod_p(f: list[int], p: int) -> bool:
    """Rabin irreducibility test for monic polynomial f over F_p."""
    f = poly_trim(f, p)
    deg = len(f) - 1
    if deg <= 0 or f[-1] != 1:
        return False
    if deg == 1:
        return True
    x_poly = [0, 1]
    xp = x_poly
    saved: dict[int, list[int]] = {}
    qset = set(deg // q for q in prime_factors(deg))
    for k in range(1, deg + 1):
        xp = poly_pow_mod(xp, p, f, p)
        if k in qset:
            saved[k] = xp
    if xp != x_poly:
        return False
    for k, xpk in saved.items():
        g = poly_gcd(poly_trim([xpk[i] - (1 if i == 1 else 0) if i < len(xpk) else (-1 if i == 1 else 0) for i in range(max(len(xpk), 2))], p), f, p)
        if len(g) != 1 or g[0] != 1:
            return False
    return True


def mat_rank_and_det_mod_p(M: list[list[int]], p: int) -> tuple[int, int]:
    """Exact Gaussian elimination mod p returning (rank, det if square else 0)."""
    n = len(M)
    m = len(M[0]) if n else 0
    A = [[x % p for x in row] for row in M]
    det = 1
    r = 0
    for c in range(m):
        if r >= n:
            break
        piv = -1
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            if n == m:
                det = 0
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
            if n == m:
                det = (-det) % p
        pv = A[r][c]
        if n == m:
            det = (det * pv) % p
        inv_pv = pow(pv, -1, p)
        for i in range(r + 1, n):
            fac = (A[i][c] * inv_pv) % p
            if fac:
                for j in range(c, m):
                    A[i][j] = (A[i][j] - fac * A[r][j]) % p
        r += 1
    if n == m and r < n:
        det = 0
    return r, det


def verify_instance(inst: dict) -> dict:
    name = inst["name"]
    p = int(inst["p"])
    d = int(inst["d"])
    d_inv = int(inst["d_inv_mod_pm1"])
    t = int(inst["t"])
    r_f = int(inst["R_F"])
    r_p = int(inst["R_P"])

    src = inst.get("source")
    if not isinstance(src, dict) or not src.get("repo") or not src.get("commit"):
        raise ValueError(f"{name}: missing upstream source pin")

    # 1. S-box Bezout bijection check
    if math.gcd(d, p - 1) != 1 or (d * d_inv) % (p - 1) != 1 or not (0 < d_inv < p - 1):
        raise ValueError(f"{name}: invalid S-box inverse witness")

    # 2. Exact round-degree check without floats: scaled 1000-bit integer bracket
    if int(inst["total_rounds"]) != r_f + r_p:
        raise ValueError(f"{name}: total_rounds != R_F + R_P")
    deg_pow = pow(d, 1000 * (r_f + r_p))
    reported_scaled = parse_scaled_1000(inst["log2_round_degree"])
    if not ((1 << (reported_scaled - 1)) <= deg_pow <= (1 << (reported_scaled + 1))):
        raise ValueError(f"{name}: log2_round_degree out of exact integer bracket")

    # 3. Reconstruct M_I = J + diag(mu) mod p
    mu = [int(x) for x in inst["mu_diag"]]
    if len(mu) != t or len(set(mu[1:])) != t - 1:
        raise ValueError(f"{name}: mu_diag malformed or collides on inactive coordinates")
    expected_M_I = [[(1 + mu[i]) % p if i == j else 1 for j in range(t)] for i in range(t)]
    recorded_M_I = [[int(x) for x in row] for row in inst["M_I"]]
    if expected_M_I != recorded_M_I:
        raise ValueError(f"{name}: M_I != J + diag(mu) mod p")

    # 4. Verify charpoly chi(M_I) == 0 mod p (Cayley-Hamilton), trace & det
    chi = [int(x) % p for x in inst["chi_M_I_coeffs"]]
    if len(chi) != t + 1 or chi[-1] != 1:
        raise ValueError(f"{name}: charpoly not monic of degree t={t}")
    zmat = mat_eval_poly(chi, expected_M_I, p)
    if any(any(v != 0 for v in row) for row in zmat):
        raise ValueError(f"{name}: chi(M_I) != 0 mod p")

    trace_m = sum(expected_M_I[i][i] for i in range(t)) % p
    if (-chi[-2]) % p != trace_m:
        raise ValueError(f"{name}: charpoly trace mismatch")
    _, det_m = mat_rank_and_det_mod_p(expected_M_I, p)
    exp_c0 = ((-1 if t % 2 else 1) * det_m) % p
    if chi[0] != exp_c0:
        raise ValueError(f"{name}: charpoly constant term vs det(M_I) mismatch")

    # 5. Verify full irreducible factorization chi_factors_Fp * -> chi over F_p
    fac_list = inst.get("chi_factors_Fp")
    if not fac_list:
        raise ValueError(f"{name}: missing chi_factors_Fp")
    prod = [1]
    degs = []
    for fac_strs in fac_list:
        fac = [int(c) % p for c in fac_strs]
        if not is_irreducible_mod_p(fac, p):
            raise ValueError(f"{name}: factor {fac} is NOT monic irreducible over F_p")
        prod = poly_mul(prod, fac, p)
        degs.append(len(fac) - 1)
    if prod != chi or sorted(degs) != sorted(inst["factor_degrees_Fp"]):
        raise ValueError(f"{name}: chi_factors_Fp product/degree mismatch")

    # 6. Verify chi_sub(M_sub) == 0 mod p and exact monic degree t-1
    M_sub = [row[1:] for row in expected_M_I[1:]]
    chi_sub = [int(x) % p for x in inst["chi_M_sub_coeffs"]]
    if len(chi_sub) != t or chi_sub[-1] != 1:
        raise ValueError(f"{name}: chi_sub not monic of degree t-1")
    zsub = mat_eval_poly(chi_sub, M_sub, p)
    if any(any(v != 0 for v in row) for row in zsub):
        raise ValueError(f"{name}: chi_sub(M_sub) != 0 mod p")

    # 7. Square-freeness and GRS invariant-subspace coprimality in F_p[X]
    if poly_gcd(chi, poly_deriv(chi, p), p) != [1]:
        raise ValueError(f"{name}: charpoly is NOT square-free mod p")
    g_grs = poly_gcd(chi, chi_sub, p)
    if inst["grs_coprime"] and g_grs != [1]:
        raise ValueError(f"{name}: gcd(chi, chi_sub) != 1")

    # 8. Krylov matrix K(M_I, e_0) full rank & det mod p
    vec = [1 if i == 0 else 0 for i in range(t)]
    cols = []
    for _ in range(t):
        cols.append(vec)
        vec = mod_mat_vec(expected_M_I, vec, p)
    K_rows = [[cols[c][r] for c in range(t)] for r in range(t)]
    k_rank, k_det = mat_rank_and_det_mod_p(K_rows, p)
    if k_rank != t or k_det == 0 or str(k_det) != str(inst["krylov_det_mod_p"]):
        raise ValueError(f"{name}: Krylov full-rank check failed: rank={k_rank}, det={k_det}")

    # 9. External MDS matrix/block all-minor check (branch number == ke + 1)
    mds = inst.get("external_mds")
    if mds is not None:
        ke = int(mds["dim"])
        E = [[int(x) % p for x in row] for row in mds["matrix"]]
        cnt = 0
        for s in range(1, ke + 1):
            for rs in itertools.combinations(range(ke), s):
                for cs in itertools.combinations(range(ke), s):
                    sub = [[E[r][c] for c in cs] for r in rs]
                    _, dsub = mat_rank_and_det_mod_p(sub, p)
                    if dsub == 0:
                        raise ValueError(f"{name}: zero {s}x{s} minor in external MDS")
                    cnt += 1
        if cnt != int(mds["minors_checked"]) or int(mds["branch_number"]) != ke + 1:
            raise ValueError(f"{name}: MDS minor count mismatch")
        expected_ext = [[v % p for v in row] for row in EXPECTED_EXTERNAL_MATRICES[name]]
        if E != expected_ext:
            raise ValueError(f"{name}: external MDS matrix does not match pinned upstream matrix")

    return {"name": name, "t": t, "d": d, "krylov_rank": k_rank, "branch": mds["branch_number"] if mds else None}


def verify_weak_counterexample(w: dict) -> None:
    p = int(w["p"])
    t = int(w["t"])
    mu = [int(x) for x in w["mu_diag"]]
    M = [[(1 + mu[i]) % p if i == j else 1 for j in range(t)] for i in range(t)]
    if M != [[int(x) for x in row] for row in w["M_I_weak"]]:
        raise ValueError("Weak counterexample matrix mismatch")

    v = [int(x) % p for x in w["invariant_vector"]]
    lam = int(w["eigenvalue"]) % p
    if v[0] != 0 or not any(x != 0 for x in v):
        raise ValueError("Invariant vector must be nonzero in e_0^perp")
    Mv = mod_mat_vec(M, v, p)
    if Mv != [(lam * x) % p for x in v]:
        raise ValueError("Weak counterexample vector is NOT an eigenvector of M_I_weak")

    vec = [1 if i == 0 else 0 for i in range(t)]
    cols = []
    for _ in range(t):
        cols.append(vec); vec = mod_mat_vec(M, vec, p)
    K_rows = [[cols[c][r] for c in range(t)] for r in range(t)]
    rk, dt = mat_rank_and_det_mod_p(K_rows, p)
    if rk >= t or dt != 0 or rk != int(w["krylov_rank"]):
        raise ValueError(f"Expected collapsed Krylov rank < {t}, got {rk}")


def verify_bundle(bundle: dict) -> list[dict]:
    if bundle.get("schema") != "gcy_zk_poseidon2_audit_v3":
        raise ValueError(f"Bad schema: {bundle.get('schema')}")
    names = [inst.get("name") for inst in bundle.get("instances", [])]
    if set(names) != EXPECTED_NAMES or len(names) != len(EXPECTED_NAMES):
        raise ValueError(f"Unexpected instance set: {names}")
    out = [verify_instance(inst) for inst in bundle["instances"]]
    verify_weak_counterexample(bundle["weak_counterexample"])
    return out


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
        raise ValueError("SHA256SUMS file list mismatch")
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
        raise RuntimeError(f"Negative control FAILED to reject: {label}")

    b1 = copy.deepcopy(bundle)
    b1["instances"][0]["d"] = 3
    expect_fail("NC1_nonbijective_sbox_d3_babybear", lambda: verify_bundle(b1))

    b2 = copy.deepcopy(bundle)
    b2["instances"][0]["d_inv_mod_pm1"] = "1"
    expect_fail("NC2_wrong_bezout_inverse", lambda: verify_bundle(b2))

    b3 = copy.deepcopy(bundle)
    b3["instances"][0]["chi_M_I_coeffs"][0] = str((int(b3["instances"][0]["chi_M_I_coeffs"][0]) + 1) % int(b3["instances"][0]["p"]))
    expect_fail("NC3_corrupted_charpoly", lambda: verify_bundle(b3))

    b4 = copy.deepcopy(bundle)
    b4["instances"][0]["chi_M_sub_coeffs"][0] = str((int(b4["instances"][0]["chi_M_sub_coeffs"][0]) + 1) % int(b4["instances"][0]["p"]))
    expect_fail("NC4_corrupted_submatrix_charpoly", lambda: verify_bundle(b4))

    b5 = copy.deepcopy(bundle)
    b5["instances"][0]["krylov_det_mod_p"] = "0"
    expect_fail("NC5_zero_krylov_det", lambda: verify_bundle(b5))

    b6 = copy.deepcopy(bundle)
    b6["instances"][0]["mu_diag"][2] = b6["instances"][0]["mu_diag"][1]
    expect_fail("NC6_colliding_inactive_mu_rejected", lambda: verify_bundle(b6))

    b7 = copy.deepcopy(bundle)
    b7["instances"][0]["external_mds"]["matrix"][1] = list(b7["instances"][0]["external_mds"]["matrix"][0])
    expect_fail("NC7_broken_external_MDS_minor", lambda: verify_bundle(b7))

    b8 = copy.deepcopy(bundle)
    b8["instances"][0]["M_I"][0][1] = "2"
    expect_fail("NC8_tampered_M_I_entry", lambda: verify_bundle(b8))

    b9 = copy.deepcopy(bundle)
    b9["weak_counterexample"]["invariant_vector"][0] = "1"
    expect_fail("NC9_weak_vector_leaves_e0_perp", lambda: verify_bundle(b9))

    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        (tp / "k.txt").write_text("zk", encoding="utf-8")
        (tp / "SHA256SUMS.txt").write_text(("0" * 64) + "  k.txt\n", encoding="utf-8")
        expect_fail("NC10_manifest_sha_mismatch", lambda: check_manifest(tp))

    b11 = copy.deepcopy(bundle)
    b11["instances"][4]["chi_factors_Fp"] = [["1", "1"]]
    expect_fail("NC11_tampered_factor_list", lambda: verify_bundle(b11))

    b12 = copy.deepcopy(bundle)
    b12["instances"][0]["external_mds"]["matrix"] = [[str(x) for x in row] for row in M4_HORIZEN]
    expect_fail("NC12_wrong_plonky3_external_matrix", lambda: verify_bundle(b12))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", default=None)
    ap.add_argument("--check-manifest", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    bundle_root = Path(__file__).resolve().parent.parent
    cert_path = Path(args.cert) if args.cert else (bundle_root / "data" / "poseidon2_audit.json")
    bundle = json.loads(cert_path.read_text(encoding="utf-8"))

    res = verify_bundle(bundle)
    for r in res:
        print(f"CERT_OK {r['name']}: t={r['t']} d={r['d']} krylov={r['krylov_rank']}/{r['t']} branch={r['branch']}")
    print(f"WEAK_COUNTEREXAMPLE_VERIFIED krylov={bundle['weak_counterexample']['krylov_rank']}/16")

    if args.check_manifest:
        n = check_manifest(bundle_root)
        print(f"MANIFEST_OK entries={n}")

    if args.self_test:
        run_self_test(bundle)
        print("SELF_TEST_OK 12/12 negative controls rejected")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
