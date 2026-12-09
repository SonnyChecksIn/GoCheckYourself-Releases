#!/usr/bin/env python3
"""
Exact FLINT HNF/SNF verifier for preregistered predictions E1-E5 (Hodge v4).

Key v4 repairs over v3:
- Zero assert statements (uses require() everywhere, safe under python -O).
- Zero floating-point arithmetic (even timings use integer nanoseconds/ms).
- All paths resolved relative to Path(__file__).resolve().parent.
- Verifies PREREG-EXTINCTION-PREDICTIONS.md SHA-256 BEFORE AND AFTER execution.
- E1 & E2: explicitly verifies source cyclicity T(L_d) == {2: 1} before testing
  doubling via exact FLINT HNF membership (H_aug == H, zero F2 shortcut).
- E3: full exact FLINT SNF scan on d in [121, 200] (Kubert-Sinnott, rank equality,
  zero odd-prime or 4-torsion).
- E4: tests BOTH restricted falsification scope (d in [33, 60], k in {2..6})
  AND full preregistered scope (d in [33, 95], k in {2..5}) using exact FLINT
  HNF membership (H_aug == H, never uncertified F2 membership).
- E5: verifies T(L_2) = T(L_3) = {}, extracts full certified torsion bases on
  ALL FOUR maximal proper divisors {60, 132, 220, 330} of 660, verifies each
  basis collapses T(L_q) -> {}, computes exact FLINT HNF/SNF of L_660 before
  and after adjoining all proper-divisor lifts to certify exact P_660, extracts
  an explicit primitive class representative u_prim with upper certificate
  2*u_prim in L_660 and lower F2 dual vanishing on L_660 + all source lifts,
  and writes p660_exact_certificates.json.
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write(
        "Direct execution refused (B13-R10.1): run 'python3 -B -O -I -S verify.py' from the package root instead.\n"
    )
    raise SystemExit(2)

import collections
import hashlib
import json
import math
import time
from pathlib import Path
import flint

PREREG_FILENAME = "PREREG-EXTINCTION-PREDICTIONS.md"
PREREG_SHA256_FILENAME = "PREREG-EXTINCTION-PREDICTIONS.sha256"
PREREG_EXPECTED_SHA256 = (
    "f64cce688f8ef26fdeb3fc975aaf37bcd1b8d39a22ceff31471c7e4bdaba81b2"
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def fmt_ms(dt_ns: int) -> str:
    ms = dt_ns // 1_000_000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def verify_prereg_sha256(root: Path, phase: str) -> str:
    prereg_path = root / PREREG_FILENAME
    sha_path = root / PREREG_SHA256_FILENAME
    require(prereg_path.is_file(), f"Missing {PREREG_FILENAME}")
    require(sha_path.is_file(), f"Missing {PREREG_SHA256_FILENAME}")
    actual = hashlib.sha256(prereg_path.read_bytes()).hexdigest()
    require(
        actual == PREREG_EXPECTED_SHA256,
        f"PREREG SHA-256 mismatch ({phase}): got {actual}, expected {PREREG_EXPECTED_SHA256}",
    )
    sha_text = sha_path.read_text(encoding="utf-8").strip()
    parts = sha_text.split()
    require(
        len(parts) == 2 and parts[0] == PREREG_EXPECTED_SHA256 and parts[1] == PREREG_FILENAME,
        f"Malformed {PREREG_SHA256_FILENAME}: {sha_text!r}",
    )
    print(f"[PASS] PREREG SHA-256 verified ({phase}): {actual}", flush=True)
    return actual


def prime_factors(n: int) -> list[int]:
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def exact_s_tilde_d_gens(d: int) -> list[tuple[int, ...]]:
    gens = []
    for sub_d in range(2, d + 1):
        if d % sub_d != 0:
            continue
        scale = d // sub_d
        for i in range(1, (sub_d + 1) // 2):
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


def enumerate_grade2_hodge(d: int) -> list[tuple[int, ...]]:
    units = [t for t in range(1, d // 2 + 1) if math.gcd(t, d) == 1]
    res, tgt = [], 2 * d
    for a in range(1, d // 2 + 1):
        for b in range(a, d - a):
            if a + b == d:
                continue
            rem = tgt - a - b
            for c in range(max(b, rem - (d - 1)), rem // 2 + 1):
                e = rem - c
                if e <= c - 1 or e >= d:
                    continue
                if (
                    a + c == d
                    or a + e == d
                    or b + c == d
                    or b + e == d
                    or c + e == d
                ):
                    continue
                if all(
                    ((t * a) % d) + ((t * b) % d) + ((t * c) % d) + ((t * e) % d) == tgt
                    for t in units[1:]
                ):
                    res.append((a, b, c, e))
    return res


def to_vec(tup: tuple[int, ...], d: int) -> list[int]:
    v = [0] * (d - 1)
    for x in tup:
        v[x - 1] += 1
    return v


def lift_vec(v: list[int], sub_d: int, D: int) -> list[int]:
    require(D % sub_d == 0, f"sub_d={sub_d} does not divide D={D}")
    require(len(v) == sub_d - 1, f"Vector length {len(v)} != {sub_d - 1}")
    mult = D // sub_d
    out = [0] * (D - 1)
    for j, c in enumerate(v):
        if c:
            out[mult * (j + 1) - 1] = c
    return out


def chunked_hnf(rows: list[list[int]], d: int, chunk: int = 250) -> list[list[int]]:
    if not rows:
        return []
    uniq = list(dict.fromkeys(tuple(r) for r in rows))
    cur: list[list[int]] = []
    for i in range(0, len(uniq), chunk):
        mat = flint.fmpz_mat(cur + [list(r) for r in uniq[i : i + chunk]]).hnf()
        cur = [
            [int(mat[r, c]) for c in range(d - 1)]
            for r in range(mat.nrows())
            if any(int(mat[r, c]) for c in range(d - 1))
        ]
    return cur


def snf_torsion_of_hnf(nz_rows: list[list[int]]) -> dict[int, int]:
    if not nz_rows:
        return {}
    S = flint.fmpz_mat(nz_rows).snf()
    diag = [int(S[i, i]) for i in range(min(S.nrows(), S.ncols()))]
    return dict(sorted(collections.Counter(x for x in diag if x > 1).items()))


def hnf_contains(H_rows: list[list[int]], v: list[int], d: int) -> bool:
    H_aug = flint.fmpz_mat(H_rows + [v]).hnf()
    nz = [
        [int(H_aug[i, j]) for j in range(d - 1)]
        for i in range(H_aug.nrows())
        if any(int(H_aug[i, j]) for j in range(d - 1))
    ]
    return nz == H_rows


def extract_full_2tors_basis(H_rows: list[list[int]], d: int) -> list[list[int]]:
    """
    Given HNF rows of a lattice L with T(L) = (Z/2)^t, extract t independent
    vectors v_1..v_t in L^sat with 2*v_i in L that form a full basis of T(L).
    """
    r0 = len(H_rows)
    basis: dict[int, tuple[int, int]] = {}
    out: list[list[int]] = []
    for i, r in enumerate(H_rows):
        x = 0
        for j, val in enumerate(r):
            if val & 1:
                x |= 1 << j
        comb = 1 << i
        while x:
            b = x.bit_length() - 1
            if b in basis:
                bx, bcomb = basis[b]
                x ^= bx
                comb ^= bcomb
            else:
                basis[b] = (x, comb)
                break
        if x == 0:
            w = [0] * (d - 1)
            for k in range(r0):
                if (comb >> k) & 1:
                    for j in range(d - 1):
                        w[j] += H_rows[k][j]
            require(all(val % 2 == 0 for val in w), f"Odd parity in kernel sum at d={d}")
            out.append([val // 2 for val in w])
    return out


def compute_f2_dual(
    zero_vecs: list[list[int]], target_vec: list[int], d: int
) -> list[int]:
    """
    Compute a 1-based list of indices phi in {1..d-1} such that
    phi . z == 0 (mod 2) for all z in zero_vecs, and phi . target_vec == 1 (mod 2).
    """
    n = d - 1
    # Build RREF over F2 using bitmasks (bit j corresponds to coordinate j, 0-based)
    piv_row: dict[int, int] = {}
    for v in zero_vecs:
        m = 0
        for j, c in enumerate(v):
            if c & 1:
                m |= 1 << j
        while m:
            p = m.bit_length() - 1
            if p in piv_row:
                m ^= piv_row[p]
            else:
                # Eliminate bit p from all existing pivot rows to keep RREF
                for ep in list(piv_row.keys()):
                    if (piv_row[ep] >> p) & 1:
                        piv_row[ep] ^= m
                # Eliminate existing pivots from m
                for ep, erow in piv_row.items():
                    if ep != p and ((m >> ep) & 1):
                        m ^= erow
                piv_row[p] = m
                break

    # Reduce target_vec against RREF
    tm = 0
    for j, c in enumerate(target_vec):
        if c & 1:
            tm |= 1 << j
    for p, row in piv_row.items():
        if (tm >> p) & 1:
            tm ^= row
    require(tm != 0, f"Target vector lies in F2 span of zero_vecs at d={d}")

    # Pick lowest non-pivot bit j_star set in reduced target
    j_star = (tm & -tm).bit_length() - 1
    require(j_star not in piv_row, "Selected bit is unexpectedly a pivot")
    phi_ones = {j_star}
    for p, row in piv_row.items():
        if (row >> j_star) & 1:
            phi_ones.add(p)
    result = sorted(j + 1 for j in phi_ones)
    # Self-verify
    for z in zero_vecs:
        parity = 0
        for idx in result:
            parity ^= z[idx - 1] & 1
        require(parity == 0, f"Computed dual does not vanish on zero_vec at d={d}")
    t_par = 0
    for idx in result:
        t_par ^= target_vec[idx - 1] & 1
    require(t_par == 1, f"Computed dual does not evaluate to 1 on target at d={d}")
    return result


def solve_mod_D(W_cols: list[list[int]], y0: list[int], D: int) -> list[int]:
    """
    Solve sum_{j=0}^{k-1} a_j * W_cols[j][i] == y0[i] (mod D) for all i,
    using exact integer Euclidean Hermite reduction mod D.
    """
    k = len(W_cols)
    m = len(y0)
    active = [
        i
        for i in range(m)
        if (y0[i] % D) != 0 or any((W_cols[j][i] % D) != 0 for j in range(k))
    ]
    if not active:
        return [0] * k
    ma = len(active)
    rows: list[list[list[int]]] = []
    for j in range(k):
        rv = [W_cols[j][i] % D for i in active]
        cv = [0] * k
        cv[j] = 1
        rows.append([rv, cv])
    for idx in range(ma):
        rv = [0] * ma
        rv[idx] = D
        rows.append([rv, [0] * k])

    pivots: list[tuple[int, list[list[int]]]] = []
    for col in range(ma):
        while True:
            nz = [idx for idx in range(len(rows)) if rows[idx][0][col] != 0]
            if len(nz) <= 1:
                break
            p_idx = min(nz, key=lambda idx: abs(rows[idx][0][col]))
            if rows[p_idx][0][col] < 0:
                rows[p_idx][0] = [-x for x in rows[p_idx][0]]
                rows[p_idx][1] = [(-x) % D for x in rows[p_idx][1]]
            pv = rows[p_idx][0][col]
            for idx in nz:
                if idx == p_idx:
                    continue
                q = rows[idx][0][col] // pv
                rows[idx][0][col] -= q * rows[p_idx][0][col]
                for c in range(col + 1, ma):
                    rows[idx][0][c] = (rows[idx][0][c] - q * rows[p_idx][0][c]) % D
                for j in range(k):
                    rows[idx][1][j] = (rows[idx][1][j] - q * rows[p_idx][1][j]) % D
        nz = [idx for idx in range(len(rows)) if rows[idx][0][col] != 0]
        require(len(nz) == 1, f"Expected single pivot at col={col}, got {len(nz)}")
        p_row = rows.pop(nz[0])
        if p_row[0][col] < 0:
            p_row[0] = [-x for x in p_row[0]]
            p_row[1] = [(-x) % D for x in p_row[1]]
        pivots.append((col, p_row))

    rem = [y0[i] % D for i in active]
    a = [0] * k
    for col, (rv, cv) in pivots:
        g = rv[col]
        require(rem[col] % g == 0, f"Congruence unsolvable at active col={col}")
        q = rem[col] // g
        for c in range(col, ma):
            rem[c] = (rem[c] - q * rv[c]) % D
        for j in range(k):
            a[j] = (a[j] + q * cv[j]) % D
    require(all(x == 0 for x in rem), "Nonzero remainder after mod-D back-substitution")
    return [x - D if x > D // 2 else x for x in a]


def express_in_gens(
    gens: list[tuple[int, ...]],
    H_target: list[list[int]],
    target: list[int],
    d: int,
) -> list[list]:
    """
    Express `target` (which must lie in Z-span(gens)) as an exact integer
    linear combination [[coeff, list(gen_tuple)], ...] of generators in `gens`.
    """
    require(hnf_contains(H_target, target, d), f"Target not in lattice at d={d}")
    rk = len(H_target)
    uniq_gens = sorted(set(gens), key=lambda g: (len(g), g))
    uniq_vecs = [to_vec(g, d) for g in uniq_gens]

    # Pick a Q-basis of size rk using mod-P Gaussian elimination (try primes if needed)
    chosen_idx: list[int] = []
    piv_cols: list[int] = []
    for P in (1_000_000_007, 1_000_000_009, 998_244_353):
        basis_piv: dict[int, dict[int, int]] = {}
        chosen_idx = []
        piv_cols = []
        for idx, vec in enumerate(uniq_vecs):
            row = {j: val % P for j, val in enumerate(vec) if val % P != 0}
            while row:
                c = min(row.keys())
                if c in basis_piv:
                    piv_row = basis_piv[c]
                    factor = row[c]
                    for jc, jv in piv_row.items():
                        nv = (row.get(jc, 0) - factor * jv) % P
                        if nv:
                            row[jc] = nv
                        elif jc in row:
                            del row[jc]
                else:
                    inv = pow(row[c], P - 2, P)
                    basis_piv[c] = {jc: (jv * inv) % P for jc, jv in row.items()}
                    chosen_idx.append(idx)
                    piv_cols.append(c)
                    break
            if len(chosen_idx) == rk:
                break
        if len(chosen_idx) == rk:
            break
    require(len(chosen_idx) == rk, f"Could not extract Q-basis of rank {rk} at d={d}")
    piv_cols.sort()

    S0_vecs = [uniq_vecs[i] for i in chosen_idx]
    S0_gens = [uniq_gens[i] for i in chosen_idx]
    B_sq = flint.fmpz_mat([[S0_vecs[j][c] for j in range(rk)] for c in piv_cols])
    rhs_t = flint.fmpz_mat([[target[c]] for c in piv_cols])
    x0_q = B_sq.solve(rhs_t)
    x0 = [(int(x0_q[i, 0].p), int(x0_q[i, 0].q)) for i in range(rk)]

    if all(den == 1 for _, den in x0):
        terms = [[num, list(S0_gens[i])] for i, (num, _) in enumerate(x0) if num != 0]
    else:
        chosen_set = set(chosen_idx)
        rem_idx = [idx for idx in range(len(uniq_vecs)) if idx not in chosen_set]
        # Solve B_sq * U = E_piv in one shot to find generators with fractional coords
        rhs_rem = flint.fmpz_mat(
            [[uniq_vecs[idx][c] for idx in rem_idx] for c in piv_cols]
        )
        U_rem = B_sq.solve(rhs_rem)
        # Filter to generators whose rational representation in S0 is non-integral
        frac_candidates: list[tuple[int, list[tuple[int, int]]]] = []
        for col_j, idx in enumerate(rem_idx):
            u_col = [(int(U_rem[i, col_j].p), int(U_rem[i, col_j].q)) for i in range(rk)]
            if any(den != 1 for _, den in u_col):
                frac_candidates.append((idx, u_col))

        # Greedily select extra generators until S0 + extras contains target
        H_S = chunked_hnf(S0_vecs, d)
        extra_idx: list[int] = []
        extra_u: list[list[tuple[int, int]]] = []
        for idx, u_col in frac_candidates:
            vec = uniq_vecs[idx]
            if not hnf_contains(H_S, vec, d):
                extra_idx.append(idx)
                extra_u.append(u_col)
                H_S = chunked_hnf(H_S + [vec], d)
                if hnf_contains(H_S, target, d):
                    break
        require(
            hnf_contains(H_S, target, d),
            f"Selected extra generators still do not span target at d={d}",
        )

        D = 1
        for _, den in x0:
            D = math.lcm(D, den)
        for u_col in extra_u:
            for _, den in u_col:
                D = math.lcm(D, den)
        y0 = [num * (D // den) for num, den in x0]
        W_cols = [[num * (D // den) for num, den in u_col] for u_col in extra_u]
        a = solve_mod_D(W_cols, y0, D)

        c0: list[int] = []
        for i in range(rk):
            val = y0[i] - sum(a[j] * W_cols[j][i] for j in range(len(extra_idx)))
            require(val % D == 0, f"Exact integer division failed at i={i}, d={d}")
            c0.append(val // D)

        terms = []
        for i, c in enumerate(c0):
            if c != 0:
                terms.append([c, list(S0_gens[i])])
        for j, c in enumerate(a):
            if c != 0:
                terms.append([c, list(uniq_gens[extra_idx[j]])])

    # Self-verify exact integer equality across all d - 1 coordinates
    acc = [0] * (d - 1)
    gens_set = set(uniq_gens)
    for coeff, tup in terms:
        t = tuple(tup)
        require(isinstance(coeff, int) and t in gens_set, f"Invalid term {tup} at d={d}")
        for x in t:
            acc[x - 1] += coeff
    require(acc == target, f"Generator combination sum != target at d={d}")
    return terms


def main() -> None:
    root = Path(__file__).resolve().parent
    t_total = time.monotonic_ns()
    verify_prereg_sha256(root, "pre-run")

    # Caches:
    # hnf_cache[d] = HNF rows of L_d (exact, no SNF needed for HNF membership)
    # snf_cache[d] = (rk_s, nu_s, rk_a, nu_a, H_a)
    hnf_cache: dict[int, list[list[int]]] = {}
    snf_cache: dict[int, tuple[int, dict[int, int], int, dict[int, int], list[list[int]]]] = {}

    def get_hnf_L(d: int) -> list[list[int]]:
        if d not in hnf_cache:
            if d in snf_cache:
                hnf_cache[d] = snf_cache[d][4]
            else:
                gens = exact_s_tilde_d_gens(d) + enumerate_grade2_hodge(d)
                hnf_cache[d] = chunked_hnf([to_vec(g, d) for g in gens], d)
        return hnf_cache[d]

    def get_snf_both(d: int):
        if d not in snf_cache:
            vs = [to_vec(g, d) for g in exact_s_tilde_d_gens(d)]
            vb = [to_vec(g, d) for g in enumerate_grade2_hodge(d)]
            H_s = chunked_hnf(vs, d)
            nu_s = snf_torsion_of_hnf(H_s)
            H_a = chunked_hnf(H_s + vb, d)
            nu_a = snf_torsion_of_hnf(H_a)
            snf_cache[d] = (len(H_s), nu_s, len(H_a), nu_a, H_a)
            hnf_cache[d] = H_a
        return snf_cache[d]

    # =========================================================================
    # TEST E1: DOUBLING SURVIVAL FOR 3p (with explicit source cyclicity & HNF)
    # =========================================================================
    t_e1 = time.monotonic_ns()
    print("\n=== TEST E1: DOUBLING SURVIVAL FOR 3p (EXACT HNF + CYCLICITY CHECK) ===", flush=True)
    e1_rows = []
    for p in (11, 13, 17, 19, 23, 29, 31, 37):
        d = 3 * p
        rk_s, nu_s, rk_a, nu_a, H_a = get_snf_both(d)
        require(rk_s == rk_a, f"E1 rank mismatch at d={d}")
        require(nu_a == {2: 1}, f"E1 source cyclicity failed at d={d}: T(L_d)={nu_a}")
        basis_d = extract_full_2tors_basis(H_a, d)
        require(len(basis_d) == 1, f"E1 expected 1 basis vector at d={d}")
        w = basis_d[0]
        require(not hnf_contains(H_a, w, d) and hnf_contains(H_a, [2 * x for x in w], d), f"E1 bad generator at d={d}")

        rk_s2, _, rk_a2, nu_2d, H_2d = get_snf_both(2 * d)
        require(rk_s2 == rk_a2, f"E1 rank mismatch at 2d={2 * d}")
        require(all(k == 2 for k in nu_2d), f"E1 non-2 torsion at 2d={2 * d}: {nu_2d}")
        lv = lift_vec(w, d, 2 * d)
        require(hnf_contains(H_2d, [2 * x for x in lv], 2 * d), f"E1 2*J_2(w) not in L_{2 * d}")
        extinguished = hnf_contains(H_2d, lv, 2 * d)
        if p in (11, 13):
            require(extinguished, f"E1 expected extinction for p={p}")
        else:
            require(not extinguished, f"E1 expected survival for p={p}")
        e1_rows.append((p, d, 2 * d, nu_a, nu_2d, extinguished))
        print(
            f"  p={p:2d} ({d:3d} -> {2 * d:3d}): T(L_d)={nu_a} (cyclic) T(L_2d)={nu_2d} "
            f"| HNF-extinguished={extinguished}",
            flush=True,
        )
    print(f"[PASS] E1 verified in {fmt_ms(time.monotonic_ns() - t_e1)} (all 4 preregistered p in {{23,29,31,37}} survive)", flush=True)

    # =========================================================================
    # TEST E2: DOUBLING SURVIVAL FOR 4p (with explicit source cyclicity & HNF)
    # =========================================================================
    t_e2 = time.monotonic_ns()
    print("\n=== TEST E2: DOUBLING SURVIVAL FOR 4p (EXACT HNF + CYCLICITY CHECK) ===", flush=True)
    for p in (11, 13, 17, 19):
        d = 4 * p
        rk_s, nu_s, rk_a, nu_a, H_a = get_snf_both(d)
        require(rk_s == rk_a, f"E2 rank mismatch at d={d}")
        require(nu_a == {2: 1}, f"E2 source cyclicity failed at d={d}: T(L_d)={nu_a}")
        basis_d = extract_full_2tors_basis(H_a, d)
        require(len(basis_d) == 1, f"E2 expected 1 basis vector at d={d}")
        w = basis_d[0]
        require(not hnf_contains(H_a, w, d) and hnf_contains(H_a, [2 * x for x in w], d), f"E2 bad generator at d={d}")

        rk_s2, _, rk_a2, nu_2d, H_2d = get_snf_both(2 * d)
        require(rk_s2 == rk_a2, f"E2 rank mismatch at 2d={2 * d}")
        require(all(k == 2 for k in nu_2d), f"E2 non-2 torsion at 2d={2 * d}: {nu_2d}")
        lv = lift_vec(w, d, 2 * d)
        require(hnf_contains(H_2d, [2 * x for x in lv], 2 * d), f"E2 2*J_2(w) not in L_{2 * d}")
        extinguished = hnf_contains(H_2d, lv, 2 * d)
        require(not extinguished, f"E2 expected survival for p={p}")
        print(
            f"  p={p:2d} ({d:3d} -> {2 * d:3d}): T(L_d)={nu_a} (cyclic) T(L_2d)={nu_2d} "
            f"| HNF-extinguished={extinguished}",
            flush=True,
        )
    print(f"[PASS] E2 verified in {fmt_ms(time.monotonic_ns() - t_e2)} (all 4 preregistered p in {{11,13,17,19}} survive)", flush=True)

    # =========================================================================
    # TEST E3: FULL SCAN d in [121, 200]
    # =========================================================================
    t_e3 = time.monotonic_ns()
    print("\n=== TEST E3: FULL SCAN d in [121, 200] ===", flush=True)
    ks_bad, rk_bad, non2_bad = [], [], []
    tors_hist: collections.Counter = collections.Counter()
    for d in range(121, 201):
        rk_s, nu_s, rk_a, nu_a, _ = get_snf_both(d)
        g = len(prime_factors(d)) - (1 if d % 4 == 2 else 0)
        pred_exp = (2 ** (g - 1) - 1) if g >= 1 else 0
        pred_nu = {2: pred_exp} if pred_exp > 0 else {}
        if nu_s != pred_nu:
            ks_bad.append((d, pred_nu, nu_s))
        if rk_s != rk_a:
            rk_bad.append((d, rk_s, rk_a))
        if any(x != 2 for x in nu_s) or any(x != 2 for x in nu_a):
            non2_bad.append((d, nu_s, nu_a))
        tors_hist[tuple(sorted(nu_a.items()))] += 1
    require(ks_bad == [], f"E3 KS mismatches: {ks_bad[:5]}")
    require(rk_bad == [], f"E3 rk mismatches: {rk_bad[:5]}")
    require(non2_bad == [], f"E3 non-2 torsion: {non2_bad[:5]}")
    print(
        f"[PASS] E3 d=121..200 ({fmt_ms(time.monotonic_ns() - t_e3)}): "
        f"KS_mismatches=0, rk_mismatches=0, non2_torsion=0 | dist={dict(tors_hist)}",
        flush=True,
    )

    # =========================================================================
    # TEST E4: EXACT HNF MEMBERSHIP ON BOTH RESTRICTED [33,60] AND FULL [33,95]
    # =========================================================================
    t_e4 = time.monotonic_ns()
    print("\n=== TEST E4: EXACT HNF EXTINCTION SCAN (RESTRICTED d=33..60 k=2..6 & FULL d=33..95 k=2..5) ===", flush=True)
    e4_restricted_comp_only = []
    e4_full_comp_only = []
    e4_surviving_33_60 = []
    e4_surviving_33_95 = []
    e4_noncyclic_33_95 = []

    for d in range(33, 96):
        rk_s, _, rk_a, nu_a, H_a = get_snf_both(d)
        require(rk_s == rk_a, f"E4 rank mismatch at d={d}")
        require(all(x == 2 for x in nu_a), f"E4 non-2 torsion at d={d}: {nu_a}")
        if not nu_a:
            continue
        basis_d = extract_full_2tors_basis(H_a, d)
        require(len(basis_d) == nu_a[2], f"E4 basis length mismatch at d={d}")
        if nu_a != {2: 1}:
            e4_noncyclic_33_95.append((d, nu_a))
        e4_surviving_33_95.append(d)
        if d <= 60:
            e4_surviving_33_60.append(d)

        ks_to_test = (2, 3, 4, 5, 6) if d <= 60 else (2, 3, 4, 5)
        for gen_idx, w in enumerate(basis_d):
            require(
                not hnf_contains(H_a, w, d) and hnf_contains(H_a, [2 * x for x in w], d),
                f"E4 invalid torsion generator at d={d}[{gen_idx}]",
            )
            ext: dict[int, bool] = {}
            for k in ks_to_test:
                D = k * d
                H_D = get_hnf_L(D)
                lv = lift_vec(w, d, D)
                require(
                    hnf_contains(H_D, [2 * x for x in lv], D),
                    f"E4 2*J_{k}(w) not in L_{D} for d={d}",
                )
                ext[k] = hnf_contains(H_D, lv, D)
            # Check composite-only extinctions
            if ext[4] and not ext[2]:
                e4_full_comp_only.append((d, gen_idx, 4, dict(ext)))
                if d <= 60:
                    e4_restricted_comp_only.append((d, gen_idx, 4, dict(ext)))
            if d <= 60 and ext[6] and not (ext[2] or ext[3]):
                e4_restricted_comp_only.append((d, gen_idx, 6, dict(ext)))

            ext_set = sorted(k for k, v in ext.items() if v)
            scope_tag = "33..60 (k=2..6)" if d <= 60 else "61..95 (k=2..5)"
            print(
                f"  d={d:2d} [{scope_tag}] T(L_d)={nu_a} gen#{gen_idx} pf={prime_factors(d)}: "
                f"HNF-extinguished at k={ext_set}",
                flush=True,
            )

    print(
        f"[PASS] E4 exact HNF verified in {fmt_ms(time.monotonic_ns() - t_e4)}: "
        f"restricted [33,60] ({len(e4_surviving_33_60)} degrees, k=2..6) comp_only={e4_restricted_comp_only}; "
        f"full [33,95] ({len(e4_surviving_33_95)} degrees, k=2..5, noncyclic={e4_noncyclic_33_95}) comp_only={e4_full_comp_only}",
        flush=True,
    )

    # =========================================================================
    # TEST E5: EXACT P_660 FROM ALL FOUR MAXIMAL PROPER DIVISORS {60,132,220,330}
    # =========================================================================
    t_e5 = time.monotonic_ns()
    print("\n=== TEST E5: EXACT P_660 VIA MAXIMAL PROPER DIVISORS {60, 132, 220, 330} ===", flush=True)

    # 1. Explicit triviality at d = 2, 3
    small_trivial = {}
    for d_small in (2, 3):
        rk_s, nu_s, rk_a, nu_a, _ = get_snf_both(d_small)
        require(nu_s == {} and nu_a == {}, f"Non-trivial torsion at d={d_small}: {nu_s}, {nu_a}")
        small_trivial[str(d_small)] = {"rk_S": rk_s, "rk_L": rk_a, "T_L": {}}
        print(f"  [PASS] Triviality d={d_small}: rk(S)={rk_s}, rk(L)={rk_a}, T(L_{d_small})={{}}", flush=True)

    # 2. Full certified torsion bases on all four maximal proper divisors of 660
    max_divs = [60, 132, 220, 330]
    sources_cert = {}
    lifted_entries: list[tuple[int, int, list[int]]] = []

    for q in max_divs:
        tq = time.monotonic_ns()
        gens_q = exact_s_tilde_d_gens(q) + enumerate_grade2_hodge(q)
        rk_s, nu_s, rk_a, nu_a, H_q = get_snf_both(q)
        require(rk_s == rk_a, f"E5 rank mismatch at q={q}")
        require(all(x == 2 for x in nu_a), f"E5 non-2 torsion at q={q}: {nu_a}")
        dim_q = nu_a.get(2, 0)
        basis_q = extract_full_2tors_basis(H_q, q)
        require(len(basis_q) == dim_q, f"E5 basis size mismatch at q={q}")

        # Verify basis_q spans ALL of T(L_q) by adjoining it and checking T -> {}
        H_q_sat = chunked_hnf(H_q + basis_q, q)
        nu_q_sat = snf_torsion_of_hnf(H_q_sat)
        require(len(H_q_sat) == rk_a, f"E5 adjoining basis changed rank at q={q}")
        require(nu_q_sat == {}, f"E5 adjoining basis did not collapse T(L_{q}): {nu_q_sat}")

        basis_cert_list = []
        for idx, v in enumerate(basis_q):
            require(
                not hnf_contains(H_q, v, q) and hnf_contains(H_q, [2 * x for x in v], q),
                f"E5 invalid basis vector q={q}[{idx}]",
            )
            upper_terms = express_in_gens(gens_q, H_q, [2 * x for x in v], q)
            other_basis = [basis_q[j] for j in range(dim_q) if j != idx]
            dual_ones = compute_f2_dual(H_q + other_basis, v, q)
            basis_cert_list.append(
                {
                    "index": idx,
                    "vector": v,
                    "upper_cert_2v_in_Lq": upper_terms,
                    "upper_cert_num_terms": len(upper_terms),
                    "upper_cert_max_abs_coeff": max(abs(c) for c, _ in upper_terms),
                    "lower_cert_f2_dual_1based_ones": dual_ones,
                    "lower_cert_num_ones": len(dual_ones),
                }
            )
            lifted_entries.append((q, idx, lift_vec(v, q, 660)))

        sources_cert[str(q)] = {
            "d": q,
            "lift_multiplier": 660 // q,
            "rk_S": rk_s,
            "rk_L": rk_a,
            "T_L_invariant_factors": {str(k): v for k, v in nu_a.items()},
            "torsion_dim_f2": dim_q,
            "post_adjoin_rk": len(H_q_sat),
            "post_adjoin_T": {str(k): v for k, v in nu_q_sat.items()},
            "torsion_basis": basis_cert_list,
        }
        print(
            f"  [PASS] Source q={q:3d} (mult={660 // q:2d}): rk={rk_a}, T(L_q)={nu_a} "
            f"-> after adjoining {dim_q} basis vecs: T={nu_q_sat} ({fmt_ms(time.monotonic_ns() - tq)})",
            flush=True,
        )

    # 3. Exact FLINT HNF & SNF of L_660 BEFORE and AFTER adjoining ALL proper-divisor lifts
    t660 = time.monotonic_ns()
    gens_660_s = exact_s_tilde_d_gens(660)
    gens_660_b = enumerate_grade2_hodge(660)
    gens_660 = gens_660_s + gens_660_b
    H_660_s = chunked_hnf([to_vec(g, 660) for g in gens_660_s], 660, chunk=300)
    nu_660_s = snf_torsion_of_hnf(H_660_s)
    H_660 = chunked_hnf(H_660_s + [to_vec(g, 660) for g in gens_660_b], 660, chunk=300)
    nu_660 = snf_torsion_of_hnf(H_660)
    require(len(H_660_s) == len(H_660) == 579, f"Unexpected rank at 660: S={len(H_660_s)}, L={len(H_660)}")
    require(nu_660_s == {2: 7}, f"Unexpected T(S_660): {nu_660_s}")
    require(nu_660 == {2: 3}, f"Unexpected T(L_660): {nu_660}")
    print(
        f"  [PASS] Target d=660 exact SNF: rk(S)=rk(L)=579, T(S_660)={nu_660_s}, T(L_660)={nu_660} "
        f"({fmt_ms(time.monotonic_ns() - t660)})",
        flush=True,
    )

    # Check each individual lifted source basis vector at d=660 via exact HNF
    lift_audit = []
    all_lifted_vecs: list[list[int]] = []
    for q, idx, lv in lifted_entries:
        require(hnf_contains(H_660, [2 * x for x in lv], 660), f"2 * J_{660 // q}(v_{q}[{idx}]) not in L_660")
        in_L660 = hnf_contains(H_660, lv, 660)
        lift_audit.append(
            {
                "source_q": q,
                "source_basis_index": idx,
                "multiplier": 660 // q,
                "extinguished_in_L660": in_L660,
            }
        )
        all_lifted_vecs.append(lv)
        print(
            f"    Lift q={q:3d}[{idx}] via J_{660 // q:2d}: 2*lv in L_660 = True, lv in L_660 (extinguished) = {in_L660}",
            flush=True,
        )

    # Adjoin ALL lifted source basis vectors to H_660 -> L_660^inh
    t_inh = time.monotonic_ns()
    H_660_inh = chunked_hnf(H_660 + all_lifted_vecs, 660, chunk=300)
    nu_660_inh = snf_torsion_of_hnf(H_660_inh)
    require(len(H_660_inh) == 579, f"Adjoining proper-divisor lifts changed rank: {len(H_660_inh)}")
    require(nu_660_inh == {2: 1}, f"Expected P_660 == {{2: 1}}, got {nu_660_inh}")
    print(
        f"  [PASS] L_660 + sum_{{q in {{60,132,220,330}}}} im(J_{{660/q}}): "
        f"rk={len(H_660_inh)}, exact SNF torsion P_660 = {nu_660_inh} ({fmt_ms(time.monotonic_ns() - t_inh)})",
        flush=True,
    )

    # Extract explicit representative u_prim of the unique nonzero class in P_660
    t_prim = time.monotonic_ns()
    prim_basis = extract_full_2tors_basis(H_660_inh, 660)
    require(len(prim_basis) == 1, f"Expected 1 primitive basis vector in P_660, got {len(prim_basis)}")
    u_prim = prim_basis[0]
    require(hnf_contains(H_660, [2 * x for x in u_prim], 660), "2 * u_prim not in L_660")
    require(not hnf_contains(H_660_inh, u_prim, 660), "u_prim unexpectedly lies in L_660^inh")

    # Verify adjoining u_prim collapses P_660 -> {}
    H_660_sat = chunked_hnf(H_660_inh + [u_prim], 660, chunk=300)
    nu_660_sat = snf_torsion_of_hnf(H_660_sat)
    require(len(H_660_sat) == 579 and nu_660_sat == {}, f"Adjoining u_prim failed to saturate L_660: {nu_660_sat}")

    # Upper cert: exact integer linear combination of L_660 generators summing to 2 * u_prim
    upper_2u = express_in_gens(gens_660, H_660, [2 * x for x in u_prim], 660)
    # Lower cert: explicit F2 dual vanishing on L_660 + ALL lifted source basis vectors and == 1 on u_prim
    phi_prim = compute_f2_dual(H_660 + all_lifted_vecs, u_prim, 660)
    print(
        f"  [PASS] u_prim certified: 2*u_prim = sum of {len(upper_2u)} L_660 gens "
        f"(max |c|={max(abs(c) for c, _ in upper_2u)}), phi_prim has {len(phi_prim)} ones, "
        f"post-adjoin T={nu_660_sat} ({fmt_ms(time.monotonic_ns() - t_prim)})",
        flush=True,
    )

    # Write p660_exact_certificates.json
    cert_obj = {
        "schema_version": "hodge-v4-p660-exact-1",
        "target_d": 660,
        "maximal_proper_divisors": max_divs,
        "small_degree_triviality": small_trivial,
        "sources": sources_cert,
        "lift_audit_in_L660": lift_audit,
        "target_L660": {
            "rk_S": len(H_660_s),
            "T_S_invariant_factors": {str(k): v for k, v in nu_660_s.items()},
            "rk_L": len(H_660),
            "T_L_invariant_factors": {str(k): v for k, v in nu_660.items()},
            "rk_after_proper_divisor_lifts": len(H_660_inh),
            "T_after_proper_divisor_lifts_P660": {str(k): v for k, v in nu_660_inh.items()},
            "inherited_subspace_dim_f2": nu_660[2] - nu_660_inh.get(2, 0),
            "primitive_quotient_P660_dim_f2": nu_660_inh.get(2, 0),
            "rk_after_adjoining_u_prim": len(H_660_sat),
            "T_after_adjoining_u_prim": {str(k): v for k, v in nu_660_sat.items()},
        },
        "primitive_class_P660": {
            "u_prim_vector": u_prim,
            "u_prim_nonzero_entries": [[j + 1, c] for j, c in enumerate(u_prim) if c != 0],
            "upper_cert_2u_in_L660": upper_2u,
            "upper_cert_num_terms": len(upper_2u),
            "upper_cert_max_abs_coeff": max(abs(c) for c, _ in upper_2u),
            "lower_cert_f2_dual_1based_ones": phi_prim,
            "lower_cert_num_ones": len(phi_prim),
        },
    }
    out_path = root / "p660_exact_certificates.json"
    out_path.write_text(json.dumps(cert_obj, indent=2) + "\n", encoding="utf-8")
    print(f"[PASS] Wrote {out_path.name} ({out_path.stat().st_size} bytes)", flush=True)
    print(f"[PASS] E5 verified in {fmt_ms(time.monotonic_ns() - t_e5)}", flush=True)

    # Final post-run PREREG SHA-256 verification
    verify_prereg_sha256(root, "post-run")
    print(f"\nALL_E1_E5_EXACT_V4_CHECKS_PASS (total {fmt_ms(time.monotonic_ns() - t_total)})", flush=True)
