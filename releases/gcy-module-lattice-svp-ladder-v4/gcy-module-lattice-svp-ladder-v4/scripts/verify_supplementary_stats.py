#!/usr/bin/env python3
"""Independent live replay of all supplementary statistical, Burnside, ML-KEM-512, and T4 short-set claims.

Invoked as Step 7 in scripts/verify_ladder.sh (zero writes to bundle; passes temporary T4 certificates
through the unmodified C++17+GMP ladder_verify binary with --subset). Zero AST assert statements.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import statistics
import struct
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cross_check_ladder import load_cert, load_specs, gh_euclidean


def gs_cholesky(B: list[list[int]]) -> tuple[list[list[float]], list[float]]:
    d = len(B)
    bstar = [[float(x) for x in row] for row in B]
    mu = [[0.0] * d for _ in range(d)]
    norms = [0.0] * d
    for i in range(d):
        for j in range(i):
            dot = sum(bstar[i][c] * bstar[j][c] for c in range(d))
            cij = dot / norms[j]
            mu[i][j] = cij
            bstar[i] = [bstar[i][c] - cij * bstar[j][c] for c in range(d)]
        norms[i] = sum(v * v for v in bstar[i])
    return mu, norms


def enum_short_pairs_exact(B: list[list[int]], cut: int) -> list[tuple[list[int], int]]:
    """Pure-Python Fincke-Pohst enumeration on reduced basis B returning canonical +- pairs with 0 < norm2 <= cut."""
    d = len(B)
    mu, gso_n = gs_cholesky(B)
    # Conservative widening so fp64 GSO never misses an integer vector with norm2 <= cut
    cut_fp = float(cut) * 1.0005 + 1.0
    z = [0] * d
    pairs: dict[tuple[int, ...], int] = {}

    def rec(i: int, partial: float, all_zero: bool) -> None:
        if i < 0:
            v = [sum(z[r] * B[r][c] for r in range(d)) for c in range(d)]
            n2 = sum(c * c for c in v)
            if 0 < n2 <= cut:
                for c in v:
                    if c != 0:
                        if c < 0:
                            v = [-x for x in v]
                        break
                pairs[tuple(v)] = n2
            return
        rem = cut_fp - partial
        if rem < 0.0:
            return
        s = 0.0
        for j in range(i + 1, d):
            if z[j] != 0:
                s += z[j] * mu[j][i]
        m = int(math.floor(-s + 0.5))
        if all_zero:
            zi = 0
            while True:
                add = (zi + s) ** 2 * gso_n[i]
                if add > rem:
                    break
                z[i] = zi
                rec(i - 1, partial + add, zi == 0)
                zi += 1
            z[i] = 0
            return
        k = 0
        while True:
            vals = [m] if k == 0 else [m + k, m - k]
            out = [False, False]
            for hi, zi in enumerate(vals):
                add = (zi + s) ** 2 * gso_n[i]
                if add <= rem:
                    z[i] = zi
                    rec(i - 1, partial + add, False)
                else:
                    out[hi] = True
            if k > 0 and out[0] and out[1]:
                break
            k += 1

    rec(d - 1, 0.0, True)
    return sorted([(list(v), n2) for v, n2 in pairs.items()], key=lambda x: (x[1], x[0]))


def write_single_t4_cert(path: Path, spec_sha: bytes, rec: dict, cut: int, vecs: list[list[int]]) -> None:
    hdr = struct.pack("<8sII32s", b"GCYSVPL1", 1, 1, spec_sha)
    dim = rec["dim"]
    body = bytearray()
    body += struct.pack("<IHHIIBQQ", rec["inst_id"], dim, rec["rank"], rec["q"], rec["zeta"], 4, cut, cut)
    vecs_sorted = sorted(vecs)
    body += struct.pack("<I", len(vecs_sorted))
    for v in vecs_sorted:
        body += struct.pack(f"<{dim}i", *v)
    flat_B = [x for row in rec["B"] for x in row]
    max_abs = max(abs(x) for x in flat_B)
    if max_abs <= 32767:
        body += struct.pack("<B", 1)
        body += struct.pack(f"<{dim*dim}h", *flat_B)
    else:
        body += struct.pack("<B", 2)
        body += struct.pack(f"<{dim*dim}i", *flat_B)
    path.write_bytes(hdr + bytes(body))


def verify_permutations(recs: list[dict], specs: list[dict], audit: dict) -> None:
    sp_map = {s["inst_id"]: s for s in specs}
    r12 = []
    max_lq = 0.0
    for r in recs:
        sp = sp_map[r["inst_id"]]
        lq = math.sqrt(r["r_upper"]) / r["q"]
        if lq > max_lq:
            max_lq = lq
        if sp["rung"] in (1, 2):
            g = gh_euclidean(r["dim"], r["rank"], r["q"])
            r12.append((sp, r, math.sqrt(r["r_upper"]) / g))

    if max_lq > 0.773065:
        raise RuntimeError(f"max lambda_1/q exceeded bound: {max_lq}")

    crt = [(sp, r, rt) for sp, r, rt in r12 if sp["family"] == "CRT_VAND"]
    rl = [(sp, r, rt) for sp, r, rt in r12 if sp["family"] == "RAND_QARY" and r["rank"] < r["dim"] // 2]
    nega = [(sp, r, rt) for sp, r, rt in r12 if sp["family"] == "MOD_NEGA"]
    rh = [(sp, r, rt) for sp, r, rt in r12 if sp["family"] == "RAND_QARY" and r["rank"] == r["dim"] // 2]

    rl_map = {(r["dim"], r["rank"], r["q"]): rt for _, r, rt in rl}
    rh_map = {(r["dim"], r["rank"], r["q"]): rt for _, r, rt in rh}

    crt_pp = [100.0 * (rt - rl_map[(r["dim"], r["rank"], r["q"])]) for _, r, rt in crt]
    nega_pp = [100.0 * (rt - rh_map[(r["dim"], r["rank"], r["q"])]) for _, r, rt in nega]
    nega_adj_r = [rt / ((r["dim"] / 2.0) ** (1.0 / r["dim"])) for _, r, rt in nega]
    nega_adj_pp = [100.0 * (adj - rh_map[(r["dim"], r["rank"], r["q"])]) for adj, (_, r, _) in zip(nega_adj_r, nega)]

    def perm_2grp(a: list[float], b: list[float]) -> tuple[float, int, int]:
        obs = abs(statistics.mean(a) - statistics.mean(b))
        pool = a + b
        na, nb = len(a), len(b)
        tot = sum(pool)
        ext = 0
        cnt = 0
        for idx in itertools.combinations(range(len(pool)), na):
            cnt += 1
            sa = sum(pool[i] for i in idx)
            if abs(sa / na - (tot - sa) / nb) >= obs - 1e-12:
                ext += 1
        return ext / cnt, ext, cnt

    def sign_flip(ds: list[float]) -> tuple[float, int, int]:
        obs = abs(statistics.mean(ds))
        ext = sum(
            1
            for sg in itertools.product((-1, 1), repeat=len(ds))
            if abs(sum(s * v for s, v in zip(sg, ds)) / len(ds)) >= obs - 1e-12
        )
        return ext / (2 ** len(ds)), ext, 2 ** len(ds)

    strata = defaultdict(list)
    for _, r, rt in crt + rl:
        strata[(r["dim"], r["rank"], r["q"])].append(rt)
    obs_crt = abs(statistics.mean(crt_pp) / 100.0)
    st_list = list(strata.values())
    st_ext, st_tot = 0, 0
    for ch in itertools.product(*[range(len(s)) for s in st_list]):
        st_tot += 1
        vals = [v - s[c] for s, c in zip(st_list, ch) for i, v in enumerate(s) if i != c]
        if abs(statistics.mean(vals)) >= obs_crt - 1e-12:
            st_ext += 1

    p_cp, cp_e, cp_t = perm_2grp([rt for _, _, rt in crt], [rt for _, _, rt in rl])
    p_cs = st_ext / st_tot
    p_nu, nu_e, nu_t = perm_2grp([rt for _, _, rt in nega], [rt for _, _, rt in rh])
    p_nau, nau_e, nau_t = perm_2grp(nega_adj_r, [rt for _, _, rt in rh])
    p_np, np_e, np_t = sign_flip(nega_pp)
    p_nap, nap_e, nap_t = sign_flip(nega_adj_pp)

    if (nau_e, nau_t) != (27906, 48620):
        raise RuntimeError(f"Expected 27906/48620 for adjusted nega perm, got {nau_e}/{nau_t}")

    pr = audit["paired_r12_comparison"]
    checks = [
        (round(statistics.mean(crt_pp), 4), pr["crt_vand"]["mean_paired_delta_pp"]),
        (round(100.0 * (statistics.mean([x[2] for x in crt]) / statistics.mean([x[2] for x in rl]) - 1.0), 4), pr["crt_vand"]["group_mean_relative_diff_pct"]),
        (round(p_cp, 5), pr["crt_vand"]["perm_p_pooled_labels_abs_diff"]),
        (round(p_cs, 5), pr["crt_vand"]["perm_p_stratified_matched_control"]),
        (round(statistics.mean(nega_pp), 4), pr["mod_nega"]["mean_paired_delta_pp"]),
        (round(100.0 * (statistics.mean([x[2] for x in nega]) / statistics.mean([x[2] for x in rh]) - 1.0), 4), pr["mod_nega"]["group_mean_relative_diff_pct"]),
        (round(p_nu, 5), pr["mod_nega"]["perm_p_unpaired_18_labels"]),
        (round(p_np, 5), pr["mod_nega"]["perm_p_paired_sign_flip_512"]),
        (round(statistics.mean(nega_adj_pp), 4), pr["mod_nega"]["mean_sym_adjusted_delta_pp"]),
        (round(100.0 * (statistics.mean(nega_adj_r) / statistics.mean([x[2] for x in rh]) - 1.0), 4), pr["mod_nega"]["sym_adjusted_relative_diff_pct"]),
        (round(p_nau, 5), pr["mod_nega"]["perm_p_sym_adjusted_unpaired_18_labels"]),
        (round(p_nap, 5), pr["mod_nega"]["perm_p_sym_adjusted_paired_sign_flip_512"]),
    ]
    for got, exp in checks:
        if got != exp:
            raise RuntimeError(f"Stat mismatch: got={got} expected={exp}")

    # Verify R2_d48_q3329_CRT_A exact ratio = 0.83904
    c_r2a = [rt for sp, _, rt in r12 if sp["name"] == "R2_d48_q3329_CRT_A"][0]
    if round(c_r2a, 5) != 0.83904:
        raise RuntimeError(f"R2_d48_q3329_CRT_A ratio={c_r2a} != 0.83904")
    print(f"PASS_PERM_STATS max_lam1_over_q={max_lq:.6f} adj_nega={nau_e}/{nau_t}={p_nau:.5f} crt_strat={st_ext}/{st_tot}={p_cs:.5f}")


def verify_burnside_mlkem512() -> None:
    units = [g for g in range(1, 256, 2)]
    idx_of = {u: i for i, u in enumerate(units)}
    # Explicit 2-slot orbits and stabilizers
    seen = set()
    orbit_sizes = Counter()
    stab64 = []
    for a in units:
        for b in units:
            if a >= b or (a, b) in seen:
                continue
            orb = set()
            stabs = []
            for g in units:
                p = tuple(sorted(((a * g) % 256, (b * g) % 256)))
                orb.add(p)
                if p == (a, b):
                    stabs.append(g)
            seen.update(orb)
            orbit_sizes[len(orb)] += 1
            if len(orb) == 64:
                stab64.append(sorted(stabs))
    if orbit_sizes != Counter({128: 62, 64: 3}) or sum(k * v for k, v in orbit_sizes.items()) != 8128:
        raise RuntimeError(f"Unexpected 2-slot orbit split: {orbit_sizes}")
    if sorted(stab64) != [[1, 127], [1, 129], [1, 255]]:
        raise RuntimeError(f"Unexpected size-64 stabilizers: {stab64}")

    # Exact Burnside cycle-index sum for k = 2, 3, 4 on 128 elements
    fix_k = {2: 0, 3: 0, 4: 0}
    for g in units:
        visited = [False] * 128
        cycles = Counter()
        for i in range(128):
            if visited[i]:
                continue
            cur = units[i]
            clen = 0
            while not visited[idx_of[cur]]:
                visited[idx_of[cur]] = True
                cur = (cur * g) % 256
                clen += 1
            cycles[clen] += 1
        # Generating function coeff of x^k in prod_L (1 + x^L)^{cycles[L]}
        dp = [1, 0, 0, 0, 0]
        for L, c in cycles.items():
            for _ in range(c):
                for s in range(4, L - 1, -1):
                    dp[s] += dp[s - L]
        for k in (2, 3, 4):
            fix_k[k] += dp[k]

    orbits_2 = fix_k[2] // 128
    orbits_3 = fix_k[3] // 128
    orbits_4 = fix_k[4] // 128
    if (orbits_2, orbits_3, orbits_4) != (65, 2667, 83392):
        raise RuntimeError(f"Burnside orbit mismatch: {(orbits_2, orbits_3, orbits_4)}")

    d_thresh = (33.0 * math.log(2.0) * (3329.0 ** 2)) / (12.0 * (math.pi ** 2))
    if not (2140355 < d_thresh < 2140356 < 2967467):
        raise RuntimeError(f"Unexpected ML-KEM-512 threshold: {d_thresh}")
    q = 3329
    beta = math.exp(-12.0 * (math.pi ** 2) * 2140356.0 / (q * q))
    p_sq = ((q ** -3) + (1.0 - q ** -3) * beta) ** 2
    if not (beta < 2.0 ** -33 and math.log2(p_sq) < -65.39):
        raise RuntimeError(f"ML-KEM-512 parity bound check failed: p_sq={p_sq}")
    print(f"PASS_BURNSIDE_MLKEM512 orbits=(65,2667,83392) stabs64={sorted(stab64)} D_min=2140356 log2_psq={math.log2(p_sq):.4f}")


def verify_supplementary_t4(verifier: Path, spec_p: Path, spec_sha: bytes, recs: list[dict], specs: list[dict]) -> None:
    sp_by_name = {s["name"]: s["inst_id"] for s in specs}
    rec_by_id = {r["inst_id"]: r for r in recs}
    targets = [
        ("R1_d32_q3329_NEGA_0", 8522, 16, None),
        ("R2_d40_q3329_NEGA_0", 9892, 20, None),
        ("R1_d32_q3329_RAND_r16_0", 5733, 1, None),
        ("R1_d32_q3329_CRT_C10C_EXC", 2967467, 1, [2967467]),
        ("R1_d32_q3329_CRT_C10C_EXC", 3250000, 5, [2967467, 2976923, 3121130, 3143866, 3182785]),
    ]
    with tempfile.TemporaryDirectory(prefix="gcy_t4_supp_") as td:
        td_p = Path(td)
        for name, cut, exp_pairs, exp_norms in targets:
            rec = rec_by_id[sp_by_name[name]]
            found = enum_short_pairs_exact(rec["B"], cut)
            if len(found) != exp_pairs:
                raise RuntimeError(f"T4 count mismatch on {name} cut={cut}: got {len(found)} vs {exp_pairs}")
            norms = [n2 for _, n2 in found]
            if exp_norms is not None and norms != exp_norms:
                raise RuntimeError(f"T4 norms mismatch on {name} cut={cut}: {norms} vs {exp_norms}")
            tcert = td_p / f"t4_{name}_{cut}.bin"
            write_single_t4_cert(tcert, spec_sha, rec, cut, [v for v, _ in found])
            cp = subprocess.run(
                [str(verifier), "--cert", str(tcert), "--spec", str(spec_p), "--pin-spec-sha256", spec_sha.hex(), "--subset", "--threads", "4"],
                capture_output=True, text=True, check=False,
            )
            if cp.returncode != 0 or "PASS_LADDER_VERIFY" not in cp.stdout:
                raise RuntimeError(f"C++ T4 replay failed on {name} cut={cut}: {cp.stdout}\n{cp.stderr}")
    print("PASS_SUPPLEMENTARY_T4 verified=5/5 (NEGA_d32=16, NEGA_d40=20, RAND_d32=1, C10C_min=1, C10C_ball3250000=5)")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--verifier", type=Path, required=True)
    ap.add_argument("--cert", type=Path, required=True)
    ap.add_argument("--spec", type=Path, required=True)
    ap.add_argument("--audit-json", type=Path, required=True)
    args = ap.parse_args()

    specs, spec_sha = load_specs(args.spec)
    recs = load_cert(args.cert, spec_sha)
    audit = json.loads(args.audit_json.read_text(encoding="utf-8"))

    verify_permutations(recs, specs, audit)
    verify_burnside_mlkem512()
    verify_supplementary_t4(args.verifier, args.spec, spec_sha, recs, specs)
    print("PASS_SUPPLEMENTARY_ALL=1")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
