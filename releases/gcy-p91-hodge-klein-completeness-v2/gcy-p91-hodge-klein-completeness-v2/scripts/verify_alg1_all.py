#!/usr/bin/env python3
"""Pure Python 3 stdlib exact verifier for gcy-p91 v2 Algorithm 1 certificates (n=6, 8, 10, 12, 14).

Zero bare assert statements (safe under python -B -O -I), zero writes into the bundle.
Reconstructs every generator (D_pair, D_half, S) from parameters, verifies exact Hodge
conditions on remainders, ties certified denominators and residue sets S_e strictly to
data/tables/exceptional_n{n}.json + live Lemma R recomputation, and rejects 5/5 planted
faults including full deletion of denominator e=8190 (n=10).
"""
import copy
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "data" / "alg1_all_certificates.json"
NOKANG_N8_PATH = ROOT / "data" / "certs_n8_nokang.json"
TABLES_DIR = ROOT / "data" / "tables"

# Expected Algorithm 1 denominators per dimension:
# - n=6: {102, 170, 204, 510} (the 4 cases beyond P-V's n=2 inheritance {20, 30, 60, 120})
# - n=8: {124, 186, 220, 682, 2046} in alg1_all_certificates.json + {33, 55, 62, 66, 110, 330, 363, 726} in certs_n8_nokang.json
# - n=10, 12, 14: ALL denominators in data/tables/exceptional_n{n}.json (38, 7, 19 respectively)
EXPECTED_DENOMS_FIXED = {
    6: {102, 170, 204, 510},
    8: {124, 186, 220, 682, 2046},
}
FULL_COVERAGE_DIMS = (10, 12, 14)


def _req(cond, msg):
    if not cond:
        raise ValueError(msg)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def lemma_r_se(N, e):
    """Recompute S_e for divisor modulus e in dimension n = N - 2 directly from Lemma R."""
    hits = []
    for m in range(e):
        u = (1 - m) % e
        if math.gcd(u, e) != 1:
            continue
        H = [1]
        x = u
        ok = True
        while x != 1:
            if len(H) > N:
                ok = False
                break
            H.append(x)
            x = (x * u) % e
        if not ok or N % len(H) != 0 or (e - 1) in H:
            continue
        k = len(H)
        if (k * e) % 2 != 0:
            continue
        tgt = (k * e) // 2
        seen = bytearray(e)
        good = True
        for t in range(1, e):
            if seen[t] or math.gcd(t, e) != 1:
                continue
            s = 0
            for h in H:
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


def expected_entries(g):
    d = g["d"]
    kind = g["kind"]
    if kind == "D_pair":
        i = g["i"]
        _req(1 <= i < d and i != d - i and g["sub_d"] == d, f"Bad D_pair params: {g}")
        return [i, d - i]
    if kind == "D_half":
        _req(d % 2 == 0 and g["i"] == d // 2 and g["sub_d"] == d, f"Bad D_half params: {g}")
        return [d // 2]
    if kind == "S":
        q, p, i = g["sub_d"], g["p"], g["i"]
        _req(d % q == 0 and is_prime(p) and q % p == 0, f"Bad S divisor/prime: {g}")
        k = q // p
        _req(k >= 3 and 1 <= i < q and i % p != 0, f"Bad S index/k: {g}")
        mult = d // q
        if p == 2:
            raw = (i % q, (k + i) % q, (q - 2 * i) % q, k % q)
        else:
            raw = tuple((j * k + i) % q for j in range(p)) + ((q - p * i) % q,)
        _req(0 not in raw, f"Zero residue in S generator: {g}")
        return [mult * a for a in raw]
    raise ValueError(f"Unknown generator kind: {kind}")


def check_hodge(tup, d):
    if not tup:
        return True
    if any(a <= 0 or a >= d for a in tup):
        return False
    if (len(tup) * d) % 2 != 0:
        return False
    target = (len(tup) * d) // 2
    for t in range(1, d):
        if math.gcd(t, d) != 1:
            continue
        if sum((t * a) % d for a in tup) != target:
            return False
    return True


def verify_certificate(cert):
    n, e, m, lk, d = cert["n"], cert["e"], cert["m"], cert["lift_k"], cert["d"]
    _req(d == e * lk, f"d != e * lift_k for n={n} e={e}")
    u = (1 - m) % e
    _req(math.gcd(u, e) == 1 and pow(u, n + 2, e) == 1, f"Invalid (e={e}, m={m}) for N={n+2}")
    cur = 1
    sub = set()
    while cur not in sub:
        sub.add(cur)
        cur = (cur * u) % e
    _req((e - 1) not in sub, f"-1 in <u> for (e={e}, m={m})")

    expected_a0 = [pow(u, j, e) for j in range(n + 2)]
    _req(cert["alpha0_e"] == expected_a0, f"alpha0_e mismatch for n={n} e={e} m={m}")
    _req(check_hodge(expected_a0, e), f"alpha0_e fails Hodge check for n={n} e={e} m={m}")

    lhs = [0] * (d - 1)
    for a in expected_a0:
        lhs[lk * a - 1] += 1

    sum_gen = [0] * (d - 1)
    for g in cert["used"]:
        c = g["coeff"]
        _req(isinstance(c, int) and c != 0, f"Invalid coeff: {g}")
        ent = expected_entries(g)
        _req(g["entries"] == ent, f"Entries mismatch for {g.get('tag')}: {g['entries']} vs {ent}")
        for a in ent:
            sum_gen[a - 1] += c

    rem_vec = [lhs[idx] - sum_gen[idx] for idx in range(d - 1)]
    _req(not any(v < 0 for v in rem_vec), f"Negative entry in remainder vector for n={n} e={e}")
    rebuilt_rem = []
    for idx, v in enumerate(rem_vec):
        rebuilt_rem.extend([idx + 1] * v)
    _req(rebuilt_rem == cert["rem_tup"] and len(rebuilt_rem) == cert["rem_len"], f"rem_tup mismatch for n={n} e={e}")

    if rebuilt_rem:
        _req(check_hodge(rebuilt_rem, d), f"Non-empty remainder fails exact Hodge check for n={n} e={e}")
        if len(rebuilt_rem) % 2 == 1:
            _req(d % 2 == 0 and check_hodge(rebuilt_rem + [d // 2], d), f"Odd remainder + epsilon fails Hodge check for n={n} e={e}")
    return True


def expected_tables_map():
    tables = {}
    for n in (6, 8, 10, 12, 14):
        raw = json.loads((TABLES_DIR / f"exceptional_n{n}.json").read_text(encoding="utf-8"))
        tables[n] = {r["e"]: sorted(r["S"]) for r in raw["rows"]}
    return tables


def verify_alg1_dataset(data, tables_map, recompute_se=True):
    orbits = data.get("orbits")
    certs = data.get("certificates")
    _req(isinstance(orbits, dict) and isinstance(certs, list), "Malformed alg1 dataset")

    # 1. Build expected (n, e) set strictly from tables_map + EXPECTED_DENOMS_FIXED
    expected_keys = {}
    for n, e_map in tables_map.items():
        allowed = set(e_map.keys()) if n in FULL_COVERAGE_DIMS else EXPECTED_DENOMS_FIXED[n]
        _req(allowed.issubset(e_map.keys()), f"Table missing fixed denominator for n={n}")
        for e in sorted(allowed):
            expected_keys[f"{n}:{e}"] = e_map[e]

    missing_keys = sorted(set(expected_keys) - set(orbits))
    extra_keys = sorted(set(orbits) - set(expected_keys))
    _req(not missing_keys and not extra_keys, f"Orbit keys mismatch vs completeness tables: missing={missing_keys} extra={extra_keys}")

    # 2. Verify every orbit table and tie S_e to table + live Lemma R
    cert_by_ne_m = {}
    for c in certs:
        verify_certificate(c)
        cert_by_ne_m[(c["n"], c["e"], c["m"])] = c

    covered_reps = 0
    total_residues = 0
    by_n = {}
    for key, exp_se in expected_keys.items():
        n_s, e_s = key.split(":")
        n, e = int(n_s), int(e_s)
        info = orbits[key]
        _req(sorted(info["S_e"]) == exp_se, f"Stored S_e != completeness table for {key}")
        if recompute_se:
            _req(lemma_r_se(n + 2, e) == exp_se, f"Live Lemma R S_e != table for {key}")
        seen = []
        for orb in info["orbits"]:
            rep = orb["rep"]
            _req((n, e, rep) in cert_by_ne_m, f"Missing certificate for orbit rep (n={n}, e={e}, rep={rep})")
            covered_reps += 1
            base = sorted(pow((1 - rep) % e, j, e) for j in range(n + 2))
            for m in orb["members"]:
                t = orb["unit_map"][str(m)]
                _req(math.gcd(t, e) == 1, f"Non-unit multiplier t={t} for {key} m={m}")
                scaled = sorted((t * pow((1 - m) % e, j, e)) % e for j in range(n + 2))
                _req(scaled == base, f"Galois orbit mismatch for {key} rep={rep} m={m}")
                seen.append(m)
                total_residues += 1
            c_rep = cert_by_ne_m[(n, e, rep)]
            prev = by_n.setdefault(n, {}).get(e)
            by_n[n][e] = c_rep["rem_len"] if prev is None else min(prev, c_rep["rem_len"])
        _req(sorted(seen) == exp_se, f"Orbit member union != S_e for {key}")

    # 3. Verify no-Kang guarantees for n=10 (<=4, 195 len 3+eps) and n=12 (0)
    _req(max(by_n[10].values()) <= 4, f"n=10 max rem_len expected <=4 (no Kang), got {by_n[10]}")
    _req(by_n[10][195] == 3 and cert_by_ne_m[(10, 195, 18)]["d"] == 390, "n=10 e=195 must use lifted d=390 rem_len=3 cert")
    _req(max(by_n[12].values()) == 0, f"n=12 max rem_len expected 0, got {by_n[12]}")
    _req(all(rl == 0 for e, rl in by_n[14].items() if e != 255), "n=14 all e!=255 must have rem_len=0")
    return {
        "denominators": len(expected_keys),
        "residues": total_residues,
        "orbits_covered": covered_reps,
        "certs_verified": len(certs),
        "by_n": by_n,
    }


def run_planted_faults(data, tables_map):
    certs = data["certificates"]
    sample = next(c for c in certs if c["n"] == 8 and c["e"] == 2046)
    faults = []

    # F1: perturb one generator coefficient by +1
    d1 = copy.deepcopy(sample)
    d1["used"][0]["coeff"] += 1
    faults.append(("perturbed_coeff", lambda: verify_certificate(d1)))

    # F2: invalid generator index p | i in s_{p,i}
    d2 = copy.deepcopy(sample)
    d2["used"].append({"tag": "bad_s", "kind": "S", "d": d2["d"], "sub_d": d2["d"], "p": 2, "i": 2, "entries": [2, 2, 2, 2], "coeff": 1})
    faults.append(("invalid_S_index_p_div_i", lambda: verify_certificate(d2)))

    # F3: non-Hodge remainder tuple injected directly
    d3 = copy.deepcopy(sample)
    d3["rem_tup"] = [1, 1]
    d3["rem_len"] = 2
    faults.append(("non_hodge_remainder", lambda: verify_certificate(d3)))

    # F4: non-exceptional residue m=2 for e=2046
    d4 = copy.deepcopy(sample)
    d4["m"] = 2
    faults.append(("non_exceptional_m", lambda: verify_certificate(d4)))

    # F5: delete denominator e=8190 (n=10) entirely from orbits and certificates (Claude 1850Z gap fix)
    d5 = copy.deepcopy(data)
    d5["orbits"].pop("10:8190", None)
    d5["certificates"] = [c for c in d5["certificates"] if not (c["n"] == 10 and c["e"] == 8190)]
    faults.append(("delete_e_8190_n10", lambda: verify_alg1_dataset(d5, tables_map, recompute_se=False)))

    # F6: perturb e=62 (n=8) certificate from certs_n8_nokang.json
    nk = json.loads(NOKANG_N8_PATH.read_text(encoding="utf-8"))
    d6 = copy.deepcopy(nk["certificates"][0])
    d6["used"][0]["coeff"] += 1
    faults.append(("perturb_e_62_n8", lambda: verify_certificate(d6)))

    rejected = 0
    for name, fn in faults:
        caught = False
        try:
            fn()
        except ValueError:
            caught = True
        if not caught:
            raise ValueError(f"Planted fault NOT rejected: {name}")
        rejected += 1
    return rejected, len(faults)


def verify_n8_nokang(tables_map, recompute_se=True):
    nk = json.loads(NOKANG_N8_PATH.read_text(encoding="utf-8"))
    certs = nk.get("certificates", [])
    expected_n8_other = {33, 55, 62, 66, 110, 330, 363, 726}
    seen_res = {}
    for c in certs:
        _req(c["n"] == 8 and c["e"] in expected_n8_other and c["rem_len"] == 0, f"Unexpected n8 nokang cert: {c.get('e')}")
        verify_certificate(c)
        seen_res.setdefault(c["e"], set()).add(c["m"])
    _req(set(seen_res) == expected_n8_other, f"n8 nokang denoms mismatch: {sorted(seen_res)}")
    for e, ms in seen_res.items():
        _req(sorted(ms) == tables_map[8][e], f"n8 nokang residues != table for e={e}")
        if recompute_se:
            _req(lemma_r_se(10, e) == tables_map[8][e], f"Live Lemma R != table for n=8 e={e}")
    return len(certs), len(seen_res)


def main():
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    tables_map = expected_tables_map()
    stats = verify_alg1_dataset(data, tables_map, recompute_se=True)
    nk_certs, nk_denoms = verify_n8_nokang(tables_map, recompute_se=True)
    rej, tot = run_planted_faults(data, tables_map)
    print(
        f"ALL_ALG1_V2_VERIFIED: {stats['denominators']} denominators, {stats['residues']} residues, "
        f"{stats['certs_verified']}/{stats['certs_verified']} certs exact + {nk_certs}/{nk_certs} n8_nokang ({nk_denoms} denoms), "
        f"{rej}/{tot} planted faults rejected (incl. delete_e_8190 & perturb_e_62)"
    )
    for n, m in sorted(stats["by_n"].items()):
        z = sum(1 for v in m.values() if v == 0)
        le4 = sorted((e, v) for e, v in m.items() if 0 < v <= 4)
        mid = sorted((e, v) for e, v in m.items() if 4 < v <= 6)
        gt6 = sorted((e, v) for e, v in m.items() if v > 6)
        print(f"  n={n}: denoms={len(m)} rem0={z} rem1..4={le4} rem5..6={mid} open_gt6={gt6}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
