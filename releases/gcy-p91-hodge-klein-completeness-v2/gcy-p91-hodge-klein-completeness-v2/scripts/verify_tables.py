#!/usr/bin/env python3
"""verify_tables.py -- standard-library-only verifier for the Klein exceptional-denominator data.

Label: COMPUTED (this script recomputes everything it checks; it trusts no number in data/).

Object (CITED, Pastrana--Villaflor arXiv:2611.29763, Thm 0.1, Rem 2.1, Prop 2.2, Sec 3):
  Klein hypersurface Y_m^n : y0^(m-1) y1 + y1^(m-1) y2 + ... + y_{n+1}^(m-1) y0 = 0, n = 2p even.
  N = n+2, md = (m-1)^N - 1.  Test vector alpha_0 = (1, (1-m), (1-m)^2, ..., (1-m)^(N-1)).
  A divisor e of d is an EXCEPTIONAL DENOMINATOR for m iff
    (i)   e | d,
    (ii)  every entry of alpha_0 is nonzero mod e,
    (iii) alpha_0 in B_e^n : for every unit t mod e, sum_j <t*alpha_0[j] mod e> = (p+1) e,
    (iv)  not linear-supported: e does not divide (1-m)^h + 1 for any h | p+1.
  Everything depends only on m mod e; S_e = { m mod e : (i)-(iv) hold }.

Checks performed
  C1 calibration  : our rows equal the paper's tables (n = 2,4,6,8 with residues; n = 10 denominators).
  C2 row exact    : for every row (n, e, S_e) the residue set S_e is recomputed by brute force over
                    ALL m mod e (soundness + completeness of that row).  d is computed as an exact
                    big integer from a representative m >= 3, independent of the C engine's formula.
  C3 no missing e : for every n, every e <= GLOBAL_BOUND is brute-forced; the set of e with nonempty
                    S_e must equal the data's rows with e <= GLOBAL_BOUND.
  C4 structure    : (CITED Thm 3.3 necessary condition) each exceptional e has a prime power
                    p^a || e with phi(p^a) | n+2.  Reported, used as a consistency check.
  C6 inheritance  : (PROVED in MANUSCRIPT.md, Lemma L1) if (n'+2) | (n+2) and both runs are present,
                    every row (e, S) of n' with e <= min bound must appear in n with S contained in S_e(n).
  C7 small-m      : for each (n, m) in data/counts_small_m.json with d(m) <= COUNT_D_CAP, all divisors
                    e of d are tested directly; the exceptional denominators and the character count
                    sum phi(e) must match the file.
  C8 lemma L2     : for even n <= 14 and each divisor K >= 3 of n+2, e = 2(2^K-1) and each residue m = 1-u,
                    u the odd lift of 2^k mod 2^K-1 with gcd(k, K) = 1, passes the definitional test (i)-(iv);
                    and, where a run covers e, the row's S_e contains this set (equality is an observation, not claimed).
  C5 planted      : rows in data/planted_wrong_rows.json are deliberately wrong; every one must be
                    REJECTED by C2/C3.  If any planted row is accepted the verifier FAILS.

Orbit reduction in (iii) (PROVED, elementary): if (i) holds then u = 1-m satisfies u^N = 1 mod e,
so the multiset {u^j : 0 <= j < N} is invariant under multiplication by u; and for t a unit,
sum <-t a_j> = N e - sum <t a_j> when all a_j are nonzero. Hence the condition at t implies it at
t*u and at -t, and it suffices to test one t per coset of <-1, u> in (Z/e)^*.

Usage: python3 -I scripts/verify_tables.py [--global-bound 3000] [--max-row-e 0 (no cap)]
Exit status 0 iff every real row passes and every planted row is rejected.
"""
import json, math, os, sys, glob, time

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(HERE, "data", "tables")


def units(e):
    return [t for t in range(1, e) if math.gcd(t, e) == 1]


def d_exact(m, N):
    md = (m - 1) ** N - 1
    if md % m:
        raise ValueError("md not divisible by m")  # never happens for even N; guard only
    return md // m


def hodge_all_t(alpha, e, half):
    """(iii): every unit t gives sum <t a_j> = half*e; orbit reduction over <-1,u>."""
    u = alpha[1] % e if len(alpha) > 1 else 1
    seen = bytearray(e)
    target = half * e
    for t in range(1, e):
        if seen[t] or math.gcd(t, e) != 1:
            continue
        s = 0
        for a in alpha:
            s += (t * a) % e
        if s != target:
            return False
        # mark the coset t*<-1,u>
        x = t
        while not seen[x]:
            seen[x] = 1
            seen[(e - x) % e] = 1
            x = (x * u) % e
    return True


def is_exceptional(n, e, r):
    """Definitional test of (i)-(iv) for the residue class m = r mod e."""
    N = n + 2
    half = N // 2
    m = r % e
    while m < 3:
        m += e
    if d_exact(m, N) % e:
        return False
    alpha = [pow(1 - m, j, e) for j in range(N)]
    if any(a == 0 for a in alpha):
        return False
    for h in range(1, half + 1):
        if half % h == 0 and (pow(1 - m, h, e) + 1) % e == 0:
            return False
    return hodge_all_t(alpha, e, half)


def residue_set(n, e):
    """Brute force over all m mod e. Prefilter (sound): e | d implies e | (1-m)^N - 1."""
    N = n + 2
    out = []
    for r in range(e):
        u = (1 - r) % e
        if pow(u, N, e) != 1 % e:
            continue
        s, p = 0, 1
        for _ in range(N):
            s += p
            p = p * u % e
        if s % e:
            continue
        if is_exceptional(n, e, r):
            out.append(r)
    return out


def phi(n):
    r, x, p = n, n, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            r -= r // p
        p += 1
    if x > 1:
        r -= r // x
    return r


def thm33_condition(n, e):
    N = n + 2
    x, p = e, 2
    while p * p <= x:
        if x % p == 0:
            q = 1
            while x % p == 0:
                x //= p
                q *= p
            if N % phi(q) == 0:
                return True
        p += 1
    if x > 1 and N % (x - 1) == 0:
        return True
    return False


def load_runs():
    runs = {}
    for f in sorted(glob.glob(os.path.join(DATA, "exceptional_n*.json"))):
        with open(f) as fh:
            d = json.load(fh)
        runs[d["n"]] = d
    return runs


def main():
    args = sys.argv[1:]
    gb = 3000
    max_row_e = 0
    if "--global-bound" in args:
        gb = int(args[args.index("--global-bound") + 1])
    if "--max-row-e" in args:
        max_row_e = int(args[args.index("--max-row-e") + 1])
    runs = load_runs()
    report = {"C1": [], "C2": [], "C3": [], "C4": [], "C5": [], "C6": [], "C7": [], "C8": []}
    fail = 0
    t0 = time.time()

    # C1 calibration against the paper
    with open(os.path.join(DATA, "pv_tables_transcribed.json")) as fh:
        pv = json.load(fh)
    bounds = {2: 10 ** 7, 4: 10 ** 7, 6: 10 ** 7, 8: 10 ** 6}
    for ns, tab in pv["tables"].items():
        n = int(ns)
        if n not in runs:
            report["C1"].append((n, "MISSING RUN")); fail += 1; continue
        ours = {r["e"]: r["S"] for r in runs[n]["rows"] if r["e"] <= bounds[n]}
        theirs = {int(k): v for k, v in tab.items()}
        ok = ours == theirs
        report["C1"].append((n, "MATCH" if ok else "MISMATCH"))
        fail += (not ok)
    if 10 in runs:
        ours10 = sorted(r["e"] for r in runs[10]["rows"] if r["e"] < 10 ** 6)
        ok = ours10 == sorted(pv["n10_denominators"])
        report["C1"].append((10, "MATCH (denominators)" if ok else "MISMATCH"))
        fail += (not ok)

    # C2 every row exact; C4 structure
    for n, d in sorted(runs.items()):
        for row in d["rows"]:
            e, S = row["e"], row["S"]
            if max_row_e and e > max_row_e:
                ok = all(is_exceptional(n, e, r) for r in S)  # soundness only
                tag = "SOUND(only; e above --max-row-e)"
            else:
                ok = residue_set(n, e) == S
                tag = "EXACT"
            if not ok:
                fail += 1
                report["C2"].append((n, e, "FAIL"))
            else:
                report["C2"].append((n, e, tag))
            if row.get("phi_e") is not None and row["phi_e"] != phi(e):
                fail += 1; report["C2"].append((n, e, "PHI FAIL"))
            if not thm33_condition(n, e):
                report["C4"].append((n, e, "no prime power with phi | n+2"))
                fail += 1

    # C3 global brute force e <= gb
    for n, d in sorted(runs.items()):
        found = {e: residue_set(n, e) for e in range(3, gb + 1)}
        found = {e: s for e, s in found.items() if s}
        data_small = {r["e"]: r["S"] for r in d["rows"] if r["e"] <= gb}
        ok = found == data_small
        report["C3"].append((n, gb, "MATCH" if ok else "MISMATCH"))
        fail += (not ok)

    # C6 inheritance lemma check
    for n1, d1 in sorted(runs.items()):
        for n2, d2 in sorted(runs.items()):
            if n2 <= n1 or (n2 + 2) % (n1 + 2):
                continue
            b = min(d1["E_bound"], d2["E_bound"])
            big = {r["e"]: set(r["S"]) for r in d2["rows"]}
            ok = all(r["e"] in big and set(r["S"]) <= big[r["e"]] for r in d1["rows"] if r["e"] <= b)
            report["C6"].append((n1, n2, b, "INCLUDED" if ok else "VIOLATED"))
            fail += (not ok)

    # C7 exact counts for small m (independent of the row tables)
    cf = os.path.join(DATA, "counts_small_m.json")
    cap = 200000
    if "--count-d-cap" in args:
        cap = int(args[args.index("--count-d-cap") + 1])
    if os.path.exists(cf):
        with open(cf) as fh:
            cnt = json.load(fh)["entries"]
        nchk = nbad = 0
        for x in cnt:
            n, m, dd = x["n"], x["m"], x["d"]
            if dd > cap:
                continue
            if d_exact(m, n + 2) != dd:
                nbad += 1; continue
            dens = [e for e in range(2, dd + 1) if dd % e == 0 and is_exceptional(n, e, m)]
            c = sum(phi(e) for e in dens)
            nchk += 1
            if dens != x["exceptional_denominators"] or c != x["num_exceptional_characters"]:
                nbad += 1
        report["C7"].append((f"{nchk} (n,m) pairs with d <= {cap} recomputed", "MATCH" if nbad == 0 else f"{nbad} MISMATCH"))
        fail += (nbad != 0)

    # C8 Lemma L2 family: e = 2(2^K - 1) for every divisor K >= 3 of n+2
    for n in range(2, 15, 2):
        N = n + 2
        for K in range(3, N + 1):
            if N % K:
                continue
            M = 2 ** K - 1; e = 2 * M
            S = []
            for k in range(K):
                if math.gcd(k, K) == 1:
                    x = pow(2, k, M); u = x if x % 2 else x + M
                    S.append((1 - u) % e)
            S.sort()
            ok = all(is_exceptional(n, e, r) for r in S)
            tag = "family residues pass (i)-(iv)" if ok else "FAIL"
            if n in runs and e <= runs[n]["E_bound"]:
                row = [r["S"] for r in runs[n]["rows"] if r["e"] == e]
                inc = bool(row) and set(S) <= set(row[0])
                ok = ok and inc
                if not inc:
                    tag += "; ROW DOES NOT CONTAIN FAMILY"
                elif row[0] == S:
                    tag += "; data row S_e equals family set"
                else:
                    tag += f"; data row S_e strictly contains family set ({len(row[0])} vs {len(S)})"
            report["C8"].append((n, K, e, tag))
            fail += (not ok)

    # C5 planted wrong rows
    pf = os.path.join(DATA, "planted_wrong_rows.json")
    with open(pf) as fh:
        planted = json.load(fh)["planted"]
    for p in planted:
        n, kind = p["n"], p["kind"]
        if kind == "row":
            e, S = p["e"], p["S"]
            rejected = residue_set(n, e) != S
        elif kind == "count":
            dens = [e for e in range(2, p["d"] + 1) if p["d"] % e == 0 and is_exceptional(n, e, p["m"])]
            rejected = (d_exact(p["m"], n + 2) != p["d"] or dens != p["exceptional_denominators"]
                        or sum(phi(e) for e in dens) != p["num_exceptional_characters"])
        elif kind == "drop_row":
            gbp = p["global_bound"]
            claimed = {r["e"]: r["S"] for r in runs[n]["rows"] if r["e"] <= gbp and r["e"] != p["e"]}
            found = {e: residue_set(n, e) for e in range(3, gbp + 1)}
            found = {e: s for e, s in found.items() if s}
            rejected = found != claimed
        else:
            rejected = False
        report["C5"].append((p["id"], "REJECTED" if rejected else "ACCEPTED (verifier failure)"))
        fail += (not rejected)

    for k in ("C1", "C3", "C4", "C6", "C7", "C8", "C5"):
        for item in report[k]:
            print(k, *item)
    nexact = sum(1 for x in report["C2"] if x[2] == "EXACT")
    nsound = sum(1 for x in report["C2"] if x[2].startswith("SOUND"))
    nfail = sum(1 for x in report["C2"] if "FAIL" in x[2])
    print(f"C2 rows: {nexact} exact, {nsound} soundness-only, {nfail} failed")
    for x in report["C2"]:
        if "FAIL" in x[2]:
            print("C2", *x)
    print(f"elapsed {time.time() - t0:.1f}s")
    print("VERDICT:", "PASS" if fail == 0 else f"FAIL ({fail})")
    sys.exit(0 if fail == 0 else 1)


if __name__ == "__main__":
    main()
