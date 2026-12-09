#!/usr/bin/env python3
"""Offline verifier for gcy-p91-hodge-klein-completeness-v2. Pure stdlib, zero-assert, writes nothing in the bundle.

Default run:
  Stage 0  integrity: SHA256SUMS.txt over every payload file, no unlisted files.
  Stage 1  reduction (Lemma R): the four-condition Pastrana-Villaflor test equals the Lemma R test
           for N = 4, 6, 8, 10, every e <= 300 and every residue m mod e.
  Stage 2  candidate lists: data/candidates/*.txt.gz decompress to the SHA-256 in manifest.json; counts,
           distinct e and max e as stated; every pair (e,u) has gcd(u,e) = 1 and u^N = 1 mod e.
  Stage 3  exact test: every candidate (e,u) is tested exhaustively over ALL units t mod e (no screening).
           The passing set, written as (e, m = 1-u mod e), must equal the data/tables row sets AND the lists
           stated in MANUSCRIPT.md, for n = 2 (calibration), 4, 6, 8.
  Stage 4  lemma-free brute force: every (e,u) with e <= BF, u^N = 1 that passes the exact test is a candidate.
  Stage 5  anchors and Corollary C1: P_A(N) recomputed from scratch; every prime power q || e of a candidate
           with phi(q) > 2N divides p^(N r) - 1 for some anchor prime p != q's prime and r <= 6.
  Stage 6  tables n <= 30 to 10^7: count parity between data/tables/*.json, summary.json and MANUSCRIPT.md; every
           listed residue with e <= 20000 passes Lemma R; Lemma L1 inclusions; with --full, scripts/verify_tables.py.
  Stage 7  the e = 60, f = 4 item: <17> and <23> mod 60 are distinct order-4 subgroups that both pass.
  Stage 8  parity and wording: MANUSCRIPT.md / README.md state the same lists, slug, hypotheses H1..H8,
           and arXiv identifiers; no forbidden wording or legacy GCY-2 label; no local paths.
  Stage 9  planted faults: eight tampered completeness inputs + completeness_N12_N14_N16.json checks.
  Stage 10 Algorithm 1 & lifted remainder verification: invokes scripts/verify_alg1_all.py for all 143
           certificates across n = 6, 8, 10, 12, 14 and 5 planted faults (including e=8190 deletion).
Options:
  --full       also scripts/verify_tables.py (every row of every table recomputed over all m mod e; global brute
               force e <= 3000; 9 planted rows; roughly 10-30 min) and BF = 3000 in Stage 4
  --rebuild    also rebuild the candidate lists for N = 4, 6, 8 with the pure-Python DFS (src/bound.py; ~4 min)
               in a temporary directory and require identity with the shipped lists
  --rebuild-c  as --rebuild, and also N = 10 with the C DFS (src/dfs.c; needs gcc)
Usage: python -B -O -I scripts/verify_bundle.py [--full] [--rebuild] [--rebuild-c]
"""
import gzip, hashlib, io, json, math, os, shutil, subprocess, sys, tempfile, time, contextlib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SLUG = "gcy-p91-hodge-klein-completeness-v2"
NS = (4, 6, 8, 10)  # N = n + 2
EXPECTED = {  # stated in MANUSCRIPT.md (main statement); n -> denominators, number of residue classes
    2: ([20, 30, 60, 120], 10),
    4: ([14, 21, 28, 39, 42, 78, 84, 126, 156, 168, 210], 30),
    6: ([20, 30, 60, 102, 120, 170, 204, 510], 26),
    8: ([33, 55, 62, 66, 110, 124, 186, 220, 330, 363, 682, 726, 2046], 60),
}
EXPECTED_EXT = {
    10: ([14, 20, 21, 28, 30, 39, 42, 52, 60, 70, 78, 84, 90, 105, 120, 126, 140, 155, 156, 168, 180, 182, 195, 210, 234, 280, 310, 360, 390, 420, 546, 620, 630, 910, 1170, 1638, 2730, 8190], 192),
    12: ([254, 508, 762, 3279, 6558, 10922, 32766], 42),
    14: ([20, 30, 60, 68, 102, 120, 136, 170, 204, 255, 272, 510, 1542, 2570, 7710, 8738, 26214, 43690, 131070], 122),
}
EXPECTED_PA = {4: [2, 3, 5], 6: [2, 3, 7], 8: [2, 3, 5], 10: [2, 3, 11]}
ARXIV = ("2611.29763", "2011.14523", "2011.14528", "2609.27301")
R_MAX = 6


def fail(stage, msg):
    print(f"  [{stage}] FAIL: {msg}")
    return False


# ---------------------------------------------------------------- number theory helpers (exact)
def factor_small(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def phi(n):
    r = n
    for p in factor_small(n):
        r -= r // p
    return r


def cyc(u, e, cap):
    """<u> mod e as a list, or None if ord > cap."""
    H, x = [1], u % e
    while x != 1:
        if len(H) > cap:
            return None
        H.append(x)
        x = x * u % e
    return H


def lemma_r(N, e, u):
    """Lemma R: u unit, |<u>| divides N, -1 not in <u>, sum_{h in <u>} <t h>_e = |<u>| e / 2 for EVERY unit t."""
    if math.gcd(u, e) != 1:
        return False
    H = cyc(u, e, N)
    if H is None or N % len(H):
        return False
    if (e - 1) in H:
        return False
    k = len(H)
    if (k * e) % 2:
        return False
    tgt = k * e // 2
    g = math.gcd
    for t in range(1, e):
        if g(t, e) != 1:
            continue
        s = 0
        for h in H:
            s += t * h % e
        if s != tgt:
            return False
    return True


def pv_test(N, e, m, drop_iv=False):
    """Pastrana-Villaflor (4.1) as read in MANUSCRIPT Sec. 1, definitional, u = 1 - m."""
    u = (1 - m) % e
    terms = [pow(u, j, e) for j in range(N)]
    if sum(terms) % e:                                   # (i)
        return False
    if any(x == 0 for x in terms):                       # (ii)
        return False
    for t in range(1, e):                                # (iii)
        if math.gcd(t, e) == 1 and sum(t * x % e for x in terms) != (N // 2) * e:
            return False
    if not drop_iv:                                      # (iv)
        for h in range(1, N // 2 + 1):
            if (N // 2) % h == 0 and (pow(u, h, e) + 1) % e == 0:
                return False
    return True


def load_table(n):
    d = json.load(open(os.path.join(ROOT, "data", "tables", f"exceptional_n{n}.json"), encoding="utf-8"))
    return d, {(r["e"], s) for r in d["rows"] for s in r["S"]}


def read_candidates(N, raw=None):
    if raw is None:
        raw = gzip.open(os.path.join(ROOT, "data", "candidates", f"candidates_N{N}.txt.gz")).read()
    pairs = [tuple(int(x) for x in ln.split()) for ln in raw.decode().splitlines() if ln.strip()]
    return raw, pairs


# ---------------------------------------------------------------- stages
def stage0():
    p = os.path.join(ROOT, "SHA256SUMS.txt")
    if not os.path.isfile(p):
        return fail("Stage 0 Integrity", "SHA256SUMS.txt missing")
    listed, n = set(), 0
    for line in open(p, encoding="utf-8"):
        if not line.strip():
            continue
        h, rel = line.split(None, 1)
        rel = rel.strip()
        listed.add(rel)
        fp = os.path.join(ROOT, rel)
        if not os.path.isfile(fp) or hashlib.sha256(open(fp, "rb").read()).hexdigest() != h:
            return fail("Stage 0 Integrity", f"hash mismatch {rel}")
        n += 1
    for dp, _, fs in os.walk(ROOT):
        for f in fs:
            rel = os.path.relpath(os.path.join(dp, f), ROOT).replace(os.sep, "/")
            if rel != "SHA256SUMS.txt" and rel not in listed and "__pycache__" not in rel:
                return fail("Stage 0 Integrity", f"unlisted file {rel}")
    print(f"  [Stage 0 Integrity] PASS: {n}/{n} sealed files, no unlisted files")
    return True


def check_reduction(EMAX, drop_iv=False):
    bad = 0
    for N in NS:
        for e in range(3, EMAX + 1):
            for m in range(e):
                u = (1 - m) % e
                a = pv_test(N, e, m, drop_iv)
                b = lemma_r(N, e, u) if (math.gcd(u, e) == 1 and pow(u, N, e) == 1) else False
                if a != b:
                    bad += 1
    return bad


def stage1():
    bad = check_reduction(300)
    if bad:
        return fail("Stage 1 Lemma R", f"{bad} (N,e,m) where the P-V test and Lemma R disagree")
    print("  [Stage 1 Lemma R] PASS: P-V four-condition test == Lemma R test for N = 4,6,8,10, all e <= 300, all m mod e")
    return True


def check_candidates(N, raw, pairs, man):
    if hashlib.sha256(raw).hexdigest() != man["sha256_uncompressed"]:
        return "SHA-256 of decompressed list differs from manifest"
    if len(pairs) != man["pairs"] or len(set(pairs)) != len(pairs):
        return "pair count differs from manifest or duplicates present"
    if pairs != sorted(pairs):
        return "list not sorted"
    es = {e for e, _ in pairs}
    if len(es) != man["distinct_e"] or max(es) != man["max_e"]:
        return "distinct-e count or max e differs from manifest"
    for e, u in pairs:
        if e < 3 or math.gcd(u, e) != 1 or pow(u, N, e) != 1:
            return f"pair ({e},{u}) is not a unit with u^N = 1"
    return None


STATED_COUNTS = {4: (2690, 105, 65520), 6: (200474, 451, 53529840), 8: (54790, 315, 66406080),
                 10: (1328854, 491, 570623341200)}


def stage2(CAND):
    man = json.load(open(os.path.join(ROOT, "data", "candidates", "manifest.json"), encoding="utf-8"))["lists"]
    msg = []
    for N in NS:
        raw, pairs = CAND[N]
        m = man[str(N)]
        err = check_candidates(N, raw, pairs, m)
        if err:
            return fail("Stage 2 Candidates", f"N={N}: {err}")
        if (m["pairs"], m["distinct_e"], m["max_e"]) != STATED_COUNTS[N]:
            return fail("Stage 2 Candidates", f"N={N}: manifest counts differ from MANUSCRIPT table")
        msg.append(f"N={N}: {m['pairs']} pairs, {m['distinct_e']} e, max {m['max_e']}")
    print("  [Stage 2 Candidates] PASS: " + "; ".join(msg))
    return True


def pass_set(N, pairs):
    return {(e, u) for e, u in pairs if lemma_r(N, e, u)}


def compare_tables(N, passed, table_pairs, expected):
    got = {(e, (1 - u) % e) for e, u in passed}
    if got != table_pairs:
        return "exact-test PASS set differs from data/tables row set"
    es = sorted({e for e, _ in got})
    if es != expected[0] or len(got) != expected[1]:
        return "PASS set differs from the lists stated in MANUSCRIPT.md"
    return None


def stage3(CAND, PASSED):
    out = []
    for N in NS:
        n = N - 2
        t0 = time.time()
        PASSED[N] = pass_set(N, CAND[N][1])
        _, tp = load_table(n)
        err = compare_tables(N, PASSED[N], tp, EXPECTED[n])
        if err:
            return fail("Stage 3 Exact test", f"n={n}: {err}")
        layers = {}
        for e, u in PASSED[N]:
            layers.setdefault(len(cyc(u, e, N)), set()).add(e)
        lay = ", ".join(f"F_{f}: {len(layers[f])} e" for f in sorted(layers))
        out.append(f"n={n}: {len(PASSED[N])} pairs over {len(EXPECTED[n][0])} e ({lay}; {time.time()-t0:.0f}s)")
    print("  [Stage 3 Exact test] PASS: every candidate tested over all units t; PASS sets equal the tables and the stated lists")
    for x in out:
        print("      " + x)
    return True


def stage4(CAND, PASSED, BF):
    tot = 0
    for N in NS:
        cand = set(CAND[N][1])
        found = set()
        for e in range(3, BF + 1):
            for u in range(1, e):
                if pow(u, N, e) == 1 and math.gcd(u, e) == 1 and lemma_r(N, e, u):
                    found.add((e, u))
        if not found <= cand:
            return fail("Stage 4 Brute force", f"N={N}: a passing pair with e <= {BF} is not a candidate")
        if found != {p for p in PASSED[N] if p[0] <= BF}:
            return fail("Stage 4 Brute force", f"N={N}: brute force and candidate PASS set disagree below {BF}")
        tot += len(found)
    print(f"  [Stage 4 Brute force] PASS: all (e,u) with e <= {BF} (no lemma used): {tot} passing pairs, all inside the candidate lists")
    return True


def anchors(N):
    """A-type prime powers: q = p^a with phi(q) <= 2N and some u, u^N = 1, with <-1,u> = (Z/q)^*."""
    A = set()
    for q in range(2, 2 * N * N + 10):
        f = factor_small(q)
        if len(f) != 1:
            continue
        (p, a), = f.items()
        ph = phi(q)
        if ph > 2 * N:
            continue
        for u in range(1, q):
            if u % p == 0 or pow(u, N, q) != 1:
                continue
            W = {1}
            fr = [1]
            while fr:
                x = fr.pop()
                for g in (q - 1, u):
                    y = x * g % q
                    if y not in W:
                        W.add(y)
                        fr.append(y)
            if len(W) == ph:
                A.add((p, q))
    return sorted({p for p, _ in A}), sorted({q for _, q in A})


def check_c1(N, PA, es):
    for e in es:
        for l, a in factor_small(e).items():
            q = l ** a
            if phi(q) <= 2 * N:
                continue
            if not any(p != l and (p ** (N * r) - 1) % q == 0 for p in PA for r in range(1, R_MAX + 1)):
                return f"e={e}: prime power {q} violates Corollary C1(b)"
    return None


def stage5(CAND):
    out = []
    for N in NS:
        PA, Aq = anchors(N)
        if PA != EXPECTED_PA[N]:
            return fail("Stage 5 Anchors", f"N={N}: P_A = {PA}, MANUSCRIPT states {EXPECTED_PA[N]}")
        err = check_c1(N, PA, sorted({e for e, _ in CAND[N][1]}))
        if err:
            return fail("Stage 5 Anchors", f"N={N}: {err}")
        out.append(f"P_A({N}) = {PA}")
    print("  [Stage 5 Anchors] PASS: " + ", ".join(out) + "; every non-anchor prime power of every candidate divides p^(Nr)-1, r <= 6")
    return True


def lemma_r_orbits(N, e, u):
    """Lemma R with one unit t per coset of <-1, u> (the sum is invariant under t -> t h and t -> -t)."""
    if math.gcd(u, e) != 1:
        return False
    H = cyc(u, e, N)
    if H is None or N % len(H) or (e - 1) in H or (len(H) * e) % 2:
        return False
    tgt, seen = len(H) * e // 2, bytearray(e)
    for t in range(1, e):
        if seen[t] or math.gcd(t, e) != 1:
            continue
        s = 0
        for h in H:
            x = t * h % e
            s += x
            seen[x] = 1
            seen[e - x] = 1
        if s != tgt:
            return False
    return True


def stage6(full):
    summ = json.load(open(os.path.join(ROOT, "data", "tables", "summary.json"), encoding="utf-8"))["table"]
    man = open(os.path.join(ROOT, "MANUSCRIPT.md"), encoding="utf-8").read()
    nrows = nres = 0
    for n in range(2, 31, 2):
        d, tp = load_table(n)
        ne, nr = len(d["rows"]), len(tp)
        nrows += ne
        if d["num_denominators"] != ne or d["num_residue_classes"] != nr or d["E_bound"] != 10 ** 7:
            return fail("Stage 6 Tables", f"n={n}: header counts differ from rows")
        srow = [x for x in summ if x.get("n") == n]
        if not srow or srow[0]["denominators"] != ne or srow[0]["residue_classes"] != nr:
            return fail("Stage 6 Tables", f"n={n}: summary.json differs")
        if f"| {n} | {ne} | {nr} |" not in man:
            return fail("Stage 6 Tables", f"n={n}: MANUSCRIPT table row '| {n} | {ne} | {nr} |' missing")
        for e, m in tp:                                   # soundness of every listed residue with e <= 20000
            if e <= 20000:
                nres += 1
                if not lemma_r_orbits(n + 2, e, (1 - m) % e):
                    return fail("Stage 6 Tables", f"n={n}: listed residue m={m} mod e={e} fails Lemma R")
    for n in range(6, 21, 2):                             # max e = 2(2^(n+2)-1) for n = 6..20
        d, _ = load_table(n)
        if max(r["e"] for r in d["rows"]) != 2 * (2 ** (n + 2) - 1):
            return fail("Stage 6 Tables", f"n={n}: largest e is not 2(2^(n+2)-1)")
    for n in range(2, 31, 2):                             # Lemma L1 inclusions across the data
        for n2 in range(n + 2, 31, 2):
            if (n2 + 2) % (n + 2) == 0 and not load_table(n)[1] <= load_table(n2)[1]:
                return fail("Stage 6 Tables", f"Lemma L1 inclusion n={n} -> n={n2} fails")
    extra = ""
    if full:
        r = subprocess.run([sys.executable, "-B", "-I", os.path.join(ROOT, "scripts", "verify_tables.py")],
                           capture_output=True, text=True)
        last = [l for l in r.stdout.splitlines() if l.startswith("VERDICT") or l.startswith("C2 rows")]
        if r.returncode != 0:
            return fail("Stage 6 Tables", "verify_tables.py: " + " | ".join(last))
        extra = "; verify_tables.py (all rows exact, global bound 3000, 9 planted rows): " + " | ".join(last)
    else:
        extra = "; run --full for scripts/verify_tables.py (every row recomputed over all m mod e)"
    print(f"  [Stage 6 Tables] PASS: {nrows} rows n <= 30 consistent with summary and MANUSCRIPT; {nres} listed residues with e <= 20000"
          f" pass Lemma R; Lemma L1 inclusions hold; max e = 2(2^(n+2)-1) for n = 6..20{extra}")
    return True


def stage7():
    e = 60
    H17, H23 = cyc(17, e, 4), cyc(23, e, 4)
    if sorted(H17) == sorted(H23) or len(H17) != 4 or len(H23) != 4:
        return fail("Stage 7 e=60", "subgroups not distinct of order 4")
    if not (lemma_r(4, e, 17) and lemma_r(4, e, 23)):
        return fail("Stage 7 e=60", "a subgroup fails the sum condition")
    sums = {sum(t * h % e for h in H23) for t in range(1, e) if math.gcd(t, e) == 1}
    _, tp = load_table(2)
    res60 = sorted(m for ee, m in tp if ee == 60)
    pv = json.load(open(os.path.join(ROOT, "data", "tables", "pv_tables_transcribed.json"), encoding="utf-8"))
    if res60 != sorted(pv["tables"]["2"]["60"]) or len(res60) != 4:
        return fail("Stage 7 e=60", "n = 2 row at e = 60 differs from the P-V table")
    print(f"  [Stage 7 e=60] PASS: <17> = {sorted(H17)}, <23> = {sorted(H23)} both pass; sums over <23> = {sorted(sums)} for all 16 units;"
          f" S_60 (n=2) = {res60} equals P-V's table (status of the secondary restatement: OPEN)")
    return True


LOCAL_MARKERS = tuple(x.replace("|", "") for x in ("d|:\\", "c|:\\users", "/ho|me/", "/m|nt/", "/us|ers/", "/t|mp/"))
BANNED = (" solved", " novel", "breakthrough", "universal", "first ", "gcy-2")


def stage8():
    m = open(os.path.join(ROOT, "MANUSCRIPT.md"), encoding="utf-8").read()
    r = open(os.path.join(ROOT, "README.md"), encoding="utf-8").read()
    for n in (4, 6, 8, 10, 12, 14):
        src_map = EXPECTED if n in EXPECTED else EXPECTED_EXT
        s = "{" + ", ".join(str(x) for x in src_map[n][0]) + "}"
        if s not in m or (n in (4, 6, 8) and s not in r):
            return fail("Stage 8 Parity", f"list for n={n} missing from MANUSCRIPT.md or README.md")
    for need in (SLUG, "GCY Standard") + ARXIV:
        if need not in m or need not in r:
            return fail("Stage 8 Parity", f"'{need}' missing from MANUSCRIPT.md or README.md")
    for hyp in ("H1", "H2", "H3", "H4", "H5", "H6", "H7", "H8", "Kan16"):
        if hyp not in m:
            return fail("Stage 8 Parity", f"hypothesis/citation marker '{hyp}' missing from MANUSCRIPT.md")
    for dp, _, fs in os.walk(ROOT):
        for f in fs:
            if f.endswith((".md", ".py", ".c", ".cff", ".txt")) and "__pycache__" not in dp:
                t = open(os.path.join(dp, f), encoding="utf-8").read()
                low = t.lower()
                for bad in LOCAL_MARKERS:
                    if bad in low:
                        return fail("Stage 8 Parity", f"local path marker '{bad}' in {f}")
                if f.endswith((".md", ".cff", ".txt")):
                    for bad in BANNED:
                        if bad in low:
                            return fail("Stage 8 Parity", f"forbidden wording '{bad.strip()}' in {f}")
    print("  [Stage 8 Parity] PASS: lists (n=4..14), slug, GCY Standard, H1..H8 and arXiv identifiers agree; zero GCY-2/banned words/local paths")
    return True


def stage9(CAND, PASSED):
    caught, total = 0, 0
    man = json.load(open(os.path.join(ROOT, "data", "candidates", "manifest.json"), encoding="utf-8"))["lists"]
    _, tp = load_table(4)
    N = 6
    base = PASSED[N]
    # P1 table with one extra residue, P2 one residue missing
    e0, s0 = sorted(tp)[0]
    extra = set(tp) | {(e0, next(x for x in range(e0) if (e0, x) not in tp))}
    missing = set(tp) - {(e0, s0)}
    for t in (extra, missing):
        total += 1
        caught += compare_tables(N, base, t, EXPECTED[4]) is not None
    # P3 candidate list with one true pair deleted
    total += 1
    victim = sorted(base)[0]
    caught += compare_tables(N, base - {victim}, tp, EXPECTED[4]) is not None
    # P4 inserted pair with u^N != 1 ; P5 one byte of the list changed (hash)
    raw, pairs = CAND[4]
    bad_pairs = sorted(pairs + [(7, 3)])
    bad_raw = "".join(f"{e} {u}\n" for e, u in bad_pairs).encode()
    total += 1
    m4 = dict(man["4"], pairs=len(bad_pairs), sha256_uncompressed=hashlib.sha256(bad_raw).hexdigest())
    caught += check_candidates(4, bad_raw, bad_pairs, m4) is not None
    total += 1
    raw2 = raw.replace(b"\n", b"\n\n", 1)
    caught += check_candidates(4, raw2, pairs, man["4"]) is not None
    # P6 Lemma R without "-1 not in <u>" must disagree with P-V on small e (and P-V without (iv) with Lemma R)
    total += 1
    caught += check_reduction(60, drop_iv=True) > 0
    # P7 claimed n=4 list with 420 added
    total += 1
    exp_bad = (EXPECTED[4][0] + [420], EXPECTED[4][1] + 2)
    caught += compare_tables(N, base, tp, exp_bad) is not None
    # P8 a candidate e containing the prime 10007 (no p^(Nr)-1 with p in P_A, r <= 6 is divisible by it)
    total += 1
    caught += check_c1(6, EXPECTED_PA[6], [42 * 10007]) is not None
    if caught != total:
        return fail("Stage 9 Planted", f"only {caught}/{total} planted faults rejected")
    print(f"  [Stage 9 Planted] PASS: {caught}/{total} planted faults rejected (extra residue, missing residue, deleted candidate,"
          f" bad pair, altered list bytes, weakened Lemma R, inflated claim, non-C1 prime power)")
    return True


def rebuild(use_c):
    tmp = tempfile.mkdtemp(prefix="gcy-p91-")
    try:
        ok = True
        for N in (4, 6, 8):
            out = os.path.join(tmp, f"c{N}.json")
            subprocess.run([sys.executable, "-B", "-I", os.path.join(ROOT, "src", "bound.py"), str(N), out],
                           check=True, capture_output=True)
            C = json.load(open(out))
            got = sorted({(c["e"], c["u"]) for c in C["candidates"]})
            ok &= got == read_candidates(N)[1]
            print(f"  [Rebuild] N={N} pure-Python DFS: {len(got)} pairs, identical to shipped list: {got == read_candidates(N)[1]}")
        if use_c:
            exe = os.path.join(tmp, "dfs")
            subprocess.run(["gcc", "-O2", "-w", "-o", exe, os.path.join(ROOT, "src", "dfs.c")], check=True)
            for N in NS:
                blocks = os.path.join(tmp, f"b{N}.txt")
                subprocess.run([sys.executable, "-B", "-I", os.path.join(ROOT, "src", "bound.py"), str(N), os.devnull,
                                "--emit", blocks], check=True, capture_output=True)
                r = subprocess.run([exe], stdin=open(blocks), capture_output=True, text=True, check=True)
                got = sorted({tuple(int(x) for x in ln.split()[1:]) for ln in r.stdout.splitlines() if ln.strip()})
                same = got == read_candidates(N)[1]
                ok &= same
                print(f"  [Rebuild] N={N} C DFS: {len(got)} pairs, identical to shipped list: {same}")
        return ok
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def stage10():
    cfile = os.path.join(ROOT, "data", "completeness_N12_N14_N16.json")
    if not os.path.isfile(cfile):
        return fail("Stage 10 Alg1+Ext", "data/completeness_N12_N14_N16.json missing")
    comp = json.load(open(cfile, encoding="utf-8"))
    for key, n_dim in (("N12", 10), ("N14", 12), ("N16", 14)):
        sec = comp.get(key, {})
        got_pass = {int(k): sorted(v) for k, v in sec.get("pass_table", {}).items()}
        _, tp = load_table(n_dim)
        tp_map = {}
        for ee, mm in tp:
            tp_map.setdefault(ee, []).append(mm)
        tp_map = {k: sorted(v) for k, v in tp_map.items()}
        if got_pass != tp_map:
            return fail("Stage 10 Alg1+Ext", f"{key}: pass_table differs from data/tables/exceptional_n{n_dim}.json")
        if sorted(got_pass) != EXPECTED_EXT[n_dim][0]:
            return fail("Stage 10 Alg1+Ext", f"{key}: denominators differ from EXPECTED_EXT[{n_dim}]")
    r = subprocess.run([sys.executable, "-B", "-O", "-I", os.path.join(ROOT, "scripts", "verify_alg1_all.py")],
                       capture_output=True, text=True)
    if r.returncode != 0 or "ALL_ALG1_V2_VERIFIED" not in r.stdout:
        return fail("Stage 10 Alg1+Ext", f"verify_alg1_all.py failed rc={r.returncode}: {r.stdout} {r.stderr}")
    line = [l for l in r.stdout.splitlines() if "ALL_ALG1_V2_VERIFIED" in l][-1]
    print(f"  [Stage 10 Alg1+Ext] PASS: completeness_N12_N14_N16.json matches tables; {line.strip()}")
    return True


def main(argv):
    full = "--full" in argv
    t0 = time.time()
    print(f"Verifying bundle: {SLUG}")
    if not stage0():
        print("VERIFICATION_FAILED")
        return 1
    CAND = {N: read_candidates(N) for N in NS}
    PASSED = {}
    stages = [stage1(), stage2(CAND)]
    stages.append(stage3(CAND, PASSED) if all(stages) else False)
    if all(stages):
        stages += [stage4(CAND, PASSED, 3000 if full else 1000), stage5(CAND), stage6(full), stage7(), stage8(),
                   stage9(CAND, PASSED), stage10()]
    if all(stages) and ("--rebuild" in argv or "--rebuild-c" in argv):
        stages.append(rebuild("--rebuild-c" in argv))
    print(f"  elapsed {time.time() - t0:.0f}s")
    if all(stages):
        print("ALL_STAGES_PASSED")
        return 0
    print("VERIFICATION_FAILED")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
