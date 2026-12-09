#!/usr/bin/env python3
"""Reproducible demonstration suite for the UACD (zizorobotics/pvsnp) audit.
Runs the repo's unmodified quartic_bridge_SAT.py / Closure4 inside WSL2
against independent exact verifiers (DSATUR 3-colouring and mod-2 parity).

Authentication boundary (PNP-R14-05): Source SHA-256 pins authenticate the named upstream source files on disk at check time; they are not full execution-environment authentication (module cache, transitive imports, dependency trust, and TOCTOU races lie outside source-pin scope).
Single authenticated entrypoint (B13-R10.1 / B13-R13): library-only module; direct execution refuses with exit code 2 before any import or I/O. Invoke authenticated replay via 'python3 -B -O -I -S verify.py --extended-n36'.
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write(
        "Direct execution refused (B13-R10.1): run 'python3 -B -O -I -S verify.py' "
        "(or 'python3 -B -O -I -S verify.py --extended-n36') from the package root instead.\n"
    )
    raise SystemExit(2)

import argparse
import hashlib
import importlib
import json
import os
import random
import signal
import subprocess
import sys
import tempfile
import time
from itertools import combinations, product

REPO_EXP = os.environ.get("PVSNP_EXPERIMENTS_DIR", "experiments")
EXPECTED_QBS_SHA256 = "1578d59de98e1a333021ae3750e4aeda86f9b4302914d97518244acabfea1e25"
EXPECTED_QB_SHA256 = "db164cda29360a58381112a98353a88eaae1f02ec53b05ba94e6452674a7834b"


def sha256_file(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def authenticate_upstream_files(repo_exp):
    """Fail-closed SHA-256 check of pinned upstream source files on disk before import/execution.

    Note (PNP-R14-05): Source SHA-256 pins authenticate the named upstream source files on disk at check time; they are not full execution-environment authentication (module cache, transitive imports, dependency trust, and TOCTOU races lie outside source-pin scope).
    """
    solver_path = os.path.join(repo_exp, "quartic_bridge_SAT.py")
    bridge_path = os.path.join(repo_exp, "quartic_bridge.py")
    require(os.path.isfile(solver_path), f"Missing upstream solver file: {solver_path}")
    require(os.path.isfile(bridge_path), f"Missing upstream bridge file: {bridge_path}")
    solver_sha = sha256_file(solver_path)
    bridge_sha = sha256_file(bridge_path)
    require(
        solver_sha == EXPECTED_QBS_SHA256,
        f"quartic_bridge_SAT.py SHA-256 mismatch before import/execution: got {solver_sha}, expected {EXPECTED_QBS_SHA256}",
    )
    require(
        bridge_sha == EXPECTED_QB_SHA256,
        f"quartic_bridge.py SHA-256 mismatch before import/execution: got {bridge_sha}, expected {EXPECTED_QB_SHA256}",
    )
    return solver_sha, bridge_sha


def load_authenticated_qbs(repo_exp):
    """Authenticate pinned upstream files first, then dynamically import quartic_bridge_SAT."""
    authenticate_upstream_files(repo_exp)
    if repo_exp not in sys.path:
        sys.path.insert(0, repo_exp)
    return importlib.import_module("quartic_bridge_SAT")


class TimeoutErr(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def run_with_timeout(sec, fn, *args, **kwargs):
    def handler(signum, frame):
        raise TimeoutErr()
    old = signal.signal(signal.SIGALRM, handler)
    signal.alarm(sec)
    try:
        return fn(*args, **kwargs)
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)


def dsatur_3col(n, edges):
    """Exact backtracking 3-colourability solver with DSATUR + symmetry breaking."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    def go(left, c0, c1, c2):
        if not left:
            return True
        cs = (c0, c1, c2)
        best = -1
        vb = 0
        opts = 0
        z = left
        while z:
            b = z & -z
            z ^= b
            v = b.bit_length() - 1
            used = sum(1 << i for i, c in enumerate(cs) if adj[v] & c)
            avail = 7 ^ used
            if not avail:
                return False
            score = used.bit_count() * n + adj[v].bit_count()
            if score > best:
                best = score
                vb = b
                opts = avail
        for i, c in enumerate(cs):
            if opts & (1 << i):
                if go(left ^ vb, c0 | vb if i == 0 else c0, c1 | vb if i == 1 else c1, c2 | vb if i == 2 else c2):
                    return True
                if not c:
                    break
        return False

    return go((1 << n) - 1, 0, 0, 0)


def has_k4(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for u, v in edges:
        common = adj[u] & adj[v]
        if common.bit_count() >= 2:
            vs = [w for w in range(n) if (common >> w) & 1]
            for a, b in combinations(vs, 2):
                if (adj[a] >> b) & 1:
                    return True
    return False


def rand_k_regular(n, k, seed):
    rng = random.Random(seed)
    for _ in range(500):
        stubs = [v for v in range(n) for _ in range(k)]
        rng.shuffle(stubs)
        edges = set()
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v:
                ok = False
                break
            e = (u, v) if u < v else (v, u)
            if e in edges:
                ok = False
                break
            edges.add(e)
        if ok:
            return sorted(edges)
    return None


def build_fphp_3col(pigeons, holes):
    edges = [(0, 1), (0, 2), (1, 2)]
    nxt = 3
    x = {}
    for p in range(pigeons):
        for h in range(holes):
            x[(p, h)] = nxt
            edges.append((nxt, 2))
            nxt += 1

    def add_not_both_true(u, v):
        nonlocal nxt
        a, b = nxt, nxt + 1
        nxt += 2
        edges.extend([(u, a), (v, b), (a, b), (a, 2), (b, 2)])

    def add_at_least_one(lits):
        nonlocal nxt
        cur = lits[0]
        for l in lits[1:]:
            p, q, r = nxt, nxt + 1, nxt + 2
            nxt += 3
            edges.extend([(cur, p), (l, q), (p, q), (p, r), (q, r), (r, 2)])
            cur = r
        edges.append((cur, 1))

    for p in range(pigeons):
        add_at_least_one([x[(p, h)] for h in range(holes)])
    for p in range(pigeons):
        for h1 in range(holes):
            for h2 in range(h1 + 1, holes):
                add_not_both_true(x[(p, h1)], x[(p, h2)])
    for h in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                add_not_both_true(x[(p1, h)], x[(p2, h)])
    return nxt, sorted(set(tuple(sorted(e)) for e in edges))


def verify_tseitin_unsat(nv, edges, charges):
    """Independent parity proof + exact brute force for small m <= 20."""
    # Sum of all vertex parity equations mod 2 is 0 = sum(charges) mod 2.
    parity_sum = sum(charges) % 2
    require(parity_sum == 1, "Tseitin charges must sum to 1 mod 2")
    m = len(edges)
    if m <= 20:
        inc = [[] for _ in range(nv)]
        for idx, (u, v) in enumerate(edges):
            inc[u].append(idx)
            inc[v].append(idx)
        for assign in range(1 << m):
            ok = True
            for v in range(nv):
                s = sum((assign >> idx) & 1 for idx in inc[v]) % 2
                if s != charges[v]:
                    ok = False
                    break
            if ok:
                raise ValueError("Tseitin instance unexpectedly satisfiable")
    return True


def run_cli_instance(obj, timeout_s=20, repo_exp=None):
    exp_dir = REPO_EXP if repo_exp is None else repo_exp
    authenticate_upstream_files(exp_dir)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        json.dump(obj, tf)
        path = tf.name
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            ["python3", os.path.join(exp_dir, "quartic_bridge_SAT.py"), path],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        dt = time.perf_counter() - t0
        if proc.returncode != 0:
            return {"verdict": "ERROR", "stderr": proc.stderr, "wall_s": dt}
        out = json.loads(proc.stdout)
        out["cli_wall_s"] = dt
        return out
    except subprocess.TimeoutExpired:
        return {"verdict": "TIMEOUT", "reason": f"exceeded {timeout_s}s CLI timeout", "cli_wall_s": float(timeout_s)}
    finally:
        os.unlink(path)


def run_extended_n36(repo_exp=None):
    """Reproduce the standalone 300s-capped 5-regular n=36 K4-free UNSAT run."""
    exp_dir = REPO_EXP if repo_exp is None else repo_exp
    authenticate_upstream_files(exp_dir)
    n, seed = 36, 336002
    es = rand_k_regular(n, 5, seed)
    require(es and not has_k4(n, es), 'Requirement failed: es and not has_k4(n, es)')
    t0 = time.perf_counter()
    sat = dsatur_3col(n, es)
    ds_s = time.perf_counter() - t0
    require(not sat, 'Requirement failed: not sat')
    res = run_cli_instance({"type": "graph", "n": n, "edges": es}, timeout_s=300, repo_exp=exp_dir)
    authenticate_upstream_files(exp_dir)
    rec = {
        "suite": "5reg_k4free_unsat_extended_300s",
        "timeout_cap_s": 300,
        "n": n,
        "m": len(es),
        "seed": seed,
        "truth": "UNSAT",
        "dsatur_s": ds_s,
        **res,
    }
    print(json.dumps(rec, indent=2), flush=True)
    return rec


def main():
    parser = argparse.ArgumentParser(description="UACD (zizorobotics/pvsnp) reproducible audit suite")
    parser.add_argument(
        "--extended-n36",
        action="store_true",
        help="Run only the standalone 300s-capped 5-regular n=36 seed=336002 check",
    )
    args = parser.parse_args()
    if args.extended_n36:
        run_extended_n36()
        return

    solver_sha, bridge_sha = authenticate_upstream_files(REPO_EXP)
    qbs = load_authenticated_qbs(REPO_EXP)
    print(f"quartic_bridge_SAT.py sha256: {solver_sha}")
    print(f"quartic_bridge.py     sha256: {bridge_sha}")

    records = []

    # ---- Suite A1: Non-3-colourable 4-regular K4-free graphs ----
    print("\n=== Suite A1: Non-3-colourable 4-regular K4-free graphs ===", flush=True)
    seeds_4reg = [
        (10, 60003),
        (14, 64013),
        (18, 68066),
        (22, 72009),
        (26, 77222),
        (30, 80574),
        (34, 84543),
    ]
    for n, seed in seeds_4reg:
        es = rand_k_regular(n, 4, seed)
        require(es and not has_k4(n, es), 'Requirement failed: es and not has_k4(n, es)')
        t0 = time.perf_counter()
        sat = dsatur_3col(n, es)
        ds_s = time.perf_counter() - t0
        require(not sat, 'Requirement failed: not sat')
        res = run_cli_instance({"type": "graph", "n": n, "edges": es}, timeout_s=20)
        rec = {"suite": "4reg_k4free_unsat", "n": n, "m": len(es), "seed": seed, "truth": "UNSAT", "dsatur_s": ds_s, **res}
        records.append(rec)
        print(f"n={n:2d} m={len(es):3d} seed={seed} truth=UNSAT dsatur={ds_s:.4f}s | uacd={res['verdict']} wall={res.get('cli_wall_s'):.3f}s mult={res.get('multiplications')}", flush=True)

    # Brinkmann graph (21 vertices, 4-regular, girth 5, chromatic number 4)
    brink = []
    for i in range(7):
        brink.append((i, (i + 2) % 7))
        brink.append((7 + i, 7 + (i + 1) % 7))
        brink.append((14 + i, i))
        brink.append((14 + i, (i + 1) % 7))
        brink.append((14 + i, 7 + i))
        brink.append((14 + i, 7 + (i + 3) % 7))
    brink = sorted(set(tuple(sorted(e)) for e in brink))
    t0 = time.perf_counter()
    require(not dsatur_3col(21, brink), 'Requirement failed: not dsatur_3col(21, brink)')
    ds_s = time.perf_counter() - t0
    res = run_cli_instance({"type": "graph", "n": 21, "edges": brink}, timeout_s=20)
    records.append({"suite": "brinkmann_girth5", "n": 21, "m": len(brink), "seed": None, "truth": "UNSAT", "dsatur_s": ds_s, **res})
    print(f"Brinkmann n=21 m={len(brink)} truth=UNSAT dsatur={ds_s:.4f}s | uacd={res['verdict']} wall={res.get('cli_wall_s'):.3f}s mult={res.get('multiplications')}", flush=True)

    # ---- Suite A2: Non-3-colourable 5-regular K4-free graphs (showing TIMEOUT wall) ----
    print("\n=== Suite A2: Non-3-colourable 5-regular K4-free graphs ===", flush=True)
    seeds_5reg = [
        (12, 92005),
        (16, 96004),
        (20, 100001),
        (24, 104000),
        (28, 328000),
        (32, 332004),
        (36, 336002),
        (40, 340000),
        (44, 344004),
        (48, 348000),
    ]
    for n, seed in seeds_5reg:
        es = rand_k_regular(n, 5, seed)
        require(es and not has_k4(n, es), 'Requirement failed: es and not has_k4(n, es)')
        t0 = time.perf_counter()
        sat = dsatur_3col(n, es)
        ds_s = time.perf_counter() - t0
        require(not sat, 'Requirement failed: not sat')
        res = run_cli_instance({"type": "graph", "n": n, "edges": es}, timeout_s=20)
        rec = {"suite": "5reg_k4free_unsat", "n": n, "m": len(es), "seed": seed, "truth": "UNSAT", "dsatur_s": ds_s, **res}
        records.append(rec)
        print(f"n={n:2d} m={len(es):3d} seed={seed} truth=UNSAT dsatur={ds_s:.4f}s | uacd={res['verdict']} wall={res.get('cli_wall_s'):.3f}s mult={res.get('multiplications')}", flush=True)

    # ---- Suite A3: Satisfiable 4-regular graphs & repo's own SAT->UNDECIDED example ----
    print("\n=== Suite A3: 3-colourable 4-regular graphs (SAT) ===", flush=True)
    for n in [14, 18, 22]:
        for s in range(50):
            seed = 700000 + 100 * n + s
            es = rand_k_regular(n, 4, seed)
            if es and dsatur_3col(n, es):
                t0 = time.perf_counter()
                require(dsatur_3col(n, es), 'Requirement failed: dsatur_3col(n, es)')
                ds_s = time.perf_counter() - t0
                res = run_cli_instance({"type": "graph", "n": n, "edges": es}, timeout_s=20)
                rec = {"suite": "4reg_sat", "n": n, "m": len(es), "seed": seed, "truth": "SAT", "dsatur_s": ds_s, **res}
                records.append(rec)
                print(f"n={n:2d} m={len(es):3d} seed={seed} truth=SAT   dsatur={ds_s:.4f}s | uacd={res['verdict']} wall={res.get('cli_wall_s'):.3f}s probes={res.get('probes')}", flush=True)
                break

    # ---- Suite B: Lauria-Nordstrom-style FPHP-to-3COL gadget instances ----
    print("\n=== Suite B: FPHP-to-3COL gadget instances ===", flush=True)
    for p, h, truth_expected in [(2, 2, "SAT"), (3, 2, "UNSAT"), (4, 3, "UNSAT")]:
        n, es = build_fphp_3col(p, h)
        t0 = time.perf_counter()
        sat = dsatur_3col(n, es)
        ds_s = time.perf_counter() - t0
        require((sat and truth_expected == "SAT") or (not sat and truth_expected == "UNSAT"), 'Requirement failed: (sat and truth_expected == "SAT") or (not sat and truth_expected == "UNSAT")')
        res = run_cli_instance({"type": "graph", "n": n, "edges": es}, timeout_s=20)
        rec = {"suite": "fphp_3col", "pigeons": p, "holes": h, "n": n, "m": len(es), "truth": truth_expected, "dsatur_s": ds_s, **res}
        records.append(rec)
        print(f"FPHP({p}->{h}) n={n:2d} m={len(es):3d} truth={truth_expected:5s} dsatur={ds_s:.4f}s | uacd={res['verdict']} wall={res.get('cli_wall_s'):.3f}s", flush=True)

    # ---- Suite C: Tseitin parity contradictions on 4-regular graphs (UNSAT -> UNDECIDED) ----
    print("\n=== Suite C: Tseitin parity on 4-regular graphs (ILP mode: UNSAT -> UNDECIDED) ===", flush=True)
    tseitin_cases = [
        ("Tseitin_K44", 8, [(i, 4 + j) for i in range(4) for j in range(4)]),
        ("Tseitin_K55_minus_M", 10, [(i, 5 + j) for i in range(5) for j in range(5) if i != j]),
        ("Tseitin_Bip66_4reg", 12, sorted(set((i, 6 + (i + s) % 6) for i in range(6) for s in (0, 1, 2, 4)))),
    ]
    for name, nv, edges in tseitin_cases:
        charges = [1 if v == 0 else 0 for v in range(nv)]
        verify_tseitin_unsat(nv, edges, charges)
        inc = [[] for _ in range(nv)]
        for idx, (u, v) in enumerate(edges):
            inc[u].append(idx)
            inc[v].append(idx)
        m = len(edges)
        constraints = []
        for v in range(nv):
            target = charges[v]
            vars_v = inc[v]
            for vals in product((0, 1), repeat=4):
                if (sum(vals) % 2) != target:
                    weights = [1 if b else -1 for b in vals]
                    rhs = sum(vals) - 1
                    constraints.append([vars_v, weights, rhs])
        # Verify EquationClosure fixed-point directly too
        eqs = qbs.binary_equations(m)
        for v in range(nv):
            target = charges[v]
            vars_v = inc[v]
            for vals in product((0, 1), repeat=4):
                if (sum(vals) % 2) != target:
                    p = {(): 1}
                    for var, val in zip(vars_v, vals):
                        p = qbs.multiply(p, {(var,): 1} if val else {(): 1, (var,): 2})
                    eqs.append(p)
        C = qbs.EquationClosure(m, eqs)
        closed_ok = C.verify_closed([]) if not C.refuted else False
        res = run_cli_instance({"type": "ilp", "n": m, "constraints": constraints}, timeout_s=20)
        rec = {
            "suite": "tseitin_4reg_ilp",
            "name": name,
            "nv": nv,
            "n_vars": m,
            "truth": "UNSAT",
            "closure_refuted": C.refuted,
            "closure_rank": len(C.rows),
            "closure_cols": len(C.mons),
            "verify_closed": closed_ok,
            **res,
        }
        records.append(rec)
        print(f"{name:20s} nv={nv:2d} vars={m:2d} truth=UNSAT closed_rank={len(C.rows)}/{len(C.mons)} verify_closed={closed_ok} | uacd={res['verdict']} wall={res.get('cli_wall_s'):.3f}s", flush=True)

    # Confirm pinned upstream solver files remained unmodified after execution
    post_solver_sha, post_bridge_sha = authenticate_upstream_files(REPO_EXP)
    require(post_solver_sha == EXPECTED_QBS_SHA256, "Post-run quartic_bridge_SAT.py SHA-256 mismatch")
    require(post_bridge_sha == EXPECTED_QB_SHA256, "Post-run quartic_bridge.py SHA-256 mismatch")

    out = {
        "quartic_bridge_SAT_sha256": solver_sha,
        "quartic_bridge_sha256": bridge_sha,
        "records": records,
    }
    return out
