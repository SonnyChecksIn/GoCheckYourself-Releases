#!/usr/bin/env python3
"""
Standalone zero-float pure-stdlib verifier for the Erdos-Turan K4^(3) N=6
flag-algebra SDP certificate (gcy_erdos_turan_k43_v1).

Independently checks from first principles (zero trust in helper tables):
  1. Exact canonical enumeration of all 964 unlabeled K4^(3)-free 3-graphs on N=6
     via provably exhaustive N=5 -> N=6 extension and S_6 canonicalization.
  2. Exact canonical enumeration of all 6 flag blocks (k in {0,2,4}, m=(6+k)/2)
     and full recomputation of every model's flag-product matrix entries.
  3. Exact integer symmetry, strict positive lower-triangular diagonal of P_t,
     and strict integer Gershgorin diagonal dominance of B_t = P_t * M_t * P_t^T
     (certifying M_t > 0, hence PSD, via Sylvester congruence + Gershgorin).
  4. Exact integer supremum across all 964 models with common denominator D = L_CM * S_M:
     edge_density(H) + sum_t Tr(M_t * F_t(H)) <= bound_num / bound_den < 561666 / 1000000.
  5. Optional SHA256SUMS.txt 1-to-1 manifest check (--check-manifest) and
     10 planted-fault negative controls (--self-test).
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import itertools
import json
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


def _triples_of(n: int) -> list[tuple[int, int, int]]:
    return [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)]


def enumerate_canonical_n6_k4free() -> list[int]:
    """Enumerate all unlabeled K4^(3)-free 3-graphs on 6 vertices using pure integer bitmasks."""
    tr6 = _triples_of(6)
    idx6 = {t: idx for idx, t in enumerate(tr6)}
    k4_6 = [
        (1 << idx6[(a, b, c)])
        | (1 << idx6[(a, b, d)])
        | (1 << idx6[(a, c, d)])
        | (1 << idx6[(b, c, d)])
        for a, b, c, d in itertools.combinations(range(6), 4)
    ]

    perms6_tables = []
    for p in itertools.permutations(range(6)):
        bm = [idx6[tuple(sorted((p[a], p[b], p[c])))] for a, b, c in tr6]
        lo = [sum(1 << bm[i] for i in range(10) if (m >> i) & 1) for m in range(1024)]
        hi = [sum(1 << bm[10 + i] for i in range(10) if (m >> i) & 1) for m in range(1024)]
        perms6_tables.append((lo, hi))

    tr5 = _triples_of(5)
    idx5_in6 = [idx6[t] for t in tr5]
    k4_5 = [
        sum(1 << idx6[tuple(sorted(tri))] for tri in itertools.combinations(quad, 3))
        for quad in itertools.combinations(range(5), 4)
    ]
    perms5_tables = []
    for p in itertools.permutations(range(5)):
        p6 = p + (5,)
        bm = [idx6[tuple(sorted((p6[a], p6[b], p6[c])))] for a, b, c in tr5]
        perms5_tables.append([sum(1 << bm[i] for i in range(10) if (m >> i) & 1) for m in range(1024)])

    g5_canon = []
    for m in range(1024):
        g5 = sum(1 << idx5_in6[i] for i in range(10) if (m >> i) & 1)
        if any((g5 & km) == km for km in k4_5):
            continue
        if min(tbl[m] for tbl in perms5_tables) == g5:
            g5_canon.append(g5)

    tr_v5 = [idx6[(i, j, 5)] for i in range(5) for j in range(i + 1, 5)]
    v5_masks = [sum(1 << tr_v5[i] for i in range(10) if (m >> i) & 1) for m in range(1024)]

    seen6: set[int] = set()
    models6: set[int] = set()
    for g5 in g5_canon:
        for ext in v5_masks:
            g = g5 | ext
            if g in seen6:
                continue
            if any((g & km) == km for km in k4_6):
                continue
            gl, gh = g & 1023, g >> 10
            canon = g
            for lo, hi in perms6_tables:
                ng = lo[gl] | hi[gh]
                seen6.add(ng)
                if ng < canon:
                    canon = ng
            models6.add(canon)
    return sorted(models6)


def compute_exact_flag_blocks(models6: list[int]) -> list[dict]:
    """Independently compute all k in {0,2,4} canonical types, flags, and model flag-product entries."""
    tr6 = _triples_of(6)
    idx6 = {t: idx for idx, t in enumerate(tr6)}
    blocks: list[dict] = []

    for prefix, k, m in [("s0", 0, 3), ("s2", 2, 4), ("s4", 4, 5)]:
        tr_k = _triples_of(k)
        n_tr_k = len(tr_k)
        idx_k = {t: idx for idx, t in enumerate(tr_k)}

        tr_m = _triples_of(m)
        n_tr_m = len(tr_m)
        idx_m = {t: idx for idx, t in enumerate(tr_m)}

        k4_m = [
            sum(1 << idx_m[tuple(sorted(tri))] for tri in itertools.combinations(quad, 3))
            for quad in itertools.combinations(range(m), 4)
        ]

        # Canonical K4-free types on 0..k-1
        if k < 3:
            types_canon = [0]
        else:
            t_bms = []
            for p in itertools.permutations(range(k)):
                t_bms.append([idx_k[tuple(sorted((p[a], p[b], p[c])))] for a, b, c in tr_k])
            types_canon = []
            for tg in range(1 << n_tr_k):
                if k == 4 and tg == 15:
                    continue
                best = tg
                for bm in t_bms:
                    ng = 0
                    for i in range(n_tr_k):
                        if (tg >> i) & 1:
                            ng |= 1 << bm[i]
                    if ng < best:
                        best = ng
                if best == tg:
                    types_canon.append(tg)

        type_to_id = {tm: ti for ti, tm in enumerate(types_canon)}

        # Enumerate canonical m-vertex flags per type and direct O(1) fg -> local_flag_id lookup
        u_bms = []
        for tail in itertools.permutations(range(k, m)):
            q = tuple(range(k)) + tail
            u_bms.append([idx_m[tuple(sorted((q[a], q[b], q[c])))] for a, b, c in tr_m])

        sub_bits = [idx_m[t] for t in tr_k]
        type_flags: list[dict[int, int]] = [dict() for _ in types_canon]
        n_flags_list: list[int] = [0 for _ in types_canon]

        for fg in range(1 << n_tr_m):
            if any((fg & km) == km for km in k4_m):
                continue
            sub = 0
            for ik, bm in enumerate(sub_bits):
                if (fg >> bm) & 1:
                    sub |= 1 << ik
            if sub not in type_to_id:
                continue
            ti = type_to_id[sub]
            canon = fg
            for bm in u_bms:
                ng = 0
                for i in range(n_tr_m):
                    if (fg >> i) & 1:
                        ng |= 1 << bm[i]
                if ng < canon:
                    canon = ng
            fmap = type_flags[ti]
            if canon not in fmap:
                fmap[canon] = n_flags_list[ti]
                n_flags_list[ti] += 1
            fmap[fg] = fmap[canon]

        # Enumerate ordered roots + (A, B) splits
        take = m - k
        denom = 1
        for v in range(6, 6 - k, -1):
            denom *= v
        comb = 1
        for r in range(take):
            comb = comb * (6 - k - r) // (r + 1)
        denom *= comb

        specs = []
        for root_v in itertools.permutations(range(6), k):
            used = set(root_v)
            rest = [v for v in range(6) if v not in used]
            root_pairs = [
                (idx6[tuple(sorted((root_v[a], root_v[b], root_v[c])))], ik)
                for ik, (a, b, c) in enumerate(tr_k)
            ]
            for a_set in itertools.combinations(rest, take):
                b_set = [v for v in rest if v not in a_set]
                mapA = root_v + a_set
                mapB = root_v + tuple(b_set)
                trA = [idx6[tuple(sorted((mapA[a], mapA[b], mapA[c])))] for a, b, c in tr_m]
                trB = [idx6[tuple(sorted((mapB[a], mapB[b], mapB[c])))] for a, b, c in tr_m]
                specs.append((root_pairs, trA, trB))

        # Accumulate exact integer counts for all types in this family simultaneously
        n_types = len(types_canon)
        all_mats = [[[] for _ in range(len(models6))] for _ in range(n_types)]

        for hi, g in enumerate(models6):
            cnts = [[0] * (n_flags_list[ti] * n_flags_list[ti]) for ti in range(n_types)]
            for root_pairs, trA, trB in specs:
                rk = 0
                for b6, ik in root_pairs:
                    if (g >> b6) & 1:
                        rk |= 1 << ik
                ti = type_to_id.get(rk)
                if ti is None:
                    continue
                fA = 0
                fB = 0
                for i in range(n_tr_m):
                    if (g >> trA[i]) & 1:
                        fA |= 1 << i
                    if (g >> trB[i]) & 1:
                        fB |= 1 << i
                fmap = type_flags[ti]
                idA = fmap[fA]
                idB = fmap[fB]
                nf = n_flags_list[ti]
                cnts[ti][idA * nf + idB] += 1

            for ti in range(n_types):
                nf = n_flags_list[ti]
                c = cnts[ti]
                sparse = []
                for a in range(nf):
                    da = c[a * nf + a]
                    if da:
                        sparse.append([a, a, da])
                    for b in range(a + 1, nf):
                        val = c[a * nf + b] + c[b * nf + a]
                        if val:
                            sparse.append([a, b, val])
                all_mats[ti][hi] = sparse

        for ti, tm in enumerate(types_canon):
            blocks.append(
                {
                    "name": f"{prefix}_t{ti}",
                    "k": k,
                    "m": m,
                    "type_mask": tm,
                    "n_flags": n_flags_list[ti],
                    "denom": denom,
                    "mats": all_mats[ti],
                }
            )

    return blocks


def verify_cert(cert: dict, skip_enum: bool = False) -> dict:
    """Strictly verify every algebraic & combinatorial invariant of k43_cert.json using pure int arithmetic."""
    if cert.get("schema") != "gcy_erdos_turan_k43_v1":
        raise ValueError(f"Bad schema: {cert.get('schema')}")
    if cert.get("n") != 6:
        raise ValueError(f"Expected n=6, got {cert.get('n')}")

    S_M = int(cert["S_M"])
    S_P = int(cert["S_P"])
    L_CM = int(cert["L_CM"])
    if S_M <= 0 or S_P <= 0 or L_CM <= 0:
        raise ValueError("Non-positive scale parameter")

    models_mask = cert["models_mask"]
    edges = cert["edges"]
    n_mod = cert["n_models"]
    if not (isinstance(models_mask, list) and isinstance(edges, list) and len(models_mask) == n_mod and len(edges) == n_mod):
        raise ValueError("Model/edge length mismatch")
    if len(set(models_mask)) != n_mod:
        raise ValueError("Duplicate model mask detected")

    # Verify edge counts equal popcount of canonical masks
    for hi, (m, e) in enumerate(zip(models_mask, edges)):
        if not (isinstance(m, int) and 0 <= m < (1 << 20)):
            raise ValueError(f"Invalid mask at {hi}")
        if int(m).bit_count() != e:
            raise ValueError(f"Edge popcount mismatch at model {hi}")

    blocks = cert["blocks"]
    if len(blocks) != 6:
        raise ValueError(f"Expected 6 flag blocks, got {len(blocks)}")

    # 1. Independently re-enumerate all 964 K4-free N=6 models and all 6 flag blocks
    if not skip_enum:
        ref_models = enumerate_canonical_n6_k4free()
        if ref_models != models_mask:
            raise ValueError(f"Model set mismatch: ref={len(ref_models)} vs cert={len(models_mask)}")
        ref_blocks = compute_exact_flag_blocks(ref_models)
        for rb, cb in zip(ref_blocks, blocks):
            for key in ("name", "k", "m", "type_mask", "n_flags", "denom"):
                if rb[key] != cb[key]:
                    raise ValueError(f"Block {cb['name']} metadata mismatch on {key}: {rb[key]} vs {cb[key]}")
            if rb["mats"] != cb["mats"]:
                raise ValueError(f"Block {cb['name']} flag-product matrix mismatch against independent enumeration")

    # 2. Verify exact integer PSD via Sylvester congruence P_t * M_t * P_t^T + Gershgorin diagonal dominance
    min_margin_overall = None
    for blk in blocks:
        bname = blk["name"]
        nf = int(blk["n_flags"])
        denom = int(blk["denom"])
        if L_CM % denom != 0:
            raise ValueError(f"L_CM {L_CM} not divisible by block denom {denom}")

        M = blk["M_int"]
        P = blk["P_int"]
        if len(M) != nf or len(P) != nf:
            raise ValueError(f"Dimension mismatch in block {bname}")
        for i in range(nf):
            if len(M[i]) != nf or len(P[i]) != nf:
                raise ValueError(f"Row length mismatch in block {bname}")
            if not isinstance(P[i][i], int) or P[i][i] <= 0:
                raise ValueError(f"Non-positive P_int diagonal at {bname}[{i},{i}]")
            for j in range(i + 1, nf):
                if P[i][j] != 0:
                    raise ValueError(f"P_int not lower triangular at {bname}[{i},{j}]={P[i][j]}")
                if M[i][j] != M[j][i]:
                    raise ValueError(f"M_int not symmetric at {bname}[{i},{j}]")

        # Compute G = (P * M) * P^T in exact arbitrary-precision Python ints
        PM = [[0] * nf for _ in range(nf)]
        for i in range(nf):
            Pi = P[i]
            for j in range(nf):
                s = 0
                for l in range(i + 1):  # P is lower triangular
                    if Pi[l]:
                        s += Pi[l] * M[l][j]
                PM[i][j] = s

        blk_min_margin = None
        for i in range(nf):
            Pi_row = P[i]
            PMi = PM[i]
            # G[i, i]
            diag = 0
            for l in range(i + 1):
                diag += PMi[l] * Pi_row[l]
            off_abs = 0
            for j in range(nf):
                if j == i:
                    continue
                Pj = P[j]
                g_ij = 0
                for l in range(j + 1):
                    g_ij += PMi[l] * Pj[l]
                off_abs += abs(g_ij)
            margin = diag - off_abs
            if margin <= 0:
                raise ValueError(f"Gershgorin dominance failed on {bname} row {i}: margin={margin}")
            if blk_min_margin is None or margin < blk_min_margin:
                blk_min_margin = margin
        if min_margin_overall is None or blk_min_margin < min_margin_overall:
            min_margin_overall = blk_min_margin

    # 3. Verify exact integer bound over all 964 K4^(3)-free models
    D_TOT = L_CM * S_M
    bound_num = int(cert["bound_num"])
    bound_den = int(cert["bound_den"])
    max_num = -1
    worst_h = -1
    for h in range(n_mod):
        lhs_num = int(edges[h]) * (L_CM // 20) * S_M
        for blk in blocks:
            mult = L_CM // int(blk["denom"])
            Mt = blk["M_int"]
            acc = 0
            for a, b, cnt in blk["mats"][h]:
                acc += int(Mt[a][b]) * int(cnt)
            lhs_num += mult * acc
        # Check lhs_num / D_TOT <= bound_num / bound_den via exact cross-multiplication
        if lhs_num * bound_den > bound_num * D_TOT:
            raise ValueError(f"Bound violated at model {h}: {lhs_num}/{D_TOT} > {bound_num}/{bound_den}")
        if lhs_num > max_num:
            max_num = lhs_num
            worst_h = h

    # Verify strict Razborov threshold < 561666 / 1000000
    if not (bound_num * 1_000_000 < 561_666 * bound_den):
        raise ValueError(f"Bound {bound_num}/{bound_den} is not strictly < 0.561666")

    exact_frac = Fraction(bound_num, bound_den)
    return {
        "n_models": n_mod,
        "n_blocks": len(blocks),
        "min_gershgorin_margin": min_margin_overall,
        "exact_bound": f"{exact_frac.numerator}/{exact_frac.denominator}",
        "worst_h": worst_h,
    }


def check_manifest(bundle_root: Path) -> int:
    sums_path = bundle_root / "SHA256SUMS.txt"
    if not sums_path.exists():
        raise FileNotFoundError(f"Missing {sums_path}")
    recorded: dict[str, str] = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.split("  ", 1)
        recorded[rel] = digest.lower()

    actual: dict[str, str] = {}
    for p in sorted(bundle_root.rglob("*")):
        if p.is_file():
            rel = p.relative_to(bundle_root).as_posix()
            if rel == "SHA256SUMS.txt":
                continue
            actual[rel] = hashlib.sha256(p.read_bytes()).hexdigest().lower()

    if set(recorded.keys()) != set(actual.keys()):
        missing = sorted(set(actual.keys()) - set(recorded.keys()))
        extra = sorted(set(recorded.keys()) - set(actual.keys()))
        raise ValueError(f"Manifest path mismatch: missing={missing}, extra={extra}")
    for rel, exp in recorded.items():
        if actual[rel] != exp:
            raise ValueError(f"SHA-256 mismatch on {rel}: {actual[rel]} != {exp}")
    return len(recorded)


def run_self_test(cert: dict, bundle_root: Path | None) -> None:
    """Run 10 planted-fault negative controls; every control MUST reject."""
    def expect_fail(name: str, fn) -> None:
        try:
            fn()
        except Exception as exc:
            print(f"  [PASS NC] {name}: rejected ({exc})")
            return
        raise AssertionError(f"Negative control FAILED to reject: {name}")

    # NC1: Break symmetry of M_int[0]
    c1 = copy.deepcopy(cert)
    c1["blocks"][1]["M_int"][0][1] += 1
    expect_fail("NC1_asymmetric_M_int", lambda: verify_cert(c1, skip_enum=True))

    # NC2: Zero out diagonal of P_int
    c2 = copy.deepcopy(cert)
    c2["blocks"][0]["P_int"][0][0] = 0
    expect_fail("NC2_zero_P_int_diag", lambda: verify_cert(c2, skip_enum=True))

    # NC3: Break lower-triangularity of P_int
    c3 = copy.deepcopy(cert)
    c3["blocks"][0]["P_int"][0][1] = 1
    expect_fail("NC3_upper_triangle_nonzero", lambda: verify_cert(c3, skip_enum=True))

    # NC4: Break Gershgorin strict diagonal dominance by planting negative diagonal in M_int
    c4 = copy.deepcopy(cert)
    c4["blocks"][0]["M_int"][0][0] = -abs(c4["blocks"][0]["M_int"][0][0]) - 1
    expect_fail("NC4_gershgorin_failure", lambda: verify_cert(c4, skip_enum=True))

    # NC5: Tighten claimed bound numerator by -1 below true exact supremum
    c5 = copy.deepcopy(cert)
    c5["bound_num"] = str(int(c5["bound_num"]) - 1)
    expect_fail("NC5_tightened_bound_rejected", lambda: verify_cert(c5, skip_enum=True))

    # NC6: Raise claimed bound >= 561666/1000000 threshold
    c6 = copy.deepcopy(cert)
    c6["bound_num"] = "561666"
    c6["bound_den"] = "1000000"
    expect_fail("NC6_above_razborov_threshold", lambda: verify_cert(c6, skip_enum=True))

    # NC7: Corrupt edge popcount of model 0
    c7 = copy.deepcopy(cert)
    c7["edges"][0] += 1
    expect_fail("NC7_edge_popcount_mismatch", lambda: verify_cert(c7, skip_enum=True))

    # NC8: Drop one of the 964 K4-free models (tested with full enum enabled!)
    c8 = copy.deepcopy(cert)
    c8["n_models"] -= 1
    c8["models_mask"].pop()
    c8["edges"].pop()
    for blk in c8["blocks"]:
        blk["mats"].pop()
    expect_fail("NC8_dropped_model_detected", lambda: verify_cert(c8, skip_enum=False))

    # NC9: Replace a K4-free model mask with complete K4^(3)-containing mask while matching edge count
    c9 = copy.deepcopy(cert)
    # Find an index with edges >= 4 and inject K4 triples {0,1,2},{0,1,3},{0,2,3},{1,2,3}
    for idx, m in enumerate(c9["models_mask"]):
        if int(m).bit_count() == 4:
            # 15 in bit positions corresponding to triples on {0,1,2,3}: tr6 indices 0,1,2,6? Wait: let's inject any K4 mask with 4 edges
            tr6 = _triples_of(6)
            idx6 = {t: k for k, t in enumerate(tr6)}
            k4_m0 = (1 << idx6[(0, 1, 2)]) | (1 << idx6[(0, 1, 3)]) | (1 << idx6[(0, 2, 3)]) | (1 << idx6[(1, 2, 3)])
            c9["models_mask"][idx] = k4_m0
            break
    expect_fail("NC9_k4_containing_model_rejected", lambda: verify_cert(c9, skip_enum=False))

    # NC10: Tamper flag count matrix entry
    c10 = copy.deepcopy(cert)
    c10["blocks"][0]["mats"][0][0][2] += 1
    expect_fail("NC10_corrupt_flag_matrix_entry", lambda: verify_cert(c10, skip_enum=False))

    # Bonus NC11: Manifest SHA256 tampering check in isolated temp dir
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        (tp / "a.txt").write_text("hello", encoding="utf-8")
        bad_hash = "0" * 64
        (tp / "SHA256SUMS.txt").write_text(f"{bad_hash}  a.txt\n", encoding="utf-8")
        expect_fail("NC11_manifest_sha_mismatch", lambda: check_manifest(tp))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", default=None)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()

    bundle_root = Path(__file__).resolve().parent.parent
    cert_path = Path(args.cert) if args.cert else (bundle_root / "data" / "k43_cert.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    summary = verify_cert(cert, skip_enum=False)
    print(
        f"CERT_OK n_models={summary['n_models']} n_blocks={summary['n_blocks']} "
        f"exact_bound={summary['exact_bound']} min_gershgorin_margin={summary['min_gershgorin_margin']} "
        f"worst_H={summary['worst_h']}"
    )

    if args.check_manifest:
        n_files = check_manifest(bundle_root)
        print(f"MANIFEST_OK entries={n_files}")

    if args.self_test:
        run_self_test(cert, bundle_root)
        print("SELF_TEST_OK 11/11 negative controls rejected")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
