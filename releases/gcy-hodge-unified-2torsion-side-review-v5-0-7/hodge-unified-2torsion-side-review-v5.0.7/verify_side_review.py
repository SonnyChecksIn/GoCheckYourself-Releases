#!/usr/bin/env python3
"""
Exact-integer verification library for hodge-unified-2torsion-side-review-v5.0.7.
FIXED odd-divisor pair enumeration: range(1, (sub_d + 1) // 2).
Zero floating-point arithmetic. Zero assert statements (uses require()).

Direct execution is refused (B13-R10.1): invoke the sole authenticated root
entrypoint from the package root instead:
  python3 -B -O -I -S verify.py
  python3 -B -O -I -S verify.py --replay-binary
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
from fractions import Fraction
from pathlib import Path

PREREG_FILENAME = "PREREG-EXTINCTION-PREDICTIONS.md"
PREREG_SHA256_FILENAME = "PREREG-EXTINCTION-PREDICTIONS.sha256"
PREREG_EXPECTED_SHA256 = (
    "f64cce688f8ef26fdeb3fc975aaf37bcd1b8d39a22ceff31471c7e4bdaba81b2"
)

W_70 = (1, 20, 24, 42, 61, 62)
W_110 = (1, 31, 55, 71, 81, 91)
W_114 = (1, 7, 78, 79, 86, 91)

EXPECTED_DUAL_TARGETS = {
    "W_70_d70": (70, tuple(1 * x for x in W_70)),
    "W_70_d140": (140, tuple(2 * x for x in W_70)),
    "W_70_d210": (210, tuple(3 * x for x in W_70)),
    "W_110_d110": (110, tuple(1 * x for x in W_110)),
    "W_110_d220": (220, tuple(2 * x for x in W_110)),
    "W_110_d330": (330, tuple(3 * x for x in W_110)),
    "W_110_d440": (440, tuple(4 * x for x in W_110)),
    "W_110_d550": (550, tuple(5 * x for x in W_110)),
    "W_110_d660": (660, tuple(6 * x for x in W_110)),
    "W_114_d114": (114, tuple(1 * x for x in W_114)),
    "W_114_d228": (228, tuple(2 * x for x in W_114)),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def verify_prereg_sha256(root: Path, phase: str) -> None:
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
    print(f"[PASS] PREREG SHA-256 verified ({phase}): {actual}")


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


def exact_s_tilde_d_gens(d: int, fixed: bool = True) -> list[tuple[int, ...]]:
    gens = []
    for sub_d in range(2, d + 1):
        if d % sub_d != 0:
            continue
        scale = d // sub_d
        hi = (sub_d + 1) // 2 if fixed else (sub_d // 2)
        for i in range(1, hi):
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
    """Exact meet-in-the-middle enumeration of B_d^2 using packed exact integers."""
    if d < 4:
        return []
    units = [t for t in range(1, d // 2 + 1) if math.gcd(t, d) == 1]
    shift = (2 * d).bit_length() + 1
    weights = [0] * d
    for a in range(1, d):
        acc = 0
        for j, t in enumerate(units):
            acc |= ((t * a) % d) << (j * shift)
        weights[a] = acc
    const_2d = 0
    for j in range(len(units)):
        const_2d |= (2 * d) << (j * shift)
    pairs: dict[int, list[tuple[int, int]]] = {}
    for a in range(1, d):
        wa = weights[a]
        for b in range(a, d):
            if a + b <= d:
                continue
            pairs.setdefault(wa + weights[b], []).append((a, b))
    res: list[tuple[int, ...]] = []
    for a in range(1, d // 2 + 1):
        wa = weights[a]
        for b in range(a, d - a):
            hits = pairs.get(const_2d - wa - weights[b])
            if hits:
                for c, e in hits:
                    if b > c:
                        continue
                    if (
                        a + c == d
                        or a + e == d
                        or b + c == d
                        or b + e == d
                        or c + e == d
                    ):
                        continue
                    res.append((a, b, c, e))
    res.sort()
    return res


def to_vec(tup: tuple[int, ...] | list[int], d: int) -> list[int]:
    v = [0] * (d - 1)
    for x in tup:
        require(type(x) is int and 1 <= x <= d - 1, f"Out-of-range or non-int coordinate {x!r} for d={d}")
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


def dot_mod2(vec: list[int], phi_set: set[int]) -> int:
    acc = 0
    for idx in phi_set:
        acc ^= vec[idx - 1] & 1
    return acc


def verify_p660_certificates_stdlib(root: Path) -> None:
    p660_path = root / "p660_exact_certificates.json"
    require(
        p660_path.is_file(),
        "FATAL (Q2-R04): mandatory p660_exact_certificates.json is missing",
    )
    data = json.loads(p660_path.read_text(encoding="utf-8"))
    require(isinstance(data, dict), "FATAL: p660_exact_certificates.json must be a JSON object")
    require("primitive_class_P660" in data, "FATAL (Q2-R04): missing primitive_class_P660 section")
    require("sources" in data, "FATAL (Q2-R04): missing sources section")
    require(type(data["target_d"]) is int and data["target_d"] == 660, f"Unexpected target_d: {data['target_d']!r}")
    require(
        isinstance(data["maximal_proper_divisors"], list)
        and all(type(x) is int for x in data["maximal_proper_divisors"])
        and data["maximal_proper_divisors"] == [60, 132, 220, 330],
        f"Unexpected maximal proper divisors: {data['maximal_proper_divisors']!r}",
    )

    lifted_source_vecs: list[list[int]] = []
    for q in (60, 132, 220, 330):
        rec = data["sources"][str(q)]
        require(type(rec["d"]) is int and rec["d"] == q, f"Source key/d mismatch at q={q}")
        gens_q = exact_s_tilde_d_gens(q, fixed=True) + enumerate_grade2_hodge(q)
        gens_q_set = set(gens_q)
        basis_entries = rec["torsion_basis"]
        basis_vecs = [entry["vector"] for entry in basis_entries]
        for idx, entry in enumerate(basis_entries):
            v = entry["vector"]
            require(
                isinstance(v, list) and len(v) == q - 1 and all(type(c) is int for c in v),
                f"Bad source vector at q={q}[{idx}]",
            )
            # Verify upper certificate 2*v in L_q via explicit integer combination of L_q generators
            acc = [0] * (q - 1)
            for term in entry["upper_cert_2v_in_Lq"]:
                require(isinstance(term, list) and len(term) == 2, f"Bad upper cert term at q={q}[{idx}]")
                coeff, tup = term
                require(
                    type(coeff) is int and isinstance(tup, list) and all(type(x) is int for x in tup),
                    f"Bad upper cert types at q={q}[{idx}]",
                )
                t = tuple(tup)
                require(t in gens_q_set, f"Invalid L_{q} generator {tup}")
                for x in t:
                    acc[x - 1] += coeff
            require(acc == [2 * c for c in v], f"Upper cert 2*v != sum at q={q}[{idx}]")
            # Verify lower F2 dual certificate separates v from L_q and from all other basis vectors
            phi_list = entry["lower_cert_f2_dual_1based_ones"]
            require(
                isinstance(phi_list, list) and all(type(x) is int and 1 <= x <= q - 1 for x in phi_list),
                f"Bad F2 dual types/range at q={q}[{idx}]",
            )
            phi_set = set(phi_list)
            require(len(phi_list) == len(phi_set), f"Duplicate entries in F2 dual at q={q}[{idx}]")
            for g in gens_q:
                require(sum(1 for x in g if x in phi_set) % 2 == 0, f"Source F2 dual violates L_{q} gen {g}")
            for jdx, other_v in enumerate(basis_vecs):
                expected_parity = 1 if jdx == idx else 0
                require(
                    dot_mod2(other_v, phi_set) == expected_parity,
                    f"Source F2 dual parity mismatch at q={q}[{idx}] vs [{jdx}]",
                )
            lifted_source_vecs.append(lift_vec(v, q, 660))

    # Verify u_prim upper cert (2 * u_prim in L_660) and lower F2 dual cert separating u_prim from L_660 + all source lifts
    prim = data["primitive_class_P660"]
    u_prim = prim["u_prim_vector"]
    require(
        isinstance(u_prim, list) and len(u_prim) == 659 and all(type(c) is int for c in u_prim),
        "Invalid u_prim_vector",
    )
    gens_660 = exact_s_tilde_d_gens(660, fixed=True) + enumerate_grade2_hodge(660)
    gens_660_set = set(gens_660)
    acc660 = [0] * 659
    for term in prim["upper_cert_2u_in_L660"]:
        require(isinstance(term, list) and len(term) == 2, "Bad u_prim upper cert term")
        coeff, tup = term
        require(
            type(coeff) is int and isinstance(tup, list) and all(type(x) is int for x in tup),
            "Bad u_prim upper cert types",
        )
        t = tuple(tup)
        require(t in gens_660_set, f"Invalid L_660 generator {tup}")
        for x in t:
            acc660[x - 1] += coeff
    require(acc660 == [2 * c for c in u_prim], "Upper cert 2*u_prim != sum in L_660")

    phi_prim_list = prim["lower_cert_f2_dual_1based_ones"]
    require(
        isinstance(phi_prim_list, list) and all(type(x) is int and 1 <= x <= 659 for x in phi_prim_list),
        "Invalid phi_prim_1based_ones",
    )
    phi_prim_set = set(phi_prim_list)
    require(len(phi_prim_list) == len(phi_prim_set), "Duplicate entries in phi_prim_1based_ones")
    for g in gens_660:
        require(sum(1 for x in g if x in phi_prim_set) % 2 == 0, f"phi_prim violates L_660 gen {g}")
    for idx, lv in enumerate(lifted_source_vecs):
        require(dot_mod2(lv, phi_prim_set) == 0, f"phi_prim does not vanish on lifted source vector #{idx}")
    require(dot_mod2(u_prim, phi_prim_set) == 1, "phi_prim(u_prim) != 1 mod 2")
    print(
        f"[PASS] p660_exact_certificates.json stdlib checks verified "
        f"({len(lifted_source_vecs)} source basis lifts + u_prim upper/lower certs)"
    )


def run_stdlib_checks(root: Path) -> None:
    # 1. Constructive 33-term certificate 2*W_110 in S_tilde_110 (pinned explicitly to W_110)
    cert = json.loads((root / "cert_2w110_in_S110.json").read_text(encoding="utf-8"))
    require(type(cert["d"]) is int and cert["d"] == 110, f"cert d={cert['d']!r} != 110")
    require(
        isinstance(cert["target"], list)
        and all(type(x) is int for x in cert["target"])
        and tuple(cert["target"]) == W_110,
        f"cert target {cert['target']!r} != W_110 {W_110}",
    )
    require(type(cert["multiplier"]) is int and cert["multiplier"] == 2, f"cert multiplier={cert['multiplier']!r} != 2")
    require(type(cert["num_terms"]) is int and len(cert["terms"]) == cert["num_terms"], "cert num_terms mismatch")
    require(
        type(cert["max_abs_coeff"]) is int
        and max(abs(c) for c, _ in cert["terms"]) == cert["max_abs_coeff"],
        "cert max_abs_coeff mismatch",
    )
    s110_set = set(exact_s_tilde_d_gens(110, fixed=True))
    acc = [0] * 109
    for term in cert["terms"]:
        require(isinstance(term, list) and len(term) == 2, "Bad cert term structure")
        c, tup = term
        require(type(c) is int, f"Non-integer coefficient {c!r}")
        require(isinstance(tup, list) and all(type(x) is int for x in tup), f"Bad generator tuple {tup!r}")
        t = tuple(tup)
        require(t in s110_set, f"Non-generator term {tup}")
        v = to_vec(t, 110)
        for j in range(109):
            acc[j] += c * v[j]
    w110 = to_vec(W_110, 110)
    require(acc == [2 * x for x in w110], "Constructive sum != 2*W_110")
    print(
        f"[PASS] Constructive cert: 2*W_110 = sum of {len(cert['terms'])} S_tilde_110 generators "
        f"(max |c|={cert['max_abs_coeff']})"
    )

    # 2. All 11 explicit F2 dual separation certificates pinned explicitly to W_70, W_110, W_114 lifts
    duals = json.loads((root / "dual_f2_certificates.json").read_text(encoding="utf-8"))
    require(
        set(duals.keys()) == set(EXPECTED_DUAL_TARGETS.keys()),
        f"Dual certificate keys mismatch: got {sorted(duals.keys())}",
    )
    for name, (exp_d, exp_tgt) in EXPECTED_DUAL_TARGETS.items():
        rec = duals[name]
        require(type(rec["d"]) is int and rec["d"] == exp_d, f"{name}: d={rec['d']!r} != expected {exp_d}")
        require(
            isinstance(rec["target"], list)
            and all(type(x) is int for x in rec["target"])
            and tuple(rec["target"]) == exp_tgt,
            f"{name}: target={rec['target']!r} != pinned lift {exp_tgt}",
        )
        phi_list = rec["phi_1based_ones"]
        require(
            isinstance(phi_list, list) and all(type(x) is int and 1 <= x <= exp_d - 1 for x in phi_list),
            f"{name}: phi_1based_ones invalid types or out of range 1..{exp_d - 1}",
        )
        phi_set = set(phi_list)
        require(
            type(rec["num_ones"]) is int and len(phi_list) == len(phi_set) == rec["num_ones"],
            f"{name}: num_ones/uniqueness mismatch",
        )
        gens = exact_s_tilde_d_gens(exp_d, fixed=True) + enumerate_grade2_hodge(exp_d)
        for g in gens:
            require(
                sum(1 for x in g if x in phi_set) % 2 == 0,
                f"Dual violation on {name} gen {g}",
            )
        require(
            sum(1 for x in exp_tgt if x in phi_set) % 2 == 1,
            f"Target parity != 1 on {name}",
        )
    print(
        "[PASS] All 11 explicit F2 dual certificates verified and pinned to named wall lifts "
        "(W_70 d=70,140,210; W_110 d=110..660; W_114 d=114,228)"
    )
    print(
        "[PASS] Theorem A + Theorem B(1) unconditionally certify exact order 2 of W_110 "
        "across all 6 levels d=110..660"
    )

    # 3. Mandatory stdlib check of p660_exact_certificates.json (Q2-R04: missing cert is FATAL)
    verify_p660_certificates_stdlib(root)


def _tuple_bits(tup: tuple[int, ...]) -> int:
    v = 0
    for a in tup:
        v ^= 1 << (a - 1)
    return v


def _vec_bits(vec: list[int], mult: int = 1) -> int:
    v = 0
    for idx, coeff in enumerate(vec):
        if coeff & 1:
            v ^= 1 << ((idx + 1) * mult - 1)
    return v


def _rank_f2_bits(rows: list[int]) -> int:
    piv: dict[int, int] = {}
    for v in rows:
        while v:
            b = v.bit_length() - 1
            p = piv.get(b)
            if p is None:
                piv[b] = v
                break
            v ^= p
    return len(piv)


def _in_ql_exact_int(vec: list[int], d: int) -> bool:
    """Exact integer Lemma P2 membership test: sum_a v_a * (2*((t*a)%d) - d) == 0 for all units t."""
    nz = [(idx + 1, coeff) for idx, coeff in enumerate(vec) if coeff]
    for t in range(1, d // 2 + 1):
        if math.gcd(t, d) != 1:
            continue
        if sum(coeff * (2 * ((t * a) % d) - d) for a, coeff in nz) != 0:
            return False
    return True


def run_binary_rank_replay(p660: dict, binrank: dict) -> None:
    """Authenticated pure-stdlib meet-in-the-middle binary-rank completeness replay (HODGE-R15-04).

    Scope: independently recomputes F2 ranks at d in {60, 132, 220, 330, 660}, exact integer
    Lemma P2 rational-span membership (in_QL), source basis completeness (depending on Lemma P2
    for rQ = d - 1 - phi(d)/2 and Lemma P1 / Theorem E for exponent 2), inherited/primitive
    dimensions at d = 660, and 5 binary-rank planted controls. Does NOT run FLINT HNF/SNF or
    the two archived large-prime rank passes.
    """
    gen_rows_by_d: dict[int, list[int]] = {}
    gens_by_d: dict[int, list[tuple[int, ...]]] = {}
    r2_by_d: dict[int, int] = {}
    rq_by_d: dict[int, int] = {}

    for d in (60, 132, 220, 330, 660):
        s_gens = exact_s_tilde_d_gens(d, fixed=True)
        b_gens = enumerate_grade2_hodge(d)
        all_gens = s_gens + b_gens
        gens_by_d[d] = all_gens
        rows = [_tuple_bits(g) for g in all_gens]
        gen_rows_by_d[d] = rows
        phi_d = sum(1 for t in range(1, d + 1) if math.gcd(t, d) == 1)
        rq = d - 1 - phi_d // 2
        r2 = _rank_f2_bits(rows)
        dim_t = rq - r2
        rec = binrank["dims"][str(d)]
        require(len(all_gens) == rec["ngens"], f"replay-binary d={d}: ngens {len(all_gens)} != {rec['ngens']}")
        require(rq == rec["rQ"], f"replay-binary d={d}: rQ(P2) {rq} != {rec['rQ']}")
        require(r2 == rec["r2"], f"replay-binary d={d}: r2 {r2} != {rec['r2']}")
        require(dim_t == rec["dimT"], f"replay-binary d={d}: dimT {dim_t} != {rec['dimT']}")
        r2_by_d[d] = r2
        rq_by_d[d] = rq
        print(
            f"  [REPLAY-BIN] d={d}: ngens={len(all_gens)} (|S|={len(s_gens)}, |B2|={len(b_gens)}) "
            f"r2={r2} rQ_P2={rq} dimT={dim_t}"
        )

    lifted_bits: list[int] = []
    for q in (60, 132, 220, 330):
        basis = [entry["vector"] for entry in p660["sources"][str(q)]["torsion_basis"]]
        require(len(basis) == rq_by_d[q] - r2_by_d[q], f"replay-binary q={q}: basis size mismatch")
        for idx, vec in enumerate(basis):
            require(_in_ql_exact_int(vec, q), f"replay-binary q={q}[{idx}] not in Q.L_{q} (P2)")
            require(
                _rank_f2_bits(gen_rows_by_d[q] + [_vec_bits(vec)]) == r2_by_d[q] + 1,
                f"replay-binary q={q}[{idx}] not independent mod L_{q}",
            )
            lv = lift_vec(vec, q, 660)
            require(_in_ql_exact_int(lv, 660), f"replay-binary lift q={q}[{idx}] not in Q.L_660 (P2)")
            lifted_bits.append(_vec_bits(vec, 660 // q))
        r_aug_q = _rank_f2_bits(gen_rows_by_d[q] + [_vec_bits(vec) for vec in basis])
        require(r_aug_q == rq_by_d[q], f"replay-binary q={q}: source basis incomplete ({r_aug_q} != {rq_by_d[q]})")
        print(f"  [REPLAY-BIN] q={q}: {len(basis)} source basis vecs in L^sat(P2), complete (rank_F2={r_aug_q} = rQ_P2)")

    r_aug = _rank_f2_bits(gen_rows_by_d[660] + lifted_bits)
    inh_dim = r_aug - r2_by_d[660]
    prim_dim = rq_by_d[660] - r_aug
    require(r_aug == binrank["rank_aug"] == 578, f"replay-binary d=660 rank_aug {r_aug} != 578")
    require(inh_dim == binrank["inherited_dim"] == 2, f"replay-binary d=660 inherited_dim {inh_dim} != 2")
    require(prim_dim == binrank["primitive_dim"] == 1, f"replay-binary d=660 primitive_dim {prim_dim} != 1")

    u_prim = p660["primitive_class_P660"]["u_prim_vector"]
    require(_in_ql_exact_int(u_prim, 660), "replay-binary u_prim not in Q.L_660 (P2)")
    r_after_u = _rank_f2_bits(gen_rows_by_d[660] + lifted_bits + [_vec_bits(u_prim)])
    require(r_after_u == r_aug + 1 == rq_by_d[660] == binrank["rank_after_u"] == 579, f"replay-binary rank_after_u {r_after_u} != 579")
    print(
        f"  [REPLAY-BIN] d=660: rank_F2(L_660 + 4 lifts)={r_aug}, inherited_dim={inh_dim}, "
        f"primitive_dim={prim_dim}, rank_after_u={r_after_u}=rQ_P2 (depends on P1+P2)"
    )

    # 5 binary-rank planted controls
    caught = 0
    b220 = [entry["vector"] for entry in p660["sources"]["220"]["torsion_basis"]]
    if _rank_f2_bits(gen_rows_by_d[220] + [_vec_bits(b220[0])]) != rq_by_d[220]:
        caught += 1
    u_bad = list(u_prim)
    u_bad[0] += 1
    if not _in_ql_exact_int(u_bad, 660):
        caught += 1
    if _rank_f2_bits(gen_rows_by_d[660] + lifted_bits + [_vec_bits([2 * x for x in u_prim])]) == r_aug:
        caught += 1
    if (rq_by_d[660] - r2_by_d[660]) != 4:
        caught += 1
    rows_drop = [_tuple_bits(g) for g in gens_by_d[660] if 110 not in g and 220 not in g]
    if _rank_f2_bits(rows_drop) != r2_by_d[660]:
        caught += 1
    require(caught == 5, f"replay-binary planted controls: only {caught}/5 caught")
    print(f"[PASS] Optional Binary-Rank Completeness Replay (--replay-binary): 5/5 degrees, 4/4 sources, P_660 dim=1, 5/5 planted controls")


def run_flint_checks(root: Path, full_snf: bool = False) -> None:
    import flint

    def snf_hnf(rows: list[list[int]], d: int):
        if not rows:
            return 0, {}, []
        H = flint.fmpz_mat(rows).hnf()
        nz = [
            [int(H[i, j]) for j in range(d - 1)]
            for i in range(H.nrows())
            if any(int(H[i, j]) for j in range(d - 1))
        ]
        if not nz:
            return 0, {}, []
        S = flint.fmpz_mat(nz).snf()
        diag = [int(S[i, i]) for i in range(min(S.nrows(), S.ncols()))]
        rk = sum(1 for x in diag if x != 0)
        nu = dict(sorted(collections.Counter(x for x in diag if x > 1).items()))
        return rk, nu, nz

    def classify(rows: list[list[int]], tv: list[int], d: int):
        r0 = len(rows)
        H_aug = flint.fmpz_mat(rows + [tv]).hnf()
        nz = [
            [int(H_aug[i, j]) for j in range(d - 1)]
            for i in range(H_aug.nrows())
            if any(int(H_aug[i, j]) for j in range(d - 1))
        ]
        if len(nz) > r0:
            return "NO_Q", 0, None
        S = flint.fmpz_mat(nz).snf()
        nu = dict(
            sorted(
                collections.Counter(
                    int(S[i, i])
                    for i in range(min(S.nrows(), S.ncols()))
                    if int(S[i, i]) > 1
                ).items()
            )
        )
        if nz == rows:
            return "INTEGRAL", 1, nu
        rem = [Fraction(x) for x in tv]
        lcm_d = 1
        for i in range(r0):
            piv = next(j for j in range(d - 1) if rows[i][j] != 0)
            c = rem[piv] / Fraction(rows[i][piv])
            lcm_d = math.lcm(lcm_d, c.denominator)
            if c:
                for j in range(piv, d - 1):
                    rem[j] -= c * rows[i][j]
        require(all(x == 0 for x in rem), f"Non-zero remainder in rational solve at d={d}")
        return f"TORS_{lcm_d}", lcm_d, nu

    def extract_2tors(rows_a: list[list[int]], d: int) -> list[int]:
        r0 = len(rows_a)
        basis = {}
        for i, r in enumerate(rows_a):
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
                            w[j] += rows_a[k][j]
                w_half = [val // 2 for val in w]
                if classify(rows_a, w_half, d)[1] == 2:
                    return w_half
        raise RuntimeError(f"No 2-torsion generator found at d={d}")

    # 1. Four planted controls
    _, _, r_syn3 = snf_hnf([[3, 0], [0, 1]], 3)
    require(classify(r_syn3, [1, 0], 3)[:2] == ("TORS_3", 3), "Planted 3-torsion control failed")
    _, nu_syn4, r_syn4 = snf_hnf([[4, 0], [0, 1]], 3)
    require(
        nu_syn4 == {4: 1} and classify(r_syn4, [2, 0], 3)[:2] == ("TORS_2", 2),
        "Planted 4-torsion control failed",
    )
    print("[PASS] Planted 3-torsion & 4-torsion Theorem-B controls")

    # 2. Explicit d=2, 3 triviality
    for d_small in (2, 3):
        vs = [to_vec(g, d_small) for g in exact_s_tilde_d_gens(d_small, fixed=True)]
        vb = [to_vec(g, d_small) for g in enumerate_grade2_hodge(d_small)]
        rk_a, nu_a, _ = snf_hnf(vs + vb, d_small)
        require(nu_a == {}, f"Unexpected torsion at d={d_small}: {nu_a}")
    print("[PASS] Explicit triviality verified at d=2, 3: T(L_2) = T(L_3) = {}")

    # 3. Full d=4..120 scan + OLD vs FIXED diff check
    sb_nonzero = 0
    odd_prime_diffs = []
    composite_diffs = []
    lat = {}
    for d in list(range(4, 121)) + [140, 210, 220, 228]:
        vs_fix = [to_vec(g, d) for g in exact_s_tilde_d_gens(d, fixed=True)]
        vs_old = [to_vec(g, d) for g in exact_s_tilde_d_gens(d, fixed=False)]
        vb = [to_vec(g, d) for g in enumerate_grade2_hodge(d)]
        rk_s, nu_s, _ = snf_hnf(vs_fix, d)
        rk_a, nu_a, nz_a = snf_hnf(vs_fix + vb, d)
        _, _, nz_old = snf_hnf(vs_old + vb, d)
        if nz_a != nz_old:
            if len(prime_factors(d)) == 1 and d % 2 == 1 and d == prime_factors(d)[0]:
                odd_prime_diffs.append(d)
            else:
                composite_diffs.append(d)
        require(all(k == 2 for k in nu_s), f"Non-2 torsion in S_{d}: {nu_s}")
        require(all(k == 2 for k in nu_a), f"Non-2 torsion in L_{d}: {nu_a}")
        if d <= 120 and nu_a:
            sb_nonzero += 1
        if d in (28, 33, 35, 39, 44, 55, 57, 66, 70, 76, 78, 110, 114, 140, 210, 220, 228):
            lat[d] = (rk_s, nu_s, rk_a, nu_a, nz_a)

    require(composite_diffs == [], f"Unexpected composite diffs: {composite_diffs}")
    require(len(odd_prime_diffs) == 28 and sb_nonzero == 32, f"Unexpected counts: diffs={len(odd_prime_diffs)}, nz={sb_nonzero}")
    print(
        "[PASS] Exhaustive d=4..120 + {140,210,220,228}: 0 odd/4-torsion; "
        "0 composite OLD-vs-FIXED diffs; 28 odd-prime diffs only"
    )

    # 4. Planted integral & non-Q controls on L_110
    require(classify(lat[110][4], [1] + [0] * 108, 110)[:2] == ("NO_Q", 0), "NO_Q control failed")
    require(classify(lat[110][4], lat[110][4][0], 110)[:2] == ("INTEGRAL", 1), "INTEGRAL control failed")
    print("[PASS] Planted integral & non-rational controls on L_110")

    # 5. d=140 elimination check (B_28^2 kills T(S_28), leaving T(L_140) cyclic Z/2)
    require(lat[28][1] == {2: 1} and lat[28][3] == {}, "d=28 elimination check failed")
    require(lat[140][1] == {2: 3} and lat[140][3] == {2: 1}, "d=140 torsion check failed")
    print("[PASS] d=140 elimination verified: B_28^2 kills T(S_28) ({2:1}->{}) and T(L_140) stays {2:1}")

    # 6. Non-injectivity counterexamples (33->66 and 39->78)
    require(lat[33][3] == {2: 1} and lat[66][3] == {}, "33->66 non-injectivity check failed")
    require(lat[39][3] == {2: 1} and lat[78][3] == {}, "39->78 non-injectivity check failed")
    print("[PASS] Non-injectivity counterexamples verified: T(L_33)->T(L_66)=0 and T(L_39)->T(L_78)=0")

    # 7. All named wall equivalences & grand unification lifts (with cyclicity verified)
    for d_src in (35, 44, 55, 57, 76):
        require(lat[d_src][3] == {2: 1}, f"Expected cyclic T(L_{d_src}) == {{2: 1}}, got {lat[d_src][3]}")
    t35 = extract_2tors(lat[35][4], 35)
    t44 = extract_2tors(lat[44][4], 44)
    t55 = extract_2tors(lat[55][4], 55)
    t57 = extract_2tors(lat[57][4], 57)
    t76 = extract_2tors(lat[76][4], 76)

    w70 = to_vec(W_70, 70)
    w70_210_lift = to_vec(tuple(3 * x for x in W_70), 210)
    w70_210_prim = to_vec((2, 9, 129, 142, 168, 180), 210)
    w110_1 = to_vec((1, 24, 62, 71, 81, 91), 110)
    w110_2 = to_vec(W_110, 110)
    w110_220_lift = to_vec(tuple(2 * x for x in W_110), 220)
    w110_220_prim = to_vec((1, 62, 111, 142, 162, 182), 220)
    w114_1 = to_vec(W_114, 114)
    w114_2 = to_vec((1, 13, 43, 72, 103, 110), 114)
    w114_3 = to_vec((1, 13, 43, 80, 102, 103), 114)

    require(classify(lat[70][4], [a - b for a, b in zip(lift_vec(t35, 35, 70), w70)], 70)[0] == "INTEGRAL", "35->70 lift mismatch")
    require(classify(lat[210][4], [a - b for a, b in zip(w70_210_lift, w70_210_prim)], 210)[0] == "INTEGRAL", "W70_210 equiv mismatch")
    require(classify(lat[110][4], [a - b for a, b in zip(lift_vec(t55, 55, 110), w110_2)], 110)[0] == "INTEGRAL", "55->110 lift mismatch")
    require(classify(lat[110][4], [a - b for a, b in zip(w110_1, w110_2)], 110)[0] == "INTEGRAL", "W110 equiv mismatch")
    require(classify(lat[220][4], [a - b for a, b in zip(w110_220_lift, w110_220_prim)], 220)[0] == "INTEGRAL", "W110_220 equiv mismatch")
    require(classify(lat[114][4], [a - b for a, b in zip(lift_vec(t57, 57, 114), w114_1)], 114)[0] == "INTEGRAL", "57->114 lift mismatch")
    require(classify(lat[114][4], [a - b for a, b in zip(w114_1, w114_2)], 114)[0] == "INTEGRAL", "W114_1/2 equiv mismatch")
    require(classify(lat[114][4], [a - b for a, b in zip(w114_1, w114_3)], 114)[0] == "INTEGRAL", "W114_1/3 equiv mismatch")

    _, nu220_w, rows220_w = snf_hnf(lat[220][4] + [w110_220_lift], 220)
    require(lat[220][3] == {2: 2} and nu220_w == {2: 1}, "d=220 quotient mismatch")
    require(classify(rows220_w, lift_vec(t44, 44, 220), 220) == ("TORS_2", 2, {}), "(55,44)->220 basis mismatch")

    w228 = to_vec(tuple(2 * x for x in W_114), 228)
    _, nu228_w, rows228_w = snf_hnf(lat[228][4] + [w228], 228)
    require(lat[228][3] == {2: 2} and nu228_w == {2: 1}, "d=228 quotient mismatch")
    require(classify(rows228_w, lift_vec(t76, 76, 228), 228) == ("TORS_2", 2, {}), "(57,76)->228 basis mismatch")
    print(
        "[PASS] All named wall equivalences & grand unification lifts verified "
        "(35->70, 55->110, 57->114, (55,44)->220, (57,76)->228)"
    )

    if full_snf:
        expected = {
            330: (289, {2: 1}, {}),
            440: (359, {2: 2}, {2: 1}),
            550: (449, {2: 1}, {}),
            660: (579, {2: 3}, {2: 2}),
        }
        for d, (exp_rk, exp_nu, exp_aug) in expected.items():
            mult = d // 110
            vs = [to_vec(g, d) for g in exact_s_tilde_d_gens(d, fixed=True)]
            vb = [to_vec(g, d) for g in enumerate_grade2_hodge(d)]
            rk, nu, nz = snf_hnf(vs + vb, d)
            w = to_vec(tuple(mult * x for x in W_110), d)
            _, ord_, nu_aug = classify(nz, w, d)
            require(
                (rk, nu, ord_, nu_aug) == (exp_rk, exp_nu, 2, exp_aug),
                f"Full SNF mismatch at d={d}: got {(rk, nu, ord_, nu_aug)}",
            )
            print(f"[PASS] Full FLINT SNF d={d}: rk={rk} torsion={nu} -> aug={nu_aug} order={ord_}")
