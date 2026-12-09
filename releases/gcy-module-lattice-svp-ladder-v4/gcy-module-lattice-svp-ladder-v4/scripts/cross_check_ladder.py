#!/usr/bin/env python3
"""Independent pure-Python second-language cross-checker for GCY Module-Lattice SVP Ladder v3.

Performs zero-C++-sharing independent verification of:
  1. Spec TSV SHA-256 pinning against GCYSVPL1 binary header (65 instances, zero trailing bytes).
  2. Independent F_q generator matrix S reconstruction (CRT_VAND, MOD_NEGA, RAND_QARY) via deterministic SHA256(seed:counter) stream.
  3. Witness non-triviality, L-membership, and exact Euclidean norm^2 == r_upper (65/65).
  4. Basis L-membership (all 2,912 rows) and exact integer Bareiss det(B)^2 == q^{2(d-r)} (65/65).
  5. Exact parity of lean/LadderCerts.lean (def allCerts, 65 rows) vs binary certificate and JSON summary.
  6. Independent Gaussian Heuristic, node accounting, and Rung 1-2 structured-vs-random statistical audit cross-check.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import statistics
import struct
from pathlib import Path

RECORD_HDR_FMT = "<IHHIIBQ Q".replace(" ", "")


class ShaCtrDrbg:
    def __init__(self, seed: str) -> None:
        self.seed = seed
        self.ctr = 0
        self.buf = b""
        self.pos = 32

    def next_u32(self) -> int:
        if self.pos >= 32:
            msg = f"{self.seed}:{self.ctr}".encode("utf-8")
            self.ctr += 1
            self.buf = hashlib.sha256(msg).digest()
            self.pos = 0
        v = int.from_bytes(self.buf[self.pos : self.pos + 4], "big")
        self.pos += 4
        return v

    def next_mod_q(self, q: int) -> int:
        lim = (0x100000000 // q) * q
        while True:
            w = self.next_u32()
            if w < lim:
                return w % q


def build_normalized_S(spec: dict) -> list[list[int]]:
    r = spec["rank"]
    d = spec["dim"]
    q = spec["q"]
    fam = spec["family"]
    param = spec["param"]
    S = [[0] * d for _ in range(r)]

    if fam == "CRT_VAND":
        slots = [int(tok) for tok in param.split(",") if tok.strip()]
        if len(slots) != r:
            raise AssertionError(f"CRT_VAND slot count mismatch on {spec['name']}")
        al = [pow(spec["zeta"], 2 * s + 1, q) for s in slots]
        G = []
        for a in al:
            row = []
            cur = 1
            for _ in range(d):
                row.append(cur)
                cur = (cur * a) % q
            G.append(row)
        # Invert leading r x r Vandermonde block mod q via Gauss-Jordan
        M = [G[i][:r] + [1 if i == j else 0 for j in range(r)] for i in range(r)]
        for c in range(r):
            piv = c
            while piv < r and M[piv][c] % q == 0:
                piv += 1
            if piv == r:
                raise AssertionError(f"Singular Vandermonde block on {spec['name']}")
            if piv != c:
                M[c], M[piv] = M[piv], M[c]
            inv = pow(M[c][c], -1, q)
            M[c] = [(x * inv) % q for x in M[c]]
            for i in range(r):
                if i != c:
                    fac = M[i][c]
                    M[i] = [(M[i][j] - fac * M[c][j]) % q for j in range(2 * r)]
        for i in range(r):
            for j in range(d):
                S[i][j] = sum(M[i][k + r] * G[k][j] for k in range(r)) % q
    elif fam == "MOD_NEGA":
        if 2 * r != d:
            raise AssertionError(f"MOD_NEGA requires r*2 == d on {spec['name']}")
        rng = ShaCtrDrbg(param)
        a = [rng.next_mod_q(q) for _ in range(r)]
        for i in range(r):
            S[i][i] = 1
            for j in range(r):
                S[i][r + j] = a[j - i] if j >= i else (-a[r + j - i]) % q
    elif fam == "RAND_QARY":
        rng = ShaCtrDrbg(param)
        for i in range(r):
            S[i][i] = 1
            for j in range(r, d):
                S[i][j] = rng.next_mod_q(q)
    else:
        raise AssertionError(f"Unknown family {fam}")

    for i in range(r):
        for j in range(r):
            if S[i][j] != (1 if i == j else 0):
                raise AssertionError(f"Normalized S leading block != I_r on {spec['name']}")
    return S


def vec_in_L(S: list[list[int]], dim: int, rank: int, q: int, v: list[int]) -> bool:
    c = [v[k] % q for k in range(rank)]
    for j in range(dim):
        acc = sum(c[k] * S[k][j] for k in range(rank)) % q
        if acc != (v[j] % q):
            return False
    return True


def bareiss_det2(B: list[list[int]], dim: int) -> int:
    A = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        Bi = B[i]
        for j in range(i, dim):
            Bj = B[j]
            dot = sum(a * b for a, b in zip(Bi, Bj))
            A[i][j] = dot
            A[j][i] = dot
    prev = 1
    for k in range(dim):
        piv = A[k][k]
        if piv <= 0:
            raise AssertionError("Non-positive Bareiss pivot")
        for i in range(k + 1, dim):
            Aik = A[i][k]
            Ai = A[i]
            Ak = A[k]
            for j in range(i, dim):
                t = piv * Ai[j] - Aik * Ak[j]
                if t % prev != 0:
                    raise AssertionError("Exact division failed in integer Bareiss elimination")
                val = t // prev
                Ai[j] = val
                A[j][i] = val
        prev = piv
    return prev


def load_specs(spec_path: Path) -> tuple[list[dict], bytes]:
    raw = spec_path.read_bytes()
    spec_sha = hashlib.sha256(raw).digest()
    lines = [ln for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    if lines[0] != "inst_id\tname\trung\tfamily\tdim\trank\tq\tzeta\tparam\tgh":
        raise AssertionError(f"Unexpected TSV header: {lines[0]}")
    specs = []
    for ln in lines[1:]:
        parts = ln.split("\t")
        if len(parts) != 10:
            raise AssertionError(f"Malformed TSV row: {ln}")
        specs.append({
            "inst_id": int(parts[0]),
            "name": parts[1],
            "rung": int(parts[2]),
            "family": parts[3],
            "dim": int(parts[4]),
            "rank": int(parts[5]),
            "q": int(parts[6]),
            "zeta": int(parts[7]),
            "param": parts[8],
            "gh": float(parts[9]),
        })
    return specs, spec_sha


def load_cert(cert_path: Path, expected_spec_sha: bytes) -> list[dict]:
    data = cert_path.read_bytes()
    if len(data) < 48:
        raise AssertionError("Certificate shorter than 48-byte header")
    magic, ver, cnt, spec_sha = struct.unpack_from("<8sII32s", data, 0)
    if magic != b"GCYSVPL1" or ver != 1:
        raise AssertionError(f"Unexpected magic/ver: {magic!r} {ver}")
    if spec_sha != expected_spec_sha:
        raise AssertionError("Certificate spec SHA-256 header mismatch")
    pos = 48
    recs = []
    for _ in range(cnt):
        inst_id, dim, rank, q, zeta, tag, r_low, r_upper = struct.unpack_from(RECORD_HDR_FMT, data, pos)
        pos += 33
        witness = None
        t4_vecs = []
        if tag in (1, 3, 5):
            witness = list(struct.unpack_from(f"<{dim}i", data, pos))
            pos += 4 * dim
        elif tag == 4:
            (nv,) = struct.unpack_from("<I", data, pos)
            pos += 4
            for _ in range(nv):
                t4_vecs.append(list(struct.unpack_from(f"<{dim}i", data, pos)))
                pos += 4 * dim
        elif tag != 2:
            raise AssertionError(f"Unknown tag {tag}")
        B = []
        if tag != 1:
            width = data[pos]
            pos += 1
            if width not in (1, 2):
                raise AssertionError(f"Unknown basis width code {width}")
            fmt = f"<{dim * dim}{'h' if width == 1 else 'i'}"
            flat = list(struct.unpack_from(fmt, data, pos))
            pos += struct.calcsize(fmt)
            B = [flat[r * dim : (r + 1) * dim] for r in range(dim)]
        recs.append({
            "inst_id": inst_id,
            "dim": dim,
            "rank": rank,
            "q": q,
            "zeta": zeta,
            "tag": tag,
            "r_low": r_low,
            "r_upper": r_upper,
            "witness": witness,
            "t4_vecs": t4_vecs,
            "B": B,
        })
    if pos != len(data):
        raise AssertionError(f"Trailing bytes in certificate: {len(data) - pos}")
    return recs


def parse_lean_allcerts(lean_path: Path) -> list[dict]:
    txt = lean_path.read_text(encoding="utf-8")
    m = re.search(r"def allCerts : List CertRow := \[(.*?)\n\]", txt, re.S)
    if not m:
        raise AssertionError("Could not locate def allCerts list block in LadderCerts.lean")
    block = m.group(1)
    row_re = re.compile(
        r"\{\s*instId\s*:=\s*(\d+),\s*dim\s*:=\s*(\d+),\s*rank\s*:=\s*(\d+),\s*"
        r"q\s*:=\s*(\d+),\s*tag\s*:=\s*(\d+),\s*rLow\s*:=\s*(\d+),\s*"
        r"rUpper\s*:=\s*(\d+),\s*gammaMilli\s*:=\s*(\d+)\s*\}"
    )
    rows = []
    for rm in row_re.finditer(block):
        vals = [int(g) for g in rm.groups()]
        rows.append({
            "instId": vals[0],
            "dim": vals[1],
            "rank": vals[2],
            "q": vals[3],
            "tag": vals[4],
            "rLow": vals[5],
            "rUpper": vals[6],
            "gammaMilli": vals[7],
        })
    return rows


def gh_euclidean(dim: int, rank: int, q: int) -> float:
    log_vol = (dim / 2.0) * math.log(math.pi) - math.lgamma(dim / 2.0 + 1.0)
    return math.exp((-log_vol + (dim - rank) * math.log(q)) / dim)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, required=True)
    ap.add_argument("--spec", type=Path, required=True)
    ap.add_argument("--lean-certs", type=Path, required=True)
    ap.add_argument("--audit-json", type=Path, required=True)
    args = ap.parse_args()

    specs, spec_sha = load_specs(args.spec)
    recs = load_cert(args.cert, spec_sha)
    if len(specs) != 65 or len(recs) != 65:
        raise AssertionError(f"Expected 65 instances, got spec={len(specs)} cert={len(recs)}")

    spec_by_id = {s["inst_id"]: s for s in specs}
    total_basis_rows = 0
    for r in recs:
        sp = spec_by_id[r["inst_id"]]
        if (r["dim"], r["rank"], r["q"], r["zeta"]) != (sp["dim"], sp["rank"], sp["q"], sp["zeta"]):
            raise AssertionError(f"Spec/cert parameter mismatch on inst {r['inst_id']}")
        if r["tag"] == 3:
            if r["r_low"] + 1 != r["r_upper"]:
                raise AssertionError(f"Invalid T3 gap on inst {r['inst_id']}")
        elif r["tag"] == 5:
            if not (0 < r["r_low"] < r["r_upper"]):
                raise AssertionError(f"Invalid T5_GAP bounds on inst {r['inst_id']}")
        else:
            raise AssertionError(f"Unexpected ladder tag {r['tag']} on inst {r['inst_id']}")

        S = build_normalized_S(sp)
        w = r["witness"]
        if not w or not any(x != 0 for x in w):
            raise AssertionError(f"Zero witness on inst {r['inst_id']}")
        if not vec_in_L(S, r["dim"], r["rank"], r["q"], w):
            raise AssertionError(f"Witness outside L on inst {r['inst_id']}")
        if sum(x * x for x in w) != r["r_upper"]:
            raise AssertionError(f"Witness norm^2 != r_upper on inst {r['inst_id']}")

        for row in r["B"]:
            if not vec_in_L(S, r["dim"], r["rank"], r["q"], row):
                raise AssertionError(f"Basis row outside L on inst {r['inst_id']}")
            total_basis_rows += 1
        det2 = bareiss_det2(r["B"], r["dim"])
        exp_det2 = pow(r["q"], 2 * (r["dim"] - r["rank"]))
        if det2 != exp_det2:
            raise AssertionError(f"Bareiss det^2 mismatch on inst {r['inst_id']}")

    # Verify Lean LadderCerts.lean parity 1-to-1 against cert binary
    lean_rows = parse_lean_allcerts(args.lean_certs)
    if len(lean_rows) != len(recs):
        raise AssertionError(f"Lean allCerts row count {len(lean_rows)} != {len(recs)}")
    for lr, cr in zip(lean_rows, recs):
        if (lr["instId"], lr["dim"], lr["rank"], lr["q"], lr["tag"], lr["rLow"], lr["rUpper"]) != (
            cr["inst_id"], cr["dim"], cr["rank"], cr["q"], cr["tag"], cr["r_low"], cr["r_upper"]
        ):
            raise AssertionError(f"Lean row mismatch on inst {cr['inst_id']}")
        if 1_000_000 * lr["rUpper"] > lr["gammaMilli"] * lr["gammaMilli"] * lr["rLow"]:
            raise AssertionError(f"Lean gammaMilli bound violated on inst {lr['instId']}")

    # Cross-check JSON audit summary & independent GH statistics
    audit = json.loads(args.audit_json.read_text(encoding="utf-8"))
    if audit["total_instances"] != 65 or audit["exact_t3_count"] != 57 or audit["t5_gap_count"] != 8:
        raise AssertionError("Unexpected audit JSON top-level counts")
    inst_by_id = {x["inst_id"]: x for x in audit["instances"]}
    if len(inst_by_id) != 65:
        raise AssertionError("Expected 65 instances in audit JSON")

    for cr in recs:
        sp = spec_by_id[cr["inst_id"]]
        ax = inst_by_id[cr["inst_id"]]
        if (ax["dim"], ax["rank"], ax["q"], ax["tag"], ax["r_low"], ax["r_upper"]) != (
            cr["dim"], cr["rank"], cr["q"], cr["tag"], cr["r_low"], cr["r_upper"]
        ):
            raise AssertionError(f"Audit JSON mismatch vs cert on inst {cr['inst_id']}")
        gh = gh_euclidean(sp["dim"], sp["rank"], sp["q"])
        if abs(gh - sp["gh"]) > 1e-4:
            raise AssertionError(f"GH mismatch on inst {cr['inst_id']}: {gh} vs {sp['gh']}")

    r12 = [x for x in audit["instances"] if x["rung"] in (1, 2)]
    rand_by_key = {(x["dim"], x["rank"], x["q"]): x for x in r12 if x["family"] == "RAND_QARY"}
    crt_pp = [100.0 * (x["lam_hi_over_gh"] - rand_by_key[(x["dim"], x["rank"], x["q"])]["lam_hi_over_gh"]) for x in r12 if x["family"] == "CRT_VAND"]
    nega_pp = [100.0 * (x["lam_hi_over_gh"] - rand_by_key[(x["dim"], x["rank"], x["q"])]["lam_hi_over_gh"]) for x in r12 if x["family"] == "MOD_NEGA"]
    pr = audit["paired_r12_comparison"]
    if abs(statistics.mean(crt_pp) - pr["crt_vand"]["mean_paired_delta_pp"]) > 0.02:
        raise AssertionError("CRT_VAND paired delta mismatch")
    if abs(statistics.mean(nega_pp) - pr["mod_nega"]["mean_paired_delta_pp"]) > 0.02:
        raise AssertionError("MOD_NEGA paired delta mismatch")
    na = audit["node_accounting"]
    if na["verifier_nodes_total"] != 52988539259 or sum(na["verifier_nodes_by_rung"].values()) != 52988539259:
        raise AssertionError("Verifier node accounting mismatch")
    if sum(x["generator_nodes"] for x in audit["instances"]) != na["generator_nodes_total"]:
        raise AssertionError("Generator node accounting mismatch")

    print(
        f"PASS_PYTHON_CROSS_CHECK instances={len(recs)} basis_rows={total_basis_rows} "
        f"bareiss_exact={len(recs)}/{len(recs)} lean_rows={len(lean_rows)}/{len(recs)} audit_json=65/65"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
