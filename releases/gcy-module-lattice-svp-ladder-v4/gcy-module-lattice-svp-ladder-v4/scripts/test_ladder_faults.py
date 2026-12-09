#!/usr/bin/env python3
"""Pure-stdlib planted-fault, GMP-fallback & thread-invariance suite for GCY Module-Lattice SVP Ladder v3."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

RECORD_HDR_FMT = "<IHHIIBQ Q".replace(" ", "")  # inst_id(4), dim(2), rank(2), q(4), zeta(4), tag(1), r_low(8), r_upper(8) = 33 bytes


def parse_cert(data: bytes) -> tuple[bytes, list[dict]]:
    magic, ver, cnt, spec_sha = struct.unpack_from("<8sII32s", data, 0)
    if magic != b"GCYSVPL1" or ver != 1:
        raise RuntimeError(f"Unexpected header {magic!r} ver={ver}")
    pos = 48
    records = []
    for _ in range(cnt):
        start = pos
        inst_id, dim, rank, q, zeta, tag, r_low, r_upper = struct.unpack_from(RECORD_HDR_FMT, data, pos)
        pos += 33
        if tag in (1, 3, 5):
            pos += dim * 4
        elif tag == 4:
            (nv,) = struct.unpack_from("<I", data, pos)
            pos += 4 + nv * dim * 4
        elif tag != 2:
            raise RuntimeError(f"Unknown tag {tag}")
        if tag != 1:
            width = data[pos]
            pos += 1 + dim * dim * (2 if width == 1 else 4)
        records.append({
            "inst_id": inst_id,
            "dim": dim,
            "rank": rank,
            "q": q,
            "zeta": zeta,
            "tag": tag,
            "r_low": r_low,
            "r_upper": r_upper,
            "raw": bytearray(data[start:pos]),
        })
    return bytearray(data[:48]), records


def pack_cert(header: bytes | bytearray, records: list[dict]) -> bytes:
    return bytes(header) + b"".join(bytes(r["raw"]) for r in records)


def run_verify(verifier: Path, cert: Path, spec: Path, threads: int, subset: bool = False) -> tuple[int, str]:
    cmd = [str(verifier), "--cert", str(cert), "--spec", str(spec), "--threads", str(threads), "--no-classic-check"]
    if subset:
        cmd.append("--subset")
    cp = subprocess.run(cmd, capture_output=True, text=True)
    return cp.returncode, (cp.stdout + cp.stderr).strip()


def extract_basis(rec_raw: bytearray, dim: int, tag: int) -> tuple[int, int, list[list[int]]]:
    off = 33
    if tag in (1, 3, 5):
        off += dim * 4
    elif tag == 4:
        (nv,) = struct.unpack_from("<I", rec_raw, off)
        off += 4 + nv * dim * 4
    width = rec_raw[off]
    mat_off = off + 1
    fmt = f"<{dim * dim}{'h' if width == 1 else 'i'}"
    vals = list(struct.unpack_from(fmt, rec_raw, mat_off))
    B = [vals[r * dim:(r + 1) * dim] for r in range(dim)]
    return off, width, B


def set_basis(rec_raw: bytearray, basis_off: int, B: list[list[int]]) -> bytearray:
    dim = len(B)
    flat = [x for row in B for x in row]
    max_abs = max(abs(x) for x in flat)
    width = 1 if max_abs <= 32767 else 2
    prefix = bytes(rec_raw[:basis_off])
    if width == 1:
        body = struct.pack(f"<B{dim * dim}h", 1, *flat)
    else:
        body = struct.pack(f"<B{dim * dim}i", 2, *flat)
    return bytearray(prefix + body)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--verifier", type=Path, required=True)
    ap.add_argument("--cert", type=Path, required=True)
    ap.add_argument("--spec", type=Path, required=True)
    ap.add_argument("--bundle-root", type=Path, required=True)
    ap.add_argument("--threads", type=int, default=12)
    args = ap.parse_args()

    raw = args.cert.read_bytes()
    header, recs0 = parse_cert(raw)
    results = []

    with tempfile.TemporaryDirectory(prefix="ladder_faults_") as td:
        td_path = Path(td)

        # 1. Corrupted basis (perturb B[0][0] + 1 on inst 0 -> FAIL_BASIS_ROW_NOT_IN_L)
        recs = [dict(r, raw=bytearray(r["raw"])) for r in recs0]
        boff, _, B0 = extract_basis(recs[0]["raw"], recs[0]["dim"], recs[0]["tag"])
        B0[0][0] += 1
        recs[0]["raw"] = set_basis(recs[0]["raw"], boff, B0)
        p1 = td_path / "f1.bin"
        p1.write_bytes(pack_cert(header, recs))
        rc, msg = run_verify(args.verifier, p1, args.spec, args.threads)
        results.append({"fault": "1_corrupted_basis", "rc": rc, "rejected": rc != 0 and "FAIL_BASIS_ROW_NOT_IN_L" in msg, "msg": msg})

        # 2. Bad det^2 (double row 0 of valid basis on inst 0 -> FAIL_SUBLATTICE_DET_MISMATCH)
        recs = [dict(r, raw=bytearray(r["raw"])) for r in recs0]
        boff, _, B0 = extract_basis(recs[0]["raw"], recs[0]["dim"], recs[0]["tag"])
        B0[0] = [2 * x for x in B0[0]]
        recs[0]["raw"] = set_basis(recs[0]["raw"], boff, B0)
        p2 = td_path / "f2.bin"
        p2.write_bytes(pack_cert(header, recs))
        rc, msg = run_verify(args.verifier, p2, args.spec, args.threads)
        results.append({"fault": "2_bad_det2", "rc": rc, "rejected": rc != 0 and "FAIL_SUBLATTICE_DET_MISMATCH" in msg, "msg": msg})

        # 3. Off-by-1 R^2 (set inst 0 tag=2 T2_EXCLUSION with r_low = lambda1^2 -> FAIL_FALSE_NEGATIVE_SHORT_VECTOR_FOUND)
        recs = [dict(r, raw=bytearray(r["raw"])) for r in recs0]
        boff0, _, B0 = extract_basis(recs[0]["raw"], recs[0]["dim"], recs[0]["tag"])
        r_up0 = recs[0]["r_upper"]
        hdr_only = bytearray(recs[0]["raw"][:33])
        hdr_only[16] = 2  # TAG_T2_EXCLUSION
        struct.pack_into("<QQ", hdr_only, 17, r_up0, r_up0)
        recs[0]["raw"] = set_basis(bytearray(hdr_only + recs[0]["raw"][boff0:]), 33, B0)
        p3 = td_path / "f3.bin"
        p3.write_bytes(pack_cert(header, recs))
        rc, msg = run_verify(args.verifier, p3, args.spec, args.threads)
        results.append({"fault": "3_off_by_1_R2", "rc": rc, "rejected": rc != 0 and "FAIL_FALSE_NEGATIVE_SHORT_VECTOR_FOUND" in msg, "msg": msg})

        # 4. Swapped witness (copy witness from inst 1 into inst 0 -> FAIL_WITNESS_NOT_IN_L)
        recs = [dict(r, raw=bytearray(r["raw"])) for r in recs0]
        d0 = recs[0]["dim"]
        w1 = recs[1]["raw"][33:33 + 4 * d0]
        recs[0]["raw"][33:33 + 4 * d0] = w1
        p4 = td_path / "f4.bin"
        p4.write_bytes(pack_cert(header, recs))
        rc, msg = run_verify(args.verifier, p4, args.spec, args.threads)
        results.append({"fault": "4_swapped_witness", "rc": rc, "rejected": rc != 0 and "FAIL_WITNESS_NOT_IN_L" in msg, "msg": msg})

        # 5. Zero witness (zero out inst 0 witness -> FAIL_WITNESS_ZERO)
        recs = [dict(r, raw=bytearray(r["raw"])) for r in recs0]
        d0 = recs[0]["dim"]
        recs[0]["raw"][33:33 + 4 * d0] = b"\x00" * (4 * d0)
        p5 = td_path / "f5.bin"
        p5.write_bytes(pack_cert(header, recs))
        rc, msg = run_verify(args.verifier, p5, args.spec, args.threads)
        results.append({"fault": "5_zero_witness", "rc": rc, "rejected": rc != 0 and "FAIL_WITNESS_ZERO" in msg, "msg": msg})

        # 6. Overflow edge (valid L vector near int32 max whose square overflows int64 -> FAIL_WITNESS_NORM)
        recs = [dict(r, raw=bytearray(r["raw"])) for r in recs0]
        d0 = recs[0]["dim"]
        w0 = list(struct.unpack_from(f"<{d0}i", recs[0]["raw"], 33))
        w0[0] += 600000 * recs[0]["q"]  # stays in L, ~2e9 fits int32, square ~4e18 overflows signed int64 if unchecked
        struct.pack_into(f"<{d0}i", recs[0]["raw"], 33, *w0)
        p6 = td_path / "f6.bin"
        p6.write_bytes(pack_cert(header, recs))
        rc, msg = run_verify(args.verifier, p6, args.spec, args.threads)
        results.append({"fault": "6_overflow_edge", "rc": rc, "rejected": rc != 0 and "FAIL_WITNESS_NORM" in msg, "msg": msg})

        # 7. Truncated file (chop last 100 bytes -> FAIL_TRUNCATED_CERT)
        p7 = td_path / "f7.bin"
        p7.write_bytes(raw[:-100])
        rc, msg = run_verify(args.verifier, p7, args.spec, args.threads)
        results.append({"fault": "7_truncated_file", "rc": rc, "rejected": rc != 0 and "FAIL_TRUNCATED_CERT" in msg, "msg": msg})

        # 8. Symlink escape (verify_ladder.sh must reject symlink in bundle -> FAIL_NON_REGULAR_ENTRY)
        sym_bundle = td_path / "sym_bundle"
        shutil.copytree(args.bundle_root, sym_bundle)
        os.symlink("/etc/passwd", sym_bundle / "data" / "escape_link")
        cp_sym = subprocess.run(
            ["bash", str(sym_bundle / "scripts" / "verify_ladder.sh"), str(args.threads)],
            capture_output=True, text=True,
        )
        sym_msg = (cp_sym.stdout + cp_sym.stderr).strip()
        results.append({"fault": "8_symlink_escape", "rc": cp_sym.returncode, "rejected": cp_sym.returncode != 0 and "FAIL_NON_REGULAR_ENTRY" in sym_msg, "msg": sym_msg})

        # 9. Wrong q (mutate q in record 0 from 3329 to 3331 -> FAIL_PARAM_MISMATCH_Q)
        recs = [dict(r, raw=bytearray(r["raw"])) for r in recs0]
        struct.pack_into("<I", recs[0]["raw"], 8, recs[0]["q"] + 2)
        p9 = td_path / "f9.bin"
        p9.write_bytes(pack_cert(header, recs))
        rc, msg = run_verify(args.verifier, p9, args.spec, args.threads)
        results.append({"fault": "9_wrong_q", "rc": rc, "rejected": rc != 0 and "FAIL_PARAM_MISMATCH_Q" in msg, "msg": msg})

        # 10. Missing instance (drop last record & decrement count -> FAIL_INSTANCE_COUNT)
        hdr10 = bytearray(header)
        struct.pack_into("<I", hdr10, 12, len(recs0) - 1)
        p10 = td_path / "f10.bin"
        p10.write_bytes(pack_cert(hdr10, recs0[:-1]))
        rc, msg = run_verify(args.verifier, p10, args.spec, args.threads)
        results.append({"fault": "10_missing_instance", "rc": rc, "rejected": rc != 0 and "FAIL_INSTANCE_COUNT" in msg, "msg": msg})

        # 11. Mislabeled T3 from gap (mutate a T5_GAP record's tag from 5 to 3 -> FAIL_T3_GAP_NONZERO)
        recs = [dict(r, raw=bytearray(r["raw"])) for r in recs0]
        gap_idx = next((i for i, r in enumerate(recs) if r["tag"] == 5), None)
        if gap_idx is None:
            raise RuntimeError("No T5_GAP record found to test fault 11")
        recs[gap_idx]["raw"][16] = 3
        p11 = td_path / "f11.bin"
        p11.write_bytes(pack_cert(header, recs))
        rc, msg = run_verify(args.verifier, p11, args.spec, args.threads)
        results.append({"fault": "11_mislabeled_T3_from_gap", "rc": rc, "rejected": rc != 0 and "FAIL_T3_GAP_NONZERO" in msg, "msg": msg})

        # 12. Corrupted spec pin (alter spec byte -> FAIL_SPEC_NOT_PINNED)
        spec_bad = td_path / "bad_spec.tsv"
        spec_bytes = bytearray(args.spec.read_bytes())
        spec_bytes[-2] = ord("9") if spec_bytes[-2] != ord("9") else ord("8")
        spec_bad.write_bytes(bytes(spec_bytes))
        rc, msg = run_verify(args.verifier, args.cert, spec_bad, args.threads)
        results.append({"fault": "12_corrupted_spec_pin", "rc": rc, "rejected": rc != 0 and "FAIL_SPEC_NOT_PINNED" in msg, "msg": msg})

        # Positive GMP exact-fallback check: unimodularly shear row 1 of inst 0 by +1,100,000 * row 0
        # so |mu[1][0]| > 2^20 forces fp_ok=false and exact GMP rec_exact must still verify PASS with exact_fallbacks >= 1
        recs_fb = [dict(r, raw=bytearray(r["raw"])) for r in recs0[:1]]
        boff0, _, B0 = extract_basis(recs_fb[0]["raw"], recs_fb[0]["dim"], recs_fb[0]["tag"])
        B0[1] = [B0[1][c] + 1100000 * B0[0][c] for c in range(recs_fb[0]["dim"])]
        recs_fb[0]["raw"] = set_basis(recs_fb[0]["raw"], boff0, B0)
        hdr_fb = bytearray(header)
        struct.pack_into("<I", hdr_fb, 12, 1)
        p_fb = td_path / "pos_gmp_fallback.bin"
        p_fb.write_bytes(pack_cert(hdr_fb, recs_fb))
        rc_fb, msg_fb = run_verify(args.verifier, p_fb, args.spec, args.threads, subset=True)
        fb_ok = (rc_fb == 0 and "PASS_LADDER_VERIFY" in msg_fb and "exact_fallbacks=1" in msg_fb)

        # Positive thread-count invariance test (Fix #1 regression check):
        # 1) Rung 1 (inst 0..17) must yield identical enum_nodes=802491 across threads=1, 4, 12
        # 2) Inst 48 (R3_d52_q3329_CRT_A, which dropped children at threads=4 in v1) must yield
        #    identical enum_nodes=333248999 across threads=4 and threads=12.
        hdr_r1 = bytearray(header)
        struct.pack_into("<I", hdr_r1, 12, 18)
        p_r1 = td_path / "r1_subset.bin"
        p_r1.write_bytes(pack_cert(hdr_r1, recs0[:18]))
        r1_nodes = {}
        r1_ok = True
        for th in (1, 4, 12):
            rc_t, msg_t = run_verify(args.verifier, p_r1, args.spec, th, subset=True)
            m = re.search(r"enum_nodes=(\d+)", msg_t)
            nodes_t = int(m.group(1)) if m else -1
            r1_nodes[str(th)] = nodes_t
            if rc_t != 0 or nodes_t != 802491:
                r1_ok = False

        hdr_i48 = bytearray(header)
        struct.pack_into("<I", hdr_i48, 12, 1)
        p_i48 = td_path / "inst48_subset.bin"
        p_i48.write_bytes(pack_cert(hdr_i48, [recs0[48]]))
        i48_nodes = {}
        i48_ok = True
        for th in (4, 12):
            rc_t, msg_t = run_verify(args.verifier, p_i48, args.spec, th, subset=True)
            m = re.search(r"enum_nodes=(\d+)", msg_t)
            nodes_t = int(m.group(1)) if m else -1
            i48_nodes[str(th)] = nodes_t
            if rc_t != 0 or nodes_t != 333248999:
                i48_ok = False

        thread_inv_ok = r1_ok and i48_ok and (len(set(r1_nodes.values())) == 1) and (len(set(i48_nodes.values())) == 1)

    passed = all(x["rejected"] for x in results) and fb_ok and thread_inv_ok
    out = {
        "all_rejected": all(x["rejected"] for x in results),
        "fault_count": len(results),
        "gmp_fallback_positive_ok": fb_ok,
        "gmp_fallback_msg": msg_fb,
        "thread_invariance_ok": thread_inv_ok,
        "r1_nodes_by_threads": r1_nodes,
        "inst48_nodes_by_threads": i48_nodes,
        "cases": results,
    }
    print(json.dumps(out, indent=2))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
