#!/usr/bin/env python3
"""Standalone pure-stdlib verifier for the 44 mirrored covering arrays (AST_ASSERTS=0, ZERO_WRITE=1)."""
from __future__ import annotations

import hashlib
import itertools
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
COL = HERE.parent


def fail(msg: str) -> None:
    print(f"FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def parse_and_check_shape(p: Path, n: int, k: int, v: int) -> list[tuple[int, ...]]:
    raw = p.read_bytes()
    if not raw.endswith(b"\n"):
        fail(f"{p.name}: missing trailing newline")
    lines = raw.decode("utf-8").splitlines()
    if len(lines) != n:
        fail(f"{p.name}: row count {len(lines)} != {n}")
    rows: list[tuple[int, ...]] = []
    for i, ln in enumerate(lines):
        toks = ln.split(" ")
        if len(toks) != k:
            fail(f"{p.name}: row {i} has {len(toks)} cols != {k}")
        vals = []
        for tok in toks:
            if not tok.isdigit() or (len(tok) > 1 and tok[0] == "0"):
                fail(f"{p.name}: non-canonical token {tok!r} on row {i}")
            x = int(tok)
            if x < 0 or x >= v:
                fail(f"{p.name}: symbol {x} out of range 0..{v - 1}")
            vals.append(x)
        rows.append(tuple(vals))
    return rows


def check_exhaustive_small(rows: list[tuple[int, ...]], t: int, k: int, v: int) -> int:
    """Exact missing-tuple count for manageable arrays (returns 0 iff valid CA)."""
    need = v ** t
    cols = [[row[c] for row in rows] for c in range(k)]
    missing = 0
    for comb in itertools.combinations(range(k), t):
        seen = set()
        for r in range(len(rows)):
            code = 0
            for c in comb:
                code = code * v + cols[c][r]
            seen.add(code)
            if len(seen) == need:
                break
        if len(seen) < need:
            missing += need - len(seen)
    return missing


def main() -> None:
    manifest = json.loads((COL / "arrays-table.json").read_text(encoding="utf-8"))
    arrays = manifest.get("arrays", [])
    if len(arrays) != 44:
        fail(f"Expected 44 arrays in manifest, got {len(arrays)}")

    # 1. Verify SHA256SUMS.txt
    sums_path = HERE / "SHA256SUMS.txt"
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split("  ", 1)
        target = HERE / rel
        if not target.is_file():
            fail(f"Missing checksummed file: {rel}")
        got = sha256_file(target)
        if got != expected:
            fail(f"Checksum mismatch for {rel}: {got} != {expected}")

    # 2. Verify all 44 arrays: exact SHA-256, canonical shape, and exhaustive coverage on CA(94;5,17,2) + CA(195;4,14,3) + planted faults
    exhaustive_checked = 0
    planted_rejected = 0
    for rec in arrays:
        rel_mirror = rec["mirror_file"]
        p = COL / rel_mirror
        if not p.is_file():
            fail(f"Missing array file: {rel_mirror}")
        if sha256_file(p) != rec["array_sha256"]:
            fail(f"Manifest SHA-256 mismatch for {rel_mirror}")
        rows = parse_and_check_shape(p, rec["N"], rec["k"], rec["v"])
        if rec["N"] <= 220 and rec["k"] <= 20:
            miss = check_exhaustive_small(rows, rec["t"], rec["k"], rec["v"])
            if miss != 0:
                fail(f"{p.name}: exhaustive check found {miss} missing tuples")
            exhaustive_checked += 1
            if rec["N"] == 94 and rec["t"] == 5 and rec["k"] == 17 and rec["v"] == 2:
                # Planted control 1: drop last row
                if check_exhaustive_small(rows[:-1], 5, 17, 2) <= 0:
                    fail("Planted drop-row control was not caught")
                planted_rejected += 1
                # Planted control 2: flip leading symbol
                bad_rows = list(rows)
                r0 = list(bad_rows[0])
                r0[0] = 1 - r0[0]
                bad_rows[0] = tuple(r0)
                if check_exhaustive_small(bad_rows, 5, 17, 2) <= 0:
                    fail("Planted flip-symbol control was not caught")
                planted_rejected += 1

    if exhaustive_checked < 3 or planted_rejected != 2:
        fail(f"Unexpected coverage/control counts: exhaustive={exhaustive_checked}, planted={planted_rejected}")

    print(
        f"MIRROR_ARRAYS_VERIFIED_OK: arrays=44/44 sha256=OK shape=44/44 exhaustive_spot={exhaustive_checked} planted_rejected={planted_rejected}/2 ZERO_WRITE=1"
    )


if __name__ == "__main__":
    main()
