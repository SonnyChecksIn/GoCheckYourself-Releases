#!/usr/bin/env python3
"""Independent pure-Python stdlib covering array verifier library with planted-fault controls.

Library-only module (B13-R10.1): direct execution exits 2 before any import or I/O.
"""

from __future__ import annotations

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/verify_ca.py is a library module only; run 'python3 -B -O -I -S verify.py' from the package root instead.\n")
    raise SystemExit(2)

import itertools
from pathlib import Path


def parse_array(path: Path, expected_t: int, expected_v: int,
                expected_n: int | None = None, expected_k: int | None = None) -> list[list[int]]:
    rows: list[list[int]] = []
    with path.open("r", encoding="utf-8") as f:
        for line_no, raw in enumerate(f, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            tokens = line.replace(",", " ").split()
            try:
                vals = [int(tok) for tok in tokens]
            except ValueError as exc:
                raise ValueError(f"Line {line_no}: non-integer token ({exc})") from exc
            for col_idx, val in enumerate(vals):
                if val < 0 or val >= expected_v:
                    raise ValueError(
                        f"Line {line_no}, col {col_idx}: symbol {val} outside 0..{expected_v - 1}"
                    )
            rows.append(vals)

    if not rows:
        raise ValueError("Array file contains no data rows")

    k = len(rows[0])
    for idx, r in enumerate(rows, 1):
        if len(r) != k:
            raise ValueError(f"Row {idx} has {len(r)} columns; expected {k}")

    n = len(rows)
    if expected_n is not None and n != expected_n:
        raise ValueError(f"Row count {n} != expected N={expected_n}")
    if expected_k is not None and k != expected_k:
        raise ValueError(f"Column count {k} != expected k={expected_k}")
    if expected_t < 1 or expected_t > k:
        raise ValueError(f"Invalid strength t={expected_t} for k={k}")
    if expected_v < 2:
        raise ValueError(f"Invalid alphabet size v={expected_v}")
    return rows


def check_coverage(rows: list[list[int]], t: int, v: int, max_report: int = 10) -> tuple[bool, int, int, list[tuple[tuple[int, ...], tuple[int, ...]]]]:
    n = len(rows)
    k = len(rows[0])
    target_count = v ** t
    cols_data = [[rows[r][c] for r in range(n)] for c in range(k)]

    total_tuples = 0
    missing_count = 0
    examples: list[tuple[tuple[int, ...], tuple[int, ...]]] = []

    powers = [v ** (t - 1 - i) for i in range(t)]

    for col_comb in itertools.combinations(range(k), t):
        total_tuples += 1
        seen = bytearray(target_count)
        c_lists = [cols_data[c] for c in col_comb]
        if t == 3:
            c0, c1, c2 = c_lists
            p0, p1 = powers[0], powers[1]
            for r in range(n):
                seen[c0[r] * p0 + c1[r] * p1 + c2[r]] = 1
        elif t == 4:
            c0, c1, c2, c3 = c_lists
            p0, p1, p2 = powers[0], powers[1], powers[2]
            for r in range(n):
                seen[c0[r] * p0 + c1[r] * p1 + c2[r] * p2 + c3[r]] = 1
        elif t == 5:
            c0, c1, c2, c3, c4 = c_lists
            p0, p1, p2, p3 = powers[0], powers[1], powers[2], powers[3]
            for r in range(n):
                seen[c0[r] * p0 + c1[r] * p1 + c2[r] * p2 + c3[r] * p3 + c4[r]] = 1
        else:
            for r in range(n):
                idx = 0
                for i in range(t):
                    idx = idx * v + c_lists[i][r]
                seen[idx] = 1

        covered = sum(seen)
        if covered != target_count:
            gap = target_count - covered
            missing_count += gap
            if len(examples) < max_report:
                for pat_idx, flag in enumerate(seen):
                    if not flag:
                        pat = []
                        rem = pat_idx
                        for _ in range(t):
                            pat.append(rem % v)
                            rem //= v
                        examples.append((col_comb, tuple(reversed(pat))))
                        if len(examples) >= max_report:
                            break

    return (missing_count == 0, total_tuples, missing_count, examples)


def find_unique_witness(rows: list[list[int]], t: int, v: int) -> tuple[int, int, int] | None:
    """Find a (row, col, alt_val) whose single flip breaks coverage, plus a row whose removal breaks coverage."""
    n = len(rows)
    k = len(rows[0])
    target_count = v ** t
    cols_data = [[rows[r][c] for r in range(n)] for c in range(k)]

    for col_comb in itertools.combinations(range(k), t):
        counts = [0] * target_count
        last_row = [-1] * target_count
        c_lists = [cols_data[c] for c in col_comb]
        for r in range(n):
            idx = 0
            for i in range(t):
                idx = idx * v + c_lists[i][r]
            counts[idx] += 1
            last_row[idx] = r
        for idx, cnt in enumerate(counts):
            if cnt == 1:
                r = last_row[idx]
                c = col_comb[0]
                alt = (rows[r][c] + 1) % v
                return (r, c, alt)
    return None


def run_planted_faults(rows: list[list[int]], t: int, v: int, require_both: bool = True) -> tuple[bool, str]:
    witness = find_unique_witness(rows, t, v)
    if witness is None:
        if require_both:
            return False, "could not find single-cell-flip witness (both single-cell flip and single-row drop required)"
        for r_drop in range(len(rows)):
            sub = rows[:r_drop] + rows[r_drop + 1:]
            ok, _, miss, _ = check_coverage(sub, t, v, max_report=1)
            if not ok:
                return True, f"planted-fault row-drop({r_drop}) rejected with {miss} missing interaction(s)"
        return False, "could not find single-flip or single-row-drop witness"

    r_w, c_w, alt_w = witness
    # Control 1: single-cell flip
    mutated = [row[:] for row in rows]
    mutated[r_w][c_w] = alt_w
    ok1, _, miss1, _ = check_coverage(mutated, t, v, max_report=1)
    if ok1:
        return False, f"planted-fault single-flip ({r_w},{c_w}->{alt_w}) unexpectedly passed!"

    # Control 2: single-row drop
    dropped = rows[:r_w] + rows[r_w + 1:]
    ok2, _, miss2, _ = check_coverage(dropped, t, v, max_report=1)
    if ok2:
        return False, f"planted-fault row-drop ({r_w}) unexpectedly passed!"

    return True, (
        f"planted-faults rejected as expected: "
        f"flip({r_w},{c_w}->{alt_w}) missed {miss1}; drop_row({r_w}) missed {miss2}"
    )
