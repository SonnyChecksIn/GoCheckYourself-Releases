"""
Independent reduced polynomial evaluator & FieldSqrtCols end-to-end Z3 scan.

1. Audits a 32-bit QF_BV model of FieldSqrtCols (operations/field/field_sqrt.rs:97-138)
   uniqueness at 16-bit prime M = 65519 (2^16 - 17) across 5 concrete (a, is_odd) inputs,
   with 3 planted negative controls (drop lsb_eq, range_lt_M, and_lsb -> SAT).
2. Independently checks AddwOperation planted control using pure Python F_p polynomial arithmetic.
"""

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/verify_poly_controls.py is a library module only (B13-R10.1); run 'python3 -B -O -I verify.py' from the package root instead.\n")
    raise SystemExit(2)

import json
import os
import re
import subprocess
import time
from typing import Dict, List, Optional, Tuple

P = 2130706433
BASE_U16 = 1 << 16
INV_256 = pow(256, P - 2, P)
INV_65536 = pow(65536, P - 2, P)


def run_z3(smt_text: str, timeout_sec: int = 30) -> Tuple[str, Dict[str, int], float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["z3", "-in", f"-T:{timeout_sec}"],
        input=smt_text,
        text=True,
        capture_output=True,
        check=False,
    )
    elapsed = time.perf_counter() - t0
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    status = lines[0] if lines else f"error(rc={proc.returncode}): {proc.stderr[:200]}"
    vals: Dict[str, int] = {}
    if status == "sat" and len(lines) > 1:
        body = "\n".join(lines[1:])
        for m in re.finditer(r"\(\s*([A-Za-z0-9_]+)\s+(\(- \d+\)|\d+)\s*\)", body):
            name, raw = m.group(1), m.group(2)
            vals[name] = -int(raw[3:-1]) if raw.startswith("(- ") else int(raw)
    return status, vals, elapsed


def check_field_sqrt_concrete(a_val: int, is_odd: int, mode: str = "dual", drop: Optional[str] = None) -> Dict:
    """
    End-to-end FieldSqrtCols uniqueness check in QF_BV (32-bit exact modular arithmetic)
    for 16-bit prime M = 65519 (2^16 - 17, 3 mod 4), complementing our QF_LIA proofs of
    EvalFieldOp (p_vanishing(256) == 0) and FieldLtCols (sqrt < M, tested up to 32B Ed25519).
    """
    M = 65519
    lines = ["(set-logic QF_BV)"]
    lines.append(f"(define-fun M () (_ BitVec 32) #x{M:08x})")
    lines.append(f"(define-fun a () (_ BitVec 32) #x{a_val:08x})")
    lines.append(f"(define-fun is_odd () (_ BitVec 1) #b{is_odd})")

    def emit_w(pfx: str) -> str:
        s = f"{pfx}_s"
        k = f"{pfx}_k"
        lines.append(f"(declare-const {s} (_ BitVec 32))")
        lines.append(f"(declare-const {k} (_ BitVec 32))")
        # 2 u8 limbs: 0 <= s < 2^16, 0 <= k < 2^16
        lines.append(f"(assert (bvult {s} #x00010000))")
        lines.append(f"(assert (bvult {k} #x00010000))")
        lines.append(f"(assert (= (bvmul {s} {s}) (bvadd a (bvmul {k} M))))")
        if drop != "range_lt_M":
            lines.append(f"(assert (bvult {s} M))")
        lsb = f"{pfx}_lsb"
        lines.append(f"(declare-const {lsb} (_ BitVec 1))")
        if drop != "lsb_eq":
            lines.append(f"(assert (= {lsb} is_odd))")
        if drop != "and_lsb":
            lines.append(f"(assert (= ((_ extract 0 0) {s}) {lsb}))")
        return s

    w1 = emit_w("w1")
    w2 = emit_w("w2")
    lines.append(f"(assert (not (= {w1} {w2})))")
    lines.append("(check-sat)")
    if mode == "sat_vals":
        lines.append(f"(get-value ({w1} {w2}))")
    st, vals, dt = run_z3("\n".join(lines), timeout_sec=15)
    return {"chip": "FieldSqrtCols", "a": a_val, "is_odd": is_odd, "drop": drop, "status": st, "time_s": round(dt, 4), "vals": vals}


def eval_addw_poly(a: Tuple[int, ...], b: Tuple[int, ...], v: Tuple[int, int], msb: int, drop: Optional[str] = None) -> bool:
    carry = 0
    for i in range(2):
        if drop != "val_u16" and not (0 <= v[i] % P < BASE_U16):
            return False
        carry = ((a[i] + b[i] - v[i] + carry) * INV_65536) % P
        if drop != "carry_bool" and carry not in (0, 1):
            return False
    if msb not in (0, 1):
        return False
    if drop != "msb_range":
        if not (0 <= (2 * v[1] - msb * BASE_U16) % P < BASE_U16):
            return False
    return True


def main() -> None:
    print("=== FieldSqrtCols (M = 2^16 - 17 = 65519) ===")
    sqrt_checks = [
        ("FieldSqrtCols a=4 odd=0", 4, 0, None),
        ("FieldSqrtCols a=4 odd=1", 4, 1, None),
        ("FieldSqrtCols a=0 odd=0", 0, 0, None),
        ("FieldSqrtCols a=9 odd=1", 9, 1, None),
        ("FieldSqrtCols a=1 odd=0", 1, 0, None),
        ("FieldSqrtCols neg drop lsb_eq", 4, 0, "lsb_eq"),
        ("FieldSqrtCols neg drop range_lt_M", 1, 0, "range_lt_M"),
        ("FieldSqrtCols neg drop and_lsb", 4, 0, "and_lsb"),
    ]
    sqrt_res = []
    for label, av, odd, drop in sqrt_checks:
        r = check_field_sqrt_concrete(av, odd, "sat_vals" if drop else "dual", drop=drop)
        r["label"] = label
        sqrt_res.append(r)
        print(f"  {label:35s}: {r['status']:6s} ({r['time_s']}s)", flush=True)

    # Polynomial evaluator sanity check on planted negative control for AddwOperation
    # Demonstrate a planted fake witness for AddwOperation when carry_bool is dropped:
    if eval_addw_poly((1, 0, 0, 0), (2, 0, 0, 0), (3, 1), 0, drop=None):
        raise RuntimeError("AddwOperation full check accepted fake witness")
    if not eval_addw_poly((1, 0, 0, 0), (2, 0, 0, 0), (3, 1), 0, drop="carry_bool"):
        raise RuntimeError("AddwOperation dropped carry_bool rejected fake witness")
    print("  Reduced poly evaluator confirmed AddwOperation planted control (valid=False, dropped=True)")

    out_path = os.path.join(os.environ.get("GCY_OUT", "out"), "field_sqrt_results.json")
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(sqrt_res, f, indent=2)
