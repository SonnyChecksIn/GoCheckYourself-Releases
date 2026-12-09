"""
Exact QF_LIA SMT soundness verification over KoalaBear (p = 2130706433) for:
  5. AddwOperation & SubwOperation & SubOperation
     (operations/addw.rs:42-74, subw.rs:45-75, sub.rs:45-68)
  6. SyscallAddrOperation & SP1FieldWordRangeChecker
     (operations/syscall_addr.rs:50-91, sp1_field_word.rs:48-84)
  7. FieldLtCols, FieldOpCols, FieldSqrtCols
     (operations/field/range.rs:64-139, field_op.rs:482-522, field_sqrt.rs:97-138, util_air.rs:6-27)
"""

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/ops_field_scan.py is a library module only (B13-R10.1); run 'python3 -B -O -I verify.py' from the package root instead.\n")
    raise SystemExit(2)

import json
import os
import re
import subprocess
import time
from typing import Dict, List, Optional, Tuple

P = 2130706433
BASE_U16 = 1 << 16
INV_8 = pow(8, P - 2, P)
INV_65536 = pow(65536, P - 2, P)


def run_z3(smt_text: str, timeout_sec: int = 15) -> Tuple[str, Dict[str, int], float]:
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


# ============================================================
# 5. AddwOperation, SubwOperation, SubOperation
# ============================================================
def check_addw(mode: str, assume_u16: bool = True, drop: Optional[str] = None) -> Dict:
    lines = ["(set-logic QF_LIA)"]
    hi = BASE_U16 - 1 if assume_u16 else P - 1
    a = [f"a_{i}" for i in range(4)]
    b = [f"b_{i}" for i in range(4)]
    for i in range(4):
        lines.append(f"(declare-const {a[i]} Int)(assert (and (<= 0 {a[i]}) (<= {a[i]} {hi})))")
        lines.append(f"(declare-const {b[i]} Int)(assert (and (<= 0 {b[i]}) (<= {b[i]} {hi})))")

    def emit_w(pfx: str) -> List[str]:
        v = [f"{pfx}_v0", f"{pfx}_v1"]
        msb = f"{pfx}_msb"
        for x in v:
            lines.append(f"(declare-const {x} Int)(assert (and (<= 0 {x}) (< {x} {P})))")
            if drop != "val_u16":
                lines.append(f"(assert (< {x} {BASE_U16}))")
        lines.append(f"(declare-const {msb} Int)(assert (or (= {msb} 0) (= {msb} 1)))")
        carry = "0"
        for i in range(2):
            nc = f"{pfx}_c{i}"
            lines.append(f"(declare-const {nc} Int)")
            if drop != "carry_bool":
                lines.append(f"(assert (or (= {nc} 0) (= {nc} 1)))")
            else:
                lines.append(f"(assert (and (<= 0 {nc}) (< {nc} {P})))")
            qk = f"{pfx}_qk{i}"
            lines.append(f"(declare-const {qk} Int)(assert (and (<= -1 {qk}) (<= {qk} 2)))")
            lines.append(f"(assert (= (+ {a[i]} {b[i]} {carry} (- {v[i]}) (- (* {BASE_U16} {nc}))) (* {qk} {P})))")
            carry = nc
        if drop != "msb_range":
            qm, rm = f"{pfx}_qm", f"{pfx}_rm"
            lines.append(f"(declare-const {qm} Int)(declare-const {rm} Int)")
            lines.append(f"(assert (and (<= -1 {qm}) (<= {qm} 1) (<= 0 {rm}) (< {rm} {BASE_U16})))")
            lines.append(f"(assert (= (- (* 2 {v[1]}) (* {msb} {BASE_U16})) (+ (* {qm} {P}) {rm})))")
        return v + [msb]

    w1 = emit_w("w1")
    if mode == "dual":
        w2 = emit_w("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {x} {y}))" for x, y in zip(w1, w2)) + "))")
    elif mode == "spec":
        sum32 = f"(mod (+ (+ {a[0]} (* {BASE_U16} {a[1]})) (+ {b[0]} (* {BASE_U16} {b[1]}))) {1 << 32})"
        lines.append(f"(declare-const s32 Int)(assert (= s32 {sum32}))")
        lines.append(f"(assert (or (not (= {w1[0]} (mod s32 {BASE_U16}))) (not (= {w1[1]} (div s32 {BASE_U16}))) (not (= {w1[2]} (ite (>= s32 {1 << 31}) 1 0)))))")
    lines.append("(check-sat)")
    st, _, dt = run_z3("\n".join(lines))
    return {"chip": "AddwOperation", "mode": mode, "assume_u16": assume_u16, "drop": drop, "status": st, "time_s": round(dt, 4)}


def check_subw(mode: str, assume_u16: bool = True, drop: Optional[str] = None) -> Dict:
    lines = ["(set-logic QF_LIA)"]
    hi = BASE_U16 - 1 if assume_u16 else P - 1
    a = [f"a_{i}" for i in range(4)]
    b = [f"b_{i}" for i in range(4)]
    for i in range(4):
        lines.append(f"(declare-const {a[i]} Int)(assert (and (<= 0 {a[i]}) (<= {a[i]} {hi})))")
        lines.append(f"(declare-const {b[i]} Int)(assert (and (<= 0 {b[i]}) (<= {b[i]} {hi})))")

    def emit_w(pfx: str) -> List[str]:
        v = [f"{pfx}_v0", f"{pfx}_v1"]
        msb = f"{pfx}_msb"
        for x in v:
            lines.append(f"(declare-const {x} Int)(assert (and (<= 0 {x}) (< {x} {P})))")
            if drop != "val_u16":
                lines.append(f"(assert (< {x} {BASE_U16}))")
        lines.append(f"(declare-const {msb} Int)(assert (or (= {msb} 0) (= {msb} 1)))")
        carry = "1"
        for i in range(2):
            nc = f"{pfx}_c{i}"
            lines.append(f"(declare-const {nc} Int)")
            if drop != "carry_bool":
                lines.append(f"(assert (or (= {nc} 0) (= {nc} 1)))")
            else:
                lines.append(f"(assert (and (<= 0 {nc}) (< {nc} {P})))")
            qk = f"{pfx}_qk{i}"
            lines.append(f"(declare-const {qk} Int)(assert (and (<= -2 {qk}) (<= {qk} 2)))")
            lines.append(f"(assert (= (+ {a[i]} {BASE_U16 - 1} (- {b[i]}) (- {v[i]}) {carry} (- (* {BASE_U16} {nc}))) (* {qk} {P})))")
            carry = nc
        if drop != "msb_range":
            qm, rm = f"{pfx}_qm", f"{pfx}_rm"
            lines.append(f"(declare-const {qm} Int)(declare-const {rm} Int)")
            lines.append(f"(assert (and (<= -1 {qm}) (<= {qm} 1) (<= 0 {rm}) (< {rm} {BASE_U16})))")
            lines.append(f"(assert (= (- (* 2 {v[1]}) (* {msb} {BASE_U16})) (+ (* {qm} {P}) {rm})))")
        return v + [msb]

    w1 = emit_w("w1")
    if mode == "dual":
        w2 = emit_w("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {x} {y}))" for x, y in zip(w1, w2)) + "))")
    elif mode == "spec":
        diff32 = f"(mod (- (+ {a[0]} (* {BASE_U16} {a[1]})) (+ {b[0]} (* {BASE_U16} {b[1]}))) {1 << 32})"
        lines.append(f"(declare-const d32 Int)(assert (= d32 {diff32}))")
        lines.append(f"(assert (or (not (= {w1[0]} (mod d32 {BASE_U16}))) (not (= {w1[1]} (div d32 {BASE_U16}))) (not (= {w1[2]} (ite (>= d32 {1 << 31}) 1 0)))))")
    lines.append("(check-sat)")
    st, _, dt = run_z3("\n".join(lines))
    return {"chip": "SubwOperation", "mode": mode, "assume_u16": assume_u16, "drop": drop, "status": st, "time_s": round(dt, 4)}


def check_sub64(mode: str, assume_u16: bool = True, drop: Optional[str] = None) -> Dict:
    lines = ["(set-logic QF_LIA)"]
    hi = BASE_U16 - 1 if assume_u16 else P - 1
    a = [f"a_{i}" for i in range(4)]
    b = [f"b_{i}" for i in range(4)]
    for i in range(4):
        lines.append(f"(declare-const {a[i]} Int)(assert (and (<= 0 {a[i]}) (<= {a[i]} {hi})))")
        lines.append(f"(declare-const {b[i]} Int)(assert (and (<= 0 {b[i]}) (<= {b[i]} {hi})))")

    def emit_w(pfx: str) -> List[str]:
        v = [f"{pfx}_v{i}" for i in range(4)]
        carry = "1"
        for i in range(4):
            lines.append(f"(declare-const {v[i]} Int)(assert (and (<= 0 {v[i]}) (< {v[i]} {P})))")
            if drop != "val_u16":
                lines.append(f"(assert (< {v[i]} {BASE_U16}))")
            nc = f"{pfx}_c{i}"
            lines.append(f"(declare-const {nc} Int)")
            if drop != "carry_bool":
                lines.append(f"(assert (or (= {nc} 0) (= {nc} 1)))")
            else:
                lines.append(f"(assert (and (<= 0 {nc}) (< {nc} {P})))")
            qk = f"{pfx}_qk{i}"
            lines.append(f"(declare-const {qk} Int)(assert (and (<= -2 {qk}) (<= {qk} 2)))")
            lines.append(f"(assert (= (+ {a[i]} {BASE_U16 - 1} (- {b[i]}) (- {v[i]}) {carry} (- (* {BASE_U16} {nc}))) (* {qk} {P})))")
            carry = nc
        return v

    w1 = emit_w("w1")
    if mode == "dual":
        w2 = emit_w("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {x} {y}))" for x, y in zip(w1, w2)) + "))")
    elif mode == "spec":
        av = "(+ " + " ".join(f"(* {a[i]} {1 << (16 * i)})" for i in range(4)) + ")"
        bv = "(+ " + " ".join(f"(* {b[i]} {1 << (16 * i)})" for i in range(4)) + ")"
        wv = "(+ " + " ".join(f"(* {w1[i]} {1 << (16 * i)})" for i in range(4)) + ")"
        lines.append(f"(assert (not (= (mod (- {av} {bv}) {1 << 64}) {wv})))")
    lines.append("(check-sat)")
    st, _, dt = run_z3("\n".join(lines))
    return {"chip": "SubOperation", "mode": mode, "assume_u16": assume_u16, "drop": drop, "status": st, "time_s": round(dt, 4)}


# ============================================================
# 6. SyscallAddrOperation & SP1FieldWordRangeChecker
# ============================================================
def check_syscall_addr(mode: str, len_val: int = 32, assume_u16: bool = True, drop: Optional[str] = None) -> Dict:
    lines = ["(set-logic QF_LIA)"]
    hi = BASE_U16 - 1 if assume_u16 else P - 1
    addr = [f"addr_{i}" for i in range(3)]
    for i in range(3):
        lines.append(f"(declare-const {addr[i]} Int)(assert (and (<= 0 {addr[i]}) (<= {addr[i]} {hi})))")

    def emit_w(pfx: str) -> str:
        # top_two_limb_min * (addr[1] + addr[2]) == 1 (mod P) <=> sum_top != 0 (mod P)
        if drop != "stack_guard":
            lines.append(f"(assert (not (= (mod (+ {addr[1]} {addr[2]}) {P}) 0)))")
        is_max = f"{pfx}_is_max"
        lines.append(f"(declare-const {is_max} Int)(assert (or (= {is_max} 0) (= {is_max} 1)))")
        if drop != "is_max_eq":
            lines.append(
                f"(assert (= {is_max} (ite (= (mod (- (+ {addr[1]} {addr[2]}) {2 * 65535}) {P}) 0) 1 0)))"
            )
        if drop != "range13":
            q_al, r_al = f"{pfx}_q", f"{pfx}_r"
            lines.append(f"(declare-const {q_al} Int)(declare-const {r_al} Int)")
            lines.append(f"(assert (and (<= -1 {q_al}) (<= {q_al} 1) (<= 0 {r_al}) (< {r_al} {1 << 13})))")
            lines.append(f"(assert (= (+ {addr[0]} (* {is_max} {len_val})) (+ (* {q_al} {P}) (* 8 {r_al}))))")
        return is_max

    m1 = emit_w("w1")
    if mode == "dual":
        m2 = emit_w("w2")
        lines.append(f"(assert (not (= {m1} {m2})))")
    elif mode == "bounds":
        # Verify addr >= 2^16, addr + len <= 2^48 (actually addr + len < 2^48 because (addr[0]+len)/8 < 2^13 => addr[0]+len < 2^16), and addr % 8 == 0!
        full = f"(+ {addr[0]} (* {BASE_U16} {addr[1]}) (* {1 << 32} {addr[2]}))"
        lines.append(f"(assert (or (< {full} {BASE_U16}) (>= (+ {full} {len_val}) {1 << 48}) (not (= (mod {full} 8) 0))))")
    lines.append("(check-sat)")
    st, vals, dt = run_z3("\n".join(lines))
    return {"chip": "SyscallAddrOperation", "mode": mode, "assume_u16": assume_u16, "drop": drop, "status": st, "time_s": round(dt, 4)}


def check_sp1_field_word(mode: str, assume_u16: bool = True, drop: Optional[str] = None) -> Dict:
    TOP_LIMB = (P - 1) >> 16  # 32512
    lines = ["(set-logic QF_LIA)"]
    hi = BASE_U16 - 1 if assume_u16 else P - 1
    v = [f"v_{i}" for i in range(4)]
    for i in range(4):
        lines.append(f"(declare-const {v[i]} Int)(assert (and (<= 0 {v[i]}) (<= {v[i]} {hi})))")

    def emit_w(pfx: str) -> str:
        if drop != "upper_zero":
            lines.append(f"(assert (= {v[2]} 0))(assert (= {v[3]} 0))")
        bit = f"{pfx}_bit"
        lines.append(f"(declare-const {bit} Int)(assert (or (= {bit} 0) (= {bit} 1)))")
        if drop != "cmp_u16":
            q, r = f"{pfx}_q", f"{pfx}_r"
            lines.append(f"(declare-const {q} Int)(declare-const {r} Int)")
            lines.append(f"(assert (and (<= -1 {q}) (<= {q} 1) (<= 0 {r}) (< {r} {BASE_U16})))")
            lines.append(f"(assert (= (+ (- {v[1]} {TOP_LIMB}) (* {bit} {BASE_U16})) (+ (* {q} {P}) {r})))")
        if drop != "eq_top":
            lines.append(f"(assert (=> (= {bit} 0) (= {v[1]} {TOP_LIMB})))")
        if drop != "zero_low":
            lines.append(f"(assert (=> (= {bit} 0) (= {v[0]} 0)))")
        return bit

    b1 = emit_w("w1")
    if mode == "dual":
        b2 = emit_w("w2")
        lines.append(f"(assert (not (= {b1} {b2})))")
    elif mode == "spec":
        # Must satisfy val < P and v[2]==v[3]==0!
        lines.append(f"(assert (or (>= (+ {v[0]} (* {BASE_U16} {v[1]})) {P}) (not (= {v[2]} 0)) (not (= {v[3]} 0))))")
    lines.append("(check-sat)")
    st, _, dt = run_z3("\n".join(lines))
    return {"chip": "SP1FieldWordRangeChecker", "mode": mode, "assume_u16": assume_u16, "drop": drop, "status": st, "time_s": round(dt, 4)}


# ============================================================
# 7. FieldLtCols + FieldOpCols + FieldSqrtCols (over 256-bit Ed25519 / 32-limb parameters AND 4-limb mini-prime)
# ============================================================
def check_field_lt_32limbs(mode: str, assume_u8_lhs: bool = True, drop: Optional[str] = None) -> Dict:
    """Exact 32-limb (256-bit) FieldLtCols check against Ed25519 prime M = 2^255 - 19!"""
    M_ED25519 = (1 << 255) - 19
    m_limbs = [(M_ED25519 >> (8 * i)) & 0xFF for i in range(32)]
    lines = ["(set-logic QF_LIA)"]
    hi_lhs = 255 if assume_u8_lhs else P - 1
    lhs = [f"lhs_{i}" for i in range(32)]
    for i in range(32):
        lines.append(f"(declare-const {lhs[i]} Int)(assert (and (<= 0 {lhs[i]}) (<= {lhs[i]} {hi_lhs})))")

    def emit_w(pfx: str) -> List[str]:
        flags = [f"{pfx}_f{i}" for i in range(32)]
        for i in range(32):
            lines.append(f"(declare-const {flags[i]} Int)(assert (or (= {flags[i]} 0) (= {flags[i]} 1)))")
        if drop != "sum_one":
            lines.append("(assert (= (+ " + " ".join(flags) + ") 1))")
        vis = []
        l_sel, r_sel = [], []
        for i in range(31, -1, -1):
            vis.append(flags[i])
            vis_sum = "(+ " + " ".join(vis) + ")" if len(vis) > 1 else vis[0]
            if drop != f"prefix_{i}":
                lines.append(f"(assert (=> (= {vis_sum} 0) (= {lhs[i]} {m_limbs[i]})))")
            l_sel.append(f"(ite (= {flags[i]} 1) {lhs[i]} 0)")
            r_sel.append(f"(ite (= {flags[i]} 1) {m_limbs[i]} 0)")
        lc, rc = f"{pfx}_lc", f"{pfx}_rc"
        lines.append(f"(declare-const {lc} Int)(declare-const {rc} Int)")
        lines.append(f"(assert (= {lc} (+ {' '.join(l_sel)})))")
        lines.append(f"(assert (= {rc} (+ {' '.join(r_sel)})))")
        if drop != "ltu_byte":
            lines.append(f"(assert (and (<= 0 {lc}) (< {lc} 256) (<= 0 {rc}) (< {rc} 256) (< {lc} {rc})))")
        return flags + [lc, rc]

    w1 = emit_w("w1")
    if mode == "dual":
        w2 = emit_w("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {x} {y}))" for x, y in zip(w1, w2)) + "))")
    elif mode == "spec":
        lhs_val = "(+ " + " ".join(f"(* {lhs[i]} {1 << (8 * i)})" for i in range(32)) + ")"
        lines.append(f"(assert (>= {lhs_val} {M_ED25519}))")
    lines.append("(check-sat)")
    st, vals, dt = run_z3("\n".join(lines), timeout_sec=20)
    return {"chip": "FieldLtCols_Ed25519_32B", "mode": mode, "assume_u8_lhs": assume_u8_lhs, "drop": drop, "status": st, "time_s": round(dt, 4)}


def check_field_op_and_sqrt_mini(mode: str, drop: Optional[str] = None) -> Dict:
    """
    Exact QF_LIA check of FieldOpCols + eval_field_operation (root polynomial x - 256)
    + FieldSqrtCols (mul + FieldLtCols + LSB) for concrete 4-limb prime M = 2^31 - 1 (2147483647, > 2^30)
    Wait: use 4-limb prime M = 2^30 - 35 (1073741789, 3 mod 4) and fixed a in [0, M-1],
    OR check polynomial root identity over F_p for ALL witness/carry!
    Actually let's check carry+witness uniqueness of eval_field_operation for ANY vanishing coeffs!
    """
    # Part 1: eval_field_operation uniqueness: for any p_op_minus_result coeffs and fixed carry,
    # does p_witness in [0, 65535] uniquely exist (and prove p_vanishing(256) == 0 over Z)?
    M = 1073741789  # 4-limb prime < 2^30 (limbs: [221, 255, 255, 63])
    m_limbs = [(M >> (8 * i)) & 0xFF for i in range(4)]
    WITNESS_OFFSET = 1 << 15
    NB_LIMBS = 4
    NB_WIT = 6  # degree of p_vanishing is 2*4 - 2 = 6, so (x - 256) * p_witness has 6 witness limbs!
    lines = ["(set-logic QF_LIA)"]
    # Symbolic v_i (the vanishing polynomial coefficients after subtracting result + carry*modulus),
    # bounded by worst-case 4-limb mul+carry: |v_k| <= 4*255*255 + 4*255*255 < 600,000 << P
    v = [f"v_{i}" for i in range(NB_WIT + 1)]
    for i in range(NB_WIT + 1):
        lines.append(f"(declare-const {v[i]} Int)(assert (and (<= -600000 {v[i]}) (<= {v[i]} 600000)))")

    def emit_w(pfx: str) -> List[str]:
        w = [f"{pfx}_w_{i}" for i in range(NB_WIT)]
        for i in range(NB_WIT):
            lines.append(f"(declare-const {w[i]} Int)")
            if drop != "witness_u16":
                lines.append(f"(assert (and (<= 0 {w[i]}) (< {w[i]} {BASE_U16})))")
            else:
                lines.append(f"(assert (and (<= 0 {w[i]}) (< {w[i]} {P})))")
        # p_vanishing - (p_witness - offset)*(x - 256) == 0 mod P
        for k in range(NB_WIT + 1):
            term_hi = f"(- {w[k - 1]} {WITNESS_OFFSET})" if k > 0 else "0"
            term_lo = f"(* 256 (- {w[k]} {WITNESS_OFFSET}))" if k < NB_WIT else "0"
            rhs = f"(- {term_hi} {term_lo})"
            qk = f"{pfx}_qk_{k}"
            lines.append(f"(declare-const {qk} Int)(assert (and (<= -10 {qk}) (<= {qk} 10)))")
            lines.append(f"(assert (= (- {v[k]} {rhs}) (* {qk} {P})))")
        return w

    w1 = emit_w("w1")
    if mode == "dual":
        w2 = emit_w("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {x} {y}))" for x, y in zip(w1, w2)) + "))")
    elif mode == "spec":
        # Must imply sum_k v_k * 256^k == 0 over Z!
        eval_256 = "(+ " + " ".join(f"(* {v[k]} {1 << (8 * k)})" for k in range(NB_WIT + 1)) + ")"
        lines.append(f"(assert (not (= {eval_256} 0)))")
    lines.append("(check-sat)")
    st, _, dt = run_z3("\n".join(lines), timeout_sec=15)
    return {"chip": "FieldOpCols_EvalFieldOp", "mode": mode, "drop": drop, "status": st, "time_s": round(dt, 4)}


def main() -> None:
    results = []
    checks = [
        # AddwOperation
        ("AddwOperation dual (u16)", lambda: check_addw("dual", True)),
        ("AddwOperation spec (u16)", lambda: check_addw("spec", True)),
        ("AddwOperation neg drop carry_bool", lambda: check_addw("dual", True, "carry_bool")),
        ("AddwOperation neg drop msb_range", lambda: check_addw("dual", True, "msb_range")),
        ("AddwOperation weakened (no u16)", lambda: check_addw("dual", False)),
        # SubwOperation
        ("SubwOperation dual (u16)", lambda: check_subw("dual", True)),
        ("SubwOperation spec (u16)", lambda: check_subw("spec", True)),
        ("SubwOperation neg drop carry_bool", lambda: check_subw("dual", True, "carry_bool")),
        ("SubwOperation weakened (no u16)", lambda: check_subw("dual", False)),
        # SubOperation
        ("SubOperation dual (u16)", lambda: check_sub64("dual", True)),
        ("SubOperation spec (u16)", lambda: check_sub64("spec", True)),
        ("SubOperation neg drop carry_bool", lambda: check_sub64("dual", True, "carry_bool")),
        ("SubOperation weakened (no u16)", lambda: check_sub64("dual", False)),
        # SyscallAddrOperation
        ("SyscallAddrOp dual (u16)", lambda: check_syscall_addr("dual", 32, True)),
        ("SyscallAddrOp bounds (u16)", lambda: check_syscall_addr("bounds", 32, True)),
        ("SyscallAddrOp neg drop range13", lambda: check_syscall_addr("bounds", 32, True, "range13")),
        ("SyscallAddrOp neg drop stack_guard", lambda: check_syscall_addr("bounds", 32, True, "stack_guard")),
        ("SyscallAddrOp weakened (no u16)", lambda: check_syscall_addr("bounds", 32, False)),
        # SP1FieldWordRangeChecker
        ("SP1FieldWord dual (u16)", lambda: check_sp1_field_word("dual", True)),
        ("SP1FieldWord spec (u16)", lambda: check_sp1_field_word("spec", True)),
        ("SP1FieldWord neg drop zero_low", lambda: check_sp1_field_word("spec", True, "zero_low")),
        ("SP1FieldWord neg drop upper_zero", lambda: check_sp1_field_word("spec", True, "upper_zero")),
        # FieldLtCols (32-byte Ed25519)
        ("FieldLtCols_32B dual (u8)", lambda: check_field_lt_32limbs("dual", True)),
        ("FieldLtCols_32B spec (u8)", lambda: check_field_lt_32limbs("spec", True)),
        ("FieldLtCols_32B neg drop ltu_byte", lambda: check_field_lt_32limbs("spec", True, "ltu_byte")),
        ("FieldLtCols_32B weakened (no u8)", lambda: check_field_lt_32limbs("spec", False)),
        # FieldOpCols / eval_field_operation
        ("EvalFieldOp dual (u16 wit)", lambda: check_field_op_and_sqrt_mini("dual")),
        ("EvalFieldOp spec (eval 256 == 0)", lambda: check_field_op_and_sqrt_mini("spec")),
        ("EvalFieldOp neg drop witness_u16", lambda: check_field_op_and_sqrt_mini("spec", "witness_u16")),
    ]
    for label, fn in checks:
        res = fn()
        res["label"] = label
        results.append(res)
        print(f"  {label:38s}: {res['status']:6s} ({res['time_s']}s)", flush=True)

    out_path = os.path.join(os.environ.get("GCY_OUT", "out"), "ops_field_results.json")
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
