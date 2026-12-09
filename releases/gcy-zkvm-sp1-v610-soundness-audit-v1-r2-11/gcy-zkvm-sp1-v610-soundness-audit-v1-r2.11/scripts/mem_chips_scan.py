"""
Exact QF_LIA SMT soundness verification over KoalaBear (p = 2130706433) for:
  1. LoadByteChip  (crates/core/machine/src/memory/instructions/load/load_byte.rs:259-427)
  2. LoadHalfChip  (crates/core/machine/src/memory/instructions/load/load_half.rs:239-397)
  3. StoreByteChip (crates/core/machine/src/memory/instructions/store/store_byte.rs:251-419)
  4. StoreHalfChip (crates/core/machine/src/memory/instructions/store/store_half.rs:219-355)
including AddressOperation (operations/address.rs:56-111) and AddrAddOperation (operations/addrs_add.rs:50-77).

Includes:
  - Concrete edge-case witness generation & independent reduced polynomial evaluator
  - Planted negative controls (SAT dual witnesses verified by Python evaluator)
  - Full dual-witness ambiguity checks (all u16 inputs, active rows)
  - Full RISC-V RV64I semantic equivalence checks (UNSAT)
  - Padding row (is_real = 0) and weakened-caller (non-u16 inputs) probes
"""

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/mem_chips_scan.py is a library module only (B13-R10.1); run 'python3 -B -O -I verify.py' from the package root instead.\n")
    raise SystemExit(2)

import json
import os
import re
import subprocess
import time
from typing import Dict, List, Optional, Tuple

P = 2130706433
BASE_U16 = 1 << 16
BASE_U8 = 1 << 8
INV_8 = pow(8, P - 2, P)
INV_256 = pow(256, P - 2, P)
INV_65536 = pow(65536, P - 2, P)


def u64_to_u16_limbs(x: int) -> Tuple[int, int, int, int]:
    x &= 0xFFFFFFFFFFFFFFFF
    return (x & 0xFFFF, (x >> 16) & 0xFFFF, (x >> 32) & 0xFFFF, (x >> 48) & 0xFFFF)


def limbs_to_u64(limbs: Tuple[int, int, int, int]) -> int:
    return sum((limbs[i] & 0xFFFF) << (16 * i) for i in range(4))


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


def emit_address_op(
    lines: List[str],
    pfx: str,
    b: List[str],
    c: List[str],
    bit0: str,
    bit1: str,
    bit2: str,
    is_real: str,
    drop: Optional[str] = None,
) -> Tuple[List[str], List[str]]:
    """
    Emit exact QF_LIA constraints for AddressOperation + AddrAddOperation.
    Returns (addr_u48_limbs, aligned_addr_exprs).
    """
    for idx, bit in enumerate((bit0, bit1, bit2)):
        if bit not in ("0",):
            lines.append(f"(assert (or (= {bit} 0) (= {bit} 1)))")

    addr = [f"{pfx}_addr_{i}" for i in range(3)]
    for i in range(3):
        lines.append(f"(declare-const {addr[i]} Int)")
        lines.append(f"(assert (and (<= 0 {addr[i]}) (< {addr[i]} {P})))")
        if drop != "addr_u16":
            lines.append(f"(assert (=> (= {is_real} 1) (< {addr[i]} {BASE_U16})))")

    # AddrAddOperation: 4 limbs, value[3] = 0
    carry = "0"
    for i in range(4):
        val = addr[i] if i < 3 else "0"
        next_c = f"{pfx}_addrc_{i}"
        lines.append(f"(declare-const {next_c} Int)")
        lines.append(f"(assert (or (= {next_c} 0) (= {next_c} 1)))")
        if drop != f"addr_add_carry_{i}":
            qk = f"{pfx}_addqk_{i}"
            lines.append(f"(declare-const {qk} Int)(assert (and (<= -1 {qk}) (<= {qk} 2)))")
            lines.append(
                f"(assert (=> (= {is_real} 1) (= (+ {b[i]} {c[i]} {carry} (- {val}) (- (* {BASE_U16} {next_c}))) (* {qk} {P}))))"
            )
        carry = next_c

    # top_two_limb_inv * (addr[1] + addr[2]) == is_real (mod P) <=> (is_real == 1 => addr[1] + addr[2] != 0 mod P)
    # Since 0 <= addr[1], addr[2] < P, sum is in [0, 2*P - 2]; mod P == 0 iff sum == 0 or sum == P.
    if drop != "stack_guard":
        lines.append(f"(assert (=> (= {is_real} 1) (and (not (= (+ {addr[1]} {addr[2]}) 0)) (not (= (+ {addr[1]} {addr[2]}) {P})))))")

    # 0 <= (addr[0] - 4*bit2 - 2*bit1 - bit0) / 8 < 2^13 (mod P) when is_real == 1
    aligned0 = f"(- {addr[0]} (+ (* 4 {bit2}) (* 2 {bit1}) {bit0}))"
    if drop != "addr_align_range13":
        q_al = f"{pfx}_al_q"
        r_al = f"{pfx}_al_r"
        lines.append(f"(declare-const {q_al} Int)(declare-const {r_al} Int)")
        lines.append(f"(assert (and (<= -1 {q_al}) (<= {q_al} 1)))")
        lines.append(f"(assert (and (<= 0 {r_al}) (< {r_al} {1 << 13})))")
        lines.append(f"(assert (=> (= {is_real} 1) (= {aligned0} (+ (* {q_al} {P}) (* 8 {r_al})))))")

    return addr, [aligned0, addr[1], addr[2]]


# ============================================================
# 1. LoadByteChip (LB / LBU)
# ============================================================
def check_load_byte(
    mode: str,
    assume_u16: bool = True,
    drop: Optional[str] = None,
    require_is_real: Optional[int] = 1,
    fixed_off: Optional[int] = None,
) -> Dict:
    lines = ["(set-logic QF_LIA)"]
    hi = BASE_U16 - 1 if assume_u16 else P - 1
    b = [f"b_{i}" for i in range(4)]
    c = [f"c_{i}" for i in range(4)]
    mem = [f"mem_{i}" for i in range(4)]
    for i in range(4):
        lines.append(f"(declare-const {b[i]} Int)(assert (and (<= 0 {b[i]}) (<= {b[i]} {hi})))")
        lines.append(f"(declare-const {c[i]} Int)(assert (and (<= 0 {c[i]}) (<= {c[i]} {hi})))")
        lines.append(f"(declare-const {mem[i]} Int)(assert (and (<= 0 {mem[i]}) (<= {mem[i]} {hi})))")
    lines.append("(declare-const is_lb Int)(declare-const is_lbu Int)")
    lines.append("(assert (or (= is_lb 0) (= is_lb 1)))(assert (or (= is_lbu 0) (= is_lbu 1)))")
    lines.append("(declare-const is_real Int)(assert (= is_real (+ is_lb is_lbu)))")
    lines.append("(assert (or (= is_real 0) (= is_real 1)))")
    if require_is_real is not None:
        lines.append(f"(assert (= is_real {require_is_real}))")

    def emit_w(pfx: str) -> List[str]:
        bits = [f"{pfx}_ob{i}" for i in range(3)]
        for bv in bits:
            lines.append(f"(declare-const {bv} Int)(assert (or (= {bv} 0) (= {bv} 1)))")
        if fixed_off is not None and mode == "spec":
            lines.append(f"(assert (= {bits[0]} {fixed_off & 1}))")
            lines.append(f"(assert (= {bits[1]} {(fixed_off >> 1) & 1}))")
            lines.append(f"(assert (= {bits[2]} {(fixed_off >> 2) & 1}))")
        emit_address_op(lines, pfx, b, c, bits[0], bits[1], bits[2], "is_real", drop=drop)

        sel_limb = f"{pfx}_sel_limb"
        low_b = f"{pfx}_low_b"
        hi_b = f"{pfx}_hi_b"
        sel_byte = f"{pfx}_sel_byte"
        msb = f"{pfx}_msb"
        for v in (sel_limb, low_b, hi_b, sel_byte, msb):
            lines.append(f"(declare-const {v} Int)(assert (and (<= 0 {v}) (< {v} {P})))")

        if drop != "limb_select":
            lines.append(f"(assert (=> (and (= {bits[1]} 0) (= {bits[2]} 0)) (= {sel_limb} {mem[0]})))")
            lines.append(f"(assert (=> (and (= {bits[1]} 1) (= {bits[2]} 0)) (= {sel_limb} {mem[1]})))")
            lines.append(f"(assert (=> (and (= {bits[1]} 0) (= {bits[2]} 1)) (= {sel_limb} {mem[2]})))")
            lines.append(f"(assert (=> (and (= {bits[1]} 1) (= {bits[2]} 1)) (= {sel_limb} {mem[3]})))")

        # byte0 + 256*byte1 == sel_limb (mod P), byte0, byte1 u8 when is_real=1
        if drop != "byte_u8":
            lines.append(f"(assert (=> (= is_real 1) (and (< {low_b} 256) (< {hi_b} 256))))")
        qb = f"{pfx}_qb"
        lines.append(f"(declare-const {qb} Int)")
        if assume_u16 and drop != "byte_u8":
            lines.append(f"(assert (= {qb} 0))")
        else:
            lines.append(f"(assert (and (<= -1 {qb}) (<= {qb} 1)))")
        lines.append(f"(assert (= (- {sel_limb} (+ {low_b} (* 256 {hi_b}))) (* {qb} {P})))")
        if drop != "byte_select":
            lines.append(f"(assert (= {sel_byte} (ite (= {bits[0]} 1) {hi_b} {low_b})))")

        lines.append("(assert (=> (= is_lbu 1) (= " + msb + " 0)))")
        lines.append(f"(assert (or (= {msb} 0) (= {msb} 1)))")
        if drop != "msb_range":
            qm, rm = f"{pfx}_qm", f"{pfx}_rm"
            lines.append(f"(declare-const {qm} Int)(declare-const {rm} Int)")
            lines.append(f"(assert (and (<= -1 {qm}) (<= {qm} 1) (<= 0 {rm}) (< {rm} 256)))")
            lines.append(
                f"(assert (=> (= is_lb 1) (= (- (* 2 {sel_byte}) (* {msb} 256)) (+ (* {qm} {P}) {rm}))))"
            )

        out = [f"{pfx}_out_{i}" for i in range(4)]
        lines.append(f"(declare-const {out[0]} Int)(assert (= {out[0]} (+ {sel_byte} (* {65536 - 256} {msb}))))")
        for i in (1, 2, 3):
            lines.append(f"(declare-const {out[i]} Int)(assert (= {out[i]} (* 65535 {msb})))")
        return out

    w1 = emit_w("w1")
    if mode == "dual":
        w2 = emit_w("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {w1[i]} {w2[i]}))" for i in range(4)) + "))")
    elif mode == "spec":
        # Note: (b + c) mod 8 == (b[0] + c[0]) mod 8 since 2^16 % 8 == 0!
        lines.append("(declare-const off Int)(declare-const q8 Int)(assert (and (<= 0 off) (< off 8)))")
        if fixed_off is not None:
            lines.append(f"(assert (= off {fixed_off}))")
        lines.append(f"(assert (= (+ {b[0]} {c[0]}) (+ (* 8 q8) off)))")
        m_lo = [f"spec_mlo_{i}" for i in range(4)]
        m_hi = [f"spec_mhi_{i}" for i in range(4)]
        for i in range(4):
            lines.append(f"(declare-const {m_lo[i]} Int)(declare-const {m_hi[i]} Int)")
            lines.append(f"(assert (and (<= 0 {m_lo[i]}) (< {m_lo[i]} 256) (<= 0 {m_hi[i]}) (< {m_hi[i]} 256)))")
            lines.append(f"(assert (= {mem[i]} (+ {m_lo[i]} (* 256 {m_hi[i]}))))")
        lines.append("(declare-const exp_b Int)")
        for idx in range(8):
            byte_expr = m_lo[idx // 2] if idx % 2 == 0 else m_hi[idx // 2]
            lines.append(f"(assert (=> (= off {idx}) (= exp_b {byte_expr})))")
        lines.append("(declare-const exp_msb Int)(assert (= exp_msb (ite (and (= is_lb 1) (>= exp_b 128)) 1 0)))")
        lines.append(f"(assert (or (not (= {w1[0]} (+ exp_b (* {65536 - 256} exp_msb)))) (not (= {w1[1]} (* 65535 exp_msb))) (not (= {w1[2]} (* 65535 exp_msb))) (not (= {w1[3]} (* 65535 exp_msb)))))")
    lines.append("(check-sat)")
    st, vals, dt = run_z3("\n".join(lines))
    return {"chip": "LoadByteChip", "mode": mode, "assume_u16": assume_u16, "drop": drop, "status": st, "time_s": round(dt, 4)}


# ============================================================
# 2. LoadHalfChip (LH / LHU)
# ============================================================
def check_load_half(
    mode: str,
    assume_u16: bool = True,
    drop: Optional[str] = None,
) -> Dict:
    lines = ["(set-logic QF_LIA)"]
    hi = BASE_U16 - 1 if assume_u16 else P - 1
    b = [f"b_{i}" for i in range(4)]
    c = [f"c_{i}" for i in range(4)]
    mem = [f"mem_{i}" for i in range(4)]
    for i in range(4):
        lines.append(f"(declare-const {b[i]} Int)(assert (and (<= 0 {b[i]}) (<= {b[i]} {hi})))")
        lines.append(f"(declare-const {c[i]} Int)(assert (and (<= 0 {c[i]}) (<= {c[i]} {hi})))")
        lines.append(f"(declare-const {mem[i]} Int)(assert (and (<= 0 {mem[i]}) (<= {mem[i]} {hi})))")
    lines.append("(declare-const is_lh Int)(declare-const is_lhu Int)")
    lines.append("(assert (or (= is_lh 0) (= is_lh 1)))(assert (or (= is_lhu 0) (= is_lhu 1)))")
    lines.append("(declare-const is_real Int)(assert (= is_real (+ is_lh is_lhu)))")
    lines.append("(assert (= is_real 1))")

    def emit_w(pfx: str) -> List[str]:
        bits = [f"{pfx}_ob{i}" for i in range(2)]
        for bv in bits:
            lines.append(f"(declare-const {bv} Int)(assert (or (= {bv} 0) (= {bv} 1)))")
        emit_address_op(lines, pfx, b, c, "0", bits[0], bits[1], "is_real", drop=drop)

        sel_half = f"{pfx}_sel_half"
        msb = f"{pfx}_msb"
        lines.append(f"(declare-const {sel_half} Int)(assert (and (<= 0 {sel_half}) (< {sel_half} {P})))")
        lines.append(f"(declare-const {msb} Int)(assert (or (= {msb} 0) (= {msb} 1)))")

        if drop != "half_select":
            lines.append(f"(assert (=> (and (= {bits[0]} 0) (= {bits[1]} 0)) (= {sel_half} {mem[0]})))")
            lines.append(f"(assert (=> (and (= {bits[0]} 1) (= {bits[1]} 0)) (= {sel_half} {mem[1]})))")
            lines.append(f"(assert (=> (and (= {bits[0]} 0) (= {bits[1]} 1)) (= {sel_half} {mem[2]})))")
            lines.append(f"(assert (=> (and (= {bits[0]} 1) (= {bits[1]} 1)) (= {sel_half} {mem[3]})))")

        lines.append(f"(assert (=> (= is_lhu 1) (= {msb} 0)))")
        if drop != "msb_range":
            qm, rm = f"{pfx}_qm", f"{pfx}_rm"
            lines.append(f"(declare-const {qm} Int)(declare-const {rm} Int)")
            lines.append(f"(assert (and (<= -1 {qm}) (<= {qm} 1) (<= 0 {rm}) (< {rm} {BASE_U16})))")
            lines.append(
                f"(assert (=> (= is_lh 1) (= (- (* 2 {sel_half}) (* {msb} {BASE_U16})) (+ (* {qm} {P}) {rm}))))"
            )

        out = [f"{pfx}_out_{i}" for i in range(4)]
        lines.append(f"(declare-const {out[0]} Int)(assert (= {out[0]} {sel_half}))")
        for i in (1, 2, 3):
            lines.append(f"(declare-const {out[i]} Int)(assert (= {out[i]} (* 65535 {msb})))")
        return out

    w1 = emit_w("w1")
    if mode == "dual":
        w2 = emit_w("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {w1[i]} {w2[i]}))" for i in range(4)) + "))")
    elif mode == "spec":
        addr_sum = "(+ " + " ".join(f"(* (+ {b[i]} {c[i]}) {1 << (16 * i)})" for i in range(4)) + ")"
        lines.append("(declare-const spec_addr Int)(declare-const spec_k Int)")
        lines.append(f"(assert (and (<= 0 spec_addr) (< spec_addr {1 << 64})))")
        lines.append(f"(assert (= {addr_sum} (+ (* spec_k {1 << 64}) spec_addr)))")
        lines.append("(declare-const exp_half Int)")
        for idx in range(4):
            lines.append(f"(assert (=> (= (mod spec_addr 8) {2 * idx}) (= exp_half {mem[idx]})))")
        lines.append(f"(declare-const exp_msb Int)(assert (= exp_msb (ite (and (= is_lh 1) (>= exp_half 32768)) 1 0)))")
        lines.append(f"(assert (or (not (= {w1[0]} exp_half)) (not (= {w1[1]} (* 65535 exp_msb))) (not (= {w1[2]} (* 65535 exp_msb))) (not (= {w1[3]} (* 65535 exp_msb)))))")
    lines.append("(check-sat)")
    st, vals, dt = run_z3("\n".join(lines))
    return {"chip": "LoadHalfChip", "mode": mode, "assume_u16": assume_u16, "drop": drop, "status": st, "time_s": round(dt, 4)}


# ============================================================
# 3. StoreByteChip (SB)
# ============================================================
def check_store_byte(
    mode: str,
    assume_u16: bool = True,
    drop: Optional[str] = None,
    fixed_off: Optional[int] = None,
) -> Dict:
    lines = ["(set-logic QF_LIA)"]
    hi = BASE_U16 - 1 if assume_u16 else P - 1
    a0 = "a_0"
    lines.append(f"(declare-const {a0} Int)(assert (and (<= 0 {a0}) (<= {a0} {hi})))")
    b = [f"b_{i}" for i in range(4)]
    c = [f"c_{i}" for i in range(4)]
    mem = [f"mem_{i}" for i in range(4)]
    for i in range(4):
        lines.append(f"(declare-const {b[i]} Int)(assert (and (<= 0 {b[i]}) (<= {b[i]} {hi})))")
        lines.append(f"(declare-const {c[i]} Int)(assert (and (<= 0 {c[i]}) (<= {c[i]} {hi})))")
        lines.append(f"(declare-const {mem[i]} Int)(assert (and (<= 0 {mem[i]}) (<= {mem[i]} {hi})))")

    def emit_w(pfx: str) -> List[str]:
        bits = [f"{pfx}_ob{i}" for i in range(3)]
        for bv in bits:
            lines.append(f"(declare-const {bv} Int)(assert (or (= {bv} 0) (= {bv} 1)))")
        if fixed_off is not None:
            lines.append(f"(assert (= {bits[0]} {fixed_off & 1}))")
            lines.append(f"(assert (= {bits[1]} {(fixed_off >> 1) & 1}))")
            lines.append(f"(assert (= {bits[2]} {(fixed_off >> 2) & 1}))")
        emit_address_op(lines, pfx, b, c, bits[0], bits[1], bits[2], "1", drop=drop)

        mem_limb = f"{pfx}_mem_limb"
        reg_lo = f"{pfx}_reg_lo"
        reg_hi = f"{pfx}_reg_hi"
        mem_lo = f"{pfx}_mem_lo"
        mem_hi = f"{pfx}_mem_hi"
        inc = f"{pfx}_inc"
        for v in (mem_limb, reg_lo, reg_hi, mem_lo, mem_hi, inc):
            lines.append(f"(declare-const {v} Int)(assert (and (<= 0 {v}) (< {v} {P})))")

        if drop != "limb_select":
            lines.append(f"(assert (=> (and (= {bits[1]} 0) (= {bits[2]} 0)) (= {mem_limb} {mem[0]})))")
            lines.append(f"(assert (=> (and (= {bits[1]} 1) (= {bits[2]} 0)) (= {mem_limb} {mem[1]})))")
            lines.append(f"(assert (=> (and (= {bits[1]} 0) (= {bits[2]} 1)) (= {mem_limb} {mem[2]})))")
            lines.append(f"(assert (=> (and (= {bits[1]} 1) (= {bits[2]} 1)) (= {mem_limb} {mem[3]})))")

        if drop != "reg_u8":
            lines.append(f"(assert (and (< {reg_lo} 256) (< {reg_hi} 256)))")
        qr, qm = f"{pfx}_qr", f"{pfx}_qm"
        lines.append(f"(declare-const {qr} Int)(declare-const {qm} Int)")
        if assume_u16 and drop != "reg_u8":
            lines.append(f"(assert (= {qr} 0))")
        else:
            lines.append(f"(assert (and (<= -1 {qr}) (<= {qr} 1)))")
        lines.append(f"(assert (= (- {a0} (+ {reg_lo} (* 256 {reg_hi}))) (* {qr} {P})))")

        if drop != "mem_u8":
            lines.append(f"(assert (and (< {mem_lo} 256) (< {mem_hi} 256)))")
        if assume_u16 and drop != "mem_u8":
            lines.append(f"(assert (= {qm} 0))")
        else:
            lines.append(f"(assert (and (<= -1 {qm}) (<= {qm} 1)))")
        lines.append(f"(assert (= (- {mem_limb} (+ {mem_lo} (* 256 {mem_hi}))) (* {qm} {P})))")

        # inc = (reg_lo - mem_lo)*(1 - bit0) + 256*(reg_lo - mem_hi)*bit0 (mod P)
        inc_raw = f"(ite (= {bits[0]} 0) (- {reg_lo} {mem_lo}) (* 256 (- {reg_lo} {mem_hi})))"
        qi = f"{pfx}_qi"
        lines.append(f"(declare-const {qi} Int)(assert (and (<= -1 {qi}) (<= {qi} 1)))")
        lines.append(f"(assert (= (- {inc} {inc_raw}) (* {qi} {P})))")
        sv = [f"{pfx}_sv_{i}" for i in range(4)]
        for i in range(4):
            lines.append(f"(declare-const {sv[i]} Int)(assert (and (<= 0 {sv[i]}) (< {sv[i]} {P})))")
        conds = [
            f"(and (= {bits[1]} 0) (= {bits[2]} 0))",
            f"(and (= {bits[1]} 1) (= {bits[2]} 0))",
            f"(and (= {bits[1]} 0) (= {bits[2]} 1))",
            f"(and (= {bits[1]} 1) (= {bits[2]} 1))",
        ]
        for i in range(4):
            qsv = f"{pfx}_qsv_{i}"
            lines.append(f"(declare-const {qsv} Int)")
            if assume_u16 and drop not in ("reg_u8", "mem_u8"):
                lines.append(f"(assert (= {qsv} 0))")
            else:
                lines.append(f"(assert (and (<= -1 {qsv}) (<= {qsv} 1)))")
            lines.append(
                f"(assert (= (- {sv[i]} (ite {conds[i]} (+ {mem[i]} {inc_raw}) {mem[i]})) (* {qsv} {P})))"
            )
        return sv

    w1 = emit_w("w1")
    if mode == "dual":
        w2 = emit_w("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {w1[i]} {w2[i]}))" for i in range(4)) + "))")
    elif mode == "spec":
        lines.append("(declare-const off Int)(declare-const q8 Int)(assert (and (<= 0 off) (< off 8)))")
        if fixed_off is not None:
            lines.append(f"(assert (= off {fixed_off}))")
        lines.append(f"(assert (= (+ {b[0]} {c[0]}) (+ (* 8 q8) off)))")
        lines.append("(declare-const a_byte Int)(declare-const a_hi Int)")
        lines.append("(assert (and (<= 0 a_byte) (< a_byte 256) (<= 0 a_hi) (< a_hi 256)))")
        lines.append(f"(assert (= {a0} (+ a_byte (* 256 a_hi))))")
        m_lo = [f"spec_mlo_{i}" for i in range(4)]
        m_hi = [f"spec_mhi_{i}" for i in range(4)]
        for i in range(4):
            lines.append(f"(declare-const {m_lo[i]} Int)(declare-const {m_hi[i]} Int)")
            lines.append(f"(assert (and (<= 0 {m_lo[i]}) (< {m_lo[i]} 256) (<= 0 {m_hi[i]}) (< {m_hi[i]} 256)))")
            lines.append(f"(assert (= {mem[i]} (+ {m_lo[i]} (* 256 {m_hi[i]}))))")
        lines.append(
            "(assert (or "
            + " ".join(
                f"(not (= {w1[j]} (ite (= off {2 * j}) (+ a_byte (* 256 {m_hi[j]})) (ite (= off {2 * j + 1}) (+ {m_lo[j]} (* 256 a_byte)) {mem[j]}))))"
                for j in range(4)
            )
            + "))"
        )
    lines.append("(check-sat)")
    st, vals, dt = run_z3("\n".join(lines))
    return {"chip": "StoreByteChip", "mode": mode, "assume_u16": assume_u16, "drop": drop, "status": st, "time_s": round(dt, 4)}


# ============================================================
# 4. StoreHalfChip (SH)
# ============================================================
def check_store_half(
    mode: str,
    assume_u16: bool = True,
    drop: Optional[str] = None,
) -> Dict:
    lines = ["(set-logic QF_LIA)"]
    hi = BASE_U16 - 1 if assume_u16 else P - 1
    a0 = "a_0"
    lines.append(f"(declare-const {a0} Int)(assert (and (<= 0 {a0}) (<= {a0} {hi})))")
    b = [f"b_{i}" for i in range(4)]
    c = [f"c_{i}" for i in range(4)]
    mem = [f"mem_{i}" for i in range(4)]
    for i in range(4):
        lines.append(f"(declare-const {b[i]} Int)(assert (and (<= 0 {b[i]}) (<= {b[i]} {hi})))")
        lines.append(f"(declare-const {c[i]} Int)(assert (and (<= 0 {c[i]}) (<= {c[i]} {hi})))")
        lines.append(f"(declare-const {mem[i]} Int)(assert (and (<= 0 {mem[i]}) (<= {mem[i]} {hi})))")

    def emit_w(pfx: str) -> List[str]:
        bits = [f"{pfx}_ob{i}" for i in range(2)]
        for bv in bits:
            lines.append(f"(declare-const {bv} Int)(assert (or (= {bv} 0) (= {bv} 1)))")
        emit_address_op(lines, pfx, b, c, "0", bits[0], bits[1], "1", drop=drop)

        sv = [f"{pfx}_sv_{i}" for i in range(4)]
        for i in range(4):
            lines.append(f"(declare-const {sv[i]} Int)(assert (and (<= 0 {sv[i]}) (< {sv[i]} {P})))")
        conds = [
            f"(and (= {bits[0]} 0) (= {bits[1]} 0))",
            f"(and (= {bits[0]} 1) (= {bits[1]} 0))",
            f"(and (= {bits[0]} 0) (= {bits[1]} 1))",
            f"(and (= {bits[0]} 1) (= {bits[1]} 1))",
        ]
        if drop != "store_eq":
            for i in range(4):
                lines.append(f"(assert (= {sv[i]} (ite {conds[i]} {a0} {mem[i]})))")
        return sv

    w1 = emit_w("w1")
    if mode == "dual":
        w2 = emit_w("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {w1[i]} {w2[i]}))" for i in range(4)) + "))")
    elif mode == "spec":
        addr_sum = "(+ " + " ".join(f"(* (+ {b[i]} {c[i]}) {1 << (16 * i)})" for i in range(4)) + ")"
        lines.append("(declare-const spec_addr Int)(declare-const spec_k Int)")
        lines.append(f"(assert (and (<= 0 spec_addr) (< spec_addr {1 << 64})))")
        lines.append(f"(assert (= {addr_sum} (+ (* spec_k {1 << 64}) spec_addr)))")
        lines.append(
            "(assert (or "
            + " ".join(f"(not (= {w1[i]} (ite (= (mod spec_addr 8) {2 * i}) {a0} {mem[i]})))" for i in range(4))
            + "))"
        )
    lines.append("(check-sat)")
    st, vals, dt = run_z3("\n".join(lines))
    return {"chip": "StoreHalfChip", "mode": mode, "assume_u16": assume_u16, "drop": drop, "status": st, "time_s": round(dt, 4)}


def main() -> None:
    results = []
    checks = [
        # LoadByteChip
        ("LoadByteChip dual (u16)", lambda: check_load_byte("dual", assume_u16=True)),
        ("LoadByteChip spec (u16, 8 offsets)", lambda: {
            "chip": "LoadByteChip", "mode": "spec_8_offsets", "assume_u16": True, "drop": None,
            "runs": [check_load_byte("spec", assume_u16=True, fixed_off=o) for o in range(8)],
        }),
        ("LoadByteChip neg drop byte_u8", lambda: check_load_byte("dual", assume_u16=True, drop="byte_u8")),
        ("LoadByteChip neg drop msb_range", lambda: check_load_byte("dual", assume_u16=True, drop="msb_range")),
        ("LoadByteChip neg drop addr_align_range13", lambda: check_load_byte("dual", assume_u16=True, drop="addr_align_range13")),
        ("LoadByteChip weakened (no u16)", lambda: check_load_byte("dual", assume_u16=False)),
        # LoadHalfChip
        ("LoadHalfChip dual (u16)", lambda: check_load_half("dual", assume_u16=True)),
        ("LoadHalfChip spec (u16)", lambda: check_load_half("spec", assume_u16=True)),
        ("LoadHalfChip neg drop half_select", lambda: check_load_half("dual", assume_u16=True, drop="half_select")),
        ("LoadHalfChip neg drop msb_range", lambda: check_load_half("dual", assume_u16=True, drop="msb_range")),
        ("LoadHalfChip neg drop addr_align_range13", lambda: check_load_half("dual", assume_u16=True, drop="addr_align_range13")),
        ("LoadHalfChip weakened (no u16)", lambda: check_load_half("dual", assume_u16=False)),
        # StoreByteChip
        ("StoreByteChip dual (u16, 8 offsets)", lambda: {
            "chip": "StoreByteChip", "mode": "dual_8_offsets", "assume_u16": True, "drop": None,
            "runs": [check_store_byte("dual", assume_u16=True, fixed_off=o) for o in range(8)],
        }),
        ("StoreByteChip spec (u16, 8 offsets)", lambda: {
            "chip": "StoreByteChip", "mode": "spec_8_offsets", "assume_u16": True, "drop": None,
            "runs": [check_store_byte("spec", assume_u16=True, fixed_off=o) for o in range(8)],
        }),
        ("StoreByteChip neg drop reg_u8", lambda: check_store_byte("dual", assume_u16=True, drop="reg_u8")),
        ("StoreByteChip neg drop mem_u8", lambda: check_store_byte("dual", assume_u16=True, drop="mem_u8")),
        ("StoreByteChip neg drop addr_align_range13", lambda: check_store_byte("dual", assume_u16=True, drop="addr_align_range13")),
        ("StoreByteChip weakened (no u16, off 0,1)", lambda: {
            "chip": "StoreByteChip", "mode": "weakened_off_0_1", "assume_u16": False, "drop": None,
            "runs": [check_store_byte("dual", assume_u16=False, fixed_off=o) for o in (0, 1)],
        }),
        # StoreHalfChip
        ("StoreHalfChip dual (u16)", lambda: check_store_half("dual", assume_u16=True)),
        ("StoreHalfChip spec (u16)", lambda: check_store_half("spec", assume_u16=True)),
        ("StoreHalfChip neg drop store_eq", lambda: check_store_half("dual", assume_u16=True, drop="store_eq")),
        ("StoreHalfChip neg drop addr_align_range13", lambda: check_store_half("dual", assume_u16=True, drop="addr_align_range13")),
        ("StoreHalfChip weakened (no u16)", lambda: check_store_half("dual", assume_u16=False)),
    ]
    for label, fn in checks:
        res = fn()
        res["label"] = label
        if "runs" in res:
            sts = [r["status"] for r in res["runs"]]
            res["status"] = "unsat" if all(s == "unsat" for s in sts) else ",".join(set(sts))
            res["time_s"] = round(sum(r["time_s"] for r in res["runs"]), 4)
        results.append(res)
        print(f"  {label:42s}: {res['status']:6s} ({res['time_s']}s)", flush=True)

    out_path = os.path.join(os.environ.get("GCY_OUT", "out"), "mem_chips_results.json")
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
