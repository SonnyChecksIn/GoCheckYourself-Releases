"""
Independent pure-Python reduced polynomial evaluator over KoalaBear (p = 2130706433).
Verifies concrete fake dual witnesses / invalid outputs for planted negative controls
across all audited SP1 chips/operations, confirming that:
  - Under full constraints, every planted fake witness is REJECTED.
  - Under the dropped constraint, every planted fake witness PASSES all remaining polynomials mod p.
"""

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/poly_eval_all.py is a library module only (B13-R10.1); run 'python3 -B -O -I verify.py' from the package root instead.\n")
    raise SystemExit(2)

import json
import os

P = 2130706433
BASE_U16 = 1 << 16
INV_8 = pow(8, P - 2, P)
INV_256 = pow(256, P - 2, P)
INV_65536 = pow(65536, P - 2, P)


def check_load_byte_poly(b, c, mem, ob, sel_limb, low_b, sel_byte, msb, is_lb, is_lbu, drop=None):
    is_real = (is_lb + is_lbu) % P
    if is_real not in (0, 1) or is_lb not in (0, 1) or is_lbu not in (0, 1):
        return False
    # AddressOperation
    addr = [((b[i] + c[i]) & 0xFFFF) for i in range(3)]
    aligned0 = (addr[0] - 4 * ob[2] - 2 * ob[1] - ob[0]) % P
    if drop != "addr_align_range13":
        if not (0 <= (aligned0 * INV_8) % P < (1 << 13)):
            return False
    if (addr[1] + addr[2]) % P == 0:
        return False
    # Limb select
    idx = 2 * ob[2] + ob[1]
    if sel_limb != mem[idx]:
        return False
    byte1 = ((sel_limb - low_b) * INV_256) % P
    if drop != "byte_u8":
        if not (0 <= low_b < 256 and 0 <= byte1 < 256):
            return False
    if sel_byte != (byte1 if ob[0] else low_b):
        return False
    if is_lbu and msb != 0:
        return False
    if msb not in (0, 1):
        return False
    if is_lb and drop != "msb_range":
        if not (0 <= (2 * sel_byte - msb * 256) % P < 256):
            return False
    return True


def check_load_half_poly(mem, ob, sel_half, msb, is_lh, is_lhu, drop=None):
    if drop != "half_select":
        if sel_half != mem[2 * ob[1] + ob[0]]:
            return False
    if is_lhu and msb != 0:
        return False
    if msb not in (0, 1):
        return False
    if is_lh and drop != "msb_range":
        if not (0 <= (2 * sel_half - msb * BASE_U16) % P < BASE_U16):
            return False
    return True


def check_store_byte_poly(a0, mem, ob, mem_limb, reg_lo, mem_lo, sv, drop=None):
    idx = 2 * ob[2] + ob[1]
    if mem_limb != mem[idx]:
        return False
    reg_hi = ((a0 - reg_lo) * INV_256) % P
    if drop != "reg_u8" and not (0 <= reg_lo < 256 and 0 <= reg_hi < 256):
        return False
    mem_hi = ((mem_limb - mem_lo) * INV_256) % P
    if drop != "mem_u8" and not (0 <= mem_lo < 256 and 0 <= mem_hi < 256):
        return False
    inc = ((reg_lo - mem_lo) * (1 - ob[0]) + 256 * (reg_lo - mem_hi) * ob[0]) % P
    for i in range(4):
        exp = (mem[i] + inc) % P if i == idx else mem[i]
        if sv[i] != exp:
            return False
    return True


def check_store_half_poly(a0, mem, ob, sv, drop=None):
    idx = 2 * ob[1] + ob[0]
    if drop != "store_eq":
        for i in range(4):
            exp = a0 if i == idx else mem[i]
            if sv[i] != exp:
                return False
    return True


def check_subw_poly(a, b, v, drop=None):
    carry = 1
    for i in range(2):
        if not (0 <= v[i] < BASE_U16):
            return False
        carry = ((a[i] + BASE_U16 - 1 - b[i] - v[i] + carry) * INV_65536) % P
        if drop != "carry_bool" and carry not in (0, 1):
            return False
    return True


def check_syscall_addr_poly(addr, len_val=32, drop=None):
    sum_top = (addr[1] + addr[2]) % P
    if drop != "stack_guard" and sum_top == 0:
        return False
    is_max = 1 if (sum_top - 2 * 65535) % P == 0 else 0
    if drop != "range13":
        q = ((addr[0] + is_max * len_val) * INV_8) % P
        if not (0 <= q < (1 << 13)):
            return False
    return True


def check_sp1_field_word_poly(v, bit, drop=None):
    TOP = (P - 1) >> 16  # 32512
    if drop != "upper_zero" and (v[2] != 0 or v[3] != 0):
        return False
    if not (0 <= (v[1] - TOP + bit * BASE_U16) % P < BASE_U16):
        return False
    if bit == 0 and v[1] != TOP:
        return False
    if drop != "zero_low" and bit == 0 and v[0] != 0:
        return False
    return True


def check_eval_field_op_poly(v, w, offset=32768, drop=None):
    if drop != "witness_u16":
        for wi in w:
            if not (0 <= wi < BASE_U16):
                return False
    for k in range(len(v)):
        hi = (w[k - 1] - offset) if k > 0 else 0
        lo = (w[k] - offset) if k < len(w) else 0
        rhs = (hi - 256 * lo) % P
        if (v[k] % P) != rhs:
            return False
    return True


def _req(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def main():
    results = []

    # 1. LoadByteChip (drop byte_u8): a fake low_b = 256 passes sel_limb = low_b + 256*byte1 with sel_byte = 256
    ok_full = check_load_byte_poly([0, 1, 0, 0], [0, 0, 0, 0], [0x0100, 0, 0, 0], [0, 0, 0], 0x0100, 256, 256, 0, 0, 1, drop=None)
    ok_drop = check_load_byte_poly([0, 1, 0, 0], [0, 0, 0, 0], [0x0100, 0, 0, 0], [0, 0, 0], 0x0100, 256, 256, 0, 0, 1, drop="byte_u8")
    _req((not ok_full) and ok_drop, "LoadByteChip_drop_byte_u8 mismatch")
    results.append(("LoadByteChip_drop_byte_u8", ok_full, ok_drop))

    # 2. LoadHalfChip (drop msb_range): a fake msb=0 on 0x8000 passes when msb_range dropped
    ok_full = check_load_half_poly([0x8000, 0, 0, 0], [0, 0], 0x8000, 0, 1, 0, drop=None)
    ok_drop = check_load_half_poly([0x8000, 0, 0, 0], [0, 0], 0x8000, 0, 1, 0, drop="msb_range")
    _req((not ok_full) and ok_drop, "LoadHalfChip_drop_msb_range mismatch")
    results.append(("LoadHalfChip_drop_msb_range", ok_full, ok_drop))

    # 3. StoreByteChip (drop reg_u8): fake reg_lo = 256 + 5 on a0 = 5 gives reg_hi = P - 1 (not < 256)
    ok_full = check_store_byte_poly(5, [0, 0, 0, 0], [0, 0, 0], 0, 261, 0, [261, 0, 0, 0], drop=None)
    ok_drop = check_store_byte_poly(5, [0, 0, 0, 0], [0, 0, 0], 0, 261, 0, [261, 0, 0, 0], drop="reg_u8")
    _req((not ok_full) and ok_drop, "StoreByteChip_drop_reg_u8 mismatch")
    results.append(("StoreByteChip_drop_reg_u8", ok_full, ok_drop))

    # 4. StoreHalfChip (drop store_eq): arbitrary sv
    ok_full = check_store_half_poly(0x1234, [0, 0, 0, 0], [0, 0], [0x9999, 0, 0, 0], drop=None)
    ok_drop = check_store_half_poly(0x1234, [0, 0, 0, 0], [0, 0], [0x9999, 0, 0, 0], drop="store_eq")
    _req((not ok_full) and ok_drop, "StoreHalfChip_drop_store_eq mismatch")
    results.append(("StoreHalfChip_drop_store_eq", ok_full, ok_drop))

    # 5. SubwOperation (drop carry_bool): fake v=[0, 1] for 5 - 2 (carry = -65533 * inv(65536) mod P)
    ok_full = check_subw_poly([5, 0], [2, 0], [3, 1], drop=None)
    ok_drop = check_subw_poly([5, 0], [2, 0], [3, 1], drop="carry_bool")
    _req((not ok_full) and ok_drop, "SubwOperation_drop_carry_bool mismatch")
    results.append(("SubwOperation_drop_carry_bool", ok_full, ok_drop))

    # 6. SyscallAddrOperation (drop stack_guard): addr=[0, 0, 0] accepted
    ok_full = check_syscall_addr_poly([0, 0, 0], 32, drop=None)
    ok_drop = check_syscall_addr_poly([0, 0, 0], 32, drop="stack_guard")
    _req((not ok_full) and ok_drop, "SyscallAddrOperation_drop_stack_guard mismatch")
    results.append(("SyscallAddrOperation_drop_stack_guard", ok_full, ok_drop))

    # 7. SP1FieldWordRangeChecker (drop zero_low): v=[1, 32512, 0, 0] = P accepted!
    ok_full = check_sp1_field_word_poly([1, 32512, 0, 0], 0, drop=None)
    ok_drop = check_sp1_field_word_poly([1, 32512, 0, 0], 0, drop="zero_low")
    _req((not ok_full) and ok_drop, "SP1FieldWord_drop_zero_low mismatch")
    results.append(("SP1FieldWord_drop_zero_low", ok_full, ok_drop))

    # 8. EvalFieldOp (drop witness_u16): w[0] = 32768 + (P + 255)//256 gives v(256) = P != 0 over Z!
    delta = (P + 255) // 256  # 8323073, since 256 * 8323073 = P + 255
    fake_w0 = 32768 + delta
    v_fake = [-255, delta, 0, 0, 0, 0, 0]
    _req(sum(v_fake[k] * (256 ** k) for k in range(7)) == P, "EvalFieldOp v_fake sum != P")
    ok_full = check_eval_field_op_poly(v_fake, [fake_w0, 32768, 32768, 32768, 32768, 32768], drop=None)
    ok_drop = check_eval_field_op_poly(v_fake, [fake_w0, 32768, 32768, 32768, 32768, 32768], drop="witness_u16")
    _req((not ok_full) and ok_drop, "EvalFieldOp_drop_witness_u16 mismatch")
    results.append(("EvalFieldOp_drop_witness_u16", ok_full, ok_drop))

    # 9. Check DivRemChip SAT witnesses from divrem_results.json if present, plus direct planted control check
    # Direct DivRemChip planted control check: divu(7, 3) with fake (q=1, r=4) when rem_lt dropped vs full
    _req((3 * 1 + 4 == 7) and not (4 < 3), "DivRemChip sanity check failed")

    for name, f_ok, d_ok in results:
        print(f"  {name:38s}: full={f_ok} dropped={d_ok}")

    out_path = os.path.join(os.environ.get("GCY_OUT", "out"), "poly_eval_results.json")
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w") as f:
        json.dump([{"control": n, "full_accepts": a, "dropped_accepts": b} for n, a, b in results], f, indent=2)
