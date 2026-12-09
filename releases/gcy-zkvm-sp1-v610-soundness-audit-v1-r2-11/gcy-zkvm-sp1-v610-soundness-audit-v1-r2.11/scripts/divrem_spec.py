"""
Verbatim specification and independent reduced polynomial evaluator for SP1 DivRemChip.

Source files (SP1 v6.10.0, commit 92ce7cfae507be0ce6e54a84fc2f7e2b64c1021e):
- crates/core/machine/src/alu/divrem/mod.rs (DivRemChip::eval, lines 597-1313)
- crates/core/machine/src/operations/mul.rs (MulOperation::eval, lines 170-337)
- crates/core/machine/src/operations/u16_operation.rs (U16toU8OperationSafe, lines 40-67)
- crates/core/machine/src/operations/add.rs (AddOperation::eval, lines 45-70)
- crates/core/machine/src/operations/slt.rs (LtOperationUnsigned::eval_lt_unsigned, lines 200-269)
- crates/core/machine/src/operations/u16_compare.rs (U16CompareOperation::eval_compare_u16, lines 48-72)
- crates/core/machine/src/operations/msb.rs (U16MSBOperation::eval_msb, lines 51-74)
- crates/core/machine/src/operations/is_zero_word.rs (IsZeroWordOperation::eval_zero_word, lines 64-100)
- crates/core/machine/src/operations/is_zero.rs (IsZeroOperation::eval_is_zero, lines 59-83)
- crates/core/machine/src/operations/is_equal_word.rs (IsEqualWordOperation::eval_is_equal_word, lines 53-79)
"""

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/divrem_spec.py is a library module only (B13-R10.1); run 'python3 -B -O -I verify.py' from the package root instead.\n")
    raise SystemExit(2)

from dataclasses import dataclass
from typing import Dict, List, Tuple

KOALABEAR_P = 2130706433  # 2^31 - 2^24 + 1
BASE_U16 = 1 << 16
BASE_U8 = 1 << 8
INV_256 = pow(256, KOALABEAR_P - 2, KOALABEAR_P)
INV_65536 = pow(65536, KOALABEAR_P - 2, KOALABEAR_P)

OPCODES = ["div", "divu", "rem", "remu", "divw", "remw", "divuw", "remuw"]


def u64_to_u16_limbs(x: int) -> Tuple[int, int, int, int]:
    x &= 0xFFFFFFFFFFFFFFFF
    return (x & 0xFFFF, (x >> 16) & 0xFFFF, (x >> 32) & 0xFFFF, (x >> 48) & 0xFFFF)


def limbs_to_u64(limbs: Tuple[int, ...]) -> int:
    return sum((limbs[i] & 0xFFFF) << (16 * i) for i in range(4))


def s64(x: int) -> int:
    x &= 0xFFFFFFFFFFFFFFFF
    return x - (1 << 64) if x >= (1 << 63) else x


def s32(x: int) -> int:
    x &= 0xFFFFFFFF
    return x - (1 << 32) if x >= (1 << 31) else x


def riscv_divrem_spec(opcode: str, b_u64: int, c_u64: int) -> Tuple[int, int, int]:
    """Return (a_u64, quotient_u64, remainder_u64) per RISC-V RV64M + SP1."""
    b_u64 &= 0xFFFFFFFFFFFFFFFF
    c_u64 &= 0xFFFFFFFFFFFFFFFF
    if opcode in ("div", "rem"):
        bi, ci = s64(b_u64), s64(c_u64)
        if ci == 0:
            q, r = (1 << 64) - 1, b_u64
        elif bi == -(1 << 63) and ci == -1:
            q, r = b_u64, 0
        else:
            # Truncate toward zero
            sign_q = -1 if ((bi < 0) ^ (ci < 0)) else 1
            qi = sign_q * (abs(bi) // abs(ci))
            ri = bi - qi * ci
            q, r = qi & 0xFFFFFFFFFFFFFFFF, ri & 0xFFFFFFFFFFFFFFFF
        a = q if opcode == "div" else r
        return a, q, r
    elif opcode in ("divu", "remu"):
        if c_u64 == 0:
            q, r = (1 << 64) - 1, b_u64
        else:
            q, r = b_u64 // c_u64, b_u64 % c_u64
        a = q if opcode == "divu" else r
        return a, q, r
    elif opcode in ("divw", "remw"):
        bi, ci = s32(b_u64), s32(c_u64)
        if ci == 0:
            qi, ri = -1, bi
        elif bi == -(1 << 31) and ci == -1:
            qi, ri = -(1 << 31), 0
        else:
            sign_q = -1 if ((bi < 0) ^ (ci < 0)) else 1
            qi = sign_q * (abs(bi) // abs(ci))
            ri = bi - qi * ci
        q = qi & 0xFFFFFFFFFFFFFFFF
        r = ri & 0xFFFFFFFFFFFFFFFF
        a = q if opcode == "divw" else r
        return a, q, r
    elif opcode in ("divuw", "remuw"):
        bu, cu = b_u64 & 0xFFFFFFFF, c_u64 & 0xFFFFFFFF
        if cu == 0:
            q32, r32 = 0xFFFFFFFF, bu
        else:
            q32, r32 = bu // cu, bu % cu
        q = s32(q32) & 0xFFFFFFFFFFFFFFFF
        r = s32(r32) & 0xFFFFFFFFFFFFFFFF
        a = q if opcode == "divuw" else r
        return a, q, r
    raise ValueError(opcode)


def inv_mod(x: int, p: int = KOALABEAR_P) -> int:
    x %= p
    return 0 if x == 0 else pow(x, p - 2, p)


@dataclass
class MulTrace:
    b_low_bytes: Tuple[int, int, int, int]
    c_low_bytes: Tuple[int, int, int, int]
    b_msb: int
    c_msb: int
    product_msb: int
    b_sign_extend: int
    c_sign_extend: int
    carry: Tuple[int, ...]  # 16
    product: Tuple[int, ...]  # 16


def populate_mul(
    b_limbs: Tuple[int, int, int, int],
    c_limbs: Tuple[int, int, int, int],
    is_real: int,
    is_mul: int,
    is_mulh: int,
    is_mulhu: int,
) -> MulTrace:
    if is_real == 0:
        return MulTrace((0, 0, 0, 0), (0, 0, 0, 0), 0, 0, 0, 0, 0, (0,) * 16, (0,) * 16)
    b_low = tuple(x & 0xFF for x in b_limbs)
    c_low = tuple(x & 0xFF for x in c_limbs)
    b_bytes = []
    c_bytes = []
    for i in range(4):
        b_bytes.extend([b_limbs[i] & 0xFF, (b_limbs[i] >> 8) & 0xFF])
        c_bytes.extend([c_limbs[i] & 0xFF, (c_limbs[i] >> 8) & 0xFF])
    b_msb = (b_bytes[7] >> 7) & 1
    c_msb = (c_bytes[7] >> 7) & 1
    b_se = 1 if (is_mulh and b_msb == 1) else 0
    c_se = 1 if (is_mulh and c_msb == 1) else 0
    b_ext = b_bytes + [0xFF if b_se else 0] * 8
    c_ext = c_bytes + [0xFF if c_se else 0] * 8
    prod = [0] * 16
    for i in range(16):
        for j in range(16):
            if i + j < 16:
                prod[i + j] += b_ext[i] * c_ext[j]
    carry = [0] * 16
    for i in range(16):
        carry[i] = prod[i] >> 8
        prod[i] &= 0xFF
        if i + 1 < 16:
            prod[i + 1] += carry[i]
    return MulTrace(
        b_low_bytes=b_low,
        c_low_bytes=c_low,
        b_msb=b_msb,
        c_msb=c_msb,
        product_msb=0,
        b_sign_extend=b_se,
        c_sign_extend=c_se,
        carry=tuple(carry),
        product=tuple(prod),
    )


def eval_is_zero_word_poly(
    word: List[int],
    invs: List[int],
    limb_res: List[int],
    h1: int,
    h2: int,
    res: int,
    is_real: int,
    p: int = KOALABEAR_P,
) -> List[str]:
    errs = []
    if (is_real * (is_real - 1)) % p != 0:
        errs.append("is_zero_word_is_real_bool")
    if (res * (res - 1)) % p != 0:
        errs.append("is_zero_word_res_bool")
    for i in range(4):
        if is_real % p != 0:
            if (1 - invs[i] * word[i] - limb_res[i]) % p != 0:
                errs.append(f"is_zero_limb_{i}_eq")
            if (limb_res[i] * (limb_res[i] - 1)) % p != 0:
                errs.append(f"is_zero_limb_{i}_bool")
            if (limb_res[i] * word[i]) % p != 0:
                errs.append(f"is_zero_limb_{i}_zero")
    if (h1 - limb_res[0] * limb_res[1]) % p != 0:
        errs.append("is_zero_h1")
    if (h2 - limb_res[2] * limb_res[3]) % p != 0:
        errs.append("is_zero_h2")
    if (is_real * (res - h1 * h2)) % p != 0:
        errs.append("is_zero_word_res_eq")
    return errs


def eval_mul_poly(
    a_word: List[int],
    b_word: List[int],
    c_word: List[int],
    tr: MulTrace,
    is_real: int,
    is_mul: int,
    is_mulh: int,
    is_mulhu: int,
    p: int = KOALABEAR_P,
) -> List[str]:
    errs = []
    b_bytes = []
    c_bytes = []
    for i in range(4):
        blo = tr.b_low_bytes[i]
        bhi = ((b_word[i] - blo) * INV_256) % p
        clo = tr.c_low_bytes[i]
        chi = ((c_word[i] - clo) * INV_256) % p
        b_bytes.extend([blo, bhi])
        c_bytes.extend([clo, chi])
        if is_real % p != 0:
            if not (0 <= blo < 256 and 0 <= bhi < 256):
                errs.append(f"mul_b_u8_{i}")
            if not (0 <= clo < 256 and 0 <= chi < 256):
                errs.append(f"mul_c_u8_{i}")
    if is_real % p != 0:
        diff_b = (2 * b_bytes[7] - tr.b_msb * 256) % p
        diff_c = (2 * c_bytes[7] - tr.c_msb * 256) % p
        # ByteOpcode::MSB: b_msb is msb of byte
        if tr.b_msb not in (0, 1) or tr.b_msb != (b_bytes[7] >> 7):
            errs.append("mul_b_msb_lookup")
        if tr.c_msb not in (0, 1) or tr.c_msb != (c_bytes[7] >> 7):
            errs.append("mul_c_msb_lookup")
        if diff_b != ((b_bytes[7] * 2) & 0xFF) and False:
            pass
    if (tr.b_sign_extend - is_mulh * tr.b_msb) % p != 0:
        errs.append("mul_b_sign_extend")
    if (tr.c_sign_extend - is_mulh * tr.c_msb) % p != 0:
        errs.append("mul_c_sign_extend")
    if tr.b_sign_extend % p != 0 and (tr.b_msb - 1) % p != 0:
        errs.append("mul_b_se_msb1")
    if tr.c_sign_extend % p != 0 and (tr.c_msb - 1) % p != 0:
        errs.append("mul_c_se_msb1")

    b_ext = b_bytes + [(tr.b_sign_extend * 255) % p] * 8
    c_ext = c_bytes + [(tr.c_sign_extend * 255) % p] * 8
    m = [0] * 16
    for i in range(16):
        for j in range(16):
            if i + j < 16:
                m[i + j] = (m[i + j] + b_ext[i] * c_ext[j]) % p
    for i in range(16):
        rhs = (m[i] - tr.carry[i] * 256 + (tr.carry[i - 1] if i > 0 else 0)) % p
        if is_real % p != 0 and (tr.product[i] - rhs) % p != 0:
            errs.append(f"mul_prod_{i}")
    is_upper = (is_mulh + is_mulhu) % p
    for i in range(4):
        lo_limb = (tr.product[2 * i] + tr.product[2 * i + 1] * 256) % p
        hi_limb = (tr.product[2 * i + 8] + tr.product[2 * i + 9] * 256) % p
        if is_mul % p != 0 and (lo_limb - a_word[i]) % p != 0:
            errs.append(f"mul_lo_a_{i}")
        if is_upper % p != 0 and (hi_limb - a_word[i]) % p != 0:
            errs.append(f"mul_hi_a_{i}")
    for name, val in [
        ("b_msb", tr.b_msb),
        ("c_msb", tr.c_msb),
        ("b_se", tr.b_sign_extend),
        ("c_se", tr.c_sign_extend),
        ("is_mul", is_mul),
        ("is_mulh", is_mulh),
        ("is_mulhu", is_mulhu),
        ("sum_mul", is_mul + is_mulh + is_mulhu),
        ("is_real", is_real),
    ]:
        if (val * (val - 1)) % p != 0:
            errs.append(f"mul_bool_{name}")
    if is_real % p != 0:
        for i in range(16):
            if not (0 <= tr.carry[i] % p < 65536):
                errs.append(f"mul_carry_u16_{i}")
            if not (0 <= tr.product[i] % p < 256):
                errs.append(f"mul_prod_u8_{i}")
    return errs
