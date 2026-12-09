"""
Verbatim algebraic + lookup specification of SP1 LtChip (SLT / SLTU / SLTI / SLTIU).

Source repository (read-only quarantine):
  https://github.com/succinctlabs/sp1
  Commit: 92ce7cfae507be0ce6e54a84fc2f7e2b64c1021e
  Crate: sp1-core-machine (workspace version 6.10.0)
  Local checkout: <read-only upstream sp1 checkout>

Prime field:
  SP1Field = KoalaBear (crates/primitives/src/lib.rs:28, slop/crates/koala-bear/src/lib.rs:2)
  p = 2^31 - 2^24 + 1 = 2130706433

Exact source locations transcribed below:
  1. crates/core/machine/src/alu/lt/mod.rs
     - LtChip::eval: lines 212-346
     - Selectors & is_real: lines 220-223
     - op_a_0 == 0: line 226
     - LtOperationSigned call: lines 229-238
     - Output word Word::extend_var(bit): line 340
  2. crates/core/machine/src/operations/slt.rs
     - LtOperationSigned::eval_lt_signed: lines 89-151
       * assert_bool(is_signed), assert_bool(is_real): lines 102-103
       * when_not(is_real).assert_zero(is_signed): line 105
       * U16MSBOperation calls on b[3], c[3] with mult = is_signed: lines 109-124
       * when_not(is_signed).assert_zero(b_msb.msb): line 127
       * when_not(is_signed).assert_zero(c_msb.msb): line 128
       * b_compare[3] = b[3] + is_signed * 2^15 - 2^16 * b_msb.msb: lines 139-141
       * c_compare[3] = c[3] + is_signed * 2^15 - 2^16 * c_msb.msb: lines 142-144
       * LtOperationUnsigned call with is_real: lines 147-150
     - LtOperationUnsigned::eval_lt_unsigned: lines 200-269
       * assert_bool(is_real): line 209
       * sum_flags = u16_flags[0] + u16_flags[1] + u16_flags[2] + u16_flags[3]: lines 213-214
       * assert_bool(u16_flags[0..3]), assert_bool(sum_flags): lines 215-219
       * is_comp_eq = 1 - sum_flags: line 221
       * Reverse loop i in [3, 2, 1, 0]: lines 231-245
           is_inequality_visited += u16_flags[i]
           when(is_real - is_inequality_visited).assert_eq(b_limb, c_limb): lines 239-241
           b_comparison_limb += b_limb * u16_flags[i]: line 243
           c_comparison_limb += c_limb * u16_flags[i]: line 244
       * assert_eq(b_comparison_limb, comparison_limbs[0]): line 248
       * assert_eq(c_comparison_limb, comparison_limbs[1]): line 249
       * when_not(is_comp_eq).assert_eq(not_eq_inv * (comparison_limbs[0] - comparison_limbs[1]), is_real): lines 255-257
       * U16CompareOperation call with is_real: lines 260-268
  3. crates/core/machine/src/operations/msb.rs
     - U16MSBOperation::eval_msb: lines 51-74
       * assert_bool(is_real), assert_bool(cols.msb): lines 58, 60
       * diff = 2 * a - cols.msb * 2^16: line 63
       * send_byte(Range, diff, 16, 0, is_real): lines 67-73
  4. crates/core/machine/src/operations/u16_compare.rs
     - U16CompareOperation::eval_compare_u16: lines 48-72
       * assert_bool(is_real), assert_bool(cols.bit): lines 56, 58
       * diff = a - b + cols.bit * 2^16: line 60
       * send_byte(Range, diff, 16, 0, is_real): lines 65-71

External / Caller Boundary Invariants (explicitly documented in SP1):
  - ByteChip lookup soundness: `send_byte(ByteOpcode::Range, x, 16, 0, mult)` with mult == 1
    enforces `(x mod p) in [0, 2^16 - 1]`.
  - ALUTypeReader / Memory / Program soundness (crates/core/machine/src/memory/global.rs:315,
    local.rs:280; operations/slt.rs:85,197; operations/msb.rs:48; operations/u16_compare.rs:45):
    for active rows (`is_real == 1`), input words `b[0..3]` and `c[0..3]` are valid u16 limbs
    in `[0, 2^16 - 1]`.
"""

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/gadget_spec.py is a library module only (B13-R10.1); run 'python3 -B -O -I verify.py' from the package root instead.\n")
    raise SystemExit(2)

from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

KOALABEAR_P = (1 << 31) - (1 << 24) + 1  # 2130706433
BASE_U16 = 1 << 16  # 65536
HALF_U16 = 1 << 15  # 32768
WORD_SIZE = 4

SOURCE_META = {
    "repo": "https://github.com/succinctlabs/sp1",
    "commit": "92ce7cfae507be0ce6e54a84fc2f7e2b64c1021e",
    "version": "6.10.0",
    "field": "KoalaBear",
    "p": KOALABEAR_P,
    "chip": "LtChip / LtOperationSigned / LtOperationUnsigned / U16CompareOperation / U16MSBOperation",
}


@dataclass(frozen=True)
class LtWitness:
    # Public / bus-bound inputs to the comparison subcircuit
    b: Tuple[int, int, int, int]
    c: Tuple[int, int, int, int]
    is_slt: int
    is_sltu: int
    # Private prover witness columns in LtOperationSigned
    b_msb: int
    c_msb: int
    u16_flags: Tuple[int, int, int, int]
    not_eq_inv: int
    comparison_limbs: Tuple[int, int]
    bit: int


def u64_to_u16_limbs(x: int) -> Tuple[int, int, int, int]:
    return (
        x & 0xFFFF,
        (x >> 16) & 0xFFFF,
        (x >> 32) & 0xFFFF,
        (x >> 48) & 0xFFFF,
    )


def build_valid_witness(b_u64: int, c_u64: int, is_slt: bool, p: int = KOALABEAR_P) -> LtWitness:
    """Reproduces LtOperationSigned::populate_signed (operations/slt.rs:63-82, 155-194)."""
    b_limbs = u64_to_u16_limbs(b_u64)
    c_limbs = u64_to_u16_limbs(c_u64)
    if is_slt:
        b_msb = (b_limbs[3] >> 15) & 1
        c_msb = (c_limbs[3] >> 15) & 1
        b_comp_u64 = b_u64 ^ (1 << 63)
        c_comp_u64 = c_u64 ^ (1 << 63)
        bit = 1 if ((b_u64 - (1 << 64) if b_msb else b_u64) < (c_u64 - (1 << 64) if c_msb else c_u64)) else 0
    else:
        b_msb = 0
        c_msb = 0
        b_comp_u64 = b_u64
        c_comp_u64 = c_u64
        bit = 1 if b_u64 < c_u64 else 0

    b_comp = u64_to_u16_limbs(b_comp_u64)
    c_comp = u64_to_u16_limbs(c_comp_u64)

    flags = [0, 0, 0, 0]
    comp0, comp1 = 0, 0
    not_eq_inv = 0
    for i in (3, 2, 1, 0):
        if b_comp[i] != c_comp[i]:
            flags[i] = 1
            comp0 = b_comp[i]
            comp1 = c_comp[i]
            not_eq_inv = pow((comp0 - comp1) % p, p - 2, p)
            break

    return LtWitness(
        b=b_limbs,
        c=c_limbs,
        is_slt=1 if is_slt else 0,
        is_sltu=0 if is_slt else 1,
        b_msb=b_msb,
        c_msb=c_msb,
        u16_flags=(flags[0], flags[1], flags[2], flags[3]),
        not_eq_inv=not_eq_inv,
        comparison_limbs=(comp0, comp1),
        bit=bit,
    )


def check_witness_python(
    w: LtWitness,
    p: int = KOALABEAR_P,
    assume_u16_inputs: bool = True,
    drop_constraint: Optional[str] = None,
) -> Tuple[bool, List[str]]:
    """
    Evaluate all polynomial constraints mod p and ByteOpcode::Range(_, 16) checks
    directly against the transcribed SP1 Rust equations.
    """
    failures: List[str] = []

    def assert_bool(name: str, val: int) -> None:
        if drop_constraint == name:
            return
        v = val % p
        if (v * (v - 1)) % p != 0:
            failures.append(f"{name}: {v}*( {v}-1 ) != 0 mod p")

    def assert_zero(name: str, val: int) -> None:
        if drop_constraint == name:
            return
        if val % p != 0:
            failures.append(f"{name}: {val % p} != 0 mod p")

    def assert_range16(name: str, val: int, mult: int) -> None:
        if drop_constraint == name:
            return
        m = mult % p
        if m == 0:
            return
        if m != 1:
            failures.append(f"{name}: unexpected mult {m}")
            return
        v = val % p
        if not (0 <= v < BASE_U16):
            failures.append(f"{name}: {v} not in [0, {BASE_U16 - 1}]")

    # Field domain checks
    for i in range(WORD_SIZE):
        if assume_u16_inputs:
            if not (0 <= w.b[i] < BASE_U16):
                failures.append(f"input_u16_b_{i}: {w.b[i]} not u16")
            if not (0 <= w.c[i] < BASE_U16):
                failures.append(f"input_u16_c_{i}: {w.c[i]} not u16")

    # LtChip::eval lines 220-223
    is_real = (w.is_slt + w.is_sltu) % p
    assert_bool("lt_is_slt_bool", w.is_slt)
    assert_bool("lt_is_sltu_bool", w.is_sltu)
    assert_bool("lt_is_real_bool", is_real)

    # LtOperationSigned::eval_lt_signed lines 102-105
    is_signed = w.is_slt % p
    assert_zero("signed_zero_when_not_real", (1 - is_real) * is_signed)

    # U16MSBOperation::eval_msb on b[3], c[3] (lines 109-124; msb.rs:58-73)
    assert_bool("b_msb_bool", w.b_msb)
    assert_bool("c_msb_bool", w.c_msb)
    assert_range16("b_msb_range16", 2 * w.b[3] - w.b_msb * BASE_U16, is_signed)
    assert_range16("c_msb_range16", 2 * w.c[3] - w.c_msb * BASE_U16, is_signed)

    # lines 127-128
    assert_zero("b_msb_zero_when_unsigned", (1 - is_signed) * w.b_msb)
    assert_zero("c_msb_zero_when_unsigned", (1 - is_signed) * w.c_msb)

    # lines 139-144
    b_cmp = [
        w.b[0] % p,
        w.b[1] % p,
        w.b[2] % p,
        (w.b[3] + is_signed * HALF_U16 - BASE_U16 * w.b_msb) % p,
    ]
    c_cmp = [
        w.c[0] % p,
        w.c[1] % p,
        w.c[2] % p,
        (w.c[3] + is_signed * HALF_U16 - BASE_U16 * w.c_msb) % p,
    ]

    # LtOperationUnsigned::eval_lt_unsigned lines 213-219
    for i in range(WORD_SIZE):
        assert_bool(f"u16_flag_{i}_bool", w.u16_flags[i])
    sum_flags = sum(w.u16_flags) % p
    assert_bool("sum_flags_bool", sum_flags)
    is_comp_eq = (1 - sum_flags) % p

    # lines 225-245: reverse order i = 3, 2, 1, 0
    is_ineq_visited = 0
    b_cmp_limb = 0
    c_cmp_limb = 0
    for i in (3, 2, 1, 0):
        is_ineq_visited = (is_ineq_visited + w.u16_flags[i]) % p
        assert_zero(
            f"prefix_eq_limb_{i}",
            (is_real - is_ineq_visited) * (b_cmp[i] - c_cmp[i]),
        )
        b_cmp_limb = (b_cmp_limb + b_cmp[i] * w.u16_flags[i]) % p
        c_cmp_limb = (c_cmp_limb + c_cmp[i] * w.u16_flags[i]) % p

    # lines 248-249
    assert_zero("comp_limb_0_eq", b_cmp_limb - w.comparison_limbs[0])
    assert_zero("comp_limb_1_eq", c_cmp_limb - w.comparison_limbs[1])

    # lines 255-257: when_not(is_comp_eq) == (1 - is_comp_eq) == sum_flags
    assert_zero(
        "not_eq_inv_check",
        (1 - is_comp_eq) * (w.not_eq_inv * (w.comparison_limbs[0] - w.comparison_limbs[1]) - is_real),
    )

    # U16CompareOperation::eval_compare_u16 (u16_compare.rs:58-71)
    assert_bool("bit_bool", w.bit)
    diff = (w.comparison_limbs[0] - w.comparison_limbs[1] + w.bit * BASE_U16) % p
    assert_range16("u16_compare_range16", diff, is_real)

    return (len(failures) == 0, failures)


CONSTRAINT_NAMES = [
    "lt_is_slt_bool",
    "lt_is_sltu_bool",
    "lt_is_real_bool",
    "signed_zero_when_not_real",
    "b_msb_bool",
    "c_msb_bool",
    "b_msb_range16",
    "c_msb_range16",
    "b_msb_zero_when_unsigned",
    "c_msb_zero_when_unsigned",
    "u16_flag_0_bool",
    "u16_flag_1_bool",
    "u16_flag_2_bool",
    "u16_flag_3_bool",
    "sum_flags_bool",
    "prefix_eq_limb_3",
    "prefix_eq_limb_2",
    "prefix_eq_limb_1",
    "prefix_eq_limb_0",
    "comp_limb_0_eq",
    "comp_limb_1_eq",
    "not_eq_inv_check",
    "bit_bool",
    "u16_compare_range16",
]
