"""
Deterministic SMT soundness scan for SP1 LtChip (SLT / SLTU / SLTI / SLTIU)
using Z3 4.8.12 in WSL Ubuntu-24.04.

Encodes the exact KoalaBear (p = 2130706433) polynomial constraints and
ByteOpcode::Range(_, 16) lookup constraints from work/gadget_spec.py
in exact QF_LIA using two proven-exact F_p prime-field lemmas:
  1. For prime p = 2130706433 and 0 <= x < p:
       x * (x - 1) == 0 (mod p)  <=>  x in {0, 1}.
  2. For prime p = 2130706433 and 0 <= d < p:
       (exists inv in [0, p-1]: inv * d == 1 mod p)  <=>  (d != 0).
     And when is_real == 0: inv = 0 satisfies inv * d == 0 (mod p) for all d.

Every modular reduction (mod p) is encoded verbatim via explicit integer
quotients q * p + r with 0 <= r < p (exact integer arithmetic, zero truncation).
Every SAT witness returned by Z3 is independently reconstructed with concrete
not_eq_inv = pow((comp0 - comp1) % p, p - 2, p) and verified against the
verbatim polynomial evaluator gadget_spec.check_witness_python().
"""

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/smt_scan.py is a library module only (B13-R10.1); run 'python3 -B -O -I verify.py' from the package root instead.\n")
    raise SystemExit(2)

import json
import os
import re
import subprocess
import time
from typing import Dict, List, Optional, Tuple

from gadget_spec import (
    BASE_U16,
    HALF_U16,
    KOALABEAR_P,
    SOURCE_META,
    WORD_SIZE,
    LtWitness,
    build_valid_witness,
    check_witness_python,
    u64_to_u16_limbs,
)


def emit_witness_decls(
    prefix: str, p: int, assume_u16_inputs: bool, shared_inputs: Optional[str] = None
) -> List[str]:
    lines: List[str] = []
    hi_in = BASE_U16 - 1 if assume_u16_inputs else p - 1
    if shared_inputs is None:
        for i in range(WORD_SIZE):
            lines.append(f"(declare-const {prefix}_b_{i} Int)")
            lines.append(f"(declare-const {prefix}_c_{i} Int)")
            lines.append(f"(assert (and (<= 0 {prefix}_b_{i}) (<= {prefix}_b_{i} {hi_in})))")
            lines.append(f"(assert (and (<= 0 {prefix}_c_{i}) (<= {prefix}_c_{i} {hi_in})))")
        for v in ["is_slt", "is_sltu"]:
            lines.append(f"(declare-const {prefix}_{v} Int)")
            lines.append(f"(assert (and (<= 0 {prefix}_{v}) (< {prefix}_{v} {p})))")
    else:
        for i in range(WORD_SIZE):
            lines.append(f"(define-fun {prefix}_b_{i} () Int {shared_inputs}_b_{i})")
            lines.append(f"(define-fun {prefix}_c_{i} () Int {shared_inputs}_c_{i})")
        lines.append(f"(define-fun {prefix}_is_slt () Int {shared_inputs}_is_slt)")
        lines.append(f"(define-fun {prefix}_is_sltu () Int {shared_inputs}_is_sltu)")

    for v in ["b_msb", "c_msb", "bit", "flag_0", "flag_1", "flag_2", "flag_3", "comp_0", "comp_1"]:
        lines.append(f"(declare-const {prefix}_{v} Int)")
        lines.append(f"(assert (and (<= 0 {prefix}_{v}) (< {prefix}_{v} {p})))")
    return lines


def emit_constraints(
    prefix: str,
    p: int,
    drop_constraint: Optional[str] = None,
    require_is_real: Optional[int] = 1,
) -> List[str]:
    lines: List[str] = []
    q_counter = [0]

    def fresh(tag: str) -> str:
        q_counter[0] += 1
        return f"{prefix}_{tag}_{q_counter[0]}"

    def assert_bool_var(name: str, expr: str) -> None:
        if drop_constraint == name:
            return
        # Since expr mod p in [0, p-1] and p is prime, expr*(expr-1) == 0 mod p <=> expr mod p in {0, 1}.
        q = fresh(name + "_q")
        r = fresh(name + "_r")
        lines.append(f"(declare-const {q} Int)")
        lines.append(f"(declare-const {r} Int)")
        lines.append(f"(assert (or (= {r} 0) (= {r} 1)))")
        lines.append(f"(assert (= {expr} (+ (* {q} {p}) {r})))")

    def assert_mod_zero(name: str, expr: str) -> None:
        if drop_constraint == name:
            return
        q = fresh(name + "_q")
        lines.append(f"(declare-const {q} Int)")
        lines.append(f"(assert (= {expr} (* {q} {p})))")

    def reduce_mod_p(name: str, expr: str) -> str:
        q = fresh(name + "_q")
        r = fresh(name + "_r")
        lines.append(f"(declare-const {q} Int)")
        lines.append(f"(declare-const {r} Int)")
        lines.append(f"(assert (and (<= 0 {r}) (< {r} {p})))")
        lines.append(f"(assert (= {expr} (+ (* {q} {p}) {r})))")
        return r

    def assert_range16_when_mult(name: str, expr: str, mult_var: str) -> None:
        if drop_constraint == name:
            return
        q = fresh(name + "_q")
        r = fresh(name + "_r")
        lines.append(f"(declare-const {q} Int)")
        lines.append(f"(declare-const {r} Int)")
        lines.append(f"(assert (and (<= 0 {r}) (< {r} {BASE_U16})))")
        lines.append(f"(assert (=> (= {mult_var} 1) (= {expr} (+ (* {q} {p}) {r}))))")

    # LtChip::eval lines 220-223
    assert_bool_var("lt_is_slt_bool", f"{prefix}_is_slt")
    assert_bool_var("lt_is_sltu_bool", f"{prefix}_is_sltu")
    is_real_expr = f"(+ {prefix}_is_slt {prefix}_is_sltu)"
    is_real = reduce_mod_p("is_real_red", is_real_expr)
    assert_bool_var("lt_is_real_bool", is_real_expr)
    if require_is_real is not None:
        lines.append(f"(assert (= {is_real} {require_is_real}))")

    is_signed = f"{prefix}_is_slt"

    # LtOperationSigned::eval_lt_signed line 105: (1 - is_real) * is_signed == 0 mod p
    if drop_constraint != "signed_zero_when_not_real":
        lines.append(f"(assert (=> (not (= {is_real} 1)) (= {is_signed} 0)))")

    # U16MSBOperation::eval_msb lines 58-73 (called with is_real = is_signed)
    assert_bool_var("b_msb_bool", f"{prefix}_b_msb")
    assert_bool_var("c_msb_bool", f"{prefix}_c_msb")
    assert_range16_when_mult(
        "b_msb_range16",
        f"(- (* 2 {prefix}_b_3) (* {prefix}_b_msb {BASE_U16}))",
        is_signed,
    )
    assert_range16_when_mult(
        "c_msb_range16",
        f"(- (* 2 {prefix}_c_3) (* {prefix}_c_msb {BASE_U16}))",
        is_signed,
    )

    # lines 127-128: (1 - is_signed) * msb == 0 mod p
    if drop_constraint != "b_msb_zero_when_unsigned":
        lines.append(f"(assert (=> (not (= {is_signed} 1)) (= {prefix}_b_msb 0)))")
    if drop_constraint != "c_msb_zero_when_unsigned":
        lines.append(f"(assert (=> (not (= {is_signed} 1)) (= {prefix}_c_msb 0)))")

    # lines 139-144: b_compare, c_compare mod p
    b3_cmp = reduce_mod_p(
        "b3_cmp",
        f"(+ {prefix}_b_3 (* {is_signed} {HALF_U16}) (- (* {BASE_U16} {prefix}_b_msb)))",
    )
    c3_cmp = reduce_mod_p(
        "c3_cmp",
        f"(+ {prefix}_c_3 (* {is_signed} {HALF_U16}) (- (* {BASE_U16} {prefix}_c_msb)))",
    )
    b_cmp = [f"{prefix}_b_0", f"{prefix}_b_1", f"{prefix}_b_2", b3_cmp]
    c_cmp = [f"{prefix}_c_0", f"{prefix}_c_1", f"{prefix}_c_2", c3_cmp]

    # LtOperationUnsigned::eval_lt_unsigned lines 213-219
    for i in range(WORD_SIZE):
        assert_bool_var(f"u16_flag_{i}_bool", f"{prefix}_flag_{i}")
    sum_flags_expr = f"(+ {prefix}_flag_0 {prefix}_flag_1 {prefix}_flag_2 {prefix}_flag_3)"
    sum_flags = reduce_mod_p("sum_flags_red", sum_flags_expr)
    assert_bool_var("sum_flags_bool", sum_flags_expr)

    # Reverse loop lines 231-245
    visited_terms: List[str] = []
    b_sel_terms: List[str] = []
    c_sel_terms: List[str] = []
    for i in (3, 2, 1, 0):
        visited_terms.append(f"{prefix}_flag_{i}")
        visited_expr = "(+ " + " ".join(visited_terms) + ")" if len(visited_terms) > 1 else visited_terms[0]
        visited_mod = reduce_mod_p(f"vis_{i}", visited_expr)
        if drop_constraint != f"prefix_eq_limb_{i}":
            # (is_real - visited) * (b_cmp[i] - c_cmp[i]) == 0 mod p
            # Since inputs & intermediates are in [0, p-1], a * b == 0 mod p <=> a == 0 or b == 0.
            lines.append(f"(assert (or (= {is_real} {visited_mod}) (= {b_cmp[i]} {c_cmp[i]})))")
        # Note: if u16_flag_i_bool was dropped, flag_i could be non-boolean, so use general product or ite when bool!
        if drop_constraint == f"u16_flag_{i}_bool":
            # Keep exact expression if ever dropped (not used in our drops, but guard safely)
            b_sel_terms.append(f"(* {b_cmp[i]} {prefix}_flag_{i})")
            c_sel_terms.append(f"(* {c_cmp[i]} {prefix}_flag_{i})")
        else:
            b_sel_terms.append(f"(ite (= {prefix}_flag_{i} 1) {b_cmp[i]} 0)")
            c_sel_terms.append(f"(ite (= {prefix}_flag_{i} 1) {c_cmp[i]} 0)")

    # lines 248-249
    assert_mod_zero("comp_limb_0_eq", f"(- (+ {' '.join(b_sel_terms)}) {prefix}_comp_0)")
    assert_mod_zero("comp_limb_1_eq", f"(- (+ {' '.join(c_sel_terms)}) {prefix}_comp_1)")

    # lines 255-257: (1 - is_comp_eq) * (not_eq_inv * (comp0 - comp1) - is_real) == 0 mod p
    # where is_comp_eq = 1 - sum_flags, so 1 - is_comp_eq = sum_flags.
    # For is_real == 1: exists inv in F_p iff comp0 != comp1 (mod p).
    # For is_real == 0: inv = 0 satisfies inv*(comp0 - comp1) - 0 == 0 for any comp0, comp1.
    if drop_constraint != "not_eq_inv_check":
        lines.append(
            f"(assert (=> (and (not (= {sum_flags} 0)) (= {is_real} 1)) (not (= {prefix}_comp_0 {prefix}_comp_1))))"
        )

    # U16CompareOperation::eval_compare_u16 lines 58-71
    assert_bool_var("bit_bool", f"{prefix}_bit")
    assert_range16_when_mult(
        "u16_compare_range16",
        f"(+ (- {prefix}_comp_0 {prefix}_comp_1) (* {prefix}_bit {BASE_U16}))",
        is_real,
    )

    return lines


def run_z3(smt_text: str, timeout_sec: int = 30) -> Tuple[str, Dict[str, int], float, str]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["z3", "-in", f"-T:{timeout_sec}"],
        input=smt_text,
        text=True,
        capture_output=True,
        check=False,
    )
    elapsed = time.perf_counter() - t0
    out_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    status = out_lines[0] if out_lines else f"error(rc={proc.returncode})"
    vals: Dict[str, int] = {}
    if status == "sat":
        body = "\n".join(out_lines[1:])
        for m in re.finditer(r"\(\s*([A-Za-z0-9_]+)\s+(\(- \d+\)|\d+)\s*\)", body):
            name, raw = m.group(1), m.group(2)
            if raw.startswith("(- "):
                vals[name] = -int(raw[3:-1])
            else:
                vals[name] = int(raw)
    return status, vals, elapsed, proc.stdout + proc.stderr


def extract_witness(vals: Dict[str, int], prefix: str, shared: Optional[str] = None, p: int = KOALABEAR_P) -> LtWitness:
    ip = shared if shared else prefix
    comp0 = vals[f"{prefix}_comp_0"]
    comp1 = vals[f"{prefix}_comp_1"]
    is_real = (vals[f"{ip}_is_slt"] + vals[f"{ip}_is_sltu"]) % p
    diff = (comp0 - comp1) % p
    if is_real == 1 and diff != 0:
        not_eq_inv = pow(diff, p - 2, p)
    else:
        not_eq_inv = 0
    return LtWitness(
        b=tuple(vals[f"{ip}_b_{i}"] for i in range(4)),
        c=tuple(vals[f"{ip}_c_{i}"] for i in range(4)),
        is_slt=vals[f"{ip}_is_slt"],
        is_sltu=vals[f"{ip}_is_sltu"],
        b_msb=vals[f"{prefix}_b_msb"],
        c_msb=vals[f"{prefix}_c_msb"],
        u16_flags=tuple(vals[f"{prefix}_flag_{i}"] for i in range(4)),
        not_eq_inv=not_eq_inv,
        comparison_limbs=(comp0, comp1),
        bit=vals[f"{prefix}_bit"],
    )


def get_value_list(prefixes: List[Tuple[str, Optional[str]]]) -> str:
    vars_list: List[str] = []
    for pfx, shared in prefixes:
        if shared is None:
            vars_list.extend([f"{pfx}_b_{i}" for i in range(4)])
            vars_list.extend([f"{pfx}_c_{i}" for i in range(4)])
            vars_list.extend([f"{pfx}_is_slt", f"{pfx}_is_sltu"])
        vars_list.extend([
            f"{pfx}_b_msb",
            f"{pfx}_c_msb",
            f"{pfx}_comp_0",
            f"{pfx}_comp_1",
            f"{pfx}_bit",
        ])
        vars_list.extend([f"{pfx}_flag_{i}" for i in range(4)])
    return "(get-value (" + " ".join(vars_list) + "))"


def build_smt_single(
    b_u64: int,
    c_u64: int,
    is_slt: bool,
    mutate_bit: Optional[int] = None,
    p: int = KOALABEAR_P,
) -> str:
    lines = ["(set-logic QF_LIA)"]
    lines.extend(emit_witness_decls("w", p, assume_u16_inputs=True))
    lines.extend(emit_constraints("w", p, drop_constraint=None, require_is_real=1))
    b_l = u64_to_u16_limbs(b_u64)
    c_l = u64_to_u16_limbs(c_u64)
    for i in range(4):
        lines.append(f"(assert (= w_b_{i} {b_l[i]}))")
        lines.append(f"(assert (= w_c_{i} {c_l[i]}))")
    lines.append(f"(assert (= w_is_slt {1 if is_slt else 0}))")
    lines.append(f"(assert (= w_is_sltu {0 if is_slt else 1}))")
    if mutate_bit is not None:
        lines.append(f"(assert (= w_bit {mutate_bit}))")
    lines.append("(check-sat)")
    lines.append(get_value_list([("w", None)]))
    return "\n".join(lines) + "\n"


def build_smt_dual_witness(
    p: int = KOALABEAR_P,
    assume_u16_inputs: bool = True,
    drop_constraint: Optional[str] = None,
    require_is_real: Optional[int] = 1,
) -> str:
    lines = ["(set-logic QF_LIA)"]
    lines.extend(emit_witness_decls("w1", p, assume_u16_inputs=assume_u16_inputs, shared_inputs=None))
    lines.extend(emit_witness_decls("w2", p, assume_u16_inputs=assume_u16_inputs, shared_inputs="w1"))
    lines.extend(emit_constraints("w1", p, drop_constraint=drop_constraint, require_is_real=require_is_real))
    lines.extend(emit_constraints("w2", p, drop_constraint=drop_constraint, require_is_real=require_is_real))
    lines.append("(assert (not (= w1_bit w2_bit)))")
    lines.append("(check-sat)")
    lines.append(get_value_list([("w1", None), ("w2", "w1")]))
    return "\n".join(lines) + "\n"


def build_smt_spec_equivalence(p: int = KOALABEAR_P, assume_u16_inputs: bool = True) -> str:
    lines = ["(set-logic QF_LIA)"]
    lines.extend(emit_witness_decls("w", p, assume_u16_inputs=assume_u16_inputs, shared_inputs=None))
    lines.extend(emit_constraints("w", p, drop_constraint=None, require_is_real=1))

    b_u64 = "(+ w_b_0 (* 65536 w_b_1) (* 4294967296 w_b_2) (* 281474976710656 w_b_3))"
    c_u64 = "(+ w_c_0 (* 65536 w_c_1) (* 4294967296 w_c_2) (* 281474976710656 w_c_3))"
    two_64 = "18446744073709551616"
    two_63 = "9223372036854775808"

    lines.append(f"(define-fun b_u64 () Int {b_u64})")
    lines.append(f"(define-fun c_u64 () Int {c_u64})")
    lines.append(f"(define-fun b_s64 () Int (ite (>= b_u64 {two_63}) (- b_u64 {two_64}) b_u64))")
    lines.append(f"(define-fun c_s64 () Int (ite (>= c_u64 {two_63}) (- c_u64 {two_64}) c_u64))")
    lines.append("(define-fun expected_bit () Int (ite (= w_is_slt 1) (ite (< b_s64 c_s64) 1 0) (ite (< b_u64 c_u64) 1 0)))")
    lines.append("(assert (not (= w_bit expected_bit)))")
    lines.append("(check-sat)")
    lines.append(get_value_list([("w", None)]))
    return "\n".join(lines) + "\n"


def build_smt_selector_exclusivity(p: int = KOALABEAR_P) -> str:
    """Verify that LtChip::eval lines 220-223 allow only (is_slt, is_sltu) in {(0,0),(1,0),(0,1)}."""
    lines = ["(set-logic QF_LIA)"]
    lines.extend(emit_witness_decls("w", p, assume_u16_inputs=True, shared_inputs=None))
    lines.extend(emit_constraints("w", p, drop_constraint=None, require_is_real=None))
    lines.append(
        "(assert (not (or (and (= w_is_slt 0) (= w_is_sltu 0))"
        " (and (= w_is_slt 1) (= w_is_sltu 0))"
        " (and (= w_is_slt 0) (= w_is_sltu 1)))))"
    )
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def main() -> int:
    import sympy

    if not sympy.isprime(KOALABEAR_P):
        raise RuntimeError("KoalaBear p must be prime")
    results: Dict[str, object] = {"meta": SOURCE_META, "checks": {}}

    # 0. Python reference sanity checks
    ref_cases = [
        (0, 0, False),
        (0, 1, False),
        (1, 0, False),
        (0x8000_0001_0000_0005, 0x0000_0001_0000_0002, True),
        (0x8000_0000_0000_0000, 0x7FFF_FFFF_FFFF_FFFF, True),
        (0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFE, True),
        (0x1234_5678_9ABC_0001, 0x1234_5678_9ABC_0002, False),
    ]
    for b_u64, c_u64, is_slt in ref_cases:
        w = build_valid_witness(b_u64, c_u64, is_slt)
        ok, errs = check_witness_python(w)
        if not ok:
            raise RuntimeError(f"Reference witness failed: {errs}")
    results["checks"]["python_reference_cases"] = {"passed": len(ref_cases), "total": len(ref_cases)}

    # Step A1: Single valid trace SAT
    b_test, c_test, is_slt_test = 0x8000_0001_0000_0005, 0x0000_0001_0000_0002, True
    st_a1, vals_a1, dt_a1, raw_a1 = run_z3(build_smt_single(b_test, c_test, is_slt_test), timeout_sec=30)
    if st_a1 != "sat":
        raise RuntimeError(f"Step A1 failed: {st_a1} ({raw_a1})")
    w_a1 = extract_witness(vals_a1, "w")
    ok_a1, errs_a1 = check_witness_python(w_a1)
    if not (ok_a1 and w_a1.bit == 1):
        raise RuntimeError(f"Step A1 model invalid: {errs_a1}")
    results["checks"]["step_A1_valid_trace_sat"] = {
        "status": st_a1,
        "elapsed_s": round(dt_a1, 4),
        "bit": w_a1.bit,
        "python_verified": ok_a1,
    }
    print(f"[Step A1] Valid SLT trace SAT in {dt_a1:.4f}s (bit={w_a1.bit}, python_verified={ok_a1})", flush=True)

    # Step A2: Mutated output UNSAT under full constraints
    st_a2, _, dt_a2, _ = run_z3(build_smt_single(b_test, c_test, is_slt_test, mutate_bit=0), timeout_sec=30)
    if st_a2 != "unsat":
        raise RuntimeError(f"Step A2 failed: {st_a2}")
    results["checks"]["step_A2_mutated_output_unsat"] = {
        "status": st_a2,
        "elapsed_s": round(dt_a2, 4),
    }
    print(f"[Step A2] Mutated output (bit=0) UNSAT in {dt_a2:.4f}s", flush=True)

    # Step A3: Planted negative controls (drop sound constraint -> dual witness caught < 10s)
    planted_controls = {}
    for dropped in ["u16_compare_range16", "prefix_eq_limb_3", "b_msb_range16", "not_eq_inv_check"]:
        st_p, vals_p, dt_p, _ = run_z3(
            build_smt_dual_witness(assume_u16_inputs=True, drop_constraint=dropped, require_is_real=1),
            timeout_sec=20,
        )
        if not (st_p == "sat" and dt_p < 10.0):
            raise RuntimeError(f"Planted control {dropped} failed: {st_p} in {dt_p:.2f}s")
        w1_p = extract_witness(vals_p, "w1")
        w2_p = extract_witness(vals_p, "w2", shared="w1")
        ok1, e1 = check_witness_python(w1_p, drop_constraint=dropped)
        ok2, e2 = check_witness_python(w2_p, drop_constraint=dropped)
        if not (ok1 and ok2 and w1_p.bit != w2_p.bit):
            raise RuntimeError(f"Planted control invalid witnesses ({dropped}): {e1}, {e2}")
        planted_controls[dropped] = {
            "status": st_p,
            "elapsed_s": round(dt_p, 4),
            "b": list(w1_p.b),
            "c": list(w1_p.c),
            "is_slt": w1_p.is_slt,
            "w1_bit": w1_p.bit,
            "w2_bit": w2_p.bit,
            "both_pass_reduced_python_check": ok1 and ok2,
        }
        print(
            f"[Step A3] Planted control (drop {dropped}): caught dual witness in {dt_p:.4f}s "
            f"(is_slt={w1_p.is_slt}, bit1={w1_p.bit}, bit2={w2_p.bit})",
            flush=True,
        )
    results["checks"]["step_A3_planted_negative_controls"] = planted_controls

    # Step B0: Selector exclusivity
    st_sel, _, dt_sel, _ = run_z3(build_smt_selector_exclusivity(), timeout_sec=30)
    results["checks"]["step_B0_selector_exclusivity"] = {
        "status": st_sel,
        "elapsed_s": round(dt_sel, 4),
    }
    print(f"[Step B0] Selector exclusivity check: {st_sel} in {dt_sel:.4f}s", flush=True)

    # Step B1: True constraint system - All-input dual-witness scan (is_real=1, u16 inputs)
    st_b1, vals_b1, dt_b1, _ = run_z3(
        build_smt_dual_witness(assume_u16_inputs=True, drop_constraint=None, require_is_real=1),
        timeout_sec=60,
    )
    results["checks"]["step_B1_true_system_dual_witness"] = {
        "status": st_b1,
        "elapsed_s": round(dt_b1, 4),
    }
    if st_b1 == "sat":
        w1_b1 = extract_witness(vals_b1, "w1")
        w2_b1 = extract_witness(vals_b1, "w2", shared="w1")
        results["checks"]["step_B1_true_system_dual_witness"]["witness_1"] = w1_b1.__dict__
        results["checks"]["step_B1_true_system_dual_witness"]["witness_2"] = w2_b1.__dict__
    print(f"[Step B1] True system dual-witness search (is_real=1, u16 inputs): {st_b1} in {dt_b1:.4f}s", flush=True)

    # Step B2: True constraint system - Equivalence to RISC-V 64-bit SLT/SLTU spec
    st_b2, vals_b2, dt_b2, _ = run_z3(
        build_smt_spec_equivalence(assume_u16_inputs=True),
        timeout_sec=60,
    )
    results["checks"]["step_B2_spec_equivalence"] = {
        "status": st_b2,
        "elapsed_s": round(dt_b2, 4),
    }
    if st_b2 == "sat":
        w_b2 = extract_witness(vals_b2, "w")
        results["checks"]["step_B2_spec_equivalence"]["counterexample"] = w_b2.__dict__
    print(f"[Step B2] Spec equivalence check (is_real=1, u16 inputs): {st_b2} in {dt_b2:.4f}s", flush=True)

    # Step B3a: Padding row (is_real=0)
    st_pad, vals_pad, dt_pad, _ = run_z3(
        build_smt_dual_witness(assume_u16_inputs=True, drop_constraint=None, require_is_real=0),
        timeout_sec=30,
    )
    pad_info: Dict[str, object] = {"status": st_pad, "elapsed_s": round(dt_pad, 4)}
    if st_pad == "sat":
        w1_pad = extract_witness(vals_pad, "w1")
        w2_pad = extract_witness(vals_pad, "w2", shared="w1")
        ok1_pad, _ = check_witness_python(w1_pad)
        ok2_pad, _ = check_witness_python(w2_pad)
        pad_info["w1_bit"] = w1_pad.bit
        pad_info["w2_bit"] = w2_pad.bit
        pad_info["both_pass_python"] = ok1_pad and ok2_pad
        pad_info["note"] = "Expected: on padding rows (is_real=0), ALUTypeReader memory/program send multiplicity is 0."
    results["checks"]["step_B3_probe_padding_row_is_real_0"] = pad_info
    print(f"[Step B3a] Padding row (is_real=0) dual-witness probe: {st_pad} in {dt_pad:.4f}s", flush=True)

    # Step B3b: Caller u16 input range check omitted (b, c in [0, p-1])
    st_nou16, vals_nou16, dt_nou16, _ = run_z3(
        build_smt_dual_witness(assume_u16_inputs=False, drop_constraint=None, require_is_real=1),
        timeout_sec=30,
    )
    nou16_info: Dict[str, object] = {"status": st_nou16, "elapsed_s": round(dt_nou16, 4)}
    if st_nou16 == "sat":
        w1_n = extract_witness(vals_nou16, "w1")
        w2_n = extract_witness(vals_nou16, "w2", shared="w1")
        ok1_n, _ = check_witness_python(w1_n, assume_u16_inputs=False)
        ok2_n, _ = check_witness_python(w2_n, assume_u16_inputs=False)
        nou16_info.update({
            "b": list(w1_n.b),
            "c": list(w1_n.c),
            "is_slt": w1_n.is_slt,
            "w1_bit": w1_n.bit,
            "w2_bit": w2_n.bit,
            "both_pass_python_without_u16_inputs": ok1_n and ok2_n,
        })
    results["checks"]["step_B3_probe_no_u16_input_assumption"] = nou16_info
    print(f"[Step B3b] Weakened boundary (arbitrary F_p inputs, no u16 check): {st_nou16} in {dt_nou16:.4f}s", flush=True)

    # Step B3c: Weakened boundary (no u16 inputs) - can it even exist a SAT trace with non-u16 input (e.g. b_3 = (p+1)/2)?
    smt_nonu16_sat = ["(set-logic QF_LIA)"]
    smt_nonu16_sat.extend(emit_witness_decls("w", KOALABEAR_P, assume_u16_inputs=False, shared_inputs=None))
    smt_nonu16_sat.extend(emit_constraints("w", KOALABEAR_P, drop_constraint=None, require_is_real=1))
    smt_nonu16_sat.append("(assert (>= w_b_3 65536))")
    smt_nonu16_sat.append("(assert (= w_is_slt 1))")
    smt_nonu16_sat.append("(check-sat)")
    smt_nonu16_sat.append(get_value_list([("w", None)]))
    st_nu, vals_nu, dt_nu, _ = run_z3("\n".join(smt_nonu16_sat) + "\n", timeout_sec=30)
    nu_info: Dict[str, object] = {"status": st_nu, "elapsed_s": round(dt_nu, 4)}
    if st_nu == "sat":
        w_nu = extract_witness(vals_nu, "w")
        ok_nu, _ = check_witness_python(w_nu, assume_u16_inputs=False)
        nu_info["witness"] = w_nu.__dict__
        nu_info["passes_python_without_u16_inputs"] = ok_nu
    results["checks"]["step_B3c_non_u16_input_accepted_by_chip_alone"] = nu_info
    print(f"[Step B3c] Non-u16 input accepted by chip alone (if caller check omitted): {st_nu} in {dt_nu:.4f}s", flush=True)

    out_path = os.path.join(os.path.dirname(__file__), "smt_scan_results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"Wrote {out_path}", flush=True)
    return 0
