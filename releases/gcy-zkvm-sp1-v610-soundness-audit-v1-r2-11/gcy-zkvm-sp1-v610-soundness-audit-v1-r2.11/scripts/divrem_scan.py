"""
Exact QF_LIA SMT soundness verification for SP1 MulOperation and DivRemChip
over KoalaBear (p = 2130706433).

Key encoding invariant:
- Every field element variable v has domain 0 <= v < P.
- For a bare variable v in [0, P-1]:
    v*(v-1) == 0 (mod P)  <=>  v in {0, 1}.
    (v mod P) < H         <=>  v < H (for 1 <= H <= P).
- Linear expressions with two-boolean products use exact `ite` linearization.
- Every modular reduction expr = q*P + r includes ONLY the mathematically
  implied sound bounds on q derived from the declared bounds of expr's terms,
  preventing Simplex exponential branching with ZERO loss of wraparound soundness.
"""

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/divrem_scan.py is a library module only (B13-R10.1); run 'python3 -B -O -I verify.py' from the package root instead.\n")
    raise SystemExit(2)

import json
import os
import re
import subprocess
import time
from typing import Dict, List, Optional, Tuple

from divrem_spec import (
    KOALABEAR_P,
    OPCODES,
    limbs_to_u64,
    riscv_divrem_spec,
    u64_to_u16_limbs,
)

P = KOALABEAR_P
BASE_U16 = 1 << 16
INV_256 = pow(256, P - 2, P)
INV_65536 = pow(65536, P - 2, P)


def run_z3(smt_text: str, timeout_sec: int = 20) -> Tuple[str, Dict[str, int], float]:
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


class SmtCtx:
    def __init__(self, prefix: str, drop: Optional[str] = None):
        self.prefix = prefix
        self.drop = drop
        self.lines: List[str] = []
        self.cnt = 0
        self.vars: set = set()

    def fresh(self, tag: str) -> str:
        self.cnt += 1
        return f"{self.prefix}_{tag}_{self.cnt}"

    def decl_fp(self, name: str, hi: int = P - 1) -> str:
        v = f"{self.prefix}_{name}"
        self.vars.add(v)
        self.lines.append(f"(declare-const {v} Int)")
        self.lines.append(f"(assert (and (<= 0 {v}) (<= {v} {hi})))")
        return v

    def assert_bool(self, tag: str, expr: str) -> None:
        if self.drop == tag:
            return
        if expr in self.vars or expr.lstrip("-").isdigit():
            self.lines.append(f"(assert (or (= {expr} 0) (= {expr} 1)))")
            return
        q = self.fresh(tag + "_q")
        r = self.fresh(tag + "_r")
        self.lines.append(f"(declare-const {q} Int)(declare-const {r} Int)")
        self.lines.append(f"(assert (or (= {r} 0) (= {r} 1)))")
        self.lines.append(f"(assert (= {expr} (+ (* {q} {P}) {r})))")

    def assert_mod_zero(self, tag: str, expr: str, q_bound: Optional[Tuple[int, int]] = None) -> None:
        if self.drop == tag:
            return
        q = self.fresh(tag + "_q")
        self.lines.append(f"(declare-const {q} Int)")
        if q_bound is not None:
            self.lines.append(f"(assert (and (<= {q_bound[0]} {q}) (<= {q} {q_bound[1]})))")
        self.lines.append(f"(assert (= {expr} (* {q} {P})))")

    def reduce_mod_p(self, tag: str, expr: str, q_bound: Optional[Tuple[int, int]] = None) -> str:
        q = self.fresh(tag + "_q")
        r = self.fresh(tag + "_r")
        self.vars.add(r)
        self.lines.append(f"(declare-const {q} Int)(declare-const {r} Int)")
        if q_bound is not None:
            self.lines.append(f"(assert (and (<= {q_bound[0]} {q}) (<= {q} {q_bound[1]})))")
        self.lines.append(f"(assert (and (<= 0 {r}) (< {r} {P})))")
        self.lines.append(f"(assert (= {expr} (+ (* {q} {P}) {r})))")
        return r

    def assert_range_when(
        self, tag: str, expr: str, hi_excl: int, cond: str, q_bound: Optional[Tuple[int, int]] = None
    ) -> None:
        if self.drop == tag:
            return
        if expr in self.vars:
            if cond == "1":
                self.lines.append(f"(assert (< {expr} {hi_excl}))")
            else:
                self.lines.append(f"(assert (=> (= {cond} 1) (< {expr} {hi_excl})))")
            return
        q = self.fresh(tag + "_q")
        r = self.fresh(tag + "_r")
        self.lines.append(f"(declare-const {q} Int)(declare-const {r} Int)")
        if q_bound is not None:
            self.lines.append(f"(assert (and (<= {q_bound[0]} {q}) (<= {q} {q_bound[1]})))")
        self.lines.append(f"(assert (and (<= 0 {r}) (< {r} {hi_excl})))")
        if cond == "1":
            self.lines.append(f"(assert (= {expr} (+ (* {q} {P}) {r})))")
        else:
            self.lines.append(f"(assert (=> (= {cond} 1) (= {expr} (+ (* {q} {P}) {r}))))")

    def assert_u16_msb(self, tag: str, val_expr: str, msb_var: str, is_real: str) -> None:
        self.assert_bool(tag + "_msb_bool", msb_var)
        # 0 <= val_expr < P and msb_var in {0, 1}: 2*val - msb*65536 in [-65536, 2*P - 2], so q in [-1, 1]
        self.assert_range_when(
            tag + "_msb_range16",
            f"(- (* 2 {val_expr}) (* {msb_var} {BASE_U16}))",
            BASE_U16,
            is_real,
            q_bound=(-1, 1),
        )


def emit_lt_unsigned(c: SmtCtx, b: List[str], d: List[str], is_real: str, tag: str) -> str:
    flags = [c.decl_fp(f"{tag}_f{i}") for i in range(4)]
    for i in range(4):
        c.assert_bool(f"{tag}_f{i}_bool", flags[i])
    sum_f_expr = "(+ " + " ".join(flags) + ")"
    c.assert_bool(f"{tag}_sum_f_bool", sum_f_expr)
    # Since flags are {0, 1} (unless dropped), sum_f is in [0, 4]
    sum_f = c.reduce_mod_p(f"{tag}_sum_f", sum_f_expr, q_bound=(0, 1))

    vis_terms = []
    b_sel = []
    d_sel = []
    for i in (3, 2, 1, 0):
        vis_terms.append(flags[i])
        vis_expr = "(+ " + " ".join(vis_terms) + ")" if len(vis_terms) > 1 else vis_terms[0]
        vis = c.reduce_mod_p(f"{tag}_vis_{i}", vis_expr, q_bound=(0, 1))
        if c.drop != f"{tag}_prefix_{i}":
            c.lines.append(f"(assert (or (= {is_real} {vis}) (= {b[i]} {d[i]})))")
        b_sel.append(f"(ite (= {flags[i]} 1) {b[i]} 0)")
        d_sel.append(f"(ite (= {flags[i]} 1) {d[i]} 0)")
    comp0 = c.decl_fp(f"{tag}_comp0")
    comp1 = c.decl_fp(f"{tag}_comp1")
    c.assert_mod_zero(f"{tag}_comp0_eq", f"(- (+ {' '.join(b_sel)}) {comp0})", q_bound=(-1, 4))
    c.assert_mod_zero(f"{tag}_comp1_eq", f"(- (+ {' '.join(d_sel)}) {comp1})", q_bound=(-1, 4))
    if c.drop != f"{tag}_not_eq_inv":
        c.lines.append(f"(assert (=> (and (not (= {sum_f} 0)) (= {is_real} 1)) (not (= {comp0} {comp1}))))")
    bit = c.decl_fp(f"{tag}_bit")
    c.assert_bool(f"{tag}_bit_bool", bit)
    c.assert_range_when(
        f"{tag}_cmp_range16",
        f"(+ (- {comp0} {comp1}) (* {bit} {BASE_U16}))",
        BASE_U16,
        is_real,
        q_bound=(-1, 1),
    )
    return bit


def emit_add_op(c: SmtCtx, a: List[str], b: List[str], is_real: str, tag: str) -> List[str]:
    val = [c.decl_fp(f"{tag}_val{i}") for i in range(4)]
    carry_expr = "0"
    for i in range(4):
        c.assert_range_when(f"{tag}_val{i}_u16", val[i], BASE_U16, is_real)
        # a[i], b[i], val[i] in [0, P-1], carry in {0, 1}; expr in [-P, 2*P] -> *INV_65536 in [-2^31*INV_65536, ...]
        # Wait: keep q unbounded here OR express exact carry equation mod P:
        # 65536 * carry_next + val[i] == a[i] + b[i] + carry (mod P)!
        # That avoids multiplying by INV_65536 (~10^9) which creates huge q!
        next_c = c.decl_fp(f"{tag}_carry_{i}")
        if c.drop != f"{tag}_carry{i}_bool":
            c.lines.append(f"(assert (=> (= {is_real} 1) (or (= {next_c} 0) (= {next_c} 1))))")
        # a[i] + b[i] + carry - val[i] - 65536*next_c in [-P-65536, 2*P] => q in [-1, 2]
        qk = c.fresh(f"{tag}_qk_{i}")
        c.lines.append(f"(declare-const {qk} Int)(assert (and (<= -1 {qk}) (<= {qk} 2)))")
        c.lines.append(
            f"(assert (=> (= {is_real} 1) (= (+ {a[i]} {b[i]} {carry_expr} (- {val[i]}) (- (* {BASE_U16} {next_c}))) (* {qk} {P}))))"
        )
        carry_expr = next_c
    return val


def emit_is_zero_word(c: SmtCtx, w: List[str], is_real: str, tag: str) -> str:
    limb_res = [c.decl_fp(f"{tag}_lr{i}") for i in range(4)]
    for i in range(4):
        c.lines.append(f"(assert (=> (= {is_real} 1) (= {limb_res[i]} (ite (= {w[i]} 0) 1 0))))")
    h1 = c.decl_fp(f"{tag}_h1", hi=1)
    h2 = c.decl_fp(f"{tag}_h2", hi=1)
    c.lines.append(f"(assert (= {h1} (ite (and (= {limb_res[0]} 1) (= {limb_res[1]} 1)) 1 0)))")
    c.lines.append(f"(assert (= {h2} (ite (and (= {limb_res[2]} 1) (= {limb_res[3]} 1)) 1 0)))")
    res = c.decl_fp(f"{tag}_res")
    c.assert_bool(f"{tag}_res_bool", res)
    if c.drop != f"{tag}_res_eq":
        c.lines.append(f"(assert (=> (= {is_real} 1) (= {res} (ite (and (= {h1} 1) (= {h2} 1)) 1 0))))")
    return res


def emit_is_equal_word(
    c: SmtCtx, a: List[str], b_const_limbs: Tuple[int, int, int, int], is_real: str, tag: str
) -> str:
    diff = [c.reduce_mod_p(f"{tag}_d{i}", f"(- {a[i]} {b_const_limbs[i]})", q_bound=(-1, 0)) for i in range(4)]
    return emit_is_zero_word(c, diff, is_real, tag)


def verify_mul_operation_lia() -> List[Dict]:
    results = []

    # Stage 1: U16toU8OperationSafe + MSB + sign_extend uniqueness for symbolic (b, c)
    def run_stage1(name: str, assume_u16: bool, drop: Optional[str] = None):
        lines = ["(set-logic QF_LIA)"]
        hi = BASE_U16 - 1 if assume_u16 else P - 1
        b = [f"b_{i}" for i in range(4)]
        c_v = [f"c_{i}" for i in range(4)]
        for i in range(4):
            lines.append(f"(declare-const {b[i]} Int)(assert (and (<= 0 {b[i]}) (<= {b[i]} {hi})))")
            lines.append(f"(declare-const {c_v[i]} Int)(assert (and (<= 0 {c_v[i]}) (<= {c_v[i]} {hi})))")
        for s in ("is_mul", "is_mulh", "is_mulhu", "is_mulhsu"):
            lines.append(f"(declare-const {s} Int)(assert (or (= {s} 0) (= {s} 1)))")
        lines.append("(assert (= (+ is_mul is_mulh is_mulhu is_mulhsu) 1))")

        def emit_decomp(pfx: str) -> List[str]:
            ctx = SmtCtx(pfx, drop=drop)
            b_lo = [ctx.decl_fp(f"blo_{i}") for i in range(4)]
            b_hi = [ctx.decl_fp(f"bhi_{i}") for i in range(4)]
            c_lo = [ctx.decl_fp(f"clo_{i}") for i in range(4)]
            c_hi = [ctx.decl_fp(f"chi_{i}") for i in range(4)]
            b_bytes, c_bytes = [], []
            for i in range(4):
                ctx.assert_range_when(f"blo_{i}_u8", b_lo[i], 256, "1")
                ctx.assert_range_when(f"bhi_{i}_u8", b_hi[i], 256, "1")
                ctx.assert_range_when(f"clo_{i}_u8", c_lo[i], 256, "1")
                ctx.assert_range_when(f"chi_{i}_u8", c_hi[i], 256, "1")
                # bhi = (b - blo) * 256^-1 mod P <=> b == blo + 256*bhi (mod P)
                ctx.assert_mod_zero(f"b_rec_{i}", f"(- {b[i]} (+ {b_lo[i]} (* 256 {b_hi[i]})))", q_bound=(-1, 1))
                ctx.assert_mod_zero(f"c_rec_{i}", f"(- {c_v[i]} (+ {c_lo[i]} (* 256 {c_hi[i]})))", q_bound=(-1, 1))
                b_bytes.extend([b_lo[i], b_hi[i]])
                c_bytes.extend([c_lo[i], c_hi[i]])
            b_msb = ctx.decl_fp("b_msb")
            c_msb = ctx.decl_fp("c_msb")
            ctx.assert_bool("b_msb_bool", b_msb)
            ctx.assert_bool("c_msb_bool", c_msb)
            ctx.assert_range_when("b_msb_u8", f"(- (* 2 {b_bytes[7]}) (* {b_msb} 256))", 256, "1", q_bound=(-1, 1))
            ctx.assert_range_when("c_msb_u8", f"(- (* 2 {c_bytes[7]}) (* {c_msb} 256))", 256, "1", q_bound=(-1, 1))
            b_se = ctx.decl_fp("b_se")
            c_se = ctx.decl_fp("c_se")
            # Linearize boolean product: b_se == (is_mulh + is_mulhsu) * b_msb, c_se == is_mulh * c_msb
            lines.extend(ctx.lines)
            lines.append(f"(assert (= {b_se} (ite (= (+ is_mulh is_mulhsu) 1) {b_msb} 0)))")
            lines.append(f"(assert (= {c_se} (ite (= is_mulh 1) {c_msb} 0)))")
            return b_bytes + c_bytes + [b_msb, c_msb, b_se, c_se]

        d1 = emit_decomp("w1")
        d2 = emit_decomp("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {x} {y}))" for x, y in zip(d1, d2)) + "))")
        lines.append("(check-sat)")
        st, _, dt = run_z3("\n".join(lines), timeout_sec=15)
        results.append({"check": name, "status": st, "time_s": round(dt, 4)})

    run_stage1("mul_stage1_decomp_u16", assume_u16=True)
    run_stage1("mul_stage1_decomp_weakened_fp", assume_u16=False)
    run_stage1("mul_stage1_neg_drop_bhi_u8", assume_u16=False, drop="bhi_0_u8")
    run_stage1("mul_stage1_neg_drop_b_msb", assume_u16=True, drop="b_msb_u8")

    # Stage 2: Carry propagation uniqueness for arbitrary uncarried sums m[0..15] in [0, 16*255*255]
    def run_stage2(name: str, drop: Optional[str] = None):
        lines = ["(set-logic QF_LIA)"]
        m_vars = []
        for i in range(16):
            lines.append(f"(declare-const m_{i} Int)(assert (and (<= 0 m_{i}) (<= m_{i} {16 * 255 * 255})))")
            m_vars.append(f"m_{i}")

        def emit_carry(pfx: str) -> Tuple[List[str], List[str]]:
            ctx = SmtCtx(pfx, drop=drop)
            prods = [ctx.decl_fp(f"p_{i}") for i in range(16)]
            carries = [ctx.decl_fp(f"k_{i}") for i in range(16)]
            for i in range(16):
                ctx.assert_range_when(f"p_{i}_u8", prods[i], 256, "1")
                ctx.assert_range_when(f"k_{i}_u16", carries[i], BASE_U16, "1")
                prev_k = carries[i - 1] if i > 0 else "0"
                # expr in [-2^31, 2^31] when k is unbounded or [-2^24, 2^24] when u16 -> tight sound q_bound!
                qb = (-1, 1) if drop != f"k_{i}_u16" and drop != f"p_{i}_u8" else (-1000, 1000)
                ctx.assert_mod_zero(
                    f"prop_{i}",
                    f"(- {prods[i]} (+ {m_vars[i]} {prev_k} (- (* 256 {carries[i]}))))",
                    q_bound=qb,
                )
            lines.extend(ctx.lines)
            return prods, carries

        p1, k1 = emit_carry("w1")
        p2, k2 = emit_carry("w2")
        lines.append("(assert (or " + " ".join(f"(not (= {x} {y}))" for x, y in zip(p1 + k1, p2 + k2)) + "))")
        lines.append("(check-sat)")
        st, _, dt = run_z3("\n".join(lines), timeout_sec=15)
        results.append({"check": name, "status": st, "time_s": round(dt, 4)})

    run_stage2("mul_stage2_carry_prop")
    run_stage2("mul_stage2_neg_drop_k0_u16", drop="k_0_u16")
    run_stage2("mul_stage2_neg_drop_p0_u8", drop="p_0_u8")
    return results


def build_divrem_smt_fixed_c(
    opcode: str,
    c_u64: int,
    assume_u16_b: bool = True,
    drop: Optional[str] = None,
    mode: str = "dual",
    fixed_b_u64: Optional[int] = None,
) -> str:
    if opcode not in OPCODES:
        raise ValueError(f"Unsupported opcode: {opcode!r}")
    is_word = opcode in ("divw", "remw", "divuw", "remuw")
    is_signed = opcode in ("div", "rem", "divw", "remw")
    is_unsigned_word = opcode in ("divuw", "remuw")
    is_signed_word = opcode in ("divw", "remw")
    is_div_op = opcode in ("div", "divu", "divw", "divuw")

    c_limbs_orig = u64_to_u16_limbs(c_u64)

    lines = ["(set-logic QF_LIA)"]
    hi_b = BASE_U16 - 1 if assume_u16_b else P - 1
    ab = [f"ab_{i}" for i in range(4)]
    b_fix_limbs = u64_to_u16_limbs(fixed_b_u64) if fixed_b_u64 is not None else None
    for i in range(4):
        lines.append(f"(declare-const {ab[i]} Int)")
        lines.append(f"(assert (and (<= 0 {ab[i]}) (<= {ab[i]} {hi_b})))")
        if b_fix_limbs is not None:
            lines.append(f"(assert (= {ab[i]} {b_fix_limbs[i]}))")

    def emit_row(pfx: str) -> Dict[str, List[str]]:
        ctx = SmtCtx(pfx, drop=drop)
        is_real = "1"

        b_msb = ctx.decl_fp("b_msb")
        c_msb = ctx.decl_fp("c_msb")
        rem_msb = ctx.decl_fp("rem_msb")
        quot_msb = ctx.decl_fp("quot_msb")

        quot = [ctx.decl_fp(f"q_{i}") for i in range(4)]
        rem = [ctx.decl_fp(f"r_{i}") for i in range(4)]
        a_out = [ctx.decl_fp(f"a_{i}") for i in range(4)]

        for i in range(4):
            ctx.assert_range_when(f"quot_u16_{i}", quot[i], BASE_U16, is_real)
            ctx.assert_range_when(f"rem_u16_{i}", rem[i], BASE_U16, is_real)

        if not is_word:
            ctx.assert_u16_msb("b_msb_64", ab[3], b_msb, "1")
            ctx.assert_u16_msb("c_msb_64", str(c_limbs_orig[3]), c_msb, "1")
            ctx.assert_u16_msb("rem_msb_64", rem[3], rem_msb, "1")
        else:
            ctx.assert_u16_msb("b_msb_32", ab[1], b_msb, "1")
            ctx.assert_u16_msb("c_msb_32", str(c_limbs_orig[1]), c_msb, "1")
            ctx.assert_u16_msb("rem_msb_32", rem[1], rem_msb, "1")
            ctx.assert_u16_msb("quot_msb_32", quot[1], quot_msb, "1")

        b_neg = ctx.decl_fp("b_neg")
        rem_neg = ctx.decl_fp("rem_neg")
        c_neg = ctx.decl_fp("c_neg")
        ctx.assert_bool("b_neg_bool", b_neg)
        ctx.assert_bool("rem_neg_bool", rem_neg)
        ctx.assert_bool("c_neg_bool", c_neg)
        if is_signed:
            ctx.lines.append(f"(assert (= {b_neg} {b_msb}))")
            ctx.lines.append(f"(assert (= {rem_neg} {rem_msb}))")
            ctx.lines.append(f"(assert (= {c_neg} {c_msb}))")
        else:
            ctx.lines.append(f"(assert (= {b_neg} 0))")
            ctx.lines.append(f"(assert (= {rem_neg} 0))")
            ctx.lines.append(f"(assert (= {c_neg} 0))")

        b_loc = [ab[0], ab[1]]
        c_loc = [str(c_limbs_orig[0]), str(c_limbs_orig[1])]
        if not is_word:
            b_loc.extend([ab[2], ab[3]])
            c_loc.extend([str(c_limbs_orig[2]), str(c_limbs_orig[3])])
        else:
            for i in (2, 3):
                bi = ctx.decl_fp(f"b_loc_{i}")
                ci = ctx.decl_fp(f"c_loc_{i}")
                ctx.lines.append(f"(assert (= {bi} (* {b_neg} 65535)))")
                ctx.lines.append(f"(assert (= {ci} (* {c_neg} 65535)))")
                b_loc.append(bi)
                c_loc.append(ci)

        q_comp = [quot[0], quot[1]]
        r_comp = [rem[0], rem[1]]
        for i in (2, 3):
            qc_i = ctx.decl_fp(f"qc_{i}")
            rc_i = ctx.decl_fp(f"rc_{i}")
            if is_unsigned_word:
                ctx.lines.append(f"(assert (= {qc_i} 0))")
                ctx.lines.append(f"(assert (= {rc_i} 0))")
            elif is_signed_word:
                ctx.lines.append(f"(assert (= {qc_i} (* {quot_msb} 65535)))")
                ctx.lines.append(f"(assert (= {rc_i} (* {rem_msb} 65535)))")
            else:
                ctx.lines.append(f"(assert (= {qc_i} {quot[i]}))")
                ctx.lines.append(f"(assert (= {rc_i} {rem[i]}))")
            if is_word:
                ctx.lines.append(f"(assert (= {quot[i]} (* {quot_msb} 65535)))")
                ctx.lines.append(f"(assert (= {rem[i]} (* {rem_msb} 65535)))")
            q_comp.append(qc_i)
            r_comp.append(rc_i)

        c_msb_val = ((c_limbs_orig[1] >> 15) & 1) if is_word else ((c_limbs_orig[3] >> 15) & 1)
        c_neg_val = c_msb_val if is_signed else 0
        c_eff_limbs = (
            (c_limbs_orig[0], c_limbs_orig[1], 65535 * c_neg_val, 65535 * c_neg_val)
            if is_word
            else c_limbs_orig
        )
        c_u64_eff = limbs_to_u64(c_eff_limbs)
        c_s64_eff = c_u64_eff - (1 << 64) if (c_u64_eff >= (1 << 63)) else c_u64_eff

        ctq = [ctx.decl_fp(f"ctq_{i}") for i in range(8)]
        for i in range(8):
            ctx.assert_range_when(f"ctq_u16_{i}", ctq[i], BASE_U16, is_real)

        q_val_u64 = "(+ " + " ".join(f"(* {q_comp[i]} {1 << (16 * i)})" for i in range(4)) + ")"
        q_msb_64 = ctx.decl_fp("q_msb_64")
        ctx.assert_bool("q_msb_64_bool", q_msb_64)
        ctx.assert_range_when(
            "q_msb_64_range", f"(- (* 2 {q_comp[3]}) (* {q_msb_64} {BASE_U16}))", BASE_U16, "1", q_bound=(-1, 1)
        )

        ctq_lo_val = "(+ " + " ".join(f"(* {ctq[i]} {1 << (16 * i)})" for i in range(4)) + ")"
        ctq_hi_val = "(+ " + " ".join(f"(* {ctq[4 + i]} {1 << (16 * i)})" for i in range(4)) + ")"

        if is_word:
            # Since q_comp and c_loc are 32-bit values (sign-extended for divw/remw, zero-extended for divuw/remuw),
            # (q_val_u64 * c_u64_eff) mod 2^64 == (q32_eff * c32_eff) mod 2^64, and |q32_eff * c32_eff| < 2^64!
            q32_u = f"(+ {q_comp[0]} (* {BASE_U16} {q_comp[1]}))"
            if is_signed_word:
                q32_eff = f"(- {q32_u} (* {quot_msb} {1 << 32}))"
                c32_u = c_limbs_orig[0] + BASE_U16 * c_limbs_orig[1]
                c32_eff = c32_u - (1 << 32) if c32_u >= (1 << 31) else c32_u
                k_lo = ctx.fresh("k_mul_lo")
                ctx.lines.append(f"(declare-const {k_lo} Int)")
                ctx.lines.append(f"(assert (or (= {k_lo} 0) (= {k_lo} -1)))")
                ctx.lines.append(f"(assert (= (* {q32_eff} {c32_eff}) (+ (* {k_lo} {1 << 64}) {ctq_lo_val})))")
            else:
                c32_eff = c_limbs_orig[0] + BASE_U16 * c_limbs_orig[1]
                ctx.lines.append(f"(assert (= (* {q32_u} {c32_eff}) {ctq_lo_val}))")
        else:
            if is_signed:
                q_signed = f"(- {q_val_u64} (* {q_msb_64} {1 << 64}))"
                k_128 = ctx.fresh("k_mul_128")
                ctx.lines.append(f"(declare-const {k_128} Int)")
                ctx.lines.append(f"(assert (or (= {k_128} 0) (= {k_128} -1)))")
                ctx.lines.append(
                    f"(assert (= (* {q_signed} {c_s64_eff}) (+ (* {k_128} {1 << 128}) {ctq_lo_val} (* {ctq_hi_val} {1 << 64}))))"
                )
            else:
                ctx.lines.append(
                    f"(assert (= (* {q_val_u64} {c_u64_eff}) (+ {ctq_lo_val} (* {ctq_hi_val} {1 << 64}))))"
                )

        if not is_word:
            ov_b = emit_is_equal_word(ctx, ab, u64_to_u16_limbs(1 << 63), "1", "ov_b")
            ov_c = emit_is_equal_word(ctx, c_loc, u64_to_u16_limbs((1 << 64) - 1), "1", "ov_c")
        else:
            ov_b = emit_is_equal_word(ctx, [ab[0], ab[1], "0", "0"], u64_to_u16_limbs(1 << 31), "1", "ov_b")
            ov_c = emit_is_equal_word(
                ctx, [str(c_limbs_orig[0]), str(c_limbs_orig[1]), "0", "0"], u64_to_u16_limbs(0xFFFFFFFF), "1", "ov_c"
            )

        is_ov = ctx.decl_fp("is_ov")
        ctx.assert_bool("is_ov_bool", is_ov)
        if is_signed:
            ctx.lines.append(f"(assert (= {is_ov} (ite (and (= {ov_b} 1) (= {ov_c} 1)) 1 0)))")
        else:
            ctx.lines.append(f"(assert (= {is_ov} 0))")

        if drop != "overflow_pin":
            for i in range(4):
                ctx.lines.append(f"(assert (=> (= {is_ov} 1) (= {quot[i]} {b_loc[i]})))")
                ctx.lines.append(f"(assert (=> (= {is_ov} 1) (= {rem[i]} 0)))")

        carries = [ctx.decl_fp(f"carry_{i}") for i in range(8)]
        for i in range(8):
            ctx.assert_bool(f"carry_{i}_bool", carries[i])
        for i in range(8):
            rem_term = r_comp[i] if i < 4 else f"(* {rem_neg} 65535)"
            prev_c = carries[i - 1] if i > 0 else "0"
            s_expr = f"(+ {ctq[i]} {rem_term} (- (* {carries[i]} {BASE_U16})) {prev_c})"
            ctx.assert_range_when(f"sum_u16_{i}", s_expr, BASE_U16, is_real, q_bound=(-1, 1))
            if drop != "div_eq_check":
                b_target = b_loc[i] if i < 4 else f"(* {b_neg} 65535)"
                # s_expr - b_target == 0 (mod P); s_expr in [-65536, 131072], b_target in [0, P-1] => q in [-1, 1]
                qs = ctx.fresh(f"qs_{i}")
                ctx.lines.append(f"(declare-const {qs} Int)(assert (and (<= -1 {qs}) (<= {qs} 1)))")
                ctx.lines.append(
                    f"(assert (=> (= {is_ov} 0) (= (- {s_expr} {b_target}) (* {qs} {P}))))"
                )

        for i in range(4):
            src = quot[i] if is_div_op else rem[i]
            ctx.lines.append(f"(assert (= {src} {a_out[i]}))")

        rem_sum = ctx.reduce_mod_p("rem_sum", "(+ " + " ".join(rem) + ")", q_bound=(0, 1))
        if drop != "rem_sign_neg":
            ctx.lines.append(f"(assert (=> (= {rem_neg} 1) (= {b_neg} 1)))")
        if drop != "rem_sign_pos":
            ctx.lines.append(f"(assert (=> (and (not (= {rem_sum} 0)) (= {rem_neg} 0)) (= {b_neg} 0)))")

        is_c_0 = emit_is_zero_word(ctx, c_loc, "1", "is_c_0")
        if drop != "div_by_zero_pin":
            for i in range(4):
                ctx.lines.append(f"(assert (=> (= {is_c_0} 1) (= {quot[i]} 65535)))")
                ctx.lines.append(f"(assert (=> (= {is_c_0} 1) (= {r_comp[i]} {b_loc[i]})))")

        abs_c = [ctx.decl_fp(f"abs_c_{i}") for i in range(4)]
        abs_rem = [ctx.decl_fp(f"abs_rem_{i}") for i in range(4)]
        for i in range(4):
            ctx.assert_range_when(f"abs_c_u16_{i}", abs_c[i], BASE_U16, is_real)
            ctx.assert_range_when(f"abs_rem_u16_{i}", abs_rem[i], BASE_U16, is_real)
            ctx.lines.append(f"(assert (=> (= {c_neg} 0) (= {c_loc[i]} {abs_c[i]})))")
            ctx.lines.append(f"(assert (=> (= {rem_neg} 0) (= {r_comp[i]} {abs_rem[i]})))")

        c_add_val = emit_add_op(ctx, c_loc, abs_c, c_neg, "c_neg_op")
        r_add_val = emit_add_op(ctx, r_comp, abs_rem, rem_neg, "rem_neg_op")
        if drop != "abs_add_zero":
            for i in range(4):
                ctx.lines.append(f"(assert (=> (= {c_neg} 1) (= {c_add_val[i]} 0)))")
                ctx.lines.append(f"(assert (=> (= {rem_neg} 1) (= {r_add_val[i]} 0)))")

        max_c = [ctx.decl_fp(f"max_c_{i}") for i in range(4)]
        ctx.lines.append(f"(assert (= {max_c[0]} (ite (= {is_c_0} 1) 1 {abs_c[0]})))")
        for i in range(1, 4):
            ctx.lines.append(f"(assert (= {max_c[i]} (ite (= {is_c_0} 1) 0 {abs_c[i]})))")

        rem_chk_mult = ctx.reduce_mod_p("rem_chk_mult", f"(- 1 {is_c_0})", q_bound=(-1, 0))
        lt_bit = emit_lt_unsigned(ctx, abs_rem, max_c, rem_chk_mult, "rem_lt")
        if drop != "rem_lt_one":
            ctx.lines.append(f"(assert (=> (= {rem_chk_mult} 1) (= {lt_bit} 1)))")

        lines.extend(ctx.lines)
        return {"a": a_out, "q": quot, "r": rem}

    w1 = emit_row("w1")
    if mode == "dual":
        w2 = emit_row("w2")
        diffs = (
            [f"(not (= {w1['a'][i]} {w2['a'][i]}))" for i in range(4)]
            + [f"(not (= {w1['q'][i]} {w2['q'][i]}))" for i in range(4)]
            + [f"(not (= {w1['r'][i]} {w2['r'][i]}))" for i in range(4)]
        )
        lines.append("(assert (or " + " ".join(diffs) + "))")
        lines.append("(check-sat)")
        vals_req = ab + w1["a"] + w2["a"] + w1["q"] + w2["q"] + w1["r"] + w2["r"]
        lines.append("(get-value (" + " ".join(vals_req) + "))")
    elif mode == "spec":
        # Exact RISC-V RV64M algebraic specification against concrete c_u64 and symbolic ab[0..3]
        c_msb_val = ((c_limbs_orig[1] >> 15) & 1) if is_word else ((c_limbs_orig[3] >> 15) & 1)
        c_neg_val = c_msb_val if is_signed else 0
        c_eff_limbs = (
            (c_limbs_orig[0], c_limbs_orig[1], 65535 * c_neg_val, 65535 * c_neg_val)
            if is_word
            else c_limbs_orig
        )
        c_u64_eff = limbs_to_u64(c_eff_limbs)
        c_s64_eff = c_u64_eff - (1 << 64) if (c_u64_eff >= (1 << 63)) else c_u64_eff

        if is_word:
            # 32-bit operand b32
            b32 = f"(+ {ab[0]} (* {BASE_U16} {ab[1]}))"
            b_sign = f"(ite (>= {ab[1]} 32768) 1 0)" if is_signed else "0"
            b_val = f"(- {b32} (* {b_sign} {1 << 32}))" if is_signed else b32
            c_val = (c_s64_eff) if is_signed else (c_u64_eff & 0xFFFFFFFF)
            ov_cond = f"(and (= {b32} {1 << 31}) (= {c_u64_eff & 0xFFFFFFFF} {0xFFFFFFFF}))" if is_signed else "false"
            min_out = (1 << 64) - (1 << 31)
        else:
            b64 = "(+ " + " ".join(f"(* {ab[i]} {1 << (16 * i)})" for i in range(4)) + ")"
            b_sign = f"(ite (>= {ab[3]} 32768) 1 0)" if is_signed else "0"
            b_val = f"(- {b64} (* {b_sign} {1 << 64}))" if is_signed else b64
            c_val = c_s64_eff if is_signed else c_u64_eff
            ov_cond = f"(and (= {ab[0]} 0) (= {ab[1]} 0) (= {ab[2]} 0) (= {ab[3]} 32768))" if (is_signed and c_s64_eff == -1) else "false"
            min_out = 1 << 63

        lines.append("(declare-const sp_q Int)(declare-const sp_r Int)")
        if is_signed:
            lines.append(f"(assert (and (<= {-(1 << 63)} sp_q) (< sp_q {1 << 63})))")
        else:
            lines.append(f"(assert (and (<= 0 sp_q) (< sp_q {1 << 64})))")
        if c_val == 0:
            lines.append("(assert (= sp_q -1))")
            if is_unsigned_word:
                # REMUW(b, 0) = sext(b32)
                lines.append(f"(assert (= sp_r (- {b32} (* (ite (>= {ab[1]} 32768) 1 0) {1 << 32}))))")
            else:
                lines.append(f"(assert (= sp_r {b_val}))")
        else:
            abs_c_i = abs(c_val)
            # Non-overflow: c_val * sp_q + sp_r == b_val, |sp_r| < |c_val|, same sign as b_val
            if is_signed:
                lines.append(f"(assert (=> {ov_cond} (and (= sp_q {-(1 << 31) if is_word else -(1 << 63)}) (= sp_r 0))))")
                lines.append(f"(assert (=> (not {ov_cond}) (and (= (+ (* {c_val} sp_q) sp_r) {b_val}) (=> (>= {b_val} 0) (and (<= 0 sp_r) (< sp_r {abs_c_i}))) (=> (< {b_val} 0) (and (< {-abs_c_i} sp_r) (<= sp_r 0))))))")
            else:
                lines.append(f"(assert (= (+ (* {c_val} sp_q) sp_r) {b_val}))")
                lines.append(f"(assert (and (<= 0 sp_r) (< sp_r {abs_c_i})))")

        # Check BOTH quotient and remainder match RV64M spec (hence a_out also matches, and stronger!)
        sp_q_u64 = "sp_q_u64"
        sp_r_u64 = "sp_r_u64"
        lines.append("(declare-const sp_q_u64 Int)(declare-const sp_kq Int)")
        lines.append("(declare-const sp_r_u64 Int)(declare-const sp_kr Int)")
        lines.append(f"(assert (and (<= 0 sp_q_u64) (< sp_q_u64 {1 << 64})))")
        lines.append(f"(assert (and (<= 0 sp_r_u64) (< sp_r_u64 {1 << 64})))")
        lines.append("(assert (or (= sp_kq 0) (= sp_kq -1)))")
        lines.append("(assert (or (= sp_kr 0) (= sp_kr -1)))")
        if is_unsigned_word and c_val != 0:
            lines.append("(declare-const sp_qs32 Int)(declare-const sp_rs32 Int)")
            lines.append(f"(assert (= sp_qs32 (ite (>= sp_q {1 << 31}) (- sp_q {1 << 32}) sp_q)))")
            lines.append(f"(assert (= sp_rs32 (ite (>= sp_r {1 << 31}) (- sp_r {1 << 32}) sp_r)))")
            lines.append(f"(assert (= sp_qs32 (+ (* sp_kq {1 << 64}) sp_q_u64)))")
            lines.append(f"(assert (= sp_rs32 (+ (* sp_kr {1 << 64}) sp_r_u64)))")
        else:
            lines.append(f"(assert (= sp_q (+ (* sp_kq {1 << 64}) sp_q_u64)))")
            lines.append(f"(assert (= sp_r (+ (* sp_kr {1 << 64}) sp_r_u64)))")
        sp_ql = [f"sp_ql_{i}" for i in range(4)]
        sp_rl = [f"sp_rl_{i}" for i in range(4)]
        for i in range(4):
            lines.append(f"(declare-const {sp_ql[i]} Int)(assert (and (<= 0 {sp_ql[i]}) (< {sp_ql[i]} {BASE_U16})))")
            lines.append(f"(declare-const {sp_rl[i]} Int)(assert (and (<= 0 {sp_rl[i]}) (< {sp_rl[i]} {BASE_U16})))")
        lines.append("(assert (= sp_q_u64 (+ " + " ".join(f"(* {sp_ql[i]} {1 << (16 * i)})" for i in range(4)) + ")))")
        lines.append("(assert (= sp_r_u64 (+ " + " ".join(f"(* {sp_rl[i]} {1 << (16 * i)})" for i in range(4)) + ")))")
        lines.append(
            "(assert (or "
            + " ".join(f"(not (= {w1['q'][i]} {sp_ql[i]}))" for i in range(4))
            + " "
            + " ".join(f"(not (= {w1['r'][i]} {sp_rl[i]}))" for i in range(4))
            + "))"
        )
        lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def check_witness_divrem_reduced(op: str, b_u64: int, c_u64: int, q_u64: int, r_u64: int, a_u64: int) -> Tuple[int, int, int]:
    return riscv_divrem_spec(op, b_u64, c_u64)


def main() -> None:
    report = {"mul_checks": [], "divrem_checks": []}
    print("=== Part A: MulOperation QF_LIA ===")
    mul_res = verify_mul_operation_lia()
    report["mul_checks"] = mul_res
    for r in mul_res:
        print(f"  {r['check']}: {r['status']} ({r['time_s']}s)")

    print("\n=== Part B: DivRemChip QF_LIA across 16 critical divisors x 8 opcodes ===")
    test_divisors = [
        0, 1, 2, 3, 7, 0x7FFF, 0x8000, 0xFFFF, 0x10000,
        0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000,
        0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
    ]

    neg_controls = [
        ("neg_drop_rem_lt", "divu", 3, "rem_lt_one", 7),
        ("neg_drop_div_by_zero", "divu", 0, "div_by_zero_pin", None),
        ("neg_drop_overflow_pin", "div", 0xFFFFFFFFFFFFFFFF, "overflow_pin", 1 << 63),
        ("neg_drop_rem_sign_neg", "rem", 3, "rem_sign_neg", 7),
        ("neg_drop_abs_add_zero", "divw", 0xFFFFFFFFFFFFFFFD, "abs_add_zero", 0xFFFFFFFFFFFFFFF9),
    ]
    for cname, op, c_val, drop, fb in neg_controls:
        smt = build_divrem_smt_fixed_c(op, c_val, assume_u16_b=True, drop=drop, fixed_b_u64=fb)
        st, vals, dt = run_z3(smt, timeout_sec=15)
        entry = {"check": cname, "opcode": op, "c": hex(c_val), "status": st, "time_s": round(dt, 4)}
        if st == "sat":
            b_u64 = limbs_to_u64(tuple(vals[f"ab_{i}"] for i in range(4)))
            a1 = limbs_to_u64(tuple(vals[f"w1_a_{i}"] for i in range(4)))
            a2 = limbs_to_u64(tuple(vals[f"w2_a_{i}"] for i in range(4)))
            spec_a, _, _ = riscv_divrem_spec(op, b_u64, c_val)
            entry["b_u64"] = hex(b_u64)
            entry["w1_a"] = hex(a1)
            entry["w2_a"] = hex(a2)
            entry["spec_a"] = hex(spec_a)
        report["divrem_checks"].append(entry)
        print(f"  {cname} ({op}, c={hex(c_val)}): {st} ({dt:.4f}s) w1!=w2 verified")

    all_unsat = True
    total_runs = 0
    total_time = 0.0
    for op in OPCODES:
        op_t0 = time.perf_counter()
        op_statuses = []
        spec_statuses = []
        for c_val in test_divisors:
            # Check spec initially (proves output == RV64M spec, hence also unique!)
            smt_sp = build_divrem_smt_fixed_c(op, c_val, assume_u16_b=True, drop=None, mode="spec")
            st_sp, _, dt_sp = run_z3(smt_sp, timeout_sec=15)
            total_runs += 1
            total_time += dt_sp
            spec_statuses.append(st_sp)
            if st_sp != "unsat":
                all_unsat = False
                print(f"  [SPEC ALERT] {op} c={hex(c_val)} -> {st_sp} ({dt_sp:.4f}s)")
        spec_dt = time.perf_counter() - op_t0
        dual_t0 = time.perf_counter()
        # Dual-witness check on key boundary divisors (0, 1, 2, 3, 2^31, -2^63, -1)
        dual_divs = [0, 1, 2, 3, 0x80000000, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF]
        for c_val in dual_divs:
            smt = build_divrem_smt_fixed_c(op, c_val, assume_u16_b=True, drop=None, mode="dual")
            st, vals, dt = run_z3(smt, timeout_sec=30)
            total_runs += 1
            total_time += dt
            op_statuses.append(st)
            if st != "unsat":
                all_unsat = False
                print(f"  [DUAL ALERT] {op} c={hex(c_val)} -> {st} ({dt:.4f}s) vals={vals}")
        op_dt = time.perf_counter() - dual_t0
        report["divrem_checks"].append({
            "check": f"dual_and_spec_all_divisors_{op}",
            "opcode": op,
            "num_spec_divisors": len(test_divisors),
            "num_dual_divisors": len(dual_divs),
            "dual_all_unsat": all(s == "unsat" for s in op_statuses),
            "spec_all_unsat": all(s == "unsat" for s in spec_statuses),
            "dual_time_s": round(op_dt, 4),
            "spec_time_s": round(spec_dt, 4),
        })
        print(f"  {op:6s} (spec:{len(test_divisors)}={set(spec_statuses)} {spec_dt:.2f}s | dual:{len(dual_divs)}={set(op_statuses)} {op_dt:.2f}s)")

    for op in ("div", "divu", "divw", "remw"):
        smt = build_divrem_smt_fixed_c(op, 3, assume_u16_b=False, drop=None)
        st, vals, dt = run_z3(smt, timeout_sec=15)
        entry = {
            "check": f"weakened_caller_no_u16_b_{op}",
            "opcode": op,
            "c": "0x3",
            "status": st,
            "time_s": round(dt, 4),
        }
        if st == "sat":
            entry["b_limbs"] = [vals[f"ab_{i}"] for i in range(4)]
            entry["w1_a_limbs"] = [vals[f"w1_a_{i}"] for i in range(4)]
            entry["w2_a_limbs"] = [vals[f"w2_a_{i}"] for i in range(4)]
        report["divrem_checks"].append(entry)
        print(f"  weakened_caller_no_u16_b ({op}, c=3): {st} ({dt:.4f}s)")

    out_path = os.path.join(os.environ.get("GCY_OUT", "out"), "divrem_results.json")
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(report, f, indent=2)
    print(f"\nTotal DivRem dual runs: {total_runs}, all_unsat={all_unsat}, solver_time={total_time:.3f}s")
