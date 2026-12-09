#!/usr/bin/env python3
"""Figure 1 of gcy-p90-ym-aniso-explicit-bstar-v1-r3.1 (static SVG, pure stdlib, deterministic).

Left panel: Shen's b*(n) (D_3 CITED; n >= 4 CONJECTURED reconstruction) against the certified lower bounds (Theorems 1' and 2').
Right panel: Theorem 3, the coupling bound delta under each reading of Shen's text, against this bundle's value.
Every number drawn is computed here from data/*.json and the stated formulas; nothing is typed in by hand.

Library module invoked internally via root verify.py (direct execution is refused with exit 2 per B13-R10.1).
Run from the unpacked bundle root: python3 -B -O -I -S verify.py (full replay) or python3 -B -O -I -S verify.py --quick (fast gate).
The verifier (scripts/verify_bundle.py) calls build_svg() and compares the result byte for byte with
figures/fig1-bounds.svg.
"""
if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/make_figure.py is a library module only; run 'python3 -B -O -I -S verify.py' (or '--quick') from the package root instead.\n")
    raise SystemExit(2)

import json, math, os, itertools
from fractions import Fraction as F
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data")


def shen_Dn(n):
    m = comb(n, 2)
    return 2 * (16 * m) ** 2 * (3 ** n * m) ** 2


def all_plaquette_B_degree():
    """max number of plaquettes Q != P (any orientation) whose 1-enlarged box meets that of P (3D)."""
    ori = [(0, 1), (0, 2), (1, 2)]
    def bx(v, o):
        return [(v[c] - 1, v[c] + (1 if c in o else 0) + 1) for c in range(3)]
    best = 0
    for o in ori:
        b0 = bx((0, 0, 0), o); cnt = 0
        for d in itertools.product(range(-4, 5), repeat=3):
            for o2 in ori:
                if d == (0, 0, 0) and o2 == o:
                    continue
                b1 = bx(d, o2)
                if all(a <= y and c <= x for (a, x), (c, y) in zip(b0, b1)):
                    cnt += 1
        best = max(best, cnt)
    return best


def fmt(x, k=3):
    s = f"{x:.{k}e}"
    m, e = s.split("e")
    return f"{m}e{int(e)}".replace("-", "−")


def floor_fmt(x, k):
    """decimal lower bound with k digits after the point (for values stated after >=)."""
    e = math.floor(math.log10(x))
    m = math.floor(x / 10 ** e * 10 ** k) / 10 ** k
    if m >= 10:
        m, e = m / 10, e + 1
    return f"{m:.{k}f}e{e}".replace("-", "−")


def rows_left():
    out = []
    for n in (3, 4, 5, 6):
        # headline certificates: n = 3 from the Stage 2 robust certificate (1/416), n = 4, 5, 6 from Stage 3
        fn = "stage2_cert_n3_robust.json" if n == 3 else f"stage3_cert_n{n}.json"
        with open(os.path.join(DATA, fn), encoding="utf-8") as fh:
            c = json.load(fh)
        out.append((n, F(1, 8 * shen_Dn(n)), F(c["bstar_lower"])))
    return out


def rows_right():
    with open(os.path.join(DATA, "s3b_cert_U3.json"), encoding="utf-8") as fh:
        c = json.load(fh)
    dall = all_plaquette_B_degree()
    Dall = 2 * dall ** 2 * 3993 ** 2
    p = c["part1"]
    return [
        ("Shen-literal, all plaquettes (Δ = %d)" % dall, F(1, 8 * Dall)),
        ("Shen-literal (Δ_B = %d, c = 3993)" % c["Delta_B"], F(p["shen_literal"]["delta_lower"])),
        ("Shen-literal, x ≥ 2 (c = 167)", F(p["shen_literal_x>=2"]["delta_lower"])),
        ("(eΔ_B) rooted count", F(p["eDelta"]["delta_lower"])),
        ("this bundle (ρ = %s)" % c["rho"], F(c["delta_lower"])),
    ]


def build_svg():
    W, H = 980, 420
    s = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
         f'font-family="Helvetica,Arial,sans-serif" font-size="12">',
         f'<rect width="{W}" height="{H}" fill="white"/>',
         f'<text x="{W/2:.0f}" y="24" text-anchor="middle" font-size="15" font-weight="bold">'
         f'Explicit coupling bounds in Shen\'s three theorems (log scale; larger is better; lattice only)</text>']
    # ---------------- left panel
    L, R, T, B = 70, 470, 60, 340
    lo, hi = -16, -2
    X = lambda n: L + 40 + (n - 3) * (R - L - 80) / 3
    Y = lambda v: T + (hi - math.log10(v)) * (B - T) / (hi - lo)
    s.append(f'<text x="{(L+R)/2:.0f}" y="48" text-anchor="middle" font-weight="bold">'
             f'Theorems 1 (n = 3) and 2 (n = 4, 5, 6): b*(n), bound on t = N²β</text>')
    for k in range(lo, hi + 1, 2):
        y = Y(10.0 ** k)
        s.append(f'<line x1="{L}" y1="{y:.1f}" x2="{R}" y2="{y:.1f}" stroke="#e6e6e6"/>')
        s.append(f'<text x="{L-6}" y="{y+4:.1f}" text-anchor="end" fill="#555">1e{str(k).replace("-", "−")}</text>')
    rl = rows_left()
    for n, _, _ in rl:
        s.append(f'<text x="{X(n):.1f}" y="{B+18}" text-anchor="middle" fill="#555">n = {n}</text>')
    for idx, col in ((1, "#c8742c"), (2, "#2464b4")):
        pts = " ".join(f"{X(r[0]):.1f},{Y(float(r[idx])):.1f}" for r in rl)
        s.append(f'<polyline points="{pts}" fill="none" stroke="{col}" stroke-width="2"/>')
        for r in rl:
            v = float(r[idx])
            s.append(f'<circle cx="{X(r[0]):.1f}" cy="{Y(v):.1f}" r="4" fill="{col}"/>')
            lab = ("≈ " + fmt(v, 2)) if idx == 1 else ("≥ " + floor_fmt(v, 3))
            s.append(f'<text x="{X(r[0])+7:.1f}" y="{Y(v)-7:.1f}" fill="{col}">{lab}</text>')
    s.append(f'<rect x="{L+10}" y="{B+30}" width="12" height="3" fill="#c8742c"/>'
             f'<text x="{L+28}" y="{B+35}" fill="#333">Shen baseline (D_3 CITED; n≥4 CONJECTURED reconstruction, COMPUTED)</text>')
    s.append(f'<rect x="{L+10}" y="{B+48}" width="12" height="3" fill="#2464b4"/>'
             f'<text x="{L+28}" y="{B+53}" fill="#333">certified lower bound, robust count (PROVED + COMPUTED)</text>')
    # ---------------- right panel
    L2, R2 = 560, 950
    lo2, hi2 = -16, -3
    XX = lambda v: L2 + (math.log10(v) - lo2) * (R2 - L2) / (hi2 - lo2)
    s.append(f'<text x="{(L2+R2)/2-60:.0f}" y="48" text-anchor="middle" font-weight="bold">'
             f'Theorem 3 (staggered 3D): δ, bound on N²·max(β_b, β_c)</text>')
    for k in range(lo2, hi2 + 1):
        x = XX(10.0 ** k)
        s.append(f'<line x1="{x:.1f}" y1="{T}" x2="{x:.1f}" y2="{B}" stroke="#e6e6e6"/>')
        if k % 2 == 0:
            s.append(f'<text x="{x:.1f}" y="{B+18}" text-anchor="middle" fill="#555">1e{str(k).replace("-", "−")}</text>')
    rr = rows_right()
    bh = (B - T) / len(rr)
    for i, (lab, v) in enumerate(rr):
        y = T + i * bh + 8
        col = "#2464b4" if i == len(rr) - 1 else "#c8742c"
        s.append(f'<rect x="{L2}" y="{y:.1f}" width="{XX(float(v))-L2:.1f}" height="{bh-22:.1f}" fill="{col}" opacity="0.85"/>')
        val = (f"δ ≥ {v.numerator}/{v.denominator} ≈ {fmt(float(v), 2)}" if i == len(rr) - 1 else f"δ ≈ {fmt(float(v), 2)}")
        s.append(f'<text x="{L2+4}" y="{y-2:.1f}" fill="#333">{lab}: {val}</text>')
    s.append(f'<text x="{L2}" y="{B+40}" fill="#333">orange: COMPUTED from readings of Shen\'s terse text</text>')
    s.append(f'<text x="{L2}" y="{B+56}" fill="#333">blue: PROVED + COMPUTED here (hat-box link count)</text>')
    s.append('</svg>')
    return "\n".join(s) + "\n"
