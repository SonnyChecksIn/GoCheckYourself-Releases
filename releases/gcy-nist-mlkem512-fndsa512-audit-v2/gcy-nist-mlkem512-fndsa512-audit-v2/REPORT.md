# Certified Zero-Float Audit of NIST FIPS 203 ML-KEM-512 & Falcon / Draft FIPS 206 FN-DSA-512 (v2)

**Author:** Sonny (Go Check Yourself)
**Archive Version:** `gcy-nist-mlkem512-fndsa512-audit-v2`
**Evidence Roles:** `[COMPUTED]` (deterministic Python/`FLINT`/`Fraction` replay in `scripts/verify_bundle.py`, `13/13` negative controls), `[PROVED]` (zero-Mathlib Lean `4.34.1` `VerifyAll.lean` checking involutions, scaled `D_min`, Burnside counts, `N=16` NTRU identity, and Core-SVP decimal products), `[CITED]` (NIST FIPS 203 final; Falcon specification v1.2 / NIST FIPS 206 in development; BDGL16 `0.292b`, Laarhoven 2016 `0.265b`, Chailloux–Loyer 2021 `0.257b`, heuristic `0.250b`).

## Executive Summary

1. **FIPS 203 `ML-KEM-512` Orbit & `CBD_3` Tail Closure (`[COMPUTED]`):**
   - Exact Burnside enumeration gives `(1, 1, 65, 2667, 83392)` orbits for $t=0..4$, partitioning all `8,128` two-slot pairs into `62` orbits of size `128` plus `3` order-`2` stabilizer orbits (`{1, 127}`, `{1, 129}`, `{1, 255}`).
   - $D_{\min} = \lceil 33 \ln(2) \cdot 3329^2 / (12 \pi^2) \rceil = 2{,}140{,}356$ certifies $\beta < 2^{-33}$ and $\log_2(p_{\mathrm{sq}}) = -65.396042$.

2. **Exact `1024`-Product `ML-KEM-512` Two-Bit i.i.d. Union Bound (`[COMPUTED]`):**
   - Exact `du=10` moments: $\mathbb{E}[\Delta u_{10}] = 2/3329$, $\mathbb{E}[\Delta u_{10}^2] = 3076/3329$, $\mathrm{Var}(\Delta u_{10}) = 10240000/11082241$.
   - Under the stated i.i.d. per-coefficient model, enumerating all $3{,}329$ residues gives:
     - **Bit 0 (`[833, 2496]`):** $\log_2 p_0 = -147.13583701$, union bound $\log_2(256\, p_0) = -139.13583701$.
     - **Bit 1 (`[832, 2496]`):** $\log_2 p_1 = -146.94271632$, union bound $\log_2(256\, p_1) = -138.94271632$.
     - **Uniform message bit (`(p_0 + p_1)/2`):** $\log_2 p_{\mathrm{avg}} = -147.03604766$, union bound $\log_2(256\, p_{\mathrm{avg}}) = -139.03604766 < -139$ (FIPS 203 Table 1 `[CITED]`: $2^{-138.8}$).
   - Pure-stdlib Chernoff/MGF proof at worst-case threshold `832` proves $\mathrm{DFR}_{256} < 2^{-133}$.

3. **Falcon / Draft FIPS 206 `FN-DSA-512` Exact NTRU & Eq. (3.28) Witness (`[COMPUTED]`):**
   - Explicit $N=512, q=12289$ witness $(f, g, F, G)$ satisfies $fG - gF = 12289 \pmod{X^{512}+1}$ AND both Falcon Eq. (3.28) Gram–Schmidt bounds ($1.17^2 q = 16822.4121$):
     - $\|b_0\|_2^2 = \|(g,-f)\|_2^2 = 16{,}346 \le 16822.4121$,
     - $\|b_1^*\|_2^2 \le \|(G,-F) - (k_{\mathrm{proj}}/10^6)(g,-f)\|_2^2 = 15953.7891\dots \le 16822.4121$, verified in pure exact integer arithmetic via stored projection vector $k_{\mathrm{proj}} \in \mathbb{Z}^{512}$ ($D_{\mathrm{proj}} = 10^6$).
   - Pure-integer Bareiss elimination on an accompanying $N=16$ ($\dim=32$) basis proves $\det(B B^T) = 12289^{32}$.

4. **Exact-Rational Core-SVP Table (`[COMPUTED]` under `[CITED]` GSA & Sieving Constants):**
   All four decimal columns are verified in exact scaled integers (zero floats) and certified feasible at $b_{\mathrm{opt}}$ and strictly infeasible at $b_{\mathrm{opt}} - 1$ across all dimensions (`m` or `d`):

   | Attack Target | `b_opt` | Witness Dim | Classical `0.292 b` | Quantum `0.265 b` | Quantum `0.257 b` | Floor `0.250 b` |
   |---|---:|---|---:|---:|---:|---:|
   | `ML-KEM-512` Key-Recovery Primal USVP | `406` | `d=999` (`m=486`) | `118.5520` | `107.5900` | `104.3420` | `101.5000` |
   | `ML-KEM-512` Ciphertext Primal USVP (`e1+du10`) | `414` | `d=992` (`m=479`) | `120.8880` | `109.7100` | `106.3980` | `103.5000` |
   | `FN-DSA-512` Key-Recovery Primal USVP | `483` | `d=1021` (`m=508`) | `141.0360` | `127.9950` | `124.1310` | `120.7500` |
   | `FN-DSA-512` Signature-Bound Approx-SVP (SIS model) | `415` | `d=1024` | `121.1800` | `109.9750` | `106.6550` | `103.7500` |
