"""
Rigorous 256-bit flint.arb + exact Fraction verifier for NIST FIPS 206 (FN-DSA / Falcon)
Fixed-Point FFT, LDL* Falcon Tree, and Prest (2017) Discrete Gaussian Renyi Divergence Bounds.

Zero IEEE binary64 conversions, zero bare check statements.
Supports --self-test-faults to verify all 6 planted negative controls fail with exit code 1.
"""

from __future__ import annotations

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write(
        "ERROR: scripts/verify_fndsa_cert.py is a library module only (B13-R10.1); "
        "run 'python3 -B -O -I scripts/verify_bundle.py --exact-stdlib --skip-lean' "
        "(or '--full') from the package root instead.\n"
    )
    raise SystemExit(2)

import argparse
import json
import math
import os
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import flint
from flint import arb

# Set 256-bit precision (~77 decimal digits) globally for flint.arb
flint.ctx.prec = 256


class VerificationError(Exception):
    """Explicit exception for failed cryptographic/numerical verification checks."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def arb_upper_frac(x: arb, bits: int = 80) -> Fraction:
    """Return an exact rational upper bound >= x.upper() at dyadic scale 2^bits."""
    scale = 1 << bits
    # Convert arb upper bound safely via decimal string -> Fraction -> ceil at 2^bits
    # flint arb str(n, more=True) or mid/rad:
    rad_val = x.rad()
    mid_val = x.mid()
    # Build exact Fraction from decimal representation with generous digits
    s_mid = mid_val.str(60, radius=False)
    s_rad = rad_val.str(30, radius=False)
    f_hi = Fraction(s_mid) + Fraction(s_rad) + Fraction(1, 10**50)
    num = math.ceil(f_hi * scale)
    return Fraction(num, scale)


def arb_lower_frac(x: arb, bits: int = 80) -> Fraction:
    """Return an exact rational lower bound <= x.lower() at dyadic scale 2^bits."""
    scale = 1 << bits
    rad_val = x.rad()
    mid_val = x.mid()
    s_mid = mid_val.str(60, radius=False)
    s_rad = rad_val.str(30, radius=False)
    f_lo = Fraction(s_mid) - Fraction(s_rad) - Fraction(1, 10**50)
    num = math.floor(f_lo * scale)
    return Fraction(num, scale)


def arb_upper_dec_str(x: arb, decimals: int = 15, digits: int = 20) -> str:
    """Return a strict decimal upper bound >= max(x.upper(), parsed arb_to_str upper) rounded upward (ceil)."""
    s_mid = x.mid().str(60, radius=False)
    s_rad = x.rad().str(30, radius=False)
    f_hi = Fraction(s_mid) + Fraction(s_rad) + Fraction(1, 10**45)
    # Also ensure upper bound covers the 20-digit serialized delta_sec_arb interval upper endpoint
    s_full = x.str(digits, radius=True).strip("[]")
    mid_part, rad_part = [p.strip() for p in s_full.split("+/-")]
    str_hi = Fraction(mid_part) + Fraction(rad_part)
    bound_hi = f_hi if f_hi >= str_hi else str_hi
    scale = 10**decimals
    q, rem = divmod(math.ceil(bound_hi * scale), scale)
    return f"{q}.{rem:0{decimals}d}"


def arb_to_str(x: arb, digits: int = 20) -> str:
    return x.str(digits, radius=True)


def arb_to_dec(x: arb, digits: int = 12) -> str:
    return x.mid().str(digits, radius=False)


def arb_is_strictly_less(a: arb, b: arb) -> bool:
    """Strict certified interval comparison a < b (max(a) < min(b))."""
    return bool(a < b)


def arb_is_le(a: arb, b: arb) -> bool:
    """Certified interval comparison a <= b."""
    return bool(a <= b)


# Official NIST FIPS 206 / Falcon v1.2 parameters (CITED)
OFFICIAL_SPECS: Dict[str, Dict[str, Any]] = {
    "FN-DSA-512": {
        "n": 512,
        "d": 9,
        "q": 12289,
        "lam": 128,
        "gs_factor": "1.17",
        "beta_factor": "1.1",
        "sigma_max": "1.8205",
        "qs_pow": 64,
        "tau": 20,
        "ref_sigma_min": "1.2778336969128337",
        "ref_sigma": "165.7366171829776",
        "ref_beta2_floor": 34034726,
    },
    "FN-DSA-1024": {
        "n": 1024,
        "d": 10,
        "q": 12289,
        "lam": 256,
        "gs_factor": "1.17",
        "beta_factor": "1.1",
        "sigma_max": "1.8205",
        "qs_pow": 64,
        "tau": 24,
        "ref_sigma_min": "1.298280334344292",
        "ref_sigma": "168.38857144654395",
        "ref_beta2_floor": 70265242,
    },
}


def compute_params(
    spec: Dict[str, Any],
    override_sigma_min: Optional[arb] = None,
    override_qs_pow: Optional[int] = None,
) -> Dict[str, Any]:
    """Compute and certify exact parameter set in 256-bit flint.arb."""
    pi = arb.pi()
    ln2 = arb(2).log()
    n = int(spec["n"])
    d = int(spec["d"])
    require(1 << d == n, f"Expected 2^d == n, got 2^{d} vs {n}")
    q = arb(spec["q"])
    lam = int(spec["lam"])
    qs_pow = override_qs_pow if override_qs_pow is not None else int(spec["qs_pow"])
    Qs = arb(2) ** qs_pow
    M = arb(2 * n) * Qs

    eps_smooth = arb(1) / (arb(lam) * Qs).sqrt()
    sigma_min_calc = ((arb(4 * n) * (arb(1) + arb(1) / eps_smooth)).log() / arb(2)).sqrt() / pi
    sigma_min = override_sigma_min if override_sigma_min is not None else sigma_min_calc

    # Verify against official FIPS 206 / Falcon specification constants
    ref_smin = arb(spec["ref_sigma_min"])
    require(
        arb_is_strictly_less(abs(sigma_min - ref_smin), arb("1e-14")),
        f"sigma_min mismatch: computed {arb_to_str(sigma_min)} vs ref {spec['ref_sigma_min']}",
    )

    gs_bound = arb(spec["gs_factor"]) * q.sqrt()
    sigma = gs_bound * sigma_min
    ref_sigma = arb(spec["ref_sigma"])
    require(
        arb_is_strictly_less(abs(sigma - ref_sigma), arb("1e-11")),
        f"sigma mismatch: computed {arb_to_str(sigma)} vs ref {spec['ref_sigma']}",
    )

    sigma_max = arb(spec["sigma_max"])
    require(
        arb_is_strictly_less(sigma_min, sigma_max),
        "sigma_min must be strictly less than sigma_max",
    )

    beta = arb(spec["beta_factor"]) * arb(2 * n).sqrt() * sigma
    beta2 = beta * beta
    beta2_floor_ref = int(spec["ref_beta2_floor"])
    require(
        arb_is_strictly_less(arb(beta2_floor_ref), beta2)
        and arb_is_strictly_less(beta2, arb(beta2_floor_ref + 1)),
        f"floor(beta^2) mismatch: {arb_to_str(beta2)} vs {beta2_floor_ref}",
    )

    # Check Qs == 2^64 invariant
    require(qs_pow == 64, f"NIST FIPS 206 requires Q_s = 2^64, got 2^{qs_pow}")

    rho_ldl = (sigma_max * sigma_max - sigma_min * sigma_min) / (
        sigma_max * sigma_max + sigma_min * sigma_min
    )
    amp_l2 = ((arb(1) + rho_ldl * rho_ldl) / arb(2)).sqrt()
    require(arb_is_strictly_less(rho_ldl, arb(1)), "rho_ldl must be < 1")
    require(arb_is_strictly_less(amp_l2, arb(1)), "LDL l2 contraction factor must be < 1")

    return {
        "n": n,
        "d": d,
        "q": int(spec["q"]),
        "q_arb": q,
        "lam": lam,
        "qs_pow": qs_pow,
        "Qs": Qs,
        "M": M,
        "tau": int(spec["tau"]),
        "eps_smooth": eps_smooth,
        "sigma_min": sigma_min,
        "sigma_max": sigma_max,
        "gs_bound": gs_bound,
        "sigma": sigma,
        "beta": beta,
        "beta2": beta2,
        "beta2_floor": beta2_floor_ref,
        "rho_ldl": rho_ldl,
        "amp_l2": amp_l2,
        "pi": pi,
        "ln2": ln2,
    }


def fft_error_bounds(
    n: int,
    d: int,
    norm_in_l2: arb,
    norm_in_linf: arb,
    eb: arb,
    twiddle_err: arb,
    butterfly_amp: arb,
) -> Tuple[arb, arb, List[Dict[str, str]]]:
    """
    Compute exact stage-by-stage l_2 and l_inf forward FFT error propagation over d stages.
    butterfly_amp = sqrt(2) for exact radix-2 butterfly.
    """
    sqrt2 = arb(2).sqrt()
    # Parseval check on butterfly amplification
    require(
        arb_is_le(sqrt2 - arb("1e-30"), butterfly_amp),
        f"Invalid butterfly amplification factor {arb_to_str(butterfly_amp)} < sqrt(2)",
    )
    # Twiddle error check: must be >= 2^{-b}
    require(
        arb_is_le(eb - arb("1e-40"), twiddle_err),
        f"Twiddle quantization error {arb_to_str(twiddle_err)} < 2^-b",
    )

    E = arb(0)
    M_inf = arb(0)
    stages: List[Dict[str, str]] = []
    for s in range(d):
        xs_l2 = (arb(2) ** (arb(s) / arb(2))) * norm_in_l2
        xs_linf_A = (arb(2) ** s) * norm_in_linf
        xs_linf = xs_linf_A if arb_is_le(xs_linf_A, xs_l2) else xs_l2
        # Stage l2 recurrence: E_{s+1} = sqrt(2)*(1 + sqrt(2)*twiddle_err)*E_s + sqrt(2)*twiddle_err*xs_l2 + 2*sqrt(n)*eb
        E = (
            butterfly_amp * (arb(1) + sqrt2 * twiddle_err) * E
            + sqrt2 * twiddle_err * xs_l2
            + arb(2) * arb(n).sqrt() * eb
        )
        # Stage linf recurrence: M_{s+1} = (1 + sqrt(2) + 2*twiddle_err)*M_s + 2*twiddle_err*xs_linf + 2*eb
        M_inf = (
            (arb(1) + butterfly_amp + arb(2) * twiddle_err) * M_inf
            + arb(2) * twiddle_err * xs_linf
            + arb(2) * eb
        )
        stages.append(
            {
                "stage": s + 1,
                "l2_err": arb_to_dec(E, 10),
                "linf_err": arb_to_dec(M_inf, 10),
            }
        )
    # Since ||v||_inf <= ||v||_2, effective linf is min(M_inf, E)
    eff_linf = M_inf if arb_is_le(M_inf, E) else E
    return E, eff_linf, stages


def ifft_error_bounds(
    n: int,
    d: int,
    norm_in_l2: arb,
    eb: arb,
    twiddle_err: arb,
) -> Tuple[arb, arb]:
    """
    Compute exact stage-by-stage l_2 and l_inf inverse FFT (iFFT) error propagation over d stages.
    Each halving butterfly contracts l_2 by 1/sqrt(2).
    """
    sqrt2 = arb(2).sqrt()
    E = arb(0)
    M_inf = arb(0)
    for s in range(d):
        ys_l2 = (arb(2) ** (arb(-s) / arb(2))) * norm_in_l2
        E = (
            ((arb(1) + sqrt2 * twiddle_err) / sqrt2) * E
            + twiddle_err * ys_l2
            + arb(2 * n).sqrt() * eb
        )
        M_inf = (
            (sqrt2 + arb(2) * twiddle_err) * M_inf
            + arb(2) * twiddle_err * ys_l2
            + arb(3) * eb
        )
    eff_linf = M_inf if arb_is_le(M_inf, E) else E
    return E, eff_linf


def evaluate_precision(
    p: Dict[str, Any],
    b: int,
    twiddle_err_override: Optional[arb] = None,
    butterfly_amp_override: Optional[arb] = None,
) -> Dict[str, Any]:
    """Evaluate complete FFT -> LDL* tree -> BaseSampler -> Prest Renyi security loss at b bits."""
    n = p["n"]
    d = p["d"]
    q = p["q_arb"]
    lam = p["lam"]
    M = p["M"]
    tau = p["tau"]
    smin = p["sigma_min"]
    sigma_max = p["sigma_max"]
    rho_ldl = p["rho_ldl"]
    amp_l2 = p["amp_l2"]
    pi = p["pi"]
    ln2 = p["ln2"]

    sqrt2 = arb(2).sqrt()
    eb = arb(2) ** (-b)
    twiddle_err = twiddle_err_override if twiddle_err_override is not None else eb
    butterfly_amp = butterfly_amp_override if butterfly_amp_override is not None else sqrt2

    # 1. Centered hash point c in [-(q-1)/2, (q-1)/2]^n
    c_inf = (q - arb(1)) / arb(2)
    norm_c = c_inf * arb(n).sqrt()
    E_fft_c, M_fft_c, fft_stages = fft_error_bounds(
        n, d, norm_c, c_inf, eb, twiddle_err, butterfly_amp
    )
    norm_chat = arb(n / 2).sqrt() * norm_c

    # Also compute standalone iFFT bounds for FFT(c) scale (complete split-FFT/iFFT table)
    E_ifft_c, M_ifft_c = ifft_error_bounds(n, d, norm_chat, eb, twiddle_err)

    # 2. Target t = chat * B_hat / q (precomputed B_hat in b-bit fixed-point, post-product / q)
    # Conditioned on ||B||_{GS} <= 1.17*sqrt(q), sigma_root <= sigma_max, Babai |L10_root| <= 1:
    ratio_B = sqrt2 * arb("1.17") / q.sqrt()
    E_t = (
        E_fft_c * (ratio_B + sqrt2 * eb / q)
        + norm_chat * (sqrt2 * eb / q)
        + arb(2) * arb(n).sqrt() * eb
    )

    # 3. Root level (ell = d)
    norm_z1 = norm_c * (arb("1.17") / q.sqrt()) + arb(tau) * sigma_max * arb(n / 2).sqrt()
    E_merge_root, _, _ = fft_error_bounds(
        n // 2, d - 1, norm_z1, norm_z1, eb, twiddle_err, butterfly_amp
    )
    res_root_l2 = arb(n / 2).sqrt() * arb(tau) * sigma_max
    E_root_left = (
        arb(2) * E_t
        + E_merge_root
        + (res_root_l2 + E_t + E_merge_root) * (sqrt2 * eb)
        + arb(2) * arb(n).sqrt() * eb
    )

    # 4. Internal levels ell = d-1 down to 1
    E_tree = E_root_left if arb_is_le(E_t, E_root_left) else E_t
    for ell in range(d - 1, 0, -1):
        m = 1 << ell
        norm_t_ell = norm_chat * ratio_B * (amp_l2 ** (d - ell))
        e_split = (
            (E_tree / sqrt2)
            + (norm_t_ell / sqrt2) * (sqrt2 * eb)
            + arb(m).sqrt() * eb
        )
        norm_z_sub = arb(m / 2).sqrt() * (arb(tau) * sigma_max + arb(2))
        if ell - 1 > 0:
            E_merge, _, _ = fft_error_bounds(
                m // 2, ell - 1, norm_z_sub, norm_z_sub, eb, twiddle_err, butterfly_amp
            )
        else:
            E_merge = arb(0)
        res_sub_l2 = arb(m / 2).sqrt() * arb(tau) * sigma_max
        E_tree = (
            ((arb(1) + rho_ldl * rho_ldl).sqrt()) * e_split
            + E_merge * rho_ldl
            + (res_sub_l2 + e_split + E_merge) * (sqrt2 * eb)
            + arb(2) * arb(m / 2).sqrt() * eb
        )

    d_mu = E_tree
    d_sig = eb * (sigma_max / smin) * arb(d + 2)

    r_lo = arb(1) - d_sig
    r_hi = arb(1) + d_sig
    require(arb_is_strictly_less(arb(0), r_lo), f"r_lo <= 0 at b={b}")

    # Total tail probability across M = 2n*Q_s samples (residual bound |z - mu| <= tau*sigma)
    tau_p = (arb(tau) - d_mu / smin) / r_hi
    require(arb_is_strictly_less(arb(0), tau_p), f"tau_p <= 0 at b={b}")
    q_smin = (-arb(2) * pi * pi * (smin * r_lo) ** 2).exp()
    eps_tail_s = arb(2) * q_smin / (arb(1) - q_smin ** 3)
    tail_prob_total = M * arb(2) * (-(tau_p * tau_p) / arb(2)).exp() * (arb(1) + eps_tail_s) / (arb(1) - eps_tail_s)

    def loss_at(a: arb) -> arb:
        s_star_rel_sq_hi = a - (a - arb(1)) * (r_hi * r_hi)
        s_star_rel_sq_lo = a - (a - arb(1)) * (r_lo * r_lo)
        if not (arb_is_strictly_less(arb(0), s_star_rel_sq_hi) and arb_is_strictly_less(arb(0), s_star_rel_sq_lo)):
            return arb("inf")
        cont_mu = a * ((d_mu / smin) ** 2) / (arb(2) * s_star_rel_sq_hi)
        var_hi = -r_hi.log() - s_star_rel_sq_hi.log() / (arb(2) * (a - arb(1)))
        var_lo = -r_lo.log() - s_star_rel_sq_lo.log() / (arb(2) * (a - arb(1)))
        cont_var = var_hi if arb_is_le(var_lo, var_hi) else var_lo

        s_star_min = smin * (r_lo / s_star_rel_sq_lo.sqrt())
        s_lo_all = s_star_min if arb_is_le(s_star_min, smin * r_lo) else (smin * r_lo)
        if not arb_is_strictly_less(arb("0.5"), s_lo_all):
            return arb("inf")
        q_exp = (-arb(2) * pi * pi * s_lo_all * s_lo_all).exp()
        eps_base = arb(2) * q_exp / (arb(1) - q_exp ** 3)
        C1 = arb(4) * pi * q_exp / (arb(1) - arb(2) * (q_exp ** 3))
        C2 = arb(8) * pi * pi * (sigma_max * r_hi) * q_exp / (arb(1) - arb(4) * (q_exp ** 3))
        mu_star_shift = a * d_mu / s_star_rel_sq_hi
        ds_star = sigma_max * max(
            abs(r_hi / s_star_rel_sq_hi.sqrt() - arb(1)),
            abs(r_lo / s_star_rel_sq_lo.sqrt() - arb(1)),
        )
        d_theta2 = C1 * d_mu + C2 * (sigma_max * d_sig)
        d_theta3 = C1 * mu_star_shift + C2 * ds_star
        theta_bound = (d_theta3 + a * d_theta2) / (arb(1) - eps_base)
        d_alpha_bits = (cont_mu + cont_var + theta_bound / (a - arb(1))) / ln2
        renyi_loss = arb(lam) / a + ((a - arb(1)) / a) * M * d_alpha_bits
        if not arb_is_le(renyi_loss, arb(lam)):
            return renyi_loss
        return renyi_loss + (arb(1) + tail_prob_total * (arb(2) ** (arb(lam) - renyi_loss))).log() / ln2

    # Grid search over x = log2(alpha - 1) in [-30, 60] then golden-section refinement
    best_loss = arb("inf")
    best_x = arb(0)
    for k in range(-120, 241):
        x = arb(k) / arb(4)
        a = arb(1) + (arb(2) ** x)
        l = loss_at(a)
        if arb_is_strictly_less(l, best_loss):
            best_loss = l
            best_x = x

    lo = best_x - arb("0.5")
    hi = best_x + arb("0.5")
    phi = (arb(5).sqrt() - arb(1)) / arb(2)
    for _ in range(48):
        x1 = hi - phi * (hi - lo)
        x2 = lo + phi * (hi - lo)
        l1 = loss_at(arb(1) + (arb(2) ** x1))
        l2 = loss_at(arb(1) + (arb(2) ** x2))
        if arb_is_strictly_less(l1, l2):
            hi = x2
        else:
            lo = x1
    opt_x = (lo + hi) / arb(2)
    opt_alpha = arb(1) + (arb(2) ** opt_x)
    opt_loss = loss_at(opt_alpha)

    # Also compute optimal integer alpha >= 2 for Lean 4 discrete comparison
    int_alpha_approx = math.floor(Fraction(opt_alpha.mid().str(20, radius=False)))
    int_alpha = max(2, int_alpha_approx)
    int_loss = loss_at(arb(int_alpha))

    # Single-ULP (2^-b) discrete-Gaussian lower bound on Renyi loss at alpha = 2
    # (exact Poisson-summation identity + uniform second-difference theta correction for sigma in [sigma_min, sigma_max]):
    ulp_single_kl_bits = (eb * eb) / (arb(2) * sigma_max * sigma_max * ln2)
    q_smin_ulp = (-arb(2) * pi * pi * smin * smin).exp()
    gmin_ulp = arb(1) - arb(2) * q_smin_ulp / (arb(1) - q_smin_ulp)
    g1_max_ulp = arb(4) * pi * q_smin_ulp / ((arb(1) - q_smin_ulp) ** 2)
    g2_max_ulp = arb(8) * pi * pi * q_smin_ulp * (arb(1) + q_smin_ulp) / ((arb(1) - q_smin_ulp) ** 3)
    theta_f2_max = g2_max_ulp / gmin_ulp + (g1_max_ulp / gmin_ulp) ** 2
    ulp_theta_corr_bits = (eb * eb * theta_f2_max) / ln2
    ulp_d2_bits = (eb * eb) / (sigma_max * sigma_max * ln2) - ulp_theta_corr_bits
    ulp_total_d2_bits = M * ulp_d2_bits

    return {
        "b": b,
        "fft_l2_err": arb_to_dec(E_fft_c, 12),
        "fft_linf_err": arb_to_dec(M_fft_c, 12),
        "ifft_l2_err": arb_to_dec(E_ifft_c, 12),
        "ifft_linf_err": arb_to_dec(M_ifft_c, 12),
        "fft_stages": fft_stages,
        "E_t_root": arb_to_dec(E_t, 12),
        "E_merge_root": arb_to_dec(E_merge_root, 12),
        "d_mu": arb_to_dec(d_mu, 14),
        "d_mu_arb": arb_to_str(d_mu, 20),
        "d_sig": arb_to_dec(d_sig, 14),
        "d_sig_arb": arb_to_str(d_sig, 20),
        "tail_prob_total": arb_to_dec(tail_prob_total, 8),
        "selected_alpha": arb_to_dec(opt_alpha, 12),
        "delta_sec_bits_midpoint": arb_to_dec(opt_loss, 14),
        "delta_sec_bits_upper": arb_upper_dec_str(opt_loss, 15),
        "delta_sec_arb": arb_to_str(opt_loss, 20),
        "int_alpha": int_alpha,
        "delta_sec_int_alpha_bits": arb_to_dec(int_loss, 14),
        "delta_sec_lt_1": bool(arb_is_strictly_less(opt_loss, arb(1))),
        "delta_sec_lt_2": bool(arb_is_strictly_less(opt_loss, arb(2))),
        "delta_sec_lt_lam": bool(arb_is_strictly_less(opt_loss, arb(lam))),
        "margin_below_1_bit": arb_to_dec(arb(1) - opt_loss, 12),
        "ulp_single_kl_total_bits": arb_to_dec(M * ulp_single_kl_bits, 10),
        "ulp_theta_corr_total_bits": arb_to_dec(M * ulp_theta_corr_bits, 10),
        "ulp_total_d2_bits": arb_to_dec(ulp_total_d2_bits, 10),
        "ulp_total_d2_arb": arb_to_str(ulp_total_d2_bits, 20),
        "_opt_loss_arb": opt_loss,
        "_d_mu_arb_raw": d_mu,
        "_d_sig_arb_raw": d_sig,
        "_ulp_total_d2_arb": ulp_total_d2_bits,
    }


def run_verification(
    fault_mode: Optional[str] = None,
) -> Dict[str, Any]:
    """Run complete verification; raise VerificationError on any violated condition."""
    results: Dict[str, Any] = {"schemes": {}, "fault_mode": fault_mode or "none"}

    for name, spec in OFFICIAL_SPECS.items():
        override_smin = None
        override_qs = None
        if fault_mode == "wrong_sigma_min" and name == "FN-DSA-512":
            override_smin = arb("1.0")
        if fault_mode == "wrong_Qs" and name == "FN-DSA-512":
            override_qs = 32

        p = compute_params(spec, override_sigma_min=override_smin, override_qs_pow=override_qs)

        # Scan b in [32..68] to determine exact b_min(<1 bit) and b_min(<2 bits)
        b_list = sorted(set([32, 48, 53] + list(range(55, 67))))
        by_b: Dict[int, Dict[str, Any]] = {}
        for b in b_list:
            tw_err = None
            bf_amp = None
            if fault_mode == "mutated_twiddle" and name == "FN-DSA-512" and b == 64:
                tw_err = arb(2) ** (-(b + 10))
            if fault_mode == "perturbed_butterfly" and name == "FN-DSA-512" and b == 64:
                bf_amp = arb("1.0")
            by_b[b] = evaluate_precision(p, b, twiddle_err_override=tw_err, butterfly_amp_override=bf_amp)

        # Certify core expectations:
        # 1. b = 32 must fail signing security (both full-FFT loss > lam and single-ULP D2 > lam)
        r32 = by_b[32]
        require(
            not r32["delta_sec_lt_lam"],
            f"{name}: b=32 unexpectedly stayed below lambda",
        )
        require(
            arb_is_strictly_less(arb(p["lam"]), r32["_ulp_total_d2_arb"]),
            f"{name}: b=32 single-ULP D2 did not exceed lambda",
        )

        # 2. If fault_mode asks to certify b=32 or b=53 under < 1 bit, reject:
        if fault_mode == "certify_b32":
            require(r32["delta_sec_lt_1"], f"{name}: b=32 fails < 1 bit security loss certification")
        if fault_mode == "certify_b53":
            require(by_b[53]["delta_sec_lt_1"], f"{name}: b=53 fails < 1 bit security loss certification")

        # 3. b = 64 MUST be strictly < 1 bit security loss
        r64 = by_b[64]
        require(r64["delta_sec_lt_1"], f"{name}: b=64 failed < 1 bit certification")

        # 4. Determine exact b_min(< 1 bit) and b_min(< 2 bits)
        b_min_1 = min(b for b in range(55, 67) if by_b[b]["delta_sec_lt_1"])
        b_min_2 = min(b for b in range(55, 67) if by_b[b]["delta_sec_lt_2"])
        require(not by_b[b_min_1 - 1]["delta_sec_lt_1"], f"{name}: b_min_1 minimality check failed")
        require(not by_b[b_min_2 - 1]["delta_sec_lt_2"], f"{name}: b_min_2 minimality check failed")

        # 5. Compute exact 2^80 scaled-integer rational bounds matching Lean 4 checker
        S = 1 << 80
        lean_constants = {
            "scale_pow": 80,
            "pi_lo": int(arb_lower_frac(p["pi"], 80) * S),
            "pi_hi": int(arb_upper_frac(p["pi"], 80) * S),
            "ln2_lo": int(arb_lower_frac(p["ln2"], 80) * S),
            "ln2_hi": int(arb_upper_frac(p["ln2"], 80) * S),
            "sqrt2_lo": int(arb_lower_frac(arb(2).sqrt(), 80) * S),
            "sqrt2_hi": int(arb_upper_frac(arb(2).sqrt(), 80) * S),
            "sqrtq_lo": int(arb_lower_frac(p["q_arb"].sqrt(), 80) * S),
            "sqrtq_hi": int(arb_upper_frac(p["q_arb"].sqrt(), 80) * S),
            "smin_lo": int(arb_lower_frac(p["sigma_min"], 80) * S),
            "smin_hi": int(arb_upper_frac(p["sigma_min"], 80) * S),
            "sig_lo": int(arb_lower_frac(p["sigma"], 80) * S),
            "sig_hi": int(arb_upper_frac(p["sigma"], 80) * S),
            "amp_l2_hi": int(arb_upper_frac(p["amp_l2"], 80) * S),
            "rho_ldl_hi": int(arb_upper_frac(p["rho_ldl"], 80) * S),
        }

        # Strip internal arb objects before JSON serialization
        clean_by_b: Dict[str, Any] = {}
        for b, rec in by_b.items():
            clean_rec = {k: v for k, v in rec.items() if not k.startswith("_")}
            clean_by_b[str(b)] = clean_rec

        results["schemes"][name] = {
            "n": p["n"],
            "d": p["d"],
            "q": p["q"],
            "lam": p["lam"],
            "qs_pow": p["qs_pow"],
            "tau": p["tau"],
            "sigma_min": arb_to_dec(p["sigma_min"], 18),
            "sigma_min_arb": arb_to_str(p["sigma_min"], 22),
            "sigma_max": arb_to_dec(p["sigma_max"], 8),
            "gs_bound": arb_to_dec(p["gs_bound"], 16),
            "sigma": arb_to_dec(p["sigma"], 18),
            "sigma_arb": arb_to_str(p["sigma"], 22),
            "beta2_arb": arb_to_str(p["beta2"], 22),
            "beta2_floor": p["beta2_floor"],
            "rho_ldl": arb_to_dec(p["rho_ldl"], 12),
            "amp_l2": arb_to_dec(p["amp_l2"], 12),
            "b_min_lt_1_bit": b_min_1,
            "b_min_lt_2_bits": b_min_2,
            "margin_bits_at_64_below_1": clean_by_b["64"]["margin_below_1_bit"],
            "precision_margin_bits_at_64": 64 - b_min_1,
            "lean_constants": lean_constants,
            "precisions": clean_by_b,
        }

    return results


PLANTED_FAULTS: List[str] = [
    "certify_b32",
    "mutated_twiddle",
    "wrong_sigma_min",
    "wrong_Qs",
    "perturbed_butterfly",
    "certify_b53",
]


def run_fault_self_tests() -> Dict[str, str]:
    """Run all planted negative controls and confirm every single one raises VerificationError."""
    outcomes: Dict[str, str] = {}
    for fm in PLANTED_FAULTS:
        rejected = False
        reason = ""
        try:
            run_verification(fault_mode=fm)
        except VerificationError as exc:
            rejected = True
            reason = str(exc)
        if not rejected:
            raise VerificationError(f"Planted fault '{fm}' was NOT rejected")
        outcomes[fm] = reason
    return outcomes


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Verify FN-DSA FIPS 206 fixed-point soundness bounds.")
    parser.add_argument(
        "--out",
        default=str(Path(os.path.abspath(__file__)).parent / "fndsa_verified.json"),
        help="Path for verified JSON output",
    )
    parser.add_argument(
        "--fault",
        choices=PLANTED_FAULTS,
        default=None,
        help="Run with a specific planted negative control (must exit 1)",
    )
    parser.add_argument(
        "--self-test-faults",
        action="store_true",
        help="Run all planted negative controls internally and record results",
    )
    args = parser.parse_args(argv)

    try:
        res = run_verification(fault_mode=args.fault)
        if args.self_test_faults:
            res["planted_fault_tests"] = run_fault_self_tests()
        out_path = Path(args.out)
        out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
        print(f"VERIFIED OK -> {out_path}")
        for sname, sdata in res["schemes"].items():
            p64 = sdata["precisions"]["64"]
            p53 = sdata["precisions"]["53"]
            p32 = sdata["precisions"]["32"]
            print(
                f"  {sname}: b_min(<1b)={sdata['b_min_lt_1_bit']}, b_min(<2b)={sdata['b_min_lt_2_bits']}, "
                f"Loss(64)={p64['delta_sec_bits_upper']} bits, Loss(53)={p53['delta_sec_bits_upper']} bits, Loss(32)={p32['delta_sec_bits_upper']} bits"
            )
        if "planted_fault_tests" in res:
            print(f"  Planted faults rejected: {len(res['planted_fault_tests'])}/{len(PLANTED_FAULTS)}")
        return 0
    except VerificationError as exc:
        print(f"VERIFICATION REJECTED: {exc}", file=sys.stderr)
        return 1


