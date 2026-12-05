"""Optional independent re-derivation stage for MANUSCRIPT.md Sections 3.2 and 3.4 (COMPUTED).

Runs the six checks of this directory, each in its own `python -B -I` subprocess (so no
bytecode or other files are written), parses their JSON output, applies explicit
PASS/FAIL criteria, and prints a summary with the maximum errors observed.
Requires numpy and scipy. Exit code 0 iff every criterion passes.

The checks re-derive the Section 3.2 sphere identities from explicit 3D vector fields and the
Section 3.4 per-channel quadratic forms I_k - F_k' from the energy identity, and compare the
latter with the certified matrices of certs/cert_theorem_A_Wmod.json. They use none of the
formulas in scripts/verify_bundle.py. Exact matches are established at sampled rational radii
and random rational jets; they are evidence, not a formal proof, that the identities hold for
all r > 0.

Usage (from the bundle root):  python -B -I scripts/independent_rederivation/run_all.py
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent

BOOT = (
    "import sys, runpy; "
    "sys.dont_write_bytecode = True; "
    "sys.path.insert(0, sys.argv[1]); "
    "runpy.run_path(sys.argv[2], run_name='__main__')"
)

CHECKS = ["check_step2", "check_a", "exact_scale", "negctrl", "check_b", "exact_b"]

IDENTITY_TOL = 1e-10      # floating-point identities, relative
SCHUR_TOL = 1e-10         # normalised off-diagonal Gram entries
FLOAT_FIT_TOL = 1e-5      # least-squares fit residual of float block forms
FLOAT_PROP_TOL = 1e-4     # float proportionality to certified blocks (exact check is decisive)
E2E_TOL = 1e-9            # 3D quadrature vs 1D channel integrand
N_PLANTS = 7


def run_one(name: str) -> tuple[str, int, str, str, float]:
    t0 = time.time()
    proc = subprocess.run(
        [sys.executable, "-B", "-I", "-c", BOOT, str(HERE), str(HERE / f"{name}.py")],
        capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=str(HERE),
    )
    return name, proc.returncode, proc.stdout, proc.stderr, time.time() - t0


class Report:
    def __init__(self) -> None:
        self.lines: list[str] = []
        self.ok = True

    def check(self, cond: bool, label: str) -> None:
        self.lines.append(f"    [{'PASS' if cond else 'FAIL'}] {label}")
        self.ok &= bool(cond)


def eval_check_a(d: dict, rep: Report) -> None:
    ids = d["identities_max_rel_err"]
    main = {k: v for k, v in ids.items() if not k.startswith("erratum:")}
    err = {k: v for k, v in ids.items() if k.startswith("erratum:")}
    mx = max(main.values())
    rep.check(all(v < IDENTITY_TOL for v in main.values()),
              f"Sec 3.2 identities, l = 1..{d['l_range'][1]}, all m, radii {d['radii']}: "
              f"{len(main)} identities, max rel. error {mx:.2e} (tol {IDENTITY_TOL:.0e})")
    rep.check(len(err) == 2 and all(abs(v - 2.0) < 1e-8 for v in err.values()),
              "Sec 3.2 sign erratum: v1 convention T = (f/r) yhat x grad_S Y gives a sign-flipped "
              f"curl identity (rel. mismatch {', '.join(f'{v:.6f}' for v in err.values())}, expected 2)")
    sm = max(d["schur_max_normalised_offdiag"].values())
    rep.check(sm < SCHUR_TOL,
              f"Schur orthogonality across (T/P, l, m) for omega, S, Lap U, W_mod, (Lap U, W_mod): "
              f"max normalised off-diagonal {sm:.2e}")


def eval_exact_b(d: dict, rep: Report) -> None:
    blocks = {k: v for k, v in d.items() if isinstance(v, dict)}
    ok = all(v["exact_proportional_all_R"] and v["c_positive_all_R"] and v["form_depends_only_on_Z_exact"]
             for v in blocks.values())
    nr = sorted({v["n_radii"] for v in blocks.values()})
    rep.check(len(blocks) == 9 and ok,
              f"I_k - F_k' re-derived and matched to all {len(blocks)} certified blocks "
              f"({', '.join(blocks)}) in exact rational arithmetic, positive scale c(r), at {nr} sampled radii "
              f"with random rational jets")
    rep.check(d.get("Ttail_exactly_quadratic_in_delta") is True and d.get("Ptail_exactly_quadratic_in_delta") is True,
              "Ttail / Ptail forms exactly quadratic in delta (delta = L-6, L-12)")


def eval_exact_scale(d: dict, rep: Report) -> None:
    ok = all(v["K_positive"] and v["exact_identity_all_radii"] for v in d.values())
    n = sorted({v["n_radii_verified"] for v in d.values()})
    rep.check(len(d) == 9 and ok,
              f"scale factor c_k(r) = K prod f_i(r)^e_i (K > 0) identified for all {len(d)} blocks and "
              f"confirmed exactly at {n} rational radii each")


def eval_negctrl(d: dict, rep: Report) -> None:
    base = d.get("_unplanted_failing_blocks")
    plants = {k: v for k, v in d.items() if not k.startswith("_")}
    rep.check(base == [], "unplanted re-derivation passes at the planted-control radii")
    rep.check(len(plants) == N_PLANTS and all(len(v) > 0 for v in plants.values()),
              f"{sum(len(v) > 0 for v in plants.values())}/{N_PLANTS} planted faults detected "
              f"({'; '.join(f'{k} -> {len(v)} blocks' for k, v in plants.items())})")


def eval_check_b(d: dict, rep: Report) -> None:
    bc = {k: v for k, v in d["block_checks"].items() if isinstance(v, dict)}
    mfit = max(v["max_fit_resid"] for v in bc.values())
    mprop = max(v["max_prop_err"] for v in bc.values())
    rep.check(all(v["max_fit_resid"] < FLOAT_FIT_TOL and v["max_prop_err"] < FLOAT_PROP_TOL and v["min_scale"] > 0
                  for v in bc.values()),
              f"float cross-check of 9 blocks at {len(d['radii'])} radii: max fit residual {mfit:.2e}, "
              f"max proportionality error {mprop:.2e} (exact check above is decisive)")
    e2e = max(d["end_to_end_3D_rel_err"].values())
    rep.check(e2e < E2E_TOL, f"3D sphere quadrature of the channel integrand vs 1D formula: max rel. error {e2e:.2e}")
    fp = d["flux_small_r_observed_power"]
    rep.check(all(v > 0.5 for v in fp.values()),
              "fluxes vanish as r -> 0 for smooth u (observed powers "
              + ", ".join(f"{k}: {v:.2f}" for k, v in fp.items()) + ")")


def eval_check_step2(d: dict, rep: Report) -> None:
    e7, e34, e45 = d["exact_rational_theta_7/10"], d["exact_rational_theta_3/4"], d["exact_rational_theta_4/5"]
    rep.check(e7["sup_exactly_1"],
              "Step 2 bound |A_theta U|^2 <= |U|^2 (2 theta |S|^2 + (1-theta)|omega|^2): supremum exactly 1 at "
              "theta = 7/10 (exact rational)")
    rep.check(e34["sup_exactly_1"] and not e45["sup_le_1"],
              "supremum exactly 1 at theta = 3/4; bound fails at theta = 4/5 (> 3/4) (exact rational)")
    fl = d["float_gen_eig_sup_theta_0.7"]
    rnd = d["random_100k_max_ratio_theta_0.7"]
    opt = d["optimizer_300_starts_max_ratio_theta_0.7"]
    rep.check(abs(fl - 1) < 1e-9 and rnd <= 1 + 1e-9 and opt <= 1 + 1e-9,
              f"float: gen. eigenvalue {fl:.15f}, 100k random max {rnd:.6f}, 300-start optimiser max {opt:.15f}")
    ide = d["identity_(U.grad)U=A_theta U-(theta-1/2)grad|U|^2_max_abs_err"]
    rep.check(ide < 1e-12, f"identity (U.grad)U = A_theta U - (theta-1/2) grad|U|^2: max abs error {ide:.2e}")


EVAL = {"check_a": eval_check_a, "exact_b": eval_exact_b, "exact_scale": eval_exact_scale,
        "negctrl": eval_negctrl, "check_b": eval_check_b, "check_step2": eval_check_step2}
TITLE = {"check_a": "Section 3.2 sphere identities and Schur orthogonality (float, 3D fields)",
         "exact_b": "Section 3.4 per-channel forms vs certified blocks (exact rational)",
         "exact_scale": "Clearing factors c_k(r) (exact rational)",
         "negctrl": "Planted faults in the exact comparison",
         "check_b": "Section 3.4 per-channel forms (float cross-check)",
         "check_step2": "Section 3.4 Step 2 pointwise bound"}


def main() -> int:
    try:
        import numpy  # noqa: F401
        import scipy  # noqa: F401
    except ImportError as exc:
        print(f"REDERIVATION_FAILED: numpy and scipy are required ({exc})")
        return 1
    t0 = time.time()
    workers = max(1, min(len(CHECKS), os.cpu_count() or 1))
    print(f"Independent re-derivation (COMPUTED): {len(CHECKS)} checks, {workers} parallel workers", flush=True)
    with ThreadPoolExecutor(max_workers=workers) as ex:
        results = list(ex.map(run_one, CHECKS))
    rep = Report()
    for name, rc, out, err, dt in sorted(results, key=lambda x: list(EVAL).index(x[0])):
        rep.lines.append(f"  {name}.py  ({TITLE[name]}; {dt:.0f}s)")
        if rc != 0:
            tail = "\n".join(err.strip().splitlines()[-5:])
            rep.check(False, f"{name}.py exited with {rc}: {tail}")
            continue
        try:
            data = json.loads(out)
        except ValueError as exc:
            rep.check(False, f"{name}.py produced unparsable output ({exc})")
            continue
        try:
            EVAL[name](data, rep)
        except (KeyError, TypeError, ValueError) as exc:
            rep.check(False, f"{name}.py output missing expected field ({exc!r})")
    print("\n".join(rep.lines))
    n_pass = sum(ln.lstrip().startswith("[PASS]") for ln in rep.lines)
    n_all = sum(ln.lstrip().startswith(("[PASS]", "[FAIL]")) for ln in rep.lines)
    verdict = "REDERIVATION_PASSED" if rep.ok and n_all > 0 else "REDERIVATION_FAILED"
    print(f"{verdict} ({n_pass}/{n_all} criteria; elapsed {time.time() - t0:.0f}s)", flush=True)
    return 0 if verdict == "REDERIVATION_PASSED" else 1


if __name__ == "__main__":
    sys.exit(main())
