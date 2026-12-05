"""Planted-fault controls: the exact comparison of exact_b.py must FAIL when the
re-derivation is perturbed. Each plant is a one-line text substitution in exact_b.py's
source; the perturbed module is executed in a fresh namespace and compared to the
unchanged certificate at two radii."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = (HERE / "exact_b.py").read_text(encoding="utf-8")
PLANT_RADII_SRC = "[Fq(1, 2), Fq(13, 5)]"

PLANTS = {
    'M_A=419/100': ("MA = Fq(209, 50)", "MA = Fq(419, 100)"),
    'eps_E doubled': ("EPS_E = Fq(1, 10000)", "EPS_E = Fq(2, 10000)"),
    'omega_r drift factor 1/4->1/2 (T)': ("q * (w + ps - r * (wp + pp)) * L * ur * ur",
                                          "h * (w + ps - r * (wp + pp)) * L * ur * ur"),
    'psi sign in W_rad flipped': ("Wr = w * Hu - wp * u1 + ps * L * u0 / (r * r)",
                                  "Wr = w * Hu - wp * u1 - ps * L * u0 / (r * r)"),
    'P strain: drop -v^2/2': ("L * (L - 2) * a3 * a3 - h * v * v", "L * (L - 2) * a3 * a3"),
    'theta=3/4': ("THETA = Fq(7, 10)", "THETA = Fq(3, 4)"),
    'Ttail flux delta*c_w sign': ("2 * (B10 - d * cw_BG(r))", "2 * (B10 + d * cw_BG(r))"),
}


def run_plant(old, new):
    if SRC.count(old) != 1:
        raise RuntimeError(f"plant target not found exactly once: {old!r}")
    g = {"__name__": "planted_exact_b", "__file__": str(HERE / "exact_b.py")}
    exec(compile(SRC.replace(old, new), "exact_b_planted", "exec"), g)
    out = g["run_blocks"](eval(PLANT_RADII_SRC, g), verbose=False)
    return [k for k, v in out.items() if isinstance(v, dict) and not v["exact_proportional_all_R"]]


def main():
    res = {}
    # sanity: the unperturbed source must pass at the same radii
    g = {"__name__": "unplanted_exact_b", "__file__": str(HERE / "exact_b.py")}
    exec(compile(SRC, "exact_b", "exec"), g)
    base = g["run_blocks"](eval(PLANT_RADII_SRC, g), verbose=False)
    res["_unplanted_failing_blocks"] = [k for k, v in base.items()
                                        if isinstance(v, dict) and not v["exact_proportional_all_R"]]
    for nm, (old, new) in PLANTS.items():
        res[nm] = run_plant(old, new)
    return res


if __name__ == "__main__":
    print(json.dumps(main(), indent=1))
