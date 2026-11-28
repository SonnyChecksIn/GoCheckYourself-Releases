#!/usr/bin/env python3
"""Standalone zero-assert, zero-dependency exact-stdlib offline verifier for gcy-p73-ym-uv-interface-v1.

Verifies the 4D Yang-Mills Continuum-UV Interface deposit:
  - Stage 0: AST assert count == 0, exact bundle file/directory manifest (10 files, 3 dirs),
             SHA256SUMS.txt (9/9 sealed files), and pinned SHA-256 of both JSON data certificates.
  - Stage 1: High-precision pure-Python Decimal (95-digit) replay of all 34 alpha = 1/5 vs alpha = 2
             crossover roots (10^{1073.58} -> 409.34, SU(2) 10^{3474.77} -> 5,885.59,
             SU(3) 10^{4715.45} -> 15,004.58, D = 1 matched 63.84), outward-rounded 4D SU(2)
             fixed-tau = 0.50 Osterwalder-Seiler RP Chessboard thresholds (55.5068 / 43.2177) &
             no-go walls, 1-loop L = 3 RG step counts, and HasExcitations short-distance constants.
  - Stage 2: Exact pure-Python replay of 2D U(1) axial spanning-tree gauge-fixing Hessians
             (32/72, 72/162, 128/288 unfixed zero modes vs 0 fixed zero modes, certified LDL^T
             lower bound >= 0.11215), 128-point nonlinear cosine response, 180-digit Decimal Z_2
             and Q_8 transfer-matrix collars, 4D pocket Hessians (kappa_crit = max(0, 2*n_bad - 6))
             & continuous multi-depth collars, and frustrated 2-link SU(2) Model A & Model B
             (exact E_min = 2*kappa - kappa^2/2, 6-axis S^2 invariance, [3, 2, 2, 3, 0] zero modes).
  - Stage 3: Strict parity across computed constants, Lean target axioms, Lean source header
             comment, MANUSCRIPT.md, and README.md.
  - Stage 4: 12/12 isolated `python -O -I` planted negative controls rejected (exit 1).
  - Stage 5: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true),
             trustLevel = 0 kernel replay (CheckReplay.lean), independent Python SHA-256
             verification of all 19 pinned theorem types and 58 pinned transitive local helpers,
             live Bridge & Lean-header axiom cross-check (0 Classical.choice), and 10/10 standalone
             planted Lean controls individually refuted by kernel `decide`.

Standard library only; 0 Python AST assert statements; writes 0 bytes inside unpacked bundle.
"""

import argparse
import ast
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = BUNDLE_ROOT / "data"
LEAN_DIR = BUNDLE_ROOT / "lean"
LF2_CERT_PATH = DATA_DIR / "lf2_crossover_cert.json"
LF1_CERT_PATH = DATA_DIR / "lf1_collar_and_gauge_cert.json"
MANUSCRIPT_PATH = BUNDLE_ROOT / "MANUSCRIPT.md"
README_PATH = BUNDLE_ROOT / "README.md"
SHA256SUMS_PATH = BUNDLE_ROOT / "SHA256SUMS.txt"

EXPECTED_LF2_SHA256 = "9e8b0d5a483a8f22bfe4dac21fc543ad1eb8183b1cd6bddc911086a9d0cb98c0"
EXPECTED_LF1_SHA256 = "eef793d29465ec0d340ea3a210874a7d89dc7a422c0a7a266abab6e3984f9d3f"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 295

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/lf1_collar_and_gauge_cert.json",
    "data/lf2_crossover_cert.json",
    "lean/CheckReplay.lean",
    "lean/YMUvInterfaceCertified.lean",
    "lean/YMUvInterfaceCertified_planted_fail.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

LEAN_TARGETS = [
    "YMUvInterfaceCertified.has_excitations_intertwiner_collapse_and_factorization",
    "YMUvInterfaceCertified.has_excitations_dependent_transport_bridge",
    "YMUvInterfaceCertified.has_excitations_complete_p7_instantiation",
    "YMUvInterfaceCertified.has_excitations_finite_mass_upper_bound_witness",
    "YMUvInterfaceCertified.chessboard_scale_delay_honest_d4_crossover",
    "YMUvInterfaceCertified.lf2_monitor_one_fifth_algebraic_barrier",
    "YMUvInterfaceCertified.lf2_tile_volume_and_sequential_1d_sweep_reduction",
    "YMUvInterfaceCertified.lf2_matched_gaussian_and_direct_action_exponent_collapse",
    "YMUvInterfaceCertified.lf2_peierls_entropy_threshold_monotone_and_nogo_wall",
    "YMUvInterfaceCertified.quenched_polymer_ratio_overhead_cancel_and_cov_bound",
    "YMUvInterfaceCertified.chemical_distance_subadditivity_along_polymer_chains",
    "YMUvInterfaceCertified.unified_path_percolation_island_entropy_absorption",
    "YMUvInterfaceCertified.lf1_conditional_kp_mixed_boundary_dominance",
    "YMUvInterfaceCertified.lf1_smooth_collar_markov_factorization_and_ratio_cancel",
    "YMUvInterfaceCertified.lf1_boundary_pocket_hessian_stability_and_halo_sufficiency",
    "YMUvInterfaceCertified.lf1_su2_frustrated_shared_plaquette_s2_zero_mode_identity",
    "YMUvInterfaceCertified.lf1_collar_depth_geometric_decay_envelope",
    "YMUvInterfaceCertified.open_uv1_offcenter_drake_spacing_without_fs",
    "YMUvInterfaceCertified.open_uv2_label_free_menu_couple_finite_carry",
]

EXPECTED_TARGET_AXIOMS = {
    "YMUvInterfaceCertified.has_excitations_intertwiner_collapse_and_factorization": "propext",
    "YMUvInterfaceCertified.has_excitations_dependent_transport_bridge": "",
    "YMUvInterfaceCertified.has_excitations_complete_p7_instantiation": "propext, Quot.sound",
    "YMUvInterfaceCertified.has_excitations_finite_mass_upper_bound_witness": "propext, Quot.sound",
    "YMUvInterfaceCertified.chessboard_scale_delay_honest_d4_crossover": "propext, Quot.sound",
    "YMUvInterfaceCertified.lf2_monitor_one_fifth_algebraic_barrier": "propext, Quot.sound",
    "YMUvInterfaceCertified.lf2_tile_volume_and_sequential_1d_sweep_reduction": "propext, Quot.sound",
    "YMUvInterfaceCertified.lf2_matched_gaussian_and_direct_action_exponent_collapse": "propext, Quot.sound",
    "YMUvInterfaceCertified.lf2_peierls_entropy_threshold_monotone_and_nogo_wall": "",
    "YMUvInterfaceCertified.quenched_polymer_ratio_overhead_cancel_and_cov_bound": "propext, Quot.sound",
    "YMUvInterfaceCertified.chemical_distance_subadditivity_along_polymer_chains": "",
    "YMUvInterfaceCertified.unified_path_percolation_island_entropy_absorption": "propext, Quot.sound",
    "YMUvInterfaceCertified.lf1_conditional_kp_mixed_boundary_dominance": "propext, Quot.sound",
    "YMUvInterfaceCertified.lf1_smooth_collar_markov_factorization_and_ratio_cancel": "propext, Quot.sound",
    "YMUvInterfaceCertified.lf1_boundary_pocket_hessian_stability_and_halo_sufficiency": "propext",
    "YMUvInterfaceCertified.lf1_su2_frustrated_shared_plaquette_s2_zero_mode_identity": "propext, Quot.sound",
    "YMUvInterfaceCertified.lf1_collar_depth_geometric_decay_envelope": "propext",
    "YMUvInterfaceCertified.open_uv1_offcenter_drake_spacing_without_fs": "propext, Quot.sound",
    "YMUvInterfaceCertified.open_uv2_label_free_menu_couple_finite_carry": "propext, Quot.sound",
}

PINNED_LEAN_TARGET_TYPE_SHA256 = {
    "YMUvInterfaceCertified.has_excitations_intertwiner_collapse_and_factorization": "64d6a8c6bc88259bbdbf199aad026e70780b9d64c8fc51c9e875842dd687be71",
    "YMUvInterfaceCertified.has_excitations_dependent_transport_bridge": "070d77f441dff88e4a16aed5272681d1aff151903ee13a3637680ad3e3ca394b",
    "YMUvInterfaceCertified.has_excitations_complete_p7_instantiation": "8638e459ed58067b3d85d871a53019d60e24bd07540ef3879a23eedcbff119e3",
    "YMUvInterfaceCertified.has_excitations_finite_mass_upper_bound_witness": "a5bf580307e575a5401816484b1e9018b7f6cf842a7d78c19f916116b701735c",
    "YMUvInterfaceCertified.chessboard_scale_delay_honest_d4_crossover": "47990ab25bfd40f713622308f308a64f1805f40aebf2738ec2d4316d5a2edb7a",
    "YMUvInterfaceCertified.lf2_monitor_one_fifth_algebraic_barrier": "ae4901a4dedb2e76ec5875870e393c0f1c071bf992e962bc356df7b5e901c2a2",
    "YMUvInterfaceCertified.lf2_tile_volume_and_sequential_1d_sweep_reduction": "1406fbc3fdfb17056e343ad8d1f28e777934d99d288f7bdbea00c5255c233e88",
    "YMUvInterfaceCertified.lf2_matched_gaussian_and_direct_action_exponent_collapse": "aa530bfcc7631aa9560c73661522ff8dda31c14f0f9e12f287d2446d391989d0",
    "YMUvInterfaceCertified.lf2_peierls_entropy_threshold_monotone_and_nogo_wall": "59a6d344ac997903ca99427a9a725172cdde733fe286bf5257f8404902029fc1",
    "YMUvInterfaceCertified.quenched_polymer_ratio_overhead_cancel_and_cov_bound": "978141f949f87488deabdd8253ba14a2ce5b3437d2624c52f05e3528c2004abd",
    "YMUvInterfaceCertified.chemical_distance_subadditivity_along_polymer_chains": "1c2b2185ee3c358b84e8f0b920ad33aa14d354cd39c14f1d7e284c44c8a165e8",
    "YMUvInterfaceCertified.unified_path_percolation_island_entropy_absorption": "f63c69bf97c9c7afbabf25c6e0dbc67a7e3327627f3625b6543bb4d7c891fe15",
    "YMUvInterfaceCertified.lf1_conditional_kp_mixed_boundary_dominance": "a06c2d9057739d1e320b2eb760d0f3efe1ed4e739ba8411151f1df0fb6d82845",
    "YMUvInterfaceCertified.lf1_smooth_collar_markov_factorization_and_ratio_cancel": "245ac5a74026e2a6ad34f53bf9bdeac14892571f081d8fe7690c83f27c123e13",
    "YMUvInterfaceCertified.lf1_boundary_pocket_hessian_stability_and_halo_sufficiency": "3d0e11dd555f4aa60e520054bbfd94850a0164854b1c49ba1827d9dc29301985",
    "YMUvInterfaceCertified.lf1_su2_frustrated_shared_plaquette_s2_zero_mode_identity": "33dce9aacb2504ed81f7cbb5b2fdc1916288040369fab2dc0a5111c534d2d737",
    "YMUvInterfaceCertified.lf1_collar_depth_geometric_decay_envelope": "502160660c8443ff971f72bc13d364f3ec4e67ad51ff127e1a99e27e048c495c",
    "YMUvInterfaceCertified.open_uv1_offcenter_drake_spacing_without_fs": "92cd39fb898021bffe44c2d66924caefcd41625553783477ede9005ccc0e808d",
    "YMUvInterfaceCertified.open_uv2_label_free_menu_couple_finite_carry": "747e446f92e2212480693e22f5a1a4768334a07b65a2d3f1cad35b7482c02166",
}

PINNED_LEAN_HELPER_DEF_SHA256 = {
    "YMUvInterfaceCertified.AbstractP7Certificate": "7676b3163f434b30f2e48b36b30d45fe8dbab5f160e178aaa04c5180b07766ab",
    "YMUvInterfaceCertified.AbstractP7Certificate.H_W": "830b648159e28dca09a90273567f07646a494cdfbe9b8722946f2c5b7d3098fb",
    "YMUvInterfaceCertified.AbstractP7Certificate.PW": "e9638ceac47ca42751ca87c7dc6b7be0f3a6c1ae8f49fb21469e1da408906248",
    "YMUvInterfaceCertified.AbstractP7Certificate.WType": "43f56726a8f92a40d05f3bfa78382ac9956e96f023b1d73665294d7a5d78dce4",
    "YMUvInterfaceCertified.AbstractP7Certificate.act": "56fe6d25800cb444cc129c6d88c3fd4723fe103365888d44c29da2b0f5e1e71c",
    "YMUvInterfaceCertified.AbstractP7Certificate.mk": "33b1b9170479fb1e65d413a88f7aa5da2f7ba628c0a20cdc293b9dff2058ad8c",
    "YMUvInterfaceCertified.AbstractP7Certificate.zW": "45fb79e8be2c19d011799f0501d7427081e62850c4b90283ecdc7b8bac971dba",
    "YMUvInterfaceCertified.DiscMetric": "62f9d507e3abc0ef6cff49f1ed61a8ecbe61d5e3c4fb4f66daf4c527183d7504",
    "YMUvInterfaceCertified.DiscMetric.mk": "94a649d04076977a0e32d242f6636b817b75e0a6089246dd97030c3e4cce774a",
    "YMUvInterfaceCertified.DiscMetric.sep": "711a08e09925aed7fcaaad1cdff2f71dc192c5d0572cbd029e8ff5531362b63f",
    "YMUvInterfaceCertified.LatPath": "f56e744130da1b22f5eca9d0f04c70b40631da8373d65a1242da5b4a9f684fc4",
    "YMUvInterfaceCertified.LatPath.below": "06d62b703002a42ecac1a8232f224eda0425f4d927e498d978f33a9a33357b5d",
    "YMUvInterfaceCertified.LatPath.brecOn": "90bf396688bb9323c12de526399087ff6e17d1dd16efcbeb84c90966e06d7391",
    "YMUvInterfaceCertified.LatPath.brecOn.go": "5a98defc3436f6bafe598b77e8d9bd5b32cec298c21ad3709223c7c8b9ced950",
    "YMUvInterfaceCertified.LatPath.casesOn": "c3c13df2f7bb7680fff35895e3d3c0f609bcea46cb3706aae42ef558bdd67d4e",
    "YMUvInterfaceCertified.LatPath.cons": "d18fb4e6f8e987026f9cef316f192aa9c1e1011e162c619f4c5f5d3d281e8c12",
    "YMUvInterfaceCertified.LatPath.nil": "d314e53173a2288eeda383d4bb62ff70ae617a2378243abf2411c1ed3e18051c",
    "YMUvInterfaceCertified.LatPath.rec": "4c6d4998802fbac071a6a0db5b61f8d1674412d7c03a6413a69387284fb43dc2",
    "YMUvInterfaceCertified.PolyChain": "62b7dfc70acd26274e1f0b809ca150dff9ca5854d2afac946cca5d5c2e802395",
    "YMUvInterfaceCertified.PolyChain.link": "a707c39d0d9f8912381f7e63a78cdf158b64f486bcdce083289250153896705d",
    "YMUvInterfaceCertified.PolyChain.single": "0500acdf8f5ed6054272bc67c81569f005ebc54b97dcdcdf4f5ed207acbd5c56",
    "YMUvInterfaceCertified.PosRat": "d6f1e5ecc06a073e74c829fe98dbbe5a1405b76b66f9c269513781c62afdb228",
    "YMUvInterfaceCertified.PosRat.add": "c5c39dc961471d9d01588c9807cbaaf0db57f96c3ab7e2a791a4bfdd1de81c42",
    "YMUvInterfaceCertified.PosRat.add._proof_1": "8addbef4edbb8aabd329d5716c609290ebdcf346b9960726c497b9291fcca671",
    "YMUvInterfaceCertified.PosRat.add._proof_2": "c1f632aa61571322e62227b3bd6f30bfffe5a44410a7e5972b6ab97e417d7fda",
    "YMUvInterfaceCertified.PosRat.den": "82c8daa83a44175e1299c1ba23e6fc9f905ec0f7612b874510b4a149fc9de0bf",
    "YMUvInterfaceCertified.PosRat.den_pos": "e075fc019d60d38fe671281513005af31f1538e3e6639a0a27d70a53546a4574",
    "YMUvInterfaceCertified.PosRat.four": "d07dd1b03b68b0f070e86a3b5c864889484c1e87cb435f00022fce89c9b7682e",
    "YMUvInterfaceCertified.PosRat.four._proof_1": "bab7155c24f951000f7e4fee16e030e16b26799960e5aa15a9f579d52094f426",
    "YMUvInterfaceCertified.PosRat.le": "2c26dc59860040188adb8d338bfdd1981609a7b9dec250ddac7ad81973f81334",
    "YMUvInterfaceCertified.PosRat.mk": "30ba85808178613d88a686c767f82d63d00c1c9bdd555103016c4a054e18a19b",
    "YMUvInterfaceCertified.PosRat.mul": "a6aff634c3abcdbced9e862dc76f32364d2872c2cd7bb076ca79152235a22577",
    "YMUvInterfaceCertified.PosRat.mul._proof_1": "1f7cddb944bf191f5620f75cc26d5a1baaba7970e89b583be5433d629ab78b96",
    "YMUvInterfaceCertified.PosRat.num": "802bc81078b0b0aed9bf5ad9fbcf973d6c877deb5d41eea3e48cbc3e3fecf3fc",
    "YMUvInterfaceCertified.PosRat.num_pos": "2460c11082e57722f629d195da3be4f8566c27e62b55352c58a852933b26cdcf",
    "YMUvInterfaceCertified.PosRat.ofPosNat": "a212101015f29f754e3d9af006fa6e77daf03f6d6c10d86a66c13b9ba2da184c",
    "YMUvInterfaceCertified.PosRat.one": "e98436dbd9a19c32c3b8c176472e766597a8779eaa8bce2a5272caa4acde450f",
    "YMUvInterfaceCertified.PosRat.one._proof_1": "9fcbb943e2626762a1dc07b13c8d1acd38b63d53c4545e2cc3945d38a35ff887",
    "YMUvInterfaceCertified.PosRat.pow": "b0257760a9ec6124652fbd39e7f59062989ae31497efb25b96ec76489a1f195f",
    "YMUvInterfaceCertified.PosRat.pow._f": "8781ec7a160fede8bd16a0ebec892c0fa4cb24754e458e00fb4a84e8edb3019e",
    "YMUvInterfaceCertified.PosRat.pow.match_1": "21a9e6b67daa92b0c4171368b2af476d10e99d3071ee3b8d15cdfb157536c72d",
    "YMUvInterfaceCertified.PosRat.two": "92b72eec9ff6511c7e426b788dac955d0adb375d28c88110c0cbc5666b8018fa",
    "YMUvInterfaceCertified.PosRat.two._proof_1": "c2e2bdf926e4b790e338b50bd116a0e6ce706fbd2c0d42520c15d8e65049f763",
    "YMUvInterfaceCertified.VacuumPairing": "ed00fbb715d90e82e81b331841a5738d68d3eb81ce210d515f5485476b0bde25",
    "YMUvInterfaceCertified.VacuumPairing.ip": "1a3dca9c9c3e6cba86cbef7ab0643855222d94e598036c69f47229936972663a",
    "YMUvInterfaceCertified.VacuumPairing.mk": "e9fa567f6a9689ac6020642fb58c62d411dde2c5a40e3771b5c73351fc07249d",
    "YMUvInterfaceCertified.VacuumPairing.omega": "eef680a8145d7b7cd7bebfabab4ee697c931ab374aba545f05f4109cf2633bc4",
    "YMUvInterfaceCertified.VacuumPairing.smul": "5ed927f26d35d025fc67166159c5a4cf45b715d36b52307358a345a213e455f7",
    "YMUvInterfaceCertified.geomTailNum": "df5d84df2d3de87fe4888d4e18160a813c16ba686f523c4e0a24d7fe5fbc4162",
    "YMUvInterfaceCertified.geomTailNum._f": "0c143c5566b8d7949c82058775bcf19f13e609ad4acef3093dd793b400e5fefc",
    "YMUvInterfaceCertified.marchRec": "f0b8e3839c8b4e57fb4a3df352e826f078fffc27432c693fe77eaa5b7f9395da",
    "YMUvInterfaceCertified.marchRec._f": "6463866f6bc9f0fd6c5eab0c0fb8149069e5614ff865de59832a5a9180d3c751",
    "YMUvInterfaceCertified.pathSfCost": "4d92b80ef86746a83c9f6dd18ae76eeed8c6f7e5da6b9fa34a239f9f1797e1f4",
    "YMUvInterfaceCertified.pathSfCost._f": "6ee076a51fa36784a59ac596e29d7e726ac29c93c7641b1fd153e4088f3c4f3b",
    "YMUvInterfaceCertified.pathSfCost.match_1": "03f98d570063b1ae6d888a020f4063b44ff9a3024969e41010122d9e9962cffa",
    "YMUvInterfaceCertified.posSum": "bed927b86bd366146a91ba4eb16707c3f164ab0bdce6cf019c15d42143306b94",
    "YMUvInterfaceCertified.posSum._f": "c4920a639b2727bd0ebb1f6b64a8ff1e2e928da37dfa07f44973b6ddd3f7475e",
    "YMUvInterfaceCertified.sfBit": "76c6e7a956fead10aec3200318d0e61479f13a330f696abd0c9cfd917dfed1a7",
}


class VerificationError(RuntimeError):
    """Raised on any failed invariant check (never relies on Python assert)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


# ---------------------------------------------------------------------------
# Stage 0: Zero AST Asserts, Exact Manifest & SHA256SUMS Integrity
# ---------------------------------------------------------------------------

def check_zero_asserts() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(Path(__file__)))
    n_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(n_asserts == 0, f"Forbidden Python AST assert statements found: {n_asserts}")


def check_manifest_and_sha256(plant: int = 0) -> int:
    actual_files: list[str] = []
    actual_dirs: list[str] = []
    for dirpath, dirnames, filenames in os.walk(BUNDLE_ROOT):
        dp = Path(dirpath)
        for d in dirnames:
            actual_dirs.append(str((dp / d).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
        for f in filenames:
            actual_files.append(str((dp / f).relative_to(BUNDLE_ROOT)).replace("\\", "/"))

    require(
        sorted(actual_files) == EXPECTED_FILES,
        f"Bundle file manifest mismatch: got {sorted(actual_files)}, expected {EXPECTED_FILES}",
    )
    require(
        sorted(actual_dirs) == EXPECTED_DIRS,
        f"Bundle directory manifest mismatch: got {sorted(actual_dirs)}, expected {EXPECTED_DIRS}",
    )

    lines = [ln.strip() for ln in SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines() if ln.strip()]
    expected_sealed = [f for f in EXPECTED_FILES if f != "SHA256SUMS.txt"]
    require(len(lines) == len(expected_sealed), f"SHA256SUMS.txt count mismatch: {len(lines)} != {len(expected_sealed)}")

    seen: set[str] = set()
    for ln in lines:
        parts = ln.split()
        require(len(parts) == 2 and len(parts[0]) == 64, f"Malformed SHA256SUMS line: {ln!r}")
        want_h, rel = parts[0], parts[1]
        require(rel in expected_sealed and rel not in seen, f"Unexpected or duplicate SHA256SUMS entry: {rel!r}")
        got_h = sha256_file(BUNDLE_ROOT / rel)
        require(got_h == want_h, f"SHA-256 mismatch on {rel}: got {got_h}, expected {want_h}")
        seen.add(rel)

    lf2_sha = sha256_file(LF2_CERT_PATH)
    if plant == 10:
        lf2_sha = "0" * 64
    require(lf2_sha == EXPECTED_LF2_SHA256, f"lf2_crossover_cert.json SHA-256 mismatch: {lf2_sha}")
    lf1_sha = sha256_file(LF1_CERT_PATH)
    require(lf1_sha == EXPECTED_LF1_SHA256, f"lf1_collar_and_gauge_cert.json SHA-256 mismatch: {lf1_sha}")
    return len(seen)


# ---------------------------------------------------------------------------
# Pure-Stdlib High-Precision Decimal & Linear-Algebra Primitives
# ---------------------------------------------------------------------------

def dec_pi(prec: int = 100) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 20

        def atan_inv(n: int) -> Decimal:
            inv_n2 = Decimal(1) / Decimal(n * n)
            term = Decimal(1) / Decimal(n)
            total = term
            k = 1
            eps = Decimal(10) ** (-(prec + 15))
            while True:
                term = -term * inv_n2
                add = term / Decimal(2 * k + 1)
                if abs(add) < eps:
                    break
                total += add
                k += 1
            return total

        pi_val = Decimal(16) * atan_inv(5) - Decimal(4) * atan_inv(239)
    with localcontext() as ctx:
        ctx.prec = prec
        return +pi_val


def dec_sin_cos(x: Decimal, prec: int = 60) -> tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec + 18
        x2 = x * x
        eps = Decimal(10) ** (-(prec + 12))
        s_term = x
        s_tot = s_term
        k = 1
        while abs(s_term) >= eps:
            s_term = -s_term * x2 / Decimal((2 * k) * (2 * k + 1))
            s_tot += s_term
            k += 1
        c_term = Decimal(1)
        c_tot = c_term
        k = 1
        while abs(c_term) >= eps:
            c_term = -c_term * x2 / Decimal((2 * k - 1) * (2 * k))
            c_tot += c_term
            k += 1
    with localcontext() as ctx:
        ctx.prec = prec
        return +s_tot, +c_tot


def dec_bessel_i_pair(x: Decimal, prec: int = 75) -> tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec + 20
        half = x / Decimal(2)
        h2 = half * half
        eps = Decimal(10) ** (-(prec + 15))
        t1 = half
        s1 = t1
        k = 1
        while True:
            t1 = t1 * h2 / Decimal(k * (k + 1))
            s1 += t1
            if t1 < s1 * eps:
                break
            k += 1
        t2 = h2 / Decimal(2)
        s2 = t2
        k = 1
        while True:
            t2 = t2 * h2 / Decimal(k * (k + 2))
            s2 += t2
            if t2 < s2 * eps:
                break
            k += 1
    with localcontext() as ctx:
        ctx.prec = prec
        return +s1, +s2


def frac_to_dec(s: str, prec: int = 105) -> Decimal:
    fr = Fraction(s)
    with localcontext() as ctx:
        ctx.prec = prec
        return Decimal(fr.numerator) / Decimal(fr.denominator)


def solve_monitor_crossover_dec(row: dict, prec: int = 95) -> tuple[Decimal, Decimal, Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec + 15
        d_vol = Decimal(row["D_vol"])
        c_log = frac_to_dec(row["c_log"], prec + 15)
        c0 = Decimal(row["c_const_per_site"])
        alpha = frac_to_dec(row["alpha"], prec + 15)
        c_act = frac_to_dec(row["c_act"], prec + 15)
        p_den = int(row["p_crit_den"])
        m_shift = int(row["m_shift"])
        const_term = d_vol * c0 + Decimal(5) + Decimal(m_shift) * Decimal(p_den).ln()
        ln10 = Decimal(10).ln()

        def lhs(u: Decimal) -> Decimal:
            return c_act * (alpha * u * u).exp()

        def rhs(u: Decimal) -> Decimal:
            return d_vol * c_log * u.exp() + const_term

        def f(u: Decimal) -> Decimal:
            return lhs(u) - rhs(u)

        def df(u: Decimal) -> Decimal:
            return Decimal(2) * alpha * u * lhs(u) - d_vol * c_log * u.exp()

        if row["c_log"] == "0":
            u_star = ((const_term / c_act).ln() / alpha).sqrt()
        else:
            u_turn = Decimal(1) / (Decimal(2) * alpha)
            lo = u_turn if f(u_turn) < 0 else Decimal(0)
            hi = max(Decimal(2), u_turn + Decimal(1))
            while f(hi) <= 0:
                hi *= Decimal(2)
            for _ in range(30):
                mid = (lo + hi) / Decimal(2)
                if f(mid) > 0:
                    hi = mid
                else:
                    lo = mid
            u = (lo + hi) / Decimal(2)
            for _ in range(25):
                fu = f(u)
                if abs(fu) < Decimal("1e-80"):
                    break
                if fu > 0:
                    hi = u
                else:
                    lo = u
                cand = u - fu / df(u)
                u = (lo + hi) / Decimal(2) if (cand <= lo or cand >= hi) else cand
            u_star = u

        res = abs(lhs(u_star) - rhs(u_star))
        ln_beta = u_star.exp()
        log10_beta = ln_beta / ln10
        return u_star, ln_beta, log10_beta, res


def compute_su2_rp_rate_dec(beta_dec: Decimal, alpha_dec: Decimal, pi_d: Decimal, n_sub: int = 512) -> tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = 95
        phi_tau = pi_d / Decimal(3)
        half_pi = pi_d / Decimal(2)
        h = (pi_d - phi_tau) / Decimal(n_sub)
        s_bad_ub = Decimal(0)
        for k in range(n_sub):
            a_k = phi_tau + Decimal(k) * h
            b_k = phi_tau + Decimal(k + 1) * h
            sa, ca = dec_sin_cos(a_k, prec=60)
            sb, _ = dec_sin_cos(b_k, prec=60)
            sin2_max = Decimal(1) if (a_k <= half_pi <= b_k) else max(sa * sa, sb * sb)
            s_bad_ub += sin2_max * (-beta_dec * (Decimal(1) - ca)).exp() * h
        I_bad_ub = (Decimal(2) / pi_d) * s_bad_ub
        i1_b, _ = dec_bessel_i_pair(beta_dec, prec=75)
        I_full = Decimal(2) * (-beta_dec).exp() * i1_b / beta_dec
        i1_a, i2_a = dec_bessel_i_pair(alpha_dec, prec=75)
        z1 = Decimal(2) * i1_a / alpha_dec
        m = i2_a / i1_a
        f_lb = (
            Decimal(3) * (z1.ln() - alpha_dec * m)
            - Decimal(3) * beta_dec * (Decimal(1) - m ** 4)
            - Decimal(3) * beta_dec * (Decimal(1) - m ** 2)
        )
        ln_rho_ub = I_bad_ub.ln() + Decimal(2) * I_full.ln() - f_lb
        return -ln_rho_ub / Decimal(6), -ln_rho_ub / Decimal(4)


def jacobi_eigvalsh(M_in: list[list[float]], max_sweeps: int = 80, tol: float = 1e-14) -> list[float]:
    n = len(M_in)
    A = [list(row) for row in M_in]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app, aqq = A[p][p], A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = A[r][p], A[r][q]
                        A[r][p] = A[p][r] = c * arp - s * arq
                        A[r][q] = A[q][r] = s * arp + c * arq
        if max_off <= tol:
            break
    return sorted(A[i][i] for i in range(n))


def ldlt_certify_spd(A: list[list[float]]) -> tuple[bool, float, float]:
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    D = [0.0] * n
    for j in range(n):
        L[j][j] = 1.0
        s = A[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        D[j] = s
        if s <= 0.0:
            return False, s, float("inf")
        inv_dj = 1.0 / s
        for i in range(j + 1, n):
            t = A[i][j]
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t * inv_dj
    max_row = 0.0
    for i in range(n):
        row_sum = 0.0
        for j in range(n):
            m = i if i < j else j
            val = 0.0
            for k in range(m + 1):
                val += L[i][k] * D[k] * L[j][k]
            row_sum += abs(A[i][j] - val)
        if row_sum > max_row:
            max_row = row_sum
    return True, min(D), max_row


def inverse_power_min_eig(H: list[list[float]], shift: float) -> float:
    n = len(H)
    A = [[H[i][j] - (shift if i == j else 0.0) for j in range(n)] for i in range(n)]
    L = [[0.0] * n for _ in range(n)]
    D = [0.0] * n
    for j in range(n):
        L[j][j] = 1.0
        s = A[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        D[j] = s
        inv_s = 1.0 / s
        for i in range(j + 1, n):
            L[i][j] = (A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) * inv_s

    def solve_ldlt(rhs: list[float]) -> list[float]:
        y = [0.0] * n
        for i in range(n):
            y[i] = rhs[i] - sum(L[i][k] * y[k] for k in range(i))
        z = [y[i] / D[i] for i in range(n)]
        x = [0.0] * n
        for i in range(n - 1, -1, -1):
            x[i] = z[i] - sum(L[k][i] * x[k] for k in range(i + 1, n))
        return x

    v = [math.sin(0.7 * i + 1.3) for i in range(n)]
    nrm = math.sqrt(sum(x * x for x in v))
    v = [x / nrm for x in v]
    for _ in range(35):
        v = solve_ldlt(v)
        nrm = math.sqrt(sum(x * x for x in v))
        v = [x / nrm for x in v]
    Hv = [sum(H[i][j] * v[j] for j in range(n)) for i in range(n)]
    return sum(v[i] * Hv[i] for i in range(n))


# ---------------------------------------------------------------------------
# Stage 1: LF-2 Crossover, Direct RP Chessboard, RG Absorption, HasExcitations
# ---------------------------------------------------------------------------

def run_stage_1_lf2_decimal(plant: int = 0) -> dict:
    data = json.loads(LF2_CERT_PATH.read_text(encoding="utf-8"))
    pi_d = dec_pi(105)
    with localcontext() as ctx:
        ctx.prec = 105
        ln10 = Decimal(10).ln()
        ln_floor = Decimal(5).exp()
        log10_floor = ln_floor / ln10

    if plant == 1:
        u_bad = Decimal("4.9")
        require((u_bad * u_bad / Decimal(5)).exp() > u_bad.exp(), "NC1 planted u=4.9 barrier violation rejected")

    require(abs(float(log10_floor) - data["barrier_floor"]["log10_hatBeta_floor"]) < 1e-12, "Barrier floor mismatch")
    require(64.4550 < float(log10_floor) < 64.4551, "Barrier floor outside [64.4550, 64.4551]")

    total_roots = 0
    max_res = 0.0
    for key in (
        "regime_a_tiles",
        "regime_a_treasury_slopes",
        "regime_a_entropy",
        "regime_b_matched_gauss",
        "regime_c_direct_action",
    ):
        for row in data[key]:
            u_s, ln_b, l10_b, res = solve_monitor_crossover_dec(row)
            require(res < Decimal("1e-65"), f"Decimal crossover residual too large on {row['label']}: {res}")
            require(abs(float(u_s) - row["u_star"]) < 1e-12, f"u_star drift on {row['label']}")
            require(abs(float(ln_b) - row["ln_hatBeta"]) < 1e-10 * max(1.0, abs(row["ln_hatBeta"])), f"ln_hatBeta drift on {row['label']}")
            require(abs(float(l10_b) - row["log10_hatBeta"]) < 1e-10 * max(1.0, abs(row["log10_hatBeta"])), f"log10_hatBeta drift on {row['label']}")
            if row["hatBeta"] is not None:
                with localcontext() as ctx:
                    ctx.prec = 95
                    hb = float(ln_b.exp())
                require(abs(hb - row["hatBeta"]) / max(1.0, abs(hb)) < 1e-12, f"hatBeta drift on {row['label']}")
            total_roots += 1
            max_res = max(max_res, float(res))

    a_tiles = {r["label"]: r for r in data["regime_a_tiles"]}
    c_rows = {r["label"]: r for r in data["regime_c_direct_action"]}
    d81_l10 = a_tiles["L=3_4D_tile_D81"]["log10_hatBeta"]
    if plant == 2:
        require(d81_l10 < 100.0, "NC2 planted old 10^64 D=81 claim rejected")
    require(1073.57 < d81_l10 < 1073.59, f"D81 baseline out of range: {d81_l10}")
    require(all(r["log10_hatBeta"] > float(log10_floor) for r in data["regime_a_tiles"]), "Regime A violated floor")

    hb_d81_a2 = c_rows["D81_c1_alpha2_phys"]["hatBeta"]
    if plant == 3:
        require(hb_d81_a2 > 500.0, "NC3 planted alpha=2 > 500 claim rejected")
    require(409.33 < hb_d81_a2 < 409.35, f"D81 alpha=2 hatBeta out of range: {hb_d81_a2}")
    require(5885.5 < c_rows["D81_SU2_c16_alpha2_phys"]["hatBeta"] < 5885.7, "SU(2) alpha=2 out of range")
    require(15004.5 < c_rows["D81_SU3_c36_alpha2_phys"]["hatBeta"] < 15004.7, "SU(3) alpha=2 out of range")
    require(63.83 < c_rows["D1_matchedC5_alpha2_animal20"]["hatBeta"] < 63.85, "D1 matched animal20 out of range")

    ent_span = max(r["log10_hatBeta"] for r in data["regime_a_entropy"]) - min(r["log10_hatBeta"] for r in data["regime_a_entropy"])
    require(abs(ent_span - data["entropy_span_alpha1_5"]) < 1e-12 and ent_span < 0.5, "Entropy span mismatch")

    # Regime D: Direct fixed-tau = 0.50 4D SU(2) RP Chessboard certification
    rp = data["regime_d_rp_thresholds"]
    for ename in ("island_entropy_4096", "h1d1_path_256", "kp_animal_20e", "bare_animal_20"):
        entry = rp[ename]
        erate = entry["entropy_ln"]
        b1, al1 = entry["su2_1orient_beta_cert"], entry["su2_1orient_alpha_opt"]
        b24, al24 = entry["su2_24block_beta_cert"], entry["su2_24block_alpha_opt"]
        r1_c, _ = compute_su2_rp_rate_dec(Decimal(f"{b1:.4f}"), Decimal(f"{al1:.6f}"), pi_d)
        _, r24_c = compute_su2_rp_rate_dec(Decimal(f"{b24:.4f}"), Decimal(f"{al24:.6f}"), pi_d)
        require(float(r1_c) > erate, f"RP 1-orient failed at {ename}")
        require(float(r24_c) > erate, f"RP 2^4-block failed at {ename}")
        require(abs(float(r1_c) - entry["su2_1orient_rate_lb_at_cert"]) < 1e-10, f"RP 1-orient rate drift on {ename}")
        require(abs(float(r24_c) - entry["su2_24block_rate_lb_at_cert"]) < 1e-10, f"RP 2^4-block rate drift on {ename}")
        r1_lo, _ = compute_su2_rp_rate_dec(Decimal(f"{b1 - 0.005:.4f}"), Decimal(f"{al1:.6f}"), pi_d)
        _, r24_lo = compute_su2_rp_rate_dec(Decimal(f"{b24 - 0.005:.4f}"), Decimal(f"{al24:.6f}"), pi_d)
        require(float(r1_lo) < erate and float(r24_lo) < erate, f"RP threshold not tight on {ename}")
        wall1 = round(6.0 * erate / 0.5, 4)
        wall24 = round(4.0 * erate / 0.5, 4)
        require(abs(wall1 - entry["su2_1orient_nogo_wall"]) < 1e-4 and abs(wall24 - entry["su2_24block_nogo_wall"]) < 1e-4, "No-go wall mismatch")
        if plant == 4 and ename == "bare_animal_20":
            require(b1 < wall1, "NC4 planted RP beats magnetic-field no-go wall rejected")
        require(b1 > wall1 and b24 > wall24, f"RP cert unexpectedly below magnetic-field no-go wall on {ename}")

    rp_ratio = rp["island_entropy_4096"]["su2_1orient_beta_cert"] / rp["bare_animal_20"]["su2_1orient_beta_cert"]
    require(rp_ratio > 2.16 and abs(rp_ratio - data["rp_entropy_reduction_factor_4096_vs_20"]) < 1e-10, "RP ratio mismatch")

    # Regime E & HasExcitations amplitudes
    with localcontext() as ctx:
        ctx.prec = 95
        b0_su2 = float((Decimal(44) / (Decimal(12) * pi_d * pi_d)) * Decimal(3).ln())
        b0_su3 = float((Decimal(99) / (Decimal(12) * pi_d * pi_d)) * Decimal(3).ln())
        pi4 = pi_d ** 4
        amps_chk = {"SU(2)": float(Decimal(9) / pi4), "SU(3)": float(Decimal(24) / pi4), "SU(4)": float(Decimal(45) / pi4)}
        w8_chk = float(((Decimal(1) / Decimal(256)) ** 8) * ((Decimal(8) * Decimal(2).ln()) ** 2))
    rge = data["regime_e_rg_absorption"]
    require(abs(b0_su2 - rge["delta_beta_per_L3_step_SU2"]) < 1e-14 and abs(b0_su3 - rge["delta_beta_per_L3_step_SU3"]) < 1e-14, "RG step beta0 mismatch")
    require(math.ceil((hb_d81_a2 - 67.51) / b0_su2) == 838 == rge["steps_SU2_to_D81_c1_alpha2"], "RG SU(2) 838 step mismatch")
    require(math.ceil((c_rows["D81_SU2_c16_alpha2_phys"]["hatBeta"] - 67.51) / b0_su2) == 14255 == rge["steps_SU2_to_D81_SU2_c16_alpha2"], "RG SU(2) 14255 step mismatch")
    require(math.ceil((c_rows["D81_SU3_c36_alpha2_phys"]["hatBeta"] - 106.0) / b0_su3) == 16224 == rge["steps_SU3_to_D81_SU3_c36_alpha2"], "RG SU(3) 16224 step mismatch")
    require(rge["steps_SU2_to_D1_matchedC5_alpha2_animal20"] == 0, "RG D1 animal20 step count mismatch")
    for gn, gv in amps_chk.items():
        require(abs(gv - data["has_excitations_and_percolation"]["short_distance_amplitudes"][gn]) < 1e-14, f"Short-distance amp drift on {gn}")
    require(abs(w8_chk - data["has_excitations_and_percolation"]["dyadic_w_n8"]) < 1e-30, "Dyadic w8 drift")

    return {"roots": total_roots, "max_res": max_res, "rp_ratio": rp_ratio}


# ---------------------------------------------------------------------------
# Stage 2: 2D U(1) Axial-Tree Gauge Hessian, Nonlinear Cosine, LF-1 Collars & S^2
# ---------------------------------------------------------------------------

Mat2 = tuple[complex, complex, complex, complex]


def mat2_mul(A: Mat2, B: Mat2) -> Mat2:
    return (
        A[0] * B[0] + A[1] * B[2],
        A[0] * B[1] + A[1] * B[3],
        A[2] * B[0] + A[3] * B[2],
        A[2] * B[1] + A[3] * B[3],
    )


def mat2_dag(A: Mat2) -> Mat2:
    return (A[0].conjugate(), A[2].conjugate(), A[1].conjugate(), A[3].conjugate())


def mat2_re_tr_half(A: Mat2) -> float:
    return 0.5 * (A[0].real + A[3].real)


def mat2_frob_diff(A: Mat2, B: Mat2) -> float:
    return math.sqrt(sum(abs(A[k] - B[k]) ** 2 for k in range(4)))


def su2_exp(t0: float, t1: float, t2: float) -> Mat2:
    r = math.sqrt(t0 * t0 + t1 * t1 + t2 * t2)
    if r < 1e-14:
        return (1.0 + 0j, 0j, 0j, 1.0 + 0j)
    c, s = math.cos(r), math.sin(r) / r
    return (complex(c, s * t2), complex(s * t1, s * t0), complex(-s * t1, s * t0), complex(c, -s * t2))


def su2_from_quat(q: list[float]) -> Mat2:
    w, x, y, z = q
    return (complex(w, z), complex(y, x), complex(-y, x), complex(w, -z))


def run_stage_2_lf1_and_gauge(plant: int = 0) -> dict:
    data = json.loads(LF1_CERT_PATH.read_text(encoding="utf-8"))

    # 2A. 2D U(1) Axial Spanning-Tree Gauge-Fixing Hessian (6x6, 9x9, 12x12)
    for row in data["gauge_hessian_2d_u1"]:
        Nb, Lb = int(row["N_blk"]), int(row["L_blk"])
        M = Nb * Lb
        n_links = 2 * M * M

        def lidx(x: int, y: int, mu: int) -> int:
            return ((x % M) * M + (y % M)) * 2 + mu

        H = [[0.0] * n_links for _ in range(n_links)]
        for x in range(M):
            for y in range(M):
                entries = [(lidx(x, y, 0), 1.0), (lidx(x + 1, y, 1), 1.0), (lidx(x, y + 1, 0), -1.0), (lidx(x, y, 1), -1.0)]
                for i, vi in entries:
                    for j, vj in entries:
                        H[i][j] += vi * vj
        for X in range(Nb):
            for Y in range(Nb):
                e0 = [lidx(Lb * X + i, Lb * Y, 0) for i in range(Lb)]
                for i in e0:
                    for j in e0:
                        H[i][j] += 1.0
                e1 = [lidx(Lb * X, Lb * Y + j, 1) for j in range(Lb)]
                for i in e1:
                    for j in e1:
                        H[i][j] += 1.0

        tree_links: set[int] = set()
        for X in range(Nb):
            for Y in range(Nb):
                x0, y0 = Lb * X, Lb * Y
                for i in range(Lb - 1):
                    tree_links.add(lidx(x0 + i, y0, 0))
                for i in range(Lb):
                    for j in range(Lb - 1):
                        tree_links.add(lidx(x0 + i, y0 + j, 1))

        fine_verts = [(x, y) for x in range(M) for y in range(M) if not (x % Lb == 0 and y % Lb == 0)]
        require(len(fine_verts) == len(tree_links) == row["n_zero_unfixed"], f"Unfixed gauge nullity mismatch for {M}x{M}")
        for vx, vy in fine_verts:
            idx_e = (lidx(vx, vy, 0), lidx(vx - 1, vy, 0), lidx(vx, vy, 1), lidx(vx, vy - 1, 1))
            sgn_e = (-1.0, 1.0, -1.0, 1.0)
            for ri in range(n_links):
                s = sum(H[ri][idx_e[k]] * sgn_e[k] for k in range(4))
                require(s == 0.0, f"Exact gauge mode kernel check failed at {M}x{M}")

        free_links = [idx for idx in range(n_links) if idx not in tree_links]
        H_fixed = [[H[i][j] for j in free_links] for i in free_links]
        mu_lo = float(row["lam_min_certified_lb"])
        if plant == 5 and Nb == 2:
            mu_lo = 0.12  # NC5: push shift above true lam_min 0.112158 -> LDL^T must fail!
        nf = len(free_links)
        A_shift = [[H_fixed[i][j] - (mu_lo if i == j else 0.0) for j in range(nf)] for i in range(nf)]
        spd_ok, min_piv, res_inf = ldlt_certify_spd(A_shift)
        require(spd_ok and min_piv > 0.0 and res_inf < 1e-12, f"LDL^T SPD certification failed at {M}x{M}: spd={spd_ok}, min_piv={min_piv}, res={res_inf}")
        lam_est = inverse_power_min_eig(H_fixed, mu_lo)
        require(abs(lam_est - row["lam_min_fixed"]) < 1e-9 and lam_est > 0.11215, f"lam_min mismatch at {M}x{M}")

    # 2B. Nonlinear 2-link cosine block response
    N_grid = 128
    theta = [-math.pi + 2.0 * math.pi * i / N_grid for i in range(N_grid)]
    sins = [math.sin(t) for t in theta]
    coss = [math.cos(t) for t in theta]
    for row in data["nonlinear_cosine_response"]["rows"]:
        beta = float(row["beta"])
        max_a = 2.5 * beta
        Z = num = 0.0
        for i in range(N_grid):
            si, ci = sins[i], coss[i]
            for j in range(N_grid):
                sj, cj = sins[j], coss[j]
                w = math.exp(beta * (ci + cj + 0.5 * (ci * cj + si * sj)) - max_a)
                Z += w
                num += w * si * sj
        resp = beta * (num / Z)
        require(abs(resp - row["response"]) < 1e-12, f"Nonlinear cosine response drift at beta={beta}")

    # 2C. Test 1: Exact 180-digit Decimal Z_2 and Q_8 transfer-matrix collars
    D = 5
    with localcontext() as ctx:
        ctx.prec = 180

        def mv_d(M: list[list[Decimal]], v: list[Decimal]) -> list[Decimal]:
            n = len(M)
            return [sum((M[i][j] * v[j] for j in range(n)), Decimal(0)) for i in range(n)]

        def vm_d(v: list[Decimal], M: list[list[Decimal]]) -> list[Decimal]:
            n = len(M)
            return [sum((v[i] * M[i][j] for i in range(n)), Decimal(0)) for j in range(n)]

        def dot_d(a: list[Decimal], b: list[Decimal]) -> Decimal:
            return sum((a[i] * b[i] for i in range(len(a))), Decimal(0))

        z2_vals, z2_def = [Decimal(1), Decimal(-1)], [Decimal(0), Decimal(2)]
        for row in data["test1_finite_group_collars"]["Z2"]:
            ba, ka = Decimal(str(row["beta"])), Decimal(str(row["kappa"]))
            Kh = [[(-ba * (Decimal(1) - a * b)).exp() for b in z2_vals] for a in z2_vals]
            pv = [(-ba * ka * d).exp() for d in z2_def]
            T = [[Kh[i][j] * pv[j] for j in range(2)] for i in range(2)]
            bwd: list[list[Decimal]] = [[] for _ in range(D + 1)]
            bwd[D] = [Kh[i][0] for i in range(2)]
            for d in range(D - 1, 0, -1):
                bwd[d] = mv_d(T, bwd[d + 1])
            dm = {}
            for iy0, nm in ((0, "+1"), (1, "-1")):
                fwd: list[list[Decimal]] = [[] for _ in range(D + 1)]
                fwd[1] = list(T[iy0])
                for d in range(2, D + 1):
                    fwd[d] = vm_d(fwd[d - 1], T)
                Z = dot_d(fwd[1], bwd[1])
                dm[nm] = [dot_d([fwd[d][j] * bwd[d][j] for j in range(2)], z2_def) / Z for d in range(1, D + 1)]
            d_calc = [abs(dm["-1"][d] - dm["+1"][d]) for d in range(D)]
            require(all(d_calc[i + 1] < d_calc[i] for i in range(D - 1)), "Z2 non-monotone")
            for a, b in zip(d_calc, row["deltas_d1_to_d5"]):
                require(abs(float(a) - b) / max(abs(b), 1e-300) < 1e-11, "Z2 delta drift")

        sim_int = [[1 if i == j else (-1 if j == (i ^ 1) else 0) for j in range(8)] for i in range(8)]
        q8_def = [Decimal(1 - sim_int[0][j]) for j in range(8)]
        for row in data["test1_finite_group_collars"]["Q8"]:
            ba, ka = Decimal(str(row["beta"])), Decimal(str(row["kappa"]))
            Kh = [[(-ba * Decimal(1 - sim_int[i][j])).exp() for j in range(8)] for i in range(8)]
            pv = [(-ba * ka * q8_def[j]).exp() for j in range(8)]
            T = [[Kh[i][j] * pv[j] for j in range(8)] for i in range(8)]
            bwd = [[] for _ in range(D + 1)]
            bwd[D] = [Kh[i][0] for i in range(8)]
            for d in range(D - 1, 0, -1):
                bwd[d] = mv_d(T, bwd[d + 1])
            d_by_i: dict[int, list[Decimal]] = {}
            for iy0 in (0, 1, 2):
                fwd = [[] for _ in range(D + 1)]
                fwd[1] = list(T[iy0])
                for d in range(2, D + 1):
                    fwd[d] = vm_d(fwd[d - 1], T)
                Z = dot_d(fwd[1], bwd[1])
                d_by_i[iy0] = [dot_d([fwd[d][j] * bwd[d][j] for j in range(8)], q8_def) / Z for d in range(1, D + 1)]
            w_calc = [abs(d_by_i[1][d] - d_by_i[0][d]) for d in range(D)]
            if plant == 6 and row["kappa"] == 1.0 and row["beta"] == 8.0:
                require(float(w_calc[-1]) > 1e-10, "NC6 planted Q8 beta=8 d=5 no-decay rejected")
            require(all(w_calc[i + 1] < w_calc[i] for i in range(D - 1)), "Q8 non-monotone")
            for a, b in zip(w_calc, row["worst_deltas_d1_to_d5"]):
                require(abs(float(a) - b) / max(abs(b), 1e-300) < 1e-11, "Q8 delta drift")

    # 2D. Test 2: 4D Pocket Instability (42 Hessian pairs + 256-point quadrature)
    t2 = data["test2_continuous_pocket_instability"]
    require(len(t2["hessian_table"]) == 42, "Expected 42 pocket Hessian entries")
    eps = 1e-4
    for entry in t2["hessian_table"]:
        nb, kp = int(entry["n_bad"]), float(entry["kappa"])
        s_ex = 6.0 - 2.0 * nb + kp
        if plant == 7 and nb == 4 and kp == 0.5:
            require(s_ex > 0.0, "NC7 planted n_bad=4, kappa=0.5 stable pocket rejected")
        require(entry["kappa_crit"] == max(0, 2 * nb - 6) and abs(entry["s_eff_exact"] - s_ex) < 1e-12, "Pocket formula mismatch")
        v_p = s_ex * (1.0 - math.cos(eps))
        h_diag = 2.0 * v_p / (eps * eps)
        require(abs(h_diag - entry["lam_min_su2_fd"]) < 1e-7 and abs(h_diag - s_ex) < 1e-6, "Pocket FD Hessian mismatch")

    N_q = 256
    phi_su2 = [(k + 0.5) * (math.pi / N_q) for k in range(N_q)]
    cos_su2 = [math.cos(p) for p in phi_su2]
    weyl_su2 = [(2.0 / math.pi) * (math.sin(p) ** 2) * (math.pi / N_q) for p in phi_su2]
    for reg in t2["quad_regimes"]:
        s_eff = float(reg["s_eff"])
        for r in reg["rows"]:
            beta = float(r["beta"])
            a2 = [beta * s_eff * c for c in cos_su2]
            m2 = max(a2)
            w2 = [weyl_su2[k] * math.exp(a2[k] - m2) for k in range(N_q)]
            e2 = sum(w2[k] * cos_su2[k] for k in range(N_q)) / sum(w2)
            require(abs(e2 - r["E_cos_SU2"]) < 1e-12, f"Test 2 quadrature drift in {reg['regime']}")

    # 2E. Test 3: Continuous Multi-Depth SU(2) Collar (flat face vs unbuffered pocket at beta = 16)
    su2_f = data["test3_continuous_multidepth_collar"]["SU2_flat_face"]
    su2_p = data["test3_continuous_multidepth_collar"]["SU2_unbuffered_pocket"]
    require(all(r["alpha_d1_to_d5"] > 1.65 for r in su2_f), "SU(2) flat-face decay rate check failed")
    require(su2_p[-1]["E_minus"][0] < -0.94 and su2_p[-1]["deltas"][0] > 1.92 and su2_p[-1]["alpha_d2_to_d5"] > 1.99, "SU(2) unbuffered pocket flip/recovery check failed")

    # 2F. Test 4: Frustrated 2-Link SU(2) Model A & Model B (S^2 Goldstone Zero-Mode Manifold)
    I2: Mat2 = (1 + 0j, 0j, 0j, 1 + 0j)
    mI: Mat2 = (-1 + 0j, 0j, 0j, -1 + 0j)
    si: Mat2 = (0j, 1j, 1j, 0j)
    sj: Mat2 = (0j, 1 + 0j, -1 + 0j, 0j)
    sk: Mat2 = (1j, 0j, 0j, -1j)
    B1, B2 = (si, sj, mI), (sj, sk, mI)

    def eval_A(u1: Mat2, u2: Mat2, kp: float) -> float:
        e = 1.0 - mat2_re_tr_half(mat2_mul(u1, mat2_dag(u2)))
        u1d, u2d = mat2_dag(u1), mat2_dag(u2)
        for S in B1:
            e += 1.0 - mat2_re_tr_half(mat2_mul(S, u1d))
        for S in B2:
            e += 1.0 - mat2_re_tr_half(mat2_mul(S, u2d))
        return e + kp * ((1.0 - mat2_re_tr_half(u1)) + (1.0 - mat2_re_tr_half(u2)))

    def eval_B(u1: Mat2, u2: Mat2, kp: float) -> float:
        return (1.0 + mat2_re_tr_half(mat2_mul(u1, mat2_dag(u2)))) + kp * ((1.0 - mat2_re_tr_half(u1)) + (1.0 - mat2_re_tr_half(u2)))

    def lie_grad_hess(model: str, u1: Mat2, u2: Mat2, kp: float, h: float = 1e-4) -> tuple[list[float], list[list[float]]]:
        fn = eval_A if model == "A" else eval_B

        def f(d: list[float]) -> float:
            return fn(mat2_mul(u1, su2_exp(d[0], d[1], d[2])), mat2_mul(u2, su2_exp(d[3], d[4], d[5])), kp)

        e0 = f([0.0] * 6)
        g = [0.0] * 6
        H = [[0.0] * 6 for _ in range(6)]
        for i in range(6):
            ep = [h if k == i else 0.0 for k in range(6)]
            em = [-h if k == i else 0.0 for k in range(6)]
            fp, fm = f(ep), f(em)
            g[i] = (fp - fm) / (2.0 * h)
            H[i][i] = (fp - 2.0 * e0 + fm) / (h * h)
            for j in range(i + 1, 6):
                pp = [ep[k] + (h if k == j else 0.0) for k in range(6)]
                pm = [ep[k] - (h if k == j else 0.0) for k in range(6)]
                mp = [em[k] + (h if k == j else 0.0) for k in range(6)]
                mm = [em[k] - (h if k == j else 0.0) for k in range(6)]
                H[i][j] = H[j][i] = (f(pp) - f(pm) - f(mp) + f(mm)) / (4.0 * h * h)
        return g, H

    t4 = data["test4_nonabelian_q8_su2_2link_collar"]
    for row in t4["model_A_noncomm_q8_pocket"]:
        kp = float(row["kappa"])
        u1, u2 = su2_from_quat(row["u1_quat"]), su2_from_quat(row["u2_quat"])
        e_chk = eval_A(u1, u2, kp)
        g, H = lie_grad_hess("A", u1, u2, kp)
        _, Hi = lie_grad_hess("A", I2, I2, kp)
        gn = math.sqrt(sum(x * x for x in g))
        ev_m = jacobi_eigvalsh(H)
        ev_i = jacobi_eigvalsh(Hi)
        require(abs(e_chk - row["E_min"]) < 1e-10 and gn < 1e-6, f"Model A stationarity failed at kappa={kp}")
        require(abs(ev_m[0] - row["lam_min_at_min"]) < 1e-6 and abs(ev_i[0] - row["lam_min_at_I"]) < 1e-6, f"Model A Hessian drift at kappa={kp}")
        require(ev_m[0] > 1.25, f"Model A local curvature not positive at kappa={kp}")

    axes_s2 = [
        (0.0, 0.0, 1.0), (1.0, 0.0, 0.0), (0.0, 1.0, 0.0),
        (1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0)),
        (1.0 / math.sqrt(14.0), 2.0 / math.sqrt(14.0), 3.0 / math.sqrt(14.0)),
        (-2.0 / math.sqrt(29.0), 3.0 / math.sqrt(29.0), -4.0 / math.sqrt(29.0)),
    ]
    zmodes: list[int] = []
    for row in t4["model_B_frustrated_shared_plaquette"]:
        kp = float(row["kappa"])
        exact_e = (2.0 * kp - 0.5 * kp * kp) if kp < 2.0 else 2.0
        stored_e = float(row["E_min_exact_formula"])
        if plant == 9 and kp == 0.5:
            stored_e = 0.874  # NC9: corrupt S^2 E_min formula
        require(abs(stored_e - exact_e) < 1e-14 and abs(row["E_min"] - exact_e) < 1e-13, f"Model B E_min mismatch at kappa={kp}")
        th = math.acos(min(1.0, kp / 2.0))
        for nx, ny, nz in axes_s2:
            ev_ax = eval_B(su2_exp(th * nx, th * ny, th * nz), su2_exp(-th * nx, -th * ny, -th * nz), kp)
            require(abs(ev_ax - exact_e) < 1e-14, f"Model B S^2 rotational invariance failed at kappa={kp}")
        nx, ny, nz = axes_s2[4]
        u1b, u2b = su2_exp(th * nx, th * ny, th * nz), su2_exp(-th * nx, -th * ny, -th * nz)
        gb, Hb = lie_grad_hess("B", u1b, u2b, kp)
        _, Hbi = lie_grad_hess("B", I2, I2, kp)
        evb, evbi = jacobi_eigvalsh(Hb), jacobi_eigvalsh(Hbi)
        nz_cnt = sum(1 for v in evb if abs(v) < 1e-4)
        if plant == 8 and kp == 1.0:
            require(nz_cnt == 0, "NC8 planted Model B kappa=1 zero Goldstone modes rejected")
        require(nz_cnt == row["n_zero_modes_at_min"], f"Model B zero-mode count mismatch at kappa={kp}")
        require(abs(evbi[0] - (kp - 2.0)) < 1e-5, f"Model B lam_min at (I,I) mismatch at kappa={kp}")
        zmodes.append(nz_cnt)
    require(zmodes == [3, 2, 2, 3, 0], f"Model B S^2 zero-mode signature mismatch: {zmodes}")

    return {"gauge_sizes": 3, "pocket_pairs": 42, "model_b_zmodes": zmodes}


# ---------------------------------------------------------------------------
# Stage 3: Manuscript, README, Bridge & Lean Header Axiom Parity
# ---------------------------------------------------------------------------

def check_lean_header_axiom_parity(
    lean_src: str,
    expected_empty_count: int,
    expected_propext_count: int,
    expected_pq_count: int,
) -> None:
    m = re.search(r"/-(.*?)-/", lean_src, re.S)
    require(m is not None, "lean/YMUvInterfaceCertified.lean missing leading /- ... -/ header comment")
    header = m.group(1)
    require(
        bool(re.search(r"(?:zero|0)\s+`?Classical\.choice`?", header, re.I)),
        "lean/YMUvInterfaceCertified.lean header missing explicit zero Classical.choice statement",
    )
    if expected_pq_count > 0:
        require(
            not re.search(r"(?:zero|0)\s+`?Quot\.sound`?", header, re.I),
            "lean/YMUvInterfaceCertified.lean header falsely claims zero Quot.sound while "
            f"{expected_pq_count} target theorem(s) depend on [propext, Quot.sound]",
        )
        require(
            f"{expected_pq_count} targets `[propext, Quot.sound]`" in header
            and f"{expected_propext_count} targets `[propext]`" in header
            and f"{expected_empty_count} targets `[]`" in header,
            "lean/YMUvInterfaceCertified.lean header missing exact axiom breakdown "
            f"({expected_pq_count} [propext, Quot.sound], {expected_propext_count} [propext], {expected_empty_count} [])",
        )


def run_stage_3_parity(plant: int = 0) -> dict[str, str]:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    lean_src = (LEAN_DIR / "YMUvInterfaceCertified.lean").read_text(encoding="utf-8")

    if plant == 11:
        ms = ms.replace("409.34", "409.33", 1)
    elif plant == 12:
        lean_src = lean_src.replace(
            "Exact target axiom breakdown: 13 targets `[propext, Quot.sound]`, 3 targets `[propext]`, 3 targets `[]`.",
            "Exact target axiom breakdown: zero `Quot.sound`.",
            1,
        )

    for label, txt in (("MANUSCRIPT.md", ms), ("README.md", rd)):
        for tok in (
            "64.4550",
            "1073.58",
            "3474.77",
            "4715.45",
            "409.34",
            "5,885.59",
            "15,004.58",
            "63.84",
            "55.5068",
            "43.2177",
            "0.112158",
            "0.5325",
            "0.7230",
            str(EXPECTED_LEAN_CONSTANTS),
            str(len(PINNED_LEAN_HELPER_DEF_SHA256)),
            EXPECTED_LF2_SHA256,
            EXPECTED_LF1_SHA256,
            "3456e5e75cf8d4cd558955a5c7638fba2d68f464",
            "PROVED",
            "COMPUTED",
            "CONDITIONAL",
            "CITED",
            "OPEN",
        ):
            require(tok in txt, f"{label} missing required constant/hash/tag {tok!r}")
        require(
            bool(re.search(r"root\s+cryptographic(?:\s+integrity)?\s+anchor", txt, re.I)),
            f"{label} missing root cryptographic integrity anchor statement",
        )

    # Check both Section 1.1 headline and Section 3.2 Regime C crossover table row in MANUSCRIPT.md
    require(
        r"down to $\hat{\beta} = 409.34$" in ms,
        "MANUSCRIPT.md Section 1.1 missing exact headline crossover 409.34",
    )
    require(
        bool(re.search(r"Direct \$\\mathrm\{monitor\}\^2\$, \$D\^4 = 81, c = 1\$\s*\|\s*`2`[^\n]*\|\s*`409\.34`", ms)),
        "MANUSCRIPT.md missing exact D^4=81 c=1 alpha=2 row with 409.34",
    )

    ms_h1 = next((ln for ln in ms.splitlines() if ln.startswith("# ")), "")
    rd_h1 = next((ln for ln in rd.splitlines() if ln.startswith("# ")), "")
    require(bool(ms_h1) and ms_h1 == rd_h1, f"H1 title mismatch between MANUSCRIPT.md and README.md: {ms_h1!r} vs {rd_h1!r}")

    bridge_axioms: dict[str, str] = {}
    for line in ms.splitlines():
        if not line.strip().startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 4:
            continue
        for tname in LEAN_TARGETS:
            short = tname.split(".", 1)[1]
            if f"`{short}`" in cells[0] or f"`{tname}`" in cells[0]:
                ax_cell = None
                for c in cells[1:]:
                    m = re.search(r"\[([^\]]*)\]", c)
                    if m is not None:
                        ax_cell = m.group(1).strip()
                        break
                require(ax_cell is not None, f"Bridge row for {tname} missing [...] axiom declaration")
                bridge_axioms[tname] = ax_cell

    require(
        set(bridge_axioms) == set(LEAN_TARGETS),
        f"MANUSCRIPT.md Bridge table parsed {len(bridge_axioms)}/{len(LEAN_TARGETS)} targets: "
        f"missing={sorted(set(LEAN_TARGETS) - set(bridge_axioms))}",
    )
    for tname, want_ax in EXPECTED_TARGET_AXIOMS.items():
        require(
            bridge_axioms[tname] == want_ax,
            f"Bridge axiom mismatch on {tname}: got [{bridge_axioms[tname]}], expected [{want_ax}]",
        )

    n_empty = sum(1 for v in bridge_axioms.values() if v == "")
    n_propext = sum(1 for v in bridge_axioms.values() if v == "propext")
    n_pq = sum(1 for v in bridge_axioms.values() if v == "propext, Quot.sound")
    require(
        n_empty == 3 and n_propext == 3 and n_pq == 13,
        f"Bridge axiom breakdown mismatch: []={n_empty}, [propext]={n_propext}, [propext, Quot.sound]={n_pq}",
    )
    check_lean_header_axiom_parity(lean_src, n_empty, n_propext, n_pq)
    return bridge_axioms


# ---------------------------------------------------------------------------
# Stage 4: Planted Python Negative Controls (Isolated `python -O -I`)
# ---------------------------------------------------------------------------

def run_stage_4_planted_python() -> int:
    total_controls = 12
    for pid in range(1, total_controls + 1):
        proc = subprocess.run(
            [sys.executable, "-O", "-I", str(Path(__file__).resolve()), "--plant", str(pid), "--skip-lean"],
            cwd=str(BUNDLE_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
            timeout=120,
        )
        require(
            proc.returncode == 1,
            f"Planted Python control NC{pid} did not fail with exit 1 (got rc={proc.returncode}): "
            f"{(proc.stdout + proc.stderr).strip()[:200]}",
        )
    return total_controls


# ---------------------------------------------------------------------------
# Stage 5: Standalone Zero-Mathlib Lean 4.34.1 Kernel Replay (B3+ & B4+)
# ---------------------------------------------------------------------------

def build_lean_env(lean_bin: str, tmp_dir: Path) -> dict[str, str]:
    env = os.environ.copy()
    lean_dir = str(Path(lean_bin).resolve().parent)
    existing_path = env.get("PATH", "")
    env["PATH"] = f"{lean_dir}{os.pathsep}{existing_path}" if existing_path else lean_dir
    env["LEAN_PATH"] = str(tmp_dir)
    pref = subprocess.run(
        [lean_bin, "--print-prefix"],
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
        timeout=30,
    )
    if pref.returncode == 0 and pref.stdout.strip():
        env["LEAN_SYSROOT"] = pref.stdout.strip()
    return env


def _verify_lean_binary(cand: Path, source_label: str) -> tuple[str, str]:
    require(cand.is_file(), f"{source_label} Lean binary does not exist: {cand}")
    cstr = str(cand.resolve())
    env = os.environ.copy()
    cdir = str(Path(cstr).parent)
    env["PATH"] = f"{cdir}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else cdir
    try:
        proc = subprocess.run(
            [cstr, "--version"],
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
            timeout=30,
        )
    except OSError as exc:
        raise VerificationError(f"{source_label} Lean binary failed to execute ({cstr}): {exc}") from exc
    out = (proc.stdout + proc.stderr).strip()
    ver = out.splitlines()[0] if out else ""
    require(
        proc.returncode == 0 and EXPECTED_LEAN_VERSION in ver,
        f"{source_label} Lean binary at {cstr} failed version check "
        f"(expected {EXPECTED_LEAN_VERSION}, rc={proc.returncode}, output={ver!r})",
    )
    return cstr, ver


def locate_lean_4341(explicit: str | None) -> tuple[str, str]:
    if explicit is not None:
        require(bool(explicit.strip()), "Explicit --lean path must not be empty")
        return _verify_lean_binary(Path(explicit), "Explicit --lean")

    env_bin = os.environ.get("LEAN_BIN")
    if env_bin is not None:
        require(bool(env_bin.strip()), "Environment LEAN_BIN is set but empty")
        return _verify_lean_binary(Path(env_bin), "Environment LEAN_BIN")

    candidates: list[Path] = []
    home = Path.home()
    for rel in (
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean.exe",
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean",
        ".elan/bin/lean.exe",
        ".elan/bin/lean",
    ):
        candidates.append(home / rel)
    w = shutil.which("lean")
    if w:
        candidates.append(Path(w))

    seen: set[str] = set()
    for cand in candidates:
        if not cand.is_file():
            continue
        cstr = str(cand.resolve())
        if cstr in seen:
            continue
        seen.add(cstr)
        try:
            return _verify_lean_binary(Path(cstr), "Discovered")
        except VerificationError:
            continue
    raise VerificationError(f"Pinned Lean {EXPECTED_LEAN_VERSION} executable not found (pass --lean or set LEAN_BIN)")


def verify_lean_4341(explicit_lean: str | None, bridge_axioms: dict[str, str]) -> None:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_sha = sha256_file(Path(lean_bin))
    print(f"  [Stage 5 Lean] LEAN_VERSION_OK ({ver_str} | sha256={lean_sha[:16]}...)")

    with tempfile.TemporaryDirectory(prefix="gcy_ym_uv_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in (
            "YMUvInterfaceCertified.lean",
            "YMUvInterfaceCertified_planted_fail.lean",
            "CheckReplay.lean",
        ):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = build_lean_env(lean_bin, tmp)

        comp = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "YMUvInterfaceCertified.olean"),
                str(tmp / "YMUvInterfaceCertified.lean"),
            ],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(comp.returncode == 0, f"Lean compile failed (rc={comp.returncode}): {comp.stdout}\n{comp.stderr}")
        require(
            (comp.stdout + comp.stderr).strip() == "",
            f"Lean compile emitted unexpected warnings/output: {comp.stdout}\n{comp.stderr}",
        )
        print("  [Stage 5 Lean] LEAN_COMPILE_OK (0 errors, 0 warnings)")

        rep = subprocess.run(
            [
                lean_bin, "--run", str(tmp / "CheckReplay.lean"),
                "--emit-canonical", "YMUvInterfaceCertified", *LEAN_TARGETS,
            ],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, f"Unexpected Classical.choice in replay output: {rep.stdout}")

        decl_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
        require(len(decl_lines) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}")

        empty_cnt = propext_cnt = pq_cnt = 0
        seen_decls: set[str] = set()
        for dl in decl_lines:
            m = re.fullmatch(r"DECL_OK (\S+) axioms=\[(.*?)\] type_sha256=([0-9a-f]{64})", dl)
            require(m is not None, f"Malformed DECL_OK line: {dl}")
            decl_name, ax_str, type_hash = m.group(1), m.group(2), m.group(3)
            require(decl_name in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected target declaration: {decl_name}")
            require(
                type_hash == PINNED_LEAN_TARGET_TYPE_SHA256[decl_name],
                f"Pinned type hash mismatch on {decl_name}: got {type_hash}, expected {PINNED_LEAN_TARGET_TYPE_SHA256[decl_name]}",
            )
            expected_ax = EXPECTED_TARGET_AXIOMS[decl_name]
            require(
                ax_str == expected_ax,
                f"Exact axiom set mismatch on {decl_name}: live DECL_OK has [{ax_str}], expected [{expected_ax}]",
            )
            require(
                decl_name in bridge_axioms and ax_str == bridge_axioms[decl_name],
                f"Live DECL_OK axioms [{ax_str}] != MANUSCRIPT.md Bridge axioms "
                f"[{bridge_axioms.get(decl_name, '<missing>')}] on {decl_name}",
            )
            seen_decls.add(decl_name)
            if ax_str == "":
                empty_cnt += 1
            elif ax_str == "propext":
                propext_cnt += 1
            else:
                pq_cnt += 1

        require(seen_decls == set(LEAN_TARGETS), f"Target set mismatch: {sorted(seen_decls)}")
        require(
            empty_cnt == 3 and propext_cnt == 3 and pq_cnt == 13,
            f"Unexpected axiom breakdown: []={empty_cnt}, [propext]={propext_cnt}, [propext, Quot.sound]={pq_cnt}",
        )
        check_lean_header_axiom_parity(
            (LEAN_DIR / "YMUvInterfaceCertified.lean").read_text(encoding="utf-8"),
            empty_cnt,
            propext_cnt,
            pq_cnt,
        )

        seen_canon_targets: set[str] = set()
        seen_canon_helpers: set[str] = set()
        for raw_ln in rep.stdout.splitlines():
            ln = raw_ln.strip()
            if ln.startswith("CANONICAL_TARGET "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected canonical target: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                require(py_h == PINNED_LEAN_TARGET_TYPE_SHA256[nm], f"Python canonical target SHA-256 mismatch on {nm}: {py_h}")
                seen_canon_targets.add(nm)
            elif ln.startswith("CANONICAL_HELPER "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_HELPER_DEF_SHA256, f"Unexpected canonical helper: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                require(py_h == PINNED_LEAN_HELPER_DEF_SHA256[nm], f"Python canonical helper SHA-256 mismatch on {nm}: {py_h}")
                seen_canon_helpers.add(nm)

        require(seen_canon_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256), "Missing canonical target lines")
        require(seen_canon_helpers == set(PINNED_LEAN_HELPER_DEF_SHA256), "Missing canonical helper lines")

        replay_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")]
        require(len(replay_lines) == 1, f"Missing KERNEL_REPLAY_OK in replay output: {rep.stdout}")
        rl = replay_lines[0]
        require(
            f"constants={EXPECTED_LEAN_CONSTANTS}" in rl
            and "targets=19" in rl
            and "pinnedTypes=19" in rl
            and f"pinnedHelpers={len(PINNED_LEAN_HELPER_DEF_SHA256)}" in rl
            and "classicalChoice=0" in rl
            and "trustLevel=0" in rl,
            f"Unexpected replay summary: {rl}",
        )
        print(
            f"  [Stage 5 Lean] {rl} (13 [propext, Quot.sound], 3 [propext], 3 [], "
            f"bridge axiom cross-check 19/19 OK, Python SHA-256 cross-check "
            f"19+{len(PINNED_LEAN_HELPER_DEF_SHA256)}/{19 + len(PINNED_LEAN_HELPER_DEF_SHA256)} OK)"
        )

        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "YMUvInterfaceCertified_planted_fail.lean")],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(plant_proc.returncode != 0, "Planted Lean controls unexpectedly compiled with exit 0")
        p_out = plant_proc.stdout + "\n" + plant_proc.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(refuted == 10, f"Expected 10/10 standalone planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        print(f"  [Stage 5 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (10/10 standalone controls refuted, exit={plant_proc.returncode})")


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert pure-Python stdlib + Lean 4.34.1 offline verifier for gcy-p73-ym-uv-interface-v1."
    )
    ap.add_argument("--exact-stdlib", action="store_true", help="Explicitly confirm pure-Python stdlib exact mode (always active)")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation and kernel replay stage")
    ap.add_argument("--only-lean", action="store_true", help="Run integrity, parity, and Lean 4.34.1 replay stages only")
    ap.add_argument("--skip-planted", action="store_true", help="Skip spawning isolated planted Python negative controls")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fails closed if invalid)")
    ap.add_argument("--plant", type=int, default=0, help="Run isolated planted Python negative control 1..12")
    args = ap.parse_args()

    t0 = time.perf_counter()
    try:
        if args.plant != 0:
            p = args.plant
            if p == 10:
                check_manifest_and_sha256(plant=10)
            elif p in (1, 2, 3, 4):
                run_stage_1_lf2_decimal(plant=p)
            elif p in (5, 6, 7, 8, 9):
                run_stage_2_lf1_and_gauge(plant=p)
            elif p in (11, 12):
                run_stage_3_parity(plant=p)
            else:
                raise VerificationError(f"Unknown planted control id: {p}")
            sys.stderr.write(f"ERROR: Planted control NC{p} unexpectedly succeeded\n")
            return 2

        require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p73-ym-uv-interface-v1 ({mode}, exact-stdlib=True)")

        ts = time.perf_counter()
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256(plant=0)
        dt0 = time.perf_counter() - ts
        print(
            f"  [Stage 0 Integrity] PASS ({dt0:.2f}s): AST_ASSERTS=0 | exact {len(EXPECTED_FILES)} files & "
            f"{len(EXPECTED_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed} sealed) | 2/2 data JSON hashes pinned"
        )

        if not args.only_lean:
            ts = time.perf_counter()
            s1 = run_stage_1_lf2_decimal(plant=0)
            dt1 = time.perf_counter() - ts
            print(
                f"  [Stage 1 LF-2 & RP Decimal] PASS ({dt1:.2f}s): {s1['roots']}/34 95-digit Decimal roots "
                f"(max_res={s1['max_res']:.2e}) | 8/8 outward-rounded 4D SU(2) RP thresholds OK "
                f"(ratio={s1['rp_ratio']:.3f}x) | RG steps & HasExcitations amplitudes OK"
            )

            ts = time.perf_counter()
            s2 = run_stage_2_lf1_and_gauge(plant=0)
            dt2 = time.perf_counter() - ts
            print(
                f"  [Stage 2 LF-1, Gauge Hessian & S^2] PASS ({dt2:.2f}s): {s2['gauge_sizes']}/3 2D U(1) axial-tree "
                f"LDL^T Hessians (0 zero modes) | 128-pt cosine OK | 180-digit Z_2/Q_8 collars OK | "
                f"{s2['pocket_pairs']}/42 pocket Hessians OK | Model B S^2 zero modes {s2['model_b_zmodes']} OK"
            )

        ts = time.perf_counter()
        bridge_axioms = run_stage_3_parity(plant=0)
        dt3 = time.perf_counter() - ts
        print(
            f"  [Stage 3 Parity] PASS ({dt3:.2f}s): Computed <-> Lean header & axioms <-> MANUSCRIPT.md <-> README.md exact parity "
            f"({len(bridge_axioms)}/19 bridge axioms parsed)"
        )

        n_planted = 0
        if not args.only_lean and not args.skip_planted:
            ts = time.perf_counter()
            n_planted = run_stage_4_planted_python()
            dt4 = time.perf_counter() - ts
            print(
                f"  [Stage 4 Planted Python] PASS ({dt4:.2f}s): {n_planted}/{n_planted} isolated "
                f"`python -O -I` planted controls rejected (exit=1)"
            )

        if args.skip_lean:
            print(
                f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; exact_stdlib=1 planted={n_planted} "
                f"elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
            )
            return 0

        ts = time.perf_counter()
        verify_lean_4341(args.lean, bridge_axioms)
        dt5 = time.perf_counter() - ts
        print(
            f"ALL_BUNDLE_CHECKS_PASSED (exact_stdlib=1 planted_python={n_planted} planted_lean=10 "
            f"lean_sec={dt5:.2f}s elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
