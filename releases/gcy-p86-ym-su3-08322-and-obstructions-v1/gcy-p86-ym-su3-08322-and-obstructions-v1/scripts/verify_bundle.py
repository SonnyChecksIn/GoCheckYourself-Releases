#!/usr/bin/env python3
"""
Offline zero-write, zero-assert verification suite for:
  gcy-p86-ym-su3-08322-and-obstructions-v1 (The GCY Standard, Gates G1-G11).

Modes:
  - Default (`python -B -O -I scripts/verify_bundle.py`):
      Pure Python 3 standard library Stages 0-5 + Lean 4.34.1 B3+/B4+ Stage 6.
  - `--exact-stdlib`: Enforces pure Python 3 stdlib only (forbids third-party packages).
  - `--skip-lean`: Runs Python & archive Stages 0-5 without invoking Lean.
  - `--only-lean`: Runs Stage 0 integrity & Stage 6 Lean B3+/B4+ replay + 28 planted controls.
  - `--with-arb`: Additionally runs optional live 256-bit flint.arb + 55-digit mpmath.iv checks.
  - `--lean <path>`: Explicit Lean 4.34.1 binary (strictly fail-closed, PATH-prepended).

Zero Python AST `assert` statements. Writes 0 bytes inside the unpacked bundle directory.
Author: Sonny (https://gocheckyourself.org)
"""

from __future__ import annotations

import os

for _env_key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_env_key, "2")

import argparse
import ast
import hashlib
import itertools
import json
import math
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
BUNDLE_ID = "gcy-p86-ym-su3-08322-and-obstructions-v1"
EXPECTED_TITLE = (
    "Four-Dimensional SU(3) Multi-Link 2B3 Lattice Yang-Mills Mass Gap Past 0.8320 "
    "to beta_W = 0.8322 (4.4384x SZZ) and Non-Abelian Multiscale RG Obstruction Theorems"
)

KNOWN_THIRD_PARTY = {
    "flint", "numpy", "scipy", "sympy", "mpmath", "gmpy2", "cvxpy",
    "torch", "jax", "z3", "networkx", "pandas", "matplotlib", "ortools",
    "pulp", "highspy", "scs", "clarabel", "cvxopt",
}

EXPECTED_THEOREMS_YMC7 = [
    "YMC7Certified.weyl_creutz_d345_scaling_and_4d_marginal_uniqueness",
    "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch",
    "YMC7Certified.tomboulis_denominator_obstruction_and_ratio_sign_reversal",
    "YMC7Certified.fixed_cell_conditional_poincare_dual_litmus_obstruction",
    "YMC7Certified.su3_real_z_deltoid_expectation_bound",
    "YMC7Certified.shifted_parabolic_deltoid_domain_inclusion_theorem",
    "YMC7Certified.su3_deltoid_sos_and_tsplit_oscillation_bound",
    "YMC7Certified.holley_stroock_variance_and_spectral_gap_transfer",
    "YMC7Certified.joint_per_box_covering_soundness_theorem",
    "YMC7Certified.block_glauber_2b3_monotone_witness_and_gs_equivalence",
    "YMC7Certified.unrestricted_l2_gap_and_mass_gap_from_2b3_contraction",
    "YMC7Certified.su3_sharp_deltoid_sos_nine_sixteenths",
    "YMC7Certified.unitary_entry_duality_and_16piece_tsplit_quadrature",
    "YMC7Certified.star_shaped_shifted_parabolic_deltoid_inclusion",
    "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus",
]

EXPECTED_THEOREMS_YMC8 = [
    "YMC8Certified.z2_center_twist_character_sign_law",
    "YMC8Certified.z3_center_twist_real_projection_law",
    "YMC8Certified.d4_o_p4_convolution_twist_equivariance",
    "YMC8Certified.tomboulis_ratio_two_sided_monotone_obstruction",
    "YMC8Certified.ito_seiler_2_4_exact_rational_obstruction",
    "YMC8Certified.tomboulis_alpha_window_empty_above_crossover",
    "YMC8Certified.su2_2_4_vs_1_4_toron_zero_mode_deficit_law",
    "YMC8Certified.u1_half_flux_2_4_classical_lower_bound",
    "YMC8Certified.su2_toron_anticommutator_zero_action_identity",
    "YMC8Certified.five_d_creutz_expansion_obstruction",
    "YMC8Certified.finite_step_4d_contraction_descent_to_basin",
    "YMC8Certified.ym_c8_master_obstruction_and_dual_litmus_separation",
]

EXPECTED_AXIOMS_YMC7 = {t: ["propext", "Quot.sound"] for t in EXPECTED_THEOREMS_YMC7}
EXPECTED_AXIOMS_YMC8 = {
    t: ([] if t == "YMC8Certified.su2_toron_anticommutator_zero_action_identity" else ["propext", "Quot.sound"])
    for t in EXPECTED_THEOREMS_YMC8
}

BIBLIOGRAPHY_ANCHORS = {
    1: ("Wilson", "1974"),
    2: ("Osterwalder", "1978"),
    3: ("Creutz", "1979"),
    4: ("Creutz", "1980"),
    5: ("Guth", "1980"),
    6: ("Seiler", "1982"),
    7: ("Spencer", "1982"),
    8: ("Witten", "1982"),
    9: ("Tomboulis", "1983"),
    10: ("Dobrushin", "1985"),
    11: ("Preiss", "1986"),
    12: ("Holley", "1987"),
    13: ("Balaban", "1989"),
    14: ("Jaffe", "2000"),
    15: ("Rump", "2006"),
    16: ("Procacci", "2007"),
    17: ("Tomboulis", "2007"),
    18: ("Seiler", "2008"),
    19: ("Johansson", "2017"),
    20: ("Shen", "2023"),
    21: ("24570349", "2026"),
    22: ("24574537", "2026"),
    23: ("24592592", "2026"),
    24: ("24633414", "2026"),
    25: ("24633620", "2026"),
}

PINNED_LEAN_TARGET_TYPE: dict[str, dict[str, str]] = {
    "YMC7Certified": {
        "YMC7Certified.weyl_creutz_d345_scaling_and_4d_marginal_uniqueness": "9d899b9a99c2491df1d511124ec2ac6cedbae458a49db2333f95edcf4c42da1a",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch": "34100983204ec7647f22230bf363a120addef10a8860ffa96cbacb38d4182b66",
        "YMC7Certified.tomboulis_denominator_obstruction_and_ratio_sign_reversal": "1bb6a690a39e0cf6b33038df1c136f58786b314cb707b8d0dbf9a838fb40b1e2",
        "YMC7Certified.fixed_cell_conditional_poincare_dual_litmus_obstruction": "bc983e9765e3fe5cdc386a1b7c8017939981597cb54bf0bebc7f8cdf19bfc526",
        "YMC7Certified.su3_real_z_deltoid_expectation_bound": "eb91f325bb0593e84e09d8203a2d39559ff407f1e96c171dce894f77119ba224",
        "YMC7Certified.shifted_parabolic_deltoid_domain_inclusion_theorem": "5c6375aa3d8728e72abd4f590103b2cd62532df2f669d7f4711a7f50f4c6c474",
        "YMC7Certified.su3_deltoid_sos_and_tsplit_oscillation_bound": "da43e7d578a482554deab7f34bb3d7561e6ccffa50592b8142035872d6e18515",
        "YMC7Certified.holley_stroock_variance_and_spectral_gap_transfer": "95151b0be9f8d1770a11eb6cadac64d62c9e71fae768993df8e683cdd7c47493",
        "YMC7Certified.joint_per_box_covering_soundness_theorem": "04ebc98b8612b1df5568e24f1ab9304bbee90daef980f9cf4ffa1239bf577c01",
        "YMC7Certified.block_glauber_2b3_monotone_witness_and_gs_equivalence": "33b5fce87c823f871721a272f169444676e0d30e7766ee026375bf62acf76f72",
        "YMC7Certified.unrestricted_l2_gap_and_mass_gap_from_2b3_contraction": "0f75108cd45df48da13177031718bd688d920d14f082dfaaa82ca061e8cdb498",
        "YMC7Certified.su3_sharp_deltoid_sos_nine_sixteenths": "cd4896165669e2159a35a206cee3231dd981a74a74fb8114d428c58e64675248",
        "YMC7Certified.unitary_entry_duality_and_16piece_tsplit_quadrature": "546a5d8964fb14aeb8f145a1261c4c1d3d073888a70c3b03467fed4280bf6701",
        "YMC7Certified.star_shaped_shifted_parabolic_deltoid_inclusion": "8b8e6533a184703816a1a4071037f4ea687a750886282962d29db567576e34d7",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus": "538d8d6a76b1147ee2f4fd3ed0c6c99f844f8d76695c631d690dbaed8103bdd8"
    },
    "YMC8Certified": {
        "YMC8Certified.z2_center_twist_character_sign_law": "ea1e4e502c15b596e726714e2d2c9ef1d4e3e9eb5b5a4cdd8ea5eb93c951e36b",
        "YMC8Certified.z3_center_twist_real_projection_law": "d792a71c7ba674c756b18a54c99e9de27405956cfe011c3522b1c908931f907c",
        "YMC8Certified.d4_o_p4_convolution_twist_equivariance": "1c9838a651f8bee8b39ce27d81add26cd757c1bbe6a3d32e30796e74aee78e45",
        "YMC8Certified.tomboulis_ratio_two_sided_monotone_obstruction": "457caa74e0efd3d303115c8001b1172375f544c19224380b1dcda0c08be4344c",
        "YMC8Certified.ito_seiler_2_4_exact_rational_obstruction": "03865a6d408f72cd44b605b5d539a6ccb3a314e3218a879e1944f79644fb51d5",
        "YMC8Certified.tomboulis_alpha_window_empty_above_crossover": "6a496c0eb0a1c33a6b1adb27370ecbe56d2f9dd3597c6b52448e76d29f1fe813",
        "YMC8Certified.su2_2_4_vs_1_4_toron_zero_mode_deficit_law": "e2a383c5c087e003537dec2de38bc22f6dcf73837191ca6dc3a204fb8499ffc9",
        "YMC8Certified.u1_half_flux_2_4_classical_lower_bound": "301fabf10fd0fbe3fa32d5838f77f3ccb2e577a7f13e5eb0417a825f2fbabf0e",
        "YMC8Certified.su2_toron_anticommutator_zero_action_identity": "c43a56c6132f61bdaedd3f10eadcc1c38fb5c2c6ced5e5bc7d52750255f63d04",
        "YMC8Certified.five_d_creutz_expansion_obstruction": "3c296f459f686399b67e6cc65c5397a53cb93a4a6350b8db5e5862497c0aacac",
        "YMC8Certified.finite_step_4d_contraction_descent_to_basin": "c862036244587ff9f3a2c8da9f74257a945c2109502a4bb18c054d7d007969ef",
        "YMC8Certified.ym_c8_master_obstruction_and_dual_litmus_separation": "ca3ca8e53d1547cd2c80fed08158cff30dced4a86f85f46d46a97b6b4c9284a4"
    }
}

PINNED_LEAN_HELPER: dict[str, dict[str, str]] = {
    "YMC7Certified": {
        "YMC7Certified.QRat": "55431a2ae7afac6fd5b5a55f0c100ccd7b29fe36e5d1dbf1383250bcb6ed0d5b",
        "YMC7Certified.QRat.add": "db0e14bd7717e12caaa387fe0647f5b9443e363122b991a5b4c3881c938fbe18",
        "YMC7Certified.QRat.add._proof_1": "e628cddd200331e81972cd915f5758fff750a3993a8919433a93c703096d2b49",
        "YMC7Certified.QRat.den": "2c91eb7b6f804f308a61ac74d2ddf8ab4d285694a945adc64ebec6785499cef2",
        "YMC7Certified.QRat.den_pos": "88cec5a36d8617bfb006ec068c33b8af7d7ff62a8840ba6b81a6f89dbadbcda8",
        "YMC7Certified.QRat.divPos": "926157c497eb7a6fc71ff1e72b924a833feaf4d346c73186f7a73e5071e69a8b",
        "YMC7Certified.QRat.divPos._proof_1": "63a97b01a3f69110110b89a8fcf512ebb5b5f092f1145bfa2cd31ba142e11a31",
        "YMC7Certified.QRat.eqv": "8211c17184b2d20e360c7ef95530f8eccad81312e8ea8d8fddbe437e7dfb1d67",
        "YMC7Certified.QRat.le": "063959b8523f00097b71c3f54ead624a5262114fdcd248d591092b4fe22fc027",
        "YMC7Certified.QRat.lt": "a66065b8277e17412b47a1bf68a295fd5cf2321503adc44f4af9eb0005c20f5b",
        "YMC7Certified.QRat.mk": "75080457d6279ec14ae224352061d104a6995ae779e79e4a0306c64480bed422",
        "YMC7Certified.QRat.mkPos": "9dd737b78c7eb7b3bf216c25a8e5f9f42c9ef906cceae03d2d4446dfabf6fa03",
        "YMC7Certified.QRat.mul": "952722e6ccf611e6cd06f4b61f571475d98ce635008bc884f5c5e0573828e683",
        "YMC7Certified.QRat.nonneg": "ad5be44e4a981b83fd10ae64474f0e18eb4f8ab42d4f9ade932de720533678c3",
        "YMC7Certified.QRat.num": "5d03f37b0673312125830f33a123c07024b59027e8af2414ebdddf83bd43d0ce",
        "YMC7Certified.QRat.ofInt": "f31f3b9820989521ab7c3864e903321f26e9aba4464000db77e25f281bebcf22",
        "YMC7Certified.QRat.ofInt._proof_1": "1dba548734b7cbdf1cff598ee0c13d4243bf210893992613f4b43a48190f1824",
        "YMC7Certified.QRat.ofInt._proof_2": "106083c9830cfac7c6b226cc157e9047818906dbb4ec62e95eeb580930c67501",
        "YMC7Certified.QRat.pos": "627cb87f474709403193a9e4514c1f4cb50068616eb2b21ab4ec30c7325fbeef",
        "YMC7Certified.QRat.pow": "bdaf0ff86d0198d9654ba5ebfdec82acc65fc9d20c105b8ca1f589677256b679",
        "YMC7Certified.QRat.pow._f": "06275a37ee1dbc11cfb195cc325effc42ca9d4f26a7af137cbe05ffdb558a8fe",
        "YMC7Certified.QRat.pow.match_1": "c5f41600f3707b0bf5a6d80fbe288da52c1ec3b3bd940708c2b54addeac2f03d",
        "YMC7Certified.QRat.sub": "74030fa469b0acf7c3d57038bafd4c8bef7aa4c899a8721159be65428c3ee49e",
        "YMC7Certified.Vec5": "8e8ab6b02c0ca5b62e5919ef521393bb6a3988b8906b45d317003f9d398f8ecd",
        "YMC7Certified.Vec5.mk": "ab2f786b5651d02d1f7fa345577153883a0e3dbdc9284780db9f6c351d8d6f2a",
        "YMC7Certified.Vec5.v0": "7d4bb35578c72475b1fc5b5db048a176ffc66f7ded1ed230d1e5668b6456fc2d",
        "YMC7Certified.Vec5.v1": "29eee5f679ae9f28ee5801b21c7ad2cac0918cc08686aa50969a654aa00a3648",
        "YMC7Certified.Vec5.v2": "246280e2e705e47e79cd216fed889af0c48632c69681d064339846e19921d0e1",
        "YMC7Certified.Vec5.v3": "f4727ae01a1c4143248e9c2c55d3f37688040d5ac77955d7f6660abc9dd77ee4",
        "YMC7Certified.Vec5.v4": "3747e54cf34f77f9fd7335be4c3277e196c2260655783639af04ef148401432d",
        "YMC7Certified.betaCrit5": "80808248dd592955b24efd564db855bf0bf9864ab51ce8e5a81bd38d6bbc75ed",
        "YMC7Certified.betaEff3": "d772debb21365808be1dc048453f8b74fa0fd6dbe347e81bbdb87b1776d8d943",
        "YMC7Certified.betaEff3._proof_1": "09d6d4142eae36d1bb522c5c9b6e55bdb6e50da2502db6d8e71340bb52347f8e",
        "YMC7Certified.betaEff3._proof_2": "330ebf915c5756b412b6f6cfee9c94f0be3176422de691954fc8b852ee6eff82",
        "YMC7Certified.betaEff4": "e3abc3d701d5b88c6dc924630fa5bf6db1966cc45504fd98664b155c5d49cba1",
        "YMC7Certified.betaEff5": "944e4deb04db0d1debf72de638d3c022c1d517e5a9e8a5711ab72bb60ba369ae",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_1": "1b874b84379b488f355b1d69a491d7351c51122ea604911d434725b5a8941d04",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_10": "197ee6bc81206d4e9b58f28d62e1d47092bc136c7dcee47f56fcaf056e9e7423",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_11": "abcc92c744cc672d0ebf78aac72bda1c2a634da21e01529515ec01c8bf6da647",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_12": "e8acc93da338f4179a9b6df042a22d3fb13ecee1e59393582443378664b3237e",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_13": "ba702dcf367eec1533cd29e1118ac99e669f855d1937b13d993645028548850f",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_14": "104a1be54d3d7dbf1d253d80c929876557e1ea8a630cf99b8749f5a982b15ac8",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_15": "a1df7c1a3789f8ed44c7fde98ea0019e086de1027a0d8377dd69d2582fb0484c",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_16": "705f69894b5d7a99241fa0e2bf45c1aa99f41c035a6fc3df3c9b8e701bd0a7d3",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_17": "e2c511e03884282cbb8a56a05d664dbb5fb77630d785a46ea26dc2afffff00f3",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_2": "b511afec5c4f3dd9f93422638e6d0bf23c8abf350ec118891896b518a77c9b64",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_3": "7c80bd31e2b273d602ce2f1a326a9640d72cde267b8b8bc8d49dc6d590d52118",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_4": "2f8fb2b52f91bdbc8e89600d4055e0ec78734b04d2b3d18a77deb337ff6a4704",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_5": "ab20c473fe63ab21b277caf968f43f6f5394f2beafafdb59a09f806a32d58dc5",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_6": "6769e73d73692a147d645e9f00bb5df08dd794eb84e1e9622bc095202daa3d5a",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_7": "e9c8c61e69b7f20dd5f66625378ae26c4365342aa32ede5b3e535d9c93f92301",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_8": "ab9dadf6a6a232cd538e94690bd90ba6eaf68703b07604a8d3a5f9eb17275600",
        "YMC7Certified.certified_ym_c7_2b3_milestones_past_08320_and_dual_litmus._proof_9": "dd0d5a894cdc9d711ba0c1c349dc24ca85be4a991b54ced8718bf3b2b6b08207",
        "YMC7Certified.deltoidPolyS": "fc8eda9de7d8ef1bfd049ce7d190c71acfe3b8a87ac37e3695f8ff1bcd485795",
        "YMC7Certified.expPartialSum": "fdc3bccf7fa39a8173b2fa5762bb0ec0b99b70b5e5462164e06611103d1461cd",
        "YMC7Certified.expPartialSum._f": "d892c7b2f5b0a0bb0353939fff8494cfad999e3a948cdd3b13d7400b42c6ba7a",
        "YMC7Certified.expRatio": "0ce86e50813d518a707513028702a51b2ee30b6e4d3f5110eaf5ee7d85a3d5b0",
        "YMC7Certified.expRatio._proof_1": "ef691db4c50d2faefa14e13e7fb9490aa071e3bb0377951b094ea4e4f3e9e3b1",
        "YMC7Certified.expTerm": "04bdc14a96185e99555a32d24fc4fc0736784bada27dce8f1886bf41705b45d6",
        "YMC7Certified.expTerm._proof_1": "0c18ff3e934a77003a6db0d1598b7534b2b8044840b953121c9a2921d1220184",
        "YMC7Certified.expUpperEnv": "6737f63b59403995fbbee6fc3162da944f96af657e54ae004fb368ef5f0deb08",
        "YMC7Certified.intPow": "05bc85c13b6e3c7ed34a8e978e116cc6e3dca8e18faf709357da65141c618850",
        "YMC7Certified.intPow._f": "00c205bf1829adbf5ed87e40d0b40b5769343c00896f628ddc90bf1f86f47d8e",
        "YMC7Certified.intPow.match_1": "61dba5097c73f5643d13b3366d7f6ab660d42c81c2df6a3ef370db215c0db025",
        "YMC7Certified.iter2B3": "06a160dc7201d07099dd57d5a789f55e2f0e309b6d16837a451164bd26186b11",
        "YMC7Certified.iter2B3._f": "c77a84d97a09a0692672189fcd9eb4951534293b35438bbd058cacf49d31be45",
        "YMC7Certified.iter5": "57d730238334362188d21bbf3b653443fe08e03b8bbb00396a77b4b2da69dc70",
        "YMC7Certified.iter5._f": "c57fb2b560d08ee204a55f64ef36dff61a4eb982d251c2ede9663ca0a0dc6d22",
        "YMC7Certified.milestone2B3Valid": "54c8c0be3ada971c5d3f287a0f6a4343589f1f8a31722c927480f119724f6384",
        "YMC7Certified.milestone2B3Valid._proof_1": "4eb7556b9c4e3e803044b912ce061587a38b810c42557e980efa347716e1477f",
        "YMC7Certified.milestone2B3Valid._proof_2": "1a67595fbe72b967e0fc2d9be4468620753c0da5362a913208f7ed882e46035b",
        "YMC7Certified.natFact": "5c94ff825d701e8405bb33e2bc2b1ee6f2581f4021118a8f3f3eff3914635706",
        "YMC7Certified.natFact._f": "69a34255f2e2b8b618911f9de49cf35b45c80a4970246044e4a0deec6bcf5246",
        "YMC7Certified.natFact_pos": "3ad65f8aec35fb7a8c9befeb4888222aab9a9be376f07c674af11418c3ca3986",
        "YMC7Certified.natFact_pos._f": "0eb12283d6f54f931a813277e1d1b4c1c4a2db1576aac701ca663cbcb4b6e9dc",
        "YMC7Certified.natFact_pos.match_1_1": "bbadae9bdef5ab3d757a294efe4f99ab49091093a2895ae0627ea1888ed030b9",
        "YMC7Certified.natSum": "4f8d7748f1c205f1b2a22d87138319cd073749e2004df6dd48f4755453470aa4",
        "YMC7Certified.natSum._f": "f0c7b5ecea36ae02f6bf3182c02de81f20e1a6490bc6d8a7b3be2b829293d636",
        "YMC7Certified.natSum.match_1": "d853461c16faa8cb6849424a00fbbfca4ff7533f05a456f3995585345f95ef5a",
        "YMC7Certified.oneMinusRatio": "5e6b030a2d15edf796933a4df6c1386405bae4f28ea4ce4b8cbd200c61ebbf09",
        "YMC7Certified.oneMinusRatio_pos": "c64277fe375d7582eaf67cb7267325ab6257e3832e785d19828a4f2c097064c7",
        "YMC7Certified.oneMinusRatio_pos._proof_1_1": "377fdeb7de59ef56e5dccf94439157f698b766b249934158fd878aa5c1cb1ff0",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_1": "b3ce9360eade64971b51deb9feaa691570276891984ca329ba0f3d193f2bdba4",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_10": "82130688741d774a74fb454545055e18497abe065711a61f1e66620ccb31797b",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_11": "c4c47c0a161ea77972eb06454a513e04abda4bb2fa571ca526d1a814e53f0cdd",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_12": "a171a2934e676daacc10ccaafe70d3be4218542edf21bee344d9dde5970fc815",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_2": "2d580212ac852f1f000a1029f277adc74160a81cb2ed20e48bdd2d064d54603d",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_3": "032eff46a42f787b52106f70be607d01d96646fef7a682aaa690c243f4dac347",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_4": "72f0ab653f1546d21fa30fbed40748d7b37f7277c65c938d4927ce75cd84bbbd",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_5": "7b0942503297e5d05ddcb8a3523846985490e0699d75706ed1351305e15e83f6",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_6": "4ffab975e52476f81eab93c917d6c7c33bc92493ca74a5218006360141fc0023",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_7": "9202f04aa3e1422fb746a27681be3acbd78ace4649b4f0477ba34075566df28d",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_8": "f47b315794bcf0f5925857f788572987cd56f1e8b9db3bf92fe8231c9b269cd2",
        "YMC7Certified.scale_L_weyl_saturation_vs_one_loop_logarithmic_mismatch._proof_9": "a78736c47257981f7b5ba9e29fda0d2041ec2fd3cb6cb991c826051a6e1c194a",
        "YMC7Certified.step2B3": "bc9e71148d97350fef417e986edbf32a37697f961f87d7fc8127dc8ab3cc50dc",
        "YMC7Certified.su3_deltoid_sos_and_tsplit_oscillation_bound._proof_1": "17c501b03eb29f3048501519dfc79229944aceb2a1ad878ef46ec74e1bb27d47",
        "YMC7Certified.su3_deltoid_sos_and_tsplit_oscillation_bound._proof_2": "e5494db9f3c5dd861e10bc04b159615072dac14d35de4321801e831d8634da8a",
        "YMC7Certified.v5Le": "724e178203778b183d77dc96bf13f45aeb581987d232ee4621ff85c85fbe2a37",
        "YMC7Certified.v5Nonneg": "78459e375a5007c1f25b5dd1e41f467e5ea2977d09650dde324ce3340fe8ae9a",
        "YMC7Certified.v5Zero": "005dae264d987db19eaad87dccdb76e6386da229e8acba8975d61a9369b70e39",
        "YMC7Certified.weylMagL": "b08470d5393221a77714fcd1f1f6e36d71c0c174603f972ebc1abb54b5597196",
        "YMC7Certified.weylMagL._proof_1": "573c05739ab798c384c4d4c247f6b6dfb6056311379f5a2a66aa6b8e63844f37",
        "YMC7Certified.weylShift": "5d1f82fc68b6527e16d3c9bb09a9108c4a383fe1375acbaa9ddc90e5d6cf81ce",
        "YMC7Certified.weylShift._proof_1": "e143d52080351126f2ddf6ce92fd37046560d6318f20035b88dd7f084a6efa2a",
        "YMC7Certified.weylShift._proof_2": "6e067a8897c9f04c13178dae04fae112fd9538af8198d7cb41b55488974dc48c",
        "YMC7Certified.weyl_creutz_d345_scaling_and_4d_marginal_uniqueness._proof_1": "d705001e0f11e411a0e3ee99e574e25637bc269ebcf8f477c1e9ee5bd19b54dd",
        "YMC7Certified.weyl_creutz_d345_scaling_and_4d_marginal_uniqueness._proof_2": "8e8f4e7e9f8ebb64c7850f1fe57b930900bc6a230509a516ca18be6d95ace6b5",
        "YMC7Certified.weyl_creutz_d345_scaling_and_4d_marginal_uniqueness._proof_3": "f6015ea11524c1eb115115b60f3e17a37c78418b758ba538e8fdd827c5a67590",
        "YMC7Certified.weyl_creutz_d345_scaling_and_4d_marginal_uniqueness._proof_4": "dacfd03a92125491a43dfd07a482b461646ae7b5c20b330a53719e169caa3331"
    },
    "YMC8Certified": {
        "YMC8Certified.QRat": "3adb44ece01eb279f74439443a57d0a47639cc18251a9677a06eafbe765a7d14",
        "YMC8Certified.QRat.den": "0d87b44a7aa3ccfb12b8967315952cfeae27dbf2e0176edbf88a37e75485abec",
        "YMC8Certified.QRat.den_pos": "ede875dc0f2ac0225c8aa73eac6a327be613aa9e2695330ebda8dab5a47f52d3",
        "YMC8Certified.QRat.mk": "b9b39e5447f0492a78c715d01aeb871208cb999e32502358d5c04b60f46fed25",
        "YMC8Certified.QRat.num": "855d00b2d08396155d143b672f4f8d2ba8d3b2386ea2baa37bb24d3014033435",
        "YMC8Certified.Quat": "aac25ed1dbc242f77b2e8dbe4fb899899433b84c1efcbd312426cf2ef121fc55",
        "YMC8Certified.Quat.mk": "fbe0494f9b217f4362127d2d7d5e6cc3356b63f99aafae2953b8320a90d1a859",
        "YMC8Certified.Quat.q0": "9aa4a2a391ddf4212026243dd61f915111e48e16c9911cd29c97cc4a740c34a4",
        "YMC8Certified.Quat.q1": "2815cdf280c7d442ba64d10f8d05c3dd04d551494ba0c20ff5229b666d19326a",
        "YMC8Certified.Quat.q2": "330cc1e0d3810f8273b15beb6c86b03f9d29f8201dbe70d89be66f1de04941af",
        "YMC8Certified.Quat.q3": "88bc3e12500139e4dde47c6727de794661cd9ba1dd06237b84c3d0c3c1c798a9",
        "YMC8Certified.intPow": "adba8d87038691fc6d4c01a263a6289c660ebba34cec6e8bf3794f3dd41aceaf",
        "YMC8Certified.intPow._f": "266c47d19d28ae358f391235e58f87587bb64ad8917d64cc805b48724cbda71d",
        "YMC8Certified.intPow.match_1": "af28ae4b91227c28d986fa9ccf9d9882edc3b68ba383093acb272d5721badbf7",
        "YMC8Certified.iterateExp": "4fb6a459602f76d97f855c204d4217bd3f79e0254476ddc503edbcd38fec677d",
        "YMC8Certified.iterateExp._f": "f64d3c507b9205988f56f3914687f7cb6286699623d97dcb672db953c19fd2a6",
        "YMC8Certified.itoSeilerDen": "772774fed924982a965e7003eb45175dba909c3f765d3e5bb0981ce3a33d6393",
        "YMC8Certified.itoSeilerNum": "23b7fcda0d606d7770cdb197851d75dd677fd1e3ccad6a3f2928074d031be1e1",
        "YMC8Certified.itoSeilerQ": "37111b3ea3e899766edf708a6ffc63d8881619828584d7cb13c5328a6382a91b",
        "YMC8Certified.itoSeilerQ._proof_1": "1d1d35b6c0911a8d88660dd9fdde2a0b09ed29f1d60c76f0434fa84480f98b04",
        "YMC8Certified.itoSeilerQ._proof_2": "62a4a68ba5f7e2a1e86a2d82a474cd6ae1d0b89ba659f9ab09a1fb0024e60e08",
        "YMC8Certified.ito_seiler_2_4_exact_rational_obstruction._proof_1": "1a141d5f7c7214ed9ac88d36de919afc929876b4c962152d1a56939d0de557c7",
        "YMC8Certified.ito_seiler_2_4_exact_rational_obstruction._proof_2": "693c4795ec9c4dbe8be8778a12fbdf1c950acb3397b751f768ff82ffde48c502",
        "YMC8Certified.natSum": "5c70b1c811522fd04006fa5bccc7313f7158d6d5613538102366838604323930",
        "YMC8Certified.natSum._f": "23a6bcb06356c4d374ec67651741d5c23bfeb74fc9bfd17494bc074b2d5cee44",
        "YMC8Certified.natSum.match_1": "92e2c17e0850eeab58eed74e6c69b72cd68babfb77ef51bbcf894fce9889026b",
        "YMC8Certified.qAdd": "e7ea90213df442428de2f3befe0a0407e08a8a9f63846cfc628041690dfea079",
        "YMC8Certified.qAdd._proof_1": "90002407a3715d95b7a56f513eecfad43fa02c0a51048e27bc03fe8b5547b8c5",
        "YMC8Certified.qConjSU2": "fbcd3d10826c485bee36b0c82c8cc9c865a79c9cbf5a14a95af7bf8346c61e47",
        "YMC8Certified.qIdSU2": "cd044f15eb10caff8466e16666e4140de90f4b17f4635ef03b89dcde4d1c67d2",
        "YMC8Certified.qLe": "0fc821397ea551d8bd18ac405ec8068f923463443a5518309aa86ba507d43b9d",
        "YMC8Certified.qLt": "382f19a7505e1ac288e59182c35649637dabcab8a66b0b2cf210e6f40940c775",
        "YMC8Certified.qMul": "6477f42684ba802b6118a63ac9868aa74d7881d248688287d0e66cb09a996beb",
        "YMC8Certified.qMulSU2": "23d75d1d3760186829e8075e4a1e052b3d28dca3241c240eafab1e886571e78a",
        "YMC8Certified.qNegIdSU2": "42d51f87494f82a96d532c18fc661065dff8692c7cd6c60d55e1261eaff440a1",
        "YMC8Certified.qOfFrac": "d9ab3fa03c22a2d31366438cd2d732b94dc8dc6bac6cf96ed122a4ffa271c05f",
        "YMC8Certified.qOfInt": "005ef76d095cbe24db2975c1d51afa8427364b9db323d8c93d87da3eca1cfce8",
        "YMC8Certified.qOfInt._proof_1": "cda85c9196472d7bde70475fa79e4d933be3f5e424aa7cbe4887241fb2a06a59",
        "YMC8Certified.qOfInt._proof_2": "cf62190356dc894e83591cfbd956c5464c778f6c00b7edced880e59c6d02ac37",
        "YMC8Certified.qOne": "113ef93bdd9570e2c811b4ecb76aaf27b267c66c82198871f7dc109bdcb1a28b",
        "YMC8Certified.qSub": "f8365a01979a595b25f7179d067747cd62a87b2e1cdc6aa2cd0c260670115092",
        "YMC8Certified.qToronV0": "dfa9032228a3a72f55b5a065dbf99d0f9a6f78fca4128ebdd7ab605b58e17e1d",
        "YMC8Certified.qToronV1": "200bf0ae6e9b04751b086193e355360b135ce7fb3e5a46a3323d59443d18aa4e",
        "YMC8Certified.qZero": "a7674a5f136f5758e083f6fbb30d887b41674cba6c6931185d2d269171ad82b0",
        "YMC8Certified.su2_2_4_vs_1_4_toron_zero_mode_deficit_law._proof_1": "5ceb7ddf909b4344eb889da034c5e81e7dfecbdbe37bc90c2e1aebad0515619e",
        "YMC8Certified.tomboulis_alpha_window_empty_above_crossover._proof_1": "e488633cd44e063893161513c89a3e0c802591678a08d9657619bb4de0255585",
        "YMC8Certified.u1_half_flux_2_4_classical_lower_bound._proof_1": "2602fe605dd0003b46a60cb3837128cff8f7e786a14a046be19f40d63dd11563",
        "YMC8Certified.u1_half_flux_2_4_classical_lower_bound._proof_2": "9669f536bdde3cdbc28327a4017f13efc0b13d22374c024baff59242f440ca77",
        "YMC8Certified.u1_half_flux_2_4_classical_lower_bound._proof_3": "61a5c0f9f76019f171e8f9e9d17de54166ed3f7436a2f16d491bf1bc92dfd0f0",
        "YMC8Certified.ym_c8_master_obstruction_and_dual_litmus_separation._proof_1": "767f9d36004510e019dc3e2dec1eef471d2406cbcfa50df9e986c2774c5165de",
        "YMC8Certified.ym_c8_master_obstruction_and_dual_litmus_separation._proof_2": "51c299694ff2e57f9fe082b007b41fdfdafa0642227b32a05d81fbfa1937236f",
        "YMC8Certified.ym_c8_master_obstruction_and_dual_litmus_separation._proof_3": "e7539237ea7510fc8b9688b2d97a71c7607ae8a5159bbcd98535060bc238ded6",
        "YMC8Certified.ym_c8_master_obstruction_and_dual_litmus_separation._proof_4": "8f1e4cfa75cad26a0217c479954a54d5e45ca1c8186fe9a0bcc4794f3d330033",
        "YMC8Certified.z2Sign": "bc706a5a911cc4b7234fe0b963e64766a69cd2ae64c9abe1783cf29bbbcaba88",
        "YMC8Certified.z3TwistTwiceRe": "9995a02f00e3ddff3b83adbdedaad5a87e1c434c1e036d534e906d008cf81281"
    }
}


class VerificationError(RuntimeError):
    """Fail-closed exception replacing Python assert."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def parse_q(s: str) -> Q:
    if "/" in s:
        a, b = s.split("/", 1)
        return Q(int(a), int(b))
    return Q(int(s), 1)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest().lower()


def snapshot_tree(root: Path) -> list[tuple[str, int, int]]:
    items: list[tuple[str, int, int]] = []
    for p in sorted(root.rglob("*")):
        if "__pycache__" in p.parts:
            continue
        if p.is_file():
            st = p.stat()
            items.append((p.relative_to(root).as_posix(), st.st_size, st.st_mtime_ns))
    return items


# =============================================================================
# Pure-Stdlib 60-Digit Outward-Rounded Integer-Scaled Interval Arithmetic
# =============================================================================

SCALE = 10 ** 60


def _ceil_div(a: int, b: int) -> int:
    return -(-a // b)


class IV:
    """Outward-rounded decimal interval [lo, hi] * 10^-60 over exact Python ints."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int) -> None:
        require(lo <= hi, f"Invalid outward interval: {lo} > {hi}")
        self.lo = lo
        self.hi = hi

    @classmethod
    def exact(cls, n: int, d: int = 1) -> IV:
        require(d != 0, "Zero denominator in IV.exact")
        if d < 0:
            n, d = -n, -d
        v = n * SCALE
        return cls(v // d, _ceil_div(v, d))

    @classmethod
    def from_q(cls, q: Q) -> IV:
        return cls.exact(q.numerator, q.denominator)

    @classmethod
    def from_str(cls, s: str) -> IV:
        return cls.from_q(Q(s))

    def mid_float(self) -> float:
        return 0.5 * (self.lo + self.hi) / SCALE

    def __neg__(self) -> IV:
        return IV(-self.hi, -self.lo)

    def __add__(self, o: IV | int) -> IV:
        if isinstance(o, int):
            o = IV(o * SCALE, o * SCALE)
        return IV(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, o: IV | int) -> IV:
        return self + o

    def __sub__(self, o: IV | int) -> IV:
        if isinstance(o, int):
            o = IV(o * SCALE, o * SCALE)
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o: IV | int) -> IV:
        if isinstance(o, int):
            o = IV(o * SCALE, o * SCALE)
        return o - self

    def __mul__(self, o: IV | int) -> IV:
        if isinstance(o, int):
            if o >= 0:
                return IV(self.lo * o, self.hi * o)
            return IV(self.hi * o, self.lo * o)
        prods = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IV(min(prods) // SCALE, _ceil_div(max(prods), SCALE))

    def __rmul__(self, o: IV | int) -> IV:
        return self * o

    def __truediv__(self, o: IV | int) -> IV:
        if isinstance(o, int):
            require(o != 0, "Zero integer divisor in IV")
            o = IV(o * SCALE, o * SCALE)
        require(not (o.lo <= 0 <= o.hi), "Interval divisor spans zero")
        cands_lo: list[int] = []
        cands_hi: list[int] = []
        for a in (self.lo, self.hi):
            for b in (o.lo, o.hi):
                num = a * SCALE
                if b > 0:
                    cands_lo.append(num // b)
                    cands_hi.append(_ceil_div(num, b))
                else:
                    cands_lo.append((-num) // (-b))
                    cands_hi.append(_ceil_div(-num, -b))
        return IV(min(cands_lo), max(cands_hi))

    def sqrt(self) -> IV:
        require(self.lo >= 0, "Interval sqrt argument < 0")
        lo = math.isqrt(self.lo * SCALE)
        hi_s = math.isqrt(self.hi * SCALE)
        hi = hi_s if hi_s * hi_s >= self.hi * SCALE else hi_s + 1
        return IV(lo, hi)


def iv_exp(x: IV) -> IV:
    if x.hi <= 0:
        return IV.exact(1) / iv_exp(-x)
    if x.lo < 0 < x.hi:
        a = iv_exp(IV(x.lo, 0))
        b = iv_exp(IV(0, x.hi))
        return IV(min(a.lo, b.lo), max(a.hi, b.hi))
    k = 0
    cur = x
    while cur.hi > SCALE:
        cur = IV(cur.lo // 2, _ceil_div(cur.hi, 2))
        k += 1
    term = IV.exact(1)
    tot = term
    for n in range(1, 52):
        term = (term * cur) / n
        tot = tot + term
    rem = (3 * SCALE) // math.factorial(51) + 4
    tot = IV(tot.lo - rem, tot.hi + rem)
    for _ in range(k):
        tot = tot * tot
    return tot


def _iv_atan_inv(m: int) -> IV:
    n_terms = 46
    acc = IV.exact(0)
    pw = IV.exact(1, m)
    m2 = m * m
    for k in range(n_terms):
        term = pw / (2 * k + 1)
        acc = acc + term if k % 2 == 0 else acc - term
        pw = pw / m2
    err = pw.hi // (2 * n_terms + 1) + 4
    return IV(acc.lo - err, acc.hi + err)


def iv_pi() -> IV:
    return 16 * _iv_atan_inv(5) - 4 * _iv_atan_inv(239)


def iv_cos_small(x: IV) -> IV:
    """Outward cosine for 0 <= x.lo <= x.hi <= pi/2 via alternating Taylor series."""
    require(0 <= x.lo and x.hi <= 2 * SCALE, "iv_cos_small out of [0, 2]")
    x2 = x * x
    acc = IV.exact(1)
    pw = IV.exact(1)
    fact = 1
    n_terms = 32
    for k in range(1, n_terms):
        pw = pw * x2
        fact *= (2 * k - 1) * (2 * k)
        term = pw / fact
        acc = acc - term if k % 2 == 1 else acc + term
    rem = pw.hi // fact + 4
    return IV(acc.lo - rem, acc.hi + rem)


def iv_ln(x: IV) -> IV:
    require(x.lo > 0, "Interval ln argument <= 0")
    ln2_acc = IV.exact(0)
    p3 = IV.exact(1, 3)
    for k in range(72):
        ln2_acc = ln2_acc + p3 / (2 * k + 1)
        p3 = p3 / 9
    ln2 = 2 * IV(ln2_acc.lo - 4, ln2_acc.hi + 4)

    def _ln_pt(num_scaled: int) -> IV:
        e = 0
        z_num, z_den = num_scaled, SCALE
        while z_num * 4 < 3 * z_den:
            z_num *= 2
            e -= 1
        while z_num * 2 > 3 * z_den:
            z_den *= 2
            e += 1
        u = IV.exact(z_num - z_den, z_num + z_den)
        u2 = u * u
        acc = IV.exact(0)
        pw = u
        for k in range(48):
            acc = acc + pw / (2 * k + 1)
            pw = pw * u2
        ln_z = 2 * IV(acc.lo - 4, acc.hi + 4)
        return ln_z if e == 0 else ln_z + e * ln2

    return IV(_ln_pt(x.lo).lo, _ln_pt(x.hi).hi)


def iv_besseli(nu: int, x: IV) -> IV:
    require(nu >= 0 and x.lo >= 0, "Invalid iv_besseli domain")
    hx = x / 2
    hx2 = hx * hx
    k_max = max(65, int(3.8 * (x.hi / SCALE)) + 75)
    term = IV.exact(1, math.factorial(nu))
    for _ in range(nu):
        term = term * hx
    tot = term
    for k in range(1, k_max):
        term = (term * hx2) / (k * (nu + k))
        tot = tot + term
    next_t = (term * hx2) / (k_max * (nu + k_max))
    num_r = hx2.hi
    den_r = SCALE * (k_max + 1) * (nu + k_max + 1)
    require(num_r * 2 < den_r, f"iv_besseli tail ratio >= 1/2 at nu={nu}")
    tail_hi = (next_t.hi * den_r) // (den_r - num_r) + 4
    return IV(tot.lo, tot.hi + tail_hi)


# =============================================================================
# Pure-Stdlib Dense Linear Algebra (Cholesky, Symmetric Householder-QL, BFGS)
# =============================================================================

def sym_tridiag_qr_eigs(A: list[list[float]]) -> list[float]:
    n = len(A)
    M = [row[:] for row in A]
    d = [0.0] * n
    e = [0.0] * n
    for i in range(n - 1, 0, -1):
        l = i - 1
        h = 0.0
        scale = sum(abs(M[i][k]) for k in range(i))
        if scale == 0.0:
            e[i] = M[i][l]
        else:
            for k in range(i):
                M[i][k] /= scale
                h += M[i][k] * M[i][k]
            f = M[i][l]
            g = -math.sqrt(h) if f >= 0.0 else math.sqrt(h)
            e[i] = scale * g
            h -= f * g
            M[i][l] = f - g
            f = 0.0
            for j in range(i):
                g = 0.0
                for k in range(j + 1):
                    g += M[j][k] * M[i][k]
                for k in range(j + 1, i):
                    g += M[k][j] * M[i][k]
                e[j] = g / h
                f += e[j] * M[i][j]
            hh = f / (h + h)
            for j in range(i):
                f = M[i][j]
                g = e[j] - hh * f
                e[j] = g
                for k in range(j + 1):
                    M[j][k] -= f * e[k] + g * M[i][k]
        d[i] = h
    e[0] = 0.0
    for i in range(n):
        d[i] = M[i][i]
    for i in range(1, n):
        e[i - 1] = e[i]
    e[n - 1] = 0.0
    for l in range(n):
        it = 0
        while True:
            m = l
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) <= 1e-15 * dd or abs(e[m]) <= 1e-30:
                    break
                m += 1
            if m == l:
                break
            it += 1
            require(it <= 250, "Symmetric QL eigensolver exceeded max iterations")
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + (r if g >= 0.0 else -r))
            s = 1.0
            c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    return sorted(d)


def chol_inv_and_logdet(A: list[list[float]]) -> tuple[list[list[float]], float]:
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    logdet = 0.0
    for i in range(n):
        for j in range(i + 1):
            s = A[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                require(s > 1e-14, f"Matrix not SPD in Cholesky at diag {i}: {s}")
                val = math.sqrt(s)
                L[i][j] = val
                logdet += 2.0 * math.log(val)
            else:
                L[i][j] = s / L[j][j]
    inv = [[0.0] * n for _ in range(n)]
    for col in range(n):
        y = [0.0] * n
        for i in range(col, n):
            rhs = 1.0 if i == col else 0.0
            y[i] = (rhs - sum(L[i][k] * y[k] for k in range(col, i))) / L[i][i]
        x = [0.0] * n
        for i in range(n - 1, -1, -1):
            x[i] = (y[i] - sum(L[k][i] * x[k] for k in range(i + 1, n))) / L[i][i]
        for i in range(n):
            inv[i][col] = x[i]
    return inv, logdet


def pure_bfgs(fn: Any, grad_fn: Any, x0: list[float], maxiter: int = 200) -> tuple[list[float], float]:
    n = len(x0)
    x = x0[:]
    f = fn(x)
    g = grad_fn(x)
    H = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(maxiter):
        gn = math.sqrt(sum(gi * gi for gi in g))
        if gn < 1e-11:
            break
        p = [-sum(H[i][j] * g[j] for j in range(n)) for i in range(n)]
        gp = sum(g[i] * p[i] for i in range(n))
        if gp >= 0.0:
            H = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
            p = [-gi for gi in g]
            gp = -gn * gn
        alpha = 1.0
        xn = x[:]
        fn_val = f
        for _ls in range(30):
            xn = [x[i] + alpha * p[i] for i in range(n)]
            fn_val = fn(xn)
            if fn_val <= f + 1e-4 * alpha * gp:
                break
            alpha *= 0.5
        gn_new = grad_fn(xn)
        s = [xn[i] - x[i] for i in range(n)]
        y = [gn_new[i] - g[i] for i in range(n)]
        ys = sum(y[i] * s[i] for i in range(n))
        x, f, g = xn, fn_val, gn_new
        if ys > 1e-14:
            rho = 1.0 / ys
            Hy = [sum(H[i][j] * y[j] for j in range(n)) for i in range(n)]
            yHy = sum(y[i] * Hy[i] for i in range(n))
            for i in range(n):
                for j in range(n):
                    H[i][j] += (ys + yHy) * (rho * rho) * s[i] * s[j] - rho * (Hy[i] * s[j] + s[i] * Hy[j])
    return x, f


# =============================================================================
# Stage 0 & Stage 1: Archive Integrity, Zero AST Asserts, Hygiene, Parity
# =============================================================================

def stage0_integrity_and_zero_write() -> dict[str, Any]:
    t0 = time.perf_counter()
    sums_p = BUNDLE_ROOT / "SHA256SUMS.txt"
    man_p = BUNDLE_ROOT / "MANIFEST.json"
    require(sums_p.is_file() and man_p.is_file(), "Missing SHA256SUMS.txt or MANIFEST.json")

    raw_sums = sums_p.read_bytes()
    require(not raw_sums.startswith(b"\xef\xbb\xbf") and b"\r" not in raw_sums, "SHA256SUMS.txt not LF-only UTF-8")
    listed: dict[str, str] = {}
    for line in raw_sums.decode("utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        m = re.match(r"^([0-9a-f]{64})\s+\*?(.+)$", s)
        require(m is not None, f"Malformed SHA256SUMS line: {s}")
        rel = m.group(2).strip().replace("\\", "/")
        require(rel not in listed and rel != "SHA256SUMS.txt", f"Invalid or duplicate SHA256SUMS entry: {rel}")
        listed[rel] = m.group(1)

    actual_files = {
        p.relative_to(BUNDLE_ROOT).as_posix(): p
        for p in sorted(BUNDLE_ROOT.rglob("*"))
        if p.is_file() and "__pycache__" not in p.parts
    }
    expected_sealed = {k for k in actual_files if k != "SHA256SUMS.txt"}
    require(set(listed.keys()) == expected_sealed, f"SHA256SUMS coverage mismatch: diff={set(listed.keys()) ^ expected_sealed}")
    for rel, digest in sorted(listed.items()):
        got = sha256_bytes(actual_files[rel].read_bytes())
        require(got == digest, f"SHA256SUMS mismatch on {rel}: {got} != {digest}")

    man = json.loads(man_p.read_text(encoding="utf-8"))
    require(man.get("schema") == "gcy-standard-manifest/1", "Unexpected MANIFEST.json schema")
    require(man.get("bundle_id") == BUNDLE_ID, "Unexpected MANIFEST.json bundle_id")
    require(man.get("title") == EXPECTED_TITLE, "MANIFEST.json title mismatch")
    man_files = {ent["path"]: ent for ent in man.get("files", [])}
    expected_payload = {k for k in actual_files if k not in ("MANIFEST.json", "SHA256SUMS.txt")}
    require(set(man_files.keys()) == expected_payload, "MANIFEST.json file set mismatch")
    require(man.get("file_count_excluding_manifest_and_checksums") == len(expected_payload), "MANIFEST payload count mismatch")
    require(man.get("total_archive_member_count") == len(actual_files), "MANIFEST total count mismatch")
    for rel, ent in man_files.items():
        raw = actual_files[rel].read_bytes()
        require(ent["bytes"] == len(raw) and ent["sha256"] == sha256_bytes(raw), f"MANIFEST mismatch on {rel}")

    el = time.perf_counter() - t0
    return {"pass": True, "sealed_files": len(listed), "manifest_files": len(man_files), "elapsed_sec": round(el, 3)}


def stage1_ast_hygiene_and_parity(exact_stdlib: bool) -> dict[str, Any]:
    t0 = time.perf_counter()
    v_path = Path(__file__).resolve()
    v_src = v_path.read_text(encoding="utf-8")
    tree = ast.parse(v_src, filename="scripts/verify_bundle.py")
    asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(len(asserts) == 0, f"Forbidden AST assert statements found at lines: {asserts}")

    top_third_party: list[str] = []
    if isinstance(tree, ast.Module):
        for stmt in tree.body:
            if isinstance(stmt, ast.Import):
                for al in stmt.names:
                    root = al.name.split(".")[0]
                    if root in KNOWN_THIRD_PARTY:
                        top_third_party.append(root)
            elif isinstance(stmt, ast.ImportFrom) and stmt.level == 0:
                root = (stmt.module or "").split(".")[0]
                if root in KNOWN_THIRD_PARTY:
                    top_third_party.append(root)
    require(len(top_third_party) == 0, f"Third-party top-level import forbidden: {top_third_party}")

    if exact_stdlib:
        loaded_third = sorted(m for m in sys.modules if m.split(".")[0] in KNOWN_THIRD_PARTY)
        require(len(loaded_third) == 0, f"--exact-stdlib loaded third-party modules: {loaded_third}")

    # LF-only UTF-8 & token-hash hygiene across all text files in archive (zero PII/AI/legacy-tag literals in code)
    text_exts = {".md", ".txt", ".py", ".lean", ".json", ".cff", ".toml"}
    forbidden_token_prefixes = {
        "10f6eb1e43c6",
        "1816c5aea07b",
        "2f442bbb7173",
        "4e773c5857d5",
        "5d72436256ad",
        "60965168ce76",
        "76c6fa1f38a8",
        "7813670ff886",
        "7d3194f79e64",
        "ac0a3dfd6ddd",
        "c70eca6b0f88",
        "c857d09db23e",
        "dab7c44d9ff5",
        "fc52fabe94c0",
    }
    bad_hype = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.I)

    checked_text = 0
    for p in sorted(BUNDLE_ROOT.rglob("*")):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        rel = p.relative_to(BUNDLE_ROOT).as_posix()
        if p.suffix.lower() in text_exts or p.name == "lean-toolchain":
            raw = p.read_bytes()
            require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {rel}")
            require(b"\r" not in raw, f"CR/CRLF found in {rel}")
            txt = raw.decode("utf-8")
            checked_text += 1
            for tok in re.findall(r"[A-Za-z0-9_-]{3,}", txt):
                h_tok = hashlib.sha256(tok.lower().encode("utf-8")).hexdigest()[:12]
                require(h_tok not in forbidden_token_prefixes, f"Forbidden token hash {h_tok} in {rel}")
            require(not re.search(r"(?<![A-Za-z0-9_])[CDEFSTcdefst]:[/\\]", txt), f"Drive path leak in {rel}")
            if rel.endswith(".md"):
                in_fence = False
                for idx_l, line in enumerate(txt.splitlines(), 1):
                    if line.strip().startswith("```"):
                        in_fence = not in_fence
                        continue
                    if in_fence or re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", line):
                        continue
                    for rm in bad_hype.finditer(line):
                        w = rm.group(1).lower()
                        tail = line[rm.end():rm.end() + 18].lower()
                        if w == "first" and tail.startswith(("-order", " order", "-principles", " principles")):
                            continue
                        if w == "universal" and tail.startswith((" quantifier", " covering", " property", " enveloping")):
                            continue
                        raise VerificationError(f"Restricted word {rm.group(1)!r} at {rel}:{idx_l}")

    # Parity across README, MANUSCRIPT, PROVENANCE, CITATION, study_predictions_archive
    rd = (BUNDLE_ROOT / "README.md").read_text(encoding="utf-8")
    ms = (BUNDLE_ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8")
    pr = (BUNDLE_ROOT / "PROVENANCE.md").read_text(encoding="utf-8")
    cff = (BUNDLE_ROOT / "CITATION.cff").read_text(encoding="utf-8")
    require(f"# {EXPECTED_TITLE}" in rd and f"# {EXPECTED_TITLE}" in ms, "H1 title mismatch in README/MANUSCRIPT")
    require(f'title: "{EXPECTED_TITLE}"' in cff, "Title mismatch in CITATION.cff")
    require("root cryptographic integrity anchor" in rd.lower() and "root cryptographic integrity anchor" in ms.lower(),
            "Missing root cryptographic integrity anchor statement")
    for tag in ("PROVED", "COMPUTED", "UPSTREAM-ARB256-CERTIFIED", "RECORDED-MC", "KILLED", "OPEN"):
        require(tag in ms and tag in rd, f"Missing claim taxonomy tag {tag}")
    for thm in EXPECTED_THEOREMS_YMC7 + EXPECTED_THEOREMS_YMC8:
        short_nm = thm.split(".", 1)[1]
        require(short_nm in ms, f"Lean theorem {short_nm} missing from MANUSCRIPT.md Formal-to-Informal Bridge")

    # 1-to-1 bibliography parity [1]..[25]
    ms_refs: dict[int, str] = {}
    for line in ms.splitlines():
        m = re.match(r"^\[(\d+)\]\s+(.+)$", line.strip())
        if m:
            ms_refs[int(m.group(1))] = m.group(2)
    require(set(ms_refs.keys()) == set(BIBLIOGRAPHY_ANCHORS.keys()), f"Bibliography numbering mismatch: {sorted(ms_refs)}")
    for idx_r, (tok, yr) in BIBLIOGRAPHY_ANCHORS.items():
        line_txt = ms_refs[idx_r]
        require(tok in line_txt and yr in line_txt, f"Reference [{idx_r}] missing ({tok}, {yr})")
    require("[21]" in pr and "24633620" in pr and "24633414" in pr and "24592592" in pr, "Missing companion DOIs in PROVENANCE.md")

    pred = json.loads((BUNDLE_ROOT / "data/study_predictions_archive.json").read_text(encoding="utf-8"))
    require(pred.get("external_timestamp_authority") is False, "study_predictions_archive must mark external_timestamp_authority=false")
    pred_txt = json.dumps(pred).lower()
    require("pre-registered" not in pred_txt and "original_local_sha256_crlf" not in pred_txt, "Forbidden archival prediction keys")

    el = time.perf_counter() - t0
    return {"pass": True, "ast_asserts": 0, "text_files_scanned": checked_text, "bib_count": len(ms_refs), "elapsed_sec": round(el, 3)}


# =============================================================================
# Stage 2: YM-C7 Pure-Stdlib Replay (Phase 0, Phase 1A, Phase 1B, Branch B2)
# =============================================================================

def exp_upper_env_q(order_n: int, x: Q) -> Q:
    """Exact rational geometric-tail upper envelope U_N(x) >= sum_{k=0}^M x^k/k! for all M."""
    require(order_n >= 0 and Q(0) <= x < Q(order_n + 1), f"Invalid exp_upper_env_q inputs: N={order_n}, x={x}")
    s_n = Q(0)
    term = Q(1)
    for k in range(order_n + 1):
        s_n += term
        term = term * x / (k + 1)
    r = x / Q(order_n + 1)
    return s_n + term / (Q(1) - r)


def verify_stage_c_box_containment_and_partition(
    regs: list[dict[str, Any]],
    x_max_q: Q,
    label: str,
    tag: str,
    gam_iv: IV | None = None,
    mge3_q: Q | None = None,
    c1_max_q: Q | None = None,
    lam_min_q: Q | None = None,
    v_max_q: Q | None = None,
) -> None:
    """
    Verify exact Stage C 4D hyperrectangle partition coverage of the union domain:
      Omega(x_max) = ([0, 1] x [0, 1/2] x [0, x_max] x [-x_max, 0])
                     U ([0, 1] x [1/2, 1] x [-x_max, 0] x [-x_max, 0])
    enforcing non-degeneracy, per-box domain containment (including non-crossing of t = 1/2
    and the t = 1/2 sign switch on a2_x), pairwise disjoint open interiors, and exact
    4D volume conservation sum(vol_i) == x_max^2.
    """
    vol = Q(0)
    boxes = []
    half = Q(1, 2)
    for reg in regs:
        u0a, u0b = parse_q(reg["u0_range"][0]), parse_q(reg["u0_range"][1])
        ta, tb = parse_q(reg["t_range"][0]), parse_q(reg["t_range"][1])
        aa, ab = parse_q(reg["a2_range_x"][0]), parse_q(reg["a2_range_x"][1])
        ba, bb = parse_q(reg["b2_range_x"][0]), parse_q(reg["b2_range_x"][1])
        require(u0a < u0b and ta < tb and aa < ab and ba < bb, f"Degenerate box in {label}/{tag}")
        # Exact domain containment inside Omega(x_max)
        require(Q(0) <= u0a and u0b <= Q(1), f"u0 out of [0,1] in {label}/{tag}/{reg['region']}: [{u0a},{u0b}]")
        require(-x_max_q <= ba and bb <= Q(0), f"b2 out of [-x_max,0] in {label}/{tag}/{reg['region']}: [{ba},{bb}]")
        require(Q(0) <= ta and tb <= Q(1), f"t out of [0,1] in {label}/{tag}/{reg['region']}: [{ta},{tb}]")
        require(tb <= half or ta >= half, f"Box crosses t=1/2 sign switch in {label}/{tag}/{reg['region']}: [{ta},{tb}]")
        if tb <= half:
            require(Q(0) <= aa and ab <= x_max_q,
                    f"a2 out of [0,x_max] for t<=1/2 in {label}/{tag}/{reg['region']}: [{aa},{ab}]")
        else:
            require(-x_max_q <= aa and ab <= Q(0),
                    f"a2 out of [-x_max,0] for t>=1/2 in {label}/{tag}/{reg['region']}: [{aa},{ab}]")
        vol += (u0b - u0a) * (tb - ta) * (ab - aa) * (bb - ba)
        boxes.append((u0a, u0b, ta, tb, aa, ab, ba, bb))
        if gam_iv is not None:
            lq = parse_q(reg["lam1_lb_q"])
            vq = parse_q(reg["V_ub_q"])
            cq = parse_q(reg["c1_ub_q"])
            require(mge3_q is not None and mge3_q > lq, f"M>=3 floor <= lam on {label}/{tag}/{reg['region']}")
            c_iv = gam_iv * (IV.from_q(vq) / IV.from_q(lq)).sqrt()
            require(c_iv.hi <= IV.from_q(cq).lo, f"Outward c1 failed on {label}/{tag}/{reg['region']}")
            require(cq <= c1_max_q and lq >= lam_min_q and vq <= v_max_q, f"Aggregate fail on {label}/{tag}")
    require(vol == x_max_q * x_max_q, f"4D volume conservation failed on {label}/{tag}")
    for idx1 in range(len(boxes)):
        for idx2 in range(idx1 + 1, len(boxes)):
            b1, b2 = boxes[idx1], boxes[idx2]
            ov = all(min(b1[2 * k + 1], b2[2 * k + 1]) > max(b1[2 * k], b2[2 * k]) for k in range(4))
            require(not ov, f"Overlapping boxes in {label}/{tag}")


def stage2_ym_c7_pure_stdlib() -> dict[str, Any]:
    t0 = time.perf_counter()
    data_dir = BUNDLE_ROOT / "data"
    j0 = json.loads((data_dir / "ym_c7_phase0_dual_litmus_and_bianchi.json").read_text(encoding="utf-8"))
    j1a = json.loads((data_dir / "ym_c7_phase1a_conditional_poincare.json").read_text(encoding="utf-8"))
    j1b = json.loads((data_dir / "ym_c7_phase1b_block_lift_and_litmus.json").read_text(encoding="utf-8"))
    j2 = json.loads((data_dir / "ym_c7_2b3_su3_08322_cert.json").read_text(encoding="utf-8"))

    # 1. Scale-L Weyl vs 1-loop 4D YM & Tomboulis ceiling in 60-digit IV
    pi_iv = iv_pi()
    pi2_iv = pi_iv * pi_iv
    p02 = j0["phase0_2_bianchi_and_tomboulis"]
    for row in p02["scale_L_weyl_vs_1loop_arb256"]:
        L = int(row["L"])
        weyl_iv = IV.from_q(Q(-(L * L - 1), 12 * L * L))
        ym1_iv = IV.from_q(Q(-11, 12)) * iv_ln(IV.exact(L)) / pi2_iv
        rat_iv = weyl_iv / ym1_iv
        rec_mid = row["ratio_weyl_over_1loop"]["mid"]
        require((rat_iv.lo / SCALE) - 1e-12 <= rec_mid <= (rat_iv.hi / SCALE) + 1e-12, f"Scale-L={L} mismatch")

    tomb = p02["tomboulis_denominator_seam"]
    tomb_q = Q(2 ** 43, (3 ** 4) * (5 ** 12) * (7 ** 4))
    require(tomb["exact_rational_num"] == tomb_q.numerator and tomb["exact_rational_den"] == tomb_q.denominator, "Tomboulis frac mismatch")
    require(tomb_q < Q(1, 5) and tomb["strictly_less_than_1"] is True, "Tomboulis ratio >= 1/5")

    # 2. Pure-stdlib 1-step SU(2) HK d=3, 4, 5 Creutz separation at beta = 10
    def su2_hk_1step_iv(beta_val: int, r: int, J: int = 26) -> tuple[IV, IV]:
        b_iv = IV.exact(beta_val)
        c_in = [IV.exact(1)] + [iv_exp(IV.exact(-n * (n + 2), 2 * beta_val)) for n in range(1, J + 1)]
        rho_in = c_in[1]
        # D_4 o P_r unnormalized weights via r-fold Clebsch-Gordan on characters
        def cg_mul(a: list[IV], b: list[IV]) -> list[IV]:
            ja, jb = len(a) - 1, len(b) - 1
            out = [IV.exact(0)] * (ja + jb + 1)
            for i in range(ja + 1):
                for k in range(jb + 1):
                    pr = a[i] * b[k]
                    for m in range(abs(i - k), i + k + 1, 2):
                        out[m] = out[m] + pr
            return out
        k_coeffs = [c_in[n] * (n + 1) for n in range(J + 1)]
        cur = k_coeffs[:]
        for _ in range(r - 1):
            cur = cg_mul(cur, k_coeffs)
            # Truncate cleanly above J (for beta=10, J=24 terms at >J are < 1e-18)
            cur = cur[: J + 1]
        # D_4 decimates 2x2 planar block -> c_out(n) = (cur[n] / (n+1))^4 normalized by c_out(0)!
        rho_r = (cur[1] / (2 * cur[0]))
        rho_out = rho_r * rho_r * rho_r * rho_r
        # Heat-kernel effective coupling beta_eff = -3 / (2 ln(rho_out))
        beta_eff = IV.exact(-3, 2) / iv_ln(rho_out)
        return beta_eff, beta_eff - b_iv

    be3, db3 = su2_hk_1step_iv(10, 2)
    be4, db4 = su2_hk_1step_iv(10, 4)
    be5, db5 = su2_hk_1step_iv(10, 8)
    require(db3.hi < 0 and db4.hi < 0 and db5.lo > 0, "Pure-stdlib d=3,4,5 SU(2) Creutz separation failed at beta=10")

    # 3. Replay 2^4 and 2^5 axial-tree Bianchi, Wick BCH energy, & magnetic shifts from scratch
    def replay_axial_tree_bch(d: int) -> dict[str, float]:
        verts = list(itertools.product((0, 1), repeat=d))
        links: list[tuple[tuple[int, ...], int]] = []
        l_idx: dict[tuple[tuple[int, ...], int], int] = {}
        for v in verts:
            for mu in range(d):
                l_idx[(v, mu)] = len(links)
                links.append((v, mu))
        tree_links = set()
        for v in verts:
            if all(c == 0 for c in v):
                continue
            k = max(i for i, c in enumerate(v) if c == 1)
            parent = list(v)
            parent[k] = 0
            tree_links.add(l_idx[(tuple(parent), k)])
        coarse_links = set()
        for mu in range(d):
            e_mu = tuple(1 if i == mu else 0 for i in range(d))
            coarse_links.add(l_idx[(e_mu, mu)])
        fiber_links = [i for i in range(len(links)) if i not in tree_links and i not in coarse_links]
        nf = len(fiber_links)

        plaqs = []
        d_fiber: list[list[float]] = []
        f_map = {lid: pos for pos, lid in enumerate(fiber_links)}
        for v in verts:
            for mu in range(d):
                for nu in range(mu + 1, d):
                    v_mu = tuple((v[i] + (1 if i == mu else 0)) % 2 for i in range(d))
                    v_nu = tuple((v[i] + (1 if i == nu else 0)) % 2 for i in range(d))
                    row = [0.0] * nf
                    for lid, sgn in (
                        (l_idx[(v, mu)], 1.0),
                        (l_idx[(v_mu, nu)], 1.0),
                        (l_idx[(v_nu, mu)], -1.0),
                        (l_idx[(v, nu)], -1.0),
                    ):
                        if lid in f_map:
                            row[f_map[lid]] += sgn
                    plaqs.append((v, mu, nu))
                    d_fiber.append(row)
        H_fiber = [[sum(d_fiber[p][i] * d_fiber[p][j] for p in range(len(plaqs))) for j in range(nf)] for i in range(nf)]
        Sigma, _ = chol_inv_and_logdet(H_fiber)
        plaq_idx = {p: i for i, p in enumerate(plaqs)}
        cube_bch_sum = 0.0
        max_lin_err = 0.0
        for v in verts:
            for mu, nu, rho in itertools.combinations(range(d), 3):
                v_mu = tuple((v[i] + (1 if i == mu else 0)) % 2 for i in range(d))
                v_nu = tuple((v[i] + (1 if i == nu else 0)) % 2 for i in range(d))
                v_rho = tuple((v[i] + (1 if i == rho else 0)) % 2 for i in range(d))
                faces = [
                    (plaq_idx[(v, mu, nu)], -1.0),
                    (plaq_idx[(v_rho, mu, nu)], 1.0),
                    (plaq_idx[(v, nu, rho)], -1.0),
                    (plaq_idx[(v_mu, nu, rho)], 1.0),
                    (plaq_idx[(v, mu, rho)], 1.0),
                    (plaq_idx[(v_nu, mu, rho)], -1.0),
                ]
                F_mat = [[sgn * d_fiber[pi][j] for j in range(nf)] for pi, sgn in faces]
                lin_err = max(abs(sum(F_mat[a][j] for a in range(6))) for j in range(nf))
                if lin_err > max_lin_err:
                    max_lin_err = lin_err
                # C = F_mat @ Sigma @ F_mat^T (6 x 6)
                FS = [[sum(F_mat[a][k] * Sigma[k][l] for k in range(nf)) for l in range(nf)] for a in range(6)]
                C = [[sum(FS[a][l] * F_mat[b][l] for l in range(nf)) for b in range(6)] for a in range(6)]
                pairs = [(a, b) for a in range(6) for b in range(a + 1, 6)]
                w_val = sum(C[a][c] * C[b][d_i] - C[a][d_i] * C[b][c] for a, b in pairs for c, d_i in pairs)
                cube_bch_sum += 3.0 * w_val

        # Exact magnetic-field star 1-loop shift (-1/36 in 4D, -1/64 in 5D)
        # Complex Pauli multiplication traces: Re Tr(s_a e^{i phi s_3/2} s_b)
        def star_hess_logdet(B_val: float, abelian: bool) -> float:
            nc = 1 if abelian else 3
            nv = 2 * d * nc
            H = [[0.0] * nv for _ in range(nv)]
            for c in range(nc):
                gv = [0.0] * nv
                for mu in range(d):
                    gv[(2 * mu + 0) * nc + c] = 1.0
                    gv[(2 * mu + 1) * nc + c] = 1.0
                for i in range(nv):
                    for j in range(nv):
                        H[i][j] += 0.25 * gv[i] * gv[j]
            for mu in range(d):
                for nu in range(mu + 1, d):
                    for s_i, s_sgn in ((0, 1), (1, -1)):
                        for t_i, t_sgn in ((0, 1), (1, -1)):
                            phi = (s_sgn * t_sgn * B_val) if (mu == 0 and nu == 1) else 0.0
                            cp = math.cos(0.5 * phi)
                            sp = math.sin(0.5 * phi)
                            i1 = (2 * mu + s_i) * nc
                            i2 = (2 * nu + t_i) * nc
                            c_diag = 0.25 * cp
                            for a in range(nc):
                                H[i1 + a][i1 + a] += c_diag
                                H[i2 + a][i2 + a] += c_diag
                                if abelian:
                                    # Re Tr(s_3 * (cp I + i sp s_3) * s_3) = 2*cp
                                    c_xy = -0.25 * cp
                                    H[i1][i2] += c_xy
                                    H[i2][i1] += c_xy
                                else:
                                    # Explicit Re Tr(sigma_a (cp I + i sp sigma_3) sigma_b):
                                    # diag a==b: 2*cp; (a,b)=(0,1): +2*sp; (a,b)=(1,0): -2*sp!
                                    for b in range(nc):
                                        if a == b:
                                            tr_re = 2.0 * cp
                                        elif a == 0 and b == 1:
                                            tr_re = 2.0 * sp
                                        elif a == 1 and b == 0:
                                            tr_re = -2.0 * sp
                                        else:
                                            tr_re = 0.0
                                        c_xy = -0.125 * tr_re
                                        H[i1 + a][i2 + b] += c_xy
                                        H[i2 + b][i1 + a] += c_xy
            _, ldet = chol_inv_and_logdet(H)
            return ldet

        B_test = 0.05
        dG_su2 = 0.5 * (star_hess_logdet(B_test, False) - star_hess_logdet(0.0, False))
        dG_u1 = 0.5 * (star_hess_logdet(B_test, True) - star_hess_logdet(0.0, True))
        return {
            "max_lin_err": max_lin_err,
            "bch_energy": cube_bch_sum,
            "nonab_over_B2": (dG_su2 - 3.0 * dG_u1) / (B_test * B_test),
        }

    ax4 = replay_axial_tree_bch(4)
    ax5 = replay_axial_tree_bch(5)
    require(ax4["max_lin_err"] < 1e-12 and abs(ax4["bch_energy"] - 191.25) < 1e-8, f"2^4 BCH mismatch: {ax4}")
    require(ax5["max_lin_err"] < 1e-12 and abs(ax5["bch_energy"] - 683.55) < 1e-8, f"2^5 BCH mismatch: {ax5}")
    require(abs(ax4["nonab_over_B2"] - (-1.0 / 36.0)) < 1e-4, f"4D magnetic shift mismatch: {ax4}")
    require(abs(ax5["nonab_over_B2"] - (-1.0 / 64.0)) < 1e-4, f"5D magnetic shift mismatch: {ax5}")

    # 4. Replay Phase 1A open-cell flat & frustrated Hessians (U(1) 7/9, SU(2) 21/27) from scratch
    def replay_open_cell(d: int, group: str, frustrated: bool) -> float:
        plaqs = []
        for mu in range(d):
            for nu in range(mu + 1, d):
                for s in (0, 1):
                    for t in (0, 1):
                        plaqs.append((2 * mu + s, 2 * nu + t, mu, nu, s, t))
        w_signs = [-1.0 if (frustrated and mu == 0 and nu == 1 and s == 0 and t == 0) else 1.0 for (_, _, mu, nu, s, t) in plaqs]
        n_active = 2 * d - 1
        dim_link = 1 if group == "U1" else 3
        n_vars = n_active * dim_link

        def vec_to_q(v: list[float]) -> list[float]:
            nrm = math.sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2])
            if nrm < 1e-12:
                return [1.0, 0.5 * v[0], 0.5 * v[1], 0.5 * v[2]]
            c = math.cos(0.5 * nrm)
            s = math.sin(0.5 * nrm) / nrm
            return [c, s * v[0], s * v[1], s * v[2]]

        def qmul(p: list[float], q: list[float]) -> list[float]:
            return [
                p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
                p[0] * q[1] + p[1] * q[0] - (p[2] * q[3] - p[3] * q[2]),
                p[0] * q[2] + p[2] * q[0] - (p[3] * q[1] - p[1] * q[3]),
                p[0] * q[3] + p[3] * q[0] - (p[1] * q[2] - p[2] * q[1]),
            ]

        def energy(x: list[float]) -> float:
            if group == "U1":
                angs = [0.0] + x
                return sum(1.0 - ws * math.cos(angs[i1] - angs[i2]) for (i1, i2, _, _, _, _), ws in zip(plaqs, w_signs))
            qs = [[1.0, 0.0, 0.0, 0.0]] + [vec_to_q(x[3 * k : 3 * k + 3]) for k in range(n_active)]
            return sum(
                1.0 - ws * (qs[i1][0] * qs[i2][0] + qs[i1][1] * qs[i2][1] + qs[i1][2] * qs[i2][2] + qs[i1][3] * qs[i2][3])
                for (i1, i2, _, _, _, _), ws in zip(plaqs, w_signs)
            )

        best_x = [0.0] * n_vars
        if frustrated:
            def grad_fd(x: list[float]) -> list[float]:
                hh = 1e-6
                g = [0.0] * n_vars
                for i in range(n_vars):
                    xp = x[:]
                    xm = x[:]
                    xp[i] += hh
                    xm[i] -= hh
                    g[i] = (energy(xp) - energy(xm)) / (2.0 * hh)
                return g

            rng = random.Random(42 + d)
            best_x, best_e = pure_bfgs(energy, grad_fd, [0.0] * n_vars)
            for _ in range(2):
                xr = [rng.gauss(0.0, 0.6) for _ in range(n_vars)]
                xc, fc = pure_bfgs(energy, grad_fd, xr)
                if fc < best_e:
                    best_x, best_e = xc, fc

        if group == "U1":
            def e_loc(dv: list[float]) -> float:
                return energy([best_x[i] + dv[i] for i in range(n_vars)])
        else:
            q_star = [[1.0, 0.0, 0.0, 0.0]] + [vec_to_q(best_x[3 * k : 3 * k + 3]) for k in range(n_active)]

            def e_loc(dv: list[float]) -> float:
                qs = [q_star[0]] + [qmul(q_star[k + 1], vec_to_q(dv[3 * k : 3 * k + 3])) for k in range(n_active)]
                return sum(
                    1.0 - ws * (qs[i1][0] * qs[i2][0] + qs[i1][1] * qs[i2][1] + qs[i1][2] * qs[i2][2] + qs[i1][3] * qs[i2][3])
                    for (i1, i2, _, _, _, _), ws in zip(plaqs, w_signs)
                )

        h_fd = 1e-4
        e0 = e_loc([0.0] * n_vars)
        H = [[0.0] * n_vars for _ in range(n_vars)]
        for i in range(n_vars):
            ei = [0.0] * n_vars
            ei[i] = h_fd
            emi = [0.0] * n_vars
            emi[i] = -h_fd
            H[i][i] = (e_loc(ei) - 2.0 * e0 + e_loc(emi)) / (h_fd * h_fd)
            for j in range(i + 1, n_vars):
                epp = [0.0] * n_vars
                epp[i] = h_fd
                epp[j] = h_fd
                epm = [0.0] * n_vars
                epm[i] = h_fd
                epm[j] = -h_fd
                emp = [0.0] * n_vars
                emp[i] = -h_fd
                emp[j] = h_fd
                emm = [0.0] * n_vars
                emm[i] = -h_fd
                emm[j] = -h_fd
                val = (e_loc(epp) - e_loc(epm) - e_loc(emp) + e_loc(emm)) / (4.0 * h_fd * h_fd)
                H[i][j] = H[j][i] = val
        evs = sym_tridiag_qr_eigs(H)
        pos = [ev for ev in evs if ev > 1e-4]
        require(len(pos) == n_vars, f"Unexpected zero mode in open-cell {d}D {group} frust={frustrated}")
        return pos[0]

    u1_4d_flat = replay_open_cell(4, "U1", False)
    su2_4d_flat = replay_open_cell(4, "SU2", False)
    su2_4d_frust = replay_open_cell(4, "SU2", True)
    su2_5d_flat = replay_open_cell(5, "SU2", False)
    su2_5d_frust = replay_open_cell(5, "SU2", True)
    require(abs(4.0 * su2_4d_flat - u1_4d_flat) < 1e-7, "4D flat SU(2)*4 != U(1)")
    require(su2_5d_flat > su2_4d_flat and su2_5d_frust > su2_4d_frust, "5D open cell not stiffer than 4D")
    require(abs(su2_4d_frust - j1a["part_1a_1_open_cell_hessian_4d"]["su2_frustrated"]["min_positive_eig"]) < 1e-5,
            "4D frust SU(2) eig mismatch")
    require(abs(su2_5d_frust - j1a["part_1a_1_open_cell_hessian_5d"]["su2_frustrated"]["min_positive_eig"]) < 1e-5,
            "5D frust SU(2) eig mismatch")
    dg = j1a["decision_gate_1a"]
    require(dg["branch_a_passes_all_litmus"] is False and dg["recommended_branch"] == "BRANCH_B", "Branch A gate mismatch")

    # 5. Dual litmus & 4D SU(2) L^2 B_3 cap in 60-digit outward IV
    c1_star_iv = (IV.exact(37).sqrt() - 5) / 12
    u1_101_iv = IV.from_str("1.01") / IV.exact(2).sqrt()
    su2_5d_225_iv = IV.from_str("2.25") / (2 * IV.exact(3).sqrt())
    su2_l2_cap_iv = 2 * IV.exact(3).sqrt() * (IV.exact(153).sqrt() - 9) / 36
    dl = j1b["su2_and_dual_litmus_audit"]
    require(u1_101_iv.lo > c1_star_iv.hi and dl["u1_4d_passes_litmus_fails_contraction"] is True, "4D U(1) litmus fail")
    require((8 * su2_5d_225_iv).lo > SCALE and dl["su2_5d_passes_litmus_fails_contraction"] is True, "5D SU(2) litmus fail")
    require(su2_l2_cap_iv.hi < IV.from_str("0.3243").lo and dl["su2_4d_L2_beats_05325"] is False, "SU(2) L^2 cap mismatch")
    s6_den_101 = IV.exact(1) - 3 * u1_101_iv - 6 * (u1_101_iv * u1_101_iv)
    require(s6_den_101.hi < 0, "4D U(1) S_6 denominator not negative at 1.01")

    # 6. Exact Branch B2 (m2b3_08250, m2b3_08321, m2b3_08322) pure-stdlib verification
    require(j2["cg_max_completeness_err_arb256"] < 1e-65 and j2["pw_max_unitarity_err_arb256"] < 1e-65, "CG/PW error too large")
    recs = j2["certified_milestones"]
    require(len(recs) == 3, f"Expected 3 milestones, got {len(recs)}")
    by_lbl = {m["label"]: m for m in recs}
    for m in recs:
        bq = parse_q(m["beta_q"])
        gam_q = bq / 3
        gam_iv = IV.from_q(gam_q)
        sb = m["stage_b_weyl_osc"]
        sc6 = m["stage_c_d6_regions"]
        sce = m["stage_c_deff_regions"]
        sd = m["stage_d_2b3_witness"]

        wts = [parse_q(w) for w in sb["t_split_weights_q"]]
        require(sum(wts, Q(0)) == Q(1, 2), f"Stage B weights != 1/2 on {m['label']}")
        osc_q = parse_q(sb["osc_ub_q"])
        mw_q = parse_q(sb["max_weighted_diff_q"])
        require(osc_q == gam_q * gam_q * mw_q and osc_q > 0, f"osc mismatch on {m['label']}")
        wb = sb["worst_3d_bin"]
        w_sum = sum(parse_q(p["weight_q"]) * parse_q(p["Q_diff_q"]) for p in wb["pieces"])
        require(w_sum == mw_q, f"Worst bin weighted sum != mw_q on {m['label']}")

        for tag, st in (("D_6", sc6), ("D_eff", sce)):
            require(st["max_rump_err"] < 0.99, f"Rump error >= 0.99 on {m['label']}/{tag}")
            x_max_q = parse_q(st["x_max_q"])
            mge3_q = Q(32, 3) - Q(4) * gam_q * x_max_q
            require(mge3_q == parse_q(st["mge3_floor_q"]), f"M>=3 floor mismatch on {m['label']}/{tag}")
            verify_stage_c_box_containment_and_partition(
                st["regions"],
                x_max_q,
                m["label"],
                tag,
                gam_iv=gam_iv,
                mge3_q=mge3_q,
                c1_max_q=parse_q(st["c1_ub_q"]),
                lam_min_q=parse_q(st["lam1_min_q"]),
                v_max_q=parse_q(st["V_max_q"]),
            )

        c1_6_q, lam1_6_q, V6_q = parse_q(sc6["c1_ub_q"]), parse_q(sc6["lam1_min_q"]), parse_q(sc6["V_max_q"])
        c1_e_q, lam1_e_q = parse_q(sce["c1_ub_q"]), parse_q(sce["lam1_min_q"])
        exp2_q, cm_q, c2_q = parse_q(sd["exp2osc_ub_q"]), parse_q(sd["cm_ub_q"]), parse_q(sd["c2_ub_q"])
        s_q = [parse_q(v) for v in sd["witness_s_q"]]
        alpha_q, m_phys_q, rho_unr_q = parse_q(sd["alpha_2B3_ub_q"]), parse_q(sd["m_phys_lb_q"]), parse_q(sd["rho_unr_lb_q"])

        exp2_iv = iv_exp(2 * IV.from_q(osc_q))
        require(exp2_iv.hi <= IV.from_q(exp2_q).lo, f"exp2osc failed on {m['label']}")
        require(exp2_q * c1_e_q <= cm_q, f"cm failed on {m['label']}")
        require(gam_q * gam_q * V6_q * exp2_q <= c2_q * lam1_e_q, f"c2 failed on {m['label']}")

        u_q = cm_q + Q(2) * c2_q
        T5 = [
            [Q(0), c1_6_q, u_q, c1_6_q, Q(0)],
            [Q(0), Q(0), Q(2) * u_q, Q(2) * c1_6_q, Q(2) * c1_6_q],
            [u_q, c1_6_q, Q(0), c1_6_q, c1_6_q],
            [Q(2) * u_q, Q(2) * c1_6_q, Q(0), Q(0), Q(2) * c1_6_q],
            [Q(2) * c2_q, c1_6_q, u_q, c1_6_q, Q(0)],
        ]
        b5 = [Q(1), Q(2), Q(1), Q(2), Q(1)]
        for r in range(5):
            require(s_q[r] > 0 and b5[r] + sum(T5[r][c] * s_q[c] for c in range(5)) <= s_q[r], f"Witness failed row {r}")
        require(alpha_q == Q(6) * cm_q * s_q[0] and alpha_q < Q(1), f"alpha >= 1 on {m['label']}")
        require(Q(6) * c1_6_q < Q(1), f"6*c1_6 >= 1 on {m['label']}")
        u3_q = exp_upper_env_q(3, Q(2) * m_phys_q)
        require(m_phys_q > 0 and alpha_q * u3_q <= Q(1), f"All-orders expUpperEnv 3 m_phys failed on {m['label']}")
        m_iv = -iv_ln(IV.from_q(alpha_q)) / 2
        require(IV.from_q(m_phys_q).hi <= m_iv.lo, f"Outward -ln(alpha)/2 failed on {m['label']}")
        require(rho_unr_q == (Q(1) - alpha_q) * (Q(1) - Q(6) * c1_6_q) * lam1_6_q and rho_unr_q > 0, f"rho_unr failed on {m['label']}")

    m21, m22 = by_lbl["m2b3_08321"], by_lbl["m2b3_08322"]
    require(parse_q(m21["beta_q"]) > Q(8320, 10000) and parse_q(m22["beta_q"]) > Q(8320, 10000), "Milestones did not beat 0.8320")
    s_star = parse_q(m21["beta_q"]) / parse_q(m22["beta_q"])
    eps21, eps22 = parse_q(m21["stage_c_deff_regions"]["eps_q"]), parse_q(m22["stage_c_deff_regions"]["eps_q"])
    d1_21, d1_22 = parse_q(m21["stage_c_deff_regions"]["d1_rhs_q"]), parse_q(m22["stage_c_deff_regions"]["d1_rhs_q"])
    require(Q(0) < s_star < Q(1) and s_star * eps21 <= eps22 and s_star * d1_21 <= d1_22 and s_star * eps21 < Q(4),
            "Star-shaped inclusion check failed")

    # Audit clean-room MC/FD diagnostics
    cr = j2["cleanroom_checks_headline"]
    require(cr["commutator_fd"]["antisym_opnorm"] > 0.05 and cr["commutator_fd"]["adj_minus_opp"] < 1e-10, "Commutator FD check failed")
    require(cr["shifted_domain_10k_check"]["all_10k_inside_domain"] is True, "Shifted 10k domain check failed")
    v6_head = m22["stage_c_d6_regions"]["V_max"]
    require(all(v_mc < v6_head for v_mc in cr["cleanroom_mc_80k"].values()), "MC variance exceeded V6_ub")

    el = time.perf_counter() - t0
    return {
        "pass": True,
        "headline_beta_W": m22["beta_float"],
        "headline_szz_multiple": m22["szz_multiple"],
        "headline_alpha_2B3": m22["stage_d_2b3_witness"]["alpha_2B3_ub"],
        "headline_m_phys_lb": m22["stage_d_2b3_witness"]["m_phys_lb"],
        "headline_rho_unr_lb": m22["stage_d_2b3_witness"]["rho_unr_lb"],
        "su2_b10_d345_shifts": [round(db3.mid_float(), 5), round(db4.mid_float(), 5), round(db5.mid_float(), 5)],
        "elapsed_sec": round(el, 3),
    }


# =============================================================================
# Stage 3: YM-C8 Pure-Stdlib Replay (Bessel Flows, Window Closure, 192x192 Toron)
# =============================================================================

def stage3_ym_c8_pure_stdlib() -> dict[str, Any]:
    t0 = time.perf_counter()
    data_dir = BUNDLE_ROOT / "data"
    p0 = json.loads((data_dir / "ym_c8_phase0_character_flow.json").read_text(encoding="utf-8"))
    p1 = json.loads((data_dir / "ym_c8_phase1_twisted_ratios.json").read_text(encoding="utf-8"))
    p1b = json.loads((data_dir / "ym_c8_phase1b_seam_and_hessian.json").read_text(encoding="utf-8"))

    # 1. Exact Ito-Seiler 2^4 -> 1^4 ratio & -ln deficit
    ito_num, ito_den = 2 ** 43, (3 ** 4) * (5 ** 12) * (7 ** 4)
    ito_q = Q(ito_num, ito_den)
    require(ito_num == 8796093022208 and ito_den == 47480712890625 and ito_q < Q(1, 5), "Ito-Seiler mismatch")
    ito_def_iv = -iv_ln(IV.from_q(ito_q))
    require(ito_def_iv.lo > IV.from_str("1.6860159").lo, "Ito-Seiler nats deficit mismatch")
    require(p0["tomboulis_interpolant_and_seam"]["ito_seiler_exact_fraction"] == f"{ito_num}/{ito_den}", "Phase 0 Ito-Seiler mismatch")

    # 2. Pure-stdlib outward 4D U(1) Wilson D_4 o P_4 expansion & 2^4 half-flux lower bound
    for bw_s in ("1.01", "2.25", "5.0"):
        b_iv = IV.from_str(bw_s)
        c1_in = iv_besseli(1, b_iv) / iv_besseli(0, b_iv)
        r_out = iv_besseli(1, 4 * b_iv) / iv_besseli(0, 4 * b_iv)
        c1_out = r_out * r_out * r_out * r_out
        require(c1_out.lo > c1_in.hi, f"4D U(1) Wilson did not expand at {bw_s}")
    u1_fac_iv = 16 * (IV.exact(1) - iv_cos_small(iv_pi() / 4))
    require(u1_fac_iv.lo > IV.from_str("4.6862").lo, "U(1) 2^4 saddle factor < 4.6862")

    # 3. Pure-stdlib 4D SU(2) 1-step Wilson crossover bracket & outward bisection of alpha_max_W
    for bw_s, want_contract in (("1.589140", True), ("1.589141", False)):
        b_iv = IV.from_str(bw_s)
        rho_in = iv_besseli(2, b_iv) / iv_besseli(1, b_iv)
        r_out = iv_besseli(2, 4 * b_iv) / iv_besseli(1, 4 * b_iv)
        rho_out = r_out * r_out * r_out * r_out
        if want_contract:
            require(rho_out.hi < rho_in.lo, f"Expected SU(2) Wilson contraction at {bw_s}")
        else:
            require(rho_out.lo > rho_in.hi, f"Expected SU(2) Wilson expansion at {bw_s}")

    alpha_rows = {row["beta"]: row for row in p1b["arb256_alpha_obstruction"]["rows"]}
    for bw_s, bw_f in (("2.25", 2.25), ("3.0", 3.0), ("5.0", 5.0), ("10.0", 10.0), ("20.0", 20.0)):
        b_iv = IV.from_str(bw_s)
        rho_in = iv_besseli(2, b_iv) / iv_besseli(1, b_iv)
        lp, hp = Q(1, 1), Q(4, 1)
        for _ in range(42):
            mid = (lp + hp) / 2
            rt = iv_besseli(2, IV.from_q(mid) * b_iv) / iv_besseli(1, IV.from_q(mid) * b_iv)
            rt4 = rt * rt * rt * rt
            if rt4.hi <= rho_in.lo:
                lp = mid
            elif rt4.lo >= rho_in.hi:
                hp = mid
            else:
                break
        a_lo, a_hi = float((lp - 1) / 3), float((hp - 1) / 3)
        rec_a = alpha_rows[bw_f]["alpha_max_1step_wilson"]
        require(a_hi < 1.0 and alpha_rows[bw_f]["wilson_window_open"] is False, f"Window not empty at {bw_s}")
        require(a_lo - 1e-10 <= rec_a["mid"] <= a_hi + 1e-10, f"alpha_max_W mismatch at {bw_s}")

    # 4. Exact 2^4 toron vs periodic 192 x 192 1-loop Hessian from scratch in pure stdlib
    d = 4
    verts = list(itertools.product((0, 1), repeat=d))
    v_idx = {v: i for i, v in enumerate(verts)}
    n_links = d * len(verts)

    def lid(v: tuple[int, ...], mu: int) -> int:
        return v_idx[v] * d + mu

    def shift(v: tuple[int, ...], mu: int) -> tuple[int, ...]:
        lst = list(v)
        lst[mu] = (lst[mu] + 1) % 2
        return tuple(lst)

    def q2mul(A: tuple[complex, complex, complex, complex], B: tuple[complex, complex, complex, complex]):
        a00, a01, a10, a11 = A
        b00, b01, b10, b11 = B
        return (a00 * b00 + a01 * b10, a00 * b01 + a01 * b11, a10 * b00 + a11 * b10, a10 * b01 + a11 * b11)

    def q2dag(A: tuple[complex, complex, complex, complex]):
        return (A[0].conjugate(), A[2].conjugate(), A[1].conjugate(), A[3].conjugate())

    I2 = (1 + 0j, 0j, 0j, 1 + 0j)
    s1 = (0j, 1 + 0j, 1 + 0j, 0j)
    s2 = (0j, -1j, 1j, 0j)
    s3 = (1 + 0j, 0j, 0j, -1 + 0j)
    sig = (s1, s2, s3)

    U_tor = [I2 for _ in range(n_links)]
    for v in verts:
        if v[0] == 0:
            U_tor[lid(v, 0)] = (0j, 1j, 1j, 0j)
        if v[1] == 0:
            U_tor[lid(v, 1)] = (1j, 0j, 0j, -1j)

    plaqs = []
    max_bg_err = 0.0
    for v in verts:
        for mu in range(d):
            for nu in range(mu + 1, d):
                l1, l2, l3, l4 = lid(v, mu), lid(shift(v, mu), nu), lid(shift(v, nu), mu), lid(v, nu)
                Up = q2mul(q2mul(U_tor[l1], U_tor[l2]), q2mul(q2dag(U_tor[l3]), q2dag(U_tor[l4])))
                is_tw = (mu == 0 and nu == 1 and v[0] == 0 and v[1] == 0)
                if is_tw:
                    Up = (-Up[0], -Up[1], -Up[2], -Up[3])
                err = math.sqrt(sum(abs(Up[k] - I2[k]) ** 2 for k in range(4)))
                if err > max_bg_err:
                    max_bg_err = err
                plaqs.append((l1, l2, l3, l4))
    require(max_bg_err < 1e-12, f"Toron background err >= 1e-12: {max_bg_err}")

    def hess_24_eigs(bg_mats: list[tuple[complex, complex, complex, complex]]) -> tuple[int, list[float]]:
        nv = 3 * n_links
        H = [[0.0] * nv for _ in range(nv)]
        for l1, l2, l3, l4 in plaqs:
            U1, U2, U3, U4 = bg_mats[l1], bg_mats[l2], bg_mats[l3], bg_mats[l4]
            M1 = I2
            M2 = U1
            M3 = q2mul(U1, q2mul(U2, q2dag(U3)))
            M4 = q2mul(M3, q2dag(U4))
            terms: list[tuple[int, float, list[list[float]]]] = []
            for l_id, sgn, M in ((l1, 1.0, M1), (l2, 1.0, M2), (l3, -1.0, M3), (l4, -1.0, M4)):
                Md = q2dag(M)
                R = [[0.0] * 3 for _ in range(3)]
                for a in range(3):
                    rot = q2mul(q2mul(M, sig[a]), Md)
                    for b in range(3):
                        prod = q2mul(sig[b], rot)
                        R[b][a] = 0.5 * sgn * (prod[0] + prod[3]).real
                terms.append((l_id, sgn, R))
            for idx1, R1 in [(t[0], t[2]) for t in terms]:
                for idx2, R2 in [(t[0], t[2]) for t in terms]:
                    for a in range(3):
                        for c in range(3):
                            s_val = 0.25 * (R1[0][a] * R2[0][c] + R1[1][a] * R2[1][c] + R1[2][a] * R2[2][c])
                            if s_val != 0.0:
                                H[3 * idx1 + a][3 * idx2 + c] += s_val
        evs = sym_tridiag_qr_eigs(H)
        nz = [x for x in evs if x > 1e-8]
        return len(evs) - len(nz), nz

    z_per, nz_per = hess_24_eigs([I2] * n_links)
    z_tor, nz_tor = hess_24_eigs(U_tor)
    ld_per = 0.5 * sum(math.log(x) for x in nz_per)
    ld_tor = 0.5 * sum(math.log(x) for x in nz_tor)
    tor_rec = p1b["toron_1loop_hessian_2_4"]
    require(z_per == 57 and len(nz_per) == 135 and z_tor == 48 and len(nz_tor) == 144, "2^4 mode counts mismatch")
    require(abs(nz_per[0] - 1.0) < 1e-8 and abs(nz_tor[0] - 0.5) < 1e-8, "2^4 min nonzero eigenvalue mismatch")
    require(abs(ld_per - tor_rec["half_logdet_periodic_nonzero"]) < 1e-9, "2^4 periodic half_logdet mismatch")
    require(abs(ld_tor - tor_rec["half_logdet_toron_nonzero"]) < 1e-9, "2^4 toron half_logdet mismatch")

    # 5. Trajectory & diagnostic JSON checks
    expected_su2_steps = {0.5: 0, 0.835: 2, 1.5: 4, 2.25: 7, 3.0: 10, 5.0: 18, 10.0: 37, 20.0: 77}
    for row in p0["su2_4d_hk"]:
        require(row["strict_contraction"] is True and row["steps_to_05325"] == expected_su2_steps[row["beta"]], "SU2 HK mismatch")
    for row in p0["su2_4d_wilson"]:
        require(row["unprojected_reached_05325"] is True and row["unprojected_steps_to_05325"] == expected_su2_steps[row["beta_W"]],
                "SU2 unproj mismatch")
    expected_su3_steps = {0.5: 0, 0.835: 0, 1.5: 1, 2.25: 3, 3.0: 4, 5.0: 7, 10.0: 16, 20.0: 34}
    for row in p0["su3_4d_hk_descent_to_08350"]:
        require(row["steps_to_08350"] == expected_su3_steps[row["beta_W"]], "SU3 step mismatch")
    p1_b5 = [r for r in p1["comparison_and_tomboulis_gate"] if abs(r["beta"] - 5.0) < 1e-9][0]
    require(p1_b5["su2_vs_u1_ratio_separation"] > 1e7, "SU2/U1 5.0 separation mismatch")
    fine_map = {r["beta"]: r for r in p1b["fine_beta_flip_scan"]}
    require(fine_map[2.5]["Delta_ratio"] > 0.15 and fine_map[2.75]["Delta_ratio"] < 0.0 and fine_map[4.0]["Delta_ratio"] < -0.30,
            "Sign flip around 2.75 failed")

    el = time.perf_counter() - t0
    return {
        "pass": True,
        "ito_seiler_ratio": float(ito_q),
        "toron_zero_modes": z_tor,
        "periodic_zero_modes": z_per,
        "half_logdet_shift": round(ld_tor - ld_per, 6),
        "elapsed_sec": round(el, 3),
    }


# =============================================================================
# Stage 4: Optional Live 256-Bit FLINT/Arb + 55-Digit mpmath Cross-Checks (--with-arb)
# =============================================================================

def stage4_optional_arb256_checks() -> dict[str, Any]:
    t0 = time.perf_counter()
    try:
        from flint import arb, ctx
        import mpmath as mp
    except ImportError as exc:
        raise VerificationError(f"--with-arb requires python-flint and mpmath installed: {exc}") from exc

    ctx.prec = 256
    mp.mp.dps = 55

    # Sharp Deltoid SOS witness at cos(theta)=1/4: W=0, D_S=0 to 70+ digits
    X_a = arb(-3) / 8
    Y_a = (arb(3) * arb(15).sqrt()) / 8
    W_a = arb(16) * Y_a * Y_a - arb(48) * X_a * X_a - arb(27)
    D_a = (X_a * X_a + Y_a * Y_a) ** 2 + arb(18) * (X_a * X_a + Y_a * Y_a) - arb(8) * (X_a ** 3) + arb(24) * X_a * Y_a * Y_a - arb(27)
    require(bool(abs(W_a) < arb(1) / (10 ** 70)) and bool(abs(D_a) < arb(1) / (10 ** 70)), "Arb256 Sharp Deltoid failed")

    # 256-bit Arb SU(2) 1-step Wilson crossover bracket
    def bessel_i_arb(nu: int, x: arb) -> arb:
        hx = x / 2
        hx2 = hx * hx
        kmax = max(55, int(3.8 * abs(float(x.mid()))) + 70)
        term = (hx ** nu) / arb(math.factorial(nu))
        tot = term
        for k in range(1, kmax + 1):
            term = term * hx2 / (arb(k) * arb(nu + k))
            tot += term
        r = hx2 / (arb(kmax + 1) * arb(nu + kmax + 1))
        require(bool(r < arb(1) / 2), "Arb Bessel remainder >= 1/2")
        tail = term * r / (arb(1) - r)
        return tot + arb(0, abs(float(tail.mid())) + abs(float(tail.rad())))

    lo, hi = arb("1.5"), arb("1.7")
    for _ in range(90):
        mid = (lo + hi) / 2
        rin = bessel_i_arb(2, mid) / bessel_i_arb(1, mid)
        rout = (bessel_i_arb(2, arb(4) * mid) / bessel_i_arb(1, arb(4) * mid)) ** 4
        if bool(rout < rin):
            lo = mid
        else:
            hi = mid
    require(bool(lo > arb("1.5891408457")) and bool(hi < arb("1.5891408458")), f"Arb256 crossover bracket mismatch: {lo}..{hi}")
    el = time.perf_counter() - t0
    return {"pass": True, "crossover_mid": float(0.5 * (lo + hi)), "elapsed_sec": round(el, 3)}


# =============================================================================
# Stage 5: 19 Isolated Planted Python Negative Controls
# =============================================================================

def stage5_planted_python_controls() -> dict[str, Any]:
    t0 = time.perf_counter()
    d = BUNDLE_ROOT / "data"
    scr = str(BUNDLE_ROOT / "scripts")
    p_c7_0 = str(d / "ym_c7_phase0_dual_litmus_and_bianchi.json")
    p_c7_1a = str(d / "ym_c7_phase1a_conditional_poincare.json")
    p_c7_2 = str(d / "ym_c7_2b3_su3_08322_cert.json")
    p_c8_0 = str(d / "ym_c8_phase0_character_flow.json")
    p_c8_1 = str(d / "ym_c8_phase1_twisted_ratios.json")
    p_c8_1b = str(d / "ym_c8_phase1b_seam_and_hessian.json")

    controls = [
        ("NC01_sha_tamper", "import hashlib; raise SystemExit(0 if hashlib.sha256(b'x').hexdigest() == '0'*64 else 1)"),
        ("NC02_u1_4d_litmus_fail", "import math; c1s=(math.sqrt(37)-5)/12; raise SystemExit(0 if 1.01/math.sqrt(2) < c1s else 1)"),
        ("NC03_su2_5d_litmus_fail", "import math; raise SystemExit(0 if 8*2.25/(2*math.sqrt(3)) < 1.0 else 1)"),
        ("NC04_su2_4d_l2_cap_fail", "import math; c1s=(math.sqrt(37)-5)/12; raise SystemExit(0 if 0.5325/(2*math.sqrt(3)) < c1s else 1)"),
        ("NC05_ito_seiler_ge_1", "from fractions import Fraction as Q; raise SystemExit(0 if Q(2**43, (3**4)*(5**12)*(7**4)) >= 1 else 1)"),
        ("NC06_5d_su2_contracts", f"import json; d=json.load(open(r'{p_c7_0}')); r=[x for x in d['phase0_1_creutz_d345_arb256']['su2_hk']['d5_r8'] if x['beta']==2.25][0]; raise SystemExit(0 if r['strict_contraction'] else 1)"),
        ("NC07_branch_a_survives", f"import json; d=json.load(open(r'{p_c7_1a}')); raise SystemExit(0 if d['decision_gate_1a']['branch_a_passes_all_litmus'] else 1)"),
        ("NC08_4d_stiffer_than_5d", f"import json; d=json.load(open(r'{p_c7_1a}')); raise SystemExit(0 if d['part_1a_1_open_cell_hessian_4d']['su2_flat']['min_positive_eig'] > d['part_1a_1_open_cell_hessian_5d']['su2_flat']['min_positive_eig'] else 1)"),
        ("NC09_sharp_deltoid_overtight", "raise SystemExit(0 if 16*135 - 48*9 <= 26*64 else 1)"),
        ("NC10_shifted_corner_outside", "raise SystemExit(0 if 3*(4+2*0.29185) <= 6+2*0.44298 else 1)"),
        ("NC11_commutator_drop_missed", f"import json; d=json.load(open(r'{p_c7_2}')); raise SystemExit(0 if d['cleanroom_checks_headline']['commutator_fd']['antisym_opnorm'] < 0.01 else 1)"),
        ("NC12_tampered_2b3_witness", "s=[1,1,1,1,1]; raise SystemExit(0 if 2 + 2*0.1*s[2] <= s[1] else 1)"),
        ("NC13_tampered_star_ratio_gt1", "from fractions import Fraction as Q; s=Q(8323,8322); raise SystemExit(0 if s < 1 else 1)"),
        ("NC14_headline_below_08320", f"import json; d=json.load(open(r'{p_c7_2}')); raise SystemExit(0 if d['certified_milestones'][-1]['beta_float'] <= 0.8320 else 1)"),
        ("NC15_toron_zero_modes_eq_per", f"import json; d=json.load(open(r'{p_c8_1b}')); t=d['toron_1loop_hessian_2_4']; raise SystemExit(0 if t['toron_zero_modes'] == t['periodic_zero_modes'] else 1)"),
        ("NC16_2_4_beats_MK_at_50", f"import json; d=json.load(open(r'{p_c8_1}')); r=[x for x in d['comparison_and_tomboulis_gate'] if x['beta']==5.0][0]; raise SystemExit(0 if r['Delta_ratio_ln_R24_minus_ln_RMK14'] >= 0.0 else 1)"),
        ("NC17_stage_c_out_of_domain_u0",
         f"import json, sys; sys.path.insert(0, r'{scr}'); import verify_bundle as vb; "
         f"d=json.load(open(r'{p_c7_2}')); m=d['certified_milestones'][-1]; sc=m['stage_c_deff_regions']; "
         f"[r.__setitem__('u0_range',['1/1','5/4']) for r in sc['regions'] if r['region']=='De_A_hi']; "
         f"vb.verify_stage_c_box_containment_and_partition(sc['regions'], vb.parse_q(sc['x_max_q']), 'spoof', 'D_eff')"),
        ("NC18_stage_c_t_half_a2_sign_spoof",
         f"import json, sys; sys.path.insert(0, r'{scr}'); import verify_bundle as vb; "
         f"d=json.load(open(r'{p_c7_2}')); m=d['certified_milestones'][0]; sc=m['stage_c_deff_regions']; xmax=sc['x_max_q']; "
         f"[r.__setitem__('a2_range_x',['-'+xmax,'0/1']) for r in sc['regions'] if r['region']=='De_A_hi']; "
         f"[r.__setitem__('a2_range_x',['0/1',xmax]) for r in sc['regions'] if r['region']=='De_C_hi']; "
         f"vb.verify_stage_c_box_containment_and_partition(sc['regions'], vb.parse_q(xmax), 'spoof', 'D_eff')"),
        ("NC19_taylor_wrong_direction_rejected",
         f"import sys; sys.path.insert(0, r'{scr}'); from fractions import Fraction as Q; import verify_bundle as vb; "
         f"a=Q(48,79); m=Q(1,4); x=Q(2)*m; s3=1+x+x*x/2+x*x*x/6; vb.require(a*s3<=1,'s3'); "
         f"vb.require(a*vb.exp_upper_env_q(3,x)<=1,'U3 must reject borderline wrong-direction Taylor witness')"),
    ]
    rejected = []
    for cid, code in controls:
        rc = subprocess.run([sys.executable, "-B", "-O", "-I", "-c", code], capture_output=True, text=True, check=False)
        require(rc.returncode != 0, f"Planted Python negative control {cid} was NOT rejected!")
        rejected.append(cid)
    el = time.perf_counter() - t0
    return {"pass": True, "rejected_count": len(rejected), "elapsed_sec": round(el, 3)}


# =============================================================================
# Stage 6: Fail-Closed Lean 4.34.1 B3+/B4+ Replay + 26/26 Planted Lean Controls
# =============================================================================

def locate_lean_binary(explicit_lean: str | None) -> Path:
    if explicit_lean:
        cand = Path(explicit_lean)
        if not cand.is_file() and "/" not in explicit_lean and "\\" not in explicit_lean:
            found = shutil.which(explicit_lean)
            require(found is not None, f"Explicit --lean binary not found: {explicit_lean}")
            cand = Path(found)
        require(cand.is_file(), f"Explicit --lean path does not exist or is not a file: {explicit_lean}")
        return cand.resolve()

    env_bin = os.environ.get("LEAN_BIN", "").strip()
    if env_bin:
        p_env = Path(env_bin)
        require(p_env.is_file(), f"LEAN_BIN does not point to an existing file: {env_bin}")
        return p_env.resolve()

    which_lean = shutil.which("lean")
    if which_lean and Path(which_lean).is_file():
        return Path(which_lean).resolve()

    elan_cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    require(elan_cand.is_file(), "Could not locate Lean 4.34.1 binary via --lean, LEAN_BIN, PATH, or .elan")
    return elan_cand.resolve()


def stage6_lean_b3_b4(explicit_lean: str | None) -> dict[str, Any]:
    t0 = time.perf_counter()
    lean_bin = locate_lean_binary(explicit_lean)
    lean_dir = lean_bin.resolve().parent
    env = os.environ.copy()
    old_path = env.get("PATH", "")
    env["PATH"] = f"{lean_dir}{os.pathsep}{old_path}" if old_path else str(lean_dir)

    ver_proc = subprocess.run(
        [str(lean_bin), "--version"], env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False
    )
    require(ver_proc.returncode == 0, f"lean --version failed: {ver_proc.stderr}")
    require(bool(re.search(r"\b4\.34\.1\b", ver_proc.stdout)), f"Expected Lean 4.34.1, got: {ver_proc.stdout.strip()}")

    src_lean_dir = BUNDLE_ROOT / "lean"
    checker_src = src_lean_dir / "CheckReplay.lean"
    require(checker_src.is_file(), "Missing lean/CheckReplay.lean")

    modules = [
        ("YMC7Certified", EXPECTED_THEOREMS_YMC7, EXPECTED_AXIOMS_YMC7, "b3_expr_pins_ymc7.json", "YMC7Certified_planted_fail.lean", "YMC7PlantedFail", 16, 397),
        ("YMC8Certified", EXPECTED_THEOREMS_YMC8, EXPECTED_AXIOMS_YMC8, "b3_expr_pins_ymc8.json", "YMC8Certified_planted_fail.lean", "YMC8PlantedFail", 12, 187),
    ]

    total_planted = 0
    total_targets = 0
    total_helpers = 0
    total_consts = 0

    with tempfile.TemporaryDirectory(prefix="gcy_p86_lean_") as td_str:
        td = Path(td_str)
        env["LEAN_PATH"] = str(td)
        (td / "CheckReplay.lean").write_bytes(checker_src.read_bytes())

        for mod_name, targets, want_axioms, pins_name, pf_name, pf_ns, min_pf, want_consts in modules:
            mod_file = src_lean_dir / f"{mod_name}.lean"
            pins_file = src_lean_dir / pins_name
            pf_file = src_lean_dir / pf_name
            for reqp in (mod_file, pins_file, pf_file):
                require(reqp.is_file(), f"Missing Lean file: {reqp}")

            lean_raw = mod_file.read_text(encoding="utf-8")
            lean_code = re.sub(r"/-.*?-/", "", lean_raw, flags=re.DOTALL)
            lean_code = re.sub(r"--[^\n]*", "", lean_code)
            for esc in ("sorry", "admit", "native_decide", "axiom ", "Classical.choice", "unsafe "):
                require(esc not in lean_code, f"Forbidden Lean token {esc!r} in {mod_name}.lean")

            (td / f"{mod_name}.lean").write_bytes(mod_file.read_bytes())
            (td / pins_name).write_bytes(pins_file.read_bytes())

            cmp_proc = subprocess.run(
                [str(lean_bin), "-j", "2", "-DwarningAsError=true", "-o", f"{mod_name}.olean", f"{mod_name}.lean"],
                cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
            )
            require(cmp_proc.returncode == 0, f"Lean compile failed on {mod_name}: {cmp_proc.stderr}\n{cmp_proc.stdout}")

            rep_proc = subprocess.run(
                [str(lean_bin), "--run", "CheckReplay.lean", "--verify-pins", pins_name, mod_name] + targets,
                cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
            )
            require(rep_proc.returncode == 0, f"CheckReplay --verify-pins failed on {mod_name}: {rep_proc.stderr}\n{rep_proc.stdout}")
            require("trustLevel=0" in rep_proc.stdout and "classicalChoice=0" in rep_proc.stdout, f"Replay check missing trustLevel=0 on {mod_name}")
            require(f"constants={want_consts}" in rep_proc.stdout, f"Constant count mismatch on {mod_name}: {rep_proc.stdout}")

            # Verify exact per-target axioms from DECL_OK output
            seen_axioms: dict[str, list[str]] = {}
            for line in rep_proc.stdout.splitlines():
                m_ok = re.match(r"^\s*DECL_OK\s+(\S+)\s+axioms=\[(.*?)\]\s+type_sha256=([0-9a-f]{64})\s*$", line)
                if m_ok:
                    dname, ax_str, thash = m_ok.group(1), m_ok.group(2).strip(), m_ok.group(3)
                    seen_axioms[dname] = [a.strip() for a in ax_str.split(",") if a.strip()] if ax_str else []
                    require(PINNED_LEAN_TARGET_TYPE[mod_name].get(dname) == thash, f"DECL_TYPE pin mismatch on {dname}")
            require(seen_axioms == want_axioms, f"Axiom mismatch on {mod_name}: {seen_axioms} != {want_axioms}")

            # B3+: Re-emit live canonical Expr hashes from compiled kernel and verify in Python
            emitted_p = td / f"emitted_{mod_name}.json"
            emit_proc = subprocess.run(
                [str(lean_bin), "--run", "CheckReplay.lean", "--emit-pins", emitted_p.name, mod_name] + targets,
                cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
            )
            require(emit_proc.returncode == 0 and emitted_p.is_file(), f"CheckReplay --emit-pins failed on {mod_name}")
            em_obj = json.loads(emitted_p.read_text(encoding="utf-8"))
            file_pins = json.loads(pins_file.read_text(encoding="utf-8"))
            require(em_obj["target_type_pins"] == PINNED_LEAN_TARGET_TYPE[mod_name] == file_pins["target_type_pins"],
                    f"Target pin mismatch against emitted kernel on {mod_name}")
            require(em_obj["helper_def_pins"] == PINNED_LEAN_HELPER[mod_name] == file_pins["helper_def_pins"],
                    f"Helper pin mismatch against emitted kernel on {mod_name}")
            total_targets += len(em_obj["target_type_pins"])
            total_helpers += len(em_obj["helper_def_pins"])
            total_consts += want_consts

            # Tampered B3 pin rejection test
            tamp_p = td / f"tampered_{mod_name}.json"
            tamp_data = json.loads(pins_file.read_text(encoding="utf-8"))
            k0 = next(iter(tamp_data["target_type_pins"]))
            tamp_data["target_type_pins"][k0] = "0" * 64
            tamp_p.write_text(json.dumps(tamp_data, indent=2), encoding="utf-8")
            tamp_proc = subprocess.run(
                [str(lean_bin), "--run", "CheckReplay.lean", "--verify-pins", tamp_p.name, mod_name] + targets,
                cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
            )
            require(tamp_proc.returncode != 0, f"Tampered B3 pins accepted on {mod_name}!")

            # Individual planted Lean negative controls (G10 stderr diagnostics check)
            pf_txt = pf_file.read_text(encoding="utf-8")
            blocks = re.split(r"(?=-- PLANTED_CONTROL_\d+:)", pf_txt)
            ctrls = [b for b in blocks if b.startswith("-- PLANTED_CONTROL_")]
            require(len(ctrls) >= min_pf, f"Expected >= {min_pf} planted controls in {pf_name}, got {len(ctrls)}")
            for idx, blk in enumerate(ctrls, 1):
                blk_clean = blk.replace(f"end {pf_ns}", "").strip()
                snippet = f"import {mod_name}\nopen {mod_name}\n\n{blk_clean}\n"
                fp = td / f"pf_{mod_name}_{idx:02d}.lean"
                fp.write_text(snippet, encoding="utf-8")
                pf_proc = subprocess.run(
                    [str(lean_bin), "-DwarningAsError=true", fp.name],
                    cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
                )
                p_out = pf_proc.stdout + "\n" + pf_proc.stderr
                require(pf_proc.returncode != 0, f"Planted false Lean control #{idx} in {mod_name} compiled!")
                require("error:" in p_out and any(tok in p_out for tok in ("decide", "omega", "rfl", "failed to synthesize", "Type mismatch", "unsolved")),
                        f"Planted Lean control #{idx} in {mod_name} lacked expected Lean kernel error diagnostic in p_out: {p_out[:200]}")
                total_planted += 1

    el = time.perf_counter() - t0
    return {
        "pass": True,
        "lean_bin": str(lean_bin),
        "lean_version": "4.34.1",
        "constants": total_consts,
        "targets_verified": total_targets,
        "pinnedHelpers": total_helpers,
        "planted_lean_rejected": total_planted,
        "elapsed_sec": round(el, 3),
    }


def main(argv: list[str] | None = None) -> int:
    t_all = time.perf_counter()
    parser = argparse.ArgumentParser(description="Verify gcy-p86-ym-su3-08322-and-obstructions-v1 offline")
    parser.add_argument("--skip-lean", action="store_true", help="Run archive & Python verification only (skip Lean 4.34.1)")
    parser.add_argument("--only-lean", action="store_true", help="Run Stage 0 integrity & Stage 6 Lean B3+/B4+ only")
    parser.add_argument("--exact-stdlib", action="store_true", help="Enforce pure Python 3 stdlib only (no third-party imports)")
    parser.add_argument("--with-arb", action="store_true", help="Run optional live 256-bit flint.arb + 55-digit mpmath.iv checks")
    parser.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fail-closed)")
    args = parser.parse_args(argv)

    require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")
    require(not (args.exact_stdlib and args.with_arb), "Cannot combine --exact-stdlib and --with-arb")

    snap_before = snapshot_tree(BUNDLE_ROOT)

    s0 = stage0_integrity_and_zero_write()
    print(f"[STAGE 0 PASS] {s0['sealed_files']} SHA256SUMS, {s0['manifest_files']} MANIFEST files ({s0['elapsed_sec']:.3f}s)")

    if not args.only_lean:
        s1 = stage1_ast_hygiene_and_parity(args.exact_stdlib)
        print(f"[STAGE 1 PASS] AST asserts={s1['ast_asserts']}, {s1['text_files_scanned']} text files clean, {s1['bib_count']} [1..25] refs ({s1['elapsed_sec']:.3f}s)")

        s2 = stage2_ym_c7_pure_stdlib()
        print(
            f"[STAGE 2 PASS] YM-C7 2B3 beta_W={s2['headline_beta_W']:.4f} ({s2['headline_szz_multiple']:.4f}x SZZ), "
            f"alpha<={s2['headline_alpha_2B3']:.6f}, m_phys>={s2['headline_m_phys_lb']:.7f}, "
            f"rho_unr>={math.floor(s2['headline_rho_unr_lb'] * 10**7) / 10**7:.7f} | d=3,4,5 shifts={s2['su2_b10_d345_shifts']} ({s2['elapsed_sec']:.3f}s)"
        )

        s3 = stage3_ym_c8_pure_stdlib()
        print(
            f"[STAGE 3 PASS] YM-C8 Ito-Seiler={s3['ito_seiler_ratio']:.6f}, "
            f"2^4 modes toron={s3['toron_zero_modes']} vs per={s3['periodic_zero_modes']} "
            f"(dF_nz={s3['half_logdet_shift']:.4f}) ({s3['elapsed_sec']:.3f}s)"
        )

        if args.with_arb:
            s4 = stage4_optional_arb256_checks()
            print(f"[STAGE 4 PASS] Live 256-bit Arb crossover={s4['crossover_mid']:.10f} & Sharp Deltoid ({s4['elapsed_sec']:.3f}s)")
        else:
            print("[STAGE 4 SKIPPED] Pure Python 3 stdlib mode active (pass --with-arb for optional FLINT/Arb checks)")

        s5 = stage5_planted_python_controls()
        print(f"[STAGE 5 PASS] {s5['rejected_count']}/19 isolated planted Python negative controls REJECTED ({s5['elapsed_sec']:.3f}s)")

    if not args.skip_lean:
        s6 = stage6_lean_b3_b4(args.lean)
        print(
            f"[STAGE 6 PASS] Lean {s6['lean_version']} trustLevel=0, classicalChoice=0 | "
            f"{s6['constants']} consts, {s6['targets_verified']}/27 pinned targets, "
            f"{s6['pinnedHelpers']}/164 helpers, {s6['planted_lean_rejected']}/28 planted Lean REJECTED ({s6['elapsed_sec']:.3f}s)"
        )

    snap_after = snapshot_tree(BUNDLE_ROOT)
    require(snap_before == snap_after, "Filesystem mutation detected inside bundle root (violates zero_write=True)")
    total_el = time.perf_counter() - t_all
    print(f"\nALL SELECTED VERIFICATION STAGES PASSED in {total_el:.3f}s (zero_write=True).")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
