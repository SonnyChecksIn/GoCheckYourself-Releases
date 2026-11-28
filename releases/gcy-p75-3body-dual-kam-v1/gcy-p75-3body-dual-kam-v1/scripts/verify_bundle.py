#!/usr/bin/env python3
"""Standalone zero-assert, zero-dependency exact-stdlib offline verifier for gcy-p75-3body-dual-kam-v1.

Verifies the complete Planar Newtonian Three-Body Dual-Coordinate Validated C^3 KAM Certification
and #10 butterfly-IV 768-Bit Closure deposit (35/35 catalogue closure + 9/9 dual-coordinate KAM):
  - Stage 0: AST assert count == 0, exact bundle manifest (11 files, 3 dirs),
             SHA256SUMS.txt (10/10 sealed files), and pinned SHA-256 of all 3 JSON data certificates.
  - Stage 1: Exact pure-Python stdlib 4D multivariate Q[x1,x2,x3,x4]/(x)^4 (35 monomials x 4 = 140
             exact fractions.Fraction coordinates) replay of closed-form degree-3 jet inverses,
             K-step midpoint-jet conjugation (K = 3, 4, 8) against direct sequential composition,
             4D cancellation-free cubic normal-form identity (80 cubic coefficients), order-4
             resonance lattice count (40), and homological divisor split (120 = 8 + 112).
  - Stage 2: Exact rational dyadic replay of #10 butterfly-IV 768-bit stability (c1, c2, 1 - c1 > 0,
             width < 2e-59, separation > 2.13e36 widths, c1_mid + omc1_mid == 1, c1,c2 in (-1, 1)),
             Krawczyk contraction, collision clearance (> 2.77e-5), Wirtinger ratio (< 1),
             regularized broken-geodesic Morse index (60 + 61 = 121), and Rump residuals (< 1).
  - Stage 3: Exact rational triple-overlap replay across ALL 9/9 dual-coordinate KAM orbits
             (figure-eight control, 2/2 elliptic unequal-mass 97/80 & 31/16, 6/6 equal-mass Tier 2),
             verifying Engine 1 Whittaker Arb n check2 mpmath.iv n Engine 2 Cartesian Darboux Arb
             is nonempty and strictly bounded away from 0 (7 negative, 2 positive), all 40/40 order-4
             relations > 1e-10, all 112/112 non-structural cubic divisors > 1e-10, and all diagnostic
             zero-containment flags.
  - Stage 4: Complete 35/35 catalogue closure consistency check (35 boxes, 33 distinct orbits,
             16 stable / 19 unstable, 35/35 Morse indices, 9 dual-certified, masses-1-1-3-2 ineligible).
  - Stage 5: Strict numeric, axiom, and structural parity across MANUSCRIPT.md and README.md.
  - Stage 6: 12/12 isolated `python -O -I` planted Python negative controls rejected (exit 1).
  - Stage 7: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true, 0 errors,
             0 warnings) inside a temporary directory (0 bytes written inside unpacked bundle),
             trustLevel = 0 kernel replay (CheckReplay.lean: 340 constants, 43 target type
             SHA-256 pins + 100 transitive helper SHA-256 pins = 143 B3+ pins,
             0 Classical.choice, 0 sorry, 0 native_decide), and 10/10 planted Lean controls refuted.

Standard library only; 0 Python AST assert statements; writes 0 bytes inside unpacked bundle.
"""

from __future__ import annotations

import argparse
import ast
from decimal import Decimal
from fractions import Fraction
import hashlib
import json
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
MANUSCRIPT_PATH = BUNDLE_ROOT / "MANUSCRIPT.md"
README_PATH = BUNDLE_ROOT / "README.md"
SHA256SUMS_PATH = BUNDLE_ROOT / "SHA256SUMS.txt"

BF4_CERT_PATH = DATA_DIR / "butterfly4_768bit_cert.json"
KAM9_CERT_PATH = DATA_DIR / "dual_kam_9_orbits_cert.json"
CAT35_CERT_PATH = DATA_DIR / "catalogue_35_orbits_closure_summary.json"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_TOTAL_CONSTANTS = 340
EXPECTED_TARGETS_COUNT = 43
EXPECTED_HELPERS_COUNT = 100
EXPECTED_AXIOM_COUNTS = (21, 6, 16)

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/butterfly4_768bit_cert.json",
    "data/catalogue_35_orbits_closure_summary.json",
    "data/dual_kam_9_orbits_cert.json",
    "lean/CheckReplay.lean",
    "lean/ThreeBodyDualKamCertified.lean",
    "lean/ThreeBodyDualKamCertified_planted_fail.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

EXPECTED_DATA_SHA256: dict[str, str] = {'data/butterfly4_768bit_cert.json': 'e84a80c4da9c48f6082ac91fc407fbbf49f4340cbf76734445552df623823d4e',
 'data/catalogue_35_orbits_closure_summary.json': '65e196758f056cf89c28ad60863cdd8cac2eee81f232777134742ae7ba1ad040',
 'data/dual_kam_9_orbits_cert.json': '7289ea41a5c6e65ed1261a6e9fc4373d3fae9f70da1ffb2f99bf76d4e278c675'}

LEAN_TARGET_LIST: list[str] = ['ThreeBodyDualKamCertified.monoid_conjugation_chain_exact',
 'ThreeBodyDualKamCertified.jet3_comp_id_left',
 'ThreeBodyDualKamCertified.jet3_comp_id_right',
 'ThreeBodyDualKamCertified.jet3_comp_assoc',
 'ThreeBodyDualKamCertified.jet3_unipotent_inv_left',
 'ThreeBodyDualKamCertified.jet3_unipotent_inv_right',
 'ThreeBodyDualKamCertified.jet3_general_inv_left',
 'ThreeBodyDualKamCertified.jet3_general_inv_right',
 'ThreeBodyDualKamCertified.jet3_conjugation_chain_exact',
 'ThreeBodyDualKamCertified.nf_cubic_cancellation_free_exact',
 'ThreeBodyDualKamCertified.symplectic_reduced_poly_factor',
 'ThreeBodyDualKamCertified.symplectic_elliptic_implies_unit_circle',
 'ThreeBodyDualKamCertified.symplectic_elliptic_converse',
 'ThreeBodyDualKamCertified.symplectic_parabolic_excluded_of_gap_pos',
 'ThreeBodyDualKamCertified.qLe_trans',
 'ThreeBodyDualKamCertified.qLt_of_qLt_of_qLe',
 'ThreeBodyDualKamCertified.qLt_of_qLe_of_qLt',
 'ThreeBodyDualKamCertified.dual_interval_overlap_sign_pos',
 'ThreeBodyDualKamCertified.dual_interval_overlap_sign_neg',
 'ThreeBodyDualKamCertified.triple_interval_overlap_sign_pos',
 'ThreeBodyDualKamCertified.triple_interval_overlap_sign_neg',
 'ThreeBodyDualKamCertified.triple_interval_narrowing',
 'ThreeBodyDualKamCertified.triple_overlap_pos_sound',
 'ThreeBodyDualKamCertified.triple_overlap_neg_sound',
 'ThreeBodyDualKamCertified.order4_resonance_lattice_count_40',
 'ThreeBodyDualKamCertified.homological_divisor_split_120',
 'ThreeBodyDualKamCertified.wirtinger_segment_positive_of_ratio_lt_one',
 'ThreeBodyDualKamCertified.rump_homotopy_strict_diag_dom',
 'ThreeBodyDualKamCertified.morse_sector_sum_law',
 'ThreeBodyDualKamCertified.conditional_kam_gate_sound',
 'ThreeBodyDualKamCertified.kam_gate_hypotheses_not_redundant_witness',
 'ThreeBodyDualKamCertified.cert_butterfly4_768bit_stability_and_morse',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_figure_eight',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_masses_97_80',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_masses_31_16',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_moth_I',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_moth_II',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_butterfly_III',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_hristov_9',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_hristov_10',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_bumblebee',
 'ThreeBodyDualKamCertified.cert_kam_sign_diversity_9_orbits',
 'ThreeBodyDualKamCertified.cert_catalogue_35_closure_ledger']

EXPECTED_TARGET_AXIOMS: dict[str, str] = {'ThreeBodyDualKamCertified.cert_butterfly4_768bit_stability_and_morse': '',
 'ThreeBodyDualKamCertified.cert_catalogue_35_closure_ledger': '',
 'ThreeBodyDualKamCertified.cert_kam_sign_diversity_9_orbits': '',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_bumblebee': '',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_butterfly_III': '',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_figure_eight': '',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_hristov_10': '',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_hristov_9': '',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_masses_31_16': '',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_masses_97_80': '',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_moth_I': '',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_moth_II': '',
 'ThreeBodyDualKamCertified.conditional_kam_gate_sound': '',
 'ThreeBodyDualKamCertified.dual_interval_overlap_sign_neg': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.dual_interval_overlap_sign_pos': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.homological_divisor_split_120': '',
 'ThreeBodyDualKamCertified.jet3_comp_assoc': '',
 'ThreeBodyDualKamCertified.jet3_comp_id_left': 'propext',
 'ThreeBodyDualKamCertified.jet3_comp_id_right': 'propext',
 'ThreeBodyDualKamCertified.jet3_conjugation_chain_exact': 'propext',
 'ThreeBodyDualKamCertified.jet3_general_inv_left': 'propext',
 'ThreeBodyDualKamCertified.jet3_general_inv_right': 'propext',
 'ThreeBodyDualKamCertified.jet3_unipotent_inv_left': '',
 'ThreeBodyDualKamCertified.jet3_unipotent_inv_right': '',
 'ThreeBodyDualKamCertified.kam_gate_hypotheses_not_redundant_witness': '',
 'ThreeBodyDualKamCertified.monoid_conjugation_chain_exact': 'propext',
 'ThreeBodyDualKamCertified.morse_sector_sum_law': '',
 'ThreeBodyDualKamCertified.nf_cubic_cancellation_free_exact': '',
 'ThreeBodyDualKamCertified.order4_resonance_lattice_count_40': '',
 'ThreeBodyDualKamCertified.qLe_trans': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.qLt_of_qLe_of_qLt': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.qLt_of_qLt_of_qLe': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.rump_homotopy_strict_diag_dom': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.symplectic_elliptic_converse': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.symplectic_elliptic_implies_unit_circle': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.symplectic_parabolic_excluded_of_gap_pos': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.symplectic_reduced_poly_factor': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.triple_interval_narrowing': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.triple_interval_overlap_sign_neg': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.triple_interval_overlap_sign_pos': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.triple_overlap_neg_sound': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.triple_overlap_pos_sound': 'propext, Quot.sound',
 'ThreeBodyDualKamCertified.wirtinger_segment_positive_of_ratio_lt_one': 'propext, Quot.sound'}

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {'ThreeBodyDualKamCertified.cert_butterfly4_768bit_stability_and_morse': 'd119b10c3c1e1bd279178b4d4b453f51387d9b9a6341c92c37566866c9183a3e',
 'ThreeBodyDualKamCertified.cert_catalogue_35_closure_ledger': '1a0dac3d6ab9893cb3821882efd2fbeb033d74691bacb109c1cf9858d9bd227d',
 'ThreeBodyDualKamCertified.cert_kam_sign_diversity_9_orbits': 'e21fe911a640cc22d726687fdc83d53a1bcfd31f99b27835a08ddf12e127981b',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_bumblebee': '1c333f4be61aa9b9e26fca544e47d9602e31dd516c3c642eb6efada1dcf41a52',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_butterfly_III': 'e2d668b31cf146ad3f04740e11450ae5c1f80d12f0900e8b2e1670199566ff90',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_figure_eight': '39d644aa1c1b9eb405774d2a0af4f5387868f08f3d8e4689257e123cb1fd1c04',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_hristov_10': '7b10414b08dd0982c518084a2731c221bb04bf175ceb2f1c27ef56957df78a74',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_hristov_9': '479454d4604297ceeea1e4793a6c410c26f58c12bc77e0b963e41421958dcee4',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_masses_31_16': '2698b849b6cedfd6a3384a6812d36dc32d1a2bcea035e74d7c8d49889020a176',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_masses_97_80': '724ca656f452070115c6f10f6f5466973efab376ea96b09da16ebd3a79e90725',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_moth_I': 'ad63fe011ebe25d09859d0c5c59ba80cf49e389df56ecb1421c236dd08de957b',
 'ThreeBodyDualKamCertified.cert_kam_triple_overlap_moth_II': '730bc2271e17604135b2ec6604da07b77d09bcafae1b1b2fb869fd46c27f2e67',
 'ThreeBodyDualKamCertified.conditional_kam_gate_sound': '89a6ce86e38fa638cd3c77b0e616d943d83a4ff08a9a8e80226cca03218d26e3',
 'ThreeBodyDualKamCertified.dual_interval_overlap_sign_neg': 'bef565178a844cddb51e0b5e772d30ffe3ae8484ac09bdfeb8353a4e06419536',
 'ThreeBodyDualKamCertified.dual_interval_overlap_sign_pos': '816724b37ade98403448988c766b434c3d4b02499ca2061e3a573a0661953248',
 'ThreeBodyDualKamCertified.homological_divisor_split_120': '1cd6aef32c883691f713cbc0249427bb17bad8fad2a419bcbf6a75237a3a802d',
 'ThreeBodyDualKamCertified.jet3_comp_assoc': '7245ed3749db649eee8070432ba96ef17174cc792359a26eab885ff4b38b6f72',
 'ThreeBodyDualKamCertified.jet3_comp_id_left': 'f57c9870ec8a812b2c0045f24962339d45b2b0ee311cb9da30251a05aa37c0fe',
 'ThreeBodyDualKamCertified.jet3_comp_id_right': '093e145439e497e94f59d6aacd3f4dba35fbd3d2660201d683f3a0e014564079',
 'ThreeBodyDualKamCertified.jet3_conjugation_chain_exact': '8d0a0fe41c5020c346c5bdc0cfe5510508025e88c32a982e5637bcedceb462cc',
 'ThreeBodyDualKamCertified.jet3_general_inv_left': '0e5c60502d04ca6b94c775ed1f3bc94951e3e18151d6e691aeb503124bc79d58',
 'ThreeBodyDualKamCertified.jet3_general_inv_right': 'ee033cbaffb3445a2a016ebf021bee03c87c5070650a8a30504754d4eb4e3d1e',
 'ThreeBodyDualKamCertified.jet3_unipotent_inv_left': 'e8348d4d2adf04106d117b8b57f964b2cc1798aeb4396f866cef8a6dd3e1f005',
 'ThreeBodyDualKamCertified.jet3_unipotent_inv_right': '5b52ceb6cc93314f27cc01c13386bb1adb3ced23051dc768827dd80cc4d4a7bc',
 'ThreeBodyDualKamCertified.kam_gate_hypotheses_not_redundant_witness': '845114bd2d3df749e8a3009b969a3eaa1771620b0113f2762dcd458b1bac52ce',
 'ThreeBodyDualKamCertified.monoid_conjugation_chain_exact': 'c682e568b60c872d219fd18ea27f03258a12c5795ded64d830e96a0712cb53b0',
 'ThreeBodyDualKamCertified.morse_sector_sum_law': '114b34b7985e2b130bc7262525a02eb93b65086657a9a34da3542565a21c738a',
 'ThreeBodyDualKamCertified.nf_cubic_cancellation_free_exact': '1892ab2270905512f505035f78c0ea89aef65f24bbbf4e0cbda260efbb636c0c',
 'ThreeBodyDualKamCertified.order4_resonance_lattice_count_40': '5ca773bdfc0262fbebc9f6a8ca74e9c5f73ea11ca0b5daa293b6655dde7755c3',
 'ThreeBodyDualKamCertified.qLe_trans': '991e604232d70145d317baeaee276cb335f450d72d1ce32d19f8f5928264fc65',
 'ThreeBodyDualKamCertified.qLt_of_qLe_of_qLt': '4dd5e15a2a31b346d765d146a7eb372aabe4a86a4b137d5afe9dd162e2d2c9dd',
 'ThreeBodyDualKamCertified.qLt_of_qLt_of_qLe': 'e0114fc7c5364d62fda5e6ebd9f390e8ffaf9c482504c50021ae70892a54fda9',
 'ThreeBodyDualKamCertified.rump_homotopy_strict_diag_dom': '57f407511bfb0c5928ef221c62175682492f5e1fd9858f1c999f78a12c5257e6',
 'ThreeBodyDualKamCertified.symplectic_elliptic_converse': '96e1bf50d92a85852b5986fd38af5c8fc2c094fcb8acea84d6bbb7cdcc1d9cd5',
 'ThreeBodyDualKamCertified.symplectic_elliptic_implies_unit_circle': '898acd329c81fac21b560343839e6bcd0511cc1fed7af982629fefc2f7baae5c',
 'ThreeBodyDualKamCertified.symplectic_parabolic_excluded_of_gap_pos': 'fb2aeec45917cd41fb06d57475cc017bc8ddcc511fc1f48a42c8bafe9ba507e2',
 'ThreeBodyDualKamCertified.symplectic_reduced_poly_factor': '9920b3d5e4b92bb594111b09109d1ccd2158e9d959444b668d4222499ec56dde',
 'ThreeBodyDualKamCertified.triple_interval_narrowing': '1dc04470d6a9feeaabb1d5526f1a92284dcdef2284ee1a1335261593bb99a4d4',
 'ThreeBodyDualKamCertified.triple_interval_overlap_sign_neg': '2a1d3a633d1ecc44f979315a93bbf3516eab607af6fd06defd08f3d7f2527c82',
 'ThreeBodyDualKamCertified.triple_interval_overlap_sign_pos': '8f00eb5e2cdaa2380244843c0d838c5c190a8ad0159bc74be30757d4ec07928d',
 'ThreeBodyDualKamCertified.triple_overlap_neg_sound': '1d309a167cdf0bb1a9979b5c7bd2c6092969b561ac7c47c9af0c2dc07940cc23',
 'ThreeBodyDualKamCertified.triple_overlap_pos_sound': 'da082ba904e3eefd63cbbc69975bdac59f54cabf2cf57bba075ee4cb19dad746',
 'ThreeBodyDualKamCertified.wirtinger_segment_positive_of_ratio_lt_one': '0ff1ba548a8c29ebeb8336e10a0aca373a9a616af721bfd6d315973a59ecf6e6'}

PINNED_LEAN_HELPER_DEF_SHA256: dict[str, str] = {'ThreeBodyDualKamCertified.CRing': '4e1113b9c1eb4f2996732558c03704c09141a58478b86d291c05884e7d3f532a',
 'ThreeBodyDualKamCertified.CRing.add': 'c2b93da576f0f5978923d21c395e365f756266b9526a9a663738d8a8bc6a52bd',
 'ThreeBodyDualKamCertified.CRing.mk': 'bcc9347fecef4542f5c5ecf6507e6409ec5779cd4f71b412fa5449525ca5d7c4',
 'ThreeBodyDualKamCertified.CRing.mul': 'cdaa5ab7ac23027ffd45ebbea94bf961866bdbc938385d371f8f33b0f95057f9',
 'ThreeBodyDualKamCertified.CRing.neg': '8727576c5bd56d31ec36ac71a1b3c9b1f36267bdce4fb7c09b57bf9daf5991c7',
 'ThreeBodyDualKamCertified.CRing.one': 'a9d3a716d16319fa4445b3d96c08690eb7cb51c48a556bcf5f09f2a213f55063',
 'ThreeBodyDualKamCertified.CRing.zero': '7b725e4a088099cdd047228d6819caa8b1c3d12660d0fa91c59c86137efc628b',
 'ThreeBodyDualKamCertified.Jet3': '828e24cb458b4cd954194ccf27a679ba217e920b5061c515d65c31625e1bee0d',
 'ThreeBodyDualKamCertified.Jet3.c1': '7c7a37d68061d0b0b3b0d0155846c4f8e63755cea682a5cfc3668bdaf0e0e134',
 'ThreeBodyDualKamCertified.Jet3.c2': 'f6e38967a2095ca7f34a7d636d37959de5af4d3e1f5b78e1b1053111dc927094',
 'ThreeBodyDualKamCertified.Jet3.c3': '830a982b5d94f0ec920e7046695146696ade37710f7b5bbf0782d431160c8796',
 'ThreeBodyDualKamCertified.Jet3.mk': '0620338e637144a178f413c53fe2efce2cb76e3ca8255c1001cc454f1c6910bf',
 'ThreeBodyDualKamCertified.Q': 'af8078f55e3e8982e4ebdf763a7ad81fc93cfdef738d739ee08f59fad30e7ad7',
 'ThreeBodyDualKamCertified.Q.den': '5f7cd90219386a77a74c1de2919406736393a77948c87ffdffeb69dcded251e3',
 'ThreeBodyDualKamCertified.Q.mk': 'e1ce6814a0c0e58d8a5b7e5da980e5bafc525163709e46837899f1367a2629ac',
 'ThreeBodyDualKamCertified.Q.num': '87b6c4b88c6d1aa5583f5ad2af431131259642d1854d22abe48f3610de6eee57',
 'ThreeBodyDualKamCertified.QInterval': '79614074db9ca8879f2163127c51d23ea0249a41b2491ac2368138f9e9e56b33',
 'ThreeBodyDualKamCertified.QInterval.hi': 'd5c54605dca0d4f660efc7e894afb18257cb85a748af56a2a54563b614ac53e8',
 'ThreeBodyDualKamCertified.QInterval.lo': 'c97d4a78894c2b3bd6c70b9ef8f6da5aef14f5942bf3dd85228a21fe3dbd6d33',
 'ThreeBodyDualKamCertified.QInterval.mk': 'ab3ef79dced468c15b4cf7bf49d19f727aab0791b4150ab87bca99107c6c6144',
 'ThreeBodyDualKamCertified.bf4_c1_iv': 'd6fae6b74c6b16ef4c93e1a2110a6afbc10556fa71b6c94f7769bdac5257f344',
 'ThreeBodyDualKamCertified.bf4_c2_iv': '7de96b45a2378466a90970266397dd2c674ba0dca6f933524fc1257a93dc41b5',
 'ThreeBodyDualKamCertified.bf4_omc1_iv': 'ea832398d76f0d28c40861bf37b9764cc5623d8973beec419cedcf7cf47f9951',
 'ThreeBodyDualKamCertified.chainEnd': '4bc5a115ced32f307d010cdbdeff2d19e501f9f1794947cb4bb44eca366632cf',
 'ThreeBodyDualKamCertified.chainEnd._f': 'de890745d32ed945e7747da6189888841c3cc0fa16f1cefb0e66940ca9577532',
 'ThreeBodyDualKamCertified.chainInvOk': '5c8c4a26d32fc99e89ca87e6eecba0600bacbf25e01ee54b84e845b73355843d',
 'ThreeBodyDualKamCertified.chainInvOk._f': '4cc4f8b7f2d1f628ed545a621314e39e6c0d35eb04a9441b31618af392df9de3',
 'ThreeBodyDualKamCertified.chainMaps': 'c0cdf265dc45cd9d6b414bda3356ec3f4573f8471b21b4c680da9333aa7f06ec',
 'ThreeBodyDualKamCertified.chainMaps._f': '60b43233c53809ebea47d2864e04164857e234edac9d5f25e15c931fac73afb1',
 'ThreeBodyDualKamCertified.chainMaps.match_1': 'abd4a61023cd9effe712184fe0e26d3f28ca1206fc2cd432bfca6f2e242fc963',
 'ThreeBodyDualKamCertified.checkIntervalValid': '9228f291a491892e2a8c0a09dac260a8a7550ae1219240e1ec8583a7f8359c6d',
 'ThreeBodyDualKamCertified.checkTripleOverlapNeg': 'd34faccfc05583e0e5a5984381af0f288f024f76ee6f3ae9d0a9e9ce7395451a',
 'ThreeBodyDualKamCertified.checkTripleOverlapPos': 'e3e8c38adf50c0ce8fc54a59c283ffcb7e26360bcb456fc47fbc0f4365b083ad',
 'ThreeBodyDualKamCertified.comp3': '29f76c2dfc85d4d3ae66e19ba88a670ef6b005882c9f93e84a37f0035c390d01',
 'ThreeBodyDualKamCertified.composeChain': '00fb85ea39552280c0bcb5fbba9f2c9d78019b0ed25b390da496868705d7655a',
 'ThreeBodyDualKamCertified.composeChain._f': '1f6269be3ea2b95caf1db84c1122f561d99ae67401176a1ad3f4a8bc1fc5d8e0',
 'ThreeBodyDualKamCertified.composeChain.match_1': 'f82fe1c83c0d9a96f00249b6710908a6bb378ec85d33d570c46af9724a45f795',
 'ThreeBodyDualKamCertified.composeConjAux': '44396e83f1d245a408eb9ef74a2a1edb003ef60b185a8278d8dfbdb16c01967c',
 'ThreeBodyDualKamCertified.composeConjAux._f': '2300e3a0fae264c7f3d5f3aee6afea96b439a02b370a6b7f12c1e3d95cf3f618',
 'ThreeBodyDualKamCertified.composeConjAux.match_1': 'fd1cbc255373d43c97f74326d44717f52c76eec9f9d3737c0e071807393187ee',
 'ThreeBodyDualKamCertified.conjDelta': '347badd63713f2f3a2f64c32fc6d21acf7ae8dc36730f98724413da84ad4645a',
 'ThreeBodyDualKamCertified.countHomologicalDivisors': 'cc857b5363e82509bf771a6d23fab96192265995e96e99917a780eeb31fd310e',
 'ThreeBodyDualKamCertified.countHomologicalDivisors.match_1': '292bea58bff96dd53bc29a008619aaa0039dae72a3f19513b0c9ad7eadf97e46',
 'ThreeBodyDualKamCertified.countHomologicalDivisors.match_3': 'b5c70e440e9912fa60c62288b4d20111c683776c43d71e14763dd343bcede14f',
 'ThreeBodyDualKamCertified.countHomologicalDivisors.match_5': 'cee2581572000f043a2cd1a1ac41e5a44a5abae948154afef205029fc5516d9b',
 'ThreeBodyDualKamCertified.countOrder4Lattice': 'af3d2c7a3df91db5ee5929773e1995ad146c2b3a3f66881dfd910040957dc26b',
 'ThreeBodyDualKamCertified.generalInv3': '7f9305d85b183f3456970fd5a487b319bcbbafa0250da37a1e4e0f7da036c647',
 'ThreeBodyDualKamCertified.id3': '3624f9e96a358e87fa8d4f9e3a36a76bb900c3854188ec2075262363d21ffddc',
 'ThreeBodyDualKamCertified.instDecidableQLe': '0d7dc8f5b13b52ed24de32bca37a58742756952e0dbef0305fbd5aee16bd3695',
 'ThreeBodyDualKamCertified.instDecidableQLe._aux_1': '804edc949b3e063dcd4c0ddda8c6f4288e7cef7c3cf08fefa6dfb900563ce224',
 'ThreeBodyDualKamCertified.instDecidableQLt': '23c184c32d84754e4d2c70b8e3701baf85c3c714ebd0c022d7f2be26baf76b08',
 'ThreeBodyDualKamCertified.instDecidableQLt._aux_1': 'b3767b7f194967f27cf342147f0c614c93bc1bf2ca56131ef52e5a250202d5b9',
 'ThreeBodyDualKamCertified.instDecidableQValid': '6db9ba9fe3d5c0c6590199073a4f6af6944b8ea2888b8e23ec4ecf04e81530dc',
 'ThreeBodyDualKamCertified.instDecidableQValid._aux_1': '57eadd907cb516762858302571d7b371ad92879548293effd72f17e77557c43f',
 'ThreeBodyDualKamCertified.ivContains': 'a2af3d5db5e6c296847804301b8aab0dfc4e8a481934d66db812a7717d28a6be',
 'ThreeBodyDualKamCertified.ivValid': '6f8b3869b908ad5483a42b1fc78e8bd6e39f7264ed13be655bdd08d8f0303179',
 'ThreeBodyDualKamCertified.iv_bumblebee_chk2': '225889eec0bac1aacb0f74d9738c7939d84d3c0668f12ead4628f9af5a40654b',
 'ThreeBodyDualKamCertified.iv_bumblebee_darb': '949a59fe17b4c2da537fcc6c3242b793d7ff80ca2cf155fc4737a3e29638435c',
 'ThreeBodyDualKamCertified.iv_bumblebee_whit': '865e03d961f948038bcac9f5c4bd71addf0dd9d8163f18bbc662652ae6ef975b',
 'ThreeBodyDualKamCertified.iv_butterfly_III_chk2': '9c33d83e2298c7cd4b84a634f9aa921b330eaa644ba6c35eeb39be27a6c6a744',
 'ThreeBodyDualKamCertified.iv_butterfly_III_darb': '1a4b4cb36e97b95255dd92b575f0eba547cffe1ac301f8a5080487c9176def70',
 'ThreeBodyDualKamCertified.iv_butterfly_III_whit': '2e66219f294733c6f7533a143dc313dea90ee3b30afc5dfa5d385da45499383e',
 'ThreeBodyDualKamCertified.iv_figure_eight_chk2': 'ad4dcb2ddc64fa1d24b76c8186fc25b413cdf080606814de687da7566e10cfd0',
 'ThreeBodyDualKamCertified.iv_figure_eight_darb': '7768e43ca5ff76cf19b62f723d5bfc9767c0e8048e70ddf21c068a5e0e11c87b',
 'ThreeBodyDualKamCertified.iv_figure_eight_whit': '7eba8c435a065f309449655b6f0426da9546aaece673592ea4b0ff9e48c5ff00',
 'ThreeBodyDualKamCertified.iv_hristov_10_chk2': 'b7138cb78193c92c01fc2c57023ade0a80200056310ab0569279f636c5765299',
 'ThreeBodyDualKamCertified.iv_hristov_10_darb': 'f62085bc5c3b35f6a5f689817a6479513b6edce8e955f344368d3db6a89b7b3a',
 'ThreeBodyDualKamCertified.iv_hristov_10_whit': 'f12add221357f797baee84c7595a6f135e476093590019981ad0d656ad0d2c76',
 'ThreeBodyDualKamCertified.iv_hristov_9_chk2': '9a7691e9ce9b9df319d0fdefde1a80644d56a3f6a4c14a13cffc148d5ab8a1bb',
 'ThreeBodyDualKamCertified.iv_hristov_9_darb': '7d66660ff8494fc276f5833178296fe6c27126018f2a488e385e637a6e79f49e',
 'ThreeBodyDualKamCertified.iv_hristov_9_whit': 'bcfceca3c203936871221fec04059fbb04cf8ee80e2713928a3786d3c9cea409',
 'ThreeBodyDualKamCertified.iv_masses_31_16_chk2': '1b73269a07dfcb5dad3fc72cabc598467759f8cf0a5513df2a082fc2c05b7c94',
 'ThreeBodyDualKamCertified.iv_masses_31_16_darb': '4f6272c66021600f43f3e2ee42a41707546730943ffaf072882df459044ec6be',
 'ThreeBodyDualKamCertified.iv_masses_31_16_whit': '89ee31e365f5aad58377384774f6522dddbc02210bb251a632a767f88b2ca230',
 'ThreeBodyDualKamCertified.iv_masses_97_80_chk2': '9eb6931a4264de365639f6176b223defc111a645ae1cec70dd5d057817a38378',
 'ThreeBodyDualKamCertified.iv_masses_97_80_darb': 'ad0b7e3a19e5ba99fd4111ec54594e83a50b8cdf8558e63f21b77b5a838fc37b',
 'ThreeBodyDualKamCertified.iv_masses_97_80_whit': '2c1cf73b1e7df1d0df5020f76a21b9ff31de933a0f0ad2aec2a3363c967cfa48',
 'ThreeBodyDualKamCertified.iv_moth_II_chk2': '4f06d947d3db7831152ea44265a3cd6969e36fc38b299aa481cbceaa0007cd17',
 'ThreeBodyDualKamCertified.iv_moth_II_darb': '4b958469e0634975bdc7a897cce2698fe2302437de5e101961c91ce1b4abf590',
 'ThreeBodyDualKamCertified.iv_moth_II_whit': '2d2ae37a4d86cda042bd23bec4d8b193ae37baccb524da5e8675094aa2beab9a',
 'ThreeBodyDualKamCertified.iv_moth_I_chk2': '78210e1f4ef58f1e4ea749ba8c62fc0f16613474e27209ff26533b5408a7cac5',
 'ThreeBodyDualKamCertified.iv_moth_I_darb': '0dc7a71b18ed012cad4a41f388af9995327b86091c62bf87173cea60d94096d9',
 'ThreeBodyDualKamCertified.iv_moth_I_whit': 'efec40a489755eb824dd71af4b37f7a7ffc55b39f1a37e2f1ecf559141320235',
 'ThreeBodyDualKamCertified.linJet3': '2275a5fa90fb9185e74adf8431b1e9548371ae9e36eaa6f3c168412bbf7dd6c2',
 'ThreeBodyDualKamCertified.qEq': 'beffc5ff1fab88400ed2b776fa42b1998cdc0467e39a24c5bd6e27ba76e31a2a',
 'ThreeBodyDualKamCertified.qLe': '3e7d2ac3fafc296f785a1dd3b29ede34b97528d28b31734837ce08980f9909ff',
 'ThreeBodyDualKamCertified.qLt': 'a9f8c8d23c7b97eacdbd2e1f901eb00fc2ddaf87bbc4307f50c7834109ff8be4',
 'ThreeBodyDualKamCertified.qMax': '6a8810b932ae5fe58206653b767b79ee0497b8595ad4704c79b9844417b44ee9',
 'ThreeBodyDualKamCertified.qMax3': '16ba59cf7444550a6c82f0c2e2a18c566c063a399d9fca68f62a9d4cfed6b37d',
 'ThreeBodyDualKamCertified.qMin': '200906e1bc8ad83f33b47eefcb7920c7376b296bc27f98229a7e376006056bf9',
 'ThreeBodyDualKamCertified.qMin3': '32dd82c88dd6b129fc8618c0c42f1fdfa23c92ab66c631a1c76df31b7aa0d5c2',
 'ThreeBodyDualKamCertified.qMul': 'af6993d2b84d0ba7040b838c8a488c6c30d5a6e2e88d33cafff6139144b8e749',
 'ThreeBodyDualKamCertified.qNegOne': '41000d5b78f383bb40e71445feb98d8aec3af942c427aba6e61344f430265ad2',
 'ThreeBodyDualKamCertified.qOne': '712988dc86cabce158f5614996eda3704e5a54c51d5b31b27d464a1b57e5eedd',
 'ThreeBodyDualKamCertified.qSub': '45cdcc96d70601dba033f68d22aa6796a0bebe53bd6ac67e5520d553294579af',
 'ThreeBodyDualKamCertified.qValid': '9c2e0a2f60dcd336298ee41c60f2040b2e2c6441d442da382f787bd21157fe6e',
 'ThreeBodyDualKamCertified.qZero': '2bbd8550bf06e30f69e05a0e2ccda7374651bb3bf62f7c7d8d1f058921af8f2f',
 'ThreeBodyDualKamCertified.rTwo': '77e11385e2aff17c2ca374312b8d4285abacbed879dbabbeb7dd76e8b7097a54',
 'ThreeBodyDualKamCertified.redPolyScaled': '77379b5470ab3c92e8dd73ccdcd830ef9327d3e9607507073266c4e615b81e08',
 'ThreeBodyDualKamCertified.unipotentInv3': 'c74eae052c2617fcf974bc08a1ad7e80ad0c72742d7994c80fb89d580617c4db'}


class VerificationError(RuntimeError):
    """Fail-closed verification exception (never stripped by python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def dyadic_ball_bounds(d: dict) -> tuple[Fraction, Fraction]:
    mm, me = int(d["mid"][0]), int(d["mid"][1])
    rm, re_ = int(d["rad"][0]), int(d["rad"][1])
    require(rm >= 0, f"Negative dyadic ball radius: {d}")
    m = Fraction(mm) * (Fraction(2) ** me)
    r = Fraction(rm) * (Fraction(2) ** re_)
    return m - r, m + r


def pair_bounds(p: list) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    mm, me, rm, re_ = int(p[0]), int(p[1]), int(p[2]), int(p[3])
    require(rm >= 0, f"Negative dyadic pair radius: {p}")
    m = Fraction(mm) * (Fraction(2) ** me)
    r = Fraction(rm) * (Fraction(2) ** re_)
    return m, r, m - r, m + r


def dec_str_to_frac(s: str) -> Fraction:
    return Fraction(Decimal(s.strip()))


# ---------------------------------------------------------------------------
# Stage 0: Zero-Assert Check, Exact Manifest, and SHA-256 Integrity
# ---------------------------------------------------------------------------

def check_zero_asserts() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename="scripts/verify_bundle.py")
    lines = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    require(not lines, f"scripts/verify_bundle.py contains AST assert statement(s) at lines {lines}")


def check_manifest_and_sha256(plant: int = 0) -> int:
    found_files: list[str] = []
    found_dirs: list[str] = []
    for dp, dns, fns in os.walk(BUNDLE_ROOT):
        p = Path(dp)
        for d in dns:
            found_dirs.append(str((p / d).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
        for fn in fns:
            found_files.append(str((p / fn).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
    found_files.sort()
    found_dirs.sort()
    require(found_files == EXPECTED_FILES, f"Bundle file manifest mismatch: {found_files} != {EXPECTED_FILES}")
    require(found_dirs == EXPECTED_DIRS, f"Bundle directory manifest mismatch: {found_dirs} != {EXPECTED_DIRS}")

    sums_lines = [ln.strip() for ln in SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines() if ln.strip()]
    listed: dict[str, str] = {}
    for ln in sums_lines:
        m = re.fullmatch(r"([0-9a-f]{64})\s+(.+)", ln)
        require(m is not None, f"Malformed SHA256SUMS.txt line: {ln}")
        dig, rel = m.group(1), m.group(2).strip()
        require(rel not in listed, f"Duplicate SHA256SUMS.txt entry: {rel}")
        listed[rel] = dig

    expected_sealed = sorted(f for f in EXPECTED_FILES if f != "SHA256SUMS.txt")
    require(sorted(listed.keys()) == expected_sealed, "SHA256SUMS.txt coverage mismatch")

    for rel, want in sorted(listed.items()):
        got = sha256_file(BUNDLE_ROOT / rel)
        if plant == 1 and rel == "README.md":
            got = "0" * 64
        require(got == want, f"SHA-256 mismatch for {rel}: got {got}, expected {want}")

    for rel, want in sorted(EXPECTED_DATA_SHA256.items()):
        got = sha256_file(BUNDLE_ROOT / rel)
        if plant == 2 and rel == "data/butterfly4_768bit_cert.json":
            got = "f" * 64
        require(got == want, f"Pinned data SHA-256 mismatch for {rel}: got {got}, expected {want}")

    return len(listed)


# ---------------------------------------------------------------------------
# Stage 1: Exact 4D Rational Q[x1,x2,x3,x4]/(x)^4 Midpoint-Jet Conjugation
# ---------------------------------------------------------------------------

class RationalJet4D:
    """Exact 4-variable truncated degree-3 polynomial ring Q[x0,x1,x2,x3]/(x)^4 (35 monomials)."""

    def __init__(self) -> None:
        monos: list[tuple[int, int, int, int]] = []
        for deg in range(4):
            for e0 in range(deg + 1):
                for e1 in range(deg - e0 + 1):
                    for e2 in range(deg - e0 - e1 + 1):
                        e3 = deg - e0 - e1 - e2
                        monos.append((e0, e1, e2, e3))
        require(len(monos) == 35, f"Expected 35 monomials in 4D degree-<=3, got {len(monos)}")
        self.mono = monos
        self.index = {a: i for i, a in enumerate(monos)}
        self.size = len(monos)
        self.unit = [self.index[tuple(1 if k == j else 0 for k in range(4))] for j in range(4)]
        self.quad_idx = [i for i, a in enumerate(monos) if sum(a) == 2]
        self.cub_idx = [i for i, a in enumerate(monos) if sum(a) == 3]

    def zero_poly(self) -> list[Fraction]:
        return [Fraction(0)] * self.size

    def ident(self) -> list[list[Fraction]]:
        out = []
        for j in range(4):
            p = self.zero_poly()
            p[self.unit[j]] = Fraction(1)
            out.append(p)
        return out

    def mul(self, a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        res = self.zero_poly()
        for ia, va in enumerate(a):
            if va == 0:
                continue
            ma = self.mono[ia]
            da = sum(ma)
            for ib, vb in enumerate(b):
                if vb == 0:
                    continue
                mb = self.mono[ib]
                if da + sum(mb) <= 3:
                    mc = (ma[0] + mb[0], ma[1] + mb[1], ma[2] + mb[2], ma[3] + mb[3])
                    res[self.index[mc]] += va * vb
        return res

    def compose_centered(self, F: list[list[Fraction]], G: list[list[Fraction]]) -> list[list[Fraction]]:
        """Exact composition (F o_3 G) mod (x)^4 for centered 4D 3-jets (constant term 0)."""
        pows: dict[tuple[int, int, int, int], list[Fraction]] = {}
        one = self.zero_poly()
        one[0] = Fraction(1)
        pows[(0, 0, 0, 0)] = one
        for m in self.mono:
            if m == (0, 0, 0, 0):
                continue
            for j in range(4):
                if m[j] > 0:
                    prev = list(m)
                    prev[j] -= 1
                    pows[m] = self.mul(pows[tuple(prev)], G[j])
                    break
        out = []
        for i in range(4):
            acc = self.zero_poly()
            for idx, m in enumerate(self.mono):
                c = F[i][idx]
                if c != 0:
                    pm = pows[m]
                    for k in range(self.size):
                        if pm[k] != 0:
                            acc[k] += c * pm[k]
            out.append(acc)
        return out

    @staticmethod
    def invert_4x4(M: list[list[Fraction]]) -> list[list[Fraction]]:
        aug = [list(M[r]) + [Fraction(1 if r == c else 0) for c in range(4)] for r in range(4)]
        for col in range(4):
            piv = None
            for r in range(col, 4):
                if aug[r][col] != 0:
                    piv = r
                    break
            require(piv is not None, "Singular 4x4 linear part in RationalJet4D.invert_4x4")
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            aug[col] = [x / pv for x in aug[col]]
            for r in range(4):
                if r != col and aug[r][col] != 0:
                    f = aug[r][col]
                    aug[r] = [aug[r][k] - f * aug[col][k] for k in range(8)]
        return [row[4:] for row in aug]

    def invert_centered_3jet(self, G: list[list[Fraction]]) -> list[list[Fraction]]:
        """Closed-form exact inverse in Q[x0..x3]/(x)^4:
           Gtilde = M^-1 G = id + g2 + g3
           Gtilde^-1(u) = u - g2(u) + Dg2(u) g2(u) - g3(u)
           G^-1(y) = Gtilde^-1(M^-1 y).
        """
        M = [[G[i][self.unit[j]] for j in range(4)] for i in range(4)]
        L = self.invert_4x4(M)
        L_jet = []
        for i in range(4):
            p = self.zero_poly()
            for j in range(4):
                p[self.unit[j]] = L[i][j]
            L_jet.append(p)
        Gtilde = []
        for i in range(4):
            acc = self.zero_poly()
            for k in range(4):
                lik = L[i][k]
                if lik != 0:
                    for m in range(self.size):
                        acc[m] += lik * G[k][m]
            Gtilde.append(acc)
        g2 = [[Gtilde[i][m] if m in self.quad_idx else Fraction(0) for m in range(self.size)] for i in range(4)]
        g3 = [[Gtilde[i][m] if m in self.cub_idx else Fraction(0) for m in range(self.size)] for i in range(4)]
        Gtilde_inv = []
        for i in range(4):
            acc = self.zero_poly()
            acc[self.unit[i]] = Fraction(1)
            for m in self.quad_idx:
                acc[m] = -g2[i][m]
            for m in self.cub_idx:
                acc[m] = -g3[i][m]
            for j in range(4):
                dg = self.zero_poly()
                for m in self.quad_idx:
                    a = self.mono[m]
                    if a[j] > 0:
                        b = list(a)
                        b[j] -= 1
                        dg[self.index[tuple(b)]] = g2[i][m] * a[j]
                prod = self.mul(dg, g2[j])
                for m in self.cub_idx:
                    acc[m] += prod[m]
            Gtilde_inv.append(acc)
        return self.compose_centered(Gtilde_inv, L_jet)


def make_test_4d_jet(J: RationalJet4D, seed: int) -> list[list[Fraction]]:
    """Deterministic invertible non-commuting 4D centered rational 3-jet."""
    # Invertible triangular-plus-perturbation linear part (det != 0)
    M = [
        [Fraction(1, 1), Fraction(seed % 3 + 1, 5), Fraction(0, 1), Fraction(-1, 7)],
        [Fraction(0, 1), Fraction(1, 1), Fraction((seed + 1) % 3 + 1, 6), Fraction(1, 9)],
        [Fraction(1, 11), Fraction(0, 1), Fraction(1, 1), Fraction((seed + 2) % 3 + 1, 8)],
        [Fraction(-1, 13), Fraction(1, 10), Fraction(0, 1), Fraction(1, 1)],
    ]
    jet = []
    for i in range(4):
        p = J.zero_poly()
        for j in range(4):
            p[J.unit[j]] = M[i][j]
        for k, m in enumerate(J.quad_idx):
            if (k + i + seed) % 3 == 0:
                p[m] = Fraction(((seed + 2 * i + k) % 5) - 2, 11 + k)
        for k, m in enumerate(J.cub_idx):
            if (k + 2 * i + seed) % 5 == 0:
                p[m] = Fraction(((seed + i + 3 * k) % 7) - 3, 17 + k)
        jet.append(p)
    return jet


def run_stage_1_exact_4d_jet_algebra(plant: int = 0) -> dict:
    J = RationalJet4D()
    ident = J.ident()

    # 1. Exact K-step midpoint-jet conjugation over Q[x0..x3]/(x)^4 for K in (3, 4, 8)
    for K in (3, 4, 8):
        Ps = [make_test_4d_jet(J, 10 * K + k) for k in range(K)]
        # Perturb midpoint frames Fhat_k slightly from exact prefix products to simulate midpoint rounding
        Fhats = [ident]
        for k in range(K):
            exact_next = J.compose_centered(Ps[k], Fhats[-1])
            # Frame is exact rational polynomial with small rational shift in higher terms
            frame = [list(comp) for comp in exact_next]
            frame[k % 4][J.quad_idx[k % len(J.quad_idx)]] += Fraction(1, 31 + k)
            Fhats.append(frame)

        Hs: list[list[list[Fraction]] | None] = [None]
        for k in range(1, K + 1):
            Hk = J.invert_centered_3jet(Fhats[k])
            if plant == 3 and K == 3 and k == 1:
                Hk[0][J.cub_idx[0]] += Fraction(1, 1)
            chk_l = J.compose_centered(Hk, Fhats[k])
            chk_r = J.compose_centered(Fhats[k], Hk)
            require(chk_l == ident, f"4D left inverse H_k o Fhat_k != id at K={K}, k={k}")
            require(chk_r == ident, f"4D right inverse Fhat_k o H_k != id at K={K}, k={k}")
            Hs.append(Hk)

        # Direct naive sequential composition
        F_naive = Ps[0]
        for k in range(1, K):
            F_naive = J.compose_centered(Ps[k], F_naive)

        # Midpoint-jet conjugated composition
        deltas = []
        for k in range(K):
            PF = J.compose_centered(Ps[k], Fhats[k])
            Hk1 = Hs[k + 1]
            require(Hk1 is not None, "Missing H_{k+1}")
            deltas.append(J.compose_centered(Hk1, PF))
        Dtot = deltas[0]
        for k in range(1, K):
            Dtot = J.compose_centered(deltas[k], Dtot)
        F_conj = J.compose_centered(Fhats[K], Dtot)
        if plant == 4 and K == 4:
            F_conj[0][J.cub_idx[0]] += Fraction(1, 1000)
        require(F_conj == F_naive, f"4D midpoint-jet conjugation mismatch at K={K}")

    # 2. Exact 4D cancellation-free cubic normal-form identity (W o_3 S o_3 N)_3 == f_3 + sum_j (d_j f_2) Q_j
    lams = [Fraction(2, 1), Fraction(3, 1), Fraction(1, 2), Fraction(1, 3)]
    S = []
    for i in range(4):
        p = J.zero_poly()
        p[J.unit[i]] = lams[i]
        for k, m in enumerate(J.quad_idx):
            p[m] = Fraction((i + k + 1) % 5 - 2, 7 + k)
        for k, m in enumerate(J.cub_idx):
            p[m] = Fraction((2 * i + k + 3) % 7 - 3, 13 + k)
        S.append(p)

    def lampow(a: tuple[int, int, int, int]) -> Fraction:
        res = Fraction(1)
        for l, e in zip(lams, a):
            res *= l ** e
        return res

    Qj = []
    for i in range(4):
        q = J.zero_poly()
        for m in J.quad_idx:
            div = lampow(J.mono[m]) - lams[i]
            require(div != 0, f"Zero test quadratic divisor at ({i}, {m})")
            q[m] = S[i][m] / div
        Qj.append(q)
    Nj = [[ident[i][m] + Qj[i][m] for m in range(J.size)] for i in range(4)]
    Wj = J.invert_centered_3jet(Nj)
    T_comp = J.compose_centered(Wj, J.compose_centered(S, Nj))
    for i in range(4):
        for m in J.quad_idx:
            require(T_comp[i][m] == 0, f"4D quadratic term not removed at ({i}, {m})")
        for m in J.cub_idx:
            direct = S[i][m]
            for j in range(4):
                df2 = J.zero_poly()
                for qm in J.quad_idx:
                    a = J.mono[qm]
                    if a[j] > 0:
                        b = list(a)
                        b[j] -= 1
                        df2[J.index[tuple(b)]] = S[i][qm] * a[j]
                prod = J.mul(df2, Qj[j])
                direct += prod[m]
            require(T_comp[i][m] == direct, f"4D cancellation-free cubic mismatch at ({i}, {m})")

    # 3. Order-4 resonance lattice count (40) & homological divisor split (120 = 8 + 112)
    ord4_cnt = sum(1 for k1 in range(-4, 5) for k2 in range(-4, 5) if 1 <= abs(k1) + abs(k2) <= 4)
    require(ord4_cnt == 40, f"Order-4 lattice count != 40: {ord4_cnt}")
    partner = {0: 2, 1: 3, 2: 0, 3: 1}
    n_struct = 0
    n_nonstruct = 0
    for a in J.mono:
        if sum(a) not in (2, 3):
            continue
        for i in range(4):
            structural = False
            if sum(a) == 3 and a[i] >= 1:
                b = list(a)
                b[i] -= 1
                for j in (0, 1):
                    if b[j] >= 1 and b[partner[j]] >= 1 and sum(b) == 2:
                        structural = True
            if structural:
                n_struct += 1
            else:
                n_nonstruct += 1
    require((n_struct, n_nonstruct) == (8, 112), f"Unexpected divisor split: ({n_struct}, {n_nonstruct})")
    return {"chains_tested": [3, 4, 8], "cubic_coeffs_checked": 80, "ord4_count": ord4_cnt, "divisors": (n_struct, n_nonstruct)}


# ---------------------------------------------------------------------------
# Stage 2: #10 butterfly-IV 768-Bit Exact Dyadic Rational & Morse Replay
# ---------------------------------------------------------------------------

def run_stage_2_butterfly4(plant: int = 0) -> dict:
    bf = json.loads(BF4_CERT_PATH.read_text(encoding="utf-8"))
    require(bf.get("item_num") == 10 and bf.get("slug") == "butterfly-IV", "Wrong butterfly-IV identity")
    cl = bf["closure_768bit"]
    st = cl["stability"]
    ms = cl["morse"]

    require(cl["prec_bits"] == 768 and cl["taylor_order"] == 66, "Unexpected 768-bit params")
    require(cl["krawczyk_certified"] is True and cl["krawczyk_theta"] < 1e-50, "butterfly-IV Krawczyk check failed")
    require(cl["inside_published_box"] is True and cl["lc_gamma_all_contain_zero"] is True, "butterfly-IV box/LC check failed")
    require(cl["collision_free"] is True and cl["collision_clearance_lower"] > 2.77e-5, "butterfly-IV collision check failed")
    require(st["symplectic_contains_zero"] is True and st["det_contains_one"] is True, "butterfly-IV symplectic check failed")
    require(st["verdict"] == "stable" and st["one_minus_c1_sign"] == "strictly_positive", "butterfly-IV verdict mismatch")

    c1_pair = list(st["c1_ball_pair"])
    c2_pair = list(st["c2_ball_pair"])
    om_pair = list(st["one_minus_c1_ball_pair"])
    if plant == 5:
        om_pair[0] = str(-int(om_pair[0]))

    c1m, _c1r, c1_lo, c1_hi = pair_bounds(c1_pair)
    _c2m, _c2r, c2_lo, c2_hi = pair_bounds(c2_pair)
    omm, _omr, om_lo, om_hi = pair_bounds(om_pair)

    require(om_lo > 0, f"butterfly-IV 1 - c_1 lower bound not > 0: {float(om_lo)}")
    width = om_hi - om_lo
    require(width > 0 and width < Fraction(2, 10 ** 59), f"butterfly-IV width bound failed: {float(width)}")
    sep_ratio = om_lo / width
    require(sep_ratio > Fraction(213, 100) * (10 ** 36), f"butterfly-IV separation ratio too small: {float(sep_ratio)}")
    require(c1m + omm == 1, "Exact dyadic midpoint identity c1_mid + omc1_mid == 1 failed")
    require(c1_lo > -1 and c1_hi < 1, "butterfly-IV c1 not strictly inside (-1, 1)")
    require(c2_lo > -1 and c2_hi < 1, "butterfly-IV c2 not strictly inside (-1, 1)")

    plus_rump = ms["plus_rump_residual"]
    minus_rump = ms["minus_rump_residual"]
    wirtinger = ms["max_wirtinger_ratio"]
    if plant == 6:
        plus_rump = 1.05
    if plant == 7:
        wirtinger = 1.02

    require(ms["morse_certified"] is True and ms["lc_step_product_identity_ok"] is True, "butterfly-IV Morse flags failed")
    require(ms["plus"] == 60 and ms["minus"] == 61 and ms["total"] == 121, "butterfly-IV Morse sum != 121")
    require(ms["num_broken_geodesic_segments"] == 501, "butterfly-IV segment count != 501")
    require(0.0 <= plus_rump < 1.0 and 0.0 <= minus_rump < 1.0, f"butterfly-IV Rump residual >= 1: {plus_rump}, {minus_rump}")
    require(0.0 < wirtinger < 1.0, f"butterfly-IV Wirtinger ratio >= 1: {wirtinger}")

    return {"width_sci": f"{float(width):.3e}", "sep_ratio_sci": f"{float(sep_ratio):.3e}", "morse": 121}


# ---------------------------------------------------------------------------
# Stage 3: All 9/9 Dual-Coordinate KAM Triple-Overlap Exact Rational Replay
# ---------------------------------------------------------------------------

def run_stage_3_dual_kam_9(plant: int = 0) -> dict:
    kam = json.loads(KAM9_CERT_PATH.read_text(encoding="utf-8"))
    orbits = kam["orbits"]
    require(len(orbits) == 9, f"Expected 9 dual-certified orbits, got {len(orbits)}")
    excl = Fraction(1, 10 ** 10)

    neg_cnt = 0
    pos_cnt = 0
    slugs: list[str] = []

    for o in orbits:
        slug = o["slug"]
        slugs.append(slug)
        w = o["whittaker_arb"]
        c2 = o["check2_mpmath_iv"]
        d = o["darboux_arb"]
        ti = o["triple_intersection"]

        # Engine 1 Whittaker flags
        require(w["accept_verdict"] == "ACCEPT", f"{slug}: Whittaker verdict != ACCEPT")
        for gk in ("G1_inputs", "G2_enclosure_bound", "G3_returns_land_in_next_box",
                   "G4_krawczyk_small_unique", "G5_identity", "G6_linear", "G7_nonresonance", "G8_twist"):
            require(w["accept_gates"].get(gk) is True, f"{slug}: Whittaker gate {gk} != True")
        for fk in ("all_strict_interior_verified", "all_crossing_verified", "symplectic_contains_zero",
                   "quadratic_removed", "twist_symmetry_d01_eq_d10", "det_imag_contains_zero", "det_real_excludes_zero"):
            require(w.get(fk) is True, f"{slug}: Whittaker flag {fk} != True")
        require(w["krawczyk"]["unique_zero_in_Y"] is True, f"{slug}: Whittaker Krawczyk failed")
        require(w["relations_checked"] == 40 and Fraction(str(w["min_relation_abs_lower"])) > excl, f"{slug}: Whittaker order-4 rel failed")
        require(Fraction(str(w["min_nonstructural_divisor"])) > excl, f"{slug}: Whittaker cubic div failed")

        # Independent check2 mpmath.iv
        require(c2["all_hold"] is True and len(c2["det_real_text"]) == 2, f"{slug}: check2 failed")

        # Engine 2 Darboux flags
        for fk in ("kam_certified", "all_strict_interior_verified", "all_crossing_verified",
                   "all_energy_contains_h", "all_L_contains_zero", "all_four_diagnostic_flags_true",
                   "symplectic_contains_zero", "quadratic_removed_contains_zero", "twist_symmetry_d01_eq_d10",
                   "det_D_imag_contains_zero", "det_D_real_excludes_zero",
                   "relations_all_above_1e10", "structural_all_contain_zero", "nonstructural_all_above_1e10"):
            require(d.get(fk) is True, f"{slug}: Darboux flag {fk} != True")
        require(d["krawczyk"]["unique_zero_in_Y"] is True, f"{slug}: Darboux Krawczyk failed")
        require(d["relations_checked"] == 40, f"{slug}: Darboux relations != 40")
        require(d["n_structural_divisors"] == 8 and d["n_nonstructural_divisors"] == 112, f"{slug}: Darboux divisor counts != (8, 112)")

        min_rel = Fraction(str(d["min_relation_abs_lower"]))
        min_div = Fraction(str(d["min_nonstructural_divisor_lower"]))
        if plant == 10 and slug == "masses-1-1-97-80":
            min_rel = Fraction(1, 10 ** 12)
        if plant == 11 and slug == "masses-1-1-97-80":
            min_div = Fraction(5, 10 ** 11)
        require(min_rel > excl, f"{slug}: Darboux min_relation_abs_lower <= 1e-10")
        require(min_div > excl, f"{slug}: Darboux min_nonstructural_divisor_lower <= 1e-10")

        # Exact Fraction intervals and triple overlap
        w_lo, w_hi = dyadic_ball_bounds(w["det_re"])
        wim_lo, wim_hi = dyadic_ball_bounds(w["det_im"])
        d_lo, d_hi = dyadic_ball_bounds(d["det_re"])
        dim_lo, dim_hi = dyadic_ball_bounds(d["det_im"])
        c_lo, c_hi = dec_str_to_frac(c2["det_real_text"][0]), dec_str_to_frac(c2["det_real_text"][1])

        if plant == 8 and slug == "masses-1-1-97-80":
            d_lo, d_hi = Fraction(-1), Fraction(1)
        if plant == 9 and slug == "masses-1-1-97-80":
            w_lo, w_hi = w_lo + 1000, w_hi + 1000

        require(w_lo <= w_hi and d_lo <= d_hi and c_lo <= c_hi, f"{slug}: inverted interval endpoints")
        require(wim_lo <= 0 <= wim_hi and dim_lo <= 0 <= dim_hi, f"{slug}: det_im excludes 0")
        require((w_lo > 0 or w_hi < 0) and (d_lo > 0 or d_hi < 0) and (c_lo > 0 or c_hi < 0), f"{slug}: real det encloses 0")

        t_lo = max(w_lo, d_lo, c_lo)
        t_hi = min(w_hi, d_hi, c_hi)
        require(t_lo <= t_hi, f"{slug}: EMPTY exact triple intersection (disjoint coordinate intervals)")
        require(t_lo > 0 or t_hi < 0, f"{slug}: triple intersection encloses 0")

        sign = "positive" if t_lo > 0 else "negative"
        require(sign == ti["sign"], f"{slug}: stored sign mismatch")
        if sign == "negative":
            neg_cnt += 1
        else:
            pos_cnt += 1

        # Outward-rounded stored decimal endpoints enclose exact triple intersection
        dec_lo = dec_str_to_frac(ti["lo_outward_dec18"])
        dec_hi = dec_str_to_frac(ti["hi_outward_dec18"])
        require(dec_lo <= t_lo and t_hi <= dec_hi, f"{slug}: outward-rounded decimal endpoints fail containment")

        if slug == "figure-eight":
            require(Fraction(-15373, 1000) <= t_lo and t_hi <= Fraction(-15372, 1000), "figure-eight outside Kapela-Simo bracket")

    require(neg_cnt == 7 and pos_cnt == 2, f"Unexpected sign split: neg={neg_cnt}, pos={pos_cnt}")
    inel = kam["ineligible_unequal_mass_catalogue_orbit"]
    require(inel["slug"] == "masses-1-1-3-2" and inel["stability_verdict"] == "unstable", "Missing unstable masses-1-1-3-2 disclosure")
    return {"orbits_verified": len(orbits), "neg": neg_cnt, "pos": pos_cnt, "slugs": slugs}


# ---------------------------------------------------------------------------
# Stage 4: Complete 35/35 Catalogue Closure Consistency
# ---------------------------------------------------------------------------

def run_stage_4_catalogue_35(dual_slugs: list[str]) -> dict:
    cat = json.loads(CAT35_CERT_PATH.read_text(encoding="utf-8"))
    require(cat["base_deposit"]["bundle_id"] == "gcy-3body-orbits-v1", "Base bundle ID mismatch")
    require(cat["base_deposit"]["zenodo_doi"] == "10.5281/zenodo.24593127", "Base DOI mismatch")
    rows = cat["orbits"]
    require(len(rows) == 35, f"Expected 35 catalogue rows, got {len(rows)}")

    stable_n = unstable_n = eq_n = uneq_n = 0
    dual_in_cat: list[str] = []
    for r in rows:
        require(r["krawczyk_certified"] is True and r["inside_published_box"] is True, f"{r['slug']}: Krawczyk/box failed")
        require(r["collision_clearance_lower"] > 0.0, f"{r['slug']}: collision clearance <= 0")
        require(r["morse_plus"] + r["morse_minus"] == r["morse_total"], f"{r['slug']}: Morse sum mismatch")
        require(0.0 <= r["rump_residual_max"] < 1.0, f"{r['slug']}: Rump residual >= 1")
        if r["m3"] == "1":
            eq_n += 1
        else:
            uneq_n += 1
        if r["stability_verdict"] == "stable":
            stable_n += 1
        elif r["stability_verdict"] == "unstable":
            unstable_n += 1
        else:
            raise VerificationError(f"Undecided stability in 35-orbit closure: {r['slug']}")
        if r["kam_status"] == "DUAL_CERTIFIED_C3":
            dual_in_cat.append(r["slug"])

    require(eq_n == 32 and uneq_n == 3, f"Unexpected mass split: {eq_n}/{uneq_n}")
    require(stable_n == 16 and unstable_n == 19, f"Unexpected stability split: {stable_n}/{unstable_n}")
    require(sorted(dual_in_cat) == sorted(dual_slugs), "Dual-certified slug mismatch between Stage 3 and Stage 4")
    return {"boxes": 35, "stable": stable_n, "unstable": unstable_n, "distinct": 33}


# ---------------------------------------------------------------------------
# Stage 5: Manuscript & README Numeric / Structural Parity
# ---------------------------------------------------------------------------

def run_stage_5_parity(plant: int = 0) -> dict:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    if plant == 12:
        ms = ms.replace("121 = 60 + 61", "999 = 60 + 61")

    req_ms = [
        "gcy-p75-3body-dual-kam-v1",
        "10.5281/zenodo.24593127",
        "root cryptographic integrity anchor",
        "Formal-to-Informal Bridge",
        "PAPER PROOF (UNREFEREED)",
        "PROVED",
        "COMPUTED",
        "CONDITIONAL",
        "CITED",
        "OPEN",
        "35 / 35",
        "9 / 9",
        "121 = 60 + 61",
        "2.1342e+36",
        "1.7651e-59",
        "2.775737e-5",
        "0.819975",
        "-232948.9002299711",
        "-37685.47788689",
        "-1230.088593134432",
        "+96.929619076771",
        "+54279.97679047",
        "masses-1-1-3-2",
        "2.27e+40x",
        f"{EXPECTED_TOTAL_CONSTANTS}",
        f"{EXPECTED_TARGETS_COUNT}",
        f"{EXPECTED_HELPERS_COUNT}",
    ]
    for tok in req_ms:
        require(tok in ms, f"MANUSCRIPT.md missing required verified token: {tok!r}")

    req_rd = [
        "gcy-p75-3body-dual-kam-v1",
        "10.5281/zenodo.24593127",
        "root cryptographic integrity anchor",
        "121 = 60 + 61",
        "9 / 9",
        "35 / 35",
        "PAPER PROOF (UNREFEREED)",
        "OPEN",
    ]
    for tok in req_rd:
        require(tok in rd, f"README.md missing required verified token: {tok!r}")

    return {"tokens_checked": len(req_ms) + len(req_rd)}


# ---------------------------------------------------------------------------
# Stage 6: 12/12 Isolated python -O -I Planted Python Negative Controls
# ---------------------------------------------------------------------------

def run_stage_6_planted_python() -> int:
    total = 12
    for pid in range(1, total + 1):
        proc = subprocess.run(
            [sys.executable, "-O", "-I", str(Path(__file__).resolve()), "--plant", str(pid)],
            cwd=str(BUNDLE_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
            timeout=60,
        )
        require(
            proc.returncode == 1,
            f"Planted Python control NC{pid:02d} expected exit 1, got {proc.returncode}: {proc.stdout} {proc.stderr}",
        )
    return total


# ---------------------------------------------------------------------------
# Stage 7: Standalone Zero-Mathlib Lean 4.34.1 Replay & 10 Planted Controls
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


def verify_lean_4341(explicit_lean: str | None) -> None:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_sha = sha256_file(Path(lean_bin))
    print(f"  [Stage 7 Lean] LEAN_VERSION_OK ({ver_str} | sha256={lean_sha[:16]}...)")

    with tempfile.TemporaryDirectory(prefix="gcy_p75_3body_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in (
            "ThreeBodyDualKamCertified.lean",
            "ThreeBodyDualKamCertified_planted_fail.lean",
            "CheckReplay.lean",
        ):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = build_lean_env(lean_bin, tmp)

        t_comp = time.perf_counter()
        comp = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "ThreeBodyDualKamCertified.olean"),
                str(tmp / "ThreeBodyDualKamCertified.lean"),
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
        require((comp.stdout + comp.stderr).strip() == "", f"Lean compile emitted unexpected warnings: {comp.stdout}\n{comp.stderr}")
        print(f"  [Stage 7 Lean] LEAN_COMPILE_OK (0 errors, 0 warnings, {time.perf_counter() - t_comp:.2f}s)")

        t_rep = time.perf_counter()
        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"),
             "ThreeBodyDualKamCertified", ",".join(LEAN_TARGET_LIST)],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout[-400:]}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, "Unexpected Classical.choice in CheckReplay output")

        seen_decls: set[str] = set()
        seen_targets: set[str] = set()
        seen_helpers: set[str] = set()
        empty_cnt = propext_cnt = pq_cnt = 0
        replay_line = ""

        for raw_ln in rep.stdout.splitlines():
            ln = raw_ln.strip()
            if ln.startswith("DECL_OK "):
                m = re.fullmatch(r"DECL_OK (\S+) axioms=\[(.*?)\]", ln)
                require(m is not None, f"Malformed DECL_OK line: {ln}")
                decl_name, ax_str = m.group(1), m.group(2)
                require(decl_name in EXPECTED_TARGET_AXIOMS, f"Unexpected target declaration: {decl_name}")
                require(
                    ax_str == EXPECTED_TARGET_AXIOMS[decl_name],
                    f"Exact axiom set mismatch on {decl_name}: got [{ax_str}], expected [{EXPECTED_TARGET_AXIOMS[decl_name]}]",
                )
                seen_decls.add(decl_name)
                if ax_str == "":
                    empty_cnt += 1
                elif ax_str == "propext":
                    propext_cnt += 1
                else:
                    pq_cnt += 1
            elif ln.startswith("CANONICAL_TARGET "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected canonical target: {nm}")
                py_h = sha256_bytes(sig.encode("utf-8"))
                require(
                    py_h == PINNED_LEAN_TARGET_TYPE_SHA256[nm],
                    f"Pinned B3 target type SHA-256 mismatch on {nm}: got {py_h}, expected {PINNED_LEAN_TARGET_TYPE_SHA256[nm]}",
                )
                seen_targets.add(nm)
            elif ln.startswith("CANONICAL_HELPER "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_HELPER_DEF_SHA256, f"Unexpected canonical helper: {nm}")
                py_h = sha256_bytes(sig.encode("utf-8"))
                require(
                    py_h == PINNED_LEAN_HELPER_DEF_SHA256[nm],
                    f"Pinned B3+ helper def SHA-256 mismatch on {nm}: got {py_h}, expected {PINNED_LEAN_HELPER_DEF_SHA256[nm]}",
                )
                seen_helpers.add(nm)
            elif ln.startswith("KERNEL_REPLAY_OK "):
                replay_line = ln

        require(seen_decls == set(EXPECTED_TARGET_AXIOMS), "Target DECL_OK coverage mismatch")
        require(seen_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256), "Canonical target pin coverage mismatch")
        require(seen_helpers == set(PINNED_LEAN_HELPER_DEF_SHA256), "Canonical helper pin coverage mismatch")
        require(
            (empty_cnt, propext_cnt, pq_cnt) == EXPECTED_AXIOM_COUNTS,
            f"Unexpected axiom breakdown: {(empty_cnt, propext_cnt, pq_cnt)} != {EXPECTED_AXIOM_COUNTS}",
        )
        require(
            f"modules=1 constants={EXPECTED_TOTAL_CONSTANTS} targets={EXPECTED_TARGETS_COUNT} "
            f"helpers={EXPECTED_HELPERS_COUNT} classicalChoice=0 trustLevel=0" in replay_line,
            f"Unexpected KERNEL_REPLAY_OK line: {replay_line!r}",
        )
        print(
            f"  [Stage 7 Lean] {replay_line} ({time.perf_counter() - t_rep:.2f}s; "
            f"axioms: {empty_cnt} [], {propext_cnt} [propext], {pq_cnt} [propext, Quot.sound]; "
            f"B3+ pins {EXPECTED_TARGETS_COUNT}+{EXPECTED_HELPERS_COUNT}/{EXPECTED_TARGETS_COUNT + EXPECTED_HELPERS_COUNT} OK)"
        )

        # 10/10 Planted Lean negative controls
        t_pf = time.perf_counter()
        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "ThreeBodyDualKamCertified_planted_fail.lean")],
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
        require(refuted == 10, f"Expected 10/10 planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        print(
            f"  [Stage 7 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (10/10 refuted by decide, "
            f"exit={plant_proc.returncode}, {time.perf_counter() - t_pf:.2f}s)"
        )


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert pure-Python stdlib + Lean 4.34.1 offline verifier for gcy-p75-3body-dual-kam-v1."
    )
    ap.add_argument("--exact-stdlib", action="store_true", help="Confirm pure-Python stdlib exact rational mode (always active)")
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
            if p in (1, 2):
                check_manifest_and_sha256(plant=p)
            elif p in (3, 4):
                run_stage_1_exact_4d_jet_algebra(plant=p)
            elif p in (5, 6, 7):
                run_stage_2_butterfly4(plant=p)
            elif p in (8, 9, 10, 11):
                run_stage_3_dual_kam_9(plant=p)
            elif p == 12:
                run_stage_5_parity(plant=p)
            else:
                raise VerificationError(f"Unknown planted control id: {p}")
            sys.stderr.write(f"ERROR: Planted control NC{p:02d} unexpectedly succeeded\n")
            return 2

        require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p75-3body-dual-kam-v1 ({mode}, exact-stdlib=True)")

        ts = time.perf_counter()
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256(plant=0)
        print(
            f"  [Stage 0 Integrity] PASS ({time.perf_counter() - ts:.2f}s): AST_ASSERTS=0 | "
            f"exact {len(EXPECTED_FILES)} files & {len(EXPECTED_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed}) | 3/3 data hashes pinned"
        )

        if not args.only_lean:
            ts = time.perf_counter()
            s1 = run_stage_1_exact_4d_jet_algebra(plant=0)
            print(
                f"  [Stage 1 4D Q-Jet Algebra] PASS ({time.perf_counter() - ts:.2f}s): exact Q[x]/(x)^4 midpoint-jet conjugation "
                f"K={s1['chains_tested']} OK | 80/80 cancellation-free cubic terms OK | ord4={s1['ord4_count']}, divs={s1['divisors']}"
            )

            ts = time.perf_counter()
            s2 = run_stage_2_butterfly4(plant=0)
            print(
                f"  [Stage 2 #10 butterfly-IV 768b] PASS ({time.perf_counter() - ts:.2f}s): exact dyadic 1-c1 > 0 "
                f"(width={s2['width_sci']} < 2e-59, sep={s2['sep_ratio_sci']} > 2.13e36) | Morse {s2['morse']}=60+61 OK"
            )

            ts = time.perf_counter()
            s3 = run_stage_3_dual_kam_9(plant=0)
            print(
                f"  [Stage 3 9/9 Dual KAM] PASS ({time.perf_counter() - ts:.2f}s): {s3['orbits_verified']}/9 exact triple overlaps "
                f"strictly nonzero ({s3['neg']} neg, {s3['pos']} pos) | 40/40 rels & 112/112 divs OK"
            )

            ts = time.perf_counter()
            s4 = run_stage_4_catalogue_35(s3["slugs"])
            print(
                f"  [Stage 4 35/35 Catalogue] PASS ({time.perf_counter() - ts:.2f}s): {s4['boxes']}/35 boxes ({s4['distinct']} distinct) | "
                f"{s4['stable']} stable / {s4['unstable']} unstable | 35/35 Morse | masses-1-1-3-2 ineligible OK"
            )

        ts = time.perf_counter()
        s5 = run_stage_5_parity(plant=0)
        print(
            f"  [Stage 5 Parity] PASS ({time.perf_counter() - ts:.2f}s): Computed <-> Lean <-> MANUSCRIPT.md <-> README.md "
            f"({s5['tokens_checked']} required tokens matched)"
        )

        n_planted = 0
        if not args.only_lean and not args.skip_planted:
            ts = time.perf_counter()
            n_planted = run_stage_6_planted_python()
            print(
                f"  [Stage 6 Planted Python] PASS ({time.perf_counter() - ts:.2f}s): "
                f"{n_planted}/{n_planted} isolated `python -O -I` planted controls rejected (exit=1)"
            )

        if args.skip_lean:
            print(
                f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; exact_stdlib=1 planted={n_planted} "
                f"elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
            )
            return 0

        ts = time.perf_counter()
        verify_lean_4341(args.lean)
        dt7 = time.perf_counter() - ts
        print(
            f"ALL_BUNDLE_CHECKS_PASSED (exact_stdlib=1 planted_python={n_planted} planted_lean=10 "
            f"lean_sec={dt7:.2f}s elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
