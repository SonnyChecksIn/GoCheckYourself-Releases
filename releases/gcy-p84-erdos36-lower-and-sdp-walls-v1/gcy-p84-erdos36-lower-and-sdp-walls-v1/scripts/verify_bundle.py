#!/usr/bin/env python3
"""Standalone zero-assert pure-stdlib offline verifier for gcy-p84-erdos36-lower-and-sdp-walls-v1.

Independently verifies from raw certificate payloads with zero floating-point arithmetic in
certification decisions and zero writes inside the unpacked bundle:
  - Stage 0: Zero AST assert statements, 100% pure-stdlib imports, exact bundle layout
             (27 files, 3 directories), 1-to-1 SHA256SUMS.txt (26/26 sealed files),
             1-to-1 MANIFEST.json (25/25 content files), and pinned SHA-256 digests of all
             12 data/*.json files (11 certificate/diagnostic payloads + sanitized forecast archive).
  - Stage 1: Exact zero-float integer Cholesky-Gershgorin replay across all 17 leaves of
             data/cert_global_e36_sandwich_n240.json (diag_shift = 0, Leaf 0 rel_margin >= 0.9999991,
             global min rel_margin >= 0.9988658 at Leaf 2, Machin pi < 1e-50, gap-free [0, 1]
             tiling, L_cert >= 0.38063177492070689062), exact Fraction replay of all purely-even
             (z_odd === 0) n = 192 mixtures (91-atom < 0.3806434808813632 blocking 94.70% / 94.77%
             of gap with Self-Weighted Rayleigh >= 0.4010266298082259, 4D < 0.3807816581675840
             [33.02%], 3D < 0.3807858404756032 [31.16%]), exact integer Parseval & Frequency-Escape
             Affine Cancellation replay on data/cert_frequency_escape_obstruction.json, and exact
             consistency audits of Clarabel discrete EvenDisc(n), odd-partition, Poincare F4,
             M <= 32 truncation diagnostics, and study_forecasts_archive.json.
  - Stage 2: Exact zero-float 6-prime NTT + CRT + direct big-integer cross-checks + exact
             integer cubic Bernstein replay on data/cert_upper_dg1_18816_D1e20.json (0/37,632
             splits, 3,402/18,815 continuous joins, <= 0.380855635430006903288049384773) and
             data/cert_upper_step_75264_D1e22.json (<= 0.380855635430006887066760609530), plus
             honest open PR #429, Haugland (2016) UB, and sandwich gap checks.
  - Stage 3: Exact verbatim Lean-to-JSON & gap-share parity, b3_expr_pins.json & lean-toolchain
             parity, exact title parity (MANUSCRIPT.md / README.md / CITATION.cff), root
             cryptographic integrity anchor, 1-to-1 [1]-[28] citation parity, and G5/G8/G9 hygiene.
  - Stage 4: 22/22 isolated `python -B -O -I` planted Python negative controls rejected
             with exit code 1.
  - Stage 5: Standalone zero-Mathlib Lean 4.34.1 B3+/B4+ verification (skipped under
             --skip-lean): fail-closed --lean / LEAN_BIN locator with PATH prepending,
             explicit `lean --version`, escape-hatch scan, temp-dir `-DwarningAsError=true`
             compilation, `CheckReplay.lean` replay at trustLevel = 0 and classicalChoice = 0
             (311 constants, 19/19 pinned DECL_TYPE SHA-256s + exact axiom sets, 54/54 pinned
             LOCAL_DECL helpers + helper bundle SHA-256), and 15/15 isolated kernel decide
             refutations in lean/Erdos36LowerAndWallsCertified_planted_fail.lean.

100% Pure Python 3 standard library only (0 third-party imports in all modes);
0 Python AST assert statements; safe under `python -B -I` and `python -B -O -I`;
writes 0 bytes inside the unpacked bundle directory.
"""

from __future__ import annotations

import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import json
import math
import operator
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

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
MANIFEST_PATH = BUNDLE_ROOT / "MANIFEST.json"
CITATION_PATH = BUNDLE_ROOT / "CITATION.cff"

BUNDLE_ID = "gcy-p84-erdos36-lower-and-sdp-walls-v1"
EXPECTED_TITLE = (
    "Tightened Continuum Lower Bound (c* >= 0.38063177492070689062), "
    "Three Semidefinite-Programming Obstruction Theorems, "
    "and Exact Cubic-Bernstein Upper Witness for Erdős Problem #36"
)

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 311
EXPECTED_LEAN_TARGETS = 19
EXPECTED_LEAN_HELPERS = 54
EXPECTED_KERNEL_SUMMARY = (
    "KERNEL_REPLAY_OK module=Erdos36LowerAndWallsCertified "
    "constants=311 targets=19 helpers=54 classicalChoice=0 trustLevel=0"
)

EXPECTED_FILES = sorted([
    "CITATION.cff",
    "EXPLAINER_EVERYONE.md",
    "EXPLAINER_KIDS.md",
    "LICENSE-CC-BY-4.0.txt",
    "MANIFEST.json",
    "MANUSCRIPT.md",
    "PROVENANCE.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/cert_deepest_even_minimax_ceiling.json",
    "data/cert_even_3d_champion_n192.json",
    "data/cert_even_4d_champion_n192.json",
    "data/cert_frequency_escape_obstruction.json",
    "data/cert_global_e36_sandwich_n240.json",
    "data/cert_upper_dg1_18816_D1e20.json",
    "data/cert_upper_step_75264_D1e22.json",
    "data/phase1a_exact_clarabel_shor_ladder.json",
    "data/phase1d_smoothing_truncation_tradeoff.json",
    "data/phase2b_poincare_f4_audit.json",
    "data/phase3a_odd_functional_partition_diag.json",
    "data/study_forecasts_archive.json",
    "lean/CheckReplay.lean",
    "lean/Erdos36LowerAndWallsCertified.lean",
    "lean/Erdos36LowerAndWallsCertified_planted_fail.lean",
    "lean/b3_expr_pins.json",
    "lean/lean-toolchain",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

EXPECTED_DATA_SHA256: dict[str, str] = {
    "data/cert_deepest_even_minimax_ceiling.json": "e2cc74e9e847157a435cf7ea04889a245e425eddd5952b542739e26062e0629d",
    "data/cert_even_3d_champion_n192.json": "1a266c9d188613a5d409ce56e5062384584a3578b84cf2ee1762d1097f02651c",
    "data/cert_even_4d_champion_n192.json": "c73d2608c944a18fd8d7755001c0c466fcab47280e053af36b2beaf1c3cadc19",
    "data/cert_frequency_escape_obstruction.json": "5db851e0137f19c80f48ab7189bf7100110b389c1a3d23bd236908451785adff",
    "data/cert_global_e36_sandwich_n240.json": "583ee03f0a2cd86f5203484b713eb1b8ffbf40d737861278e9b7530ce7a7f288",
    "data/cert_upper_dg1_18816_D1e20.json": "77c1108e8dabefd992d42d83c8a0c0ae95ad9bbf9325cbff834aa247aecd28a3",
    "data/cert_upper_step_75264_D1e22.json": "142218e60933ca4f047318e46aa2ac1f545000bdab7cdfc1b2bb4a0406ec38e2",
    "data/phase1a_exact_clarabel_shor_ladder.json": "b94b3a813d50e46099eeb6bfa6f8fea8ab9f38b2e32972a6ade8dea0dbd5eab7",
    "data/phase1d_smoothing_truncation_tradeoff.json": "38edccbb1fd33e1f0788c1c7a8af69f91d9cd2223c9a90ff8db0d9111d734afd",
    "data/phase2b_poincare_f4_audit.json": "c5565df9729fc305e4d969958579d029c4df88314c8cf55825987e34a1f5e924",
    "data/phase3a_odd_functional_partition_diag.json": "c18e8a579ee68eddc8f22ffc76fbc045e17a7fbf332815b2968a79edb5ccb10d",
    "data/study_forecasts_archive.json": "1e79f7c6aab05d73ee9187e62f0d5202c76a1a6d08739fb6ae0add17df9ad441",
}

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    "Erdos36LowerAndWallsCertified.theorem1_deterministic_q_pulls_outside_shift_avg": "c6fc56e0a15c86543464ae170604125ff00c65e0b13481b4ef00c71e94a7b4c4",
    "Erdos36LowerAndWallsCertified.theorem2_z2_x_z2_symmetry_h1_h2_wlog": "ec77f29e59567d0b7b1d4ddf395969966cbcb63aec4f907db6d4853294c9ba93",
    "Erdos36LowerAndWallsCertified.theorem3_wrapped_boundary_triangle_and_bnd_rlt": "1bced8683011da97f7a9a81762326e6e1a2a1c2cdb3f945cac1646f26328a584",
    "Erdos36LowerAndWallsCertified.theorem4_concave_quadratic_two_endpoint_min": "5a21b96b6f92b915d7e80350d23d5130b903e9c07e8ea091fc99dd9eacf150e6",
    "Erdos36LowerAndWallsCertified.theorem5_gap_free_tiling_and_symmetric_cover": "93f6a4963f38f70d570ff1082ec99e70336cc0c20571a306cc9fd2229a6ab997",
    "Erdos36LowerAndWallsCertified.theorem6_even_function_zero_odd_and_antisym": "04f4661eeaab4509c5c6e69a68f6167c6c69c31412a4bc39a061b12b4f8854fe",
    "Erdos36LowerAndWallsCertified.theorem7_odd_partition_origin_leaf_ceiling": "b8ccb5f954f754d29c52ba53e02594e2914f57d229bedb4d1f9d0a19fc2c2dda",
    "Erdos36LowerAndWallsCertified.theorem8_state_dependent_rayleigh_and_cs_lift": "f835494e88543a22ded31eaad3af389a4b8fdffa34550bb3f443b20c69e6db7a",
    "Erdos36LowerAndWallsCertified.theorem9_cell_variance_poincare_and_amgm_bound": "7069c75b2aaca45aec83947413f15ee871fc7f7efe111b4c0ae657a8f34c29d3",
    "Erdos36LowerAndWallsCertified.theorem10_l1_mollifier_and_l2_box_bound": "113a37a965654d4659d9ce3fd464717d4fa98f4a947b21501d9e041f27cc3576",
    "Erdos36LowerAndWallsCertified.theorem11_bspline_nonneg_and_diagonal_c1_collapse": "281178f42e56cbc17a30e9b3ffe49079ea4a81c5848d813d0da4a68014502830",
    "Erdos36LowerAndWallsCertified.theorem12_frequency_escape_affine_cancellation": "839dcd7cda7c7b94da3b08e3ea41e7678e7939ffc9527080fc1da18ae87315a9",
    "Erdos36LowerAndWallsCertified.theorem13_smoothing_truncation_barrier": "b55932e0e26c1acdd079cb6208a7c29fbef64c9f216d06024289dd0f23d88099",
    "Erdos36LowerAndWallsCertified.theorem14_dg1_admissibility_and_cubic_continuity": "a57ad49f7ba47a6f9fea5ae4009d908c56fee441ed92fcc6dc72b1a6d66caf49",
    "Erdos36LowerAndWallsCertified.bern3_nonneg": "1fef113b20b45efaa19beac4e6612d13c13b4d8805b9af863964c3f1eb371c06",
    "Erdos36LowerAndWallsCertified.theorem15_cubic_bernstein_and_de_casteljau_soundness": "b7011a1344c0ee29a4646d34ffdecd47c817eb58ff35dd3f3ce18f2abe30c47c",
    "Erdos36LowerAndWallsCertified.theorem16_concrete_global_cover_and_lower_record": "2a8dc9f183abc9e819b623af9883efa4b9dafc65e356ec8d557d5d8c1f56979b",
    "Erdos36LowerAndWallsCertified.theorem17_concrete_even_walls_and_rayleigh_bounds": "2b27bb75c8dee7342b6f3672314c98ef9a25013c162898616f1885ecaf049ed9",
    "Erdos36LowerAndWallsCertified.theorem18_concrete_upper_bounds_and_honest_pr429_chain": "c52ddeca0daee2962c40e0538934e08254a4c1debace5da33f8e2cf584330097",
}

EXPECTED_TARGET_AXIOMS: dict[str, str] = {
    "Erdos36LowerAndWallsCertified.theorem1_deterministic_q_pulls_outside_shift_avg": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem2_z2_x_z2_symmetry_h1_h2_wlog": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem3_wrapped_boundary_triangle_and_bnd_rlt": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem4_concave_quadratic_two_endpoint_min": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem5_gap_free_tiling_and_symmetric_cover": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem6_even_function_zero_odd_and_antisym": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem7_odd_partition_origin_leaf_ceiling": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem8_state_dependent_rayleigh_and_cs_lift": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem9_cell_variance_poincare_and_amgm_bound": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem10_l1_mollifier_and_l2_box_bound": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem11_bspline_nonneg_and_diagonal_c1_collapse": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem12_frequency_escape_affine_cancellation": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem13_smoothing_truncation_barrier": "[]",
    "Erdos36LowerAndWallsCertified.theorem14_dg1_admissibility_and_cubic_continuity": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.bern3_nonneg": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem15_cubic_bernstein_and_de_casteljau_soundness": "[Quot.sound, propext]",
    "Erdos36LowerAndWallsCertified.theorem16_concrete_global_cover_and_lower_record": "[propext]",
    "Erdos36LowerAndWallsCertified.theorem17_concrete_even_walls_and_rayleigh_bounds": "[]",
    "Erdos36LowerAndWallsCertified.theorem18_concrete_upper_bounds_and_honest_pr429_chain": "[]",
}

PINNED_LEAN_HELPER_SHA256: dict[str, str] = {
    "Erdos36LowerAndWallsCertified.bern3": "2ec05a0441d6942afae8cfe835db75fbb52739c809e0996a1612fbf248d00f41",
    "Erdos36LowerAndWallsCertified.bsplineScaled": "ba30c24c5cef5c21f7980ebe108c31ce780f02e840a5e93797de01fd71abcddf",
    "Erdos36LowerAndWallsCertified.ch3dCeil16": "594d2248616490a6338b9ff34ecf076bd1cf9ccb9ce67f97de08ad43a664e5c2",
    "Erdos36LowerAndWallsCertified.ch3dDen": "eca514dd587624385fb94409f15cc302be74afb87ab36bfbbdbc925d30d303dc",
    "Erdos36LowerAndWallsCertified.ch3dNum": "e777d7481b5ebf8ac85e4c805cdd5a35681cdd594024e9029b96bd2d980b71f4",
    "Erdos36LowerAndWallsCertified.ch3dRayDen": "6a6a203f2ed160a64a0e911f07205befd262ecabd8cc5b5056daff8a0e4a3a4c",
    "Erdos36LowerAndWallsCertified.ch3dRayFloor16": "28696650f301f9e660c398bb306d7791840f6e38e88a25e0516aa221b1fbf9af",
    "Erdos36LowerAndWallsCertified.ch3dRayNum": "097e54c160f6d9b7d72877bb3830fb11d48fb30bc7704808870be4abc1fc83b3",
    "Erdos36LowerAndWallsCertified.ch4dCeil16": "7fb181659a776d8a191154cc1453409630c558d48b6b7455f56bc3fe4966bea4",
    "Erdos36LowerAndWallsCertified.ch4dDen": "87995f9b6c4c200b98ea4b9d980528205841b37dfe10e0abf7afdcdbfdd27d31",
    "Erdos36LowerAndWallsCertified.ch4dNum": "98507d79ac496718ceb17b6e750203eafdb212e50190312018e895898a1193ee",
    "Erdos36LowerAndWallsCertified.ch4dRayDen": "7b583dedd3520871effb0c98078bd4dbcff025c5a1db1523320a3a4ce8429b01",
    "Erdos36LowerAndWallsCertified.ch4dRayFloor16": "e0c5635fea37766d7fca7169d6436ef7d5076a7d10fbf82ed3b22d753dc1b6f1",
    "Erdos36LowerAndWallsCertified.ch4dRayNum": "883986efe9d2468c98e8feb2cb442a698235a7643eb7d332a86221012da48a6e",
    "Erdos36LowerAndWallsCertified.deepEvenCeil16": "5c3771cacede56358feed8a5c7c4e18b4c21ad4a97c5d92e7b11749c3d93a45c",
    "Erdos36LowerAndWallsCertified.deepEvenDen": "4336888fcd154ef93b994bf1ec57a7621d97e3b1e2715befc8e2d453a222fe25",
    "Erdos36LowerAndWallsCertified.deepEvenNum": "50816647c3424935a8ddb37b00a9607c8de4179a14a9edc1b1e3b770730f7f0a",
    "Erdos36LowerAndWallsCertified.deepRayDen": "29b1b71db831f0960abbd3adf22425a1e80dc45af677ef1b4a32fecc452737b0",
    "Erdos36LowerAndWallsCertified.deepRayFloor16": "2e4b942ddccd2d1503d668e9a50ab5b99a127161d608056dd19421b6b752283e",
    "Erdos36LowerAndWallsCertified.deepRayNum": "91cb9ef286b45e0e825a311fe028b99f44bbef7d8d906c4347998b8d7b86aee1",
    "Erdos36LowerAndWallsCertified.e36Cover17": "91f56edfdc08ccffcabafc19753d9f525193685f3925d0ff37cd26889205b659",
    "Erdos36LowerAndWallsCertified.e36Jf2bLb20": "abfea1a641727c108ecc9c3ca0c6bafd09f2c5fb0e327201c4ece5e48bc30fb2",
    "Erdos36LowerAndWallsCertified.exactUb18816Den": "ccb76294055181abb853f42f68e8d268434fec6aa510eb34affc1087b2eed5e9",
    "Erdos36LowerAndWallsCertified.exactUb18816Num": "85745cfd20404dfa3fc32baa7178a3062469d40c19992ce87ddaff726bae8c16",
    "Erdos36LowerAndWallsCertified.exactUb20": "c00f452d1455ef00fc4d3cacc36f7c8ad02ef1f290e83c03cfa3e1bd82a70174",
    "Erdos36LowerAndWallsCertified.gcyP41V1Lb20": "26a63ae2e1068acaab3f1068f648a7577afd6faaede5c2d9ad21426abd9e7f4b",
    "Erdos36LowerAndWallsCertified.gcyP41V2Lb20": "3c08e57bfb0890dbf128c894dcfcfa1c22923fb9aa6410c206c8585fe3770fd6",
    "Erdos36LowerAndWallsCertified.gcyP41V2Ub16": "1281c0326151f7fa8a7cdb7dc8e2f849c089d49eaaa19cbb0e5438a68f608e49",
    "Erdos36LowerAndWallsCertified.haugland2016Ub16": "b8d2f833061adf8e60a21af7da94cbeb3e766faf3a4e7c94703a8213dcabffab",
    "Erdos36LowerAndWallsCertified.immUb37632Den": "a0d322e2a387d1785513f36094e58f8d4213c2735802e900971d9cca2247a87c",
    "Erdos36LowerAndWallsCertified.immUb37632Num": "8af2fa6d048d357f15c6a4fee075a8742eaa76b467dd34d01983e4da211abef3",
    "Erdos36LowerAndWallsCertified.isGapFreeCover": "478b10edb08f95a73806a203e677f834f75569ee6e6b5047de3f66b3916a40ba",
    "Erdos36LowerAndWallsCertified.isGapFreeCover._f": "595d827548dd9ff3031b21b6f5ae2706d11801dc80a36b973a5de4cbf074a9c3",
    "Erdos36LowerAndWallsCertified.isGapFreeCover._sparseCasesOn_1": "04d720cfaf0c483891cc14ed4b748b012fb26acc7494ac3afebb4d98d551f374",
    "Erdos36LowerAndWallsCertified.isGapFreeCover.match_1": "efc4f80f4f21dd043e31e9b0e6da525e50a1ba98a84079ee7bbb8d33943e0b61",
    "Erdos36LowerAndWallsCertified.leaf1Lb20": "14d39f3d63058be9f31b65e9f2359c9ee79531904742683983c6f962ecc292eb",
    "Erdos36LowerAndWallsCertified.moser1959Lb20": "6296727815d7745932d1718f32a276268a7753ef4a3d5d2d0d77c2c89bd58e05",
    "Erdos36LowerAndWallsCertified.outerLeaf3Lb20": "ce8071960c3490111139cff1df6d15771b85d285115d8fff1fa68c02c10cc46c",
    "Erdos36LowerAndWallsCertified.pr420Lb20": "b7bc877e69891951e646162e27dd8f91aa553ea8cb74ac56def9a8509260c9f4",
    "Erdos36LowerAndWallsCertified.pr429N37632Lb20": "d9d7b3c8d00c3dd9e53c80934cf43571456fb4f987d7711a112ab747e74a6830",
    "Erdos36LowerAndWallsCertified.pr429N75264Ub16": "68b0867b996f45c89d263c10520b94e348dd57900ec1223e839d5c92ca594b12",
    "Erdos36LowerAndWallsCertified.pr443Lb20": "8c376adaa0fb78f1d217db7641049f585bee90047f9bf47ff9916447ce57dae1",
    "Erdos36LowerAndWallsCertified.price2026Lb20": "3cf37f2657ba86d8479cfc373bcb60ab4b1901a1ecb22a4e5400003405eb3906",
    "Erdos36LowerAndWallsCertified.sandwichLb20": "57dadea93186ef33a661d4574af495da37e35b49f0c2bf2a967ed4cdd3797096",
    "Erdos36LowerAndWallsCertified.shor256Ub20": "dc8850393d38ea61fa27feca1796f35315b3d95705f095f27da3d511b11b5904",
    "Erdos36LowerAndWallsCertified.sumRange": "59241a7a471cc73d5f0a68aaa79f068f1bcabe2d44a3aea2586fe1f2f3bf9a7d",
    "Erdos36LowerAndWallsCertified.sumRange._f": "69c678067f30a96f73f56ecbfb10d31a421cfcda7c77ac31939ef5da2da3756c",
    "Erdos36LowerAndWallsCertified.sumRange.match_1": "2c0a3686d7e7825a23d506ef47120b8db103e756c92477a47ca8ac5601ed9442",
    "Erdos36LowerAndWallsCertified.tailEscapeScaled": "ced7bf29b539c64e81739a7473a5f9df2b040e4a694c901c4e50645554988267",
    "Erdos36LowerAndWallsCertified.ubDg118816Den": "63a2bc1c8c32a11f6722dafa9653f495f0b00eb0659ac6a8c5f28afe8228a170",
    "Erdos36LowerAndWallsCertified.ubDg118816Num": "d2b56093b007591cb75c11954db12a55638882aba3d6759de33d87bb67414c9a",
    "Erdos36LowerAndWallsCertified.ubStep75264Den": "d3616c0c5d7f4d019963591f321e80a586d82d97e854291d233c70c8c16e3b89",
    "Erdos36LowerAndWallsCertified.ubStep75264Num": "de7e1f9e8d54194b681e420c0c623a56f06297c6b55b5fd1dd0836c4a73a0ba3",
    "Erdos36LowerAndWallsCertified.white2022Lb20": "a0a0616f2e24edeb9db9ca3419357facb358ca2dfb374fa28518f7d0cab76218",
}
HELPER_DEF_SHA: dict[str, str] = PINNED_LEAN_HELPER_SHA256
PINNED_LEAN_HELPER_BUNDLE_SHA256 = "6c6e4a306c814a396c56fa88bfa1931d0561daa80310604e6ff9d4280688ad8a"

FORBIDDEN_LEAN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bofReduceBool\b",
    r"\btrustCompiler\b",
    r"\bskipKernelTC\b",
    r"\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|local|scoped)\s+)*axiom\s+",
    r"\bopaque\b",
    r"\bunsafe\b",
    r"\bClassical\.choice\b",
]

LB_BENCHMARKS_FR: list[tuple[str, Fraction]] = [
    ("Moser 1959", Fraction("0.356393")),
    ("White 2022", Fraction("0.379005")),
    ("Kim-Pilanci 2026", Fraction("0.37912")),
    ("Price 2026", Fraction("0.38055470")),
    ("Kirschenman PR #420 (open)", Fraction("0.38059129")),
    ("gcy-p41 v1", Fraction("0.380600332185")),
    ("gcy-p41-erdos36-v2", Fraction("0.3806234027168730")),
    ("Samar PR #443 (open)", Fraction("0.380629230443")),
    ("Clarabel EvenDisc(256) primal UB", Fraction("0.3806309530")),
    ("E36-JF2B", Fraction("0.38063161889244537717")),
]

PR429_N75264_FR = Fraction("0.3808556354299993")
E36_IMM_UB37_FR = Fraction(
    143323592725020210623456116486537663483,
    376320000000000000000000000000000000000,
)
E36_EXACT_UB18_FR = Fraction(
    119436327270850231798021568928727433157539447473,
    313600000000000000000000000000000000000000000000,
)
E36_EXACT_UB20_FR = Fraction("0.38085563543000711671")
PR429_N37632_FR = Fraction("0.38085563543000926425")
GCY_P41_V2_PWL600_FR = Fraction("0.3808716222921195")
HAUGLAND_2016_UB_FR = Fraction("0.380926")


class VerificationError(Exception):
    """Explicit verification failure (never uses Python `assert`)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def snapshot_tree(root: Path) -> tuple[dict[str, str], set[str]]:
    files: dict[str, str] = {}
    dirs: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(root):
        dp = Path(dirpath)
        for d in dirnames:
            dirs.add(str((dp / d).relative_to(root)).replace("\\", "/"))
        for fn in filenames:
            fp = dp / fn
            rel = str(fp.relative_to(root)).replace("\\", "/")
            files[rel] = sha256_bytes(fp.read_bytes())
    return files, dirs


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def require_strict_int(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise VerificationError(f"{name} is not a strict int: {type(val).__name__}")
    return int(val)


def require_finite_float(val: object, name: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise VerificationError(f"{name} is not a numeric value: {type(val).__name__}")
    fv = float(val)
    if not math.isfinite(fv):
        raise VerificationError(f"{name} is not finite: {val!r}")
    return fv


def parse_int_strict(val: object, name: str) -> int:
    if isinstance(val, bool) or val is None:
        raise VerificationError(f"{name} invalid integer: {val!r}")
    if isinstance(val, int):
        return int(val)
    if isinstance(val, str) and re.fullmatch(r"-?[0-9]+", val.strip()):
        return int(val.strip())
    raise VerificationError(f"{name} is not an integer or integer string: {val!r}")


def parse_rational_strict(val: object, name: str) -> Fraction:
    if isinstance(val, bool) or val is None:
        raise VerificationError(f"{name} invalid rational value: {val!r}")
    try:
        return Fraction(str(val))
    except Exception as exc:
        raise VerificationError(f"{name} failed rational parse ({val!r}): {exc}") from exc


def round_fraction(fr: Fraction) -> int:
    """Exact nearest integer to a Fraction using zero floats."""
    n, d = fr.numerator, fr.denominator
    if n >= 0:
        return (2 * n + d) // (2 * d)
    return -((-2 * n + d) // (2 * d))


def frac_floor_str(fr: Fraction, decimals: int = 16) -> str:
    scale = 10 ** decimals
    k = (fr.numerator * scale) // fr.denominator
    require(Fraction(k, scale) <= fr, "Internal floor invariant violated")
    sign = "-" if k < 0 else ""
    ip, fp = divmod(abs(k), scale)
    return f"{sign}{ip}.{fp:0{decimals}d}"


def frac_ceil_str(fr: Fraction, decimals: int = 16) -> str:
    scale = 10 ** decimals
    k = -((-fr.numerator * scale) // fr.denominator)
    require(Fraction(k, scale) >= fr, "Internal ceil invariant violated")
    sign = "-" if k < 0 else ""
    ip, fp = divmod(abs(k), scale)
    return f"{sign}{ip}.{fp:0{decimals}d}"


# ---------------------------------------------------------------------------
# Stage 0: Zero-Assert, Pure-Stdlib, Exact Layout & SHA256SUMS Verification
# ---------------------------------------------------------------------------

def run_stage0_integrity(root: Path = BUNDLE_ROOT, check_self_ast: bool = True) -> dict[str, Any]:
    ast_asserts = 0
    if check_self_ast:
        self_src = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(self_src, filename="scripts/verify_bundle.py")
        ast_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        require(ast_asserts == 0, f"Forbidden AST assert statements found: {ast_asserts}")
        allowed = set(sys.stdlib_module_names) | {"__future__"}
        bad_imports: list[str] = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for al in node.names:
                    top = al.name.split(".")[0]
                    if top not in allowed:
                        bad_imports.append(top)
            elif isinstance(node, ast.ImportFrom) and node.module:
                top = node.module.split(".")[0]
                if top not in allowed:
                    bad_imports.append(top)
        require(not bad_imports, f"Non-stdlib imports detected: {bad_imports}")

    pre_files, pre_dirs = snapshot_tree(root)
    require(
        sorted(pre_files.keys()) == EXPECTED_FILES,
        f"Bundle file manifest mismatch: extra={sorted(set(pre_files) - set(EXPECTED_FILES))}, "
        f"missing={sorted(set(EXPECTED_FILES) - set(pre_files))}",
    )
    require(
        sorted(pre_dirs) == EXPECTED_DIRS,
        f"Bundle dir manifest mismatch: extra={sorted(pre_dirs - set(EXPECTED_DIRS))}, "
        f"missing={sorted(set(EXPECTED_DIRS) - pre_dirs)}",
    )

    sums_raw = (root / "SHA256SUMS.txt").read_bytes()
    require(b"\r" not in sums_raw and not sums_raw.startswith(b"\xef\xbb\xbf"), "SHA256SUMS.txt must be UTF-8 LF no-BOM")
    sums_lines = sums_raw.decode("utf-8").splitlines()
    expected_sealed = sorted(p for p in EXPECTED_FILES if p != "SHA256SUMS.txt")
    require(len(sums_lines) == len(expected_sealed), f"SHA256SUMS.txt line count {len(sums_lines)} != {len(expected_sealed)}")
    seen_sums: dict[str, str] = {}
    for idx_ln, ln in enumerate(sums_lines, 1):
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", ln)
        require(m is not None, f"Malformed SHA256SUMS.txt line {idx_ln}: {ln!r}")
        seen_sums[m.group(2)] = m.group(1)  # type: ignore[union-attr]
    require(sorted(seen_sums.keys()) == expected_sealed, "SHA256SUMS.txt path list mismatch")
    for rel, exp_dig in seen_sums.items():
        require(pre_files[rel] == exp_dig, f"SHA-256 mismatch on {rel}: {pre_files[rel]} != {exp_dig}")

    man = json.loads((root / "MANIFEST.json").read_text(encoding="utf-8"))
    require(man.get("bundle_id") == BUNDLE_ID, f"MANIFEST.json bundle_id mismatch: {man.get('bundle_id')!r}")
    require(man.get("title") == EXPECTED_TITLE, "MANIFEST.json title mismatch")
    content_expected = sorted(p for p in EXPECTED_FILES if p not in ("MANIFEST.json", "SHA256SUMS.txt"))
    man_files = man.get("files", [])
    require(isinstance(man_files, list) and len(man_files) == len(content_expected), "MANIFEST.json file count mismatch")
    seen_man: dict[str, tuple[int, str]] = {}
    for entry in man_files:
        seen_man[entry["path"]] = (int(entry["bytes"]), str(entry["sha256"]))
    require(sorted(seen_man.keys()) == content_expected, "MANIFEST.json path coverage mismatch")
    for rel, (b_cnt, dig) in seen_man.items():
        raw_b = (root / rel).read_bytes()
        require(len(raw_b) == b_cnt and sha256_bytes(raw_b) == dig, f"MANIFEST.json mismatch on {rel}")

    for rel, exp_sha in EXPECTED_DATA_SHA256.items():
        require(pre_files[rel] == exp_sha, f"Pinned data SHA-256 mismatch for {rel}: {pre_files[rel]} != {exp_sha}")

    p1d = json.loads((root / "data/phase1d_smoothing_truncation_tradeoff.json").read_text(encoding="utf-8"))
    require(
        p1d.get("cert_sha256") == pre_files["data/cert_frequency_escape_obstruction.json"],
        "phase1d cert_sha256 does not match cert_frequency_escape_obstruction.json",
    )

    return {
        "ast_asserts": ast_asserts,
        "files_count": len(pre_files),
        "dirs_count": len(pre_dirs),
        "sha256sums_ok": len(seen_sums),
        "manifest_ok": len(seen_man),
        "data_pins_ok": len(EXPECTED_DATA_SHA256),
        "pre_snapshot": (pre_files, pre_dirs),
    }


# ---------------------------------------------------------------------------
# Stage 1: Global 17-Leaf Lower Bound + Purely-Even & Fourier-D4 Walls
# ---------------------------------------------------------------------------

def compute_certified_pi_bounds() -> tuple[Fraction, Fraction]:
    def atan_bounds(q: int, pairs: int) -> tuple[Fraction, Fraction]:
        s = Fraction(0)
        q2 = q * q
        p = q
        for k in range(2 * pairs):
            term = Fraction(1, (2 * k + 1) * p)
            s = s + term if (k % 2 == 0) else s - term
            p *= q2
        return s, s + Fraction(1, (4 * pairs + 1) * p)

    a5_lo, a5_hi = atan_bounds(5, 22)
    a239_lo, a239_hi = atan_bounds(239, 8)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    require(pi_lo > Fraction(31415926535, 10 ** 10) and pi_hi < Fraction(31415926536, 10 ** 10), "Pi range check failed")
    require(pi_lo < pi_hi and (pi_hi - pi_lo) < Fraction(1, 10 ** 50), "Pi precision check failed")
    return pi_lo, pi_hi


def _float_cholesky(A: list[list[float]]) -> tuple[list[list[float]] | None, int, list[list[float]]]:
    d = len(A)
    L = [[0.0] * d for _ in range(d)]
    for i in range(d):
        row_i = L[i]
        Ai = A[i]
        for j in range(i):
            row_j = L[j]
            s = Ai[j] - sum(map(operator.mul, row_i[:j], row_j[:j]))
            row_i[j] = s / row_j[j]
        s = Ai[i] - sum(map(operator.mul, row_i[:i], row_i[:i]))
        if not (s > 0.0) or not math.isfinite(s):
            return None, i, L
        row_i[i] = math.sqrt(s)
    return L, -1, L


def _exact_fraction_ldlt_pd(M_int: list[list[int]], S: int, label: str) -> str:
    d = len(M_int)
    M_f = [[Fraction(M_int[i][j], S) for j in range(d)] for i in range(d)]
    L = [[Fraction(0)] * d for _ in range(d)]
    D = [Fraction(0)] * d
    for i in range(d):
        L[i][i] = Fraction(1)
        for j in range(i):
            s = M_f[i][j]
            for p_idx in range(j):
                s -= L[i][p_idx] * L[j][p_idx] * D[p_idx]
            L[i][j] = s / D[j]
        s = M_f[i][i]
        for p_idx in range(i):
            s -= L[i][p_idx] * L[i][p_idx] * D[p_idx]
        require(s > 0, f"Exact Fraction LDL^T failed on {label} at pivot i={i} (d={s})")
        D[i] = s
    return "exact_fraction_ldlt"


def exact_int_prove_pd(M_int: list[list[int]], S: int, label: str) -> tuple[str, str]:
    d = len(M_int)
    inv_S = 1.0 / float(S)
    M_fl = [[M_int[i][j] * inv_S for j in range(d)] for i in range(d)]

    L0, fail_k, Lpart = _float_cholesky(M_fl)
    if L0 is None:
        if fail_k == 0 and M_int[0][0] <= 0:
            raise VerificationError(f"{label}: M[0,0] <= 0")
        if fail_k > 0:
            y = [0.0] * fail_k
            for idx in range(fail_k - 1, -1, -1):
                rhs = -Lpart[fail_k][idx]
                for p_idx in range(idx + 1, fail_k):
                    rhs -= Lpart[p_idx][idx] * y[p_idx]
                y[idx] = rhs / Lpart[idx][idx]
            if all(math.isfinite(val) for val in y):
                Qv = 1 << 40
                v = [round(val * Qv) for val in y] + [Qv] + [0] * (d - fail_k - 1)
                quad = sum(
                    v[i] * sum(map(operator.mul, M_int[i][:fail_k + 1], v[:fail_k + 1]))
                    for i in range(fail_k + 1)
                )
                if quad <= 0:
                    raise VerificationError(
                        f"Exact integer non-PD witness on {label}: v^T M v = {quad} <= 0 at pivot {fail_k}"
                    )
        return _exact_fraction_ldlt_pd(M_int, S, label), "0.0000000"

    min_diag = min(M_fl[i][i] for i in range(d))
    Q = 1 << 52
    Q2 = Q * Q
    for eps in (1e-8, 2e-9, 5e-10, 1e-10, 5e-11, 1e-11, 5e-12, 1e-12, 5e-13, 1e-13, 1e-14):
        if eps >= 0.5 * min_diag:
            continue
        A = [row[:] for row in M_fl]
        for i in range(d):
            A[i][i] -= eps
        L_fl, _, _ = _float_cholesky(A)
        if L_fl is None:
            continue
        B_int = [[round(L_fl[i][j] * Q) for j in range(i + 1)] for i in range(d)]
        diag_e = [Q2 * M_int[i][i] - S * sum(map(operator.mul, B_int[i], B_int[i])) for i in range(d)]
        if not all(e > 0 for e in diag_e):
            continue
        off = [0] * d
        for i in range(d):
            Bi = B_int[i]
            Mi = M_int[i]
            klen = i + 1
            for j in range(i + 1, d):
                bb_ij = sum(map(operator.mul, Bi, B_int[j][:klen]))
                val = abs(Q2 * Mi[j] - S * bb_ij)
                off[i] += val
                off[j] += val
        if all(diag_e[i] > off[i] for i in range(d)):
            min_rel = min(Fraction(diag_e[i] - off[i], diag_e[i]) for i in range(d))
            fl7 = frac_floor_str(min_rel, 7)
            require(Fraction(fl7) <= min_rel and min_rel > 0, "Internal Gershgorin margin invariant failed")
            return f"exact_int_cholesky_gershgorin(eps={eps:.0e})", fl7

    return _exact_fraction_ldlt_pd(M_int, S, label), "0.0000000"


def verify_leaf_exact(
    leaf: dict[str, Any],
    leaf_idx: int,
    pi_bounds: tuple[Fraction, Fraction],
    check_claimed_lb: bool = True,
) -> dict[str, Any]:
    pi_lo, pi_hi = pi_bounds
    require(isinstance(leaf, dict), f"Leaf {leaf_idx} is not a JSON object")
    n = require_strict_int(leaf.get("n"), f"leaf[{leaf_idx}].n")
    require(n >= 2, f"Leaf {leaf_idx}: n={n} < 2")
    m = n + 1
    d = m + 2

    require("h_lo" in leaf and "h_hi" in leaf, f"Leaf {leaf_idx}: missing h_lo/h_hi")
    h_lo_fr = parse_rational_strict(leaf["h_lo"], f"leaf[{leaf_idx}].h_lo")
    h_hi_fr = parse_rational_strict(leaf["h_hi"], f"leaf[{leaf_idx}].h_hi")
    require(h_lo_fr >= 0 and h_hi_fr <= 1 and h_hi_fr > h_lo_fr, f"Leaf {leaf_idx}: bad interval [{h_lo_fr}, {h_hi_fr}]")

    bcn = require_strict_int(leaf.get("bessel_const_num"), f"leaf[{leaf_idx}].bessel_const_num")
    require(bcn == 4, f"Leaf {leaf_idx}: invalid bessel_const_num={bcn}")

    form = leaf.get("formulation")
    require(
        form in ("exact_u_n3", "exact_u_n3_met", "exact_u_n3_wrap_bnd_met"),
        f"Leaf {leaf_idx}: unsupported formulation {form!r}",
    )

    mu_raw = leaf.get("mu")
    lam_raw = leaf.get("lam")
    nu_raw = leaf.get("nu")
    require(isinstance(mu_raw, list) and len(mu_raw) == 2 * n + 1, f"Leaf {leaf_idx}: mu length mismatch")
    require(isinstance(lam_raw, list) and len(lam_raw) == m, f"Leaf {leaf_idx}: lam length mismatch")
    require(isinstance(nu_raw, list) and len(nu_raw) == m, f"Leaf {leaf_idx}: nu length mismatch")

    mu_fr = [Fraction(require_finite_float(x, f"leaf[{leaf_idx}].mu[{i}]")) for i, x in enumerate(mu_raw)]
    lam_fr = [Fraction(require_finite_float(x, f"leaf[{leaf_idx}].lam[{i}]")) for i, x in enumerate(lam_raw)]
    nu_fr = [Fraction(require_finite_float(x, f"leaf[{leaf_idx}].nu[{i}]")) for i, x in enumerate(nu_raw)]
    alp_fr = Fraction(require_finite_float(leaf.get("alpha"), f"leaf[{leaf_idx}].alpha"))
    bet_fr = Fraction(require_finite_float(leaf.get("beta"), f"leaf[{leaf_idx}].beta"))
    g0_fr = Fraction(require_finite_float(leaf.get("gamma0"), f"leaf[{leaf_idx}].gamma0"))
    g1_fr = Fraction(require_finite_float(leaf.get("gamma1"), f"leaf[{leaf_idx}].gamma1"))
    g2_fr = Fraction(require_finite_float(leaf.get("gamma2"), f"leaf[{leaf_idx}].gamma2"))
    s0_fr = Fraction(require_finite_float(leaf.get("s0"), f"leaf[{leaf_idx}].s0"))
    s1_fr = Fraction(require_finite_float(leaf.get("s1"), f"leaf[{leaf_idx}].s1"))

    require(alp_fr >= 0, f"Leaf {leaf_idx}: concavity requires alpha >= 0, got {alp_fr}")
    for i, lv in enumerate(lam_fr):
        require(lv >= 0, f"Leaf {leaf_idx}: lam[{i}] = {lv} < 0")

    tri_raw = leaf.get("triangle_cuts", [])
    wrap_raw = leaf.get("wrapped_triangle_cuts", [])
    bnd_raw = leaf.get("boundary_rlt_cuts", [])
    if form == "exact_u_n3":
        require(not tri_raw and not wrap_raw and not bnd_raw, f"Leaf {leaf_idx}: exact_u_n3 cannot carry extra cuts")
    elif form == "exact_u_n3_met":
        require(not wrap_raw and not bnd_raw, f"Leaf {leaf_idx}: exact_u_n3_met cannot carry wrapped/bnd cuts")
    require(isinstance(tri_raw, list) and isinstance(wrap_raw, list) and isinstance(bnd_raw, list), "Cut fields must be lists")

    tri_parsed, tri_w_frs = [], []
    for c_idx, entry in enumerate(tri_raw):
        require(isinstance(entry, list) and len(entry) == 7, f"Leaf {leaf_idx}: tri[{c_idx}] malformed")
        i_c = require_strict_int(entry[0], f"tri[{c_idx}].i")
        j_c = require_strict_int(entry[1], f"tri[{c_idx}].j")
        k_c = require_strict_int(entry[2], f"tri[{c_idx}].k")
        s1_c = require_strict_int(entry[3], f"tri[{c_idx}].s1")
        s2_c = require_strict_int(entry[4], f"tri[{c_idx}].s2")
        s3_c = require_strict_int(entry[5], f"tri[{c_idx}].s3")
        w_c = Fraction(require_finite_float(entry[6], f"tri[{c_idx}].w"))
        require(1 <= i_c < j_c < k_c <= n - 1, f"Leaf {leaf_idx}: tri[{c_idx}] indices invalid")
        require(s1_c in (-1, 1) and s2_c in (-1, 1) and s3_c in (-1, 1) and s1_c * s2_c * s3_c == 1, "Bad tri signs")
        require(w_c >= 0, f"Leaf {leaf_idx}: tri[{c_idx}] negative weight {w_c}")
        tri_parsed.append((i_c, j_c, k_c, s1_c, s2_c, s3_c, w_c))
        tri_w_frs.append(w_c)

    wrap_parsed, wrap_w_frs = [], []
    for c_idx, entry in enumerate(wrap_raw):
        require(isinstance(entry, list) and len(entry) == 7, f"Leaf {leaf_idx}: wrap[{c_idx}] malformed")
        sig_c = require_strict_int(entry[0], f"wrap[{c_idx}].sig")
        i_c = require_strict_int(entry[1], f"wrap[{c_idx}].i")
        j_c = require_strict_int(entry[2], f"wrap[{c_idx}].j")
        s1_c = require_strict_int(entry[3], f"wrap[{c_idx}].s1")
        s2_c = require_strict_int(entry[4], f"wrap[{c_idx}].s2")
        s3_c = require_strict_int(entry[5], f"wrap[{c_idx}].s3")
        w_c = Fraction(require_finite_float(entry[6], f"wrap[{c_idx}].w"))
        require(sig_c in (-1, 1), f"Leaf {leaf_idx}: wrap[{c_idx}] invalid sig {sig_c}")
        require(1 <= i_c < j_c <= n - 1, f"Leaf {leaf_idx}: wrap[{c_idx}] indices not strictly interior")
        require(s1_c in (-1, 1) and s2_c in (-1, 1) and s3_c in (-1, 1) and s1_c * s2_c * s3_c == 1, "Bad wrap signs")
        require(w_c >= 0, f"Leaf {leaf_idx}: wrap[{c_idx}] negative weight {w_c}")
        wrap_parsed.append((sig_c, i_c, j_c, s1_c, s2_c, s3_c, w_c))
        wrap_w_frs.append(w_c)

    bnd_parsed, bnd_w_frs = [], []
    bnd_cost = Fraction(0)
    for c_idx, entry in enumerate(bnd_raw):
        require(isinstance(entry, list) and len(entry) == 4, f"Leaf {leaf_idx}: bnd[{c_idx}] malformed")
        a_c = require_strict_int(entry[0], f"bnd[{c_idx}].a")
        b_c = require_strict_int(entry[1], f"bnd[{c_idx}].b")
        sg_c = require_strict_int(entry[2], f"bnd[{c_idx}].sgn")
        w_c = Fraction(require_finite_float(entry[3], f"bnd[{c_idx}].w"))
        require(sg_c in (-1, 1), f"Leaf {leaf_idx}: bnd[{c_idx}] invalid sgn {sg_c}")
        require(w_c >= 0, f"Leaf {leaf_idx}: bnd[{c_idx}] negative weight {w_c}")
        if a_c == 0 and b_c == n:
            bnd_cost += Fraction(1, 6) * w_c
        elif (a_c == 0 and 1 <= b_c <= n - 1) or (1 <= a_c <= n - 1 and b_c == n):
            bnd_cost += Fraction(1, 2) * w_c
        else:
            raise VerificationError(f"Leaf {leaf_idx}: bnd[{c_idx}] invalid pair ({a_c}, {b_c})")
        bnd_parsed.append((a_c, b_c, sg_c, w_c))
        bnd_w_frs.append(w_c)

    N_pos = Fraction(0)
    for idx in range(2 * n + 1):
        j = idx - n
        Ij = Fraction(1, 2) if abs(j) == n else Fraction(1)
        if mu_fr[idx] > 0:
            N_pos += mu_fr[idx] * Ij
    require(N_pos > 0, f"Leaf {leaf_idx}: N_pos <= 0")

    Q_bess = 1 << 60
    exact_bess_lo = Fraction(4, 1) / (pi_hi * pi_hi * (n ** 3))
    bess_num_q = (exact_bess_lo.numerator * Q_bess) // exact_bess_lo.denominator
    require(Fraction(bess_num_q, Q_bess) <= exact_bess_lo, "Conservative Bessel matrix bound failed")

    all_frs = mu_fr + lam_fr + nu_fr + [alp_fr, bet_fr, g0_fr, g1_fr, g2_fr, s0_fr, s1_fr] + tri_w_frs + wrap_w_frs + bnd_w_frs
    max_den = max(fr.denominator for fr in all_frs)
    P2 = max(max_den, alp_fr.denominator * Q_bess, bet_fr.denominator) * 4
    S = P2 * (n ** 4)

    def to_int(fr: Fraction) -> int:
        require(S % fr.denominator == 0, "Scale divisibility failed")
        return fr.numerator * (S // fr.denominator)

    mu_i = [to_int(fr) for fr in mu_fr]
    lam_i = [to_int(fr) for fr in lam_fr]
    nu_i = [to_int(fr) for fr in nu_fr]
    g0_i, g1_i, g2_i = to_int(g0_fr), to_int(g1_fr), to_int(g2_fr)
    s0_i, s1_i = to_int(s0_fr), to_int(s1_fr)

    wh_num = [-2 * (2 * i + 1 - n) for i in range(m)]
    alp_wh_scale = alp_fr.numerator * (S // (alp_fr.denominator * (n ** 4)))
    alp_bess_i = alp_fr.numerator * bess_num_q * (S // (alp_fr.denominator * Q_bess))
    bet_wh_scale = bet_fr.numerator * (S // (bet_fr.denominator * (n * n)))

    W_i = [[0] * m for _ in range(m)]
    K_i = [[0] * m for _ in range(m)]
    for i in range(m):
        for k in range(m):
            w_num = mu_i[k - i + n] + mu_i[i - k + n]
            k_num = mu_i[k - i + n] - mu_i[i - k + n]
            require(w_num % n == 0 and k_num % n == 0, "W/K divisibility failed")
            W_i[i][k] = w_num // n
            K_i[i][k] = k_num // n

    require(g1_i % 2 == 0, "gamma1/2 divisibility failed")
    M_int = [[0] * d for _ in range(d)]
    M_int[0][0] = g0_i
    M_int[0][1] = g1_i // 2
    M_int[1][0] = g1_i // 2
    M_int[1][1] = g2_i
    for i in range(m):
        two_kc = K_i[i][0] + K_i[i][n] + 2 * sum(K_i[i][1:n])
        r0_i = two_kc - bet_wh_scale * wh_num[i] + s0_i
        require(r0_i % 2 == 0, "r0/2 divisibility failed")
        veff_i = K_i[i][n] - K_i[i][0] + s1_i
        M_int[0][i + 2] = r0_i // 2
        M_int[i + 2][0] = r0_i // 2
        M_int[1][i + 2] = veff_i
        M_int[i + 2][1] = veff_i
    for i in range(m):
        w_i_num = wh_num[i]
        nu_ii = nu_i[i]
        Wi = W_i[i]
        Mi = M_int[i + 2]
        for k in range(i, m):
            nu_sum = nu_ii + nu_i[k]
            require(nu_sum % 2 == 0, "nu/2 divisibility failed")
            val = nu_sum // 2 + alp_wh_scale * w_i_num * wh_num[k] - Wi[k]
            if i == k:
                val += lam_i[i] + alp_bess_i
            elif i == 0 and k == n:
                val += alp_bess_i
            Mi[k + 2] = val
            M_int[k + 2][i + 2] = val

    for (i_c, j_c, k_c, s1_c, s2_c, s3_c, w_fr) in tri_parsed:
        wi = to_int(w_fr)
        require(wi % 2 == 0, "tri weight/2 divisibility failed")
        half_w = wi // 2
        for a, b, sg in ((i_c, j_c, s1_c), (i_c, k_c, s2_c), (j_c, k_c, s3_c)):
            delta = -half_w * sg
            M_int[a + 2][b + 2] += delta
            M_int[b + 2][a + 2] += delta

    for (sig_c, i_c, j_c, s1_c, s2_c, s3_c, w_fr) in wrap_parsed:
        wi = to_int(w_fr)
        require(wi % 2 == 0, "wrap weight/2 divisibility failed")
        half_w = wi // 2
        for a, b, sg in ((0, i_c, s1_c), (n, i_c, sig_c * s1_c), (0, j_c, s2_c), (n, j_c, sig_c * s2_c), (i_c, j_c, s3_c)):
            delta = -half_w * sg
            M_int[a + 2][b + 2] += delta
            M_int[b + 2][a + 2] += delta

    for (a_c, b_c, sg_c, w_fr) in bnd_parsed:
        wi = to_int(w_fr)
        require(wi % 2 == 0, "bnd weight/2 divisibility failed")
        half_w = wi // 2
        delta = -half_w * sg_c
        M_int[a_c + 2][b_c + 2] += delta
        M_int[b_c + 2][a_c + 2] += delta

    pd_method, rel_fl7 = exact_int_prove_pd(M_int, S, f"leaf[{leaf_idx}] (n={n}, form={form})")

    tr_WC_num = 0
    for i in range(m):
        for k in range(m):
            if (i == 0 and k == 0) or (i == n and k == n):
                c6 = 2
            elif (i == 0 and k == n) or (i == n and k == 0):
                c6 = 1
            elif i == 0 or i == n or k == 0 or k == n:
                c6 = 3
            else:
                c6 = 6
            tr_WC_num += W_i[i][k] * c6
    tr_WC = Fraction(tr_WC_num, 6 * S)

    lam_cost = Fraction(1, 3) * (lam_fr[0] + lam_fr[n]) + sum(lam_fr[1:n], Fraction(0))
    tri_cost = sum(tri_w_frs, Fraction(0))
    wrap_cost = sum(wrap_w_frs, Fraction(0))
    var_hi = Fraction(4, 1) / (pi_lo * pi_lo * (n * n))
    base_fr = tr_WC - g0_fr - g2_fr / 12 - lam_cost - tri_cost - wrap_cost - bnd_cost - alp_fr * var_hi

    lb_lo_fr = (base_fr - alp_fr * h_lo_fr * h_lo_fr + bet_fr * h_lo_fr) / (4 * N_pos)
    lb_hi_fr = (base_fr - alp_fr * h_hi_fr * h_hi_fr + bet_fr * h_hi_fr) / (4 * N_pos)
    cert_fr = lb_lo_fr if lb_lo_fr <= lb_hi_fr else lb_hi_fr

    for step in (1, 2, 3, 4, 5):
        h_int = h_lo_fr + (h_hi_fr - h_lo_fr) * Fraction(step, 6)
        lb_int = (base_fr - alp_fr * h_int * h_int + bet_fr * h_int) / (4 * N_pos)
        require(lb_int >= cert_fr, f"Leaf {leaf_idx}: interior concavity violation at h={h_int}")

    if check_claimed_lb:
        require("cert_lb_arb_lower" in leaf, f"Leaf {leaf_idx}: missing cert_lb_arb_lower")
        claimed = require_finite_float(leaf["cert_lb_arb_lower"], f"leaf[{leaf_idx}].cert_lb_arb_lower")
        claimed_fr = Fraction(claimed)
        require(
            lb_lo_fr >= claimed_fr and lb_hi_fr >= claimed_fr,
            f"Leaf {leaf_idx}: claimed {claimed} exceeds exact floor {frac_floor_str(cert_fr, 16)}",
        )

    return {
        "idx": leaf_idx,
        "n": n,
        "formulation": form,
        "h_lo_fr": h_lo_fr,
        "h_hi_fr": h_hi_fr,
        "pd_method": pd_method,
        "rel_margin_fl7": rel_fl7,
        "cert_fl20": frac_floor_str(cert_fr, 20),
        "cert_fr": cert_fr,
    }


def verify_global_certificate(cert: dict[str, Any], check_claimed_lb: bool = True) -> dict[str, Any]:
    require(isinstance(cert, dict), "Top-level global cert must be a JSON object")
    leaves = cert.get("leaves")
    require(isinstance(leaves, list) and len(leaves) == 17, f"Expected 17 leaves, got {len(leaves) if isinstance(leaves, list) else None}")
    pi_bounds = compute_certified_pi_bounds()
    results = []
    cur = Fraction(0)
    for idx, lf in enumerate(leaves):
        res = verify_leaf_exact(lf, idx, pi_bounds, check_claimed_lb=check_claimed_lb)
        require(res["h_lo_fr"] == cur, f"Partition gap/overlap at leaf {idx}: expected {cur}, got {res['h_lo_fr']}")
        cur = res["h_hi_fr"]
        results.append(res)
    require(cur == Fraction(1), f"Partition ends at {cur}, expected 1")

    limiter = min(results, key=lambda r: r["cert_fr"])
    min_margin_leaf = min(results, key=lambda r: Fraction(r["rel_margin_fl7"]))
    if check_claimed_lb:
        require("global_certified_lb" in cert, "Missing global_certified_lb")
        g_claimed = Fraction(require_finite_float(cert["global_certified_lb"], "global_certified_lb"))
        require(limiter["cert_fr"] >= g_claimed, f"global_certified_lb exceeds exact floor {limiter['cert_fl20']}")
        require(cert.get("global_exact_floor_20") == limiter["cert_fl20"], "global_exact_floor_20 mismatch")
        hca = cert.get("hostile_continuum_audit", {})
        require(hca.get("passed") is True and len(hca.get("tests", [])) == 3, "hostile_continuum_audit check failed")
        require(all(t.get("chain_ok") is True for t in hca["tests"]), "hostile_continuum_audit chain_ok failed")

    require(limiter["cert_fr"] >= Fraction("0.38063177492070689062"), f"Global floor {limiter['cert_fl20']} below record")
    for b_name, b_fr in LB_BENCHMARKS_FR:
        require(limiter["cert_fr"] > b_fr, f"Certificate floor {limiter['cert_fl20']} does not strictly beat {b_name}")

    return {
        "num_leaves": len(results),
        "limiter_idx": limiter["idx"],
        "limiter_n": limiter["n"],
        "global_fr": limiter["cert_fr"],
        "global_fl20": limiter["cert_fl20"],
        "leaf0_pd": limiter["pd_method"],
        "leaf0_margin_fl7": limiter["rel_margin_fl7"],
        "min_margin_leaf": min_margin_leaf["idx"],
        "min_margin_fl7": min_margin_leaf["rel_margin_fl7"],
    }


def exact_legendre_poly_coeffs(max_deg: int) -> list[list[Fraction]]:
    polys: list[list[Fraction]] = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for r in range(2, max_deg + 1):
        p_prev = polys[r - 1]
        p_prev2 = polys[r - 2]
        cur = [Fraction(0)] * (r + 1)
        for d_idx, c in enumerate(p_prev):
            cur[d_idx + 1] += Fraction(2 * r - 1, r) * c
        for d_idx, c in enumerate(p_prev2):
            cur[d_idx] -= Fraction(r - 1, r) * c
        polys.append(cur)
    return polys


def exact_full_legendre_weights(n: int, max_deg: int = 12) -> dict[str, list[Fraction]]:
    polys = exact_legendre_poly_coeffs(max_deg)
    out: dict[str, list[Fraction]] = {f"h{r}": [] for r in range(1, max_deg + 1)}
    for i in range(n):
        u0 = Fraction(2 * i, n) - Fraction(1)
        u1 = Fraction(2 * (i + 1), n) - Fraction(1)
        p0 = [Fraction(1)]
        p1 = [Fraction(1)]
        for _ in range(max_deg + 1):
            p0.append(p0[-1] * u0)
            p1.append(p1[-1] * u1)
        for r in range(1, max_deg + 1):
            acc = Fraction(0)
            for d_idx, coeff in enumerate(polys[r]):
                if coeff != 0:
                    acc += coeff * (p1[d_idx + 1] - p0[d_idx + 1]) / Fraction(d_idx + 1)
            if r == 2:
                acc = acc * Fraction(2, 3)
            out[f"h{r}"].append(acc)
    return out


def verify_purely_even_cert(
    cert: dict[str, Any],
    expected_schema: str,
    expected_targets: dict[str, Fraction],
    max_allowed_ceil16: Fraction | None = None,
    min_rayleigh_floor16: Fraction | None = None,
) -> dict[str, Any]:
    require(isinstance(cert, dict), "Obstruction certificate must be a JSON object")
    require(cert.get("schema") == expected_schema, f"Schema mismatch: {cert.get('schema')!r} != {expected_schema!r}")

    n = require_strict_int(cert.get("n"), "n")
    require(n >= 4 and n % 2 == 0, f"Invalid even n={n}")
    half = require_strict_int(cert.get("half"), "half")
    require(half == n // 2, f"half={half} != n//2")
    K = require_strict_int(cert.get("num_atoms"), "num_atoms")
    require(K >= 1, "num_atoms must be >= 1")

    mt_raw = cert.get("moment_targets_exact")
    require(isinstance(mt_raw, dict), "moment_targets_exact must be a dict")
    require(set(mt_raw.keys()) == set(expected_targets.keys()), f"moment_targets_exact keys mismatch: {mt_raw.keys()}")
    for mk, mv in expected_targets.items():
        parsed_mv = parse_rational_strict(mt_raw[mk], f"moment_targets_exact[{mk}]")
        require(parsed_mv == mv, f"moment_targets_exact[{mk}] = {parsed_mv} != {mv}")

    w_nums = cert.get("weights_num")
    w_den = require_strict_int(cert.get("weights_den"), "weights_den")
    require(w_den > 0 and isinstance(w_nums, list) and len(w_nums) == K, "Invalid weights_num/weights_den")
    w_frs: list[Fraction] = []
    for idx, wn in enumerate(w_nums):
        wi = require_strict_int(wn, f"weights_num[{idx}]")
        require(wi > 0, f"Non-positive weight at {idx}: {wi}")
        w_frs.append(Fraction(wi, w_den))
    require(sum(w_frs, Fraction(0)) == Fraction(1), f"Weights sum to {sum(w_frs, Fraction(0))} != 1")

    use_full = "full_atoms_z" in cert and cert["full_atoms_z"] is not None
    atoms_src = cert["full_atoms_z"] if use_full else cert.get("half_atoms_z")
    require(isinstance(atoms_src, list) and len(atoms_src) == K, "atoms list length mismatch")

    max_deg = max([5] + [int(k[1:]) for k in expected_targets.keys()])
    Delta = Fraction(2, n)
    leg_w = exact_full_legendre_weights(n, max_deg=max_deg)

    atom_f_int: list[list[int]] = []
    atom_den: list[int] = []
    for a_idx, row in enumerate(atoms_src):
        if use_full:
            require(isinstance(row, list) and len(row) == n, f"Full atom {a_idx} length != {n}")
            z_full = [parse_rational_strict(s, f"full_atom[{a_idx}][{i}]") for i, s in enumerate(row)]
        else:
            require(isinstance(row, list) and len(row) == half, f"Half atom {a_idx} length != {half}")
            z_half = [parse_rational_strict(s, f"half_atom[{a_idx}][{i}]") for i, s in enumerate(row)]
            z_full = z_half + list(reversed(z_half))

        for i in range(n):
            require(Fraction(-1) <= z_full[i] <= Fraction(1), f"Atom {a_idx} bin {i} outside [-1,1]")
            require(z_full[n - 1 - i] == z_full[i], f"Atom {a_idx} breaks even symmetry at bin {i}")

        require(sum(z_full, Fraction(0)) == 0, f"Atom {a_idx} sum(z) != 0")
        for odd_k in ("h1", "h3", "h5"):
            val_odd = sum((leg_w[odd_k][i] * z_full[i] for i in range(n)), Fraction(0))
            require(val_odd == 0, f"Atom {a_idx} {odd_k} = {val_odd} != 0")

        for mk, mv in expected_targets.items():
            val_ev = sum((leg_w[mk][i] * z_full[i] for i in range(n)), Fraction(0))
            require(val_ev == mv, f"Atom {a_idx} {mk} = {val_ev} != {mv}")

        f_fr = [(Fraction(1) + zv) / Fraction(2) for zv in z_full]
        lcm_d = 1
        for fv in f_fr:
            lcm_d = math.lcm(lcm_d, fv.denominator)
        fi = [fv.numerator * (lcm_d // fv.denominator) for fv in f_fr]
        atom_f_int.append(fi)
        atom_den.append(lcm_d)

    mix_M = [Fraction(0)] * n
    mix_M2 = [Fraction(0)] * n
    for a_idx in range(K):
        fi = atom_f_int[a_idx]
        D_a = atom_den[a_idx]
        D_a2 = D_a * D_a
        wa = w_frs[a_idx]
        for k in range(n):
            s_fwd = 0
            s_bwd = 0
            lim = n - k
            for i in range(lim):
                s_fwd += fi[i] * (D_a - fi[i + k])
                s_bwd += fi[i + k] * (D_a - fi[i])
            require(s_fwd == s_bwd, f"Atom {a_idx} lag {k}: M(+k) != M(-k)")
            mk_fr = Delta * Fraction(s_fwd, D_a2)
            mix_M[k] += wa * mk_fr
            mix_M2[k] += wa * mk_fr * mk_fr

    max_M = max(mix_M)
    argmax_k = mix_M.index(max_M)

    best_ray = Fraction(-1)
    best_ray_k = -1
    for k in range(n):
        if mix_M[k] > 0:
            rk = mix_M2[k] / mix_M[k]
            if rk > best_ray:
                best_ray = rk
                best_ray_k = k

    claimed_num = parse_int_strict(cert.get("exact_max_M_num"), "exact_max_M_num")
    claimed_den = parse_int_strict(cert.get("exact_max_M_den"), "exact_max_M_den")
    require(claimed_den > 0 and max_M == Fraction(claimed_num, claimed_den), "exact_max_M mismatch")

    ceil16_num = parse_int_strict(cert.get("strict_ceil16_num"), "strict_ceil16_num")
    ceil16_fr = Fraction(ceil16_num, 10 ** 16)
    require(max_M < ceil16_fr and Fraction(ceil16_num - 1, 10 ** 16) < max_M, "strict_ceil16_num mismatch/not tight")
    if max_allowed_ceil16 is not None:
        require(ceil16_fr <= max_allowed_ceil16, f"ceil16 {ceil16_fr} exceeds threshold {max_allowed_ceil16}")

    ray_num = parse_int_strict(cert.get("exact_self_rayleigh_num"), "exact_self_rayleigh_num")
    ray_den = parse_int_strict(cert.get("exact_self_rayleigh_den"), "exact_self_rayleigh_den")
    require(ray_den > 0 and best_ray == Fraction(ray_num, ray_den), "exact_self_rayleigh mismatch")
    require(best_ray > max_M, "Self-Weighted Rayleigh failed to strictly exceed linear max_M")
    if min_rayleigh_floor16 is not None:
        require(best_ray >= min_rayleigh_floor16, f"Self-Weighted Rayleigh below {min_rayleigh_floor16}")

    return {
        "n": n,
        "num_atoms": K,
        "argmax_k": argmax_k,
        "max_M_fr": max_M,
        "ceil16": frac_ceil_str(max_M, 16),
        "rayleigh_k": best_ray_k,
        "rayleigh_floor16": frac_floor_str(best_ray, 16),
    }


def verify_frequency_escape_exact(cert: dict[str, Any]) -> dict[str, Any]:
    require(cert.get("schema") == "erdos36_frequency_escape_obstruction_v1", "Bad schema on frequency_escape cert")
    K = require_strict_int(cert.get("K_modes"), "K_modes")
    M_moll = require_strict_int(cert.get("M_moll"), "M_moll")
    D_q = require_strict_int(cert.get("D_q"), "D_q")
    w_den = require_strict_int(cert.get("weights_den"), "weights_den")
    require(K == 12 and M_moll == 128 and D_q == 10 ** 9, "Unexpected frequency_escape dimensions")

    w_raw = cert.get("weights_num")
    X_raw = cert.get("X_low_int")
    require(isinstance(w_raw, list) and len(w_raw) == 91, "Expected 91 weights_num")
    require(isinstance(X_raw, list) and len(X_raw) == 91, "Expected 91 X_low_int rows")
    w_num = [require_strict_int(x, f"weights_num[{i}]") for i, x in enumerate(w_raw)]
    X_int = [[require_strict_int(v, f"X_low_int[{a}][{b}]") for b, v in enumerate(row)] for a, row in enumerate(X_raw)]
    require(w_den > 0 and all(w > 0 for w in w_num) and sum(w_num) == w_den, "Weight normalization failed")

    rhs_parseval = 2 * D_q * D_q
    max_parseval_int = 0
    for a_i, row in enumerate(X_int):
        require(len(row) == K, f"X_low row {a_i} len != {K}")
        s2 = sum(v * v for v in row)
        require(s2 <= rhs_parseval, f"Atom {a_i} violates Parseval <= 2")
        if s2 > max_parseval_int:
            max_parseval_int = s2

    pi_lo = Fraction(314159265, 10 ** 8)
    pi_hi = Fraction(314159266, 10 ** 8)
    d32 = Fraction(32, 100)
    d50 = Fraction(50, 100)
    r_128_ub = Fraction(3, 4) * (Fraction(8) / (pi_lo * 129 * d32)) ** 4
    r_24_lb = Fraction(3, 4) * (Fraction(8) / (pi_hi * 25 * d32)) ** 4
    r_32_lb = Fraction(3, 4) * (Fraction(8) / (pi_hi * 33 * d32)) ** 4
    r_32_50_lb = Fraction(3, 4) * (Fraction(8) / (pi_hi * 33 * d50)) ** 4
    gap_ub = Fraction(224, 10 ** 6)
    require(r_128_ub <= Fraction(109, 10 ** 7), "R_trunc(128, 0.32) upper bound failed")
    require(r_24_lb > 33 * gap_ub, "R_trunc(24, 0.32) lower bound failed")
    require(r_32_lb > 11 * gap_ub, "R_trunc(32, 0.32) lower bound failed")
    require(r_32_50_lb > Fraction(425, 10 ** 6), "R_trunc(32, 0.50) lower bound failed")

    D_t = 10 ** 9
    c0_int = [round_fraction(parse_rational_strict(v, f"c0_t[{i}]") * D_t) for i, v in enumerate(cert["c0_t"])]
    alpha_int = [
        [round_fraction(parse_rational_strict(v, f"alpha[{i}][{j}]") * D_t) for j, v in enumerate(row)]
        for i, row in enumerate(cert["alpha_tk_in_K"])
    ]
    E_tail_int = [round_fraction(parse_rational_strict(v, f"E_tail_true[{i}]") * D_t) for i, v in enumerate(cert["E_tail_true"])]
    L_t = len(c0_int)
    require(L_t == 11, "Expected 11 shifts")

    S_val = D_t * D_q * D_q
    M_low_sc: list[list[int]] = []
    for a_i in range(len(w_num)):
        x2_row = [v * v for v in X_int[a_i]]
        m_row = [c0_int[j] * (D_q * D_q) - sum(alpha_int[j][b] * x2_row[b] for b in range(K)) for j in range(L_t)]
        M_low_sc.append(m_row)

    M_low_sum = [sum(w_num[a] * M_low_sc[a][j] for a in range(len(w_num))) for j in range(L_t)]
    T_sum = [w_den * E_tail_int[j] * (D_q * D_q) for j in range(L_t)]
    mean_m_tilde_fr = [Fraction(M_low_sum[j] - T_sum[j], w_den * S_val) for j in range(L_t)]

    for a in range(len(w_num)):
        for j in range(L_t):
            t_esc = T_sum[j] + (w_den * M_low_sc[a][j] - M_low_sum[j])
            m_tilde_a = w_den * M_low_sc[a][j] - t_esc
            require(m_tilde_a == M_low_sum[j] - T_sum[j], "Affine cancellation Var != 0 mismatch")
    for j in range(L_t):
        sum_tesc = sum(w_num[a] * (T_sum[j] + (w_den * M_low_sc[a][j] - M_low_sum[j])) for a in range(len(w_num)))
        require(sum_tesc == w_den * T_sum[j], "t_esc mean preservation mismatch")

    c_ceil = parse_rational_strict(cert.get("c_ceil16"), "c_ceil16")
    c_plus = c_ceil + r_128_ub
    max_mt_fr = max(mean_m_tilde_fr)
    min_mt_fr = min(mean_m_tilde_fr)
    require(min_mt_fr >= 0, f"Negative mean M_tilde: {float(min_mt_fr)}")
    require(max_mt_fr < c_ceil, f"Mean M_tilde >= c_ceil {c_ceil}")

    for j in range(L_t):
        mt = mean_m_tilde_fr[j]
        require(mt <= c_plus, "Frequency-escape epigraph violated")
        require((mt + r_128_ub) ** 2 <= (c_ceil + 2 * r_128_ub) * (mt + r_128_ub), "Frequency-escape SelfRayleigh violated")
        for l_idx in range(j, L_t):
            require((c_plus - mt) * (c_plus - mean_m_tilde_fr[l_idx]) >= 0, "Frequency-escape cross-lag violated")
    for row in X_int:
        pars_slack = Fraction(rhs_parseval - sum(v * v for v in row), D_q * D_q)
        require(pars_slack >= 0, "Parseval slack < 0")
        for mt in mean_m_tilde_fr:
            require(pars_slack * (mt + r_128_ub) >= 0, "Parseval coupling < 0")

    return {
        "atoms": len(w_num),
        "shifts": L_t,
        "max_mean_mtilde_fr": max_mt_fr,
        "ceil16": frac_ceil_str(max_mt_fr, 16),
    }


def verify_phase_diagnostics(p1a: dict[str, Any], p2b: dict[str, Any], p3a: dict[str, Any], p1d: dict[str, Any], l_cert_fr: Fraction) -> dict[str, Any]:
    ed256 = p1a.get("even_discrete_shor_clarabel", {}).get("256", {})
    ub256 = parse_rational_strict(ed256.get("rig_primal_ub"), "phase1a.256.rig_primal_ub")
    require(ub256 <= Fraction("0.3806309530") and ub256 < l_cert_fr, "Clarabel EvenDisc(256) primal UB >= L_cert")

    lit = p2b.get("litmus_105", {})
    require(lit.get("passed_105_litmus") is True, "phase2b litmus_105 did not pass")
    require(require_finite_float(lit.get("naive_t2_only_max_viol_105"), "naive_t2_only") > 0.01, "naive_t2_only failure check")
    tr_ch = p2b.get("tradeoff_on_champion", {})
    require(require_finite_float(tr_ch.get("n_required_for_224e_6"), "n_required_for_224e_6") > 990.0, "F4 O(1/n) barrier check failed")

    dop = p3a.get("discrete_odd_partition", {})
    for nk, exp_beats in (("12", 5), ("16", 2), ("20", 0)):
        scans = dop.get(nk, {}).get("1D_scans", {})
        require(len(scans) == 5, f"phase3a n={nk} expected 5 1D scans")
        beats = sum(1 for fd in scans.values() if fd.get("beats_D_star") is True)
        require(beats == exp_beats, f"phase3a n={nk} beats_D_star count {beats} != {exp_beats}")

    to_list = p1d.get("tradeoff", [])
    by_delta = {str(item.get("delta")): item for item in to_list}
    require("0.5" in by_delta and "32" in by_delta["0.5"].get("M_combos", {}), "Missing delta=0.5, M=32 in phase1d")
    tot_32_50 = require_finite_float(by_delta["0.5"]["M_combos"]["32"]["total_loss"], "total_loss(32,0.5)")
    require(tot_32_50 > 0.00045, "M=32, delta=0.50 smoothing+truncation loss barrier check failed")

    return {"shor256_ub": float(ub256), "f4_n_req": tr_ch["n_required_for_224e_6"], "n20_1d_beats": 0}


def verify_study_forecasts_archive(arch: dict[str, Any]) -> dict[str, Any]:
    require(isinstance(arch, dict), "study_forecasts_archive must be a JSON object")
    require(arch.get("schema") == "erdos36_study_forecasts_archive_v1", "Unexpected forecast archive schema")
    require(arch.get("author") == "Sonny", "Unexpected forecast archive author")
    tracks = arch.get("tracks")
    expected_ids = [
        "odd_partitioning_track",
        "even_ceiling_and_poincare_track",
        "global_sandwich_and_dg1_track",
        "fourier_d4_frequency_escape_track",
    ]
    require(isinstance(tracks, list) and [t.get("track_id") for t in tracks] == expected_ids, "Forecast archive tracks mismatch")
    for tr in tracks:
        require(tr.get("external_timestamp_authority") is False, f"{tr.get('track_id')}: external_timestamp_authority must be False")
        md = tr.get("sanitized_forecast_markdown", "")
        require(isinstance(md, str) and len(md) >= 200, f"{tr.get('track_id')}: forecast text too short")
    return {"tracks_verified": len(tracks)}


# ---------------------------------------------------------------------------
# Stage 2: Exact Zero-Float 6-Prime NTT + CRT + Integer Cubic Bernstein Upper
# ---------------------------------------------------------------------------

def is_prime_det_64(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                comp = False
                break
        if comp:
            return False
    return True


def find_prim_pow2_root(p: int, L: int) -> int:
    require((p - 1) % L == 0, f"L={L} does not divide p-1 for p={p}")
    exp = (p - 1) // L
    half_L = L // 2
    for base in range(2, 1000):
        g = pow(base, exp, p)
        if pow(g, half_L, p) == p - 1:
            require(pow(g, L, p) == 1, "Internal root invariant violated")
            return g
    raise VerificationError(f"Failed to find primitive {L}-th root mod {p}")


def ntt_inplace_pow2(a: list[int], mod: int, root_L: int, invert: bool) -> None:
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    w_base = pow(root_L, mod - 2, mod) if invert else root_L
    length = 2
    while length <= n:
        wlen = pow(w_base, n // length, mod)
        half = length >> 1
        ws = [1] * half
        for k in range(1, half):
            ws[k] = (ws[k - 1] * wlen) % mod
        for i in range(0, n, length):
            for k in range(half):
                u = a[i + k]
                v = (a[i + k + half] * ws[k]) % mod
                t1 = u + v
                a[i + k] = t1 - mod if t1 >= mod else t1
                t2 = u - v
                a[i + k + half] = t2 + mod if t2 < 0 else t2
        length <<= 1
    if invert:
        inv_n = pow(n, mod - 2, mod)
        for i in range(n):
            a[i] = (a[i] * inv_n) % mod


def validate_ntt_primes(primes_raw: object, L: int, min_prod: int) -> tuple[list[int], list[int], int]:
    require(isinstance(primes_raw, list) and len(primes_raw) >= 3, "Missing ntt_primes_used list")
    primes: list[int] = []
    roots: list[int] = []
    P_tot = 1
    for idx, pr in enumerate(primes_raw):
        p = require_strict_int(pr, f"ntt_primes_used[{idx}]")
        require(p > 2 and is_prime_det_64(p), f"NTT modulus {p} failed deterministic primality check")
        require((p - 1) % L == 0, f"NTT prime {p} does not support transform size L={L}")
        require(p not in primes, f"Duplicate NTT prime {p}")
        primes.append(p)
        roots.append(find_prim_pow2_root(p, L))
        P_tot *= p
    require(P_tot > min_prod, f"CRT product {P_tot} <= required bound {min_prod}")
    return primes, roots, P_tot


def exact_xcorr_ntt_crt(
    x: list[int],
    y: list[int],
    primes: list[int],
    roots: list[int],
    P_tot: int,
    L: int,
    signed: bool = True,
) -> list[int]:
    N = len(x)
    x_rev = x[::-1]
    residues: list[list[int]] = []
    for p, root_L in zip(primes, roots):
        fa = [v % p for v in x_rev] + [0] * (L - N)
        fb = [v % p for v in y] + [0] * (L - N)
        ntt_inplace_pow2(fa, p, root_L, invert=False)
        ntt_inplace_pow2(fb, p, root_L, invert=False)
        for i in range(L):
            fa[i] = (fa[i] * fb[i]) % p
        ntt_inplace_pow2(fa, p, root_L, invert=True)
        residues.append(fa[: 2 * N - 1])

    M_prods = [P_tot // p for p in primes]
    coeffs = [M_prods[i] * pow(M_prods[i] % primes[i], primes[i] - 2, primes[i]) for i in range(len(primes))]
    half_P = P_tot // 2
    n_p = len(primes)

    out = [0] * (2 * N + 1)
    for m in range(2 * N - 1):
        acc = 0
        for pi in range(n_p):
            acc += residues[pi][m] * coeffs[pi]
        acc %= P_tot
        if signed and acc > half_P:
            acc -= P_tot
        out[m + 1] = acc
    return out


def bernstein_certify_cubic_nonneg(d0: int, d1: int, d2: int, d3: int, max_depth: int = 36) -> tuple[bool, int, int]:
    b0 = 3 * d0
    b1 = 3 * d0 + d1
    b2 = 3 * d0 + 2 * d1 + d2
    b3 = 3 * (d0 + d1 + d2 + d3)
    if b0 < 0 or b3 < 0:
        return False, 1, 0
    if b1 >= 0 and b2 >= 0:
        return True, 1, 0

    stack = [(b0, b1, b2, b3, 0)]
    nodes = 0
    worst_depth = 0
    while stack:
        c0, c1, c2, c3, dep = stack.pop()
        nodes += 1
        if dep > worst_depth:
            worst_depth = dep
        if c0 < 0 or c3 < 0:
            return False, nodes, worst_depth
        if c1 >= 0 and c2 >= 0:
            continue
        if dep >= max_depth:
            return False, nodes, worst_depth
        mid = c0 + 3 * c1 + 3 * c2 + c3
        if mid < 0:
            return False, nodes, worst_depth
        stack.append((mid, 2 * (c1 + 2 * c2 + c3), 4 * (c2 + c3), 8 * c3, dep + 1))
        stack.append((8 * c0, 4 * (c0 + c1), 2 * (c0 + 2 * c1 + c2), mid, dep + 1))
    return True, nodes, worst_depth


def verify_dg1_upper_cert(cert: dict[str, Any], expected_N: int = 18816) -> dict[str, Any]:
    require(isinstance(cert, dict), "DG-1 upper cert must be a JSON object")
    require(cert.get("schema") == "e36_dg1_exact_bernstein_ntt_v1", f"Bad DG-1 schema: {cert.get('schema')!r}")

    N = require_strict_int(cert.get("N"), "N")
    require(N == expected_N and N % 2 == 0, f"Expected N={expected_N}, got {N}")
    D = parse_int_strict(cert.get("denominator"), "denominator")
    require(D > 0, f"Invalid D={D}")

    U_int = parse_int_strict(cert.get("certified_U_int"), "certified_U_int")
    common_den = parse_int_strict(cert.get("cubic_common_den"), "cubic_common_den")
    require(common_den == 6 * N * D * D, f"cubic_common_den {common_den} != 6*N*D^2 ({6 * N * D * D})")

    L_raw = cert.get("L_int")
    R_raw = cert.get("R_int")
    require(isinstance(L_raw, list) and len(L_raw) == N, "L_int length mismatch")
    require(isinstance(R_raw, list) and len(R_raw) == N, "R_int length mismatch")
    L_int = [parse_int_strict(v, f"L_int[{i}]") for i, v in enumerate(L_raw)]
    R_int = [parse_int_strict(v, f"R_int[{i}]") for i, v in enumerate(R_raw)]

    for i in range(N):
        require(0 <= L_int[i] <= D, f"L_int[{i}] = {L_int[i]} outside [0, {D}]")
        require(0 <= R_int[i] <= D, f"R_int[{i}] = {R_int[i]} outside [0, {D}]")

    target_lr = N * D
    actual_lr = sum(L_int) + sum(R_int)
    require(actual_lr == target_lr, f"DG-1 mass sum(L+R)={actual_lr} != N*D ({target_lr})")
    require(parse_int_strict(cert.get("exact_lr_sum_int"), "exact_lr_sum_int") == target_lr, "exact_lr_sum_int mismatch")
    continuous_joins = sum(1 for j in range(N - 1) if R_int[j] == L_int[j + 1])

    A = [L_int[j] + R_int[j] for j in range(N)]
    B = [2 * D - A[j] for j in range(N)]
    S = [R_int[j] - L_int[j] for j in range(N)]

    L = 1
    while L < 2 * N + 2:
        L <<= 1
    primes, roots, P_tot = validate_ntt_primes(cert.get("ntt_primes_used"), L, 8 * N * D * D + 200)

    AB = exact_xcorr_ntt_crt(A, B, primes, roots, P_tot, L, signed=True)
    AS = exact_xcorr_ntt_crt(A, S, primes, roots, P_tot, L, signed=True)
    SB = exact_xcorr_ntt_crt(S, B, primes, roots, P_tot, L, signed=True)
    SS = exact_xcorr_ntt_crt(S, S, primes, roots, P_tot, L, signed=True)
    ASB = [AS[i] + SB[i] for i in range(2 * N + 1)]

    n2 = 2 * N
    C0, C1, C2, C3 = [0] * n2, [0] * n2, [0] * n2, [0] * n2
    tot_nodes = 0
    n_split = 0
    max_dep = 0
    for k in range(n2):
        ab0, ab1 = AB[k], AB[k + 1]
        asb0, asb1 = ASB[k], ASB[k + 1]
        ss0, ss1 = SS[k], SS[k + 1]
        c0 = 3 * ab0 - ss0
        c1 = 3 * (ab1 - ab0 + asb1 - asb0 + ss0 + ss1)
        c2 = 3 * (asb0 - asb1) - 6 * ss1
        c3 = 2 * (ss1 - ss0)
        require(c0 + c1 + c2 + c3 == 3 * ab1 - ss1, f"Cubic endpoint continuity failed at interval k={k - N}")
        C0[k], C1[k], C2[k], C3[k] = c0, c1, c2, c3
        ok, nodes, dep = bernstein_certify_cubic_nonneg(U_int - c0, -c1, -c2, -c3, max_depth=36)
        require(ok, f"EXACT INTEGER BERNSTEIN CERTIFICATION FAILED at shift interval k={k - N}")
        tot_nodes += nodes
        if nodes > 1:
            n_split += 1
        if dep > max_dep:
            max_dep = dep

    top8 = sorted(range(n2), key=lambda idx: -(max(C0[idx], C0[idx] + C1[idx] + C2[idx] + C3[idx])))[:8]
    for idx in top8:
        for sh_off in (0, 1):
            k = (idx + sh_off) - N
            j0 = 0 if k >= 0 else -k
            j1 = N - k if k >= 0 else N
            ab_d = sum(A[j] * B[j + k] for j in range(j0, j1))
            asb_d = sum(A[j] * S[j + k] + S[j] * B[j + k] for j in range(j0, j1))
            ss_d = sum(S[j] * S[j + k] for j in range(j0, j1))
            require(
                ab_d == AB[idx + sh_off] and asb_d == ASB[idx + sh_off] and ss_d == SS[idx + sh_off],
                f"Direct vs NTT DG-1 mismatch at shift k={k}",
            )

    ub_fr = Fraction(U_int, common_den)
    ub_obj = cert.get("exact_upper_bound")
    require(isinstance(ub_obj, dict), "Missing exact_upper_bound dict")
    c_num = parse_int_strict(ub_obj.get("numerator"), "exact_upper_bound.numerator")
    c_den = parse_int_strict(ub_obj.get("denominator"), "exact_upper_bound.denominator")
    require(c_den > 0 and ub_fr == Fraction(c_num, c_den), "DG-1 exact_upper_bound fraction mismatch")
    require(ub_fr < E36_IMM_UB37_FR, "DG-1(18,816) failed to beat E36-IMMORTALITY Step(37,632)")

    return {
        "N": N,
        "D": D,
        "ub_fr": ub_fr,
        "exact_num": ub_fr.numerator,
        "exact_den": ub_fr.denominator,
        "ceil30": frac_ceil_str(ub_fr, 30),
        "bernstein_splits": n_split,
        "bernstein_nodes": tot_nodes,
        "bernstein_max_depth": max_dep,
        "continuous_joins": continuous_joins,
    }


def verify_step_upper_cert(cert: dict[str, Any], expected_N: int = 75264) -> dict[str, Any]:
    require(isinstance(cert, dict), "Step upper cert must be a JSON object")
    require(cert.get("schema") == "e36_step_exact_ntt_v1", f"Bad step schema: {cert.get('schema')!r}")

    N = require_strict_int(cert.get("N"), "N")
    require(N == expected_N and N % 2 == 0, f"Expected N={expected_N}, got {N}")
    D = parse_int_strict(cert.get("denominator"), "denominator")
    require(D > 0, f"Invalid D={D}")

    vals_raw = cert.get("values")
    require(isinstance(vals_raw, list) and len(vals_raw) == N, f"values length mismatch (expected {N})")
    vals = [parse_int_strict(v, f"values[{i}]") for i, v in enumerate(vals_raw)]
    for i, vi in enumerate(vals):
        require(0 <= vi <= D, f"values[{i}] = {vi} outside [0, {D}]")
    target_mass = (N * D) // 2
    require(sum(vals) == target_mass, f"Step mass {sum(vals)} != N*D/2 ({target_mass})")
    require(parse_int_strict(cert.get("exact_mass_int"), "exact_mass_int") == target_mass, "exact_mass_int mismatch")

    L = 1
    while L < 2 * N + 2:
        L <<= 1
    primes, roots, P_tot = validate_ntt_primes(cert.get("ntt_primes_used"), L, 2 * N * D * D + 10)

    b_vals = [D - v for v in vals]
    C = exact_xcorr_ntt_crt(vals, b_vals, primes, roots, P_tot, L, signed=False)
    max_c = max(C)
    argmax_idx = C.index(max_c)
    argmax_k = argmax_idx - N

    top10 = sorted(range(1, 2 * N), key=lambda idx: -C[idx])[:10]
    for idx in top10:
        k = idx - N
        j0 = 0 if k >= 0 else -k
        j1 = N - k if k >= 0 else N
        direct = sum(vals[j] * b_vals[j + k] for j in range(j0, j1))
        require(direct == C[idx], f"Direct vs NTT mismatch at k={k}: {direct} != {C[idx]}")

    require(max_c == parse_int_strict(cert.get("max_corr_int"), "max_corr_int"), "max_corr_int mismatch")
    require(argmax_k == require_strict_int(cert.get("argmax_k"), "argmax_k"), "argmax_k mismatch")

    ub_fr = Fraction(2 * max_c, N * D * D)
    ub_obj = cert.get("exact_upper_bound")
    require(isinstance(ub_obj, dict), "Missing exact_upper_bound dict")
    c_num = parse_int_strict(ub_obj.get("numerator"), "exact_upper_bound.numerator")
    c_den = parse_int_strict(ub_obj.get("denominator"), "exact_upper_bound.denominator")
    require(c_den > 0 and ub_fr == Fraction(c_num, c_den), "Step exact_upper_bound fraction mismatch")
    require(ub_fr < E36_IMM_UB37_FR, "Step cert failed to beat E36-IMMORTALITY Step(37,632)")

    return {
        "N": N,
        "D": D,
        "ub_fr": ub_fr,
        "argmax_k": argmax_k,
        "exact_num": ub_fr.numerator,
        "exact_den": ub_fr.denominator,
        "ceil30": frac_ceil_str(ub_fr, 30),
    }


# ---------------------------------------------------------------------------
# Stage 3: Lean-to-JSON Parity, Citation, Title, Root Anchor & Hygiene
# ---------------------------------------------------------------------------

def run_stage3_lean_json_and_prose_parity(
    glob_cert: dict[str, Any],
    c91: dict[str, Any],
    c4d: dict[str, Any],
    c3d: dict[str, Any],
    cf: dict[str, Any],
    dg1: dict[str, Any],
    st75: dict[str, Any],
    r_fe: dict[str, Any],
) -> dict[str, Any]:
    lean_text = (LEAN_DIR / "Erdos36LowerAndWallsCertified.lean").read_text(encoding="utf-8")

    def parse_lean_int(name: str) -> int:
        m_re = re.search(rf"def\s+{re.escape(name)}\s*:\s*Int\s*:=\s*(-?\d+)", lean_text)
        require(m_re is not None, f"Missing Lean Int def {name}")
        return int(m_re.group(1))

    # 17-leaf cover list parity (x10000)
    cov_m = re.search(r"def\s+e36Cover17\s*:\s*List\s*\(Int\s*×\s*Int\)\s*:=\s*(\[[^\]]+\])", lean_text, re.S)
    require(cov_m is not None, "Missing e36Cover17 in Lean")
    lean_cov = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", cov_m.group(1))]
    json_cov = [
        (round_fraction(parse_rational_strict(lf["h_lo"], "h_lo") * 10000), round_fraction(parse_rational_strict(lf["h_hi"], "h_hi") * 10000))
        for lf in glob_cert["leaves"]
    ]
    require(lean_cov == json_cov, "Lean e36Cover17 != cert_global_e36_sandwich_n240.json intervals")

    require(parse_lean_int("moser1959Lb20") == 35639300000000000000, "Lean moser1959Lb20 mismatch")
    require(parse_lean_int("pr443Lb20") == 38062923044300000000, "Lean pr443Lb20 mismatch")
    require(parse_lean_int("haugland2016Ub16") == 3809260000000000, "Lean haugland2016Ub16 mismatch")

    require(
        parse_lean_int("sandwichLb20") == round_fraction(Fraction(glob_cert["global_exact_floor_20"]) * (10 ** 20)),
        "Lean sandwichLb20 != global_exact_floor_20",
    )
    require(
        parse_lean_int("leaf1Lb20") == round_fraction(Fraction(str(glob_cert["leaves"][1]["cert_lb_arb_lower"])) * (10 ** 20)),
        "Lean leaf1Lb20 mismatch",
    )
    require(
        parse_lean_int("outerLeaf3Lb20") == round_fraction(Fraction(str(glob_cert["leaves"][3]["cert_lb_arb_lower"])) * (10 ** 20)),
        "Lean outerLeaf3Lb20 mismatch",
    )

    for prefix, cert_obj in (("deepEven", c91), ("ch4d", c4d), ("ch3d", c3d)):
        require(parse_lean_int(f"{prefix}Num") == int(cert_obj["exact_max_M_num"]), f"Lean {prefix}Num mismatch")
        require(parse_lean_int(f"{prefix}Den") == int(cert_obj["exact_max_M_den"]), f"Lean {prefix}Den mismatch")
        require(parse_lean_int(f"{prefix}Ceil16") == int(cert_obj["strict_ceil16_num"]), f"Lean {prefix}Ceil16 mismatch")
        ray_prefix = "deepRay" if prefix == "deepEven" else f"{prefix}Ray"
        require(parse_lean_int(f"{ray_prefix}Num") == int(cert_obj["exact_self_rayleigh_num"]), f"Lean {ray_prefix}Num mismatch")
        require(parse_lean_int(f"{ray_prefix}Den") == int(cert_obj["exact_self_rayleigh_den"]), f"Lean {ray_prefix}Den mismatch")

    # P8 parity: Lean theorem17 `max_m_tilde_16` must match exact integer replay ceil16 (not float JSON field)
    mt_m = re.search(r"let\s+max_m_tilde_16\s*:\s*Int\s*:=\s*(\d+)", lean_text)
    require(mt_m is not None, "Missing max_m_tilde_16 in Lean theorem17")
    fe_exact_ceil16_int = round_fraction(Fraction(r_fe["ceil16"]) * (10 ** 16))
    require(int(mt_m.group(1)) == fe_exact_ceil16_int, f"Lean max_m_tilde_16={mt_m.group(1)} != exact replay {fe_exact_ceil16_int}")

    # B6 parity: recompute 91-atom, 3D, and 4D gap-share percentages vs [E36-JF2B, E36-EXACT]
    gap_jf2b_exact = E36_EXACT_UB20_FR - Fraction("0.38063161889244537717")
    for label, obj, fld in (
        ("91-atom", c91, "pct_of_remaining_gap_below_e36_exact"),
        ("3D", c3d, "pct_of_remaining_gap"),
        ("4D", c4d, "pct_of_remaining_gap"),
    ):
        exact_m = Fraction(int(obj["exact_max_M_num"]), int(obj["exact_max_M_den"]))
        recomp_pct = float(Fraction(100) * (E36_EXACT_UB20_FR - exact_m) / gap_jf2b_exact)
        stored_pct = require_finite_float(obj.get(fld), f"{label}.{fld}")
        require(abs(recomp_pct - stored_pct) < 1e-9, f"Gap share mismatch on {label}: recomputed {recomp_pct} != stored {stored_pct}")

    require(parse_lean_int("ubDg118816Num") == int(dg1["exact_upper_bound"]["numerator"]), "Lean ubDg118816Num mismatch")
    require(parse_lean_int("ubDg118816Den") == int(dg1["exact_upper_bound"]["denominator"]), "Lean ubDg118816Den mismatch")
    require(parse_lean_int("ubStep75264Num") == int(st75["exact_upper_bound"]["numerator"]), "Lean ubStep75264Num mismatch")
    require(parse_lean_int("ubStep75264Den") == int(st75["exact_upper_bound"]["denominator"]), "Lean ubStep75264Den mismatch")

    pins_json = json.loads((LEAN_DIR / "b3_expr_pins.json").read_text(encoding="utf-8"))
    require(pins_json.get("summary_line") == EXPECTED_KERNEL_SUMMARY, "b3_expr_pins.json summary_line mismatch")
    require(pins_json.get("decl_type_sha256") == PINNED_LEAN_TARGET_TYPE_SHA256, "b3_expr_pins.json decl_type_sha256 mismatch")
    require(pins_json.get("local_decl_sha256") == PINNED_LEAN_HELPER_SHA256, "b3_expr_pins.json local_decl_sha256 mismatch")
    require(pins_json.get("helper_bundle_sha256") == PINNED_LEAN_HELPER_BUNDLE_SHA256, "b3_expr_pins.json helper_bundle_sha256 mismatch")
    require(pins_json.get("axioms") == EXPECTED_TARGET_AXIOMS, "b3_expr_pins.json axioms mismatch")

    tc = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(tc == f"leanprover/lean4:v{EXPECTED_LEAN_VERSION}", f"Unexpected lean-toolchain: {tc!r}")

    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    cff = CITATION_PATH.read_text(encoding="utf-8")

    def first_h1(txt: str) -> str:
        for ln in txt.splitlines():
            if ln.startswith("# "):
                return ln[2:].strip()
        return ""

    require(first_h1(ms) == EXPECTED_TITLE, "MANUSCRIPT.md H1 title mismatch")
    require(first_h1(rd) == EXPECTED_TITLE, "README.md H1 title mismatch")
    require(f'title: "{EXPECTED_TITLE}"' in cff, "CITATION.cff title mismatch")

    anchor_rx = re.compile(r"root\s+cryptographic\s+integrity\s+anchor", re.I)
    require(bool(anchor_rx.search(ms)) and bool(anchor_rx.search(rd)), "Missing root cryptographic integrity anchor")

    sec6_idx = ms.index("## 6. References")
    body_cites = sorted(set(int(x) for x in re.findall(r"\[(\d+)\]", ms[:sec6_idx])))
    ref_ids = [int(m.group(1)) for m in re.finditer(r"^- \[(\d+)\]\s+", ms[sec6_idx:], re.M)]
    require(ref_ids == list(range(1, 29)) and body_cites == ref_ids, f"1-to-1 [1]-[28] citation mismatch: body={body_cites}, refs={ref_ids}")

    for tok in (
        "0.38063177492070689062",
        "0.3806434808813632",
        "10.5281/zenodo.24592093",
        "trustLevel = 0",
        "0.3808556354299993",
        "0.380629230443",
        "0.356393",
        "0.380926",
        "0.9988658",
    ):
        require(tok in ms, f"Required token {tok!r} missing from MANUSCRIPT.md")
        require(tok in rd, f"Required token {tok!r} missing from README.md")
    for ms_tok in ("31.16%", "33.02%", "94.70%", "94.77%", "3,402", "0.3806434807923163", "Theorem 2.1", "PROVED (theorem)", "PROVED (cert)", "two-replica"):
        require(ms_tok in ms, f"Required parity token {ms_tok!r} missing from MANUSCRIPT.md")

    email_rx = re.compile(r"\b([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,})\b")
    local_rx = re.compile(r"(?<![A-Za-z0-9_])[CDEFSTcdefst]:(?:\\(?![nrt\"'\\])|/(?!/))|(?:/" + r"Users/|/" + r"home/|research-" + r"outputs\\)")
    restricted_rx = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.I)
    md_files = ["MANUSCRIPT.md", "README.md", "EXPLAINER_EVERYONE.md", "EXPLAINER_KIDS.md", "PROVENANCE.md"]
    for rel in md_files + ["data/study_forecasts_archive.json"]:
        txt = (BUNDLE_ROOT / rel).read_text(encoding="utf-8")
        in_fence = False
        for idx_ln, ln in enumerate(txt.splitlines(), 1):
            if rel.endswith(".md") and ln.strip().startswith("```"):
                in_fence = not in_fence
                continue
            for em in email_rx.finditer(ln):
                addr = em.group(1).lower()
                require(addr == "hello@gocheckyourself.org", f"Hygiene non-public email {addr!r} in {rel}:{idx_ln}")
            require(local_rx.search(ln) is None, f"Hygiene local path hit in {rel}:{idx_ln}")
            if not in_fence and not re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", ln):
                for m_res in restricted_rx.finditer(ln):
                    w = m_res.group(1).lower()
                    tail = ln[m_res.end():m_res.end() + 18].lower()
                    if w == "first" and tail.startswith(("-order", " order", "-principles", " principles")):
                        continue
                    if w == "universal" and tail.startswith((" quantifier", " covering", " property", " enveloping")):
                        continue
                    raise VerificationError(f"Hygiene restricted word {m_res.group(1)!r} in {rel}:{idx_ln}")

    return {"lean_json_anchors": 23, "citations_checked": len(ref_ids), "md_files_audited": len(md_files)}


# ---------------------------------------------------------------------------
# Stage 4: 22 Isolated `python -B -O -I` Planted Python Negative Controls
# ---------------------------------------------------------------------------

def run_planted_python_control_child(case_id: int, tmp_dir: Path) -> None:
    glob = json.loads((DATA_DIR / "cert_global_e36_sandwich_n240.json").read_text(encoding="utf-8"))
    c91 = json.loads((DATA_DIR / "cert_deepest_even_minimax_ceiling.json").read_text(encoding="utf-8"))
    c4d = json.loads((DATA_DIR / "cert_even_4d_champion_n192.json").read_text(encoding="utf-8"))
    cf = json.loads((DATA_DIR / "cert_frequency_escape_obstruction.json").read_text(encoding="utf-8"))
    dg1 = json.loads((DATA_DIR / "cert_upper_dg1_18816_D1e20.json").read_text(encoding="utf-8"))
    st75 = json.loads((DATA_DIR / "cert_upper_step_75264_D1e22.json").read_text(encoding="utf-8"))
    p1a = json.loads((DATA_DIR / "phase1a_exact_clarabel_shor_ladder.json").read_text(encoding="utf-8"))
    p2b = json.loads((DATA_DIR / "phase2b_poincare_f4_audit.json").read_text(encoding="utf-8"))
    p3a = json.loads((DATA_DIR / "phase3a_odd_functional_partition_diag.json").read_text(encoding="utf-8"))
    p1d = json.loads((DATA_DIR / "phase1d_smoothing_truncation_tradeoff.json").read_text(encoding="utf-8"))

    t4 = {"h2": Fraction(1653, 5000), "h4": Fraction(-129, 10000), "h6": Fraction(133, 5000), "h8": Fraction(-791, 10000)}

    if case_id == 1:
        copy_root = tmp_dir / "bundle"
        shutil.copytree(BUNDLE_ROOT, copy_root)
        rd = copy_root / "README.md"
        rd.write_bytes(rd.read_bytes() + b"\nTAMPER\n")
        run_stage0_integrity(copy_root, check_self_ast=False)
    elif case_id == 2:
        copy_root = tmp_dir / "bundle"
        shutil.copytree(BUNDLE_ROOT, copy_root)
        p1d_p = copy_root / "data" / "phase1d_smoothing_truncation_tradeoff.json"
        d2 = copy.deepcopy(p1d)
        d2["cert_sha256"] = "0" * 64
        p1d_p.write_text(json.dumps(d2), encoding="utf-8")
        run_stage0_integrity(copy_root, check_self_ast=False)
    elif case_id == 3:
        g3 = copy.deepcopy(glob); g3["leaves"].pop(1)
        verify_global_certificate(g3)
    elif case_id == 4:
        g4 = copy.deepcopy(glob); g4["leaves"][0]["alpha"] = -0.01
        verify_global_certificate(g4)
    elif case_id == 5:
        g5 = copy.deepcopy(glob); g5["leaves"][0]["gamma0"] -= 0.01
        verify_global_certificate(g5)
    elif case_id == 6:
        g6 = copy.deepcopy(glob); g6["leaves"][0]["cert_lb_arb_lower"] += 1e-10
        verify_global_certificate(g6)
    elif case_id == 7:
        g7 = copy.deepcopy(glob); g7["leaves"][0]["wrapped_triangle_cuts"].append([1, 1, 2, 1, 1, 1, -1e-6])
        verify_global_certificate(g7)
    elif case_id == 8:
        d8 = copy.deepcopy(c91); d8["weights_num"][0] = -1
        verify_purely_even_cert(d8, "erdos36_deepest_purely_even_minimax_ceiling_cert_v1", {})
    elif case_id == 9:
        d9 = copy.deepcopy(c91); d9["half_atoms_z"][0][0] = "99/100"
        verify_purely_even_cert(d9, "erdos36_deepest_purely_even_minimax_ceiling_cert_v1", {})
    elif case_id == 10:
        d10 = copy.deepcopy(c91); d10["strict_ceil16_num"] = str(int(d10["strict_ceil16_num"]) - 1)
        verify_purely_even_cert(d10, "erdos36_deepest_purely_even_minimax_ceiling_cert_v1", {})
    elif case_id == 11:
        d11 = copy.deepcopy(c4d)
        fulls = [r + list(reversed(r)) for r in d11["half_atoms_z"]]
        fulls[0][24] = str(Fraction(fulls[0][24]) + Fraction(1, 100))
        fulls[0][191 - 24] = str(Fraction(fulls[0][191 - 24]) - Fraction(1, 100))
        d11["full_atoms_z"] = fulls
        verify_purely_even_cert(d11, "erdos36_even_4d_champion_obstruction_v1", t4)
    elif case_id == 12:
        d12 = copy.deepcopy(c4d); d12["moment_targets_exact"]["h8"] = "0"
        verify_purely_even_cert(d12, "erdos36_even_4d_champion_obstruction_v1", t4)
    elif case_id == 13:
        d13 = copy.deepcopy(c4d); d13["exact_self_rayleigh_num"] = str(int(d13["exact_self_rayleigh_num"]) + 1)
        verify_purely_even_cert(d13, "erdos36_even_4d_champion_obstruction_v1", t4)
    elif case_id == 14:
        f14 = copy.deepcopy(cf); f14["X_low_int"][0][0] = 2 * int(f14["D_q"])
        verify_frequency_escape_exact(f14)
    elif case_id == 15:
        f15 = copy.deepcopy(cf); f15["c_ceil16"] = "0.3806434804000000"
        verify_frequency_escape_exact(f15)
    elif case_id == 16:
        f16 = copy.deepcopy(cf); f16["E_tail_true"][0] = 0.5
        verify_frequency_escape_exact(f16)
    elif case_id == 17:
        s17 = copy.deepcopy(st75); s17["values"][0] = -1
        verify_step_upper_cert(s17, expected_N=75264)
    elif case_id == 18:
        s18 = copy.deepcopy(st75); s18["ntt_primes_used"][0] = 998244354
        verify_step_upper_cert(s18, expected_N=75264)
    elif case_id == 19:
        u19 = copy.deepcopy(dg1); u19["R_int"][0] = int(u19["denominator"]) + 1
        verify_dg1_upper_cert(u19, expected_N=18816)
    elif case_id == 20:
        u20 = copy.deepcopy(dg1); u20["certified_U_int"] = str(int(u20["certified_U_int"]) - 10 ** 18)
        verify_dg1_upper_cert(u20, expected_N=18816)
    elif case_id == 21:
        p21 = copy.deepcopy(p1a); p21["even_discrete_shor_clarabel"]["256"]["rig_primal_ub"] = 0.380640
        verify_phase_diagnostics(p21, p2b, p3a, p1d, Fraction("0.38063177492070689062"))
    elif case_id == 22:
        p22 = copy.deepcopy(p3a); p22["discrete_odd_partition"]["20"]["1D_scans"]["h3"]["beats_D_star"] = True
        verify_phase_diagnostics(p1a, p2b, p22, p1d, Fraction("0.38063177492070689062"))
    else:
        raise VerificationError(f"Unknown planted control {case_id}")


def run_stage4_planted_python_controls() -> dict[str, Any]:
    script = Path(__file__).resolve()
    rejected = 0
    for cid in range(1, 23):
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-I", str(script), "--internal-planted", str(cid)],
            capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(proc.returncode == 1, f"Planted Python negative control #{cid} did NOT exit 1 (got rc={proc.returncode})")
        rejected += 1
    return {"planted_python_rejected": rejected}


# ---------------------------------------------------------------------------
# Stage 5: Standalone Zero-Mathlib Lean 4.34.1 B3+/B4+ Verification
# ---------------------------------------------------------------------------

def locate_lean_binary(explicit_lean: str | None) -> Path:
    """Strictly fail-closed Lean binary locator (B4): never falls back on invalid --lean or LEAN_BIN."""
    if explicit_lean is not None:
        p = Path(explicit_lean)
        if p.is_file():
            return p.resolve()
        has_sep = (os.sep in explicit_lean) or (os.altsep is not None and os.altsep in explicit_lean)
        if not has_sep:
            found_exp = shutil.which(explicit_lean)
            if found_exp:
                return Path(found_exp).resolve()
        raise VerificationError(f"Explicit --lean binary does not exist: {explicit_lean}")

    env_lean = os.environ.get("LEAN_BIN")
    if env_lean is not None and env_lean.strip() != "":
        p_env = Path(env_lean)
        require(p_env.is_file(), f"LEAN_BIN points to nonexistent binary: {env_lean}")
        return p_env.resolve()

    elan_root = Path.home() / ".elan" / "toolchains"
    if elan_root.is_dir():
        for cand_name in (
            f"leanprover--lean4---v{EXPECTED_LEAN_VERSION}",
            f"leanprover--lean4---{EXPECTED_LEAN_VERSION}",
        ):
            for exe in ("lean.exe", "lean"):
                cand = elan_root / cand_name / "bin" / exe
                if cand.is_file():
                    return cand.resolve()

    found = shutil.which("lean")
    if found:
        return Path(found).resolve()
    raise VerificationError("Lean 4.34.1 binary not found (pass --lean <path> or --skip-lean)")


def run_stage5_lean_b3plus(explicit_lean: str | None) -> dict[str, Any]:
    lean_bin = locate_lean_binary(explicit_lean)
    main_lean = LEAN_DIR / "Erdos36LowerAndWallsCertified.lean"
    replay_lean = LEAN_DIR / "CheckReplay.lean"
    planted_lean = LEAN_DIR / "Erdos36LowerAndWallsCertified_planted_fail.lean"
    for p in (main_lean, replay_lean, planted_lean):
        require(p.is_file(), f"Missing Lean file: {p.name}")

    cleaned = strip_lean_comments(main_lean.read_text(encoding="utf-8"))
    for pat in FORBIDDEN_LEAN_TOKENS:
        m = re.search(pat, cleaned, re.M)
        require(m is None, f"Forbidden Lean escape token {pat!r} found in {main_lean.name}")

    with tempfile.TemporaryDirectory(prefix="gcy_p84_lean_") as td:
        tmp = Path(td)
        for p in (main_lean, replay_lean, planted_lean):
            shutil.copy2(p, tmp / p.name)

        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)
        env["PATH"] = str(lean_bin.resolve().parent) + os.pathsep + env.get("PATH", "")
        env["OMP_NUM_THREADS"] = "1"

        vp = subprocess.run(
            [str(lean_bin), "--version"],
            capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, check=False,
        )
        require(vp.returncode == 0, f"lean --version failed (rc={vp.returncode}): {vp.stderr}")
        lean_ver = vp.stdout.strip().splitlines()[0] if vp.stdout.strip() else ""
        require(EXPECTED_LEAN_VERSION in lean_ver, f"Expected Lean {EXPECTED_LEAN_VERSION}, got: {lean_ver!r}")

        cp = subprocess.run(
            [
                str(lean_bin),
                "-DwarningAsError=true",
                "-o",
                str(tmp / "Erdos36LowerAndWallsCertified.olean"),
                str(tmp / "Erdos36LowerAndWallsCertified.lean"),
            ],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(cp.returncode == 0, f"Lean compile failed:\n{cp.stdout}\n{cp.stderr}")

        target_csv = ",".join(PINNED_LEAN_TARGET_TYPE_SHA256.keys())
        rp = subprocess.run(
            [str(lean_bin), "--run", str(tmp / "CheckReplay.lean"), "Erdos36LowerAndWallsCertified", target_csv],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(rp.returncode == 0, f"CheckReplay.lean failed:\n{rp.stdout}\n{rp.stderr}")

        seen_types: dict[str, str] = {}
        seen_axioms: dict[str, str] = {}
        seen_helpers: dict[str, str] = {}
        local_lines: list[str] = []
        replay_ok_line = ""
        for ln in rp.stdout.splitlines():
            s = ln.strip()
            if s.startswith("DECL_OK "):
                nm, ax_part = s[len("DECL_OK "):].split(" axioms=", 1)
                seen_axioms[nm] = ax_part
            elif s.startswith("DECL_TYPE "):
                nm, sig = s[len("DECL_TYPE "):].split(" ", 1)
                seen_types[nm] = sha256_bytes(sig.encode("utf-8"))
            elif s.startswith("LOCAL_DECL "):
                nm, sig = s[len("LOCAL_DECL "):].split(" ", 1)
                seen_helpers[nm] = sha256_bytes(sig.encode("utf-8"))
                local_lines.append(s)
            elif s.startswith("KERNEL_REPLAY_OK "):
                replay_ok_line = s

        require(replay_ok_line == EXPECTED_KERNEL_SUMMARY, f"Unexpected KERNEL_REPLAY_OK summary: {replay_ok_line!r}")
        require(seen_types == PINNED_LEAN_TARGET_TYPE_SHA256, "B3 DECL_TYPE SHA-256 mismatch")
        require(seen_axioms == EXPECTED_TARGET_AXIOMS, f"B4+ per-theorem axiom set mismatch: {seen_axioms}")
        require(seen_helpers == PINNED_LEAN_HELPER_SHA256, "B3+ individual LOCAL_DECL helper SHA-256 mismatch")
        got_bundle = sha256_bytes("\n".join(local_lines).encode("utf-8"))
        require(
            got_bundle == PINNED_LEAN_HELPER_BUNDLE_SHA256,
            f"B3+ helper bundle SHA-256 mismatch: got {got_bundle}, expected {PINNED_LEAN_HELPER_BUNDLE_SHA256}",
        )

        pf = subprocess.run(
            [str(lean_bin), str(tmp / "Erdos36LowerAndWallsCertified_planted_fail.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(pf.returncode != 0, "Planted Lean negative controls unexpectedly compiled with rc == 0")
        p_out = pf.stdout + "\n" + pf.stderr
        refutations = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(
            refutations == 15 and "error" in p_out.lower(),
            f"Expected 15 kernel `decide` refutations in planted_fail output, got {refutations}:\n{p_out}",
        )

    return {
        "lean_version": lean_ver,
        "constants": EXPECTED_LEAN_CONSTANTS,
        "targets_pinned": len(PINNED_LEAN_TARGET_TYPE_SHA256),
        "helpers_pinned": len(PINNED_LEAN_HELPER_SHA256),
        "planted_lean_refuted": 15,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=f"Offline zero-assert pure-stdlib verifier for {BUNDLE_ID}."
    )
    parser.add_argument(
        "--exact-stdlib",
        action="store_true",
        help="Confirm zero third-party Python package mode (always active; 0 third-party imports).",
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help="Skip Stage 5 standalone Lean 4.34.1 compilation and kernel replay.",
    )
    parser.add_argument(
        "--only-lean",
        action="store_true",
        help="Run Stage 0 integrity and Stage 5 Lean 4.34.1 B3+/B4+ verification only.",
    )
    parser.add_argument(
        "--lean",
        type=str,
        default=None,
        help="Explicit path (or command name) for Lean 4.34.1 binary (strictly fail-closed).",
    )
    parser.add_argument("--internal-planted", type=int, default=0, help=argparse.SUPPRESS)
    args = parser.parse_args(argv)

    if args.internal_planted > 0:
        try:
            with tempfile.TemporaryDirectory(prefix="gcy_p84_nc_") as td:
                run_planted_python_control_child(args.internal_planted, Path(td))
        except VerificationError as exc:
            print(f"REJECTED_AS_EXPECTED #{args.internal_planted}: {exc}", flush=True)
            return 1
        print(f"UNEXPECTED_PASS #{args.internal_planted}", flush=True)
        return 0

    t_total = time.perf_counter()
    try:
        t0 = time.perf_counter()
        s0 = run_stage0_integrity()
        dt0 = time.perf_counter() - t0
        pre_files, pre_dirs = s0["pre_snapshot"]
        print(
            f"Stage 0 PASS ({dt0:.3f}s) | AST_ASSERTS={s0['ast_asserts']} | "
            f"{s0['files_count']} files & {s0['dirs_count']} dirs | "
            f"SHA256SUMS {s0['sha256sums_ok']}/26 | MANIFEST {s0['manifest_ok']}/25 | data pins {s0['data_pins_ok']}/12",
            flush=True,
        )

        if not args.only_lean:
            glob = json.loads((DATA_DIR / "cert_global_e36_sandwich_n240.json").read_text(encoding="utf-8"))
            c91 = json.loads((DATA_DIR / "cert_deepest_even_minimax_ceiling.json").read_text(encoding="utf-8"))
            c4d = json.loads((DATA_DIR / "cert_even_4d_champion_n192.json").read_text(encoding="utf-8"))
            c3d = json.loads((DATA_DIR / "cert_even_3d_champion_n192.json").read_text(encoding="utf-8"))
            cf = json.loads((DATA_DIR / "cert_frequency_escape_obstruction.json").read_text(encoding="utf-8"))
            p1a = json.loads((DATA_DIR / "phase1a_exact_clarabel_shor_ladder.json").read_text(encoding="utf-8"))
            p2b = json.loads((DATA_DIR / "phase2b_poincare_f4_audit.json").read_text(encoding="utf-8"))
            p3a = json.loads((DATA_DIR / "phase3a_odd_functional_partition_diag.json").read_text(encoding="utf-8"))
            p1d = json.loads((DATA_DIR / "phase1d_smoothing_truncation_tradeoff.json").read_text(encoding="utf-8"))
            sfa = json.loads((DATA_DIR / "study_forecasts_archive.json").read_text(encoding="utf-8"))
            dg1 = json.loads((DATA_DIR / "cert_upper_dg1_18816_D1e20.json").read_text(encoding="utf-8"))
            st75 = json.loads((DATA_DIR / "cert_upper_step_75264_D1e22.json").read_text(encoding="utf-8"))

            t1 = time.perf_counter()
            r_glob = verify_global_certificate(glob, check_claimed_lb=True)
            r_91 = verify_purely_even_cert(
                c91, "erdos36_deepest_purely_even_minimax_ceiling_cert_v1", {},
                Fraction("0.3806434808813632"), Fraction("0.4010266298082259"),
            )
            r_4d = verify_purely_even_cert(
                c4d, "erdos36_even_4d_champion_obstruction_v1",
                {"h2": Fraction(1653, 5000), "h4": Fraction(-129, 10000), "h6": Fraction(133, 5000), "h8": Fraction(-791, 10000)},
                Fraction("0.3807816581675840"), Fraction("0.4103984453552336"),
            )
            r_3d = verify_purely_even_cert(
                c3d, "erdos36_even_3d_champion_obstruction_v1",
                {"h2": Fraction(1653, 5000), "h4": Fraction(-129, 10000), "h6": Fraction(133, 5000)},
                Fraction("0.3807858404756032"), Fraction("0.4069741045745411"),
            )
            r_fe = verify_frequency_escape_exact(cf)
            verify_phase_diagnostics(p1a, p2b, p3a, p1d, r_glob["global_fr"])
            r_sfa = verify_study_forecasts_archive(sfa)
            dt1 = time.perf_counter() - t1
            print(
                f"Stage 1 PASS ({dt1:.3f}s) | L_cert={r_glob['global_fl20']} (17 leaves, "
                f"leaf0_margin>={r_glob['leaf0_margin_fl7']}, global_min_margin>={r_glob['min_margin_fl7']}@L{r_glob['min_margin_leaf']}) | "
                f"Even91 < {r_91['ceil16']} (Ray>={r_91['rayleigh_floor16']}) | 4D < {r_4d['ceil16']} | 3D < {r_3d['ceil16']} | "
                f"FreqEscape < {r_fe['ceil16']} (Var=0) | forecasts={r_sfa['tracks_verified']}/4",
                flush=True,
            )

            t2 = time.perf_counter()
            r_dg1 = verify_dg1_upper_cert(dg1, expected_N=18816)
            r_st75 = verify_step_upper_cert(st75, expected_N=75264)
            require(
                r_glob["global_fr"] < PR429_N75264_FR < r_st75["ub_fr"] < r_dg1["ub_fr"] < E36_IMM_UB37_FR < E36_EXACT_UB18_FR < PR429_N37632_FR < GCY_P41_V2_PWL600_FR < HAUGLAND_2016_UB_FR,
                "Sandwich and honest PR #429 / Haugland (2016) ordering check failed",
            )
            gap_share_jf2b = (E36_EXACT_UB20_FR - Fraction("0.3806434808813632")) / (E36_EXACT_UB20_FR - Fraction("0.38063161889244537717"))
            gap_share_sand = (r_dg1["ub_fr"] - Fraction("0.3806434808813632")) / (r_dg1["ub_fr"] - r_glob["global_fr"])
            require(gap_share_jf2b > Fraction(9470, 10000) and gap_share_sand > Fraction(9477, 10000), "Gap share check failed")
            dt2 = time.perf_counter() - t2
            print(
                f"Stage 2 PASS ({dt2:.3f}s) | DG-1(18,816) <= {r_dg1['ceil30']} ({r_dg1['bernstein_splits']}/37632 splits, "
                f"{r_dg1['continuous_joins']}/18815 joins) | Step(75,264) <= {r_st75['ceil30']}",
                flush=True,
            )

            t3 = time.perf_counter()
            s3 = run_stage3_lean_json_and_prose_parity(glob, c91, c4d, c3d, cf, dg1, st75, r_fe)
            dt3 = time.perf_counter() - t3
            print(
                f"Stage 3 PASS ({dt3:.3f}s) | Lean-JSON parity ({s3['lean_json_anchors']} anchors) | "
                f"1-to-1 citations [1]-[{s3['citations_checked']}] | title, root anchor & hygiene OK ({s3['md_files_audited']}/5 docs)",
                flush=True,
            )

            t4 = time.perf_counter()
            s4 = run_stage4_planted_python_controls()
            dt4 = time.perf_counter() - t4
            print(
                f"Stage 4 PASS ({dt4:.3f}s) | Planted Python stdlib negative controls: "
                f"{s4['planted_python_rejected']}/22 rejected (rc=1)",
                flush=True,
            )

        if args.skip_lean:
            print("Stage 5 SKIP (--skip-lean mode)", flush=True)
        else:
            t5 = time.perf_counter()
            s5 = run_stage5_lean_b3plus(args.lean)
            dt5 = time.perf_counter() - t5
            print(
                f"Stage 5 PASS ({dt5:.3f}s) | {s5['lean_version']} | "
                f"constants={s5['constants']} | targets={s5['targets_pinned']}/19 | "
                f"helpers={s5['helpers_pinned']}/54 | trustLevel=0 | classicalChoice=0 | "
                f"planted Lean {s5['planted_lean_refuted']}/15 refuted",
                flush=True,
            )

        post_files, post_dirs = snapshot_tree(BUNDLE_ROOT)
        require(pre_files == post_files and pre_dirs == post_dirs, "Zero-write integrity check failed")
        dt_total = time.perf_counter() - t_total
        print(f"ALL REQUESTED STAGES PASSED ({dt_total:.3f}s) | zero_write=True | ast_asserts=0 | exact_stdlib=True", flush=True)
        return 0
    except VerificationError as exc:
        print(f"VERIFICATION FAIL: {exc}", file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
