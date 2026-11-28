#!/usr/bin/env python3
"""Standalone zero-assert, zero-dependency exact-stdlib offline verifier for gcy-p74-hodge-fermat-delsarte-cm-v1.

Verifies the complete two-turn Hodge Conjecture corpus across Fermat varieties X_m^n,
smooth and weighted Delsarte/Klein hypersurfaces, parametric 4p/3p and {44, 51, 52}
obstructions, non-Fermat abelian and non-abelian CM varieties, and Fermat curve Jacobians:
  - Stage 0: AST assert count == 0, exact bundle manifest (15 files, 3 dirs),
             SHA256SUMS.txt (14/14 sealed files), and pinned SHA-256 of all 4 JSON data files.
  - Stage 1: Exact pure-Python stdlib replay of all 18 Fermat unimodular Z-reduction
             certificates (m = 35 -> 70 calibration lift + 17 machine-checked re-derivations
             in [65, 150]: 7 Pure Lefschetz len-4 with zero reliance on Kang 2016 and
             10 Kang 2016 fourfold len-6):
               * Recomputes Shioda matrix M_m^half from scratch,
               * Checks rank_M + dim_h == (m - 1) // 2 and S * scaledInv == scale * I_r (scale > 0),
               * Checks M_m^half * K_sat^T == 0 and K_sat * R_sat == I_d,
               * Checks every selected tuple has even length <= maxLen and satisfies isHodgeTuple(M),
               * Checks C * signedMat(M, tuples) == L_k(K_sat) exactly over Z.
             Also replays the all-primes 4p/3p integral divisibility formula across all 24 primes
             5 <= p <= 101 (48 cases), the lifted Psi_{44, 3} annihilation on all 2- and 3-dists
             at M = 132, and the rebuilt [65, 150] Shioda-Ran-Aoki-MMRV prior-art partition
             (56 prior-art-covered + 30 genuinely OPEN).
  - Stage 2: Exact pure-Python stdlib replay of all 10 machine-checked smooth ordinary P^{n+1}
             Delsarte/Klein domination certificates across m_min in [65, 150] (72, 80[x3], 90, 96,
             108, 110, 120, 150), plus open Klein-65 and weighted Delsarte fourfolds at {44, 51, 52}:
               * Kreuzer-Skarke Thom-Sebastiani smoothness criterion on ordinary P^{n+1} exponent
                 matrices (d >= 3, distinct roots, non-self in-degree <= 1), rejecting singular
                 branching hypersurfaces such as y_0^3 + y_0*y_1^2 + y_0*y_2^2,
               * B >= 0, weighted row sums s * w_j, and A * B == m * I + r * 11^T (m > 0, r >= 0).
  - Stage 3: Exact pure-Python stdlib replay of the {44, 51, 52} k = 1..6 lift wall (18/18 pairs
             uncov_Q = 1), minimal missing tuples passing isHodgeTuple, k = 4 HNF-basis dual
             obstruction certificates at M = 176 (43 rows, 3-term dyadic dual + 4*Psi = -24) and
             M = 208 (51 rows, 6-term dyadic dual + 4*Psi = -24), and length-8 quadranomial 4+4
             splits & non-divisorial J(C_m)^4 codimension-2 four-triple reductions on X_44^6 and X_52^6.
  - Stage 4: Exact pure-Python stdlib replay of all 25 non-Fermat abelian CM Galois pairs
             (6 <= 2g <= 24, 1,021 primitive orbits: 792 non-deg, 127 pure Weil, 30 mixed,
             72 strictly non-Weil; explicit Kronecker-Weber subgroup check |H| = phi(N)/(2g) and
             -1 not in H for 25/25 pairs), all 24 Lean-matched CM Pohlmann-Ribet matrix certificates
             (20 Turn-2A + 4 Turn-1 H2 Fermat certs) plus 1 non-Lean simple non-abelian Z/2 x S_4
             fourfold matrix replay, and all 58 degrees of the Fermat Jacobian J(C_m) census
             (3 <= m <= 60; exact stably non-degenerate set {3, 4, 5, 6, 8, 10, 12}).
  - Stage 5: Strict numeric, axiom, citation, and structural parity across computed totals,
             MANUSCRIPT.md, and README.md.
  - Stage 6: 13/13 isolated `python -O -I` planted negative controls rejected (exit 1).
  - Stage 7: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true, 0 errors,
             0 warnings) of all 4 independent modules inside a temporary directory (0 bytes written
             to unpacked bundle), unified trustLevel = 0 kernel replay (CheckReplay.lean: 945
             constants, 126/126 pinned canonical Expr theorem types, 360/360 pinned transitive local
             helpers independently SHA-256 re-hashed in Python, 0 Classical.choice, 0 sorry,
             0 native_decide), exact axiom breakdown verification, and 13/13 planted Lean controls
             in lean/HodgeCorpus_planted_fail.lean individually refuted by kernel `decide`.

Standard library only; 0 Python AST assert statements; writes 0 bytes inside unpacked bundle.
"""

from __future__ import annotations

import argparse
import ast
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
MANUSCRIPT_PATH = BUNDLE_ROOT / "MANUSCRIPT.md"
README_PATH = BUNDLE_ROOT / "README.md"
SHA256SUMS_PATH = BUNDLE_ROOT / "SHA256SUMS.txt"

FERMAT_CERT_PATH = DATA_DIR / "fermat_unimodular_certs.json"
DELSARTE_CERT_PATH = DATA_DIR / "delsarte_domination_certs.json"
EXCEPTIONS_CERT_PATH = DATA_DIR / "exceptions_44_51_52_obstructions.json"
CM_CERT_PATH = DATA_DIR / "cm_abelian_and_jacobians_certs.json"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_TOTAL_CONSTANTS = 945
EXPECTED_MODULE_CONSTANTS = {
    "HodgeFermatPhase01": 234,
    "HodgeAllFermatLane": 208,
    "HodgeTurn2ACM": 177,
    "HodgeTurn2BDelsarte": 326,
}

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/cm_abelian_and_jacobians_certs.json",
    "data/delsarte_domination_certs.json",
    "data/exceptions_44_51_52_obstructions.json",
    "data/fermat_unimodular_certs.json",
    "lean/CheckReplay.lean",
    "lean/HodgeAllFermatLane.lean",
    "lean/HodgeCorpus_planted_fail.lean",
    "lean/HodgeFermatPhase01.lean",
    "lean/HodgeTurn2ACM.lean",
    "lean/HodgeTurn2BDelsarte.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

EXPECTED_DATA_SHA256: dict[str, str] = {
    'data/cm_abelian_and_jacobians_certs.json': '2a16aa8c0a50c2e4929f6bb421c1ff823e836b43ad68a8f5e5c34d0af478c122',
    'data/delsarte_domination_certs.json': '03d98a0724bf4770b8eecb295111f4ae87c638bc89b6ffe99726bc9b20f63c62',
    'data/exceptions_44_51_52_obstructions.json': '83ef6f5d0a9e91299c37e8d331350c1cef865d7325735e9f81bffc11736e3638',
    'data/fermat_unimodular_certs.json': '7b009aaab8787a12900c386d4dc6c57a9a2e19d9957cd39a561fe11c7991c8b8',
}

LEAN_MODULE_TARGETS: dict[str, list[str]] = {
    'HodgeFermatPhase01': [
        'HodgeFermatPhase01.shioda_complementary_pair_sum',
        'HodgeFermatPhase01.shioda_decomposable_pair_annihilates',
        'HodgeFermatPhase01.shioda_half_annihilates',
        'HodgeFermatPhase01.shioda_t1_linear_decomp',
        'HodgeFermatPhase01.shioda_t1_parity_identity',
        'HodgeFermatPhase01.shioda_even_m_parity_forces_sum_zero',
        'HodgeFermatPhase01.shioda_odd_m_parity_forces_even_length',
        'HodgeFermatPhase01.shioda_lift_mod_exact',
        'HodgeFermatPhase01.shioda_lift_preserves_weight',
        'HodgeFermatPhase01.aoki_distribution_p2_exact',
        'HodgeFermatPhase01.aoki_distribution_p3_exact',
        'HodgeFermatPhase01.hodge_cert_m35_lift2_verified',
        'HodgeFermatPhase01.hodge_cert_m66_len4_verified',
        'HodgeFermatPhase01.hodge_cert_m70_len6_verified',
        'HodgeFermatPhase01.hodge_cert_m72_len4_verified',
        'HodgeFermatPhase01.hodge_cert_m75_len6_verified',
        'HodgeFermatPhase01.hodge_cert_m78_len4_verified',
        'HodgeFermatPhase01.hodge_cert_m80_len6_verified',
        'HodgeFermatPhase01.hodge_cert_m84_len4_verified',
        'HodgeFermatPhase01.hodge_cert_m90_len6_verified',
        'HodgeFermatPhase01.hodge_cert_m96_len4_verified',
        'HodgeFermatPhase01.hodge_cert_m100_len6_verified',
        'HodgeFermatPhase01.sept2026_exceptions_minimal_missing_witnesses',
    ],
    'HodgeAllFermatLane': [
        'HodgeAllFermatLane.chi4_bounds',
        'HodgeAllFermatLane.chi3_bounds',
        'HodgeAllFermatLane.psi4K3_bounds',
        'HodgeAllFermatLane.chi4_congr',
        'HodgeAllFermatLane.chi4_odd_reflect',
        'HodgeAllFermatLane.chi4_half_reflect_odd_p',
        'HodgeAllFermatLane.chi4_annihilates_2dist_all_p',
        'HodgeAllFermatLane.chi3_annihilates_3dist_all_p',
        'HodgeAllFermatLane.sumChi4Prog_eq',
        'HodgeAllFermatLane.chi4_eval_p_dist_all_p',
        'HodgeAllFermatLane.sumChi3Prog_eq',
        'HodgeAllFermatLane.chi3_eval_p_dist_all_p',
        'HodgeAllFermatLane.listSumChi4_bound',
        'HodgeAllFermatLane.listSumChi3_bound',
        'HodgeAllFermatLane.mod4_parity_wall_len6',
        'HodgeAllFermatLane.mul_eq_zero_of_abs_lt',
        'HodgeAllFermatLane.mul_eq_zero_of_strict_six',
        'HodgeAllFermatLane.parametric_len6_impossibility_4p',
        'HodgeAllFermatLane.parametric_len6_impossibility_3p',
        'HodgeAllFermatLane.psi4K3_annihilates_2dist_all_p',
        'HodgeAllFermatLane.psi4K3_on_lift3',
        'HodgeAllFermatLane.psi4K3_annihilates_3dist_all_p',
        'HodgeAllFermatLane.parametric_len6_impossibility_4p_k3',
        'HodgeAllFermatLane.case_B_stickelberger_divisibility',
        'HodgeAllFermatLane.pair_orbit_divisibility_all_cases',
        'HodgeAllFermatLane.delsarte_monomial_degree_positive',
        'HodgeAllFermatLane.cert_delsarte_klein65',
        'HodgeAllFermatLane.cert_delsarte_klein80',
        'HodgeAllFermatLane.cert_delsarte_weighted44',
        'HodgeAllFermatLane.cert_delsarte_weighted51',
        'HodgeAllFermatLane.cert_delsarte_weighted52',
        'HodgeAllFermatLane.cert_cm_m5_nondegenerate',
        'HodgeAllFermatLane.cert_cm_m12_nondegenerate',
        'HodgeAllFermatLane.cert_cm_m7_weil_fourfold_degenerate',
        'HodgeAllFermatLane.cert_cm_m21_simple_sixfold_degenerate',
    ],
    'HodgeTurn2ACM': [
        'HodgeTurn2ACM.finSum_zero',
        'HodgeTurn2ACM.finSum_congr',
        'HodgeTurn2ACM.finSum_add',
        'HodgeTurn2ACM.finSum_mul_left',
        'HodgeTurn2ACM.finSum_mul_right',
        'HodgeTurn2ACM.finSum_swap',
        'HodgeTurn2ACM.finSum_delta',
        'HodgeTurn2ACM.matVec_assoc',
        'HodgeTurn2ACM.pohlmann_ribet_kernel_trivial_of_scaled_left_inv',
        'HodgeTurn2ACM.finSum_succ_zero_head',
        'HodgeTurn2ACM.pohlmann_ribet_MT_scaled_left_inv',
        'HodgeTurn2ACM.pohlmann_ribet_MT_rank_g_plus_1_of_Hg_rank_g',
        'HodgeTurn2ACM.pohlmann_ribet_degeneracy_witness_sound',
        'HodgeTurn2ACM.pm1_mul_mod2',
        'HodgeTurn2ACM.pohlmann_ribet_even_l1_of_pm1_kernel',
        'HodgeTurn2ACM.weil_quad_character_kernel_law',
        'HodgeTurn2ACM.isScaledLeftInv_of_check',
        'HodgeTurn2ACM.kernelVec_of_check',
        'HodgeTurn2ACM.fermat_5smooth_gt12_hits_minimal_barrier',
        'HodgeTurn2ACM.abelian_g4_all_primitive_stably_nondegenerate',
        'HodgeTurn2ACM.elem_abelian_Z2_pow4_all_balanced_imprimitive',
        'HodgeTurn2ACM.cert_nonfermat_z8_stably_nondegenerate',
        'HodgeTurn2ACM.cert_nonfermat_z2xz4_c10_stably_nondegenerate',
        'HodgeTurn2ACM.cert_nonfermat_z2xz4_c02_stably_nondegenerate',
        'HodgeTurn2ACM.cert_nonfermat_z2_3_stably_nondegenerate',
        'HodgeTurn2ACM.cert_nonfermat_z12_stably_nondegenerate',
        'HodgeTurn2ACM.cert_nonfermat_z16_stably_nondegenerate',
        'HodgeTurn2ACM.cert_nonfermat_z2_4_stably_nondegenerate',
        'HodgeTurn2ACM.cert_nonfermat_fourfold_4A_abelian_weil',
        'HodgeTurn2ACM.cert_nonfermat_fourfold_4B_simple_nonabelian_A4_weil',
        'HodgeTurn2ACM.cert_nonfermat_z2xz6_pure_weil_sixfold',
        'HodgeTurn2ACM.cert_nonfermat_z2xz2xz4_pure_weil_eightfold',
        'HodgeTurn2ACM.cert_nonfermat_z4xz4_strictly_nonweil_eightfold',
        'HodgeTurn2ACM.cert_nonfermat_z2xz8_strictly_nonweil_eightfold',
        'HodgeTurn2ACM.cert_nonfermat_z18_cyclic_strictly_nonweil_ninefold',
        'HodgeTurn2ACM.cert_nonfermat_z3xz6_strictly_nonweil_ninefold',
        'HodgeTurn2ACM.cert_nonfermat_z2xz12_strictly_nonweil_twelvefold',
        'HodgeTurn2ACM.cert_fermat_m27_nonweil_ninefold',
        'HodgeTurn2ACM.cert_fermat_m28_weil_sixfold',
        'HodgeTurn2ACM.cert_fermat_m32_weil_eightfold',
        'HodgeTurn2ACM.cert_fermat_m35_codim2_mixed_twelvefold',
    ],
    'HodgeTurn2BDelsarte': [
        'HodgeTurn2BDelsarte.chi4_congr',
        'HodgeTurn2BDelsarte.proper_divisor_pullback_annihilates_psi4',
        'HodgeTurn2BDelsarte.psi4K4Int_on_lift4',
        'HodgeTurn2BDelsarte.psi4K4Int_even_mod8_congruence',
        'HodgeTurn2BDelsarte.psi4K4Int_annihilates_2dist_all_p',
        'HodgeTurn2BDelsarte.dyadic3_annihilates_2dist_all_p',
        'HodgeTurn2BDelsarte.checkFullUnimodularCert_of_parts',
        'HodgeTurn2BDelsarte.hodge_cert_m108_len4_verified',
        'HodgeTurn2BDelsarte.hodge_cert_m110_len6_verified',
        'HodgeTurn2BDelsarte.hodge_cert_m114_len6_verified',
        'HodgeTurn2BDelsarte.hodge_cert_m120_len6_verified',
        'HodgeTurn2BDelsarte.hodge_cert_m135_len6_verified',
        'HodgeTurn2BDelsarte.hodge_cert_m144_len4_verified',
        'HodgeTurn2BDelsarte.hodge_cert_m150_len6_verified',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m72_chain2_d9',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m80_loop4_d4',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m80_chain3_d5',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m80_loop2_d10',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m90_chain2_d10',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m96_chain6_d3',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m108_chain4_d4',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m110_chain2_d11',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m120_loop2_d12',
        'HodgeTurn2BDelsarte.cert_smooth_delsarte_m150_chain3_d6',
        'HodgeTurn2BDelsarte.cert_k4_obstruction_m44_M176',
        'HodgeTurn2BDelsarte.cert_k4_obstruction_m52_M208',
        'HodgeTurn2BDelsarte.cert_length8_quadranomial_and_cm4_reductions',
    ],
}

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    'HodgeAllFermatLane.case_B_stickelberger_divisibility': 'eeda70180716c07ab2f4057561659069f7d1cfcb0d0eb65bf5164bf55edede25',
    'HodgeAllFermatLane.cert_cm_m12_nondegenerate': '1c992a389fc23d5f01dc3eb3c088955977cb1dac5f31559c8e9f2bb8d58e6f7f',
    'HodgeAllFermatLane.cert_cm_m21_simple_sixfold_degenerate': 'e68c346cec102ad97a28a4c0676cdb6c8d91ff3073c7e269973155fac95a924e',
    'HodgeAllFermatLane.cert_cm_m5_nondegenerate': '101047785e8f2ed51973a42c44c10c558cc9e9644af04dc70c905781c4d21e2f',
    'HodgeAllFermatLane.cert_cm_m7_weil_fourfold_degenerate': '8a09c40b9e52d3e15b94bcb9182f4adc64aa49f414f28c9d2dfe4ad341336d12',
    'HodgeAllFermatLane.cert_delsarte_klein65': '4c99eb833fb3e9a8ac71795d25e2713310217f43075f4f6e7eb1a65d71531952',
    'HodgeAllFermatLane.cert_delsarte_klein80': '96d647ee8577223f18b8984d4c9cda09ec8404d16a34171ecc84ce581cb31b3a',
    'HodgeAllFermatLane.cert_delsarte_weighted44': 'bffdc28c2957e08f330b7b2227c34367fb61a5955f662d295244369df04296e2',
    'HodgeAllFermatLane.cert_delsarte_weighted51': '574cf7fdd1d8064ee996c026a95b107dc1c104c717f6059d5d1e89e4d0ceefad',
    'HodgeAllFermatLane.cert_delsarte_weighted52': '21f28e1938640ce303fc8d02022fb3d365d19a980eb2ddd349a35e0952b79073',
    'HodgeAllFermatLane.chi3_annihilates_3dist_all_p': '1ce8b15154f5394aa286bd776dcaa7e0921fe79c08449ae180b14b8ec512d92a',
    'HodgeAllFermatLane.chi3_bounds': 'f9e5810518e511aff3033c8f4242433db936a596e98709102d2e877f8aabc7f6',
    'HodgeAllFermatLane.chi3_eval_p_dist_all_p': 'a965376459c1510f8eb9a6e2bcb479c6219b31f3e1ad72caec4270d5b5ae211c',
    'HodgeAllFermatLane.chi4_annihilates_2dist_all_p': 'fa6567e3a80574b5ac5b967e31adf29e37594a6b31608b308716fc3566238c3d',
    'HodgeAllFermatLane.chi4_bounds': '4dde7c19ffe56478713589d724f9678ac4bd4b5f9fa2fc167bf7c7df1d343db9',
    'HodgeAllFermatLane.chi4_congr': 'f638735d789472fe59a087a68123c4c50dd404bb1ebf5cb707a83af9225389c3',
    'HodgeAllFermatLane.chi4_eval_p_dist_all_p': '42c21053c0ce1f086ef5c1194db72162dfe6e7d64fb64630669ff8914da26fae',
    'HodgeAllFermatLane.chi4_half_reflect_odd_p': '8227104b81615ce160063bbe7a08427bfdaac54ef8d2255073d1cf6eecbb2b40',
    'HodgeAllFermatLane.chi4_odd_reflect': 'd3d28566bcb20a2287a3c1f1f6965b3a2193b24ab1083b13ff735a2da340abd9',
    'HodgeAllFermatLane.delsarte_monomial_degree_positive': '6a8014abe79456db457e547174ea91a3bc369fa4beccdad99f4dd0f6492694db',
    'HodgeAllFermatLane.listSumChi3_bound': '75f9e2bdfec1a1bab6cb6f2cb6af8132e46c0b5a944f12ddb370750c1ca095d0',
    'HodgeAllFermatLane.listSumChi4_bound': '5aee862b31575b14496e204db92eb06791d3286b80aa73b961abaebe8d3fff06',
    'HodgeAllFermatLane.mod4_parity_wall_len6': '9b71db21bc11ec482fe2ee7bd494cc3ef11e02cc07d194d5e1495bce103a67c9',
    'HodgeAllFermatLane.mul_eq_zero_of_abs_lt': '9f374536516b4058e487ef2553f149e41e7a99637d902a61915dcf9bc2f353cc',
    'HodgeAllFermatLane.mul_eq_zero_of_strict_six': '48df83c565fe8ec89f0ed679d60c6b69b99930d1dcaf31029e3c0d0a7d2e700a',
    'HodgeAllFermatLane.pair_orbit_divisibility_all_cases': 'b7b8438592b44f8cec4952201c580c2783febbaef90f68ca81e9f131e357e35b',
    'HodgeAllFermatLane.parametric_len6_impossibility_3p': 'd7e3f7af147fa4764126c8db412d9471884233b302deaa9fbf928add828bf045',
    'HodgeAllFermatLane.parametric_len6_impossibility_4p': 'e61a37f2f9015a4bdad683e0c7db81f8829ec0d3bb988b4fc06266ee551e1902',
    'HodgeAllFermatLane.parametric_len6_impossibility_4p_k3': '4b42c8bef9cdd2c1af8a778cbf6e6ef84b8a54be241bc44e5676e69c214a91c1',
    'HodgeAllFermatLane.psi4K3_annihilates_2dist_all_p': '4cc028696a09e6436f2d63ceec0c2915a85bd9a8e6c69c99b8c600af8df065bb',
    'HodgeAllFermatLane.psi4K3_annihilates_3dist_all_p': '9ea5a9fe09d97e6116a9be6c269175fd9c82f597296b5d55b9992324e7cb10e5',
    'HodgeAllFermatLane.psi4K3_bounds': '5e2453d9e0270501ef1a73ef3dcbb9274e71bb9eed0065cfedbb657823bc54ce',
    'HodgeAllFermatLane.psi4K3_on_lift3': '3f63ff0462b2278e287f1e0bab57df6326dea84fa90f80cc31088e43050e15e2',
    'HodgeAllFermatLane.sumChi3Prog_eq': 'eee2a694550cf4ee0cea8a30fa307732728e3252b0a6d59b25073431b8e58910',
    'HodgeAllFermatLane.sumChi4Prog_eq': '08c766e187789c553db330e2fa4fcf179098ea25e79a9a60ac7c2b2c171b8853',
    'HodgeFermatPhase01.aoki_distribution_p2_exact': 'a0d98cffa3f7e2674b33f0432ecad45581c203e2e7f23e4235953aa81a92075a',
    'HodgeFermatPhase01.aoki_distribution_p3_exact': 'e90a05b2af179d3f4754f3887e509a533abaf14132607c89910322b7441d5bc7',
    'HodgeFermatPhase01.hodge_cert_m100_len6_verified': '29b59a7eede09bb1bb1595fcdc68138dab90edc904d01fb98cb30dd2b6c7b944',
    'HodgeFermatPhase01.hodge_cert_m35_lift2_verified': '156adcd1e97037cb63cc4ed3a262870cca4f11e4dc8611dc199429f450580dd1',
    'HodgeFermatPhase01.hodge_cert_m66_len4_verified': 'd7019ddb760905a4441dba5428a2cad0b72427da62a210bc54dbd3b9cf2cb263',
    'HodgeFermatPhase01.hodge_cert_m70_len6_verified': '484cbf073d2dae49d2bde4c19c568c56f88d82349a29fc6be4407b768e02ac39',
    'HodgeFermatPhase01.hodge_cert_m72_len4_verified': 'c4d084b8b8ffdcbdde44a849856a8fd79c759cc49e7346249068f07a6269e41b',
    'HodgeFermatPhase01.hodge_cert_m75_len6_verified': '270915615350a3f304c391c76a3e35df9e284d7021a9995cedec1e0c5e7aed17',
    'HodgeFermatPhase01.hodge_cert_m78_len4_verified': '0c1b5174b0b153c585140e1801f162c77ee0d30004e8342cd59016d90e994520',
    'HodgeFermatPhase01.hodge_cert_m80_len6_verified': 'fd7a4530ab77b95cf7e89167727aa513f50baaef5a986e5194050b5b94a6aff9',
    'HodgeFermatPhase01.hodge_cert_m84_len4_verified': '9153ae601cd4a6e7c422f815b2ce897f38a757e2825b5186e1963a4b55341d48',
    'HodgeFermatPhase01.hodge_cert_m90_len6_verified': 'ff1c38581174c9156a1dc2738aa900cfa6c59040007fbce8343f18930927ab34',
    'HodgeFermatPhase01.hodge_cert_m96_len4_verified': '894e89fe054fba71bc987a6b50240bcc4b3df0b3e4b4c7f242742a453f93802c',
    'HodgeFermatPhase01.sept2026_exceptions_minimal_missing_witnesses': '281d87e58ff6891497f4a5528675d41e42d1afc845e64328a0486bf5e81fe239',
    'HodgeFermatPhase01.shioda_complementary_pair_sum': '5f69572d93cdeccf75abfa2a8634db71729a000bad5a314a46f21a0eb390934f',
    'HodgeFermatPhase01.shioda_decomposable_pair_annihilates': 'cd3c631602800742b8f419e22da61dbba0e09b3246d5a7d65796a9123022f1dd',
    'HodgeFermatPhase01.shioda_even_m_parity_forces_sum_zero': '532262b88aeeaafd989d9fac1d9bbd01fefbc53eb3f79a59f2c32d713da634f1',
    'HodgeFermatPhase01.shioda_half_annihilates': '7ac6e3a7e8fa419d2c68c9bf07a3a662288b03f34bbf8c5288efec056a020a68',
    'HodgeFermatPhase01.shioda_lift_mod_exact': '9edd5ccd97efadf3e3807ac89f424028bc8d9d106a78ef344ff5e60d68916b2b',
    'HodgeFermatPhase01.shioda_lift_preserves_weight': '1297e958f68b9c0f81c676c9487b7974d81f5739d05b5b74e653f9b7b52b4cca',
    'HodgeFermatPhase01.shioda_odd_m_parity_forces_even_length': '6ae547e94eb35f93a096b60c84ed0ab7b61b8c7a89f2f7a47be2b4062e107e8a',
    'HodgeFermatPhase01.shioda_t1_linear_decomp': 'e4bda84c38f6b5261518e5621eb7fb3b17693276c62963c23a252c26d8880b50',
    'HodgeFermatPhase01.shioda_t1_parity_identity': '8d07ebe97fbadced289aef91782bef1601fa4eca5c7c8beb4c8c8e4b819afc14',
    'HodgeTurn2ACM.abelian_g4_all_primitive_stably_nondegenerate': 'e11a50faff50f6f3b09b3b53376281b85fa0e298c42b4bd690932cef85d1290d',
    'HodgeTurn2ACM.cert_fermat_m27_nonweil_ninefold': '70adce392b4eb57de20f6744ea26387fc74ac210648fe609d5a03d6f1521890b',
    'HodgeTurn2ACM.cert_fermat_m28_weil_sixfold': 'bd4c85049bd890feae96d645d5dce9b960dbb573ba2547bb924a0414a68b267e',
    'HodgeTurn2ACM.cert_fermat_m32_weil_eightfold': '087e0df1c253ca3821c3f95ad104d2d08846cdbc888a4bbe80a8304021665583',
    'HodgeTurn2ACM.cert_fermat_m35_codim2_mixed_twelvefold': 'd2535d7c1e3f96506773431c30e26f051c7abab56c1a365f374ba5bd109d8033',
    'HodgeTurn2ACM.cert_nonfermat_fourfold_4A_abelian_weil': 'cf35757d41039804352cbc8e86caecd0ee1c7c6d64bde4360f72a72e016e7ba3',
    'HodgeTurn2ACM.cert_nonfermat_fourfold_4B_simple_nonabelian_A4_weil': '8381aa413f6c91c4316eff2a89edd4fc3cb71868857416b982172b76b3bc5051',
    'HodgeTurn2ACM.cert_nonfermat_z12_stably_nondegenerate': '085d43868caf77a14aeb200335621053546f2e39976abd944200b6b5793879fa',
    'HodgeTurn2ACM.cert_nonfermat_z16_stably_nondegenerate': '777ce59db0c36a11ffdc3f2f1105425db225ac48ba28a02de75b4e20c144909b',
    'HodgeTurn2ACM.cert_nonfermat_z18_cyclic_strictly_nonweil_ninefold': '5f7e99d694194bc1c8196b9a7a4987c52370bfa5f64c480974cf0cdabaf4fb0c',
    'HodgeTurn2ACM.cert_nonfermat_z2_3_stably_nondegenerate': '8b164bd0ce169cf5a5c5f5aa9772a62f465350c87dd7525aca9592d160498f2d',
    'HodgeTurn2ACM.cert_nonfermat_z2_4_stably_nondegenerate': '12f4e294077cb10ca39f5a745654ea19a73d98ea56fc6eb41b8505a4879edecd',
    'HodgeTurn2ACM.cert_nonfermat_z2xz12_strictly_nonweil_twelvefold': '12c469e4fa75f2ecfe6b19f0c36be4a8654e7386ebfe36d93d7236189a481561',
    'HodgeTurn2ACM.cert_nonfermat_z2xz2xz4_pure_weil_eightfold': '93e3d113c804148144a6ec052df637c437e6da7c51189bb026448d7753f1311c',
    'HodgeTurn2ACM.cert_nonfermat_z2xz4_c02_stably_nondegenerate': '54e516731fc4c0ae59abca40c04e107516b506a6bcdf1d93a60c9e101628aad4',
    'HodgeTurn2ACM.cert_nonfermat_z2xz4_c10_stably_nondegenerate': 'ceac97f1603a7e10f90967b122354f04b90138e565cda28ef03c18316a160c83',
    'HodgeTurn2ACM.cert_nonfermat_z2xz6_pure_weil_sixfold': 'cbca7158b7d4193da17d60bbe65368ac71c496bce076e7cd37b9d83d27a735d9',
    'HodgeTurn2ACM.cert_nonfermat_z2xz8_strictly_nonweil_eightfold': '3ba8f35ab47e4bf1a73e9fb6f6fd7ebc4e5d0bedded6c1e95a19ad89624406b3',
    'HodgeTurn2ACM.cert_nonfermat_z3xz6_strictly_nonweil_ninefold': 'a3d7bb3cd5e6d714aa792090d1c210a587ed28b0152df97401ac0c96170a4584',
    'HodgeTurn2ACM.cert_nonfermat_z4xz4_strictly_nonweil_eightfold': '2089aedc83982d03c6eeef031bdb7f1a628e2e6909877dd5edaf14c4e10177b2',
    'HodgeTurn2ACM.cert_nonfermat_z8_stably_nondegenerate': '9daf7c548603a589fb39a60f4051199d9a1490e6674bc12cfea766ac972122e2',
    'HodgeTurn2ACM.elem_abelian_Z2_pow4_all_balanced_imprimitive': 'fab87a6d578a66c3d5a4b13355e33c1dfd9d03d119dae1a24ef1470b745adc08',
    'HodgeTurn2ACM.fermat_5smooth_gt12_hits_minimal_barrier': '2046ae880c3aa7b25263a1757db5f739fb29d1e643f4bfef03d67e02093379de',
    'HodgeTurn2ACM.finSum_add': '7cbc014e0c6dc1333287ad4617108af82ef84c3cd85020fa27472eb26ba97679',
    'HodgeTurn2ACM.finSum_congr': 'c4d44fdb331540ac30268372f6f4eba1efb3dbcef1488f35f361306c5db7752b',
    'HodgeTurn2ACM.finSum_delta': 'b9485010f018d366ff9ab35a9fa44a17645099473aac2b2f467e9032939bca38',
    'HodgeTurn2ACM.finSum_mul_left': '3ea670022bded05e5d225d6cded8f9127fcb80efdf024b7d6ce83b68acd43f70',
    'HodgeTurn2ACM.finSum_mul_right': '2d60936046c020f90ce19ca061521cb794be94be587c0d768ab0a2ff0f19c60b',
    'HodgeTurn2ACM.finSum_succ_zero_head': '8f57e28416dc64200acfe33baeff889fe71e22bd29ec0594b9471393546154d6',
    'HodgeTurn2ACM.finSum_swap': 'eeb04cbf010c69d6121dc2117e62e7bcc09dc92acc453999f772bba24e091d5b',
    'HodgeTurn2ACM.finSum_zero': 'f14dff979bfc7ad89a5a81a780ef2340cc32e2a3c4b969339d36b58e63c4e025',
    'HodgeTurn2ACM.isScaledLeftInv_of_check': '469bfac02612693f87049300a403f9db12868316e3a1ff2b3c00c150205c13c1',
    'HodgeTurn2ACM.kernelVec_of_check': '6d76b4e16c00d6fcc8b9dff877bb65cfcf1dbadf24a13305ef44e129cd7e81b7',
    'HodgeTurn2ACM.matVec_assoc': 'db9232d01da110fd79414561deee176bec111d5b4f8afbe05666dc21995a0a91',
    'HodgeTurn2ACM.pm1_mul_mod2': 'fc538ffb05a0a513aa0385fba6356e70faa3409228df2a89aa7825b8a8c749c1',
    'HodgeTurn2ACM.pohlmann_ribet_MT_rank_g_plus_1_of_Hg_rank_g': '5dfa081ef62af7f165a14fca419683aabf1207ac901ff4426479981b3ac7fcce',
    'HodgeTurn2ACM.pohlmann_ribet_MT_scaled_left_inv': 'c668053ec91065df8fc3fc88ce4030879851f5113f81160c23a7b5a3bae65427',
    'HodgeTurn2ACM.pohlmann_ribet_degeneracy_witness_sound': '8b9736e8cda48135941281ca135dd9ef4f643c8856d35ded50c362ecb76186a7',
    'HodgeTurn2ACM.pohlmann_ribet_even_l1_of_pm1_kernel': '73b6bc21806222f29b1b24b196cd71919f64cd0dab573aadb95ccec16f69c2af',
    'HodgeTurn2ACM.pohlmann_ribet_kernel_trivial_of_scaled_left_inv': '5f71c05fcea7a6195cbf3a2dbe86595176530eaa16005b13b422ec849da6fc9a',
    'HodgeTurn2ACM.weil_quad_character_kernel_law': 'ab886984393d0cd4a5855a8fb5651c21b1773bc0afee8b8106e38ae0504f5d88',
    'HodgeTurn2BDelsarte.cert_k4_obstruction_m44_M176': '348e44c449e26ab51f3dd524d3d37dd366e012c424815a80face5073de3cc3c1',
    'HodgeTurn2BDelsarte.cert_k4_obstruction_m52_M208': '66df80efe0409efe2eab20e1c610f635016da7007a390a9af3bcd7a2121d35a0',
    'HodgeTurn2BDelsarte.cert_length8_quadranomial_and_cm4_reductions': '1814b285839e454f91f48a986457c93c069ec0be94798ed653e6d1f123c3bbe1',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m108_chain4_d4': '93a60d53d3aade546e80ee8383a58c67657c5d13fa3bbac63f5ab3fabeae1b78',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m110_chain2_d11': 'b2689d360b58d33e60ca04222d91b90a6a3c3828771bae4efb04d981f38ecb8d',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m120_loop2_d12': 'f8b2d417f6b1e0488029b8d7506a9fc95807d7d0eb010069f867d534003cec9b',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m150_chain3_d6': 'de4e8802448816ecbe92b6fed2c54488cc69fc8c34f00f01a6bdd5be0be5d9b9',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m72_chain2_d9': 'ec1fff391f67c4b8775a3fa4c067569cab85a74614cc1b65de99707a3eb8461b',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m80_chain3_d5': '03982442660639733628aad1b6b4a48a24f6cc3913adcef02478d8bf3bfbd183',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m80_loop2_d10': '3e3ea44360fcecb20c6af0e2e579b326b876b33eea04e6ebb8eae647c2f5fcab',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m80_loop4_d4': 'a7bd2dc59589a94125bf79485b153af9d54bd69196bf1403c68c3264d9180544',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m90_chain2_d10': '2ea43fb8aa545bdfaabf97c11d626bd4c0050e517d05c5da4a337e537387ed20',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m96_chain6_d3': '5ca406db14917b88bb1eb97b1a5f75030ea35e988a7d7bddc4941346d8e4c4d5',
    'HodgeTurn2BDelsarte.checkFullUnimodularCert_of_parts': 'b26ed58d2b2db1ff69827bb556fc5c3d864b32b422bf31bd0dd728a96f1d21bd',
    'HodgeTurn2BDelsarte.chi4_congr': '646e69a7b77ed1f82019f1a1d61a8296f6c2f0a54d34b905d9ef1f3ee2236db6',
    'HodgeTurn2BDelsarte.dyadic3_annihilates_2dist_all_p': 'aaa69c51e4dfa6eef39ca0b0bf1b2b5d51d971155bebdce8df0fc06fe91b6f7b',
    'HodgeTurn2BDelsarte.hodge_cert_m108_len4_verified': '569b52f2dfe01a0096b59ea446910bbdddd0749a2111e81253805bfc90e0cd35',
    'HodgeTurn2BDelsarte.hodge_cert_m110_len6_verified': '5f6d4d0f37eadc94fb2f117ab55cd13d2e6152738881daec672aa4f350097bc0',
    'HodgeTurn2BDelsarte.hodge_cert_m114_len6_verified': 'f0dc3a8896bf3e7d970fe0058fbf2b15c5ad68983eacdfde99cbb31bf9d2aa7a',
    'HodgeTurn2BDelsarte.hodge_cert_m120_len6_verified': 'dfad3d223ac45fbfd7de66888e94ef341f274864cb2c383b41b8358101e6ded1',
    'HodgeTurn2BDelsarte.hodge_cert_m135_len6_verified': '5f808f3ef6528504b216379fc33a7c953560738131833e0a4c65211a4c2ec1c7',
    'HodgeTurn2BDelsarte.hodge_cert_m144_len4_verified': 'ddfab3851ab69bff13f69a877ad52486ba3a119051873f2a30f4ad487b62b0ce',
    'HodgeTurn2BDelsarte.hodge_cert_m150_len6_verified': 'e68e71dd92ad0c47e1ce517d78ab02b1260ea74b606ce807f299d21110390166',
    'HodgeTurn2BDelsarte.proper_divisor_pullback_annihilates_psi4': '038f5e2d214c9be3a0ddc0750f8dfe6c8cb38dbb29286fe5c2fed5b6855eb91d',
    'HodgeTurn2BDelsarte.psi4K4Int_annihilates_2dist_all_p': '507c8f699d2c3d318f772351367a2cc022613d2d5286a7b7d358ce109d48c28c',
    'HodgeTurn2BDelsarte.psi4K4Int_even_mod8_congruence': 'dc4ed7981e33bf4ff2fd697d8463c59b65c87988aa3a3be8fc3635f91b6f57bc',
    'HodgeTurn2BDelsarte.psi4K4Int_on_lift4': 'ddede1e96fac435e6c9eaa9e9e94b61f6e99b21fc7c6f36be518ab7f389276cd',
}

PINNED_LEAN_HELPER_DEF_SHA256: dict[str, str] = {
    'HodgeAllFermatLane.A_klein65': '643024fb5c3c8ab5b6377031907f46ba569e3974dfc16d7b814b2b715d01454a',
    'HodgeAllFermatLane.A_klein80': '0c7eaad5bf0550dcd8469ef53efdc8a522b8c32e5245af62928701c655acdc69',
    'HodgeAllFermatLane.A_weighted44': '3ea570035a64faa29a340d74e2733d727518b9cc9c94a206cef99ad59a384150',
    'HodgeAllFermatLane.A_weighted51': 'd6d8ee4e0f27aa675d0dfce362f4ea9d3e39e1a9424aeb708fb19ea13653f087',
    'HodgeAllFermatLane.A_weighted52': '2d05f3bb3d32b58c98396efdcbe2061fe84f2e44566db9c28bbd3ab7f808fadb',
    'HodgeAllFermatLane.B_klein65': 'c35461333331ee684a3e80bbaba3c6d50e285b55c52867bb4e401aba65d90787',
    'HodgeAllFermatLane.B_klein80': '62f6e651ec053a02a6d297192f1c3145f90cd3f7651dd74da76e1ec6694a2f84',
    'HodgeAllFermatLane.B_weighted44': '5d68334f07b85a6d5c9dbe4514c2d8e95f45139c199c59e6e3fd3e61707f77e7',
    'HodgeAllFermatLane.B_weighted51': 'dbd6c5f8f6309a1b85ae51be9777d6266f45d90be0c26ab7bde2ce469171cf3a',
    'HodgeAllFermatLane.B_weighted52': '948a0fb439266ecf32ac3124c8926541f8a76664e02f45e438a1d1209e833375',
    'HodgeAllFermatLane.R_cm21_simple': '0bb81eb1305c0a5a9e69cb9c4df7d54e2b8363d231261ead6a1fc8fc443fd1ad',
    'HodgeAllFermatLane.R_cm7': '1e989f2a2abc079876c5b4382aafde22959f5cc07b77e90b751f4092f4a8abc0',
    'HodgeAllFermatLane.allNonNeg': '53a082a52fb271f0ffe846fa085dfb0e4cbda991170d056e004424b0dc62d071',
    'HodgeAllFermatLane.checkDelsarteTarget': 'c08675dba295cf0f0e92aa333b48aaf355534ee4e26f64295113c063365b22fe',
    'HodgeAllFermatLane.checkRowSumsWeighted': 'f904d672ef7809ec9879e97d34c806deb403d531dd8e6680d542cf2551a5234e',
    'HodgeAllFermatLane.checkRowSumsWeighted.match_1': '82e2a69aaf444e5231a2e749f059712c72620f2d8df7793c5c0833e9139eef96',
    'HodgeAllFermatLane.chi3': '8460df2a197ba6e4a1573f7d3b5e0ca847bed50a93bc7436654e3ec24d3a0d3f',
    'HodgeAllFermatLane.chi4': '0c649d177fd29c42432e2679a89c4830206c37fb819f958b5dbef7ef5320ceb6',
    'HodgeAllFermatLane.cmSign': '4ea4b498d624c24851da24cbae6b7f375e62334da9dbd5ce5aeb74e96816f1b3',
    'HodgeAllFermatLane.det2': '407256433102a0be03192d2a792dc0e78614573a6a4c2ec49c53f1639d9b96c4',
    'HodgeAllFermatLane.det3': 'e331826daaced6efca061d02dd6c9af806a9443f5538c050ee7e38492dce2196',
    'HodgeAllFermatLane.dotInt': 'e8ca9867a52f0d0caa9cdde04fcd01fce729737724f086a2405ac259e9cc529a',
    'HodgeAllFermatLane.dotInt._f': '7033599bd85cccdb1d63ad32661845acb2aa37206593196d3bf4f552966e622b',
    'HodgeAllFermatLane.dotInt.match_1': 'bdd550c17590e15c299f66e9d1e7967f19cc0f7fa0ffd02546d988e588a1496e',
    'HodgeAllFermatLane.getCol': 'd7ca765d95b8b0d2be39465a561e5f3002d6745048614411161226c99890034a',
    'HodgeAllFermatLane.listSumChi3': 'ad8d4a5a3013c8cb5bf134540aef1260d589138d8950cbce25cf3286821c68fc',
    'HodgeAllFermatLane.listSumChi3._f': '37f841c7dd5f8faab7708eb4ff53a254f1b326978df9286aa0a58155bf09f131',
    'HodgeAllFermatLane.listSumChi4': '7396e97b6fb1160615349f8cff553e1479c2cf693c195a6922fe9b60fcfef57c',
    'HodgeAllFermatLane.listSumChi4._f': 'caa3e20b1679f7242fea206bef476948017c22f5a8a3891c5aafad3ab494a9c6',
    'HodgeAllFermatLane.listSumChi4.match_1': '70216dd4de3e3443178c7ee4a55282b6e4c333031d3082096867d62513363f52',
    'HodgeAllFermatLane.matMul': 'b4c059abac3c2e445dd3fb2a062d64c067c9c6986d82243fa75f9a0253c800cf',
    'HodgeAllFermatLane.matMul.match_1': '6917c10dfeb21bdc81e6e37acf91b95ff3b1bad27febfe0b0dc69e85fe2441b4',
    'HodgeAllFermatLane.matVecMul': '9c35a9634ebc48248f98cf0aded1d9bb849d451badbfa573eb149eeaa52487c6',
    'HodgeAllFermatLane.psi4K3': '9014b86a8ead9bfb54d14a5b69d4fee0210bf6c9fab9fea1ecd94b108c7870ef',
    'HodgeAllFermatLane.sumChi3Prog': 'e0e0b4296be2a6e38cc47c47c47dd12976354264dd6b123a70653d2fc6300893',
    'HodgeAllFermatLane.sumChi3Prog._f': 'be0b4c4559410edb4fbe94ac6b8117e056fcd4219d06100b5a5039ec413a2c83',
    'HodgeAllFermatLane.sumChi4Prog': '5be7eb3199bed288477f5fb4f5bbfbbf2d024f556abfd4f5e40b11b140746372',
    'HodgeAllFermatLane.sumChi4Prog._f': 'f470a35adb7f9b341534290303b2d474fe05485f7208e31ceeb4359be96dd9c0',
    'HodgeAllFermatLane.sumChi4Prog.match_1': 'b6c3767f5ae1ce6dadb97e2d8eab0d05586033282548b8a0964e2f9ec53eb499',
    'HodgeAllFermatLane.verifyDelsarteDomination': '871d398c4259fbacc8b06f7a75f5bc50af15d79e3c77b5e5ca1aab77bae18c2c',
    'HodgeFermatPhase01.addScaledVec': '87b66ec20fdb865becce7e76d979e70172a7549a9f879bef7720696533e47503',
    'HodgeFermatPhase01.addScaledVec._f': '0081a2a1d0715c94a0ca8582b17318ec82022dd92f296e9a7a46c262739ba90d',
    'HodgeFermatPhase01.allLt': 'd01b8aef8ca40b39a0d70b70cbfa5e0b6919931e7734612aa760f44b6a01fac7',
    'HodgeFermatPhase01.allLt._f': 'a1ce85371f674666f62f53c5b444d087d2007f40245887ebc5fa646d588f61de',
    'HodgeFermatPhase01.cert_m100_len6_C': '4286e4ec6ddb59f8ae3771660e99d1c7207f0199fb325c3b4d112229342f01a8',
    'HodgeFermatPhase01.cert_m100_len6_Ksat': 'b492bb530bb3d4a4a9121aaccfea4f7e95de4992d1729e933b645cdff765b181',
    'HodgeFermatPhase01.cert_m100_len6_Rsat': '602ecc88a28c61dee31a287f09986e70b1c4c8899899471e7b0ca072094f5803',
    'HodgeFermatPhase01.cert_m100_len6_minorCols': '02fb99a40bb0ea78137aac2879991563969160b9ff0c7f39786785496f4f11a4',
    'HodgeFermatPhase01.cert_m100_len6_minorRows': '62754606a2a2d81aef3d661f5fb970f6337357fb764c83e06a7a38de9389601c',
    'HodgeFermatPhase01.cert_m100_len6_scaledInv': '54ebbed8c58c72ad5c5df8beb18c3ab04c4fe8cb0242d4e0c3a9e883e9734a06',
    'HodgeFermatPhase01.cert_m100_len6_tuples': '3b37f7e436ecd425ee50579b9d7308534a8aba78c685b0c402707f3395f9485a',
    'HodgeFermatPhase01.cert_m35_lift2_C': '2a6f49ce04be36334652a86446c32641f33635bf0b6c4a199098e3ea5318fc30',
    'HodgeFermatPhase01.cert_m35_lift2_Ksat': '747385d03107d15f2922527c6f3d313d4a4f014f39750ab4fdc9b0326ef4db07',
    'HodgeFermatPhase01.cert_m35_lift2_Rsat': 'af6cb3a192c84d78cffb29b00c8001d54db8c307206ab6c3c4f1c8cee16fe300',
    'HodgeFermatPhase01.cert_m35_lift2_minorCols': '9b327625ece945f706034b85d7e7dfd1c80836c82e96667c671b2791860d196b',
    'HodgeFermatPhase01.cert_m35_lift2_minorRows': 'f69c2f3666bc9e3c1d703c4abe6840d3611f56a8dfbdb4c574b7bd3379bc419e',
    'HodgeFermatPhase01.cert_m35_lift2_scaledInv': '3cd368a32077f234ab5ee34ed43a07fa421c1b9f46be774d9fb65301009ce33d',
    'HodgeFermatPhase01.cert_m35_lift2_tuples': 'c500d59bee1e92b95fdb8a36d587c1ac02c75ae138313bdf1b938afbfc2ab86e',
    'HodgeFermatPhase01.cert_m66_len4_C': '61dea55edf993fb9e6e4571aacd370c98a4123631c04994441e8a82858058d1d',
    'HodgeFermatPhase01.cert_m66_len4_Ksat': 'a1b6d3e815ea174efcc9208002378c728ea2dd07358985e5188bbe8fb3b341e4',
    'HodgeFermatPhase01.cert_m66_len4_Rsat': '114b0f5cb4d47a7f660d82ddd7affeb12576a79d760d38cb7d1bfbb3a3165109',
    'HodgeFermatPhase01.cert_m66_len4_minorCols': 'f5fca634c368adbdbfe67b3858e25b88588490650f84f42d32b024149b759180',
    'HodgeFermatPhase01.cert_m66_len4_minorRows': 'ebc7cd36cb510d3ea6c12121da6357daa4f8e82a1116b6185c696f422b85cdc5',
    'HodgeFermatPhase01.cert_m66_len4_scaledInv': '7aede781da0a8f245b635148fb3595ad171a8884b190e8ad1262459e5fdff600',
    'HodgeFermatPhase01.cert_m66_len4_tuples': '0f54e9c4d3517d596097d439a433da0dba0109ec053ce962ad75d96be61b7509',
    'HodgeFermatPhase01.cert_m70_len6_C': 'b9bbffd5e68f4c73c5aed65bbd5d25e9b4bb9c97d182ae4afe767d4f9c6f73e4',
    'HodgeFermatPhase01.cert_m70_len6_Ksat': 'dbc9b27fabfac65d649bf8c0f02ebf9d03b06fc8c373472ddb173cf14f73a3b0',
    'HodgeFermatPhase01.cert_m70_len6_Rsat': '9324ed2f495da7170db138193d187f5492e2d0fee7f9278df1358093ad443038',
    'HodgeFermatPhase01.cert_m70_len6_minorCols': '64a4adc500bedcb8c886f68151a0c1ceedefbe9b34b28aaf71c9cb6b21a7d18b',
    'HodgeFermatPhase01.cert_m70_len6_minorRows': '147bec225877e7a767019e54c1d373cbdd4212dbf5ef7ee35fa9ba707e0f5e82',
    'HodgeFermatPhase01.cert_m70_len6_scaledInv': '4748123a7a005f46ca1ffba2cee3839f62ff4f6c6e48e87226b723daeb885ec3',
    'HodgeFermatPhase01.cert_m70_len6_tuples': 'c0094f12be018b79d1cbd32a46eccdd64b7aca6483524c4719f805ef0d75cfe5',
    'HodgeFermatPhase01.cert_m72_len4_C': 'f3d7827858f14614bc5cf4a2ee1e32ae77a95e360f7d4c1de39e0d2847932bb3',
    'HodgeFermatPhase01.cert_m72_len4_Ksat': '0f1ad89d9702e08300d738c3385b4d9d927a210d7a8e81b02e403dc9f9c2a731',
    'HodgeFermatPhase01.cert_m72_len4_Rsat': '3a876331a5803fe129dde2920b7a0e5dab477eb0291d36b46e175a03a46921aa',
    'HodgeFermatPhase01.cert_m72_len4_minorCols': '56d0a544797f31e8c115f019cc0e68e11a633ed17c5a27d2c035f400dd04c22b',
    'HodgeFermatPhase01.cert_m72_len4_minorRows': 'e80b3b5ec676b2a46980f20bf9493a910c954eec85e0733422082def021dfd07',
    'HodgeFermatPhase01.cert_m72_len4_scaledInv': '3130adbc543bbfb1c508b8b4d10b7ae9f482fc06c7953f9bae37881b05c2d390',
    'HodgeFermatPhase01.cert_m72_len4_tuples': '1246209035efca02b5ca65372eaae1c3d268893491bb07b0f14778a46edee7ef',
    'HodgeFermatPhase01.cert_m75_len6_C': 'ca093253e57d76c8f243d6e7001e2c6a1994b7ebaeb35679d15a6e6edbe195fe',
    'HodgeFermatPhase01.cert_m75_len6_Ksat': 'f016f69e26627c27f3b0ff71e477b37d128afafb66fbd27d79e7ee7ba0eba311',
    'HodgeFermatPhase01.cert_m75_len6_Rsat': '4fc27a6c16e6a56bb09895e4ce0e565896dcdebe3a9f7b47a7916f12f512185d',
    'HodgeFermatPhase01.cert_m75_len6_minorCols': '22a2239a68e13ec89ad18a6f2eb3946ad20931a5c47f97f1908cec105c0a5b2e',
    'HodgeFermatPhase01.cert_m75_len6_minorRows': '3974624dce25bd60c85448382c037fd1a261b090691b192a3435620388184105',
    'HodgeFermatPhase01.cert_m75_len6_scaledInv': '52d151539308b55439226324b6dca690f49fca7ed56111ebb1242b06ce9bdfff',
    'HodgeFermatPhase01.cert_m75_len6_tuples': '8277e8ac8aa110c9759b48ba56bd111995155688da86c1efa537b22c6b832e8a',
    'HodgeFermatPhase01.cert_m78_len4_C': 'b394d99b2d5353255c619b331e52282f3b0acd10d4451388ae7b981bc19b7bad',
    'HodgeFermatPhase01.cert_m78_len4_Ksat': '446d18b271abd7be063b8fa7e7cc98ae57d99ba33811770a4fc9ef0eeb3473bc',
    'HodgeFermatPhase01.cert_m78_len4_Rsat': '898254e38e40d8727c9e2766478b7ad9e5fba407e09f1d70dc790c2fc96b75e4',
    'HodgeFermatPhase01.cert_m78_len4_minorCols': 'f44fb149cb9c29ff0e8b769877cf711b3b6f6958798ec91a5dc78f1b41d07d0c',
    'HodgeFermatPhase01.cert_m78_len4_minorRows': 'd84e4261e63177bbbde512c7aa91dcd000c6942486b681da34325fa164e665f7',
    'HodgeFermatPhase01.cert_m78_len4_scaledInv': '473b4f6088dd68ec5a1479ceedd974c2635cc84981a2156e52bacf6745de04ea',
    'HodgeFermatPhase01.cert_m78_len4_tuples': 'bf3b54b129212592ffc17195a7f11921ae53e6da5df5c36e8deca12791cc2a99',
    'HodgeFermatPhase01.cert_m80_len6_C': '998a8118e9cdaf3ef74c9de38a9f3d1e31cd5ec3016aee9bdaf1a9dea3a1206a',
    'HodgeFermatPhase01.cert_m80_len6_Ksat': 'b2ffef6d005e5f39478d5c85acdb763aed0c33da1b900ea3738fac1582f3ff3b',
    'HodgeFermatPhase01.cert_m80_len6_Rsat': '385c3387f81fd0c82a40d96cf0a70b12c5cf9f793ada4ac3b6c3dc386c65b389',
    'HodgeFermatPhase01.cert_m80_len6_minorCols': '0e3f7696bf177dbe1eacc6648e6171d1b52a6a228e51fd99c2dd827d3cfbc164',
    'HodgeFermatPhase01.cert_m80_len6_minorRows': 'f07dfd7e329bbbdb443051ac666d108d1fefbdadb29fa0b2eea8cf500239433b',
    'HodgeFermatPhase01.cert_m80_len6_scaledInv': '67e1dcf094fabceb92a2b0035f1672455b718a0608e81230c118b6d256894cec',
    'HodgeFermatPhase01.cert_m80_len6_tuples': 'aa11855bed142174110d17cdd41761ac3d1c8e2bdd271978fe98e3fe5bee7c7f',
    'HodgeFermatPhase01.cert_m84_len4_C': '6dc844933cce386fa5b66de8602f7a9e27c0b216e8c7009c4d90643f10aea930',
    'HodgeFermatPhase01.cert_m84_len4_Ksat': 'c81b3e19c573335cd9bfd4cd27506b14b03c6d4e742b41685a334faa85109cf5',
    'HodgeFermatPhase01.cert_m84_len4_Rsat': 'cafbec02d79baeb05e63e2eeca5e22641c3ab4f1e8e3b3d1e9d1712f99e5874d',
    'HodgeFermatPhase01.cert_m84_len4_minorCols': '1db4f3de524f823e4bb588bc1d6d25a5d2d53bd6a4f582e95134a9bff15947f9',
    'HodgeFermatPhase01.cert_m84_len4_minorRows': '03fa0578e6d91a5a4b4e8060367048dc200ec0d787d3688566cf329e045ab75a',
    'HodgeFermatPhase01.cert_m84_len4_scaledInv': '863b9c687b7525c60b8fe17e82a398522288a31092edeaa1f79f021a6c42b140',
    'HodgeFermatPhase01.cert_m84_len4_tuples': '5a5e27ed7beaed299512f0dedde6b649d18fc4b31493dc522ffe9e46b38bd2e5',
    'HodgeFermatPhase01.cert_m90_len6_C': '8e62f84d1dfeb8d51a58e1146cfed211ae5e96c22ee0812af3a4255e9b5ba4e3',
    'HodgeFermatPhase01.cert_m90_len6_Ksat': 'c7c5fe0d28679543135212136d4739381fbcd7d524e8f0179f2b13432d73a969',
    'HodgeFermatPhase01.cert_m90_len6_Rsat': 'd47272eeee3e910185bf37e10c7b72cdfb728c3ca552397a4c3318674a0479d7',
    'HodgeFermatPhase01.cert_m90_len6_minorCols': 'e02d9441567ce151cf3e7f039bc44a1463930a3318e808d9e0463c579f1251ee',
    'HodgeFermatPhase01.cert_m90_len6_minorRows': 'a7ac664232c5b859d043536db0994b42d2efff69a552c8c26f54c923aee24056',
    'HodgeFermatPhase01.cert_m90_len6_scaledInv': '1ef169bb58ce23cd70786cef7001a5732952611fc87104cbe1210bf1ba64732a',
    'HodgeFermatPhase01.cert_m90_len6_tuples': '0f22842e5a843db31b9e40e6e524c08e37cbae1fa52d5d168770661c95b12489',
    'HodgeFermatPhase01.cert_m96_len4_C': '1d3cc270b1e69f2b78857af92171e5c5b43d739abff55eecaf0025e188c4abba',
    'HodgeFermatPhase01.cert_m96_len4_Ksat': '293e8f57e4d3f87fbb45a94935c124863deb3aad45d8025c28148791df722e70',
    'HodgeFermatPhase01.cert_m96_len4_Rsat': '5b9ef9a277a590a26d038ddb25110a4319d1bbd0bd1a701d0c257a300d606f8d',
    'HodgeFermatPhase01.cert_m96_len4_minorCols': '6b04b0846acd0543d1ccc5d3ad4966f05310e9d431426e63ffd66fa8a6fe4d13',
    'HodgeFermatPhase01.cert_m96_len4_minorRows': '0ac8f79f8676f1ba39cf037778f635c424a94ca69b887768a5d61f0949a88d6b',
    'HodgeFermatPhase01.cert_m96_len4_scaledInv': '130d1bae9193f54bac01b8a98b66e36896bad4e508921cb489564f697e0f5799',
    'HodgeFermatPhase01.cert_m96_len4_tuples': 'b5852f5ec7de02d7baf93fc96ab1758cbb3fde11191c948732af12e1916763f4',
    'HodgeFermatPhase01.checkFullUnimodularCert': '464f4795d32fb2faed5a860dd51fbb97907af2caaa0c2cac718cff27e96b74f6',
    'HodgeFermatPhase01.checkMatMulEq': 'b6f9c5fd28aab9af49082fb1dc85ce56877ef4f248da93d47181c599655b687b',
    'HodgeFermatPhase01.checkMatMulEq.go': 'c48d9f1a08a575f2a2b0d8a3133dac00b5a3745e01f14514c1a810b280053bc0',
    'HodgeFermatPhase01.checkMatMulEq.go._f': '9c1379181cb9fd0b094ea792255788b348bb9d0c4f6299ec74ecb7b40bb0d626',
    'HodgeFermatPhase01.checkMatMulEq.go._sparseCasesOn_1': '852d029646cdcd484890b95865e92c7284a8fbf1b6195504c6b7321cc00c0a52',
    'HodgeFermatPhase01.checkMatMulEq.go._sparseCasesOn_2': 'f7d00f788ca75e95d6a372876381e3c38e8f3aa9bbbcdcbcc8878719149047e0',
    'HodgeFermatPhase01.checkMatMulEq.go.match_1': '340ada774a5cf3ec7f99e35dca33da036f22ffff18d578a5b6f7bd08d76e4c04',
    'HodgeFermatPhase01.checkMatMulId': '33934f74055ff8faaabd146f7bef54da26615e2a14fa2136dc6733817d3655ce',
    'HodgeFermatPhase01.checkMatMulTransposeZero': '45f3802e3f5a5f15b4d91ad555464a2290f48111a31d194f66ccb24a8e5f9cf3',
    'HodgeFermatPhase01.checkMinorScaledInv': '1323826fd3ed50ef0db0d676ac0fce75a4e884965195fa9e0d4cdee9c6695081',
    'HodgeFermatPhase01.checkRowsDotId': 'cfbb4c0d6b9d570491df981d84d2290de28154d8e66c023223ff928c7bc591f8',
    'HodgeFermatPhase01.checkRowsDotId.goA': 'bcf425fabdd20d9a152c5addb316c6a030cb51877eac50ae478577d257f7996e',
    'HodgeFermatPhase01.checkRowsDotId.goA._f': 'af271bcada432c494928b8e3767c529d5774e9a9389bdfad8543648ca4c229d6',
    'HodgeFermatPhase01.checkRowsDotId.goA.goB': 'c89bdf8a3d072a7eca90e77c865cc184a8913be7660afe67f416152b57c1d289',
    'HodgeFermatPhase01.checkRowsDotId.goA.goB._f': '68cb6ea0fc2087df5ad0ea40f9f4e3b09d05c8239c6632422085f7f0b329c678',
    'HodgeFermatPhase01.checkRowsDotId.goA.goB.match_1': '4d2fc3066b4f3410cd94f75cd126f5b138c31d2ac5ea0fae4b2b9a69adb0f59a',
    'HodgeFermatPhase01.dotList': 'e443afd844e69b9cad130db8325e7e3a2a96458b24d989052420e9d919237c63',
    'HodgeFermatPhase01.dotList._f': 'cc3037acb9533ab53578c792449559123c3e8236f04edd891ed8ebd3d7ba71e7',
    'HodgeFermatPhase01.dotList.match_1': '44fb240d8045de47beff71343596bd282962967bc1a4643f964d5200e6a3c818',
    'HodgeFermatPhase01.isHodgeTuple': 'a93b0b387c15398b39e5b63a68ff7e901347195fde29f2f635ce0b5ec2fa6f68',
    'HodgeFermatPhase01.liftRow': '3d9fa4236f07341d9f8ff6aee1b4d198c012f6b01fffc496281bff24bb09e59e',
    'HodgeFermatPhase01.linCombRows': 'f334dafbac86e8ce1602f4467069cebe9be5bc675ce9f0afa2e6485787fd960d',
    'HodgeFermatPhase01.linCombRows._f': '256f2bef02eb0f069f16868cb53ca655c501435c6be9f75620f5bdc626c1594b',
    'HodgeFermatPhase01.linCombRows.match_1': '7c4b5cc947780da1b269b7c478902c09df36fce85535e9ad7cd1dde68d35b3b7',
    'HodgeFermatPhase01.shiodaEntry': '84ba458d75dd9aa3ef19d788c622c46889b41fde1e6bd2ce28cfbb59b950a8aa',
    'HodgeFermatPhase01.shiodaMatrix': '0aa15e6e8eef4a3fb86bdac2bf72ca3b975fc9b1b4f94f442563192dfcc58751',
    'HodgeFermatPhase01.sumAW': '51d307bdeba60b158944cc9042376ffc92c415b8ff9dd53a5836822677676439',
    'HodgeFermatPhase01.sumAW._f': '460d88acb03008b377afc896dc7e598604b91150a7c45c1bf0eafb4efb459e72',
    'HodgeFermatPhase01.sumShiodaT1': 'e035d43c28c986e0223c450625b2074a718ae8eaab3b0c504250c3027eb5a5a3',
    'HodgeFermatPhase01.sumShiodaT1._f': 'fa04b45b426c711f04ac39fa4eca7b0d9d43d6de6b0142f3049024b28e2511b8',
    'HodgeFermatPhase01.sumW': '8e7d00804a411332ca61669537d8f19afe8f41310d46ba070b19ac20ada3bd94',
    'HodgeFermatPhase01.sumW._f': '6223857dea55232d0ff3b2dc1c489c53bc4b070facf95971dbfdf96d98be9eba',
    'HodgeFermatPhase01.sumW.match_1': '090087fe92ac7f6fe06f32f5d68e75546f99e715e0cc8fa830ebba495cad816d',
    'HodgeFermatPhase01.transposeMat': '9d1706b0ded89cdc85af0232b8abb7a916adc18b5d9e3d46c9c0992b9f7a7f9e',
    'HodgeFermatPhase01.transposeMat._f': 'bb120e921026de2eb0c4b4b9c11c51edc241571b01c08e5264c0c46b1728daea',
    'HodgeFermatPhase01.transposeMat.match_1': 'e51469d80a9574f818b0bd8576db1d2dd724eade43da7b61aeecd638a29fb049',
    'HodgeFermatPhase01.tupleToSignedRow': 'a0a33fb88402f561651a98cacc7f94543865592c0d6186e2dd8a4ce9d052cc2f',
    'HodgeFermatPhase01.unitsHalfList': 'f1a779f6639fe4b9e9cc68ad4406e1f09ac8af7ba62f5a6b66f9f64ff1a1dce8',
    'HodgeTurn2ACM.R_fermat_m27_nonweil_g9': 'df4141254d9b3ad3f3742209e2e36126e4dc45a8adab0452c79dcb84109dc376',
    'HodgeTurn2ACM.R_fermat_m28_weil_g6': '4a4daac9b2dd711258b48c7496c43f4362c5fec61ec3132412f714e9fcff629f',
    'HodgeTurn2ACM.R_fermat_m32_weil_g8': '675c1559bff92fe08dd93e844cf0467bc6f637ca5943ae7c6095ad61bd783531',
    'HodgeTurn2ACM.R_fermat_m35_codim2_g12': '07d04fd2700bc498885432f53474c69061f313d9baf497a76c5d583aa9855179',
    'HodgeTurn2ACM.R_fourfold_4A_cond19': '3d9a85274b690addb6f12272ec41f3c5f5b1dd75490a57a726d581976eb86922',
    'HodgeTurn2ACM.R_fourfold_4B_simple_A4': '16964ce8e32bf6a9f3812154f95e6e15ffc1fece764ba5249bc393ae263274dc',
    'HodgeTurn2ACM.R_z12_nd': '51108e5f51eb2c27aea9393741ad95ad52e519e24c9b6938ecd20a9c5cd302f1',
    'HodgeTurn2ACM.R_z16_nd': '996ec5216dcb0956e00292a97c952eadeead8b50a7811f287ff79504b7b6bb51',
    'HodgeTurn2ACM.R_z18_cyclic_nonweil_g9': '4ee87a4c3871bc3685f9e422f8d36cbff57f6f21bae62e6c57bd29cb5fba0829',
    'HodgeTurn2ACM.R_z2_3_nd': 'd192464a0bebd1be967bb719866565775e04c9c2aa660859afbca0928cd5b072',
    'HodgeTurn2ACM.R_z2_4_nd': 'b036871251a606f4744845da10972c77bcee44f6c0bf13af6a5f126085faa107',
    'HodgeTurn2ACM.R_z2xz12_nonweil_g12': '10710f1e1219a839df0f5ad81a2fee01a0b748fb45dfec3f9432cdb88520aad0',
    'HodgeTurn2ACM.R_z2xz2xz4_weil_g8': '5f1bac312c43787017555f71fbe190d90734dd49da37ad6e7aa8ed0ddb606e18',
    'HodgeTurn2ACM.R_z2xz4_c02_nd': 'c22224d6cdb7f6ffad4154dc29acb198987a267a91db2d6c20afad919b5d07e7',
    'HodgeTurn2ACM.R_z2xz4_c10_nd': 'b366df7815b008becdd28359abcfd436b378de34f425d029194c20714cc711a1',
    'HodgeTurn2ACM.R_z2xz6_weil_g6': 'ba6e3f1346918a1cd6e22b56f847862c0ddb8e12074057cb0256272b3973a3ee',
    'HodgeTurn2ACM.R_z2xz8_nonweil_g8': '7cca45eec12700a658bc91b0eaeb41de73968658c302a78b8eb287bf4285ee0f',
    'HodgeTurn2ACM.R_z3xz6_nonweil_g9': 'c7bb9f50fc69afd96bdd0d7175b61ff195044af38ed646283d1ef59f07bc955e',
    'HodgeTurn2ACM.R_z4xz4_nonweil_g8': 'd0bf3879948fde7df4cc2a13fc9cac59c14c01581bd9a692d2ff6e67f603e3bf',
    'HodgeTurn2ACM.R_z8_nd': 'b9fb6c431f1ab373880960a33be23ce07ca8c95ddc155170c33d4af982d55f26',
    'HodgeTurn2ACM.addZ2Z4_c02': '95750733187e52c14f614be155ae16b66bb82a8168dd5c33bd45cb2b36161b4c',
    'HodgeTurn2ACM.addZ2Z4_c02._proof_1': '1e907f3ce47e776fdcb6fb86a32502588001279db9654c9e0815bd07fac96150',
    'HodgeTurn2ACM.addZ2Z4_c02._proof_2': '53e6c01ceae889c75d4b3df77729e07ef5ce745b2ed7a671a4da4ab3494e3814',
    'HodgeTurn2ACM.addZ2Z4_c02._proof_3': '215073b4569fc221102e3db7304820605319bd7e956d0ddca01953b33394716d',
    'HodgeTurn2ACM.addZ2Z4_c02._proof_4': 'ae6ee1a638886d78f75339bdc8d755dc0a84227713e56d07ff2978131f8a1924',
    'HodgeTurn2ACM.addZ2Z4_c02._proof_5': '69e88f9c1b91d56d4d686daad5c0946140228ce7dd464ddbceb4bcee2b76d12c',
    'HodgeTurn2ACM.addZ2Z4_c02._proof_6': '94d04cc18c48244553081f15c6e8a326c302d5be3e08334f2aade019054decac',
    'HodgeTurn2ACM.addZ2Z4_c10': 'c3324f0c08e5ea8e5710cc2533ea27dc7cdbcb03857e9d68aedbcfc2db061698',
    'HodgeTurn2ACM.addZ2Z4_c10._proof_1': '66d133efcd90c63837be5b71d01a8e63c9664e222199865d468430cc48a05435',
    'HodgeTurn2ACM.addZ2_3': '949f28395430589754c80fa7d6b41518bd3ac8ae71d3cabc32e21c91b882c069',
    'HodgeTurn2ACM.addZ2_3._proof_1': 'd03a7299023ef444e87da1e4789ac5b5a167583df3b3e46a1ef787acb495ac31',
    'HodgeTurn2ACM.addZ2_3.match_1': '116dec21aced27493656e3f2d4466b09c075b161fbd5d5ba8c0a3f71dc3dba75',
    'HodgeTurn2ACM.addZ8': '5f5fa35f0eee30c6c95dfed1a0c839b8bd369949660d1cc8fd37d71ba5e066aa',
    'HodgeTurn2ACM.addZ8._proof_1': 'ff24e70b70bf06618b7a2afc7646595d2abe95cb349a77efa27cf2fab157f707',
    'HodgeTurn2ACM.addZ8._proof_2': '16bc01f311aa0828b9981d4a72c46d7287312068b98dcc9e4a55d5cb70cbd264',
    'HodgeTurn2ACM.bitAt8': 'a28e9289a6c835c72cef593c174eb14586ee149d816f3b97183faff5b06f0423',
    'HodgeTurn2ACM.bitSign': '978446da6a7902af0e931fad7fd7d5f8a79dd5a2f6ba000ebda5517cd6611ceb',
    'HodgeTurn2ACM.checkAllPrimNonDegG4': '213c4bc1e57c1db14354d494c2ae44f011bba02aa840a8b1ed356dbff78de2b7',
    'HodgeTurn2ACM.checkKernelVec': '7ed1c36feb0747c7bde2fcf62ea83b7b4b96d04da4e0b0bbfa249e72daea29d5',
    'HodgeTurn2ACM.checkScaledLeftInv': '4e97ebb6fa6a0cb0c514384f3f56e59db062afdf2049095ffed0760f4480e2f6',
    'HodgeTurn2ACM.det3': 'b7c81772b549949cd1a770a567b96f613461885616bde411b2100af0c52d82dc',
    'HodgeTurn2ACM.det4': '7a658846b3834f7dcfc1ad1fd66e0a34d33b835a385d5064e13775aeb745f339',
    'HodgeTurn2ACM.det4._proof_1': '386bb1ad94db1f914c21073ffd711fed8c86aaa6f72e4c81f496ff3e73198044',
    'HodgeTurn2ACM.finSum': '51615a6ff0e9c574afe4a2a5f7c29f5fbeb723465d63610d7a4a875dd1e8e975',
    'HodgeTurn2ACM.finSum._f': '5af8849614ac690093b82444d718e0b2ed81df0822d3863a5e918228b6c7b76a',
    'HodgeTurn2ACM.finSum.match_1': '5fd2a22dcacc2a8087f676b9d02e48b0a8106985f1c2edad315c89be60f479e4',
    'HodgeTurn2ACM.hasPeriodOrAntiPeriodF2_3': 'fdbdc6caead4d4e4b1ecece27514540520d901e2938df0b220188e039470b00e',
    'HodgeTurn2ACM.isPrimitiveG4': 'aee48179029fa8f2dcf566b6f05d72261d5758018866fbd26f29e1c68c91c8da',
    'HodgeTurn2ACM.isPrimitiveG4.match_1': 'eb7e50c105926d0f6ac0f3763fa4cc456886db7975f68b60155b56ca90b0843a',
    'HodgeTurn2ACM.isScaledLeftInv': 'a814316fcb7be7ad2493dca6d1e3dfdfad91384b3e3ec787667dd4b0f1f599b7',
    'HodgeTurn2ACM.l1Norm': '8bb3931f252fd3b77a5ef165e7e450575f7b9b9d08c385e7a1d8fc6707e0a8de',
    'HodgeTurn2ACM.matMul': '7c53fbe1477f507dde0853e35d5583311efaad9eb89b6d417d8fbf9d011263c9',
    'HodgeTurn2ACM.matOfList': 'f99e99eba48c56f3ea86dff1ed21c3e1eef29705dd070429d0b3c2bd372360d9',
    'HodgeTurn2ACM.matVec': '695b63c99434daa530a57e7cfa35a583934d060220590ce212c306cc130c020b',
    'HodgeTurn2ACM.maxAbsLeOne': '09bf1416e850053b40324fcabd4bc55465c0af13b4aee958b6cca89239f3c930',
    'HodgeTurn2ACM.mtAugment': '6fbaf3725bd3352f29e1c3dacc28e3ab264c3e678ef8e245ce1ba485dc0b444c',
    'HodgeTurn2ACM.mtAugment.match_1': '45e146b82045dc0d57361eb119d3a9ae85b281f294c39d767064e84742fd3325',
    'HodgeTurn2ACM.mtAugmentInv': '41b601df6bc3bef123d99b57d45630c81dbc5285bcd4cf81084ad948a9b76047',
    'HodgeTurn2ACM.popcount8': '7b44a01ba7f3b8ab1888e2aff4dd6d24c8ae3c9b5a30e223f3beb962f687b35b',
    'HodgeTurn2ACM.subMat': '49680a286d8a8072f7bb37d48af328690506922b7711ef0d00236761f9e7272e',
    'HodgeTurn2ACM.v_fermat_m27_nonweil_g9': '797c9acbcfdd449b01052c1d1943bd02875ece9a3725f05dacb98f12e8d9aa60',
    'HodgeTurn2ACM.v_fermat_m28_weil_g6': '960d0a36df27337066506f38fd3b4a1a57f892bd36cec88df57f1c16884f9253',
    'HodgeTurn2ACM.v_fermat_m32_weil_g8': '5bf318c9e38e67762fa024cf69f69b7514c98b2e690fa670ece09514e8914492',
    'HodgeTurn2ACM.v_fermat_m35_codim2_g12': '5fe7f53867370f1a6bc85ed2e5a3e227550c4de60266ef5084f06ead1106d253',
    'HodgeTurn2ACM.v_fourfold_4A_cond19': '8d8a2734b3a12fc1bf2333d4bbf3d1b1aed0b427eb8fb6e6cdfaa94adff14278',
    'HodgeTurn2ACM.v_fourfold_4B_simple_A4': '4d3a933edcec2756556380623bbd463b248e9c7a28f40a74a270476c0ebd5942',
    'HodgeTurn2ACM.v_z18_cyclic_nonweil_g9': '9eb0b5456a25b1ba78f0f3d300ee12e8e53f1358d10003b6d3c6106943f6f14e',
    'HodgeTurn2ACM.v_z2xz12_nonweil_g12': '58c53f93c76c8b3944f14297424cbd27d965ba878ed23dea93d0da64be2db885',
    'HodgeTurn2ACM.v_z2xz2xz4_weil_g8': '75953bddb00e120f90f728bbdf9347450eacdf28424769148fea7521cfeceb3a',
    'HodgeTurn2ACM.v_z2xz6_weil_g6': '91b80ec715309fcf494376b854ded4d7e44c6ff1625b8f2e1c6b1b670721637b',
    'HodgeTurn2ACM.v_z2xz8_nonweil_g8': '5cbdaacf38e3b57dc4039a6a53a8cf84af0876fcdb04b61d98c81688f0bcfc88',
    'HodgeTurn2ACM.v_z3xz6_nonweil_g9': '13715b44010a288755214c8d7114448d2ba1245a2d1b373ea4d508fd066b070b',
    'HodgeTurn2ACM.v_z4xz4_nonweil_g8': 'e5ed9698567adb114e6e47b86823f907d77dd18abe211ac503f75f2ac04992fd',
    'HodgeTurn2ACM.vecOfList': 'cd34100afb28c808d52a268d2abd9956333354b7be7e7031ff3e890d0be2c8dc',
    'HodgeTurn2BDelsarte.A_m108_chain4_d4': '750139010efae9d8cd6aa8b6fb57a52ccc75b98e4cfc7000a2cc34b27f19fe6a',
    'HodgeTurn2BDelsarte.A_m110_chain2_d11': '72ee2741783727d31bfcce0d3d2f5451bf51ba78b5af4889610e93bfbbf84f75',
    'HodgeTurn2BDelsarte.A_m120_loop2_d12': 'e96fa38ed45186e30f03b609812a3391fe135ec4cc456b0e39f466a487b634e3',
    'HodgeTurn2BDelsarte.A_m150_chain3_d6': '8209a48ea75ed6aa863fecdb40f286849aa4a7d51419004dcc93da2ba5ba7492',
    'HodgeTurn2BDelsarte.A_m72_chain2_d9': '31d3aebaa159c8cc9891a71369c2b5ffd28737d5f1479582d7f266e7d3132eb5',
    'HodgeTurn2BDelsarte.A_m80_chain3_d5': '180588bbddc848e4896101d8ce35865d729cf60d0cf434f89893457b78575df1',
    'HodgeTurn2BDelsarte.A_m80_loop2_d10': '5bc5b546db8dd939839e3011f82c21171313eb8c2e2c76d977d995607655652e',
    'HodgeTurn2BDelsarte.A_m80_loop4_d4': '3c8fd0a790642952105fc068115630a485360181f3d00a7e4b6e60ab032f4eb2',
    'HodgeTurn2BDelsarte.A_m90_chain2_d10': '3835550bd042df9591e41f8f73660a482cc30b1937b619e37406980758b254d4',
    'HodgeTurn2BDelsarte.A_m96_chain6_d3': '770f86887f35f29e762732b5209b3a54c7c9bc98124c8d26a319e2ccdf49e7bc',
    'HodgeTurn2BDelsarte.B_m108_chain4_d4': '4d0d090c7e33077eb9707b4c9eaa2f9726b9565e8eaa4f6f3b88e1812924d732',
    'HodgeTurn2BDelsarte.B_m110_chain2_d11': '9b18c291ce44ee6ea8877b0bcfcfa8ad42eafdb97888028b3e367283d42fb59a',
    'HodgeTurn2BDelsarte.B_m120_loop2_d12': '3477af58cad8a8a93795ac17b5224093eece254ca67cb6036790a93b81933895',
    'HodgeTurn2BDelsarte.B_m150_chain3_d6': 'df1757cc718282f8abf2c54bedadf730af97aaaac3e0653f26f4f674eb88798d',
    'HodgeTurn2BDelsarte.B_m72_chain2_d9': '9bc8f01729f23868ffc930b16c2d8a802653dac4c44ecde830ec392c483d1112',
    'HodgeTurn2BDelsarte.B_m80_chain3_d5': '481044e06a82a706888eb3a6a23c17386fa0be85d0e22e8f3c5eb468b500b840',
    'HodgeTurn2BDelsarte.B_m80_loop2_d10': '7553bea62a8311b05721e3a13e8ab5f83a26880049b5c7545c80ea19d0a3b56b',
    'HodgeTurn2BDelsarte.B_m80_loop4_d4': '2f65313287b6c6aa982169295a8834af999a10b30d4601c5c95e2d50fcc90231',
    'HodgeTurn2BDelsarte.B_m90_chain2_d10': '4f75b78546890a60e57a2cdc023a16fc5f20d8b5e77c0ab1957d8a29af07cd71',
    'HodgeTurn2BDelsarte.B_m96_chain6_d3': '3324dcb0effce70174c18d74075d0fb285182e1e3afe8305345410d20013044a',
    'HodgeTurn2BDelsarte.addScaledVec': '2ef202cf059bf511db90baf2c97d54d43371df4ceeec7188df707b773098c862',
    'HodgeTurn2BDelsarte.addScaledVec._f': '34addbedff2711538dc1eed92c4f67dcdd54d31f15ef77214e12c26119a9c342',
    'HodgeTurn2BDelsarte.allNonNegMat': '1235110758b32cf2c79bd1a19ec65fb867efac572a3d813ec1d424057d562794',
    'HodgeTurn2BDelsarte.certDimOk': '471303590ed6920ef3ddd9caaf601de1f83edcdd7762b07c42661b6965862f4e',
    'HodgeTurn2BDelsarte.certKerOk': 'baac82cac054f193f1cecfebc1dbe1fa20e7c751f5a372a3126c3836079071d8',
    'HodgeTurn2BDelsarte.certMinorOk': 'ddd258df090a442102707ab2cc6c3c042e860c8103f7cc0d071ba5f5a0a32d87',
    'HodgeTurn2BDelsarte.certSatOk': 'a12354a1d7afc7bb3ef4b5431413211dd2cf6acc67bb3e872066afc2b5a6eae3',
    'HodgeTurn2BDelsarte.certSpanOk': '60d1a2bc7235ce23057748677b98c21bdb10d2edc0f25d4a485fc01069e6e8a9',
    'HodgeTurn2BDelsarte.certTupsOk': 'd007d47ebdfb2c6bada7378fe0107a429f884d8cf46f29c7b6a89cf44787ae20',
    'HodgeTurn2BDelsarte.cert_m108_len4_C': '6ed35f6833f3fcc6c26f1e284544aa25ed77ee1018dffb684be5e6077cac4b40',
    'HodgeTurn2BDelsarte.cert_m108_len4_Ksat': 'd7ac9a784228c15dd964de602e984a3e3e5516b34a06f1f01097b07471d4f8e2',
    'HodgeTurn2BDelsarte.cert_m108_len4_Rsat': '902e852766c8fa0a62983afe0482ea0beae8e477673b33b6176f3eaa59475c90',
    'HodgeTurn2BDelsarte.cert_m108_len4_minorCols': '40a91ff9f34c7325f982160eefda26ffc2660eb07d2903263c74e9d1de91f294',
    'HodgeTurn2BDelsarte.cert_m108_len4_minorRows': '2609e061a9ab2fb3454c8b68dc1c7d9c908c987a81fa8a68bc6337ee9ed152c0',
    'HodgeTurn2BDelsarte.cert_m108_len4_scaledInv': '06eb24cce11439244737e9b6f9c77d26e1549d4b1e00b70eb7934e5435f7c9f3',
    'HodgeTurn2BDelsarte.cert_m108_len4_tuples': 'ae5dd1a17a6a0fcda22d62504e9213d4542f9fececfafaf0603c0a39fd5c29c1',
    'HodgeTurn2BDelsarte.cert_m110_len6_C': 'a84836f009cd1d4f2065a79fa5098501170c8a876ae6d6b3b64bf16489cb0e90',
    'HodgeTurn2BDelsarte.cert_m110_len6_Ksat': 'b34825f83225ddedcdb9a354a08d7348efdc48474b1709da6062b424c1336e22',
    'HodgeTurn2BDelsarte.cert_m110_len6_Rsat': 'a6252b106199ce26043001b8837f7fa15b96ca1b2c738ba226585e2edfd6b5eb',
    'HodgeTurn2BDelsarte.cert_m110_len6_minorCols': '0f6091357cf9788460b49414d3fcef98056e1c383d701cf4852346df51499953',
    'HodgeTurn2BDelsarte.cert_m110_len6_minorRows': '2167f369742fdf96e5cd1992eb42b812cb41ee72317285cced4718ef516929a4',
    'HodgeTurn2BDelsarte.cert_m110_len6_scaledInv': '904d5432efcfb2ab30a75e099b84c99d4cf21f8aa488ad038e97ec286bced089',
    'HodgeTurn2BDelsarte.cert_m110_len6_tuples': '7e799bddced1d6ef066ffb2970ca2e556a25ee8814a2b4538541f7b4620ecdb1',
    'HodgeTurn2BDelsarte.cert_m114_len6_C': '473cd61bc30dbc3d88510db737aab4632403d15565f76daf3203442a0a6074b7',
    'HodgeTurn2BDelsarte.cert_m114_len6_Ksat': '1c7c2001982f54cf1f69aa21a09bd0fc90d3425a0225f6ed28facf157b0e4300',
    'HodgeTurn2BDelsarte.cert_m114_len6_Rsat': '86da264b28abfcd3635b510fd8e11c6ea44aa8f464cf1c9721eb5e358ee8f99e',
    'HodgeTurn2BDelsarte.cert_m114_len6_minorCols': 'cf02a286be4deb88ac91ac87ecaa7364513c16c352a0a665ff3c12e3121ee69e',
    'HodgeTurn2BDelsarte.cert_m114_len6_minorRows': 'b99d9d264c7d36ac78180519417e2a5710910b8ca5e7780c07b4de98dfe7b976',
    'HodgeTurn2BDelsarte.cert_m114_len6_scaledInv': '6a0a429c2ed4d01b7b12236ee7715d463c0df2fbde209b5f602e9a408bb57afd',
    'HodgeTurn2BDelsarte.cert_m114_len6_tuples': 'bec012939373d6dc01adea2f4aa86eae78a17b40cdc6fda8df1825061911ac5b',
    'HodgeTurn2BDelsarte.cert_m120_len6_C': 'e91119ee25b7e6c34cc084ca6a8077ed43cf2e5586aba23be45b615eed2be8d5',
    'HodgeTurn2BDelsarte.cert_m120_len6_Ksat': '7b8af791a0ebabb8c8b545d91d7df13b985114a314bfeb17ef8c9e99cb32f0b1',
    'HodgeTurn2BDelsarte.cert_m120_len6_Rsat': '6563548486b37bcb9b770a66d8444047218bcfd389046b7a8870b2ffada26d16',
    'HodgeTurn2BDelsarte.cert_m120_len6_minorCols': 'f9541df2b539a1af47094455f929d8b47cdd78c1b54f5642696d5a4f370e555b',
    'HodgeTurn2BDelsarte.cert_m120_len6_minorRows': 'a4eb5e793236c81adffb8d697f817a2f5ab375c1c08d108b1d6f602586012a75',
    'HodgeTurn2BDelsarte.cert_m120_len6_scaledInv': 'd66ab99a4f9bd201d55fa0882a694cbf508fc15264631665c32ea7a0fc05fbd3',
    'HodgeTurn2BDelsarte.cert_m120_len6_tuples': 'c0d6d921e5d51983a43d710f00e2484d1bb07a29413e2bd1e6393e3d24d20440',
    'HodgeTurn2BDelsarte.cert_m135_len6_C': 'd2c419d1e3a0ff8163068c706c3aaa18eb90e6da198c8672b1a287a89f4727cb',
    'HodgeTurn2BDelsarte.cert_m135_len6_Ksat': '4e505830a65ad529bfad32fbcba6ad3a9147ee5c77c1ccccb9da14a575f3f74b',
    'HodgeTurn2BDelsarte.cert_m135_len6_Rsat': '3783c38eb93422b4e66f3c03fd791fe5688a702cb5e400173363830a659c3b43',
    'HodgeTurn2BDelsarte.cert_m135_len6_minorCols': '8d80391df822e0cddf33a2798ec444a43ecaece5439e5891c191e67f01710704',
    'HodgeTurn2BDelsarte.cert_m135_len6_minorRows': '0ac2abf0beb151906c4c3a791c788f7ab2143eadb1b32daa79287059d6e5badc',
    'HodgeTurn2BDelsarte.cert_m135_len6_scaledInv': '2dbacf4808ba72ed4a28995b12fd13cdb4c69ced6299b1007d1e45ecea817413',
    'HodgeTurn2BDelsarte.cert_m135_len6_tuples': 'f51bb10a3478b1e30ed1fddab53f0c7c146ee6467d20e79f8ca8a95909d84ae7',
    'HodgeTurn2BDelsarte.cert_m144_len4_C': '2080f4482486e7acfe0be2be9a4b5b8dd3ad5332f14b8db42bd78461fb64706a',
    'HodgeTurn2BDelsarte.cert_m144_len4_Ksat': '1acd0f2bfc229b7d4f9e14df640c02ac35551adb494543b9fd4794ad277b3e15',
    'HodgeTurn2BDelsarte.cert_m144_len4_Rsat': '56def20f1975706f118165cf08a25adf60bfadc90d3e356e3b63c3c83e5e4863',
    'HodgeTurn2BDelsarte.cert_m144_len4_minorCols': '0e3e8b9a92320dffa3569d276eb5915b9d4a86df23a7659a9895c43b54e93532',
    'HodgeTurn2BDelsarte.cert_m144_len4_minorRows': '26fcd28fa2e1da32e354af8533fecb8ea7a96b5f03f9a9262480a6ec2d665ad3',
    'HodgeTurn2BDelsarte.cert_m144_len4_scaledInv': '69c87f688433dd3b01df0ceb65dcad8c79bf359308d12d64bc709143ef8f8cb6',
    'HodgeTurn2BDelsarte.cert_m144_len4_tuples': '840d47ec3cf55d09da595f5b3e4777e6737931fdadf6da23bbb58d30b37286d4',
    'HodgeTurn2BDelsarte.cert_m150_len6_C': '036eacef764df502fd9ab929c8b34959117b292feb2f6b415c4b0e9ee10c2f3c',
    'HodgeTurn2BDelsarte.cert_m150_len6_Ksat': '7976f38940f88caad77fc83f56f66492e7f66e4e9abe72dd0ef074e384d49123',
    'HodgeTurn2BDelsarte.cert_m150_len6_Rsat': '2876e63e8a736bdc97e2553e8a6eeb8521440376fba11c96df34d00fd392dabf',
    'HodgeTurn2BDelsarte.cert_m150_len6_minorCols': 'a28ac73557a4725bc0c34871165091081cca3becdd254c14785f80727edea35a',
    'HodgeTurn2BDelsarte.cert_m150_len6_minorRows': '34c01cf189119b94a12c80669fe566df1e1ec5ef485f135d0d24c390f39dae41',
    'HodgeTurn2BDelsarte.cert_m150_len6_scaledInv': 'ec43addbd5a743dbf26faa931e30aeaa2af3928a539eaab7990f0b6382f0401e',
    'HodgeTurn2BDelsarte.cert_m150_len6_tuples': '9738245d3b7e822350cb31204000f9decb7de1388c3ea869c76b084bb23f284f',
    'HodgeTurn2BDelsarte.checkCodim2FourTriples': '2f62592784ac3af1ee04dd8ba905390c04e89bb6a72863a283b12f868de9bab6',
    'HodgeTurn2BDelsarte.checkDelsarteTarget': '8125e3f9ae0fd64266ba73ca15c5c6d1384bd486681c5b7955e29d9acec25082',
    'HodgeTurn2BDelsarte.checkFullUnimodularCert': '5563866f85b54c0524add2655314340b676e29bf35c05af0af22bf59cfa52896',
    'HodgeTurn2BDelsarte.checkMatMulEq': '0ccb2bf1fa3820776345f872970b0dc75c85dddf117e1fbac951755483dfb765',
    'HodgeTurn2BDelsarte.checkMatMulEq.go': 'b3524e601f73c583f5cdb0cd7d31c280c90a0b86c870c0dd8876ed535cbf2a4d',
    'HodgeTurn2BDelsarte.checkMatMulEq.go._f': 'a3e18cfb98d1dbf4b350c0e775d1c4bea8d289d3f55a050c2ac6285cbe803fd6',
    'HodgeTurn2BDelsarte.checkMatMulEq.go._sparseCasesOn_1': 'df2129fa1882aa2515c63196a1f873c3509a5dbed25d2c922d11283edb9dbb86',
    'HodgeTurn2BDelsarte.checkMatMulEq.go._sparseCasesOn_2': 'ea97f847fca29341f7a5e49b9767763e8257efd290631ff4cb3594a8fee35e1e',
    'HodgeTurn2BDelsarte.checkMatMulEq.go.match_1': 'f9d3219799c514915be5b5756184be4b5220d60b26b827cceb64027183b3a646',
    'HodgeTurn2BDelsarte.checkRowSumsEqual': '6ed5cce1344cce6fde6d7593ba098152ab0e0f0c4e735f0e378e92a2d595b7da',
    'HodgeTurn2BDelsarte.checkRowsDotId': '2c56ef4a3e062498c241b6c00892b002fba8b1d362157c8b2c5a43be744eebb9',
    'HodgeTurn2BDelsarte.checkRowsDotId.goA': '5e6f91dedcea5f270f59b5ddbc1ec440f4eabe171c46464470c13f7688357952',
    'HodgeTurn2BDelsarte.checkRowsDotId.goA._f': 'dbf061631b484ef07eff46f2b792e51db39f245575fd781297575da7c9f88838',
    'HodgeTurn2BDelsarte.checkRowsDotId.goA.goB': 'f9d1f86ceb2fb4992d02c303ab97b4b29edde3cde3378a284f1cae8ad3e13c3e',
    'HodgeTurn2BDelsarte.checkRowsDotId.goA.goB._f': '1779914b0d03c423e99a9cda35d56e9295ef315937268e278a10d02355cbbe1c',
    'HodgeTurn2BDelsarte.checkRowsDotId.goA.goB.match_1': 'a88b08cd9f458a508b6db9efdd873c2587c82ce6beeb3f2cde443fd61d598714',
    'HodgeTurn2BDelsarte.checkSmoothOrdinaryDelsarte': '8f316742bd02a159d9d4bf99033b985c8be7c0e94c567ee09fe71da56e76b7e2',
    'HodgeTurn2BDelsarte.chi4': '3ca570fd40c4647b8b1ee71a305ef2791de738b1c68bfc46e1d760fd55630011',
    'HodgeTurn2BDelsarte.cmSign': '18f4b2d7864731cce45c7e6ab853134f7c9360b6270a477c963b5121a8026b6e',
    'HodgeTurn2BDelsarte.dotList': 'b51ddca43578bdfd04674179dbce7f820350ab0a07546779500a742920cfec0b',
    'HodgeTurn2BDelsarte.dotList._f': '3ef91a725f34796cc1f76d078211fcf71a90f44d07d227a8826bd7439d371702',
    'HodgeTurn2BDelsarte.dotList.match_1': '4b4a3ddcd5ab95f706df97325ef17a29c7a655a11b11aaeea373b76674cb8677',
    'HodgeTurn2BDelsarte.dual44_k4_M176': '62a055422d342b92dcb61beaa3be8a28e65e47f1614661a9da611ac1a27a89a6',
    'HodgeTurn2BDelsarte.dual52_k4_M208': 'c88a6f160c3470be9720a1eaea0f839d4c850962022e96992263a031bb1f167e',
    'HodgeTurn2BDelsarte.dyadic3': '276339b9c6e208dad2c82ea48aa2b35f9348e1b5ad9c7464c8b7700439dcf1ea',
    'HodgeTurn2BDelsarte.evalDualSupport': '54d7d6a2a6f96815a79a4657dd8d2c5b326e7583448f3f5ef4b44450b237a817',
    'HodgeTurn2BDelsarte.evalDualSupport.match_1': 'e72227e85f896a1400a3e6c338758f996d6f5c9a5b2d032072a49c1e1441ffdb',
    'HodgeTurn2BDelsarte.evalPsi4K4Sparse': '35673475be00584dbff5fa7bfd123d97bcb980cebdd3045821dcad0335b8cb18',
    'HodgeTurn2BDelsarte.evalPsi4K4Sparse.match_1': '4c2985bb16ce9014e9ad95aba37b47ba593a7ccca5fb4ed251c375a4d1d7a206',
    'HodgeTurn2BDelsarte.getColInt': 'e8a5c15dd84f24f3101b6738d38fc645a514d762202d0bcb23130d3bb50356a6',
    'HodgeTurn2BDelsarte.hnf44_k4_M176': '8913153947c37cf7b11b448179f91fb5f0e634193be4c338e9b2369371304794',
    'HodgeTurn2BDelsarte.hnf52_k4_M208': '890cf3108515077f3d59d5655cfded5a10b38131b6983d69f2a13862d25d347d',
    'HodgeTurn2BDelsarte.isHodgeTuple': '05d8e08779fbf54c8ca6d34662a002f1e81b13ddbc3a7f588c99a01e4e3b8a78',
    'HodgeTurn2BDelsarte.liftRow': '599b4bfc142b7ab1e00a92db2b575d971b40bc3a40c3a1bdd6a7be00eaa80494',
    'HodgeTurn2BDelsarte.linCombRows': '5ab81b473f9798b7ece36932744654a27de10b95a7ff44e8eca3da43a46ec523',
    'HodgeTurn2BDelsarte.linCombRows._f': '5a529585fdd446159fa52cc6382f77e4279f73f86e8aae60e88f47520364a6b7',
    'HodgeTurn2BDelsarte.linCombRows.match_1': '005f461a7df3f1e658c61dde5ade016e01f625088e75d972e432809cb558ac5e',
    'HodgeTurn2BDelsarte.matMulInt': 'c799595553ac972ce88c8a3f292b4bd3c3db4aa91354c6dacb70f568361604bd',
    'HodgeTurn2BDelsarte.miss44_k4_sparse': '406b73d6575063e0b08cdde05d36575eaddeab8a8172aeab4e0a725651c203a6',
    'HodgeTurn2BDelsarte.miss52_k4_sparse': '7a76c111e6bdfecdb6967f14513d57cc66bbdbf07551a622e3a55d1e37b9a9b7',
    'HodgeTurn2BDelsarte.psi4K4Int': 'f168710d2236e9ca0559df2123618eb39f584bdc9d99e58fa1a97ee3863e8ddb',
    'HodgeTurn2BDelsarte.shiodaEntry': 'e9191017c02d97fce843079d39bf911fb9e15bb3dfbfa7e1bc602cfee56946a1',
    'HodgeTurn2BDelsarte.shiodaMatrix': '0585bced4aaa55ef677646a20788cc9caa1438215453de244c219986bfe3cc2f',
    'HodgeTurn2BDelsarte.transposeMat': '8d5b6b02b730a0473c64d5d5df950a070f28e644ff4966b7ef31995dbbb69e9f',
    'HodgeTurn2BDelsarte.transposeMat._f': '010f12587b4e802618ed534a69c5582d267e6d2766296f5cf85d394a8cd5a85d',
    'HodgeTurn2BDelsarte.transposeMat.match_1': '96cbcf793787fa826b074adee557a9ffe1c335b84ea9dc45d103c2221163c400',
    'HodgeTurn2BDelsarte.tupleToSignedRow': '220c33b5913e910dc846e8ca165786df0c24508c8eb5188f9d02d97b12168ad4',
    'HodgeTurn2BDelsarte.unitsHalfList': '62d0c2bcb999ea244d8f35a6e55b6a5b64320a08f2eb3caf817cf3bb1edb592b',
    'HodgeTurn2BDelsarte.verifyDelsarteDomination': '650b82f098a64ec20ec20205c87cfb1145a8417e1c5677ed6d16155b7fb97d1a',
}

EXPECTED_TARGET_AXIOMS: dict[str, str] = {
    'HodgeAllFermatLane.case_B_stickelberger_divisibility': 'propext, Quot.sound',
    'HodgeAllFermatLane.cert_cm_m12_nondegenerate': '',
    'HodgeAllFermatLane.cert_cm_m21_simple_sixfold_degenerate': '',
    'HodgeAllFermatLane.cert_cm_m5_nondegenerate': '',
    'HodgeAllFermatLane.cert_cm_m7_weil_fourfold_degenerate': '',
    'HodgeAllFermatLane.cert_delsarte_klein65': 'propext',
    'HodgeAllFermatLane.cert_delsarte_klein80': 'propext',
    'HodgeAllFermatLane.cert_delsarte_weighted44': 'propext',
    'HodgeAllFermatLane.cert_delsarte_weighted51': 'propext',
    'HodgeAllFermatLane.cert_delsarte_weighted52': 'propext',
    'HodgeAllFermatLane.chi3_annihilates_3dist_all_p': 'propext, Quot.sound',
    'HodgeAllFermatLane.chi3_bounds': 'propext',
    'HodgeAllFermatLane.chi3_eval_p_dist_all_p': 'propext, Quot.sound',
    'HodgeAllFermatLane.chi4_annihilates_2dist_all_p': 'propext, Quot.sound',
    'HodgeAllFermatLane.chi4_bounds': 'propext',
    'HodgeAllFermatLane.chi4_congr': '',
    'HodgeAllFermatLane.chi4_eval_p_dist_all_p': 'propext, Quot.sound',
    'HodgeAllFermatLane.chi4_half_reflect_odd_p': 'propext, Quot.sound',
    'HodgeAllFermatLane.chi4_odd_reflect': 'propext, Quot.sound',
    'HodgeAllFermatLane.delsarte_monomial_degree_positive': 'propext, Quot.sound',
    'HodgeAllFermatLane.listSumChi3_bound': 'propext',
    'HodgeAllFermatLane.listSumChi4_bound': 'propext',
    'HodgeAllFermatLane.mod4_parity_wall_len6': 'propext, Quot.sound',
    'HodgeAllFermatLane.mul_eq_zero_of_abs_lt': 'propext, Quot.sound',
    'HodgeAllFermatLane.mul_eq_zero_of_strict_six': 'propext, Quot.sound',
    'HodgeAllFermatLane.pair_orbit_divisibility_all_cases': 'propext, Quot.sound',
    'HodgeAllFermatLane.parametric_len6_impossibility_3p': 'propext, Quot.sound',
    'HodgeAllFermatLane.parametric_len6_impossibility_4p': 'propext, Quot.sound',
    'HodgeAllFermatLane.parametric_len6_impossibility_4p_k3': 'propext, Quot.sound',
    'HodgeAllFermatLane.psi4K3_annihilates_2dist_all_p': 'propext, Quot.sound',
    'HodgeAllFermatLane.psi4K3_annihilates_3dist_all_p': 'propext, Quot.sound',
    'HodgeAllFermatLane.psi4K3_bounds': 'propext, Quot.sound',
    'HodgeAllFermatLane.psi4K3_on_lift3': 'propext, Quot.sound',
    'HodgeAllFermatLane.sumChi3Prog_eq': 'propext, Quot.sound',
    'HodgeAllFermatLane.sumChi4Prog_eq': 'propext, Quot.sound',
    'HodgeFermatPhase01.aoki_distribution_p2_exact': 'propext, Quot.sound',
    'HodgeFermatPhase01.aoki_distribution_p3_exact': 'propext, Quot.sound',
    'HodgeFermatPhase01.hodge_cert_m100_len6_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m35_lift2_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m66_len4_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m70_len6_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m72_len4_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m75_len6_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m78_len4_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m80_len6_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m84_len4_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m90_len6_verified': 'propext',
    'HodgeFermatPhase01.hodge_cert_m96_len4_verified': 'propext',
    'HodgeFermatPhase01.sept2026_exceptions_minimal_missing_witnesses': 'propext',
    'HodgeFermatPhase01.shioda_complementary_pair_sum': 'propext, Quot.sound',
    'HodgeFermatPhase01.shioda_decomposable_pair_annihilates': 'propext, Quot.sound',
    'HodgeFermatPhase01.shioda_even_m_parity_forces_sum_zero': 'propext, Quot.sound',
    'HodgeFermatPhase01.shioda_half_annihilates': 'propext, Quot.sound',
    'HodgeFermatPhase01.shioda_lift_mod_exact': 'propext',
    'HodgeFermatPhase01.shioda_lift_preserves_weight': 'propext',
    'HodgeFermatPhase01.shioda_odd_m_parity_forces_even_length': 'propext, Quot.sound',
    'HodgeFermatPhase01.shioda_t1_linear_decomp': 'propext, Quot.sound',
    'HodgeFermatPhase01.shioda_t1_parity_identity': 'propext, Quot.sound',
    'HodgeTurn2ACM.abelian_g4_all_primitive_stably_nondegenerate': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_fermat_m27_nonweil_ninefold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_fermat_m28_weil_sixfold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_fermat_m32_weil_eightfold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_fermat_m35_codim2_mixed_twelvefold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_fourfold_4A_abelian_weil': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_fourfold_4B_simple_nonabelian_A4_weil': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z12_stably_nondegenerate': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z16_stably_nondegenerate': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z18_cyclic_strictly_nonweil_ninefold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z2_3_stably_nondegenerate': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z2_4_stably_nondegenerate': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z2xz12_strictly_nonweil_twelvefold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z2xz2xz4_pure_weil_eightfold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z2xz4_c02_stably_nondegenerate': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z2xz4_c10_stably_nondegenerate': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z2xz6_pure_weil_sixfold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z2xz8_strictly_nonweil_eightfold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z3xz6_strictly_nonweil_ninefold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z4xz4_strictly_nonweil_eightfold': 'propext, Quot.sound',
    'HodgeTurn2ACM.cert_nonfermat_z8_stably_nondegenerate': 'propext, Quot.sound',
    'HodgeTurn2ACM.elem_abelian_Z2_pow4_all_balanced_imprimitive': 'propext',
    'HodgeTurn2ACM.fermat_5smooth_gt12_hits_minimal_barrier': 'propext, Quot.sound',
    'HodgeTurn2ACM.finSum_add': 'propext, Quot.sound',
    'HodgeTurn2ACM.finSum_congr': '',
    'HodgeTurn2ACM.finSum_delta': 'propext, Quot.sound',
    'HodgeTurn2ACM.finSum_mul_left': 'propext',
    'HodgeTurn2ACM.finSum_mul_right': 'propext',
    'HodgeTurn2ACM.finSum_succ_zero_head': 'propext, Quot.sound',
    'HodgeTurn2ACM.finSum_swap': 'propext, Quot.sound',
    'HodgeTurn2ACM.finSum_zero': '',
    'HodgeTurn2ACM.isScaledLeftInv_of_check': 'propext, Quot.sound',
    'HodgeTurn2ACM.kernelVec_of_check': 'propext, Quot.sound',
    'HodgeTurn2ACM.matVec_assoc': 'propext, Quot.sound',
    'HodgeTurn2ACM.pm1_mul_mod2': 'propext, Quot.sound',
    'HodgeTurn2ACM.pohlmann_ribet_MT_rank_g_plus_1_of_Hg_rank_g': 'propext, Quot.sound',
    'HodgeTurn2ACM.pohlmann_ribet_MT_scaled_left_inv': 'propext, Quot.sound',
    'HodgeTurn2ACM.pohlmann_ribet_degeneracy_witness_sound': 'propext, Quot.sound',
    'HodgeTurn2ACM.pohlmann_ribet_even_l1_of_pm1_kernel': 'propext, Quot.sound',
    'HodgeTurn2ACM.pohlmann_ribet_kernel_trivial_of_scaled_left_inv': 'propext, Quot.sound',
    'HodgeTurn2ACM.weil_quad_character_kernel_law': 'propext, Quot.sound',
    'HodgeTurn2BDelsarte.cert_k4_obstruction_m44_M176': '',
    'HodgeTurn2BDelsarte.cert_k4_obstruction_m52_M208': '',
    'HodgeTurn2BDelsarte.cert_length8_quadranomial_and_cm4_reductions': '',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m108_chain4_d4': 'propext',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m110_chain2_d11': 'propext',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m120_loop2_d12': 'propext',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m150_chain3_d6': 'propext',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m72_chain2_d9': 'propext',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m80_chain3_d5': 'propext',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m80_loop2_d10': 'propext',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m80_loop4_d4': 'propext',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m90_chain2_d10': 'propext',
    'HodgeTurn2BDelsarte.cert_smooth_delsarte_m96_chain6_d3': 'propext',
    'HodgeTurn2BDelsarte.checkFullUnimodularCert_of_parts': '',
    'HodgeTurn2BDelsarte.chi4_congr': '',
    'HodgeTurn2BDelsarte.dyadic3_annihilates_2dist_all_p': 'propext, Quot.sound',
    'HodgeTurn2BDelsarte.hodge_cert_m108_len4_verified': 'propext',
    'HodgeTurn2BDelsarte.hodge_cert_m110_len6_verified': 'propext',
    'HodgeTurn2BDelsarte.hodge_cert_m114_len6_verified': 'propext',
    'HodgeTurn2BDelsarte.hodge_cert_m120_len6_verified': 'propext',
    'HodgeTurn2BDelsarte.hodge_cert_m135_len6_verified': 'propext',
    'HodgeTurn2BDelsarte.hodge_cert_m144_len4_verified': 'propext',
    'HodgeTurn2BDelsarte.hodge_cert_m150_len6_verified': 'propext',
    'HodgeTurn2BDelsarte.proper_divisor_pullback_annihilates_psi4': 'propext, Quot.sound',
    'HodgeTurn2BDelsarte.psi4K4Int_annihilates_2dist_all_p': 'propext, Quot.sound',
    'HodgeTurn2BDelsarte.psi4K4Int_even_mod8_congruence': 'propext, Quot.sound',
    'HodgeTurn2BDelsarte.psi4K4Int_on_lift4': 'propext, Quot.sound',
}


class VerificationError(RuntimeError):
    """Raised whenever any verification check fails (never disabled by python -O)."""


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


# ---------------------------------------------------------------------------
# Stage 0: Zero AST Asserts, Exact Manifest, SHA256SUMS.txt
# ---------------------------------------------------------------------------

def check_zero_asserts() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename="scripts/verify_bundle.py")
    lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(not lines, f"Verifier contains Python AST assert statement(s) at lines {lines}")


def check_manifest_and_sha256(plant: int = 0) -> int:
    actual_files: list[str] = []
    actual_dirs: list[str] = []
    for dirpath, dirnames, filenames in os.walk(BUNDLE_ROOT):
        dp = Path(dirpath)
        for d in dirnames:
            actual_dirs.append(str((dp / d).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
        for fn in filenames:
            actual_files.append(str((dp / fn).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
    actual_files.sort()
    actual_dirs.sort()
    if plant == 1:
        actual_dirs.append("stray_planted_dir")
    require(actual_files == EXPECTED_FILES, f"Bundle file manifest mismatch: got {actual_files}")
    require(actual_dirs == EXPECTED_DIRS, f"Bundle directory manifest mismatch: got {actual_dirs}")

    require(SHA256SUMS_PATH.is_file(), "Missing SHA256SUMS.txt")
    listed: dict[str, str] = {}
    for idx, line in enumerate(SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines(), 1):
        s = line.strip()
        if not s:
            continue
        m = re.fullmatch(r"([0-9a-f]{64})\s+(.+)", s)
        require(m is not None, f"Malformed SHA256SUMS.txt line {idx}: {s}")
        dig, rel = m.group(1), m.group(2).strip().replace("\\", "/")
        require(rel not in listed, f"Duplicate SHA256SUMS.txt entry: {rel}")
        listed[rel] = dig

    expected_sealed = [f for f in EXPECTED_FILES if f != "SHA256SUMS.txt"]
    require(sorted(listed.keys()) == expected_sealed, "SHA256SUMS.txt coverage does not match bundle manifest 1-to-1")

    for rel, want in sorted(listed.items()):
        got = sha256_file(BUNDLE_ROOT / rel)
        if plant == 2 and rel == "README.md":
            got = "0" * 64
        require(got == want, f"SHA-256 mismatch on {rel}: expected {want}, got {got}")

    for rel, want in sorted(EXPECTED_DATA_SHA256.items()):
        got = sha256_file(BUNDLE_ROOT / rel)
        require(got == want, f"Pinned data SHA-256 mismatch on {rel}: expected {want}, got {got}")

    return len(listed)


# ---------------------------------------------------------------------------
# Pure-Python Exact Arithmetic Helpers (Zero External Dependencies)
# ---------------------------------------------------------------------------

def prime_factors(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            res[d] = res.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        res[x] = res.get(x, 0) + 1
    return res


def aoki_radical(n: int) -> int:
    pf = prime_factors(n)
    rad = 4 if pf.get(2, 0) >= 2 else 1
    for p in pf:
        if p != 2:
            rad *= p
    return rad


def is_prior_art_fermat_degree(m: int) -> bool:
    """Recompute prior-art status per Shioda (1979), Ran (1980/81), Aoki (1983, 1987),
    and Miranda-Movasati-Rufino-Villaflor (arXiv:2609.27301, Sec. 4 & Cor. 4.2)."""
    pf = prime_factors(m)
    ps = set(pf.keys())
    if len(ps) == 1:
        return True
    if len(ps) == 2 and pf.get(2, 0) == 1:
        return True
    if ps <= {2, 3, 5} or ps <= {2, 3, 7} or ps <= {2, 5, 7} or ps <= {3, 5, 11}:
        return True
    if ps <= {2, 3, 5, 11} and pf.get(2, 0) == 1:
        return True
    rad = aoki_radical(m)
    if rad < 65 and rad not in (44, 51, 52):
        return True
    if m == 105:
        return True
    return False


def pure_units_half(m: int) -> list[int]:
    return [t for t in range(1, m // 2 + 1) if math.gcd(t, m) == 1]


def pure_shioda_matrix(m: int) -> list[list[int]]:
    ts = pure_units_half(m)
    k = (m - 1) // 2
    return [[2 * ((t * a) % m) - m for a in range(1, k + 1)] for t in ts]


def pure_is_hodge_tuple(m: int, tup: list[int]) -> bool:
    if len(tup) == 0 or len(tup) % 2 != 0:
        return False
    half_exact = m // 2 if m % 2 == 0 else -1
    counts: dict[int, int] = {}
    for a in tup:
        if not isinstance(a, int) or a <= 0 or a >= m:
            return False
        counts[a] = counts.get(a, 0) + 1
    for a, cnt in counts.items():
        if a == half_exact:
            if cnt >= 2:
                return False
        elif (m - a) in counts:
            return False
    if sum(tup) % m != 0:
        return False
    ts = pure_units_half(m)
    target = (len(tup) // 2) * m
    for t in ts:
        if sum((t * a) % m for a in tup) != target:
            return False
    return True


def pure_tuple_to_signed(M: int, tup: list[int]) -> list[int]:
    kM = (M - 1) // 2
    half_exact = M // 2 if M % 2 == 0 else -1
    v = [0] * kM
    for a in tup:
        if a == half_exact:
            continue
        if a <= kM:
            v[a - 1] += 1
        else:
            v[M - a - 1] -= 1
    return v


def pure_lift_row(m: int, k_lift: int, row: list[int]) -> list[int]:
    M = k_lift * m
    kM = (M - 1) // 2
    half_M = M // 2 if M % 2 == 0 else -1
    out = [0] * kM
    for i, c in enumerate(row):
        if c != 0:
            b = k_lift * (i + 1)
            if b == half_M:
                continue
            if b <= kM:
                out[b - 1] += c
            else:
                out[M - b - 1] -= c
    return out


def chi4(a: int) -> int:
    r = a % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def chi3(a: int) -> int:
    r = a % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    return 0


def psi4_k3(a: int) -> int:
    if a % 3 == 0:
        return chi4(a)
    return -chi4(a)


def psi4_k4_int(a: int) -> int:
    if a % 4 == 0:
        return 4 * chi4(a // 4)
    if a % 2 == 0:
        return 2 * chi4(a // 2)
    return chi4(a)


def cm_sign(m: int, a: int, b: int, c: int, t: int) -> int:
    s = (t * a) % m + (t * b) % m + (t * c) % m
    if s == m:
        return 1
    if s == 2 * m:
        return -1
    return 0


def mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    m = len(A)
    k = len(A[0])
    n = len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def mat_vec(M: list[list[int]], v: list[int]) -> list[int]:
    return [sum(a * b for a, b in zip(row, v)) for row in M]


def det2(a: int, b: int, c: int, d: int) -> int:
    return a * d - b * c


def det3(M: list[list[int]]) -> int:
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


# ---------------------------------------------------------------------------
# Stage 1: Fermat Unimodular Z-Certificates & Parametric 4p/3p Divisibility
# ---------------------------------------------------------------------------

def verify_one_fermat_cert(name: str, cert: dict, plant: int = 0) -> None:
    m = int(cert["m"])
    kl = int(cert["k_lift"])
    M = int(cert["M"])
    require(M == kl * m, f"{name}: M={M} != k_lift*m={kl * m}")
    max_len = int(cert["max_tuple_len"])
    if plant == 3 and name == "m70_len6":
        max_len = 4
    rk = int(cert["rank_M"])
    d = int(cert["dim_h"])
    km = (m - 1) // 2
    kM = (M - 1) // 2
    require(rk + d == km, f"{name}: rank_M + dim_h != (m-1)//2")

    sh = pure_shioda_matrix(m)
    m_rows = cert["minor_rows"]
    m_cols = cert["minor_cols"]
    scale = int(cert["minor_scale"])
    if plant == 4 and name == "m66_len4":
        scale += 1
    sinv = cert["minor_scaled_inv"]
    require(scale > 0 and len(m_rows) == rk and len(m_cols) == rk and len(sinv) == rk, f"{name}: invalid minor dims/scale")

    S = [[sh[ri][cj] for cj in m_cols] for ri in m_rows]
    for i in range(rk):
        for j in range(rk):
            dot = sum(S[i][t] * sinv[t][j] for t in range(rk))
            want = scale if i == j else 0
            require(dot == want, f"{name}: S * scaledInv != scale * I at ({i},{j})")

    K_sat = cert["K_sat"]
    R_sat = cert["R_sat"]
    require(len(K_sat) == d and len(R_sat) == km, f"{name}: K_sat/R_sat dims invalid")
    for i, srow in enumerate(sh):
        for j, krow in enumerate(K_sat):
            dot = sum(srow[c] * krow[c] for c in range(km))
            require(dot == 0, f"{name}: M * K_sat^T != 0 at ({i},{j})")

    for i in range(d):
        for j in range(d):
            dot = sum(K_sat[i][c] * R_sat[c][j] for c in range(km))
            want = 1 if i == j else 0
            require(dot == want, f"{name}: K_sat * R_sat != I at ({i},{j})")

    tups = cert["selected_tuples"]
    G: list[list[int]] = []
    for idx, tup in enumerate(tups):
        require(len(tup) <= max_len and pure_is_hodge_tuple(M, tup), f"{name}: tuple #{idx} invalid or exceeds maxLen={max_len}")
        G.append(pure_tuple_to_signed(M, tup))

    C = cert["coeff_matrix"]
    require(len(C) == d, f"{name}: C row count mismatch")
    T = K_sat if kl == 1 else [pure_lift_row(m, kl, row) for row in K_sat]
    s = len(G)
    for i in range(d):
        require(len(C[i]) == s, f"{name}: C row {i} length mismatch")
        for col in range(kM):
            acc = 0
            for j in range(s):
                cv = C[i][j]
                if cv != 0:
                    acc += cv * G[j][col]
            if plant == 5 and name == "m108_len4" and i == 0 and col == 0:
                acc += 1
            require(acc == T[i][col], f"{name}: C * G != L_k(K_sat) at ({i},{col})")


def run_stage_1_fermat(plant: int = 0) -> dict[str, int]:
    data = json.loads(FERMAT_CERT_PATH.read_text(encoding="utf-8"))
    pp = data["prior_art_and_certification_partition_65_150"]
    recomputed_prior = [m for m in range(65, 151) if is_prior_art_fermat_degree(m)]
    recomputed_open = [m for m in range(65, 151) if not is_prior_art_fermat_degree(m)]
    require(pp["total_degrees"] == 86 and len(recomputed_prior) == 56 and len(recomputed_open) == 30, "Recomputed [65, 150] partition mismatch")
    require(pp["prior_art_covered_total"] == 56 and pp["open_total"] == 30, "Stored [65, 150] prior-art/open counts mismatch")
    require(sorted(pp["open_65_100"] + pp["open_101_150"]) == recomputed_open, "Stored [65, 150] open degrees mismatch")
    require(len(pp["machine_checked_pure_lefschetz_len4_no_kang"]) == 7, "Expected 7 Pure Lefschetz len-4 degrees")
    require(len(pp["machine_checked_kang2016_len6"]) == 10, "Expected 10 Kang (2016) len-6 degrees")
    require(len(pp["machine_checked_re_derivations_all_17"]) == 17, "Expected 17 machine-checked re-derivations")
    require(all(is_prior_art_fermat_degree(m) for m in pp["machine_checked_re_derivations_all_17"]), "Re-derivation prior-art check failed")

    certs = data["unimodular_certificates"]
    require(len(certs) == 18, f"Expected 18 unimodular certificates, got {len(certs)}")
    len4_cnt = 0
    len6_cnt = 0
    for name, cert in certs.items():
        verify_one_fermat_cert(name, cert, plant=plant)
        if cert["k_lift"] == 1:
            if cert["max_tuple_len"] == 4:
                len4_cnt += 1
            else:
                len6_cnt += 1
    require(len4_cnt == 7 and len6_cnt == 10, f"Unexpected tier split: len4={len4_cnt}, len6={len6_cnt}")

    # Replay all-primes 4p/3p divisibility formulas and lifted Psi_{44, 3} invariance at M = 132
    par = data["parametric_4p_3p_divisibility"]
    primes = par["primes_5_to_101"]
    require(len(primes) == 24 and par["q4_mismatches"] == 0 and par["q3_mismatches"] == 0, "Primes 5..101 check failed")
    for rec in par["family_4p_summary"]:
        p = rec["p"]
        want_psi = p - chi4(p)
        require(rec["psi_delta_p1"] == want_psi and rec["gcd_psi_on_kerZ"] == want_psi // 2, f"4p formula mismatch at p={p}")
    for rec in par["family_3p_summary"]:
        p = rec["p"]
        want_psi = p - chi3(p)
        require(rec["psi_delta_p1"] == want_psi and rec["gcd_psi_on_kerZ"] == want_psi // 2, f"3p formula mismatch at p={p}")

    # Check Psi_{44, 3} annihilates every 2-dist and 3-dist at M = 132 and evaluates -12 on L_3(delta_{44,11,1})
    for b in range(1, 132):
        val2 = psi4_k3(b) - psi4_k3(66 - b) - psi4_k3(2 * b)
        val3 = psi4_k3(b) + psi4_k3(b + 44) + psi4_k3(b + 88) - psi4_k3(3 * b)
        if plant == 6 and b == 1:
            val2 += 1
        require(val2 == 0 and val3 == 0, f"Psi_{{44,3}} distribution annihilation failed at b={b}")
    pdist_eval = sum(psi4_k3(3 * (1 + 4 * j)) for j in range(11)) - psi4_k3(33)
    require(pdist_eval == -12, f"Psi_{{44,3}}(L_3(delta_{{44,11,1}})) = {pdist_eval} != -12")

    return {"certs_replayed": len(certs), "len4": len4_cnt, "len6": len6_cnt, "primes_checked": len(primes), "open_65_150": len(recomputed_open)}


# ---------------------------------------------------------------------------
# Stage 2: Smooth P^{n+1} & Weighted Delsarte/Klein Domination Certificates
# ---------------------------------------------------------------------------

def check_smooth_ordinary_delsarte(A: list[list[int]]) -> bool:
    """Kreuzer-Skarke Thom-Sebastiani smoothness criterion for ordinary projective Delsarte/Klein
    hypersurfaces in P^{N-1}: uniform degree d >= 3, every row is y_j^d or y_j^{d-1} y_k (k != j),
    distinct high-exponent roots (out-degree <= 1), AND non-self in-degree <= 1 per variable."""
    n = len(A)
    if n < 3:
        return False
    d = sum(A[0])
    if d < 3:
        return False
    roots: set[int] = set()
    in_deg: list[int] = [0] * n
    for i in range(n):
        row = A[i]
        if len(row) != n or any(x < 0 for x in row) or sum(row) != d:
            return False
        nz = [(j, row[j]) for j in range(n) if row[j] > 0]
        if len(nz) == 1:
            if nz[0][1] != d:
                return False
            roots.add(nz[0][0])
        elif len(nz) == 2:
            vals = sorted(nz, key=lambda x: x[1], reverse=True)
            if vals[0][1] != d - 1 or vals[1][1] != 1:
                return False
            roots.add(vals[0][0])
            in_deg[vals[1][0]] += 1
        else:
            return False
    return len(roots) == n and all(c <= 1 for c in in_deg)


def verify_delsarte_domination(name: str, A: list[list[int]], B: list[list[int]], weights: list[int], m: int, s: int, r_const: int, require_smooth_ordinary: bool) -> None:
    N = len(A)
    require(N > 0 and len(B) == N and len(weights) == N and m > 0 and r_const >= 0, f"{name}: invalid dims/params")
    if require_smooth_ordinary:
        require(check_smooth_ordinary_delsarte(A), f"{name}: failed Kreuzer-Skarke smooth ordinary Delsarte check")
    for j, row in enumerate(B):
        require(len(row) == N and all(x >= 0 for x in row), f"{name}: B row {j} negative or bad length")
        require(sum(row) == s * weights[j], f"{name}: B row {j} sum {sum(row)} != s*w_j={s * weights[j]}")
    P = mat_mul(A, B)
    for i in range(N):
        for k in range(N):
            want = (m if i == k else 0) + r_const
            require(P[i][k] == want, f"{name}: (A*B)[{i}][{k}]={P[i][k]} != {want}")


def run_stage_2_delsarte(plant: int = 0) -> dict[str, int]:
    # Direct P1 self-test: singular branching cubic y_0^3 + y_0*y_1^2 + y_0*y_2^2 MUST be rejected
    singular_branching = [[3, 0, 0], [1, 2, 0], [1, 0, 2]]
    if plant == 13:
        require(check_smooth_ordinary_delsarte(singular_branching), "NC13: singular branching cubic falsely claimed smooth")
    else:
        require(not check_smooth_ordinary_delsarte(singular_branching), "Smoothness predicate failed to reject singular branching cubic")

    data = json.loads(DELSARTE_CERT_PATH.read_text(encoding="utf-8"))
    closed = data["closed_smooth_ordinary_families"]
    require(
        len(closed) == 10
        and data["total_smooth_ordinary_blocks_65_150"] == 16
        and data["prior_art_not_recertified_ordinary_blocks_count"] == 2
        and data["open_ordinary_blocks_count"] == 4,
        "Expected 16 smooth ordinary Delsarte blocks = 10 certified + 2 prior-art + 4 open",
    )
    for name, rec in closed.items():
        s_val = int(rec["x_homog_scale_s"])
        if plant == 7 and name == "m108_chain4_d4":
            s_val += 1
        verify_delsarte_domination(
            name, rec["A"], rec["B"], rec["weights"],
            int(rec["m"]), s_val, int(rec["common_monomial_exp_r"]),
            require_smooth_ordinary=True,
        )

    k65 = data["open_klein65_domination_cert"]
    verify_delsarte_domination(
        "open_klein65", k65["A"], k65["B"], k65["weights"],
        int(k65["m"]), int(k65["x_homog_scale_s"]), int(k65["common_monomial_exp_r"]),
        require_smooth_ordinary=True,
    )

    w_certs = data["weighted_delsarte_exact_44_51_52"]
    require(len(w_certs) == 3, "Expected 3 weighted Delsarte certs for {44, 51, 52}")
    for name, rec in w_certs.items():
        verify_delsarte_domination(
            name, rec["A"], rec["B"], rec["weights"],
            int(rec["m"]), int(rec["x_homog_scale_s"]), int(rec["common_monomial_exp_r"]),
            require_smooth_ordinary=False,
        )

    return {
        "certified_ordinary": len(closed),
        "prior_art_extra": len(data["prior_art_not_recertified_ordinary_blocks_65_150"]),
        "open_ordinary": len(data["open_smooth_ordinary_blocks_65_150"]),
        "weighted_certs": len(w_certs),
    }


# ---------------------------------------------------------------------------
# Stage 3: {44, 51, 52} k=1..6 Obstructions & Length-8 Codim-2 Reductions
# ---------------------------------------------------------------------------

def eval_sparse_dual(dual: list[list[int]], sparse_row: list[list[int]]) -> int:
    dmap = {int(a): int(c) for a, c in dual}
    return sum(dmap.get(int(a), 0) * int(v) for a, v in sparse_row)


def eval_sparse_psi4k4(sparse_row: list[list[int]]) -> int:
    return sum(psi4_k4_int(int(a)) * int(v) for a, v in sparse_row)


def check_codim2_four_triples(m: int, triples: list[list[int]]) -> bool:
    if len(triples) != 4:
        return False
    ts = pure_units_half(m)
    for t in ts:
        if sum(cm_sign(m, tr[0], tr[1], tr[2], t) for tr in triples) != 0:
            return False
    for j in (1, 2, 3):
        if all(cm_sign(m, triples[0][0], triples[0][1], triples[0][2], t) + cm_sign(m, triples[j][0], triples[j][1], triples[j][2], t) == 0 for t in ts):
            return False
    return True


def run_stage_3_exceptions(plant: int = 0) -> dict[str, int]:
    data = json.loads(EXCEPTIONS_CERT_PATH.read_text(encoding="utf-8"))
    missing = data["minimal_missing_tuples"]
    for m_str, exp_len in (("44", 8), ("52", 8), ("51", 10)):
        tup = [int(x) for x in missing[m_str]]
        require(len(tup) == exp_len and pure_is_hodge_tuple(int(m_str), tup), f"Minimal missing tuple mod {m_str} invalid")

    wall = data["lift_wall_k1_to_k6"]
    require(len(wall) == 18 and all(int(r["uncov_Q"]) == 1 and int(r["psi_breaks"]) == 0 for r in wall), "k=1..6 lift wall check failed")

    k4 = data["k4_obstruction_certificates"]
    for key, exp_rank, exp_psi in (("m44_k4_M176", 43, -24), ("m52_k4_M208", 51, -24)):
        rec = k4[key]
        rows = rec["alg_hnf_sparse_rows"]
        dual = rec["dual_support"]
        miss_sp = rec["lifted_missing_sparse"]
        require(len(rows) == exp_rank, f"{key}: expected {exp_rank} HNF rows, got {len(rows)}")
        for r_idx, sp in enumerate(rows):
            require(eval_sparse_dual(dual, sp) == 0, f"{key}: dual failed to vanish on HNF row {r_idx}")
            require(eval_sparse_psi4k4(sp) == 0, f"{key}: 4*Psi failed to vanish on HNF row {r_idx}")
        d_val = eval_sparse_dual(dual, miss_sp)
        p_val = eval_sparse_psi4k4(miss_sp)
        if plant == 8 and key == "m44_k4_M176":
            p_val = 0
        require(d_val == 1 and p_val == exp_psi, f"{key}: lifted missing eval mismatch (dual={d_val}, 4Psi={p_val})")

    l8 = data["length8_quadranomial_and_cm4_witnesses"]
    for m_str in ("44", "52"):
        m = int(m_str)
        w = l8[m_str]
        tup = [int(x) for x in w["len8_tuple"]]
        qa = [int(x) for x in w["quad_split_a"]]
        qb = [int(x) for x in w["quad_split_b"]]
        require(len(tup) == 8 and pure_is_hodge_tuple(m, tup), f"Len-8 witness mod {m} invalid")
        require(sorted(qa + qb) == sorted(tup) and sum(qa) % m == 0 and sum(qb) % m == 0, f"4+4 split mod {m} invalid")
        triples = [[int(x) for x in tr] for tr in w["four_triples_cm4"]]
        if plant == 9 and m == 44:
            triples = [[1, 6, 37], [43, 38, 7], [5, 9, 30], [39, 35, 14]]
        require(check_codim2_four_triples(m, triples), f"Codim-2 4-triple witness mod {m} failed non-divisorial check")
        require(w["count_sum_distinct_le_6"] == 0, f"Expected 0 low-dim Weil fourfold transfers mod {m}")

    return {"lift_wall_pairs": len(wall), "k4_certs": 2, "len8_reductions": 2}


# ---------------------------------------------------------------------------
# Stage 4: Non-Fermat Abelian CM (25 Pairs) & Fermat Jacobians J(C_m) (m=3..60)
# ---------------------------------------------------------------------------

def run_stage_4_cm_and_jacobians(plant: int = 0) -> dict[str, int]:
    data = json.loads(CM_CERT_PATH.read_text(encoding="utf-8"))

    # 4A. Fermat Curve Jacobian Census (3 <= m <= 60)
    jc = data["fermat_jacobian_census_3_to_60"]
    require(jc["total_degrees"] == 58 and len(jc["per_degree_census"]) == 58, "Expected 58 degrees in J(C_m) census")
    require(jc["stably_nondegenerate_degrees"] == [3, 4, 5, 6, 8, 10, 12], "Stably non-degenerate J(C_m) set mismatch")
    require(jc["new_primitive_degenerate_simple_count"] == 94, "Expected 94 new primitive degenerate simple factors")
    require(len(jc["strictly_non_weil_factors"]) == 7, "Expected 7 strictly non-Weil Fermat Jacobian factors")
    require(jc["new_degenerate_codim2_count"] == 16, "Expected 16 codim-2 primitive degenerate Fermat factors")
    nd_found: list[int] = []
    for rec in jc["per_degree_census"]:
        mm = int(rec["m"])
        exp_g = (mm - 1) * (mm - 2) // 2
        require(rec["genus_g"] == exp_g, f"J(C_{mm}) genus mismatch")
        require(rec["dim_primitive_part"] + rec["dim_imprimitive_part"] == exp_g, f"J(C_{mm}) prim+imprim mismatch")
        require(rec["dim_Hg_full"] == rec["phi_m_half"], f"J(C_{mm}) dim_Hg != phi(m)/2")
        require(rec["g_non_isog"] - rec["dim_Hg_full"] == rec["degeneracy_defect"], f"J(C_{mm}) defect mismatch")
        if rec["degeneracy_defect"] == 0:
            nd_found.append(mm)
    require(nd_found == [3, 4, 5, 6, 8, 10, 12], f"Recomputed stably non-degenerate set mismatch: {nd_found}")

    # 4B. All 25 Non-Fermat Abelian CM Galois Pairs (6 <= 2g <= 24) + Kronecker-Weber Check
    nf = data["non_fermat_abelian_cm_6_to_24"]
    pairs = nf["abelian_pairs_census"]
    require(len(pairs) == 25, f"Expected 25 abelian CM pairs, got {len(pairs)}")
    tot_orbits = tot_nd = tot_pw = tot_mx = tot_snw = 0
    nd_pairs = deg_pairs = snw_pairs = 0
    for rec in pairs:
        deg = int(rec["degree_2g"])
        g = int(rec["dim_g"])
        require(deg == 2 * g, f"2g mismatch in {rec['group_label']}")
        require(rec["total_primitive_cm_types"] + rec["total_imprimitive_cm_types"] == (1 << g), f"CM type sum mismatch in {rec['group_label']}")
        cw = rec["counts_by_weil_class"]
        orb = int(rec["num_primitive_G_orbits"])
        require(cw["stably_nondegenerate"] + cw["pure_weil"] + cw["mixed_weil_and_non_weil"] + cw["strictly_non_weil"] == orb, f"Weil count sum mismatch in {rec['group_label']}")
        tot_orbits += orb
        tot_nd += cw["stably_nondegenerate"]
        tot_pw += cw["pure_weil"]
        tot_mx += cw["mixed_weil_and_non_weil"]
        tot_snw += cw["strictly_non_weil"]
        if cw["stably_nondegenerate"] == orb:
            nd_pairs += 1
        else:
            deg_pairs += 1
        if cw["strictly_non_weil"] > 0:
            snw_pairs += 1

        real = rec["non_cyclotomic_realization"]
        N = int(real["conductor_N"])
        u_count = sum(1 for u in range(1, N) if math.gcd(u, N) == 1)
        require(u_count == int(real["phi_N"]) and u_count > deg and u_count % deg == 0, f"KW phi(N) check failed for {rec['group_label']} N={N}")
        H = {1}
        queue = [1]
        gens = [int(x) for x in real["H_generators_mod_N"]]
        while queue:
            cur = queue.pop()
            for gg in gens:
                nxt = (cur * gg) % N
                if nxt not in H:
                    H.add(nxt)
                    queue.append(nxt)
        require(len(H) == int(real["H_order"]) and len(H) == u_count // deg and (N - 1) not in H, f"KW subgroup H check failed for {rec['group_label']} N={N}")

    require(
        (nd_pairs, deg_pairs, snw_pairs, tot_orbits, tot_nd, tot_pw, tot_mx, tot_snw)
        == (15, 10, 7, 1021, 792, 127, 30, 72),
        f"Abelian CM totals mismatch: {(nd_pairs, deg_pairs, snw_pairs, tot_orbits, tot_nd, tot_pw, tot_mx, tot_snw)}",
    )

    # 4C. Pure-Python Replay of All 24 Lean-Matched CM Matrix Certs (20 ACM + 4 AllFermatLane) + 1 Non-Lean Z/2 x S_4 Replay
    cm_certs = data["turn2a_lean_cm_matrix_certs"]
    require(len(cm_certs) == 20, f"Expected 20 Turn-2A CM matrix certs, got {len(cm_certs)}")
    nd_replayed = 0
    deg_replayed = 0
    for name, c in cm_certs.items():
        R = c["R"]
        for row in R:
            for val in row:
                require(val in (-1, 1), f"CM cert {name}: entry {val} not in +-1")
        if c["kind"] == "stably_nondegenerate":
            U = c["U"]
            d_val = int(c["d"])
            if plant == 10 and name == "z8_nd":
                d_val += 1
            require(d_val != 0, f"CM cert {name}: d == 0")
            prod = mat_mul(U, R)
            n = len(R)
            for i in range(n):
                for j in range(n):
                    require(prod[i][j] == (d_val if i == j else 0), f"CM cert {name}: U*R != d*I at ({i},{j})")
            nd_replayed += 1
        else:
            vec = list(c["min_vec_on_B"] if "min_vec_on_B" in c else c["min_vec_on_A"])
            if plant == 11 and name == "z4xz4_nonweil_g8":
                vec = [1] * len(vec)
            require(any(x != 0 for x in vec), f"CM cert {name}: zero kernel vector")
            require(max(abs(x) for x in vec) <= 1, f"CM cert {name}: |v_i| > 1")
            require(sum(abs(x) for x in vec) % 2 == 0, f"CM cert {name}: odd L1 norm")
            mv = mat_vec(R, vec)
            require(all(x == 0 for x in mv), f"CM cert {name}: R*v != 0")
            r_idxs = c["minor_rows"]
            c_idxs = c["minor_cols"]
            R_sub = [[R[r][col] for col in c_idxs] for r in r_idxs]
            U_min = c["minor_U"]
            d_min = int(c["minor_d"])
            require(d_min != 0, f"CM cert {name}: minor_d == 0")
            prod_min = mat_mul(U_min, R_sub)
            rk = len(r_idxs)
            for i in range(rk):
                for j in range(rk):
                    require(prod_min[i][j] == (d_min if i == j else 0), f"CM cert {name}: minor replay failed")
            deg_replayed += 1
    require(nd_replayed == 7 and deg_replayed == 13, f"Expected 7 non-deg + 13 deg Turn-2A certs, got {nd_replayed}+{deg_replayed}")

    # 4 Turn-1 H2 Fermat CM certs (Lean-matched: m = 5, 7, 12, 21)
    require(det2(cm_sign(5, 1, 1, 3, 1), cm_sign(5, 1, 1, 3, 2), cm_sign(5, 1, 1, 3, 2), cm_sign(5, 1, 1, 3, 4)) == -2, "J(C_5) det2 != -2")
    require(det2(cm_sign(12, 1, 1, 10, 1), cm_sign(12, 1, 2, 9, 1), cm_sign(12, 1, 1, 10, 5), cm_sign(12, 1, 2, 9, 5)) == -2, "J(C_12) det2 != -2")
    R7 = [[cm_sign(7, 1, 2, 4, t), cm_sign(7, 1, 1, 5, t), cm_sign(7, 1, 1, 5, 2 * t), cm_sign(7, 1, 1, 5, 3 * t)] for t in (1, 2, 3)]
    require(mat_vec(R7, [1, -1, -1, 1]) == [0, 0, 0], "J(C_7) kernel check failed")
    sub7 = [[cm_sign(7, 1, 1, 5, t * u) for u in (1, 2, 3)] for t in (1, 2, 3)]
    require(det3(sub7) == -4, "J(C_7) det3 != -4")
    us21 = [1, 2, 4, 5, 8, 10]
    R21 = [[cm_sign(21, 1, 1, 19, t * u) for u in us21] for t in us21]
    require(mat_vec(R21, [1, -1, 1, -1, -1, 1]) == [0, 0, 0, 0, 0, 0], "J(C_21) simple sixfold kernel check failed")

    # 1 Non-Lean pure-Python simple non-abelian Z/2 x S_4 fourfold matrix replay
    s4 = data["simple_non_abelian_S4_fourfold"]
    R_s4 = s4["R_matrix"]
    require(len(R_s4) == 24 and all(v == 0 for v in mat_vec(R_s4, s4["min_vec_on_A"])), "Z/2 x S_4 kernel check failed")
    sub_s4 = [[R_s4[r][c] for c in range(3)] for r in s4["minor_3x3_row_indices"]]
    require(det3(sub_s4) == int(s4["minor_3x3_det"]) and det3(sub_s4) != 0, "Z/2 x S_4 3x3 minor check failed")

    return {"jc_degrees": 58, "abelian_pairs": 25, "lean_cm_matrix_certs": nd_replayed + deg_replayed + 4, "extra_s4_replay": 1}


# ---------------------------------------------------------------------------
# Stage 5: Manuscript & README Parity Check
# ---------------------------------------------------------------------------

def run_stage_5_parity(plant: int = 0) -> dict[str, int]:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    if plant == 12:
        ms = ms.replace("945", "999")

    required_tokens = [
        "17",
        "56",
        "30",
        "10",
        "16",
        "4 / 16",
        "25",
        "15",
        "1,021",
        "72",
        "94",
        "58",
        "945",
        "126",
        "360",
        "4.34.1",
        "trustLevel = 0",
        "Classical.choice",
        "Lefschetz",
        "Shioda",
        "Kang (2016)",
        "2609.27301",
        "2502.03415",
        "2504.13607",
        "2611.29763",
        "2101.04739",
        "2608.18134",
        "Pohlmann",
        "Hazama",
        "Abdulali",
        "PROVED",
        "PAPER PROOF (UNREFEREED)",
        "COMPUTED",
        "CONDITIONAL",
        "CITED",
        "OPEN",
        "KILLED",
        "Formal-to-Informal Bridge",
        "root cryptographic integrity anchor",
        "M. Miranda, H. Movasati, L. Rufino, and R. Villaflor",
        "Miranda-Movasati-Rufino-Villaflor",
    ]
    for tok in required_tokens:
        require(tok in ms, f"MANUSCRIPT.md missing required parity token: {tok!r}")

    for bad_tok in ("Kang 2015", "Kang (2015)", "Hyun Jong Kang", "Felipe Miranda", "Felipe Rufino", "Martelotte"):
        require(bad_tok not in ms, f"MANUSCRIPT.md contains forbidden stale citation: {bad_tok!r}")
        require(bad_tok not in rd, f"README.md contains forbidden stale citation: {bad_tok!r}")

    for tok in ("17", "56", "30", "10", "25", "126", "360", "945", "4.34.1", "Kang 2016", "Miranda-Movasati-Rufino-Villaflor", "PAPER PROOF (UNREFEREED)", "OPEN", "root cryptographic integrity anchor"):
        require(tok in rd, f"README.md missing required parity token: {tok!r}")

    for mod in ("HodgeFermatPhase01", "HodgeAllFermatLane", "HodgeTurn2ACM", "HodgeTurn2BDelsarte"):
        require(mod in ms, f"MANUSCRIPT.md missing Lean module reference: {mod}")

    return {"tokens_checked": len(required_tokens)}


# ---------------------------------------------------------------------------
# Stage 6: 13 Isolated Planted Python Negative Controls
# ---------------------------------------------------------------------------

PLANTED_PYTHON_CONTROLS = [
    (1, "stray_directory_in_manifest"),
    (2, "tampered_readme_sha256"),
    (3, "false_maxlen4_on_m70_kang_cert"),
    (4, "tampered_minor_scale_on_m66"),
    (5, "perturbed_coeff_matrix_on_m108"),
    (6, "broken_psi4k3_distribution_annihilation"),
    (7, "tampered_delsarte_scale_on_m108_chain4"),
    (8, "false_vanishing_4psi_on_m44_k4_missing"),
    (9, "divisorial_pair_claimed_nondivisorial_codim2"),
    (10, "tampered_scale_d_on_z8_nondeg_cm"),
    (11, "wrong_kernel_vec_on_z4xz4_strictly_nonweil"),
    (12, "drifted_lean_constant_count_in_manuscript"),
    (13, "singular_branching_delsarte_cubic_claimed_smooth"),
]


def run_stage_6_planted_python() -> int:
    for pid, label in PLANTED_PYTHON_CONTROLS:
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
            f"Planted Python control NC{pid} ({label}) failed to reject with exit 1 (got rc={proc.returncode})",
        )
    return len(PLANTED_PYTHON_CONTROLS)


# ---------------------------------------------------------------------------
# Stage 7: Standalone Zero-Mathlib Lean 4.34.1 Kernel Replay (B3+ & B4+)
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

    mods = ["HodgeFermatPhase01", "HodgeAllFermatLane", "HodgeTurn2ACM", "HodgeTurn2BDelsarte"]

    with tempfile.TemporaryDirectory(prefix="gcy_p74_hodge_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in (
            "HodgeFermatPhase01.lean",
            "HodgeAllFermatLane.lean",
            "HodgeTurn2ACM.lean",
            "HodgeTurn2BDelsarte.lean",
            "HodgeCorpus_planted_fail.lean",
            "CheckReplay.lean",
        ):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = build_lean_env(lean_bin, tmp)

        t_comp = time.perf_counter()
        procs: dict[str, subprocess.Popen[str]] = {}
        for mod in mods:
            procs[mod] = subprocess.Popen(
                [
                    lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                    "-o", str(tmp / f"{mod}.olean"),
                    str(tmp / f"{mod}.lean"),
                ],
                cwd=str(tmp),
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
        for mod in mods:
            out, err = procs[mod].communicate()
            rc = procs[mod].returncode
            require(rc == 0, f"Lean compile failed on {mod} (rc={rc}): {out}\n{err}")
            require((out + err).strip() == "", f"Lean compile emitted unexpected warnings on {mod}: {out}\n{err}")
        print(f"  [Stage 7 Lean] LEAN_COMPILE_OK (4/4 modules, 0 errors, 0 warnings, {time.perf_counter() - t_comp:.2f}s)")

        t_rep = time.perf_counter()
        cli_args: list[str] = []
        for mod in mods:
            cli_args.extend([mod, ",".join(LEAN_MODULE_TARGETS[mod])])
        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), *cli_args],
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
            empty_cnt == 12 and propext_cnt == 43 and pq_cnt == 71,
            f"Unexpected axiom breakdown: []={empty_cnt}, [propext]={propext_cnt}, [propext, Quot.sound]={pq_cnt}",
        )
        require(
            f"modules=4 constants={EXPECTED_TOTAL_CONSTANTS} targets=126 helpers=360 classicalChoice=0 trustLevel=0" in replay_line,
            f"Unexpected KERNEL_REPLAY_OK line: {replay_line!r}",
        )
        print(
            f"  [Stage 7 Lean] {replay_line} ({time.perf_counter() - t_rep:.2f}s; "
            f"axioms: 12 [], 43 [propext], 71 [propext, Quot.sound]; B3+ pins 126+360/486 OK)"
        )

        # Planted Lean negative controls (13/13 across all 4 modules incl. PF13 singular branching Delsarte)
        t_pf = time.perf_counter()
        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "HodgeCorpus_planted_fail.lean")],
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
        require(refuted == 13, f"Expected 13/13 planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        print(
            f"  [Stage 7 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (13/13 refuted across all 4 modules, "
            f"exit={plant_proc.returncode}, {time.perf_counter() - t_pf:.2f}s)"
        )


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert pure-Python stdlib + Lean 4.34.1 offline verifier for gcy-p74-hodge-fermat-delsarte-cm-v1."
    )
    ap.add_argument("--exact-stdlib", action="store_true", help="Explicitly confirm pure-Python stdlib exact mode (always active)")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation and kernel replay stage")
    ap.add_argument("--only-lean", action="store_true", help="Run integrity, parity, and Lean 4.34.1 replay stages only")
    ap.add_argument("--skip-planted", action="store_true", help="Skip spawning isolated planted Python negative controls")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fails closed if invalid)")
    ap.add_argument("--plant", type=int, default=0, help="Run isolated planted Python negative control 1..13")
    args = ap.parse_args()

    t0 = time.perf_counter()
    try:
        if args.plant != 0:
            p = args.plant
            if p in (1, 2):
                check_manifest_and_sha256(plant=p)
            elif p in (3, 4, 5, 6):
                run_stage_1_fermat(plant=p)
            elif p in (7, 13):
                run_stage_2_delsarte(plant=p)
            elif p in (8, 9):
                run_stage_3_exceptions(plant=p)
            elif p in (10, 11):
                run_stage_4_cm_and_jacobians(plant=p)
            elif p == 12:
                run_stage_5_parity(plant=p)
            else:
                raise VerificationError(f"Unknown planted control id: {p}")
            sys.stderr.write(f"ERROR: Planted control NC{p} unexpectedly succeeded\n")
            return 2

        require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p74-hodge-fermat-delsarte-cm-v1 ({mode}, exact-stdlib=True)")

        ts = time.perf_counter()
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256(plant=0)
        print(
            f"  [Stage 0 Integrity] PASS ({time.perf_counter() - ts:.2f}s): AST_ASSERTS=0 | "
            f"exact {len(EXPECTED_FILES)} files & {len(EXPECTED_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed}) | 4/4 data hashes pinned"
        )

        if not args.only_lean:
            ts = time.perf_counter()
            s1 = run_stage_1_fermat(plant=0)
            print(
                f"  [Stage 1 Fermat & 4p/3p] PASS ({time.perf_counter() - ts:.2f}s): {s1['certs_replayed']}/18 unimodular Z-certs OK "
                f"({s1['len4']} Pure Lefschetz len-4 + {s1['len6']} Kang 2016 len-6 + m35->70; [65,150]: 56 prior-art + {s1['open_65_150']} OPEN) | "
                f"{s1['primes_checked']} primes 4p/3p & Psi_{{44,3}} OK"
            )

            ts = time.perf_counter()
            s2 = run_stage_2_delsarte(plant=0)
            print(
                f"  [Stage 2 Delsarte/Klein] PASS ({time.perf_counter() - ts:.2f}s): {s2['certified_ordinary']}/16 machine-checked smooth P^(n+1) families "
                f"(+ {s2['prior_art_extra']} prior-art, {s2['open_ordinary']} OPEN) + Klein-65 + {s2['weighted_certs']}/3 weighted {{44,51,52}} certs OK"
            )

            ts = time.perf_counter()
            s3 = run_stage_3_exceptions(plant=0)
            print(
                f"  [Stage 3 {{44,51,52}} Wall] PASS ({time.perf_counter() - ts:.2f}s): {s3['lift_wall_pairs']}/18 k=1..6 lifts resisted | "
                f"{s3['k4_certs']}/2 k=4 HNF dual certs (176, 208) OK | {s3['len8_reductions']}/2 len-8 4+4 & J(C_m)^4 codim-2 splits OK"
            )

            ts = time.perf_counter()
            s4 = run_stage_4_cm_and_jacobians(plant=0)
            print(
                f"  [Stage 4 CM & Jacobians] PASS ({time.perf_counter() - ts:.2f}s): {s4['abelian_pairs']}/25 abelian CM pairs (1,021 orbits, "
                f"25/25 KW realizations) | {s4['lean_cm_matrix_certs']}/24 Lean-matched CM matrix replays + {s4['extra_s4_replay']} non-Lean Z/2xS_4 replay | "
                f"{s4['jc_degrees']}/58 J(C_m) degrees OK"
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
            f"ALL_BUNDLE_CHECKS_PASSED (exact_stdlib=1 planted_python={n_planted} planted_lean=13 "
            f"lean_sec={dt7:.2f}s elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
