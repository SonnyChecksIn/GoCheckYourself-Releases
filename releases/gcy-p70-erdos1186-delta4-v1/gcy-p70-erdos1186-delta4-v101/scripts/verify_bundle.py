#!/usr/bin/env python3
"""Standalone zero-assert, zero-dependency exact-stdlib offline verifier for gcy-p70-erdos1186-delta4-v1.

Verifies Erdős Problem #1186 (k = 4 Van der Waerden density delta_4 Lemma B certificates,
Proposition A degree-<= 3 obstacle, cyclic constructions, and k = 3 Parrilo-Robertson-Saracino
Aut(A) = Z_2 centrosymmetric SDP compression and L = 128 witness):
  - Stage 0: AST assert count == 0, exact bundle file/directory manifest (11 files, 3 dirs),
             SHA256SUMS.txt (10/10 sealed files), and pinned SHA-256 of all 3 data JSON artifacts.
  - Stage 1: Unconditional k = 4 cert35 (m = 35, K = 29): full exhaustive W(2, 4) = 35 search
             (20,351 nodes, zero symmetry reduction), length-34 avoiding witness check, full
             exhaustive cert35 coverage grid (max_val = 999,984), exact rational bound
             1230461/9531180832 (> 0.000129098, > 5.535x classical 1/42875), and live finite-n
             Lemma B charging chain (LOW <= MID <= HIGH) on 6 colorings at n = 1500.
  - Stage 2: Conditional k = 4 cert41 (m = 41, K = 10, explicit WindowMin hypothesis): exact
             coverage grid for closed padded (136924421/137688259) and sharp half-open
             (780990/790457) bounds (0.000468160 / 0.000471206), planted counterexample at
             (500, 1, 1000), Proposition A degree-<= 3 minorant obstacle on {-1,+1}^4, and
             cyclic period-33 (31/2178, n = 3300 count 153,351) & period-11 (1/66 vs 1921/87846).
  - Stage 3: k = 3 Parrilo-Robertson-Saracino Aut(A) = Z_2 symmetry & L = 128 PSD witness:
             reversal invariance, cyclic-shift failures (248 at L = 64, 504 at L = 128), exact
             Weisfeiler-Lehman refinement proving |Aut(A_64)| = |Aut(A_128)| = 2, L = 128
             palindrome/sum/bound (1675/32768), exact rational Gram reconstruction on both
             64 x 64 blocks (0/8192 mismatches, 128/128 w > 0), live exact fraction-free Bareiss
             strict-PD elimination (64 + 64 positive pivots, 87,360 exact divisions), and
             asymmetric direction-trap control (d[9] -> d[118]).
  - Stage 4: Strict parity across computed constants, Lean target axioms, Lean source header
             comment, MANUSCRIPT.md, and README.md.
  - Stage 5: 9/9 isolated `python -O -I` planted negative controls rejected (exit 1).
  - Stage 6: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true),
             trustLevel = 0 kernel replay (CheckReplay.lean), independent Python SHA-256
             verification of all 12 pinned theorem types and 107 pinned transitive local helpers,
             live Bridge & Lean-header axiom cross-check (0 Classical.choice), and 6/6 standalone
             planted Lean controls individually refuted by kernel `decide`.

Standard library only; 0 Python AST assert statements; writes 0 bytes inside unpacked bundle.
"""

import argparse
import ast
from fractions import Fraction as F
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

sys.set_int_max_str_digits(0)

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = BUNDLE_ROOT / "data"
LEAN_DIR = BUNDLE_ROOT / "lean"
CERT35_PATH = DATA_DIR / "cert_vdw35_k29.json"
CERT41_PATH = DATA_DIR / "cert_m41_k10.json"
PRS128_PATH = DATA_DIR / "prs_l128_z2_blocks.json"
MANUSCRIPT_PATH = BUNDLE_ROOT / "MANUSCRIPT.md"
README_PATH = BUNDLE_ROOT / "README.md"
SHA256SUMS_PATH = BUNDLE_ROOT / "SHA256SUMS.txt"

EXPECTED_CERT35_SHA256 = "c7b79ffab676a7cd48449a5b7bee49c3d4f419b2ed4eb0202d668f12735efa0d"
EXPECTED_CERT41_SHA256 = "f904a0eb37d9d04ca29228c1a899fe70ea60cdec8797997277cd1757dbdae2a9"
EXPECTED_PRS128_SHA256 = "8e9f46170c8ded63b2bccf2bd0e178b1d89f52151c45f31dec9d939106df434f"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 469

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/cert_m41_k10.json",
    "data/cert_vdw35_k29.json",
    "data/prs_l128_z2_blocks.json",
    "lean/CheckReplay.lean",
    "lean/Erdos1186Certified.lean",
    "lean/Erdos1186Certified_planted_fail.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

LEAN_TARGETS = [
    "Erdos1186Certified.lemmaB_window_injection_and_landing",
    "Erdos1186Certified.lemmaB_finite_counting_ineq",
    "Erdos1186Certified.window_count_closed_form_and_error_bound",
    "Erdos1186Certified.finite_n_density_lower_bound",
    "Erdos1186Certified.covBound_of_grid",
    "Erdos1186Certified.vdw_search_sound_and_len34_witness",
    "Erdos1186Certified.exact_rational_delta4_bounds_and_order",
    "Erdos1186Certified.degree_le3_minorant_obstacle",
    "Erdos1186Certified.cyclic_coloring_33_and_11_exact_densities",
    "Erdos1186Certified.prs_reversal_invariance_all_even",
    "Erdos1186Certified.centrosymmetric_block_psd_and_convex_avg",
    "Erdos1186Certified.prs_l128_palindrome_and_bound_cert",
]

EXPECTED_TARGET_AXIOMS = {
    "Erdos1186Certified.lemmaB_window_injection_and_landing": "propext, Quot.sound",
    "Erdos1186Certified.lemmaB_finite_counting_ineq": "propext, Quot.sound",
    "Erdos1186Certified.window_count_closed_form_and_error_bound": "propext, Quot.sound",
    "Erdos1186Certified.finite_n_density_lower_bound": "propext, Quot.sound",
    "Erdos1186Certified.covBound_of_grid": "propext, Quot.sound",
    "Erdos1186Certified.vdw_search_sound_and_len34_witness": "propext, Quot.sound",
    "Erdos1186Certified.exact_rational_delta4_bounds_and_order": "",
    "Erdos1186Certified.degree_le3_minorant_obstacle": "propext, Quot.sound",
    "Erdos1186Certified.cyclic_coloring_33_and_11_exact_densities": "",
    "Erdos1186Certified.prs_reversal_invariance_all_even": "propext, Quot.sound",
    "Erdos1186Certified.centrosymmetric_block_psd_and_convex_avg": "propext, Quot.sound",
    "Erdos1186Certified.prs_l128_palindrome_and_bound_cert": "propext",
}

PINNED_LEAN_TARGET_TYPE_SHA256 = {
    "Erdos1186Certified.lemmaB_window_injection_and_landing":
        "b414dcafce3859770b52a8901f56cbd97641ce8446a4f20bc3037ad0f4307607",
    "Erdos1186Certified.lemmaB_finite_counting_ineq":
        "f868ad8403321c17e94fe4454ac625e30edf0f2822b23430add7aa355341e483",
    "Erdos1186Certified.window_count_closed_form_and_error_bound":
        "a2e8f69a07258a65c4c11ac31b6e56ed22423494dba9680382b1c595b205f869",
    "Erdos1186Certified.finite_n_density_lower_bound":
        "f65f9f4b4420bc52c5f2ebae0b577aa2f4ab8570131cd46ad1dfc088d74f77e7",
    "Erdos1186Certified.covBound_of_grid":
        "a80e3f3c47bffa9226376ec416dd0cb830374938698eec3eccf4af9f237a77d9",
    "Erdos1186Certified.vdw_search_sound_and_len34_witness":
        "7962297b8db5d94adfa275a4382e4dea64cee7d788f7c7bbbb408d818be49616",
    "Erdos1186Certified.exact_rational_delta4_bounds_and_order":
        "10c6cef77941e626b43d62f686c77e17d904e765c3bdd8c7fff209ee13b3e418",
    "Erdos1186Certified.degree_le3_minorant_obstacle":
        "6006fb71af9f2ac1d69550ddf951da6c12659538c19e8c775e74e64ee7b76dbb",
    "Erdos1186Certified.cyclic_coloring_33_and_11_exact_densities":
        "e1f04380a3cd36cc464ea72b4bd59c962493a0d147c7250692e5458e44da2765",
    "Erdos1186Certified.prs_reversal_invariance_all_even":
        "541c462e0b700b7b5a00050e96e3ea86e9ce6008461557117f1d0f602924d841",
    "Erdos1186Certified.centrosymmetric_block_psd_and_convex_avg":
        "bb6e07641b0124c9b21ac809eb88a211ab286e7e670d26d368b8ee0e76b3045e",
    "Erdos1186Certified.prs_l128_palindrome_and_bound_cert":
        "15fbae4bb96a0c3ba9a5fbbb80915058be76899a3174de5b5609414b1297e4f7",
}

PINNED_LEAN_HELPER_DEF_SHA256 = {
    "Erdos1186Certified.DegLe3Poly":
        "2bbab5118b387d0031688f01ca19f587026a412b783d54027c6bfefc7416b8a1",
    "Erdos1186Certified.DegLe3Poly.c0":
        "8203c0ef7b9f404ce1eb0eeab4d145751dc41e680b87133258c3e152f3b70df6",
    "Erdos1186Certified.DegLe3Poly.c1":
        "9d26beaf437a3bd4b7055102cf5065e8d942bd8eefc53aca30c23115c804dc1b",
    "Erdos1186Certified.DegLe3Poly.c12":
        "942059321bd8bf8d6372c7e87ce641bde708b4b5547a5d2668357d7e07fb0b54",
    "Erdos1186Certified.DegLe3Poly.c123":
        "dc222a6a3e02678a0a2ac9ef6961daf38832713854d8983838765a6aaff1cf00",
    "Erdos1186Certified.DegLe3Poly.c124":
        "69d58aa9483d2f66d1bb56c1c0d8fe522bd76f68f1390eacf7aed79dd97f1461",
    "Erdos1186Certified.DegLe3Poly.c13":
        "6842e568b552fa0fdd2c90533cf670f52b63cd0e29997d2731a47c3d1ed241a4",
    "Erdos1186Certified.DegLe3Poly.c134":
        "bc369ce88c779387ed0ed05f409fbd7b8fa95ca4299d4d2323854a062fb21b33",
    "Erdos1186Certified.DegLe3Poly.c14":
        "345b02d7f2c69a404eda0496cadf5c5ff6e8393dd015631e5fc944f6d63f3e5a",
    "Erdos1186Certified.DegLe3Poly.c2":
        "a1598390b9832bdeff61842ea678e5a01096e6ae6a9fc18af15f092e3ff2cf29",
    "Erdos1186Certified.DegLe3Poly.c23":
        "9e9e9fe4596cbfe705f47b71ba4f6dade2ed24933d50011be117c41a4f97b75f",
    "Erdos1186Certified.DegLe3Poly.c234":
        "a30707cb8efbbe43b547bbe32b4aabb685f0c326db35113ddff79d91faa580a8",
    "Erdos1186Certified.DegLe3Poly.c24":
        "0e80ffd2514100432f77c11f8e6121741804b634ddd9dc1d240717ca4b4d7155",
    "Erdos1186Certified.DegLe3Poly.c3":
        "3be35105092891113b1cfed5405d6ae85c85b409d8fb4f203d610bf5242d7677",
    "Erdos1186Certified.DegLe3Poly.c34":
        "06c47d5c49b292cf89990b0128d9bc9a3088c2aac67cd1deb7d9cb42ec9ec773",
    "Erdos1186Certified.DegLe3Poly.c4":
        "b58a7318fe492ede03c4d898456aa55f2df745efdf09028078d66f9092f899c3",
    "Erdos1186Certified.DegLe3Poly.eval":
        "987ddce88ae7354b48ec5b7ff2a2a02f41432157240f783a5a95c7f0c43005d3",
    "Erdos1186Certified.DegLe3Poly.mk":
        "d7a4dd6950f52c6666483a6dab5b1a97c7ea12d2ca2df5354921238aba545acb",
    "Erdos1186Certified.LemmaBData":
        "a00521f673497d7173607ee77d1968d1ca50d42e8fc2692c73e8718a6e1956b4",
    "Erdos1186Certified.LemmaBData.A":
        "0087c2c0e4f68cbfc775b2e57da63e74cf595112c4ec3ecf025992e871963ea9",
    "Erdos1186Certified.LemmaBData.B":
        "ebff649434bc073182240f20f90331d7b86dbc3afe5b8a1bf3dff9963d5049aa",
    "Erdos1186Certified.LemmaBData.CovBound":
        "4678dd0d84f91cce4a545a0833bf9d63c36faf4f4966e58e72545e0a53e5ac77",
    "Erdos1186Certified.LemmaBData.InPoly":
        "7b446de1e3012bc0730eb438b28753dc46cd6637fbd5d9f87d5ebad1934fbfca",
    "Erdos1186Certified.LemmaBData.K":
        "b6a04bf9c9810ce5b6c82d72dc0ddcfc5f5cd5c650b0b4179922270ecdd54c16",
    "Erdos1186Certified.LemmaBData.Q":
        "ebe09338b0db2c4f0aee3b75cd54964ffa8af0db97e7996fb46e5d1d978ede6a",
    "Erdos1186Certified.LemmaBData.R":
        "a641066b2db46f5f3f0c6f715747e80ada57d10c13a95dc392637914319b1887",
    "Erdos1186Certified.LemmaBData.S":
        "741378674a157065558a8bc31a8db9dccc26326e7b261e2fdaf728fe65d5d084",
    "Erdos1186Certified.LemmaBData.Tsum":
        "05530b7afebdc250ffe6db9897b1ad0351361a2ea1cf496572c9618d4b589984",
    "Erdos1186Certified.LemmaBData.Vnum":
        "de3f49437172ac79530bdb1693d7ad864658d35185fbf494f2e987c55d4fe9bb",
    "Erdos1186Certified.LemmaBData.W":
        "2442a590a8122c9c6e80e1a323aff5fa0d17f2c2b3276d0a684c7cb747fc7ac3",
    "Erdos1186Certified.LemmaBData.WindowMin":
        "567c114d936bc61d2a58f2e10f9174082b7e5f5b3abb6f637c3aa8e7ed15d6b2",
    "Erdos1186Certified.LemmaBData.Znum":
        "a1e6dae525654147538cd73b96e54a635ca7852ab0043edfd31aad0be4d6d233",
    "Erdos1186Certified.LemmaBData.bnd":
        "1eb389681bc0805697ae6d6d5affd51236bfe4fe403e3ca8124825de906f65b3",
    "Erdos1186Certified.LemmaBData.cov":
        "2a767130fa73a13fc4ac2f98c00058e73b0015ea887a70faef051648c7f6e253",
    "Erdos1186Certified.LemmaBData.g":
        "9dd8d657d183366aca5a557debd50039e15b5cca7e8025d703374894f855e7b4",
    "Erdos1186Certified.LemmaBData.gridOK":
        "e71a66b679c4bb175491f666b1361a7768d58cb18d68b056c43f46d265b0b171",
    "Erdos1186Certified.LemmaBData.gridRow":
        "ec66d6e75c0fa3d7cfe2cac054366cf59748588b203c768e2fb55ffba8c340eb",
    "Erdos1186Certified.LemmaBData.lo":
        "6a6b0cf301f72c7fe3a659a29e9d943d456354a7980d5b4ec4334a123f7093ea",
    "Erdos1186Certified.LemmaBData.m":
        "468e6dc9a750317c0232ed0109722e2547d53cf3f04976257d854980b9ed1eea",
    "Erdos1186Certified.LemmaBData.mk":
        "82211a4d9183119cec692dd4b559873acc49c1a3285387f7fc91c17188c5c54e",
    "Erdos1186Certified.LemmaBData.t":
        "654b65af53794739024795fcf4953c31711c8890d1d732a457b20138f95e5d4d",
    "Erdos1186Certified.LemmaBData.val":
        "0b1f6cc9e845e45c88ea30908679754a014c123ceb68ff4f6e062c057c05fdf6",
    "Erdos1186Certified.allRange":
        "970990b8fd4008526d9cec2877349c3ef845c835dcf28d0c362f21a73faafa46",
    "Erdos1186Certified.allRange._f":
        "79f6af6ee6254b6bbbbacfae74a1c4d0ab7c6ffe94003117ee1893a275ce535b",
    "Erdos1186Certified.allRange.match_1":
        "4de9ef2282d44c5401ba00f1fd4f422c31e06d4b34a17cb71fb5c5cf43fa040b",
    "Erdos1186Certified.anyRange":
        "26effeffada440b03bf3a060948c5b477709aa8b27926e8d1adba2db75612cca",
    "Erdos1186Certified.anyRange._f":
        "5a6b4a6ae0e89f72a1ecba8628b73c881b529df85c9d9945313d0f44890aea7e",
    "Erdos1186Certified.binAt":
        "83133876b8cd2a1258cb87c62ed9809bc1931257025192ddf5d3a825722996a7",
    "Erdos1186Certified.cert35Data":
        "028de61477988a65927920101049e2e72d71e24a52d2e131bde5bbe81adb5d8c",
    "Erdos1186Certified.cert35Den":
        "8b7a24286742802db3faeeeaaa1322f9cef4b12f574b83746615c2f62e179a99",
    "Erdos1186Certified.cert35Num":
        "8945208afa906f947c7b327a5436e7a47f85a75d396ec091180c29de6c443507",
    "Erdos1186Certified.cert35RList":
        "bd4f540e55b02cbc3281dbbcd276c9067869de9c8da350337f00e77599988856",
    "Erdos1186Certified.cert41ClosedData":
        "4356df0c9d125013f27288060ee9fd4d0d1d758458d46beb97e2a4da61d7559a",
    "Erdos1186Certified.cert41ClosedDen":
        "a00989fd2251a5bfb9fab509fb86f56f0229d04791af52fd88d2937a43dbdbdf",
    "Erdos1186Certified.cert41ClosedNum":
        "0ea2b261dd59a7ccb3523500222960573ddafac64daa96b9c56fa1691aed3299",
    "Erdos1186Certified.cert41PlantedData":
        "8325af4d7921815473951e00d3d359b3afc80511ea31e38728b1ba2a9249a2f0",
    "Erdos1186Certified.cert41RList":
        "3c07a76df9a1644f97eb4ac921b32da1e8a0d6a0952a7f1ec47e32524636ef80",
    "Erdos1186Certified.cert41SharpData":
        "4d4556babd30ee6546b74953741e574cda7cd08964a036623a4ff00b6e58edb2",
    "Erdos1186Certified.cert41SharpDen":
        "80d6637dc44fb6fd61ad12e184dea8a75630e990c9e9ef98319751d9c094c6b4",
    "Erdos1186Certified.cert41SharpNum":
        "bfdb93fb05edf783a1a7a436dad6c233600a579984a7ae47ec9020bcf6262395",
    "Erdos1186Certified.cert41TList":
        "b1c199b6286e8eec59277dfb6d0692bdd180a7be28dfa22953e0a87c12abdd2d",
    "Erdos1186Certified.cert41WList":
        "12744dbe27222d00e1fd3c67d038429f2554ac61ce45989a6e1482185ce8fd5b",
    "Erdos1186Certified.cyclic11Pattern":
        "1b77dec41168c55654555ae9f5b787f825fb4291e923a1be860d0e86680c221a",
    "Erdos1186Certified.cyclic33Pattern":
        "8b11ca9dc2ae3d991d09acf8d402105b7253ee382bd81d35dc0462417a12b502",
    "Erdos1186Certified.cyclicMonoSum":
        "c7fbca586ab7c9e24cb6a242bb0e5b9b6d8bab3dd0c912eff4b3e8b0cfae4a0a",
    "Erdos1186Certified.cyclicOnesCount":
        "d431a802e97baaa4348dcf4a4311428d7b5e76db2eea7a1762912fec06ac60b0",
    "Erdos1186Certified.endsMono":
        "3c0ecde2bf5b68159ee3c25d6268de052f45e58ad5a35fa7e9b83ca710a3179e",
    "Erdos1186Certified.gramMat":
        "d388d681decb922c4cba76f16f03761ca6c41cd5c56a65e5c18342e828902363",
    "Erdos1186Certified.hasNoMono4AP":
        "bf7686c7245a41b764ce6b80853c86b1a21f5340bb7cffb4dd8c1f66bb294b5a",
    "Erdos1186Certified.inPolyBool":
        "72a48bc9476bce8c3e5c76d9861cc21c20cc7bc33673441be98468aaff393d14",
    "Erdos1186Certified.isMono4APBool":
        "6098a5ac22c7e9beb4b10fafc626e6110403559fb4baf23d13f3f9e74c0eb631",
    "Erdos1186Certified.isWinBool":
        "f6bd6f087b2d60ef7f25de4fc0097b3498b8156859ba72f699887c746c2a6174",
    "Erdos1186Certified.lemmaBValueMatches":
        "fc86d78feaf59a11fa320e9609443a5b13d33bd44e28fd9b06ec921a2e9da068",
    "Erdos1186Certified.listAllPos":
        "a87ed5c7a56da26efac1db51c3647b5411563488689606aa7e3f5869ecbce03f",
    "Erdos1186Certified.listAllPos._f":
        "e72eaf5065414ec589e6f80709ce2c4c1b86b0ba09b2de77849c293de2b1c556",
    "Erdos1186Certified.listGetD":
        "d322d9192167ec8b15c292b9f57f5cc856b44b336ddd25a47b8d35524a63864e",
    "Erdos1186Certified.listGetD._f":
        "1b427c24f72ca3ce1691fb55a7b8664e037f2479a97ac6d90fd475e8bd211b1e",
    "Erdos1186Certified.listGetD.match_1":
        "2c848e8b8d6e67830705018dadbd1706349f281c8bb4bf74d899265f8a25321c",
    "Erdos1186Certified.listSum":
        "4b2b28524d0297d5d47d0a52d8275c2cb987d8c8118ee3cda7b75eec59c3b10b",
    "Erdos1186Certified.listSum._f":
        "806c34d7d361866a5162d5f5baefd0a204b1c338c155be74490a6362e555087b",
    "Erdos1186Certified.listSum.match_1":
        "7462ec5bdffd0ad3c2e6103e2ca1d23a704fac644320853e113d94ea97a95233",
    "Erdos1186Certified.minusBlock":
        "2043d4808a9b46db0d10f2699bcae09bc6ac6ec8778a20d39b61d9b5911f105a",
    "Erdos1186Certified.mono4Sign":
        "b045260f5e3b65bd25b895001f2c768009eee5f24bf676f08408a47048ce4691",
    "Erdos1186Certified.monoCount4":
        "b24a7cb5f28635527392008ddd711515967856d57d17c746db8bd843e28f2a91",
    "Erdos1186Certified.nonCentroCounterex":
        "777b87dffae0dba4b1eaf33dc07900c51012cb38028e8d9887b449b04d94bfbc",
    "Erdos1186Certified.plusBlock":
        "54e5cef57c1295685ce179b760098b9789a9790f4c1cd0873e01db0cb8eeb4dd",
    "Erdos1186Certified.prsA":
        "1a4000383af3555f60de55c8ddb09414ba9a9d1c232be8afe5453bc34c6c1bcc",
    "Erdos1186Certified.prsB":
        "210c07db73fce46b522591af58434f3bb8ecd464de4df1f6edf5c72d4aa3ffd8",
    "Erdos1186Certified.prsL128Diag":
        "735a0a7c652e28402fddda77b2abedbc28e8b828f61ba1540a19f757b5a12453",
    "Erdos1186Certified.prsL128Half":
        "852ba7890706f6fc67fa4436f697313d934eb9e907903b96de251acaf139b989",
    "Erdos1186Certified.quadForm":
        "1f8b354750c85195f9cb9e4f73bb069f3514d58d7c918cf9af23618b263e5e71",
    "Erdos1186Certified.revMatrix":
        "e50b29a36f390fc2460292b424be5d681b979df3a7310e0e395daa4f5f2f6224",
    "Erdos1186Certified.setAt":
        "c35034702906c77eef3cd8d663a490ba7a774603e7e3b4b7007a54b6da36ad06",
    "Erdos1186Certified.signOf":
        "f9136d94027fc2725b4dfad5d3ec7b0a44407af665eab6bfaea796ad1b075e06",
    "Erdos1186Certified.stepMono":
        "1265b2b7dbb0e2d080da6ffbe6e6dbc9dd082327661c10dc7c3a68f9f0c7f5dd",
    "Erdos1186Certified.sumInt":
        "32bb09d85c16c6adffb3c38f54f47e948c767db6a80a17c3cecbe587cc4fb7aa",
    "Erdos1186Certified.sumInt._f":
        "2e63abece82d49f8a35cf6f4eee3fe20c45e11a5afca195482272818194e1021",
    "Erdos1186Certified.sumInt.match_1":
        "3a0a554bcddd82fbdbbd59ffe80fc598f331953bb9d41f78a8ff70c8bb6f253a",
    "Erdos1186Certified.sumOddParity":
        "2f31a9b547c15c0290d5ef0491f2046198f6ee0c7db7cc40ffd296b14f057a87",
    "Erdos1186Certified.sumRange":
        "bfbf0eaab8b5b9133992fc82d6c0746e0726b4a8fe92316618f3cfa6754f6b42",
    "Erdos1186Certified.sumRange._f":
        "8c0b43de9b71472824c644330a1d75168a3d51fb16a16dadb2255f0e29fc0a8b",
    "Erdos1186Certified.sumRange.match_1":
        "3f430b57c3f60bc0a899a786e90dd7b3db259b1aebe9ab4edda4463264b1c923",
    "Erdos1186Certified.vdwSearch":
        "90770263886257aece10481a1a9b1760e1822427f62c95ddea639287d809d075",
    "Erdos1186Certified.vdwSearch._f":
        "025653d436a31581e4def667086c2cff66a229c227f457e9343c341f45019d15",
    "Erdos1186Certified.vdwSearch.match_1":
        "354596478c48016605fb02ae25155bb8bf382eee1008573fc30be81f0009077c",
    "Erdos1186Certified.vdwWitness34":
        "3838d821a6717a712cf724e0866bc7f318c08ee9b0de31fa9f18cef398359f04",
    "Erdos1186Certified.winCount":
        "eb0ad0a80318045df7c2ba2b85f93413e542f227312829cc337ab23770406745",
}



class VerificationError(RuntimeError):
    """Raised whenever any verification check fails (never disabled by -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Stage 0: Zero AST Asserts, Disk Manifest, SHA256SUMS.txt
# ---------------------------------------------------------------------------

def check_zero_asserts() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(Path(__file__).name))
    assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(not assert_lines, f"Verifier contains Python AST assert statement(s) at lines {assert_lines}")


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
    require(actual_dirs == EXPECTED_DIRS, f"Bundle directory manifest mismatch: got {actual_dirs}, expected {EXPECTED_DIRS}")
    require(actual_files == EXPECTED_FILES, f"Bundle file manifest mismatch: got {actual_files}, expected {EXPECTED_FILES}")

    require(SHA256SUMS_PATH.is_file(), "Missing SHA256SUMS.txt")
    listed: dict[str, str] = {}
    for line_no, raw_line in enumerate(SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines(), 1):
        s = raw_line.strip()
        if not s:
            continue
        m = re.match(r"^([0-9a-f]{64})\s+(.+)$", s)
        require(m is not None, f"Malformed SHA256SUMS.txt line {line_no}: {s!r}")
        digest, rel = m.group(1), m.group(2).strip().replace("\\", "/")
        require(rel not in listed, f"Duplicate SHA256SUMS.txt entry: {rel}")
        listed[rel] = digest

    expected_sealed = sorted(f for f in EXPECTED_FILES if f != "SHA256SUMS.txt")
    require(sorted(listed) == expected_sealed, f"SHA256SUMS.txt coverage mismatch: {sorted(listed)} vs {expected_sealed}")

    for rel, want in sorted(listed.items()):
        got = sha256_file(BUNDLE_ROOT / rel)
        if plant == 7 and rel == "data/cert_vdw35_k29.json":
            raw = (BUNDLE_ROOT / rel).read_bytes()
            tampered = raw[:-1] + (b"X" if raw[-1:] != b"X" else b"Y")
            got = hashlib.sha256(tampered).hexdigest()
        require(got == want, f"SHA-256 mismatch on {rel}: expected {want}, got {got}")

    require(listed["data/cert_vdw35_k29.json"] == EXPECTED_CERT35_SHA256, "cert_vdw35_k29.json SHA-256 mismatch")
    require(listed["data/cert_m41_k10.json"] == EXPECTED_CERT41_SHA256, "cert_m41_k10.json SHA-256 mismatch")
    require(listed["data/prs_l128_z2_blocks.json"] == EXPECTED_PRS128_SHA256, "prs_l128_z2_blocks.json SHA-256 mismatch")
    return len(listed)


# ---------------------------------------------------------------------------
# Stage 1: Unconditional k = 4 Lemma B Certificate cert35 (m = 35, K = 29)
# ---------------------------------------------------------------------------

def vdw_search_full(m: int) -> tuple[bool, int, str | None]:
    """Exhaustive zero-symmetry search proving every 2-coloring of [0..m-1] has a mono 4-AP."""
    nodes = 0
    witness: str | None = None
    col = [0] * m

    def has_end(p: int, c: int) -> bool:
        max_s = p // 3
        for s in range(1, max_s + 1):
            if col[p - s] == c and col[p - 2 * s] == c and col[p - 3 * s] == c:
                return True
        return False

    def dfs(p: int) -> bool:
        nonlocal nodes, witness
        nodes += 1
        if p == m:
            witness = "".join(str(x) for x in col)
            return False
        for c in (0, 1):
            col[p] = c
            if not has_end(p, c):
                if not dfs(p + 1):
                    return False
        return True

    forced = dfs(0)
    return forced, nodes, witness


def has_no_mono_4ap_str(bits: str) -> bool:
    m = len(bits)
    for s in range(1, (m - 1) // 3 + 1):
        for i in range(m - 3 * s):
            c0 = bits[i]
            if bits[i + s] == c0 and bits[i + 2 * s] == c0 and bits[i + 3 * s] == c0:
                return False
    return True


def lemma_b_grid_max(m: int, K: int, R: list[int], W: list[list[int]]) -> int:
    """Exact evaluation of LemmaBData.val over all (s0, k0, sigma', j, left) grid states."""
    S = (m - 1) // 3
    Q = K * (m - 1)
    h_vals = sorted({(s0 + 1) * k0 for s0 in range(S) for k0 in range(K + 1)})
    rays = [(sigma, j) for sigma in range(1, S + 1) for j in range(m - 3 * sigma)]

    max_val = 0
    for H in h_vals:
        for left in (True, False):
            # Precompute active bin g(s, binAt(left, s, H)) for s = 1..S
            gs: list[tuple[int, int]] = []
            for s in range(1, S + 1):
                k = ((H - 1) // s) if (left and H > 0) else (0 if left else H // s)
                if 0 <= k < K:
                    w = R[k] * W[k][s - 1]
                    if w > 0:
                        gs.append((s, w))
            if not gs:
                continue
            for sigma, j in rays:
                total = 0
                for s, w in gs:
                    hi = min((s * j) // sigma, m - 1 - 3 * s)
                    if H == 0:
                        lo = 0
                    else:
                        num = max(0, Q * s * sigma - s * j * H)
                        lo = max(0, (m - 1) - (num // (H * sigma)))
                    cnt = hi + 1 - lo
                    if cnt > 0:
                        total += w * cnt
                if total > max_val:
                    max_val = total
    return max_val


def lemma_b_cov_point(m: int, K: int, R: list[int], W: list[list[int]], b: int, e: int, n: int) -> int:
    S = (m - 1) // 3
    Q = K * (m - 1)
    total = 0
    for k in range(K):
        rk = R[k]
        if rk == 0:
            continue
        for s in range(1, S + 1):
            if s * k * n < e * Q <= s * (k + 1) * n:
                w = rk * W[k][s - 1]
                if w == 0:
                    continue
                for i in range(m - 3 * s):
                    if i * e <= s * b and s * b + (m - 1 - i) * e <= s * n:
                        total += w
    return total


def lemma_b_exact_bound(m: int, K: int, R: list[int], t: list[int], A: int, B: int) -> F:
    Q = K * (m - 1)
    v_num = sum(R[k] * t[k] * (2 * Q - (m - 1) * (2 * k + 1)) for k in range(K))
    return F(v_num * A, 2 * Q * Q * B)


def verify_finite_n_charging(m: int, K: int, R: list[int], B: int, n: int) -> int:
    """Direct finite-n check of LOW <= MID <= B * monoCount4(n, c) on 6 concrete colorings."""
    Q = K * (m - 1)
    S = (m - 1) // 3
    p33 = [int(ch) for ch in "000100101110001001011100010110111"]

    def make_lcg(seed: int) -> list[int]:
        out = [0] * (n + 1)
        x = seed
        for idx in range(1, n + 1):
            x = (1103515245 * x + 12345) & 0x7FFFFFFF
            out[idx] = (x >> 16) & 1
        return out

    colorings = [
        [0] * (n + 1),
        [i & 1 for i in range(n + 1)],
        [1 if (i % 3 == 0) else 0 for i in range(n + 1)],
        [1 if (i % 7 in (1, 2, 4)) else 0 for i in range(n + 1)],
        [0] + [p33[(i - 1) % 33] for i in range(1, n + 1)],
        make_lcg(1186),
    ]

    for c_idx, col in enumerate(colorings):
        # Count mono 4-APs in [1..n]
        mono = 0
        for e in range(1, (n - 1) // 3 + 1):
            lim = n - 3 * e
            for b in range(1, lim + 1):
                c0 = col[b]
                if col[b + e] == c0 and col[b + 2 * e] == c0 and col[b + 3 * e] == c0:
                    mono += 1

        low = 0
        mid = 0
        for k in range(K):
            lo = (k * n) // Q
            hi = ((k + 1) * n) // Q
            rk = R[k]
            nk = 0
            for d in range(lo + 1, hi + 1):
                max_a = n - (m - 1) * d
                if max_a < 1:
                    continue
                nk += max_a
                # Check WindowMin and accumulate mid on every window (a, d)
                for a in range(1, max_a + 1):
                    w_cnt = 0
                    for s in range(1, S + 1):
                        sd = s * d
                        for i in range(m - 3 * s):
                            p0 = a + i * d
                            c0 = col[p0]
                            if col[p0 + sd] == c0 and col[p0 + 2 * sd] == c0 and col[p0 + 3 * sd] == c0:
                                w_cnt += 1
                    require(w_cnt >= 1, f"WindowMin violated on coloring #{c_idx}, bin {k}, window ({a},{d})")
                    mid += rk * w_cnt
            low += rk * nk

        high = B * mono
        require(low <= mid <= high, f"Finite-n chain failed on coloring #{c_idx}: LOW={low}, MID={mid}, HIGH={high}")
    return len(colorings)


def run_stage_1_cert35(plant: int = 0) -> dict:
    cert = json.loads(CERT35_PATH.read_text(encoding="utf-8"))
    m = int(cert["m"])
    K = int(cert["K"])
    R = [int(x) for x in cert["R"]]
    A = int(cert["A"])
    B = int(cert["B"])
    require(m == 35 and K == 29 and len(R) == 29 and A == 1 and B == 999984, "Unexpected cert35 parameters")
    require(all(r >= 0 for r in R), "cert35 R weights must be nonnegative")

    # Exhaustive W(2, 4) = 35 check (plant == 1 tests false W(2,4) <= 34)
    target_m = 34 if plant == 1 else 35
    forced, nodes, witness = vdw_search_full(target_m)
    require(forced, f"W(2,4) <= {target_m} search FAILED (found avoiding witness: {witness})")
    require(nodes == 20351, f"Unexpected W(2,4)=35 node count: {nodes} != 20351")

    w34 = cert["vdw_len34_avoiding_witness"]
    require(len(w34) == 34 and set(w34) <= {"0", "1"} and has_no_mono_4ap_str(w34), "Length-34 avoiding witness check failed")

    # Exhaustive cert35 grid check
    W_unif = [[1] * ((m - 1) // 3) for _ in range(K)]
    grid_max = lemma_b_grid_max(m, K, R, W_unif)
    b_check = (B - 1) if plant == 2 else B
    require(grid_max * A <= b_check, f"cert35 grid check FAILED: max_val*A={grid_max * A} > B={b_check}")
    require(grid_max == 999984, f"Unexpected cert35 grid max: {grid_max}")

    # Exact rational bound
    bound = lemma_b_exact_bound(m, K, R, [1] * K, A, B)
    want_num = 1230462 if plant == 4 else 1230461
    want_bound = F(want_num, 9531180832)
    require(bound == want_bound, f"cert35 exact bound mismatch: got {bound}, expected {want_bound}")
    require(F(129098, 10**9) < bound < F(129099, 10**9), "cert35 downward-truncation bracket failed")
    require(bound > F(5535, 1000) * F(1, 42875), "cert35 ratio > 5.535x classical 1/42875 failed")

    n_fin_checked = 0
    if plant == 0:
        n_fin_checked = verify_finite_n_charging(m, K, R, B, n=1500)

    return {
        "vdw_nodes": nodes,
        "grid_max": grid_max,
        "bound": bound,
        "finite_n_colorings": n_fin_checked,
    }


# ---------------------------------------------------------------------------
# Stage 2: Conditional cert41 (m = 41, K = 10), Prop A, Cyclic Constructions
# ---------------------------------------------------------------------------

def run_stage_2_cert41_propA_cyclic(plant: int = 0) -> dict:
    cert = json.loads(CERT41_PATH.read_text(encoding="utf-8"))
    m = int(cert["m"])
    K = int(cert["K"])
    S = int(cert["S"])
    Q = int(cert["Q"])
    W = [[int(x) for x in row] for row in cert["W"]]
    cert_den = int(cert["cert_den"])
    R = [int(x) for x in cert["R"]]
    t = [int(x) for x in cert["t"]]
    rho = [F(s) for s in cert["rho"]]

    require(m == 41 and K == 10 and S == 13 and Q == 400, "Unexpected cert41 parameters")
    require(len(W) == K and all(len(row) == S and all(v >= 0 for v in row) for row in W), "Invalid cert41 W matrix")
    require(len(R) == K and len(t) == K and len(rho) == K, "Invalid cert41 array lengths")
    for k in range(K):
        require(rho[k] * cert_den == R[k], f"cert41 rho[{k}] * cert_den != R[{k}]")

    # Exhaustive half-open coverage grid for cert41
    grid_max = lemma_b_grid_max(m, K, R, W)
    kcov_sharp_computed = F(grid_max, cert_den)
    kcov_sharp_want = F(cert["Kcov_halfopen_sharp"])
    kcov_closed_padded = F(cert["Kcov_closed_padded"])
    kcov_closed_exact = F(cert["Kcov_closed_exact_max"])

    require(kcov_sharp_computed == kcov_sharp_want == F(780990, 790457),
            f"cert41 sharp grid max mismatch: {kcov_sharp_computed} != {kcov_sharp_want}")
    require(kcov_sharp_computed < kcov_closed_exact < kcov_closed_padded, "cert41 Kcov ordering failed")

    closed_A, closed_B = int(cert["closed_A"]), int(cert["closed_B"])
    sharp_A, sharp_B = int(cert["sharp_A"]), int(cert["sharp_B"])
    require(grid_max * closed_A <= closed_B and grid_max * sharp_A <= sharp_B, "cert41 grid bound check failed")

    b_closed = lemma_b_exact_bound(m, K, R, t, closed_A, closed_B)
    b_sharp = lemma_b_exact_bound(m, K, R, t, sharp_A, sharp_B)
    require(b_closed == F(cert["exact_bound_closed"]), f"cert41 closed bound mismatch: {b_closed}")
    require(b_sharp == F(cert["exact_bound_sharp"]), f"cert41 sharp bound mismatch: {b_sharp}")
    require(F(468160, 10**9) < b_closed < F(468161, 10**9), "cert41 closed truncation bracket failed")
    require(F(471206, 10**9) < b_sharp < F(471207, 10**9), "cert41 sharp truncation bracket failed")
    require(b_sharp > F(2020, 100) * F(1, 42875), "cert41 sharp ratio > 20.20x classical 1/42875 failed")

    # Planted cert41 counterexample at (500, 1, 1000)
    planted_A, planted_B = int(cert["planted_A"]), int(cert["planted_B"])
    cov_pt = lemma_b_cov_point(m, K, R, W, 500, 1, 1000)
    if plant == 3:
        require(cov_pt * planted_A <= planted_B,
                f"NC3 planted cert41 coverage rejected at (500,1,1000): {cov_pt * planted_A} > {planted_B}")
    else:
        require(cov_pt * planted_A > planted_B, "Expected cert41Planted violation at (500, 1, 1000)")

    # Proposition A: exact degree-<= 3 minorant obstacle on {-1,+1}^4
    odd_pts: list[tuple[int, int, int, int]] = []
    for y1 in (-1, 1):
        for y2 in (-1, 1):
            for y3 in (-1, 1):
                for y4 in (-1, 1):
                    mono = 1 if (y1 == y2 == y3 == y4) else 0
                    e2 = y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4
                    prod4 = y1 * y2 * y3 * y4
                    require(8 * mono == 1 + e2 + prod4, f"Prop A Walsh identity failed at {(y1, y2, y3, y4)}")
                    if prod4 == -1:
                        require(mono == 0, f"Odd-parity point unexpectedly mono: {(y1, y2, y3, y4)}")
                        odd_pts.append((y1, y2, y3, y4))
    require(len(odd_pts) == 8, f"Expected 8 odd-parity points, got {len(odd_pts)}")
    for mask in range(1, 15):  # all 14 non-constant deg <= 3 Walsh characters
        s_char = 0
        for pt in odd_pts:
            val = 1
            for bit in range(4):
                if mask & (1 << bit):
                    val *= pt[bit]
            s_char += val
        require(s_char == 0, f"Nonzero odd-parity moment on deg<=3 mask {mask}: {s_char}")

    # Cyclic constructions (period-33 & period-11)
    cyc = cert["cyclic_constructions"]
    p33 = cyc["period_33_pattern"]
    p11 = cyc["period_11_pattern"]
    require(len(p33) == 33 and len(p11) == 11, "Unexpected cyclic pattern lengths")

    def cyclic_mono_sum(pat: str) -> int:
        N = len(pat)
        tot = 0
        for r in range(N):
            for x in range(N):
                c0 = pat[x]
                if pat[(x + r) % N] == c0 and pat[(x + 2 * r) % N] == c0 and pat[(x + 3 * r) % N] == c0:
                    tot += 1
        return tot

    s33 = cyclic_mono_sum(p33)
    s11 = cyclic_mono_sum(p11)
    require(s33 == 93 and F(s33, 6 * 33 * 33) == F(31, 2178), f"Period-33 mismatch: s33={s33}")
    require(F(1, 72) < F(31, 2178) < F(142333, 10**7) and F(142332, 10**7) < F(31, 2178), "Period-33 bracket failed")
    require(s11 == 11 and p11.count("1") == 5 and F(s11, 6 * 11 * 11) == F(1, 66), f"Period-11 mismatch: s11={s11}")
    require(F(1, 66) < F(5**4 + 6**4, 6 * 11**4) == F(1921, 87846), "Period-11 random comparison failed")

    # Exact finite count for period-33 at n = 3300
    n3300 = 3300
    c33 = [p33[(i - 1) % 33] for i in range(1, n3300 + 1)]
    cnt3300 = 0
    for e in range(1, (n3300 - 1) // 3 + 1):
        lim = n3300 - 3 * e
        for b in range(lim):
            c0 = c33[b]
            if c33[b + e] == c0 and c33[b + 2 * e] == c0 and c33[b + 3 * e] == c0:
                cnt3300 += 1
    require(cnt3300 == 153351, f"Period-33 n=3300 count mismatch: {cnt3300} != 153351")

    # Full strict ordering chain
    b35 = F(1230461, 9531180832)
    require(F(1, 42875) < b35 < b_closed < b_sharp < F(1, 72) < F(31, 2178) < F(1, 66) < F(1, 48),
            "Strict delta_4 ordering chain failed")

    return {
        "kcov_sharp": kcov_sharp_computed,
        "bound_closed": b_closed,
        "bound_sharp": b_sharp,
        "cyc33_n3300": cnt3300,
    }


# ---------------------------------------------------------------------------
# Stage 3: k = 3 Parrilo-Robertson-Saracino Aut(A) = Z_2 & L = 128 Witness
# ---------------------------------------------------------------------------

def build_prs_A(L: int) -> list[list[int]]:
    B = [[1 if (j + 2 <= 2 * (i + 1) <= j + L + 1) else 0 for j in range(L)] for i in range(L)]
    return [[B[i][j] + B[j][i] for j in range(L)] for i in range(L)]


def wl_refine(A: list[list[int]], init_colors: list[int]) -> list[int]:
    L = len(A)
    colors = list(init_colors)
    while True:
        sigs = [
            (colors[i], tuple(sorted((A[i][j], colors[j]) for j in range(L))))
            for i in range(L)
        ]
        uniq = sorted(set(sigs))
        cmap = {s: idx for idx, s in enumerate(uniq)}
        new_colors = [cmap[s] for s in sigs]
        if new_colors == colors:
            return colors
        colors = new_colors


def check_aut_z2(L: int) -> tuple[int, int]:
    """Prove |Aut(A_L)| = 2 via reversal invariance + WL color refinement + fixing vertex 0."""
    A = build_prs_A(L)
    # Check reversal invariance
    for i in range(L):
        for j in range(L):
            require(A[L - 1 - i][L - 1 - j] == A[i][j], f"Reversal invariance failed at L={L}, ({i},{j})")

    # Count cyclic shift mismatches
    shift_diff = 0
    for i in range(L):
        for j in range(L):
            if A[(i + 1) % L][(j + 1) % L] != A[i][j]:
                shift_diff += 1

    # WL refinement from uniform coloring -> L/2 mirror orbits of size 2
    c1 = wl_refine(A, [0] * L)
    by_col: dict[int, list[int]] = {}
    for i, c in enumerate(c1):
        by_col.setdefault(c, []).append(i)
    require(len(by_col) == L // 2, f"Expected {L // 2} mirror orbits at L={L}, got {len(by_col)}")
    for members in by_col.values():
        require(len(members) == 2 and members[0] + members[1] == L - 1, f"Non-mirror orbit at L={L}: {members}")

    # Individualize vertex 0 -> all L vertices become singletons, so stabilizer is trivial -> |Aut| = 2
    init2 = [c1[i] * 2 + (1 if i == 0 else 0) for i in range(L)]
    c2 = wl_refine(A, init2)
    require(len(set(c2)) == L, f"Fixing vertex 0 did not split all orbits at L={L}: {len(set(c2))} colors")
    return 2, shift_diff


def bareiss_strict_pd(mat: list[list[int]]) -> tuple[int, int]:
    """Exact fraction-free Bareiss symmetric elimination; requires every pivot strictly > 0."""
    n = len(mat)
    M = [list(row) for row in mat]
    prev_p = 1
    max_bits = 0
    exact_divs = 0
    for k in range(n):
        p = M[k][k]
        require(p > 0, f"Bareiss PSD failure: non-positive pivot {p} at index {k}")
        if p.bit_length() > max_bits:
            max_bits = p.bit_length()
        for i in range(k + 1, n):
            mik = M[i][k]
            for j in range(i, n):
                num = p * M[i][j] - mik * M[k][j]
                q, rem = divmod(num, prev_p)
                require(rem == 0, f"Bareiss non-exact division at ({k},{i},{j}): rem={rem}")
                M[i][j] = q
                M[j][i] = q
                exact_divs += 1
        prev_p = p
    return max_bits, exact_divs


def run_stage_3_prs128(plant: int = 0) -> dict:
    data = json.loads(PRS128_PATH.read_text(encoding="utf-8"))
    L = int(data["L"])
    m = int(data["block_order"])
    d_den = int(data["d_denominator"])
    d_num = [int(x) for x in data["d_numerators"]]
    require(L == 128 and m == 64 and d_den == 4 and len(d_num) == 128, "Unexpected L=128 witness parameters")
    require(d_num == list(reversed(d_num)), "L=128 diagonal is not a palindrome")
    require(all(x > 0 for x in d_num), "L=128 diagonal has non-positive entry")
    require(sum(d_num) == 5456 and F(sum(d_num), d_den) == F(1364, 1), "L=128 diagonal sum mismatch")

    sum_d = F(sum(d_num), d_den)
    prs_bound = (F(3, 8) - (F(1, 4 * L) + F(1, 4) + sum_d / (4 * L * L))) / 2
    require(prs_bound == F(1675, 32768) == F(data["exact_lower_bound"]), f"L=128 PRS bound mismatch: {prs_bound}")

    # Exact automorphism group & cyclic-shift controls
    aut64, shift64 = check_aut_z2(64)
    aut128, shift128 = check_aut_z2(128)
    require(aut64 == 2 and shift64 == 248, f"L=64 symmetry mismatch: aut={aut64}, shift={shift64}")
    require(aut128 == 2 and shift128 == 504, f"L=128 symmetry mismatch: aut={aut128}, shift={shift128}")

    # Build 4 * (A_128 + diag(d)) and its 64x64 plus/minus integer blocks
    A128 = build_prs_A(L)
    M_full = [[4 * A128[i][j] + (d_num[i] if i == j else 0) for j in range(L)] for i in range(L)]
    M_plus = [[M_full[i][j] + M_full[i][L - 1 - j] for j in range(m)] for i in range(m)]
    M_minus = [[M_full[i][j] - M_full[i][L - 1 - j] for j in range(m)] for i in range(m)]

    # Exact rational Gram reconstruction check on both 64x64 blocks
    for label, M_blk in (("plus", M_plus), ("minus", M_minus)):
        blk = data[label]
        w_list = [F(num, den) for num, den in blk["weights"]]
        F_mat = [[F(num, den) for num, den in row] for row in blk["factor"]]
        require(len(w_list) == m and len(F_mat) == m and all(len(r) == m for r in F_mat),
                f"Malformed {label} Gram block shape")
        require(all(w > 0 for w in w_list), f"Non-positive weight in {label} Gram block")
        for i in range(m):
            fi = F_mat[i]
            for j in range(i, m):
                fj = F_mat[j]
                got = sum(fi[k] * w_list[k] * fj[k] for k in range(m))
                want = F(M_blk[i][j], 1)
                require(got == want, f"Gram mismatch on {label} block at ({i},{j}): got {got}, want {want}")

    if plant == 5:
        M_plus[0][0] = -1000
    bits_p, divs_p = bareiss_strict_pd(M_plus)
    bits_m, divs_m = bareiss_strict_pd(M_minus)
    require(bits_p == 326 and divs_p == 43680, f"M_+ Bareiss mismatch: bits={bits_p}, divs={divs_p}")
    require(bits_m == 316 and divs_m == 43680, f"M_- Bareiss mismatch: bits={bits_m}, divs={divs_m}")

    # Direction-trap asymmetric control: shift d_num[9] onto its mirror d_num[118]
    d_asym = list(d_num)
    d_asym[118] += d_asym[9]
    d_asym[9] = 0
    d_avg = [F(d_asym[i] + d_asym[L - 1 - i], 2) for i in range(L)]
    require(all(d_avg[i] == d_num[i] for i in range(L)), "Direction-trap average did not recover palindrome")
    M_asym = [[4 * A128[i][j] + (d_asym[i] if i == j else 0) for j in range(L)] for i in range(L)]

    if plant == 6:
        # NC6: falsely demand asymmetric M_asym be PSD
        bareiss_strict_pd(M_asym)
    else:
        asym_rejected = False
        try:
            bareiss_strict_pd(M_asym)
        except VerificationError:
            asym_rejected = True
        require(asym_rejected, "Direction-trap asymmetric matrix unexpectedly passed Bareiss PSD")

    return {
        "prs_bound": prs_bound,
        "bits_plus": bits_p,
        "bits_minus": bits_m,
        "divs_total": divs_p + divs_m,
    }


# ---------------------------------------------------------------------------
# Stage 4: Manuscript, README, Bridge & Lean Header Axiom Parity
# ---------------------------------------------------------------------------

def check_lean_header_axiom_parity(
    lean_src: str,
    expected_empty_count: int,
    expected_propext_count: int,
    expected_pq_count: int,
) -> None:
    """Enforce that lean/Erdos1186Certified.lean's header comment agrees with the actual axiom breakdown."""
    m = re.search(r"/-(.*?)-/", lean_src, re.S)
    require(m is not None, "lean/Erdos1186Certified.lean missing leading /- ... -/ header comment")
    header = m.group(1)
    require(
        bool(re.search(r"(?:zero|0)\s+`?Classical\.choice`?", header, re.I)),
        "lean/Erdos1186Certified.lean header missing explicit zero Classical.choice statement",
    )
    if expected_pq_count > 0:
        require(
            not re.search(r"(?:zero|0)\s+`?Quot\.sound`?", header, re.I),
            "lean/Erdos1186Certified.lean header falsely claims zero Quot.sound while "
            f"{expected_pq_count} target theorem(s) depend on [propext, Quot.sound]",
        )
        require(
            f"{expected_empty_count} targets axiom-free (`[]`)" in header
            and f"{expected_propext_count} target `[propext]`" in header
            and f"{expected_pq_count} targets `[propext, Quot.sound]`" in header,
            "lean/Erdos1186Certified.lean header missing exact axiom breakdown "
            f"({expected_empty_count} [], {expected_propext_count} [propext], {expected_pq_count} [propext, Quot.sound])",
        )


def run_stage_4_parity(plant: int = 0) -> dict[str, str]:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    lean_src = (LEAN_DIR / "Erdos1186Certified.lean").read_text(encoding="utf-8")

    if plant == 8:
        ms = ms.replace("1230461/9531180832", "1230462/9531180832", 1)
    elif plant == 9:
        lean_src = lean_src.replace(
            "Zero `Classical.choice`; 2 targets axiom-free (`[]`), 1 target `[propext]`, 9 targets `[propext, Quot.sound]`",
            "Zero `Classical.choice`, zero `Quot.sound`",
            1,
        )

    for label, txt in (("MANUSCRIPT.md", ms), ("README.md", rd)):
        for tok in (
            "1230461/9531180832",
            "0.000129098",
            "0.000468160",
            "0.000471206",
            "31/2178",
            "1/72",
            "1675/32768",
            "20,351",
            "999,984",
            str(EXPECTED_LEAN_CONSTANTS),
            EXPECTED_CERT35_SHA256,
            EXPECTED_CERT41_SHA256,
            EXPECTED_PRS128_SHA256,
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

    ms_h1 = next((ln for ln in ms.splitlines() if ln.startswith("# ")), "")
    rd_h1 = next((ln for ln in rd.splitlines() if ln.startswith("# ")), "")
    require(bool(ms_h1) and ms_h1 == rd_h1, f"H1 title mismatch between MANUSCRIPT.md and README.md: {ms_h1!r} vs {rd_h1!r}")
    require("1230461/9531180832" in ms_h1 and "1230462/9531180832" not in ms_h1, f"MANUSCRIPT.md H1 bound drift: {ms_h1!r}")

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
    require(n_empty == 2 and n_propext == 1 and n_pq == 9,
            f"Bridge axiom breakdown mismatch: []={n_empty}, [propext]={n_propext}, [propext, Quot.sound]={n_pq}")
    check_lean_header_axiom_parity(lean_src, n_empty, n_propext, n_pq)
    return bridge_axioms


# ---------------------------------------------------------------------------
# Stage 5: Planted Python Negative Controls (Isolated `python -O -I`)
# ---------------------------------------------------------------------------

def run_stage_5_planted_python() -> int:
    total_controls = 9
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
# Stage 6: Standalone Zero-Mathlib Lean 4.34.1 Kernel Replay (B3+ & B4+)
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
    print(f"  [Stage 6 Lean] LEAN_VERSION_OK ({ver_str} | sha256={lean_sha[:16]}...)")

    with tempfile.TemporaryDirectory(prefix="gcy_erdos1186_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in ("Erdos1186Certified.lean", "Erdos1186Certified_planted_fail.lean", "CheckReplay.lean"):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = build_lean_env(lean_bin, tmp)

        comp = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "Erdos1186Certified.olean"),
                str(tmp / "Erdos1186Certified.lean"),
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
        print("  [Stage 6 Lean] LEAN_COMPILE_OK (0 errors, 0 warnings)")

        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "--emit-canonical", "Erdos1186Certified", *LEAN_TARGETS],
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

        empty_cnt = 0
        propext_cnt = 0
        pq_cnt = 0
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
        require(empty_cnt == 2 and propext_cnt == 1 and pq_cnt == 9,
                f"Unexpected axiom breakdown: []={empty_cnt}, [propext]={propext_cnt}, [propext, Quot.sound]={pq_cnt}")
        check_lean_header_axiom_parity(
            (LEAN_DIR / "Erdos1186Certified.lean").read_text(encoding="utf-8"),
            empty_cnt,
            propext_cnt,
            pq_cnt,
        )

        # Independent Python SHA-256 verification of emitted CANONICAL_TARGET and CANONICAL_HELPER expressions
        seen_canon_targets: set[str] = set()
        seen_canon_helpers: set[str] = set()
        for raw_ln in rep.stdout.splitlines():
            ln = raw_ln.strip()
            if ln.startswith("CANONICAL_TARGET "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected canonical target: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                require(
                    py_h == PINNED_LEAN_TARGET_TYPE_SHA256[nm],
                    f"Python canonical target SHA-256 mismatch on {nm}: got {py_h}",
                )
                seen_canon_targets.add(nm)
            elif ln.startswith("CANONICAL_HELPER "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_HELPER_DEF_SHA256, f"Unexpected canonical helper: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                require(
                    py_h == PINNED_LEAN_HELPER_DEF_SHA256[nm],
                    f"Python canonical helper SHA-256 mismatch on {nm}: got {py_h}",
                )
                seen_canon_helpers.add(nm)

        require(
            seen_canon_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256),
            f"Missing canonical targets: {sorted(set(PINNED_LEAN_TARGET_TYPE_SHA256) - seen_canon_targets)}",
        )
        require(
            seen_canon_helpers == set(PINNED_LEAN_HELPER_DEF_SHA256),
            f"Missing canonical helpers: {sorted(set(PINNED_LEAN_HELPER_DEF_SHA256) - seen_canon_helpers)}",
        )

        replay_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")]
        require(len(replay_lines) == 1, f"Missing KERNEL_REPLAY_OK in replay output: {rep.stdout}")
        rl = replay_lines[0]
        require(
            f"constants={EXPECTED_LEAN_CONSTANTS}" in rl
            and "targets=12" in rl
            and "pinnedTypes=12" in rl
            and f"pinnedHelpers={len(PINNED_LEAN_HELPER_DEF_SHA256)}" in rl
            and "classicalChoice=0" in rl
            and "trustLevel=0" in rl,
            f"Unexpected replay summary: {rl}",
        )
        print(
            f"  [Stage 6 Lean] {rl} (2 axioms=[], 1 axioms=[propext], 9 axioms=[propext, Quot.sound], "
            f"bridge axiom cross-check 12/12 OK, Python SHA-256 cross-check 12+{len(PINNED_LEAN_HELPER_DEF_SHA256)}/"
            f"{12 + len(PINNED_LEAN_HELPER_DEF_SHA256)} OK)"
        )

        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "Erdos1186Certified_planted_fail.lean")],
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
        require(refuted == 6, f"Expected 6/6 standalone planted Lean controls refuted by decide, saw {refuted}:\n{p_out}")
        print(f"  [Stage 6 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (6/6 standalone controls refuted, exit={plant_proc.returncode})")


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert pure-Python stdlib + Lean 4.34.1 offline verifier for gcy-p70-erdos1186-delta4-v1."
    )
    ap.add_argument("--exact-stdlib", action="store_true", help="Explicitly confirm pure-Python stdlib exact mode (always active)")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation and kernel replay stage")
    ap.add_argument("--only-lean", action="store_true", help="Run integrity, parity, and Lean 4.34.1 replay stages only")
    ap.add_argument("--skip-planted", action="store_true", help="Skip spawning isolated planted Python negative controls")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fails closed if invalid)")
    ap.add_argument("--plant", type=int, default=0, help="Run isolated planted Python negative control 1..9")
    args = ap.parse_args()

    t0 = time.perf_counter()
    try:
        if args.plant != 0:
            p = args.plant
            if p == 7:
                check_manifest_and_sha256(plant=7)
            elif p in (1, 2, 4):
                run_stage_1_cert35(plant=p)
            elif p == 3:
                run_stage_2_cert41_propA_cyclic(plant=3)
            elif p in (5, 6):
                run_stage_3_prs128(plant=p)
            elif p in (8, 9):
                run_stage_4_parity(plant=p)
            else:
                raise VerificationError(f"Unknown planted control id: {p}")
            sys.stderr.write(f"ERROR: Planted control NC{p} unexpectedly succeeded\n")
            return 2

        require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p70-erdos1186-delta4-v1 ({mode}, exact-stdlib=True)")

        ts = time.perf_counter()
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256(plant=0)
        dt0 = time.perf_counter() - ts
        print(
            f"  [Stage 0 Integrity] PASS ({dt0:.2f}s): AST_ASSERTS=0 | exact {len(EXPECTED_FILES)} files & "
            f"{len(EXPECTED_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed} sealed) | 3/3 data JSON hashes pinned"
        )

        if not args.only_lean:
            ts = time.perf_counter()
            s1 = run_stage_1_cert35(plant=0)
            dt1 = time.perf_counter() - ts
            print(
                f"  [Stage 1 k=4 Unconditional cert35] PASS ({dt1:.2f}s): W(2,4)=35 full search ({s1['vdw_nodes']:,} nodes) & len-34 witness OK | "
                f"grid max={s1['grid_max']:,} | exact bound={s1['bound']} (> 0.000129098, > 5.535x 1/42875) | "
                f"n=1500 chain {s1['finite_n_colorings']}/6 OK"
            )

            ts = time.perf_counter()
            s2 = run_stage_2_cert41_propA_cyclic(plant=0)
            dt2 = time.perf_counter() - ts
            print(
                f"  [Stage 2 k=4 Conditional cert41, Prop A & Cyclic] PASS ({dt2:.2f}s): sharp Kcov={s2['kcov_sharp']} | "
                f"closed > 0.000468160, sharp > 0.000471206 (CONDITIONAL on WindowMin) | planted (500,1,1000) violated | "
                f"Prop A 16/16 & 14/14 moments OK | cyclic-33 31/2178 (n=3300: {s2['cyc33_n3300']:,}) & cyclic-11 1/66 OK"
            )

            ts = time.perf_counter()
            s3 = run_stage_3_prs128(plant=0)
            dt3 = time.perf_counter() - ts
            print(
                f"  [Stage 3 k=3 Aut(A)=Z2 & L=128 PSD] PASS ({dt3:.2f}s): |Aut(A_64)|=|Aut(A_128)|=2 (shifts 248/504) | "
                f"L=128 bound={s3['prs_bound']} | 2x(64x64) exact Gram 0/8192 errs & 128/128 w>0 | "
                f"Bareiss 128/128 pos pivots ({s3['divs_total']:,} exact divs, bits {s3['bits_plus']}/{s3['bits_minus']}) | direction-trap caught"
            )

        ts = time.perf_counter()
        bridge_axioms = run_stage_4_parity(plant=0)
        dt4 = time.perf_counter() - ts
        print(
            f"  [Stage 4 Parity] PASS ({dt4:.2f}s): Computed <-> Lean header & axioms <-> MANUSCRIPT.md <-> README.md exact parity "
            f"({len(bridge_axioms)}/12 bridge axioms parsed)"
        )

        n_planted = 0
        if not args.only_lean and not args.skip_planted:
            ts = time.perf_counter()
            n_planted = run_stage_5_planted_python()
            dt5 = time.perf_counter() - ts
            print(
                f"  [Stage 5 Planted Python] PASS ({dt5:.2f}s): {n_planted}/{n_planted} isolated "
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
        dt6 = time.perf_counter() - ts
        print(
            f"ALL_BUNDLE_CHECKS_PASSED (exact_stdlib=1 planted_python={n_planted} planted_lean=6 "
            f"lean_sec={dt6:.2f}s elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
