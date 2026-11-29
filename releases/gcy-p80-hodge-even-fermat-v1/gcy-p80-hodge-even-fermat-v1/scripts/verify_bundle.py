#!/usr/bin/env python3
"""Standalone zero-assert, zero-dependency pure-Python 3 stdlib + Lean 4.34.1 offline verifier
for gcy-p80-hodge-even-fermat-v1.

Strict invariants:
  - 100% pure Python 3 standard library ONLY (0 third-party imports in BOTH default and --exact-stdlib modes).
  - 0 Python AST `assert` statements (safe under `python -B -O -I`).
  - `zero_write=True`: writes 0 bytes inside the unpacked bundle directory (all Lean builds run in a temp dir).
  - Stages:
      Stage 0: Zero AST asserts, exact bundle manifest (9 files, 3 dirs), 1-to-1 SHA256SUMS.txt (8/8),
               and pinned SHA-256 of data/hodge_even_certificates.json.
      Stage 1: Odd-degree litmus reconciliation (89 levels 21 <= m <= 199, m != 23 -> 78,299 exact;
               planted non-Hodge NC rejected at m = 33; live from-scratch orbit enumeration on
               {33, 39, 45, 51}; m = 33 -> 66 lift, m = 45 & 105 5-dist, m = 39 *-splits, and
               m = 51 fourfold quasi-decomp vs gcy-p74 length-10 eightfold).
      Stage 2: Even-degree fourfold closures across [4, 150] (70/74 closed, 4 open: {70, 110, 114, 140};
               live from-scratch enumeration of ALL 15 target closed even fourfolds [798 primitive
               indecomposable orbits: 708 quasi + 1 Aoki 5-dist + 89 two-pair (83 direct + 6 chained),
               0 walls left]; m = 132 4*orb33 closure; parametric 4r family 5 <= r <= 50 + small-r
               non-triviality classification across 5 <= r <= 200; live enumeration of {70, 110, 114}).
      Stage 3: Exhaustive 105-tree Shioda-Katsura routing across ALL 8 certified even-degree gap classes
               (840/840 trees live-replayed, 0/840 in Buckets 0-3, Zero-Repetition Lemma checked on every
               tree, exact d_min histograms & Weil counts verified); live enumeration of ALL 700 + 1,648 +
               1,799 = 4,147 Hodge (1,1) quadruples annihilated by phi_70, phi_110, phi_114 + exact Q-ranks
               (17, 27, 37) of the Lean basis quadruples, single wall reps (21, 33, 38), and full
               (Z/mZ)^x wall unit orbits (22, 34, 38) + all 5-dists + 0/7 tested lifts closing; exact
               full-(Z/mZ)^x isogeny replay of sharpened sixfold reductions on X_44^6 (21) and X_52^6 (18).
      Stage 4: Verbatim Lean-to-JSON parity on duals, basis quads, all 8 gap SK trees, and sharpened
               sixfold triples; required numeric/author parity and RC1 B1 negative regression guard
               across MANUSCRIPT.md and README.md; 1-to-1 [1]-[27] reference parity and hygiene checks.
      Stage 5: 12/12 isolated `python -B -O -I` planted Python negative controls rejected (exit 1).
      Stage 6: Standalone zero-Mathlib Lean 4.34.1 B3+/B4+ verification in temp dir (fail-closed --lean
               and LEAN_BIN, PATH prepend, lean --version check, -DwarningAsError=true, CheckReplay at
               trustLevel = 0: 140 constants, 30/30 DECL_TYPE + 50/50 LOCAL_DECL SHA-256 pins verified,
               0 Classical.choice, exact axioms 8 [] / 17 [propext] / 5 [propext, Quot.sound], and
               10/10 planted Lean controls refuted by kernel decide with rc != 0).
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
import itertools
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
from typing import Dict, List, Set, Tuple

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
MASTER_CERT_PATH = DATA_DIR / "hodge_even_certificates.json"
LEAN_MAIN_PATH = LEAN_DIR / "HodgeEvenFermatCertified.lean"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_TOTAL_CONSTANTS = 140
EXPECTED_DATA_SHA256 = 'a331c84ac2e19a539990c714e47d29490507e672b9470762b3c035d66b30f170'

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/hodge_even_certificates.json",
    "lean/CheckReplay.lean",
    "lean/HodgeEvenFermatCertified.lean",
    "lean/HodgeEvenFermatCertified_planted_fail.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

LEAN_TARGETS: List[str] = ['HodgeEvenFermatCertified.sign_double_forces_opposite',
 'HodgeEvenFermatCertified.zero_repetition_of_nondivisorial_four_signs',
 'HodgeEvenFermatCertified.evalWeight_append',
 'HodgeEvenFermatCertified.two_pair_step_preserves_weight',
 'HodgeEvenFermatCertified.weight_preserving_reach_eq',
 'HodgeEvenFermatCertified.obstruction_blocks_reach',
 'HodgeEvenFermatCertified.mod4r_shift2r_pair_sum',
 'HodgeEvenFermatCertified.parametric_4r_gamma4_hodge_sum',
 'HodgeEvenFermatCertified.parametric_4r_two_pair_weight_identity',
 'HodgeEvenFermatCertified.cert_odd_m33_lift66_two_pair_closure',
 'HodgeEvenFermatCertified.cert_odd_m51_fourfold_vs_eightfold_separation',
 'HodgeEvenFermatCertified.cert_odd_m45_and_m105_two_pair_5dist_closures',
 'HodgeEvenFermatCertified.cert_odd_m39_star_splits',
 'HodgeEvenFermatCertified.cert_even_44_52_fourfold_two_pair_closures',
 'HodgeEvenFermatCertified.cert_even_open_65_150_fourfold_closures_batch1',
 'HodgeEvenFermatCertified.cert_even_open_65_150_fourfold_closures_batch2',
 'HodgeEvenFermatCertified.cert_even_m130_5dist_and_m132_imprim_4x33',
 'HodgeEvenFermatCertified.cert_W70_sparse_dual_obstruction',
 'HodgeEvenFermatCertified.cert_W110_sparse_dual_obstruction',
 'HodgeEvenFermatCertified.cert_W114_sparse_dual_obstruction',
 'HodgeEvenFermatCertified.cert_gap1_W_70_m70_cm_factor_dmin29',
 'HodgeEvenFermatCertified.cert_gap2_W_70_m210_cm_factor_dmin36',
 'HodgeEvenFermatCertified.cert_gap3_W_110_m110_cm_factor_dmin40',
 'HodgeEvenFermatCertified.cert_gap4_W_110_m110_cm_factor_dmin60',
 'HodgeEvenFermatCertified.cert_gap5_W_110_m220_cm_factor_dmin60',
 'HodgeEvenFermatCertified.cert_gap6_W_114_m114_cm_factor_dmin54',
 'HodgeEvenFermatCertified.cert_gap7_W_114_m114_cm_factor_dmin42',
 'HodgeEvenFermatCertified.cert_gap8_W_114_m114_cm_factor_dmin42',
 'HodgeEvenFermatCertified.cert_sixfold_X44_isogeny_sharpened_dmin21',
 'HodgeEvenFermatCertified.cert_sixfold_X52_isogeny_sharpened_dmin18']

EXPECTED_TARGET_AXIOMS: Dict[str, str] = {'HodgeEvenFermatCertified.cert_W110_sparse_dual_obstruction': 'propext',
 'HodgeEvenFermatCertified.cert_W114_sparse_dual_obstruction': 'propext',
 'HodgeEvenFermatCertified.cert_W70_sparse_dual_obstruction': 'propext',
 'HodgeEvenFermatCertified.cert_even_44_52_fourfold_two_pair_closures': '',
 'HodgeEvenFermatCertified.cert_even_m130_5dist_and_m132_imprim_4x33': '',
 'HodgeEvenFermatCertified.cert_even_open_65_150_fourfold_closures_batch1': '',
 'HodgeEvenFermatCertified.cert_even_open_65_150_fourfold_closures_batch2': '',
 'HodgeEvenFermatCertified.cert_gap1_W_70_m70_cm_factor_dmin29': 'propext',
 'HodgeEvenFermatCertified.cert_gap2_W_70_m210_cm_factor_dmin36': 'propext',
 'HodgeEvenFermatCertified.cert_gap3_W_110_m110_cm_factor_dmin40': 'propext',
 'HodgeEvenFermatCertified.cert_gap4_W_110_m110_cm_factor_dmin60': 'propext',
 'HodgeEvenFermatCertified.cert_gap5_W_110_m220_cm_factor_dmin60': 'propext',
 'HodgeEvenFermatCertified.cert_gap6_W_114_m114_cm_factor_dmin54': 'propext',
 'HodgeEvenFermatCertified.cert_gap7_W_114_m114_cm_factor_dmin42': 'propext',
 'HodgeEvenFermatCertified.cert_gap8_W_114_m114_cm_factor_dmin42': 'propext',
 'HodgeEvenFermatCertified.cert_odd_m33_lift66_two_pair_closure': 'propext',
 'HodgeEvenFermatCertified.cert_odd_m39_star_splits': 'propext',
 'HodgeEvenFermatCertified.cert_odd_m45_and_m105_two_pair_5dist_closures': '',
 'HodgeEvenFermatCertified.cert_odd_m51_fourfold_vs_eightfold_separation': 'propext',
 'HodgeEvenFermatCertified.cert_sixfold_X44_isogeny_sharpened_dmin21': 'propext',
 'HodgeEvenFermatCertified.cert_sixfold_X52_isogeny_sharpened_dmin18': 'propext',
 'HodgeEvenFermatCertified.evalWeight_append': 'propext, Quot.sound',
 'HodgeEvenFermatCertified.mod4r_shift2r_pair_sum': 'propext, Quot.sound',
 'HodgeEvenFermatCertified.obstruction_blocks_reach': '',
 'HodgeEvenFermatCertified.parametric_4r_gamma4_hodge_sum': 'propext, Quot.sound',
 'HodgeEvenFermatCertified.parametric_4r_two_pair_weight_identity': 'propext, Quot.sound',
 'HodgeEvenFermatCertified.sign_double_forces_opposite': '',
 'HodgeEvenFermatCertified.two_pair_step_preserves_weight': 'propext, Quot.sound',
 'HodgeEvenFermatCertified.weight_preserving_reach_eq': '',
 'HodgeEvenFermatCertified.zero_repetition_of_nondivisorial_four_signs': 'propext'}

PINNED_LEAN_TARGET_TYPE_SHA256: Dict[str, str] = {'HodgeEvenFermatCertified.cert_W110_sparse_dual_obstruction': '665b055c3dddee2416e176b06f5c97cefa89b82aaf824ac502997c2c3187aa18',
 'HodgeEvenFermatCertified.cert_W114_sparse_dual_obstruction': '1777ce57556f4019acc58620c6f323c581295067d0658ff320ae977c5a1ea4c7',
 'HodgeEvenFermatCertified.cert_W70_sparse_dual_obstruction': '8d35279f4145445328677d841aa486c2eda11de40c38f366d3fb9f29f70b6a30',
 'HodgeEvenFermatCertified.cert_even_44_52_fourfold_two_pair_closures': 'e77d24a581bd31fcad41a2bb38b34d8c0a410791f0e96b89fe843598be7f41ef',
 'HodgeEvenFermatCertified.cert_even_m130_5dist_and_m132_imprim_4x33': '69f369110d9811f5bfb51db65955adb7503cb2ef36dff4f0c90b1ef7c31f89e4',
 'HodgeEvenFermatCertified.cert_even_open_65_150_fourfold_closures_batch1': 'e1f48b67ef1a12d5fc808f29f544eb38d8a8f33fc2af4861fb7a3ee79a07be59',
 'HodgeEvenFermatCertified.cert_even_open_65_150_fourfold_closures_batch2': '3bfa0c144b6c681769b4fc6c3fd3b319cffeaefbe6e93fadbe07f6b63e6057f2',
 'HodgeEvenFermatCertified.cert_gap1_W_70_m70_cm_factor_dmin29': '9c00a0f0917d46fd7c197289430c28c44ad7103fdb79cb0b611b70df7bb1d8b8',
 'HodgeEvenFermatCertified.cert_gap2_W_70_m210_cm_factor_dmin36': '6e8153e5c0b30580bf369b0af76d5cd5d76bf7f3e43b6639e1ad8aadc5125df4',
 'HodgeEvenFermatCertified.cert_gap3_W_110_m110_cm_factor_dmin40': 'b9de6a225ffec838eb4a7166e67b816da4efaf8583b9b122c7eca3b670667ad3',
 'HodgeEvenFermatCertified.cert_gap4_W_110_m110_cm_factor_dmin60': '60b423280c75bfe8d333f1acd53b39629314bd0ee62538838334189ecbf777a6',
 'HodgeEvenFermatCertified.cert_gap5_W_110_m220_cm_factor_dmin60': '21ad65d6e90b8d701db3777d8157d3f7ace297330783a5807a00d78ad8073842',
 'HodgeEvenFermatCertified.cert_gap6_W_114_m114_cm_factor_dmin54': 'ceb15263c9cc7bb5412db91b518f9c5212eff81e9826d1e9db8fd65fa86d1669',
 'HodgeEvenFermatCertified.cert_gap7_W_114_m114_cm_factor_dmin42': 'cb791f7fad2698b109b618c163e31233ffb1a3e01ffd17a1e004d560adf47f92',
 'HodgeEvenFermatCertified.cert_gap8_W_114_m114_cm_factor_dmin42': '632b3eebed13cfd25edfcb8058b0f275635e8be7c9b0d33795b17193da8ebe14',
 'HodgeEvenFermatCertified.cert_odd_m33_lift66_two_pair_closure': '17afc89095116a4738e46b00658947f531e7f91a327ed267be82a1dec0a3a3b7',
 'HodgeEvenFermatCertified.cert_odd_m39_star_splits': '96c044e706fb0447f6b1867405b76de8256cd1c8e4b4d6f4f433363ae1f34761',
 'HodgeEvenFermatCertified.cert_odd_m45_and_m105_two_pair_5dist_closures': 'd5f71e5f5801f4c58996a23c2381ebd6a8067613642fe78aad38e584acd8b23c',
 'HodgeEvenFermatCertified.cert_odd_m51_fourfold_vs_eightfold_separation': 'b33b2287cd7c6128f2a19a32ec410766a77db7767a8b14feeb111388cff9f3e5',
 'HodgeEvenFermatCertified.cert_sixfold_X44_isogeny_sharpened_dmin21': 'f6c7d80745990fd9951cdaaac6b270a98c0230a9da8fcc4c3d1f4a269e6cb497',
 'HodgeEvenFermatCertified.cert_sixfold_X52_isogeny_sharpened_dmin18': '7b5cbbd442223a9fd656ff5d0f3662f40f524f0332444cee11c4a92a74591c2c',
 'HodgeEvenFermatCertified.evalWeight_append': '7e3e1fb870946194fe938b9fc0fc6be9b644ef77c1768bec310a0d0ec54a457e',
 'HodgeEvenFermatCertified.mod4r_shift2r_pair_sum': '26048f489a3f4165649784b29975774b882f24ef578f1a8e56403e41f43a2106',
 'HodgeEvenFermatCertified.obstruction_blocks_reach': 'e69caf9671fc67664ad430484b45103a555d61b5946d9afb30f999d38e9c3204',
 'HodgeEvenFermatCertified.parametric_4r_gamma4_hodge_sum': '16d88168f6b0bdef585f2a979aa84864c34a759eef68528f822655e1df12a2d5',
 'HodgeEvenFermatCertified.parametric_4r_two_pair_weight_identity': 'f92447b7f002700b84defee84f32ed24959ffe1667809ce0b97676d5f4d29f87',
 'HodgeEvenFermatCertified.sign_double_forces_opposite': '852c5cd816022dcd1ecb558c0b8e9f4e69914dcf3011da0f9836cd5d1d82f4ff',
 'HodgeEvenFermatCertified.two_pair_step_preserves_weight': 'b6ad939868c19c284fd59d79ebff5f1bf92992ca1aa4472e9b3e0626eb81252e',
 'HodgeEvenFermatCertified.weight_preserving_reach_eq': '82f0dca5829ab6dfa9f81807145193a25472589ee1c160f17f45cd333da9771a',
 'HodgeEvenFermatCertified.zero_repetition_of_nondivisorial_four_signs': 'f3f7edc3007e071900c961c4c5b035afbb277fe80d019f8a178a66be41524de8'}

PINNED_LEAN_HELPER_DEF_SHA256: Dict[str, str] = {'HodgeEvenFermatCertified.WeightPreservingReach': 'b8f50432f838d42072b7d6123bc6036ffd269f34bffa26cb9b900f01a9e3302d',
 'HodgeEvenFermatCertified.WeightPreservingReach.refl': 'b1826103e023fa3243a8fb0169c7c24f83128534881e146118f2b62d9c3f74f2',
 'HodgeEvenFermatCertified.WeightPreservingReach.step': '9a199ff3bf60a744291a6494e2f7fbb2690cc888cf844dcb4b63a48675662246',
 'HodgeEvenFermatCertified.all5DistsAnnihilatedByDual': 'ca2e3db0dd79b69ebd6c5f65deb544c9de4f823928e0cc2e97b5281d20278abb',
 'HodgeEvenFermatCertified.checkDualObstruction': 'baee6f7aa95eb56b38e2a8b2bfd35bdb63765ed03fd8db42ec84109742830e15',
 'HodgeEvenFermatCertified.checkFourTripleCMCert': '0d1ac5a8d5d91e6e3082c2dacfc0938c055fa3540162ac557c5a3a09b00b8b4e',
 'HodgeEvenFermatCertified.checkFourTripleCMCert.match_1': 'ca6727856c8ef0c0d2ae77d063059316b94b6f2a97c04cf73ad95632bd7175d4',
 'HodgeEvenFermatCertified.checkTreeJoinsToOrbit6': '17786d79634ffb57d3cdeb675897e9080062281d3cb8c357525a73df52ac9da6',
 'HodgeEvenFermatCertified.checkTwoPairTo5Dist': '3c83a7e4b3a7f81cbb8a8bb3dfd0a955aeddd230ab8c470a75b01d0d88c28f50',
 'HodgeEvenFermatCertified.checkTwoPairToQuasi': 'c2c16ec5d7058fe9c43e03551c3b6972b3e50c41b4981c4768ff6dded69521d6',
 'HodgeEvenFermatCertified.deduplicateIsogDims': '7fa6afddb9fa9694b4f07933cf17ca1f3eed8b85304e7fc8b569dfe8b87e26a5',
 'HodgeEvenFermatCertified.deduplicateIsogDims.go': '232757f8f760a5088c8e6a0fe55e6930eec0bb086d410af7dcb940610bb00a3a',
 'HodgeEvenFermatCertified.deduplicateIsogDims.go._f': 'deea926cd16a0b60a7a734aadca77eeff5b27db7971eed1e766f9fe0d50b4ec1',
 'HodgeEvenFermatCertified.deduplicateIsogDims.go.match_1': '3b66d98461398eb5128a4e65966441232bd10f5b8b0ffde1b822512fcc21a4cf',
 'HodgeEvenFermatCertified.dual110BasisQuads': '4eb21a659990213bfd638d982caf16195273763ca50b2529cf608d501ae3977e',
 'HodgeEvenFermatCertified.dual110Terms': '58ff5d1bf530dfb6831926222291fc9951153dd4113ab3e79285635259427d39',
 'HodgeEvenFermatCertified.dual114BasisQuads': 'b5c860868723d2f9c6f59e286c430ada5a2ca0d405da601c4e4e9dcddaffb208',
 'HodgeEvenFermatCertified.dual114Terms': '962bbc3347590744a06d8fe4602c340692cbc02c2f48ddd2fd082f127de7f4fa',
 'HodgeEvenFermatCertified.dual70BasisQuads': '02306da7ace83c680a0a4a6bb2e73abcbe5197d663dd984661c5bf8e69ae9d04',
 'HodgeEvenFermatCertified.dual70Terms': 'c886cc4ba30ea65512f99f21ffd4c3c054d39ca609a72b2ba070b155bf5944cc',
 'HodgeEvenFermatCertified.evalSparseDual': '86ff1449456cb7609cd85fe8f39c6c72525ad1564a723e673bde4dc57a71b686',
 'HodgeEvenFermatCertified.evalSparseDual.match_1': '89e497fc3f0bc4f45d103047ccccffc03d10f9c62c0eb3ab8f9990f1d2875470',
 'HodgeEvenFermatCertified.evalWeight': '946ec7dbd308408508c0e26794be0ab0ce858838b87e9d14eb4f8acc5b4bae9f',
 'HodgeEvenFermatCertified.evalWeight._f': 'e9c90c3bff067ea2ff98622bb2629bce8bfdb3b10a5c3dc5e889b4686a947836',
 'HodgeEvenFermatCertified.evalWeight.match_1': '932f9d4f13eb472d7311ead1e120d257edd3cbc8245405673c5304bcb903954a',
 'HodgeEvenFermatCertified.hasQuasiDecomp6': '8018d746f722b3daf46332536a86ad96225292e9f13ca6272745ef22ade1bf5b',
 'HodgeEvenFermatCertified.hasQuasiDecomp6.match_1': '5b247882a82ed051611756361126bda89dd6d5c61a9b075e5963ef7c4677052a',
 'HodgeEvenFermatCertified.hasStarSplit6': '392f2ae0d6f17ad25879eebf245defe1bdd391ac48cf6710ac3ef0cab2c8b54d',
 'HodgeEvenFermatCertified.hasStarSplit6._sparseCasesOn_1': '9a6b7ce63a207c33f8c479fa6e23f4ed6fc6dab28f168644eb1bc362a466ec2b',
 'HodgeEvenFermatCertified.hasStarSplit6._sparseCasesOn_2': '6fdb4da8d8db6406487887b2fb66449ef75a63cbc7cbf11ad92a322a51ebcec3',
 'HodgeEvenFermatCertified.hasStarSplit6.match_1': '3a5852e9ed248fcaaa89b6ebe690587c29f3b885d3707085a49d7d54cd20b400',
 'HodgeEvenFermatCertified.insertNat': '7dc1673ebc512b4ed5e98f65870a8242eb2634ca38742f1d0a71a67f436eda8d',
 'HodgeEvenFermatCertified.insertNat._f': '2a18c0016c9080cb7445e5a16de0acbfc5a204d45c74b15f0cf9394f78c2cb52',
 'HodgeEvenFermatCertified.isAoki5Dist': '51f3213a93e2f9c8a7330653c7a9d2829059bc8fce314a4ab13df959d0a79faf',
 'HodgeEvenFermatCertified.isDecomposable': 'e10122070ce1b97865bd12c7269223b3e508ae0af4181e568e534ddf700f34fa',
 'HodgeEvenFermatCertified.isDecomposable.go': '335f19bc4abce9fd95e16b33e6d1a2c350f6948192ca82d7bb2d56241f82e6ff',
 'HodgeEvenFermatCertified.isDecomposable.go._f': '0de699a41e9d006170db5ff69a5566835cdcddc91e7a5e2f1a27ba26d0aeb708',
 'HodgeEvenFermatCertified.isHodgeTuple': '24dabae3904edea695d5f3e626a60683bdc8b07f7b145e5a3db114f2539321d7',
 'HodgeEvenFermatCertified.isPrimitive': 'd02c87b68aab1bfe2e6b027e2fabd46333b2b6307f6a9a804f5c0ed3e227ae7c',
 'HodgeEvenFermatCertified.listGcd': 'a6c73586cb12c523e2e786b9b570857dd1e3dc046ab666877a557e25c3c39513',
 'HodgeEvenFermatCertified.sameMultiset': 'd1a2c983aab82ce1c37efce3514e224bb52715a6aac8d5457505dc59e604186c',
 'HodgeEvenFermatCertified.sortNat': '50eb719c7252f4783494d11b811f8711caa17f068ab7483e89a0d2e512ae533c',
 'HodgeEvenFermatCertified.sortNat._f': 'e10fc04d279c787b276fbeeeb6b16c6cc006fcf5f3654e389a2a51c3e9bc7f34',
 'HodgeEvenFermatCertified.tripleSignAt': '8e0b65aec217888d4f01ee81d95dcd80f31bbb67129e0d49bcd688072908ba30',
 'HodgeEvenFermatCertified.tripleSimpleDim': '05e20a15f388e372d152d158a8303eeab637597628a98fdb4f6b36a1048888e5',
 'HodgeEvenFermatCertified.tripleStabOrder': 'cbb57ac3f99f15bcbb75605e3a7c7ff067a924e42a8de56198b8e495cef5548e',
 'HodgeEvenFermatCertified.triplesAreIsogenous': 'd4b29d65b76250308737b1aa4d1d1706e3b5066dfc1b1b61bc19f21c30904085',
 'HodgeEvenFermatCertified.unitsAll': '489b2c1c392ab1c205fde173724643cdadcdb06c1d8c0e9c544eab6c76fdd0af',
 'HodgeEvenFermatCertified.unitsHalf': 'eaac6bd06bfec5e72c334a79d2d8d5f1c247a47ffa9518e836581f454ea45f05',
 'HodgeEvenFermatCertified.validZeroSumTriple': 'b4a34e20acf2bb74471e3ffed26e28f3380c6c08dff011fe0899800ba40ba4cb'}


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
# Pure-stdlib exact Hodge, orbit enumeration, Q-rank, and Shioda-Katsura math
# ---------------------------------------------------------------------------

def units_all(m: int) -> List[int]:
    return [t for t in range(1, m) if math.gcd(t, m) == 1]


def units_half(m: int) -> List[int]:
    return [t for t in range(1, (m // 2) + 1) if math.gcd(t, m) == 1]


def is_primitive(m: int, tup: List[int] | Tuple[int, ...]) -> bool:
    g = m
    for a in tup:
        g = math.gcd(g, a)
    return g == 1


def canon_orbit(m: int, tup: Tuple[int, ...], us: List[int]) -> Tuple[int, ...]:
    best: Tuple[int, ...] | None = None
    for t in us:
        cand = tuple(sorted((t * a) % m for a in tup))
        if best is None or cand < best:
            best = cand
    require(best is not None, f"Empty unit group for m={m}")
    return best  # type: ignore[return-value]


def is_hodge_tuple(m: int, tup: List[int] | Tuple[int, ...], uh: List[int] | None = None) -> bool:
    k = len(tup)
    if k == 0 or (k % 2) != 0:
        return False
    if any(a <= 0 or a >= m for a in tup):
        return False
    target = (k // 2) * m
    if sum(tup) != target:
        return False
    if uh is None:
        uh = units_half(m)
    for t in uh:
        if sum((t * a) % m for a in tup) != target:
            return False
    return True


def is_decomposable(m: int, tup: List[int] | Tuple[int, ...]) -> bool:
    cnt = Counter(tup)
    for a, c in cnt.items():
        b = m - a
        if a == b:
            if c >= 2:
                return True
        elif cnt.get(b, 0) >= 1:
            return True
    return False


def has_star_split(m: int, tup: List[int] | Tuple[int, ...]) -> bool:
    for idx in itertools.combinations(range(6), 3):
        if 0 in idx and (tup[idx[0]] + tup[idx[1]] + tup[idx[2]]) % m == 0:
            return True
    return False


def has_quasi_decomp(m: int, tup: List[int] | Tuple[int, ...], uh: List[int]) -> bool:
    for idx in itertools.combinations(range(6), 3):
        if 0 not in idx:
            continue
        c = (-tup[idx[0]] - tup[idx[1]] - tup[idx[2]]) % m
        if c != 0 and is_hodge_tuple(m, [tup[idx[0]], tup[idx[1]], tup[idx[2]], c], uh):
            return True
    return False


def is_aoki_5dist(m: int, tup: List[int] | Tuple[int, ...]) -> bool:
    if m % 5 != 0:
        return False
    s = m // 5
    st = sorted(tup)
    for a in range(1, s):
        neg5 = (-5 * a) % m
        if neg5 != 0 and sorted([a, a + s, a + 2 * s, a + 3 * s, a + 4 * s, neg5]) == st:
            return True
    return False


def enumerate_all_hodge_quadruples(m: int, uh: List[int]) -> List[Tuple[int, int, int, int]]:
    target = 2 * m
    f_units = [1]
    for u in uh:
        if u != 1 and len(f_units) < 4:
            f_units.append(u)
    t_len = len(f_units)
    res = [[(u * a) % m for a in range(m)] for u in f_units]
    pair_map: Dict[Tuple[int, ...], List[Tuple[int, int]]] = defaultdict(list)
    if m % 2 == 1:
        half = (m - 1) // 2
        for a0 in range(1, half + 1):
            for a1 in range(a0, half + 1):
                sig = tuple(res[k][a0] + res[k][a1] for k in range(t_len))
                pair_map[sig].append((a0, a1))
        out: List[Tuple[int, int, int, int]] = []
        for a2 in range(half + 1, m):
            for a3 in range(a2, m):
                need = tuple(target - res[k][a2] - res[k][a3] for k in range(t_len))
                for a0, a1 in pair_map.get(need, []):
                    q = (a0, a1, a2, a3)
                    if is_hodge_tuple(m, q, uh):
                        out.append(q)
        return out
    for a0 in range(1, m):
        for a1 in range(a0, m):
            if a0 + a1 >= target:
                break
            sig = tuple(res[k][a0] + res[k][a1] for k in range(t_len))
            pair_map[sig].append((a0, a1))
    out = []
    for a2 in range(1, m):
        for a3 in range(a2, m):
            if a2 + a3 >= target:
                break
            need = tuple(target - res[k][a2] - res[k][a3] for k in range(t_len))
            for a0, a1 in pair_map.get(need, []):
                if a1 <= a2:
                    q = (a0, a1, a2, a3)
                    if is_hodge_tuple(m, q, uh):
                        out.append(q)
    return out


def enumerate_primitive_hodge6_odd(m: int) -> Tuple[List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    """Exhaustive live enumeration of primitive (decomposable, indecomposable) Hodge6 orbits for odd m."""
    us = units_all(m)
    uh = units_half(m)
    half = (m - 1) // 2
    target = 3 * m

    quads = enumerate_all_hodge_quadruples(m, uh)
    quad_orbs: Set[Tuple[int, ...]] = {canon_orbit(m, q, us) for q in quads}
    decomp_orbs: Set[Tuple[int, ...]] = set()
    for q in quad_orbs:
        gq = math.gcd(m, math.gcd(q[0], math.gcd(q[1], math.gcd(q[2], q[3]))))
        for x in range(1, half + 1):
            if math.gcd(gq, x) != 1:
                continue
            decomp_orbs.add(canon_orbit(m, tuple(sorted((q[0], q[1], q[2], q[3], x, m - x))), us))

    f_units = [1]
    for u in uh:
        if u not in (1, 2) and len(f_units) < 5:
            f_units.append(u)
    t_len = len(f_units)
    res = [[(u * a) % m for a in range(m)] for u in f_units]
    gcds = [math.gcd(a, m) for a in range(m)]
    divs = [g for g in range(1, half + 1) if m % g == 0]
    indecomp_orbs: Set[Tuple[int, ...]] = set()

    for g in divs:
        left_vals = [a for a in range(g, half + 1) if gcds[a] >= g]
        right_vals = [a for a in range(half + 1, m) if gcds[a] >= g and a != m - g]
        if not left_vals or not right_vals:
            continue
        pair_map: Dict[Tuple[int, ...], List[Tuple[int, int]]] = defaultdict(list)
        r_g = [res[k][g] for k in range(t_len)]
        for i1, a1 in enumerate(left_vals):
            for i2 in range(i1, len(left_vals)):
                a2 = left_vals[i2]
                sig = tuple(r_g[k] + res[k][a1] + res[k][a2] for k in range(t_len))
                pair_map[sig].append((a1, a2))
        min_r = target - (g + 2 * left_vals[-1])
        max_r = target - (g + 2 * left_vals[0])
        for i3, a3 in enumerate(right_vals):
            if 3 * a3 > max_r:
                break
            for i4 in range(i3, len(right_vals)):
                a4 = right_vals[i4]
                if a3 + 2 * a4 > max_r:
                    break
                if a3 + a4 + right_vals[-1] < min_r:
                    continue
                for i5 in range(i4, len(right_vals)):
                    a5 = right_vals[i5]
                    s345 = a3 + a4 + a5
                    if s345 > max_r:
                        break
                    if s345 < min_r:
                        continue
                    need = tuple(target - res[k][a3] - res[k][a4] - res[k][a5] for k in range(t_len))
                    matches = pair_map.get(need)
                    if not matches:
                        continue
                    for a1, a2 in matches:
                        if (
                            a1 + a3 == m or a1 + a4 == m or a1 + a5 == m
                            or a2 + a3 == m or a2 + a4 == m or a2 + a5 == m
                        ):
                            continue
                        if g > 1 and math.gcd(g, math.gcd(a1, math.gcd(a2, math.gcd(a3, math.gcd(a4, a5))))) != 1:
                            continue
                        tup = (g, a1, a2, a3, a4, a5)
                        if is_hodge_tuple(m, tup, uh):
                            indecomp_orbs.add(canon_orbit(m, tup, us))
    return sorted(decomp_orbs), sorted(indecomp_orbs)


def enumerate_primitive_indecomp_hodge6_even(m: int) -> List[Tuple[int, ...]]:
    """Exhaustive live enumeration of ALL primitive indecomposable Hodge6 orbits for even m >= 4."""
    us = units_all(m)
    uh = units_half(m)
    half = m // 2
    target = 3 * m
    f_units = [1]
    for u in uh:
        if u != 1 and len(f_units) < 5:
            f_units.append(u)
    t_len = len(f_units)
    res = [[(u * a) % m for a in range(m)] for u in f_units]
    gcds = [math.gcd(a, m) for a in range(m)]
    divs = [g for g in range(1, half) if m % g == 0]
    orbits: Set[Tuple[int, ...]] = set()

    for g in divs:
        vals = [a for a in range(g, m) if gcds[a] >= g and a != m - g]
        if not vals:
            continue
        max_a2 = (target - 2 * g) // 4
        left_vals = [a for a in vals if a <= max_a2]
        if not left_vals:
            continue
        pair_map: Dict[Tuple[int, ...], List[Tuple[int, int]]] = defaultdict(list)
        r_g = [res[k][g] for k in range(t_len)]
        for i1, a1 in enumerate(left_vals):
            for i2 in range(i1, len(left_vals)):
                a2 = left_vals[i2]
                if a1 + a2 == m:
                    continue
                if g + a1 + 4 * a2 > target:
                    break
                if t_len == 5:
                    sig = (
                        r_g[0] + res[0][a1] + res[0][a2],
                        r_g[1] + res[1][a1] + res[1][a2],
                        r_g[2] + res[2][a1] + res[2][a2],
                        r_g[3] + res[3][a1] + res[3][a2],
                        r_g[4] + res[4][a1] + res[4][a2],
                    )
                else:
                    sig = tuple(r_g[k] + res[k][a1] + res[k][a2] for k in range(t_len))
                pair_map[sig].append((a1, a2))
        if not pair_map:
            continue
        n_v = len(vals)
        max_r = target - 3 * g
        max_v = vals[-1]
        r0 = res[0]
        r1 = res[1] if t_len > 1 else r0
        r2 = res[2] if t_len > 2 else r0
        r3 = res[3] if t_len > 3 else r0
        r4 = res[4] if t_len > 4 else r0
        pm_get = pair_map.get
        for i3 in range(n_v):
            a3 = vals[i3]
            if 3 * a3 > max_r:
                break
            min_r_a3 = target - g - 2 * a3
            if a3 + 2 * max_v < min_r_a3:
                continue
            a3_r0 = target - r0[a3]
            a3_r1 = target - r1[a3]
            a3_r2 = target - r2[a3]
            a3_r3 = target - r3[a3]
            a3_r4 = target - r4[a3]
            for i4 in range(i3, n_v):
                a4 = vals[i4]
                if a3 + a4 == m:
                    continue
                s34 = a3 + a4
                if s34 + a4 > max_r:
                    break
                if s34 + max_v < min_r_a3:
                    continue
                s34_r0 = a3_r0 - r0[a4]
                s34_r1 = a3_r1 - r1[a4]
                s34_r2 = a3_r2 - r2[a4]
                s34_r3 = a3_r3 - r3[a4]
                s34_r4 = a3_r4 - r4[a4]
                for i5 in range(i4, n_v):
                    a5 = vals[i5]
                    s345 = s34 + a5
                    if s345 > max_r:
                        break
                    if s345 < min_r_a3:
                        continue
                    if a3 + a5 == m or a4 + a5 == m:
                        continue
                    if t_len == 5:
                        need = (
                            s34_r0 - r0[a5],
                            s34_r1 - r1[a5],
                            s34_r2 - r2[a5],
                            s34_r3 - r3[a5],
                            s34_r4 - r4[a5],
                        )
                    else:
                        need = tuple(target - res[k][a3] - res[k][a4] - res[k][a5] for k in range(t_len))
                    matches = pm_get(need)
                    if not matches:
                        continue
                    for a1, a2 in matches:
                        if a2 > a3:
                            continue
                        if (
                            a1 + a3 == m or a1 + a4 == m or a1 + a5 == m
                            or a2 + a3 == m or a2 + a4 == m or a2 + a5 == m
                        ):
                            continue
                        if g > 1 and math.gcd(g, math.gcd(a1, math.gcd(a2, math.gcd(a3, math.gcd(a4, a5))))) != 1:
                            continue
                        tup = (g, a1, a2, a3, a4, a5)
                        if is_hodge_tuple(m, tup, uh):
                            orbits.add(canon_orbit(m, tup, us))
    return sorted(orbits)


def eval_sparse_dual(m: int, terms: List[List[int]], tup: List[int] | Tuple[int, ...]) -> int:
    k_lim = (m - 1) // 2
    wmap = {a: w for a, w in terms}
    acc = 0
    for a in tup:
        if m % 2 == 0 and a == m // 2:
            continue
        if a <= k_lim:
            acc += wmap.get(a, 0)
        else:
            acc -= wmap.get(m - a, 0)
    return acc


def exact_q_rank_of_tuples(m: int, tuples: List[List[int]]) -> int:
    k_lim = (m - 1) // 2
    mat: List[List[Fraction]] = []
    for tup in tuples:
        row = [Fraction(0)] * k_lim
        for a in tup:
            if m % 2 == 0 and a == m // 2:
                continue
            if a <= k_lim:
                row[a - 1] += 1
            else:
                row[m - a - 1] -= 1
        mat.append(row)
    rk = 0
    for col in range(k_lim):
        piv = None
        for r in range(rk, len(mat)):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        pv = mat[rk][col]
        mat[rk] = [x / pv for x in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][j] - fac * mat[rk][j] for j in range(k_lim)]
        rk += 1
    return rk


def triple_sign_map(m: int, tr: Tuple[int, int, int], us: List[int]) -> Dict[int, int]:
    out: Dict[int, int] = {}
    for t in us:
        s = (t * tr[0]) % m + (t * tr[1]) % m + (t * tr[2]) % m
        require(s == m or s == 2 * m, f"Invalid triple {tr} mod {m} at t={t}: sum={s}")
        out[t] = 1 if s == m else -1
    return out


def cm_triple_info(
    m: int,
    tr: Tuple[int, int, int],
    us: List[int],
    uh: List[int],
    cache: Dict[Tuple[int, int, int], Tuple[int, Tuple[int, ...], Tuple[int, ...]]],
) -> Tuple[int, Tuple[int, ...], Tuple[int, ...]]:
    key = tuple(sorted(tr))
    if key in cache:
        return cache[key]
    smap = triple_sign_map(m, key, us)
    stab = sum(1 for u in us if all(smap[(u * t) % m] == smap[t] for t in uh))
    dim_simple = (len(us) // stab) // 2
    isog_key = min(tuple(smap[(u * t) % m] for t in uh) for u in us)
    raw_half = tuple(smap[t] for t in uh)
    val = (dim_simple, isog_key, raw_half)
    cache[key] = val
    return val


def replay_105_trees(m: int, tup: List[int]) -> Tuple[int, int, int, int, Dict[str, int]]:
    """Replay ALL 105 Shioda-Katsura binary trees (15 star + 90 caterpillar) on (X_m^1)^4 ---> X_m^4.
    Returns (valid_trees, min_d_min, min_of_max_simple_dim, div_hits, d_min_histogram).
    """
    us = units_all(m)
    uh = units_half(m)
    phi_half = len(uh)
    cache: Dict[Tuple[int, int, int], Tuple[int, Tuple[int, ...], Tuple[int, ...]]] = {}

    def gen_pairings(elems: List[int]) -> List[List[Tuple[int, int]]]:
        if not elems:
            return [[]]
        fst = elems[0]
        res_p = []
        for i in range(1, len(elems)):
            for sub in gen_pairings(elems[1:i] + elems[i + 1 :]):
                res_p.append([(fst, elems[i])] + sub)
        return res_p

    trees: List[List[Tuple[int, int, int]]] = []
    for pairs in gen_pairings(list(range(6))):
        cs = [(-tup[i] - tup[j]) % m for i, j in pairs]
        if any(c == 0 for c in cs):
            continue
        trees.append([
            tuple(sorted((tup[pairs[0][0]], tup[pairs[0][1]], cs[0]))),
            tuple(sorted((tup[pairs[1][0]], tup[pairs[1][1]], cs[1]))),
            tuple(sorted((tup[pairs[2][0]], tup[pairs[2][1]], cs[2]))),
            tuple(sorted((m - cs[0], m - cs[1], m - cs[2]))),
        ])
    for p1 in itertools.combinations(range(6), 2):
        rem4 = [i for i in range(6) if i not in p1]
        for p4 in itertools.combinations(rem4, 2):
            if p4 < p1:
                continue
            mids = [i for i in rem4 if i not in p4]
            for k2, k3 in ((mids[0], mids[1]), (mids[1], mids[0])):
                c1 = (-tup[p1[0]] - tup[p1[1]]) % m
                c2 = (-tup[p1[0]] - tup[p1[1]] - tup[k2]) % m
                c3 = (tup[p4[0]] + tup[p4[1]]) % m
                if c1 == 0 or c2 == 0 or c3 == 0:
                    continue
                trees.append([
                    tuple(sorted((tup[p1[0]], tup[p1[1]], c1))),
                    tuple(sorted((m - c1, tup[k2], c2))),
                    tuple(sorted((m - c2, tup[k3], c3))),
                    tuple(sorted((m - c3, tup[p4[0]], tup[p4[1]]))),
                ])

    min_d = 10**9
    min_max_s = 10**9
    div_hits = 0
    hist: Counter[int] = Counter()
    for trs in trees:
        infos = [cm_triple_info(m, tr, us, uh, cache) for tr in trs]
        raws = [x[2] for x in infos]
        for k in range(phi_half):
            require(raws[0][k] + raws[1][k] + raws[2][k] + raws[3][k] == 0, f"Tree Hodge sum != 0 at m={m}")
        has_div = False
        for i in range(4):
            for j in range(i + 1, 4):
                if all(raws[i][k] + raws[j][k] == 0 for k in range(phi_half)):
                    has_div = True
                    break
            if has_div:
                break
        if has_div:
            div_hits += 1
            continue
        require(len(set(raws)) == 4, f"Zero-Repetition Lemma violation on m={m}")
        distinct_dims: Dict[Tuple[int, ...], int] = {}
        for dim_s, ik, _ in infos:
            distinct_dims[ik] = dim_s
        d_val = sum(distinct_dims.values())
        ms_val = max(distinct_dims.values())
        hist[d_val] += 1
        if d_val < min_d:
            min_d = d_val
        if ms_val < min_max_s:
            min_max_s = ms_val
    hist_str = {str(k): hist[k] for k in sorted(hist)}
    return len(trees), min_d, min_max_s, div_hits, hist_str


# ---------------------------------------------------------------------------
# Stage 0: Zero AST Asserts, Exact Manifest, SHA256SUMS.txt, Data Hash Pin
# ---------------------------------------------------------------------------

def run_stage_0_integrity(plant: int = 0) -> Tuple[int, Dict[str, object]]:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename="scripts/verify_bundle.py")
    assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(not assert_lines, f"Verifier contains Python AST assert statement(s) at lines {assert_lines}")

    actual_files: List[str] = []
    actual_dirs: List[str] = []
    for dp, dns, fns in os.walk(BUNDLE_ROOT):
        p = Path(dp)
        for d in dns:
            actual_dirs.append((p / d).relative_to(BUNDLE_ROOT).as_posix())
        for fn in fns:
            actual_files.append((p / fn).relative_to(BUNDLE_ROOT).as_posix())
    actual_files.sort()
    actual_dirs.sort()
    require(actual_files == EXPECTED_FILES, f"Bundle file manifest mismatch: {actual_files} != {EXPECTED_FILES}")
    require(actual_dirs == EXPECTED_DIRS, f"Bundle directory manifest mismatch: {actual_dirs} != {EXPECTED_DIRS}")

    require(SHA256SUMS_PATH.is_file(), "Missing SHA256SUMS.txt")
    listed: Dict[str, str] = {}
    for ln in SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines():
        s = ln.strip()
        if not s:
            continue
        m = re.fullmatch(r"([0-9a-f]{64})\s+(.+)", s)
        require(m is not None, f"Malformed SHA256SUMS.txt line: {s}")
        rel = m.group(2).strip().replace("\\", "/")
        listed[rel] = m.group(1)

    expected_sealed = sorted(f for f in EXPECTED_FILES if f != "SHA256SUMS.txt")
    require(sorted(listed.keys()) == expected_sealed, "SHA256SUMS.txt entries do not cover payload 1-to-1")
    for rel, want_sha in listed.items():
        got_sha = sha256_file(BUNDLE_ROOT / rel)
        require(got_sha == want_sha, f"SHA-256 mismatch on {rel}: {got_sha} != {want_sha}")

    data_sha = sha256_file(MASTER_CERT_PATH)
    if plant == 1:
        data_sha = "0" * 64
    require(data_sha == EXPECTED_DATA_SHA256, f"Pinned data SHA-256 mismatch: {data_sha} != {EXPECTED_DATA_SHA256}")
    master = json.loads(MASTER_CERT_PATH.read_text(encoding="utf-8"))
    return len(listed), master


# ---------------------------------------------------------------------------
# Stage 1: Odd-Degree Litmus Reconciliation (89 levels -> 78,299 exact)
# ---------------------------------------------------------------------------

def run_stage_1_odd_litmus(master: Dict[str, object], plant: int = 0) -> Dict[str, int]:
    odd = master["odd_litmus_89"]  # type: ignore[index]
    bad = list(odd["planted_non_hodge_m33"])
    is_bad_hodge = is_hodge_tuple(33, bad)
    if plant == 2:
        is_bad_hodge = True
    require(not is_bad_hodge, f"Planted non-Hodge tuple {bad} at m=33 was NOT rejected")

    per_odd = odd["per_level_odd"]
    levels_89 = [m for m in range(21, 200, 2) if m != 23]
    require(len(levels_89) == 89, "Expected 89 odd levels")
    prim_tot = sum(int(per_odd[str(m)]["prim_total"]) for m in levels_89)
    all_tot = 0
    for m in levels_89:
        for d in range(1, m + 1):
            if m % d == 0 and (m // d) >= 3:
                all_tot += int(per_odd[str(m // d)]["prim_total"])
    if plant == 3:
        all_tot -= 1
    require(prim_tot == 73818, f"89-level prim_total mismatch: {prim_tot}")
    require(all_tot == 78299 and all_tot == int(odd["jumagulov_target"]), f"89-level total mismatch: {all_tot}")

    # Live from-scratch odd orbit enumeration on {33, 39, 45, 51} (skip during targeted plant 2/3/4)
    if plant == 0:
        for mo in (33, 39, 45, 51):
            dec_o, ind_o = enumerate_primitive_hodge6_odd(mo)
            rec = per_odd[str(mo)]
            require(
                len(dec_o) == int(rec["prim_decomp"]) and len(ind_o) == int(rec["prim_indecomp"]),
                f"Live odd enumeration mismatch at m={mo}: ({len(dec_o)}, {len(ind_o)}) != ({rec['prim_decomp']}, {rec['prim_indecomp']})",
            )

    # Verify m = 33 -> 66 lift closure
    g33 = odd["thirteen_beyond_decomp_quasi_5dist"]["primitive_gaps"][0]
    orb33 = g33["orbit"]
    require(is_primitive(33, orb33) and is_hodge_tuple(33, orb33), "m=33 gap orbit invalid")
    require(
        not is_decomposable(33, orb33) and not has_star_split(33, orb33) and not has_quasi_decomp(33, orb33, units_half(33)),
        "m=33 gap orbit unexpectedly closed directly at m=33",
    )
    q66 = list(g33["lift66_quad"])
    if plant == 4:
        q66[0] += 1
    b6_66 = g33["lift66_beta6"]
    q1_66, q2_66, cq_66 = g33["lift66_q1"], g33["lift66_q2"], g33["lift66_quasi_c"]
    uh66 = units_half(66)
    require(is_hodge_tuple(66, q66, uh66) and is_hodge_tuple(66, b6_66, uh66), "m=66 lift quad/beta6 invalid")
    require(is_hodge_tuple(66, q1_66, uh66) and is_hodge_tuple(66, q2_66, uh66), "m=66 quasi quads invalid")
    require(sorted([2 * x for x in orb33] + [41, 25, 35, 31]) == sorted(b6_66 + q66), "m=66 two-pair multiset mismatch")
    require(sorted(b6_66 + [cq_66, 66 - cq_66]) == sorted(q1_66 + q2_66), "m=66 quasi multiset mismatch")

    # Verify m = 45 and m = 105 (x2) two-pair 5-dist closures
    for g_rec in odd["thirteen_beyond_decomp_quasi_5dist"]["primitive_gaps"][1:]:
        mg = int(g_rec["m"])
        uhg = units_half(mg)
        og = g_rec["orbit"]
        c1, c2 = int(g_rec["c1"]), int(g_rec["c2"])
        s6, g4 = g_rec["std_sextuple"], g_rec["grade2_quad"]
        require(is_primitive(mg, og) and is_hodge_tuple(mg, og, uhg), f"Odd gap m={mg} invalid")
        require(
            is_hodge_tuple(mg, g4, uhg) and is_hodge_tuple(mg, s6, uhg) and is_aoki_5dist(mg, s6),
            f"Odd gap m={mg} 5-dist witness invalid",
        )
        require(sorted(og + [c1, mg - c1, c2, mg - c2]) == sorted(s6 + g4), f"Odd gap m={mg} multiset mismatch")

    # Verify m = 39 *-splits
    for o39 in odd["thirteen_beyond_decomp_quasi_5dist"]["primitive_star_m39"]:
        require(is_primitive(39, o39) and is_hodge_tuple(39, o39) and has_star_split(39, o39), "m=39 *-split invalid")

    # Verify m = 51 dimension separation (fourfold quasi-decomp vs length-10 eightfold)
    m51 = odd["m51_reconciliation"]
    uh51 = units_half(51)
    require(is_primitive(51, m51["fourfold_orbit"]) and is_hodge_tuple(51, m51["fourfold_orbit"], uh51), "m=51 fourfold orbit invalid")
    require(has_quasi_decomp(51, m51["fourfold_orbit"], uh51), "m=51 fourfold orbit not quasi-decomp")
    require(is_hodge_tuple(51, m51["quasi_q1"], uh51) and is_hodge_tuple(51, m51["quasi_q2"], uh51), "m=51 quasi quads invalid")
    require(
        len(m51["gcy_p74_len10_eightfold_missing"]) == 10 and is_hodge_tuple(51, m51["gcy_p74_len10_eightfold_missing"], uh51),
        "m=51 length-10 eightfold witness invalid",
    )
    return {"prim_total": prim_tot, "all_total": all_tot, "live_odd_levels": 4}


# ---------------------------------------------------------------------------
# Stage 2: Even-Degree Fourfold Closures (70/74 in [4,150] + 15/15 live + 4r)
# ---------------------------------------------------------------------------

def run_stage_2_even_closures(master: Dict[str, object], plant: int = 0) -> Dict[str, int]:
    part = master["even_4_150_partition"]  # type: ignore[index]
    per_even = master["even_4_150_per_level_counts"]  # type: ignore[index]
    require(
        int(part["total_even_levels"]) == 74 and int(part["closed_count"]) == 70 and int(part["open_count"]) == 4,
        "Even [4, 150] partition counts mismatch",
    )
    require(part["open_levels"] == [70, 110, 114, 140], "Even [4, 150] open levels mismatch")
    require(len(per_even) == 74, "Expected 74 even levels in even_4_150_per_level_counts")

    w70_cnt = int(per_even["70"]["walls"])
    if plant == 11:
        w70_cnt = 0
    require(w70_cnt == 1, f"Expected 1 primitive wall at m=70, got {w70_cnt}")

    tot_pi_74 = sum(int(v["prim_indecomp"]) for v in per_even.values())
    tot_parts_74 = sum(
        int(v["quasi_X2xX2"]) + int(v["two_pair"]) + int(v["aoki_5dist"]) + int(v["star_33"]) + int(v["wall_prim_orbs"])
        for v in per_even.values()
    )
    require(tot_pi_74 == 5248 and tot_parts_74 == 5248, f"74-level even sum mismatch: {tot_pi_74} vs {tot_parts_74}")

    focus = master["focus_15_closed_even_fourfolds"]  # type: ignore[index]
    expected_15 = [44, 52, 68, 76, 88, 92, 102, 104, 116, 124, 130, 132, 136, 138, 148]
    require(sorted(int(k) for k in focus.keys()) == expected_15, "Focus 15 even degrees mismatch")

    live_orbits_total = 0
    direct_2p_verified = 0
    chained_2p_verified = 0

    for m in expected_15:
        if plant == 5 and m != 44:
            continue
        if plant == 11:
            break
        rec = focus[str(m)]
        require(int(rec["walls_remaining"]) == 0, f"Unexpected wall on closed focus degree m={m}")
        uh = units_half(m)
        wits = rec["all_two_pair_witnesses"]

        direct_closed_set: Set[Tuple[int, ...]] = set()
        for orb_str, w in wits.items():
            orb = json.loads(orb_str)
            require(is_primitive(m, orb) and is_hodge_tuple(m, orb, uh), f"Bad 2p orbit at m={m}: {orb}")
            if "via_quad" in w:
                q = list(w["via_quad"])
                if plant == 5 and m == 44:
                    q[-1] -= 2
                c1, c2 = int(w["c1"]), int(w["c2"])
                t6 = list(w["target_sextuple"])
                require(is_hodge_tuple(m, q, uh), f"Invalid 2p quad at m={m}: {q}")
                require(is_hodge_tuple(m, t6, uh), f"Invalid 2p target at m={m}: {t6}")
                require(sorted(orb + [c1, m - c1, c2, m - c2]) == sorted(t6 + q), f"2p multiset mismatch at m={m}")
                tk = w["target_kind"]
                if tk == "decomposable":
                    require(is_decomposable(m, t6), f"Expected decomposable at m={m}")
                elif tk == "quasi_decomp":
                    require(has_quasi_decomp(m, t6, uh), f"Expected quasi_decomp at m={m}")
                elif tk == "star_split":
                    require(has_star_split(m, t6), f"Expected star_split at m={m}")
                elif tk == "aoki_5dist":
                    require(is_aoki_5dist(m, t6), f"Expected aoki_5dist at m={m}")
                else:
                    raise VerificationError(f"Unknown target_kind {tk}")
                direct_closed_set.add(tuple(sorted(orb)))
                direct_2p_verified += 1

        # Verify ALL two-hop chained witnesses land on a direct-verified orbit via a genuine Hodge quadruple
        chained_closed_set: Set[Tuple[int, ...]] = set()
        for orb_str, w in wits.items():
            if "via_quad" in w:
                continue
            require("chained_to_closed_orbit" in w, f"Unknown witness format at m={m}: {w}")
            orb = json.loads(orb_str)
            tgt = sorted(int(x) for x in w["chained_to_closed_orbit"])
            require(tuple(tgt) in direct_closed_set, f"Chained target {tgt} at m={m} not in direct-closed set")
            c_o, c_t = Counter(orb), Counter(tgt)
            d1 = list((c_o - c_t).elements())
            d2 = list((c_t - c_o).elements())
            require(len(d1) == 2 and len(d2) == 2, f"Chained witness at m={m} does not differ by 2 entries")
            q_chain = sorted(d1 + [m - x for x in d2])
            require(is_hodge_tuple(m, q_chain, uh), f"Chained bridge quadruple {q_chain} at m={m} is not Hodge")
            chained_closed_set.add(tuple(sorted(orb)))
            chained_2p_verified += 1

        all_2p_set = direct_closed_set | chained_closed_set
        require(len(all_2p_set) == int(rec["two_pair_closed"]), f"2p count mismatch at m={m}")

        # Live from-scratch enumeration of ALL primitive indecomposable orbits on every focus degree!
        if plant == 0:
            live_orbs = enumerate_primitive_indecomp_hodge6_even(m)
            live_orbits_total += len(live_orbs)
            require(
                len(live_orbs) == int(rec["prim_indecomp"]),
                f"Live prim_indecomp count mismatch at m={m}: {len(live_orbs)} != {rec['prim_indecomp']}",
            )
            n_5d = n_quasi = n_star = n_2p = 0
            for lo in live_orbs:
                if is_aoki_5dist(m, lo):
                    n_5d += 1
                elif has_quasi_decomp(m, lo, uh):
                    n_quasi += 1
                elif has_star_split(m, lo):
                    n_star += 1
                elif lo in all_2p_set:
                    n_2p += 1
                else:
                    raise VerificationError(f"Unclosed live orbit {lo} on supposedly closed focus degree m={m}")
            require(
                n_5d == int(rec["aoki_5dist"])
                and n_quasi == int(rec["quasi_X2xX2"])
                and n_star == int(rec["star_33"])
                and n_2p == int(rec["two_pair_closed"]),
                f"Live orbit breakdown mismatch at m={m}: {(n_5d, n_quasi, n_star, n_2p)}",
            )

    if plant != 0:
        return {"live_orbits": 0, "direct_2p": direct_2p_verified, "chained_2p": chained_2p_verified}

    # Live enumerate the 3 wall levels {70, 110, 114} confirming exact prim_indecomp counts & base wall orbits
    for mw, exp_pi in ((70, 33), (110, 41), (114, 87)):
        live_w = enumerate_primitive_indecomp_hodge6_even(mw)
        require(len(live_w) == exp_pi, f"Live wall level m={mw} count mismatch: {len(live_w)} != {exp_pi}")
        live_w_set = set(live_w)
        for wo in master["dual_obstructions_70_110_114"][str(mw)]["wall_orbits"]:  # type: ignore[index]
            require(tuple(sorted(wo)) in live_w_set, f"Base wall orbit {wo} missing from live m={mw} census")

    # Verify m = 132 imprimitive 4*orb33 closure
    m132 = master["m132_imprim_4x33_closed"]  # type: ignore[index]
    uh132 = units_half(132)
    for key in ("orb132", "via_quad", "beta6", "q1", "q2"):
        require(is_hodge_tuple(132, m132[key], uh132), f"m=132 4*orb33 field {key} invalid")
    require(sorted(m132["orb132"] + [82, 50, 70, 62]) == sorted(m132["beta6"] + m132["via_quad"]), "m=132 2p mismatch")
    require(sorted(m132["beta6"] + [66, 66]) == sorted(m132["q1"] + m132["q2"]), "m=132 quasi mismatch")

    # Replay parametric 4r family across 5 <= r <= 50 and non-triviality classification across 5 <= r <= 200
    decomp_4r: List[int] = []
    quasi_4r: List[int] = []
    star_4r: List[int] = []
    need_2p_4r: List[int] = []
    for r in range(5, 201):
        m4 = 4 * r
        uh4 = units_half(m4)
        a = [1, r + 1, 2 * r + 1, 2 * r + 4, 3 * r + 1, 4 * r - 8]
        if r <= 50:
            g4 = [1, 2 * r, 2 * r + 1, 4 * r - 2]
            q1 = [r + 1, 2 * r - 2, 2 * r, 3 * r + 1]
            q2 = [2, 2 * r + 2, 2 * r + 4, 4 * r - 8]
            require(
                is_hodge_tuple(m4, a, uh4) and is_hodge_tuple(m4, g4, uh4)
                and is_hodge_tuple(m4, q1, uh4) and is_hodge_tuple(m4, q2, uh4),
                f"Parametric 4r failed at r={r}",
            )
            require(
                sorted(a + [2, 4 * r - 2, 2 * r, 2 * r, 2 * r - 2, 2 * r + 2]) == sorted(g4 + q1 + q2),
                f"Parametric 4r multiset failed at r={r}",
            )
        if is_decomposable(m4, a):
            decomp_4r.append(r)
        elif has_quasi_decomp(m4, a, uh4):
            quasi_4r.append(r)
        elif has_star_split(m4, a):
            star_4r.append(r)
        else:
            need_2p_4r.append(r)
    require(decomp_4r == [5, 7], f"Parametric 4r decomposable r mismatch: {decomp_4r}")
    require(quasi_4r == [6, 9, 10, 15, 21], f"Parametric 4r quasi-decomp r mismatch: {quasi_4r}")
    require(star_4r == [], f"Parametric 4r unexpected *-split r: {star_4r}")
    require(len(need_2p_4r) == 189, f"Parametric 4r non-trivial count mismatch: {len(need_2p_4r)}")

    require(live_orbits_total == 798 and direct_2p_verified == 83 and chained_2p_verified == 6, "Focus 15 totals mismatch")
    return {"live_orbits": live_orbits_total, "direct_2p": direct_2p_verified, "chained_2p": chained_2p_verified}


# ---------------------------------------------------------------------------
# Stage 3: 840-Tree Shioda-Katsura Routing, Sparse Duals & Sharpened Sixfolds
# ---------------------------------------------------------------------------

def run_stage_3_gaps_duals_sixfolds(master: Dict[str, object], plant: int = 0) -> Dict[str, int]:
    eight = master["eight_gap_classes_routing"]  # type: ignore[index]
    spectra = master["eight_gap_105_tree_spectra"]  # type: ignore[index]
    require(len(eight) == 8 and len(spectra) == 8, "Expected 8 gap classes and 8 spectra")

    total_trees = 0
    if plant in (0, 6, 7, 8):
        for rec, spec in zip(eight, spectra):
            gid = int(rec["id"])
            if plant == 6 and gid != 1:
                continue
            if plant == 7 and gid != 7:
                continue
            if plant == 8 and gid != 3:
                continue
            m = int(rec["m"])
            orb = list(rec["orbit"])
            uh = units_half(m)
            require(is_primitive(m, orb) and is_hodge_tuple(m, orb, uh), f"Gap #{gid} invalid")
            require(
                not is_decomposable(m, orb) and not has_star_split(m, orb) and not has_quasi_decomp(m, orb, uh),
                f"Gap #{gid} unexpectedly closed directly",
            )
            n_trees, min_d, min_max_s, div_hits, hist = replay_105_trees(m, orb)
            total_trees += n_trees
            require(n_trees == 105 and div_hits == 0, f"Gap #{gid} tree/div mismatch: {n_trees}, {div_hits}")
            expected_d = 5 if (plant == 6 and gid == 1) else int(rec["routing"]["d_min"])
            require(min_d == expected_d and min_d >= 29, f"Gap #{gid} d_min mismatch: {min_d} != {expected_d}")
            claimed_max_s = 2 if (plant == 7 and gid == 7) else int(spec["spectrum"]["min_of_max_simple_factor_dim"])
            require(min_max_s == claimed_max_s and min_max_s >= 12, f"Gap #{gid} Ramon Mari wall mismatch: {min_max_s} != {claimed_max_s}")
            require(hist == spec["spectrum"]["d_min_histogram"], f"Gap #{gid} d_min histogram mismatch")
            if gid == 3:
                d_tr, _, _ = cm_triple_info(110, (1, 24, 85), units_all(110), uh, {})
                exp_tr = 10 if plant == 8 else 20
                require(d_tr == exp_tr, f"W_110 triple [1,24,85] simple dim mismatch: {d_tr} != {exp_tr}")

    total_quads = 0
    if plant in (0, 9):
        dual_obs = master["dual_obstructions_70_110_114"]  # type: ignore[index]
        for ms, exp_q, exp_rk, exp_rk5, exp_rk_rep, exp_rk_orb in (
            ("70", 700, 17, 20, 21, 22),
            ("110", 1648, 27, 32, 33, 34),
            ("114", 1799, 37, 37, 38, 38),
        ):
            if plant == 9 and ms != "70":
                continue
            m = int(ms)
            drec = dual_obs[ms]
            terms = [list(p) for p in drec["terms"]]
            if plant == 9 and m == 70:
                terms[0][1] = -terms[0][1]
            uh = units_half(m)
            quads = enumerate_all_hodge_quadruples(m, uh)
            require(len(quads) == exp_q, f"m={m} Hodge quadruple count mismatch: {len(quads)} != {exp_q}")
            total_quads += len(quads)
            for q in quads:
                require(eval_sparse_dual(m, terms, q) == 0, f"Dual phi_{m} failed on Hodge quad {q}")
            basis_qs = drec["len4_basis_quads"]
            require(len(basis_qs) == exp_rk, f"m={m} basis quad count mismatch")
            rk = exact_q_rank_of_tuples(m, basis_qs)
            require(rk == exp_rk, f"m={m} basis quad exact Q-rank mismatch: {rk} != {exp_rk}")
            fives: List[List[int]] = []
            if m % 5 == 0:
                s = m // 5
                for a in range(1, m):
                    n5 = (-5 * a) % m
                    if n5 != 0:
                        t5 = [(a + k * s) % m for k in range(5)] + [n5]
                        if 0 not in t5:
                            require(eval_sparse_dual(m, terms, t5) == 0, f"Dual phi_{m} failed on 5-dist {t5}")
                            fives.append(t5)
            got_evals = [eval_sparse_dual(m, terms, o) for o in drec["wall_orbits"]]
            require(got_evals == drec["wall_evals"] and all(v != 0 for v in got_evals), f"Dual phi_{m} wall eval mismatch")
            if plant == 0:
                base_plus_5 = basis_qs + fives
                rk5 = exact_q_rank_of_tuples(m, base_plus_5)
                require(rk5 == exp_rk5, f"m={m} (len4 + 5-dist) Q-rank mismatch: {rk5} != {exp_rk5}")
                rk_rep = exact_q_rank_of_tuples(m, base_plus_5 + drec["wall_orbits"])
                require(rk_rep == exp_rk_rep, f"m={m} (+single wall reps) Q-rank mismatch: {rk_rep} != {exp_rk_rep}")
                orb_seen: Set[Tuple[int, ...]] = set()
                wall_unit_orbit: List[List[int]] = []
                for wo in drec["wall_orbits"]:
                    for tu in units_all(m):
                        cand = tuple(sorted((tu * x) % m for x in wo))
                        if cand not in orb_seen:
                            orb_seen.add(cand)
                            wall_unit_orbit.append(list(cand))
                rk_orb = exact_q_rank_of_tuples(m, base_plus_5 + wall_unit_orbit)
                require(rk_orb == exp_rk_orb, f"m={m} (+wall unit orbit) Q-rank mismatch: {rk_orb} != {exp_rk_orb}")

    # Verify all 7 archived level-lift tests failed to close with exhausted components
    if plant == 0:
        lifts = master["wall_lift_tests"]  # type: ignore[index]
        require(len(lifts) == 7, f"Expected 7 wall_lift_tests, got {len(lifts)}")
        for lt in lifts:
            require(lt["closes"] is False and lt["exhausted_component"] is True, f"Unexpected lift close: {lt}")

    # Replay ALL top_5 and gcy-p74 named sixfold reductions on X_44^6 (d_min=21) and X_52^6 (d_min=18)
    sixfold_checked = 0
    if plant in (0, 10):
        sf = master["sixfold_44_52_sharpened"]  # type: ignore[index]
        for ms, exp_dmin, exp_ddims, exp_named_dmin in (("44", 21, [1, 10, 10], 21), ("52", 18, [6, 12], 26)):
            if plant == 10 and ms != "44":
                continue
            m = int(ms)
            us = units_all(m)
            uh = units_half(m)
            cache: Dict[Tuple[int, int, int], Tuple[int, Tuple[int, ...], Tuple[int, ...]]] = {}

            def check_four_triples(trs_raw: List[List[int]]) -> Tuple[int, List[int]]:
                infos = [cm_triple_info(m, tuple(t), us, uh, cache) for t in trs_raw]  # type: ignore[arg-type]
                distinct_dims: Dict[Tuple[int, ...], int] = {}
                for ds, ik, _ in infos:
                    distinct_dims[ik] = ds
                dd = sorted(distinct_dims.values())
                return sum(dd), dd

            named_d, named_dd = check_four_triples(sf[ms]["gcy_p74_named_example_triples"])
            require(named_d == exp_named_dmin, f"X_{m}^6 named example d_min mismatch: {named_d} != {exp_named_dmin}")
            require(named_dd == sf[ms]["gcy_p74_named_example_sharpened_distinct_dims"], f"X_{m}^6 named distinct dims mismatch")

            for idx_t, item in enumerate(sf[ms]["top_5"]):
                got_d, got_dd = check_four_triples(item["four_triples"])
                target_d = 31 if (plant == 10 and m == 44 and idx_t == 0) else int(item["d_min_exact_isog"])
                require(got_d == target_d and got_dd == item["distinct_isog_dims"], f"X_{m}^6 top[{idx_t}] mismatch")
                if idx_t == 0:
                    require(got_d == exp_dmin and got_dd == exp_ddims, f"X_{m}^6 global min mismatch")
                sixfold_checked += 1
            require(int(sf[ms]["count_dim_le_6"]) == 0, f"Expected 0 dim<=6 reductions on X_{m}^6")

    return {"trees_replayed": total_trees, "quads_replayed": total_quads, "sixfold_replayed": sixfold_checked}


# ---------------------------------------------------------------------------
# Stage 4: Verbatim Lean-to-JSON, Manuscript/README & 1-to-1 Citation Parity
# ---------------------------------------------------------------------------

def _parse_lean_def_list_body(lean_txt: str, def_name: str) -> str:
    m = re.search(rf"def\s+{re.escape(def_name)}\b[^\n]*:=\s*(\[[\s\S]*?\n\s*\]|\[[^\n]*\])", lean_txt)
    require(m is not None, f"Could not locate Lean definition {def_name}")
    return m.group(1)  # type: ignore[union-attr]


def run_stage_4_parity(master: Dict[str, object], plant: int = 0) -> Dict[str, int]:
    lean_txt = LEAN_MAIN_PATH.read_text(encoding="utf-8")
    lean_checks = 0

    # 4A: Verbatim Lean-to-JSON parity for dual terms and basis quads (m = 70, 110, 114)
    dual_obs = master["dual_obstructions_70_110_114"]  # type: ignore[index]
    for ms in ("70", "110", "114"):
        t_raw = _parse_lean_def_list_body(lean_txt, f"dual{ms}Terms")
        parsed_terms = [[int(a), int(w)] for a, w in re.findall(r"\(\s*(\d+)\s*,\s*(-?\d+)\s*\)", t_raw)]
        require(parsed_terms == dual_obs[ms]["terms"], f"Lean dual{ms}Terms != JSON")
        q_raw = _parse_lean_def_list_body(lean_txt, f"dual{ms}BasisQuads")
        parsed_quads = [[int(x) for x in grp.split(",")] for grp in re.findall(r"\[\s*(\d+\s*,\s*\d+\s*,\s*\d+\s*,\s*\d+)\s*\]", q_raw)]
        require(parsed_quads == dual_obs[ms]["len4_basis_quads"], f"Lean dual{ms}BasisQuads != JSON")
        lean_checks += 2

    # 4B: Verbatim Lean-to-JSON parity for all 8 gap classes + winning 4-triple SK trees
    for rec in master["eight_gap_classes_routing"]:  # type: ignore[index]
        gid = int(rec["id"])
        m = int(rec["m"])
        orb_str = "[" + ", ".join(str(x) for x in rec["orbit"]) + "]"
        bt = rec["routing"]["best_tree"]
        trs_str = " ".join(f"({t[0]}, {t[1]}, {t[2]})" for t in bt["triples"])
        d_min = int(rec["routing"]["d_min"])
        require(
            f"isPrimitive {m} {orb_str} = true" in lean_txt and trs_str in lean_txt and f" {d_min} = true" in lean_txt,
            f"Lean cert_gap{gid} parity mismatch against JSON",
        )
        lean_checks += 1

    # 4C: Verbatim Lean-to-JSON parity for sharpened sixfolds X_44^6 (21) and X_52^6 (18)
    for ms, d_exp in (("44", 21), ("52", 18)):
        trs = master["sixfold_44_52_sharpened"][ms]["top_5"][0]["four_triples"]  # type: ignore[index]
        for t in trs:
            require(f"({t[0]}, {t[1]}, {t[2]})" in lean_txt, f"Lean X_{ms}^6 triple {t} missing")
        require(f" {d_exp} = true" in lean_txt, f"Lean X_{ms}^6 d_min={d_exp} missing")
        lean_checks += 1

    # 4D: Manuscript & README numeric, byline, hygiene, and 1-to-1 citation parity
    ms_txt = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd_txt = README_PATH.read_text(encoding="utf-8")
    if plant == 12:
        ms_txt = ms_txt.replace("78,299", "78,298")

    required_tokens = [
        "gcy-p80-hodge-even-fermat-v1",
        "10.5281/zenodo.24633821",
        "78,299",
        "73,818",
        "4,481",
        "70 / 74",
        "15 / 15",
        "13 / 13",
        "798",
        "840",
        "4,147",
        "29",
        "36",
        "40",
        "42",
        "54",
        "60",
        "21",
        "18",
        "140",
        "root cryptographic integrity anchor",
        "zero_repetition_of_nondivisorial_four_signs",
        "parametric_4r_gamma4_hodge_sum",
        "unit orbit",
        r"\{5, 7\}",
        r"\{6, 9, 10, 15, 21\}",
        "2609.27916",
        "only these two pairs are needed for pairwise distinctness",
        "10.1016/j.matpur.2026.103876",
        "M. Miranda, H. Movasati, L. Rufino, and R. Villaflor",
        "J. J. Ramón Marí",
        "D. Favero and T. L. Kelly",
        "E. Markman",
        "S. Floccari and L. Fu",
        "R. Jumagulov",
        "N. Li",
    ]
    ms_only_tokens = {
        "only these two pairs are needed for pairwise distinctness",
        "10.1016/j.matpur.2026.103876",
        "M. Miranda, H. Movasati, L. Rufino, and R. Villaflor",
        "J. J. Ramón Marí",
        "D. Favero and T. L. Kelly",
        "E. Markman",
        "S. Floccari and L. Fu",
        "R. Jumagulov",
        "N. Li",
    }
    for tok in required_tokens:
        if tok in ms_only_tokens:
            require(tok in ms_txt, f"MANUSCRIPT.md missing required citation/parity token: {tok!r}")
        else:
            require(tok in ms_txt and tok in rd_txt, f"Missing required parity token in MANUSCRIPT.md / README.md: {tok!r}")

    # Enforce RC1 B1 negative regression guard banning the false six-pair implication phrase
    rx_b1 = re.compile(r"implies\s+all\s+(?:six|6)\s+pairs(?:\s+are\s+non-?divisorial)?", re.I)
    for label, txt in (("MANUSCRIPT.md", ms_txt), ("README.md", rd_txt)):
        m_b1 = rx_b1.search(txt)
        if m_b1 is not None:
            raise VerificationError(f"RC1 B1 regression detected in {label}: {m_b1.group(0)!r}")

    # Enforce zero exclamation marks and zero restricted hype words in public .md prose
    rx_rest = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.I)
    for label, txt in (("MANUSCRIPT.md", ms_txt), ("README.md", rd_txt)):
        require("!" not in txt, f"Exclamation mark found in {label}")
        for ln in txt.splitlines():
            if re.match(r"^\s*-\s*\[\d+\]\s+", ln):
                continue
            m_r = rx_rest.search(ln)
            if m_r is not None:
                raise VerificationError(f"Restricted word {m_r.group(0)!r} found in {label}")

    # Exact 1-to-1 citation check [1]..[27] in MANUSCRIPT.md
    body, refs_part = ms_txt.split("## 7. References", 1)
    ref_nums = sorted(int(m.group(1)) for m in re.finditer(r"^\s*-\s*\[(\d+)\]\s+", refs_part, re.M))
    require(ref_nums == list(range(1, 28)), f"Expected references [1]..[27], got {ref_nums}")
    cited: Set[int] = set()
    for m_c in re.finditer(r"(?<!`)\[(\d+(?:\s*,\s*\d+)*)\](?!`)", body):
        nums = [int(x.strip()) for x in m_c.group(1).split(",")]
        if all(1 <= n <= 27 for n in nums):
            cited.update(nums)
    require(sorted(cited) == ref_nums, f"1-to-1 reference mismatch: missing={sorted(set(ref_nums)-cited)} extra={sorted(cited-set(ref_nums))}")

    return {"lean_json_checks": lean_checks, "tokens_checked": len(required_tokens), "refs_1to1": len(ref_nums)}


# ---------------------------------------------------------------------------
# Stage 5: 12/12 Isolated Planted Python Negative Controls
# ---------------------------------------------------------------------------

PLANTED_CONTROLS = [
    (1, "tampered_master_data_sha256"),
    (2, "planted_non_hodge_character_m33"),
    (3, "corrupted_odd_89_total_vs_78299"),
    (4, "corrupted_m33_to_66_lift_quadruple"),
    (5, "corrupted_m44_two_pair_quadruple"),
    (6, "bogus_markman_dmin5_claim_on_W70"),
    (7, "bogus_ramon_mari_claim_on_W114"),
    (8, "corrupted_simple_dim_on_W110_triple"),
    (9, "corrupted_dual_phi70_sign_flip"),
    (10, "corrupted_X44_sixfold_dmin31_vs_21"),
    (11, "bogus_W70_zero_walls_claim"),
    (12, "tampered_manuscript_78299_parity"),
]


def run_stage_5_planted_python() -> int:
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    env["NUMEXPR_NUM_THREADS"] = "1"
    for pid, label in PLANTED_CONTROLS:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-I", str(Path(__file__).resolve()), "--plant", str(pid)],
            cwd=str(BUNDLE_ROOT),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
            timeout=60,
        )
        require(
            proc.returncode == 1,
            f"Planted Python control NC{pid} ({label}) failed to exit 1 (got rc={proc.returncode})",
        )
    return len(PLANTED_CONTROLS)


# ---------------------------------------------------------------------------
# Stage 6: Standalone Zero-Mathlib Lean 4.34.1 B3+/B4+ Kernel Replay
# ---------------------------------------------------------------------------

def build_lean_env(lean_bin: str, tmp_dir: Path) -> Dict[str, str]:
    lean_dir = str(Path(lean_bin).resolve().parent)
    env = os.environ.copy()
    env["PATH"] = f"{lean_dir}{os.pathsep}{env.get('PATH', '')}"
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
    require(pref.returncode == 0 and bool(pref.stdout.strip()), f"lean --print-prefix failed on {lean_bin}")
    env["LEAN_SYSROOT"] = pref.stdout.strip()
    return env


def _verify_lean_binary(cand: Path, source_label: str) -> Tuple[str, str]:
    require(cand.is_file(), f"{source_label} Lean binary does not exist: {cand}")
    cstr = str(cand.resolve())
    env = os.environ.copy()
    env["PATH"] = f"{Path(cstr).parent}{os.pathsep}{env.get('PATH', '')}"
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


def locate_lean_4341(explicit: str | None) -> Tuple[str, str]:
    if explicit is not None:
        require(bool(explicit.strip()), "Explicit --lean path must not be empty")
        return _verify_lean_binary(Path(explicit), "Explicit --lean")

    env_bin = os.environ.get("LEAN_BIN")
    if env_bin is not None:
        require(bool(env_bin.strip()), "Environment LEAN_BIN is set but empty")
        return _verify_lean_binary(Path(env_bin), "Environment LEAN_BIN")

    candidates: List[Path] = []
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

    seen: Set[str] = set()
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


def run_stage_6_lean_b3_b4(explicit_lean: str | None) -> Dict[str, object]:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_sha = sha256_file(Path(lean_bin))
    print(f"  [Stage 6 Lean] LEAN_VERSION_OK ({ver_str} | sha256={lean_sha[:16]}...)")

    with tempfile.TemporaryDirectory(prefix="gcy_p80_hodge_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for nm in (
            "HodgeEvenFermatCertified.lean",
            "HodgeEvenFermatCertified_planted_fail.lean",
            "CheckReplay.lean",
        ):
            shutil.copyfile(LEAN_DIR / nm, tmp / nm)

        env = build_lean_env(lean_bin, tmp)

        t_comp = time.perf_counter()
        p_main = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "HodgeEvenFermatCertified.olean"),
                str(tmp / "HodgeEvenFermatCertified.lean"),
            ],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(p_main.returncode == 0, f"Lean main compile failed (rc={p_main.returncode}): {p_main.stdout}\n{p_main.stderr}")
        require((p_main.stdout + p_main.stderr).strip() == "", f"Unexpected Lean warnings: {p_main.stdout}\n{p_main.stderr}")
        dt_comp = time.perf_counter() - t_comp
        print(f"  [Stage 6 Lean] LEAN_COMPILE_OK (0 errors, 0 warnings, {dt_comp:.2f}s)")

        t_rep = time.perf_counter()
        p_rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "HodgeEvenFermatCertified", ",".join(LEAN_TARGETS)],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(p_rep.returncode == 0, f"CheckReplay failed (rc={p_rep.returncode}): {p_rep.stdout[-400:]}\n{p_rep.stderr}")
        require("Classical.choice" not in p_rep.stdout, "Classical.choice detected in CheckReplay output")

        seen_decls: Set[str] = set()
        seen_targets: Set[str] = set()
        seen_helpers: Set[str] = set()
        empty_cnt = propext_cnt = pq_cnt = 0
        replay_line = ""

        for raw in p_rep.stdout.splitlines():
            ln = raw.strip()
            if ln.startswith("DECL_OK "):
                m = re.fullmatch(r"DECL_OK (\S+) axioms=\[(.*?)\]", ln)
                require(m is not None, f"Malformed DECL_OK: {ln}")
                dname, ax = m.group(1), m.group(2)
                require(dname in EXPECTED_TARGET_AXIOMS, f"Unexpected target declaration: {dname}")
                require(ax == EXPECTED_TARGET_AXIOMS[dname], f"Exact axiom set mismatch on {dname}: [{ax}] != [{EXPECTED_TARGET_AXIOMS[dname]}]")
                seen_decls.add(dname)
                if ax == "":
                    empty_cnt += 1
                elif ax == "propext":
                    propext_cnt += 1
                else:
                    pq_cnt += 1
            elif ln.startswith("DECL_TYPE "):
                _, dname, payload = ln.split(" ", 2)
                require(dname in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected DECL_TYPE: {dname}")
                py_h = sha256_bytes(payload.encode("utf-8"))
                require(
                    py_h == PINNED_LEAN_TARGET_TYPE_SHA256[dname],
                    f"B3 target type SHA-256 mismatch on {dname}: got {py_h}, expected {PINNED_LEAN_TARGET_TYPE_SHA256[dname]}",
                )
                seen_targets.add(dname)
            elif ln.startswith("LOCAL_DECL "):
                _, hname, payload = ln.split(" ", 2)
                require(hname in PINNED_LEAN_HELPER_DEF_SHA256, f"Unexpected LOCAL_DECL: {hname}")
                helper_sha = sha256_bytes(payload.encode("utf-8"))
                require(
                    helper_sha == PINNED_LEAN_HELPER_DEF_SHA256[hname],
                    f"B3+ helper def SHA-256 mismatch on {hname}: got {helper_sha}, expected {PINNED_LEAN_HELPER_DEF_SHA256[hname]}",
                )
                seen_helpers.add(hname)
            elif ln.startswith("KERNEL_REPLAY_OK "):
                replay_line = ln

        require(seen_decls == set(EXPECTED_TARGET_AXIOMS), "Target DECL_OK coverage mismatch")
        require(seen_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256), "DECL_TYPE B3 pin coverage mismatch")
        require(seen_helpers == set(PINNED_LEAN_HELPER_DEF_SHA256), "LOCAL_DECL B3+ helper pin coverage mismatch")
        require(empty_cnt == 8 and propext_cnt == 17 and pq_cnt == 5, f"Unexpected axiom counts: {(empty_cnt, propext_cnt, pq_cnt)}")
        expected_sum = (
            f"KERNEL_REPLAY_OK module=HodgeEvenFermatCertified constants={EXPECTED_TOTAL_CONSTANTS} "
            f"targets=30 helpers=50 classicalChoice=0 trustLevel=0"
        )
        require(replay_line == expected_sum, f"KERNEL_REPLAY_OK mismatch: {replay_line!r} != {expected_sum!r}")
        dt_rep = time.perf_counter() - t_rep
        print(
            f"  [Stage 6 Lean] {replay_line} ({dt_rep:.2f}s; axioms: 8 [], 17 [propext], 5 [propext, Quot.sound]; "
            f"B3+ pins 30+50/80 OK)"
        )

        t_pf = time.perf_counter()
        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "HodgeEvenFermatCertified_planted_fail.lean")],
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
        dt_pf = time.perf_counter() - t_pf
        print(f"  [Stage 6 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (10/10 refuted, exit={plant_proc.returncode}, {dt_pf:.2f}s)")

    return {"compile_s": round(dt_comp, 2), "replay_s": round(dt_rep, 2), "planted_s": round(dt_pf, 2)}


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert pure-Python 3 stdlib + Lean 4.34.1 offline verifier for gcy-p80-hodge-even-fermat-v1."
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
            if p == 1:
                run_stage_0_integrity(plant=1)
            else:
                master = json.loads(MASTER_CERT_PATH.read_text(encoding="utf-8"))
                if p in (2, 3, 4):
                    run_stage_1_odd_litmus(master, plant=p)
                elif p in (5, 11):
                    run_stage_2_even_closures(master, plant=p)
                elif p in (6, 7, 8, 9, 10):
                    run_stage_3_gaps_duals_sixfolds(master, plant=p)
                elif p == 12:
                    run_stage_4_parity(master, plant=12)
                else:
                    raise VerificationError(f"Unknown planted control id: {p}")
            sys.stderr.write(f"ERROR: Planted control NC{p} unexpectedly succeeded\n")
            return 2

        require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")

        mode = "python -B -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p80-hodge-even-fermat-v1 ({mode}, exact-stdlib=True)")

        ts = time.perf_counter()
        n_sealed, master = run_stage_0_integrity(plant=0)
        print(
            f"  [Stage 0 Integrity] PASS ({time.perf_counter() - ts:.2f}s): AST_ASSERTS=0 | "
            f"exact {len(EXPECTED_FILES)} files & {len(EXPECTED_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed}) | data hash pinned"
        )

        if not args.only_lean:
            ts = time.perf_counter()
            s1 = run_stage_1_odd_litmus(master, plant=0)
            print(
                f"  [Stage 1 Odd Litmus] PASS ({time.perf_counter() - ts:.2f}s): 89 levels -> {s1['all_total']:,} exact "
                f"({s1['prim_total']:,} prim + 4,481 imprim) | {s1['live_odd_levels']}/4 live odd enumerations | "
                f"m=33->66, m=45/105, m=39, m=51 reconciled | planted non-Hodge rejected"
            )

            ts = time.perf_counter()
            s2 = run_stage_2_even_closures(master, plant=0)
            print(
                f"  [Stage 2 Even Closures] PASS ({time.perf_counter() - ts:.2f}s): 70/74 even [4,150] closed (4 open: 70,110,114,140) | "
                f"15/15 target fourfolds live-verified ({s2['live_orbits']} orbits, {s2['direct_2p']}+{s2['chained_2p']}=89/89 2p) | "
                f"46+196 parametric 4r + m=132 4*orb33 + {{70,110,114}} live OK"
            )

            ts = time.perf_counter()
            s3 = run_stage_3_gaps_duals_sixfolds(master, plant=0)
            print(
                f"  [Stage 3 Gaps/Duals/Sixfolds] PASS ({time.perf_counter() - ts:.2f}s): {s3['trees_replayed']}/840 SK trees "
                f"(0/840 in Buckets 0-3) | {s3['quads_replayed']:,} live quads annihilated + Q-ranks (17,27,37; reps 21,33,38; orbits 22,34,38) + 0/7 lifts | "
                f"{s3['sixfold_replayed']}/10 sixfold isogeny replays (X_44^6=21, X_52^6=18) OK"
            )

        ts = time.perf_counter()
        s4 = run_stage_4_parity(master, plant=0)
        print(
            f"  [Stage 4 Parity] PASS ({time.perf_counter() - ts:.2f}s): {s4['lean_json_checks']}/16 verbatim Lean<->JSON checks | "
            f"{s4['tokens_checked']} prose/byline tokens + B1 guard | {s4['refs_1to1']}/{s4['refs_1to1']} 1-to-1 references OK"
        )

        n_planted = 0
        if not args.only_lean and not args.skip_planted:
            ts = time.perf_counter()
            n_planted = run_stage_5_planted_python()
            print(
                f"  [Stage 5 Planted Python] PASS ({time.perf_counter() - ts:.2f}s): "
                f"{n_planted}/{n_planted} isolated `python -B -O -I` planted controls rejected (exit=1)"
            )

        if args.skip_lean:
            print(
                f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; exact_stdlib=1 planted={n_planted} "
                f"elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
            )
            return 0

        ts = time.perf_counter()
        run_stage_6_lean_b3_b4(args.lean)
        dt6 = time.perf_counter() - ts
        print(
            f"ALL_BUNDLE_CHECKS_PASSED (exact_stdlib=1 planted_python={n_planted} planted_lean=10 "
            f"lean_sec={dt6:.2f}s elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
