#!/usr/bin/env python3
"""Standalone zero-assert offline verifier for gcy-p82-hodge-fermat-70-140-uniruled-v1.

Verifies the Kang-free twisted-cubic uniruledness closure of Fermat fourfolds X_70^4
and X_140^4 (advancing even degrees 4 <= m <= 150 from 70/74 to 72/74 without Kang 2016)
and the four-mechanism obstructions on the final 2/74 degrees (m = 110 and m = 114)
across 7 complete stages:

  - Stage 0: Zero Python AST assert statements, exact bundle manifest (16 files, 3 dirs),
             SHA256SUMS.txt 1-to-1 verification (15/15 sealed files), MANIFEST.json parity
             (14/14 content files), and pinned SHA-256 + pre-registration digest of
             data/hodge_ds_certificates.json.
  - Stage 1: Live from-scratch Phase 0 orbit enumeration on {35, 70, 110, 114, 140}
             (1, 33, 41, 87, 92 primitive indecomposable orbits), full two-pair BFS
             reproducing exact surviving wall counts (0, 1, 2, 3, 0), stabilizers, and
             Galois orbit dimensions.
  - Stage 2: Live Mechanism M1 replay: Y_{W_70} Hodge diamond [0, 4, 40, 4, 0], Stratum A
             (Hirzebruch-Jung 1/35(1, 3), det=35, dual basis, age=8), Stratum B (3D smooth
             cone in covolume-140 lattice L_024, det=140, M_dual * M^T = 70 * I_3, age=8),
             cleared canonical intersection -4, gcd=2 => K . C_pm = -2 < 0, concrete curve
             sum = 0, 5/5 exact Z[t] Bezout coprimality identities, m = 210 two-pair link to
             3*W_70, W_110/W_114 h^{4,0} = 1 witnesses + W_110_2 Riemann-Hurwitz ample
             K_Y = psi^* O(5/11), exhaustive Delsarte + linear-column exclusion across all
             7 stubborn orbits, and updated [4, 150] 72/74 summary bookkeeping (open = [110, 114]).
  - Stage 3: Live Mechanisms M2, M3, M4 replay: all 6,806 live Hodge (1,1) quadruples and
             all prime p-distributions at {70, 110, 114, 140} annihilated mod 2 by sparse
             supports while stubborn orbits evaluate odd, 4/4 exact 2*v(W_m) integer
             decompositions, formal module invariants & 4 new higher lifts, all 70
             X_m^2 x X_m^2 surface splits (incl. rank 24 > 23 on W_70 and p_g >= 2 on
             W_110/W_114 + m = 210, 220), all 105 X_m^1 x X_m^3 threefold splits, 7*105
             Shioda-Katsura Weil tree bounds, and M4 projective cycle exclusions.
  - Stage 4: Exact verbatim Lean-to-JSON parity across orbW*, mod2Supp*, basisQuads*,
             decomp2W*, b3_expr_pins.json, lean-toolchain, plus exact title, root
             cryptographic integrity anchor, 1-to-1 [1]-[33] citation, and prose hygiene
             checks across all 5 packaged Markdown files and CITATION.cff.
  - Stage 5: 14/14 isolated `python -B -O -I` planted Python negative controls strictly
             rejected with exit code 1 and expected diagnostics.
  - Stage 6: Standalone zero-Mathlib Lean 4.34.1 B3+/B4+ verification (skipped under
             --skip-lean): strictly fail-closed --lean / LEAN_BIN resolution with PATH
             prepending, explicit `lean --version` check, escape-hatch scan, temp-dir
             `-DwarningAsError=true` compilation (0 writes inside unpacked directory),
             `CheckReplay.lean` kernel replay at trustLevel = 0 and classicalChoice = 0
             (115 constants, 22/22 pinned DECL_TYPE SHA-256s + exact axiom sets, 65/65
             pinned LOCAL_DECL helper SHA-256s + helper bundle SHA-256), and 12/12
             individual kernel refutations in lean/HodgeDSCovered_planted_fail.lean.

100% Pure Python 3 standard library only (0 third-party imports in all modes);
0 Python AST assert statements; safe under `python -B -I` and `python -B -O -I`;
writes 0 bytes inside unpacked bundle.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter, defaultdict, deque
import copy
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
from typing import Any, Dict, List, Sequence, Set, Tuple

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
MASTER_CERT_PATH = DATA_DIR / "hodge_ds_certificates.json"

BUNDLE_ID = "gcy-p82-hodge-fermat-70-140-uniruled-v1"
EXPECTED_TITLE = (
    "Twisted-Cubic Uniruledness Closure of Fermat Fourfolds X_70^4 and X_140^4 "
    "(72/74 Without Kang 2016) and Four-Mechanism Obstructions on X_110^4 and X_114^4"
)
EXPECTED_PREDICTIONS_SHA256 = "bb39203936c7392821941f5029621db10c625b20a97f1ca36dda0a01bdaf1b63"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 115
EXPECTED_LEAN_HELPERS = 65
EXPECTED_KERNEL_SUMMARY = (
    "KERNEL_REPLAY_OK module=HodgeDSCovered constants=115 targets=22 helpers=65 classicalChoice=0 trustLevel=0"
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
    "data/hodge_ds_certificates.json",
    "lean/CheckReplay.lean",
    "lean/HodgeDSCovered.lean",
    "lean/HodgeDSCovered_planted_fail.lean",
    "lean/b3_expr_pins.json",
    "lean/lean-toolchain",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

EXPECTED_DATA_SHA256: dict[str, str] = {
    "data/hodge_ds_certificates.json": "7c3f9bc3379e6f1b54fe5f383c8322ffcc4bb1571975cfab34e873e7e4e5d661",
}

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    "HodgeDSCovered.mod2_parity_blocks_integral_span": "dc1b274780463866aea192b770609e3b4d3c79fc44ede331815497e5cf369e73",
    "HodgeDSCovered.mod2_odd_target_not_in_integral_span": "b0e6ec8c00c7821fdb67d28bf3ac587ce4ff025510f18ea7e951f39baff455cd",
    "HodgeDSCovered.partition_6_parts_ge_2_classification": "0a777394839e6aa52827741bace4a34873c1a430508624f73ca21b9064746cc9",
    "HodgeDSCovered.cleared_canonical_intersection_negative": "7c52b31460b0e3149fe86a4bdde3a6a0ecffaf0a4ddfa068509786c6c8a257d4",
    "HodgeDSCovered.cert_phase0_W70_anatomy": "db72141ffee70ff3d22798983da7349c88b4a2bc5d54e003f67329f1442a81bb",
    "HodgeDSCovered.cert_phase0_W110_two_orbits_and_quad_link": "228541353325942e78b6980f6744849ed165c453f2b9ae1ab8595e30f63593dd",
    "HodgeDSCovered.cert_phase0_W114_three_orbits": "5dcdb9586ec85bd55b57c2c71ddee514f244f48b56ca440aca1c61fe8bd18715",
    "HodgeDSCovered.cert_phase0_W140_imprim_and_m35_5dist": "df7e411aefb8fee799ac1ccd60f3ffbc01731191e5a66c52156f514e365208f3",
    "HodgeDSCovered.cert_M1_Y_W70_hodge_diamond_h40_zero": "58cba7e4c411980ce17b5a3645c6194f637589d77d38efb500626d498073e8ba",
    "HodgeDSCovered.cert_M1_Y_W70_stratum_A_hirzebruch_jung": "d323bc6b6739b6c47acb76627ec3a83762bc981b7bdfe41532dbb29fb0cd8162",
    "HodgeDSCovered.cert_M1_Y_W70_stratum_B_smooth_3d_cone_024": "2cabb22e87455bdb8958157b1f541d06347980f62f4fae1c9e51018a1ef39f57",
    "HodgeDSCovered.cert_M1_Y_W70_twisted_cubic_canonical_negativity_and_transversality": "14fcd0db4b2f14d1898e54bd627e2911a4bbbd4937c9c0c75261a12350e3ddd6",
    "HodgeDSCovered.cert_M1_W70_m210_two_pair_link_to_3xW70": "8bd2e31fe827e78497e20a4a2fddb00a650e0d34c52b41448f30c30a1ff56858",
    "HodgeDSCovered.cert_M1_W110_and_W114_h40_birational_obstructions": "a034447ecaf6016422ea2aad7ad1f850faecced2208664cf039bd25e4e8307dd",
    "HodgeDSCovered.cert_M1_no_linear_delsarte_columns_all_7_orbits": "51915696451cfaddebcc9690829aa144c398fe90c5fd67f96b29f9728e6ec1cd",
    "HodgeDSCovered.cert_M2_m70_mod2_wall_and_2v_decomp": "7a5f098dc739a861f51d80a318a63ac1f3e0f19169a448835fd954b69601e421",
    "HodgeDSCovered.cert_M2_m110_mod2_wall_and_2v_decomp": "f4439f4be2e686cb01723018632663e2d6769c3842ccc813fc2d9f046a97b92a",
    "HodgeDSCovered.cert_M2_m114_mod2_wall_and_2v_decomp": "c190c77d2afe8e64f410c7ba6bc1cc9d3f6c8ddcea1c1875261963611c9a78da",
    "HodgeDSCovered.cert_M2_m140_mod2_wall_and_2v_decomp": "c20b567ef827a0e1e9d07ce364a3c3b28a33c0ce7ac72cbeec1b4d58623537f5",
    "HodgeDSCovered.cert_M3_W70_k3_type_splits_rank24_exceeds_HK_bound": "dfa3bc7325a247edb89ad131f028ac02ff30b324c5318bdcbf4b63e0335fe6df",
    "HodgeDSCovered.cert_M3_W110_W114_all_surface_splits_pg_ge_2_and_level1_IJ": "bbf7faacc727f39d09da5e5054cf093ce7e3db42053fda511d17293014080652",
    "HodgeDSCovered.cert_bookkeeping_even_4_150_excluding_110_114": "a2dc56d1523b0317cb6b54e509dc1731217d3be29978ea15c372dee5d20bd418",
}

EXPECTED_TARGET_AXIOMS: dict[str, str] = {
    "HodgeDSCovered.mod2_parity_blocks_integral_span": "[propext, Quot.sound]",
    "HodgeDSCovered.mod2_odd_target_not_in_integral_span": "[propext, Quot.sound]",
    "HodgeDSCovered.partition_6_parts_ge_2_classification": "[propext, Quot.sound]",
    "HodgeDSCovered.cleared_canonical_intersection_negative": "[propext]",
    "HodgeDSCovered.cert_phase0_W70_anatomy": "[propext]",
    "HodgeDSCovered.cert_phase0_W110_two_orbits_and_quad_link": "[propext]",
    "HodgeDSCovered.cert_phase0_W114_three_orbits": "[propext]",
    "HodgeDSCovered.cert_phase0_W140_imprim_and_m35_5dist": "[propext]",
    "HodgeDSCovered.cert_M1_Y_W70_hodge_diamond_h40_zero": "[]",
    "HodgeDSCovered.cert_M1_Y_W70_stratum_A_hirzebruch_jung": "[]",
    "HodgeDSCovered.cert_M1_Y_W70_stratum_B_smooth_3d_cone_024": "[]",
    "HodgeDSCovered.cert_M1_Y_W70_twisted_cubic_canonical_negativity_and_transversality": "[]",
    "HodgeDSCovered.cert_M1_W70_m210_two_pair_link_to_3xW70": "[]",
    "HodgeDSCovered.cert_M1_W110_and_W114_h40_birational_obstructions": "[]",
    "HodgeDSCovered.cert_M1_no_linear_delsarte_columns_all_7_orbits": "[propext]",
    "HodgeDSCovered.cert_M2_m70_mod2_wall_and_2v_decomp": "[]",
    "HodgeDSCovered.cert_M2_m110_mod2_wall_and_2v_decomp": "[]",
    "HodgeDSCovered.cert_M2_m114_mod2_wall_and_2v_decomp": "[]",
    "HodgeDSCovered.cert_M2_m140_mod2_wall_and_2v_decomp": "[]",
    "HodgeDSCovered.cert_M3_W70_k3_type_splits_rank24_exceeds_HK_bound": "[propext]",
    "HodgeDSCovered.cert_M3_W110_W114_all_surface_splits_pg_ge_2_and_level1_IJ": "[propext]",
    "HodgeDSCovered.cert_bookkeeping_even_4_150_excluding_110_114": "[]",
}

PINNED_LEAN_HELPER_SHA256: dict[str, str] = {
    "HodgeDSCovered.allPrimePDistributions": "a62fd543bbba768249d6a9c018b39b596cb13cb3c850c1de4b21c34218c2b2c7",
    "HodgeDSCovered.allThreefoldSplitsLevel1": "317bf104191c48d389a84c85acf0412874e115ca5038301bd3e6de3e7076d2db",
    "HodgeDSCovered.basisQuads110": "fa3437648762cc974ee0008cbad31379512447950d622e28233bdb96bb3b221c",
    "HodgeDSCovered.basisQuads114": "539db35e3f4fcc1b1270e2b7603eb831108891ebb711d9b547e5d1458665bd6b",
    "HodgeDSCovered.basisQuads140": "28cdf1faff3add4e5355aacc521dca760e26085dfffe044ee33e6ec9764c854a",
    "HodgeDSCovered.basisQuads70": "cb47e37632994ef5bdbc5ca7f8a144f6f4ecccb0c4acd3d994dc3f863f7e90ad",
    "HodgeDSCovered.check2VDecomp": "2ead38d3822d5d9e65e20b690dd32828e14454158662113b16c8d0eb131f20f6",
    "HodgeDSCovered.check2VDecomp.match_1": "2b6851c683a378aa728809f751e4ed6b9f872882a0ff2d9711c35b15ee9b8ff6",
    "HodgeDSCovered.checkBezoutInt": "035e00ced2aeebede480735632d31dbc87cf19cee04ae8f9f0c448c517234612",
    "HodgeDSCovered.decomp2W110a": "4f72575b34d620fad0cabf611bdf490af12366fec7548608395f7496b01acb34",
    "HodgeDSCovered.decomp2W114a": "50995f2a041b2db90b7e1a572c32bafe273adb8ed28abf2e0a4cf17db1fae0ea",
    "HodgeDSCovered.decomp2W140": "7db2b627735e38d7a31fbb611540a7ff35dd3a7251bec61f8fa9f584e3c83735",
    "HodgeDSCovered.decomp2W70": "50fd78e1de40895baf6c2b7c488a4b6c2ad93228f6cbc2065d2dce45dc1bbd03",
    "HodgeDSCovered.evalLinearCombo": "183f3985f7d1171262f48cadccb5eabd3d8489d22e6adc5e0fc05aab99221ca4",
    "HodgeDSCovered.evalLinearCombo._f": "641cba0c936f254315c8cd1d4799f1408204856004afa4e4a61aef3dd637a353",
    "HodgeDSCovered.evalLinearCombo.match_1": "3c2ae61075bd4b57218a05a46318ee4c689e3dbb32267127dd2217be41bc618e",
    "HodgeDSCovered.evalSupportParity": "8c2bc671f6727de69b83e719f6d69060af8657e91f6a366f1970d57c650ec49c",
    "HodgeDSCovered.gcdList": "3466e20149346524e086dc5f888a5401dcada2db52f0138862127acec86b9a01",
    "HodgeDSCovered.hasLinearDelsarteCol6": "88b5e5a1044dc89270b81c3df536ac3a98f9959c0fd3b699626a33d601fc4d96",
    "HodgeDSCovered.hasStarSplit6": "e45478f6a50accdbdd9c60a976aca319b76bd14730a552a7daa5865fe50751c9",
    "HodgeDSCovered.hasStarSplit6._sparseCasesOn_1": "872bc4b783433e4800dfd99c48822f0e7474ee86f4ddf858e75799a60dbe0ead",
    "HodgeDSCovered.hasStarSplit6._sparseCasesOn_2": "ae8475596e3007f410b10d102da18b963515807a18e8e6290e33e4eb05273709",
    "HodgeDSCovered.hasStarSplit6.match_1": "a1e816702b8c7bf99d12074b8d06680702656aaff856bc2e7c742242391e0483",
    "HodgeDSCovered.insertSorted": "0297c69c0515901196eb149c5107c644609a8e5e0c676d81198d057af8523f2f",
    "HodgeDSCovered.insertSorted._f": "44ac84102cc91104a875a7ca6df22950642d82012cffe223ed04e1b6362de717",
    "HodgeDSCovered.insertSorted.match_1": "c45b962b0527f83c133bd021d26cf3bc0b53284274b13fe59b33cbf748632d94",
    "HodgeDSCovered.isAoki5Dist": "dd1498e1808e6e6a574c257c8fadae87d20e73231a014fe38a68ff6cbf46045d",
    "HodgeDSCovered.isDecomposable": "6676d00e8aa89ef2771a7b4e86326ea1fec55a979879c560fd88341de31ac982",
    "HodgeDSCovered.isDecomposable.go": "9a2dac359640891bbb511cd8f1a982e0e59ea63347303a6577d2d822149370f9",
    "HodgeDSCovered.isDecomposable.go._f": "c10df55b09477c3f71e5c7b0686fc5f4e1706c967bf5426046d5dd4fef685bef",
    "HodgeDSCovered.isHodgeTuple": "3d1fd3f927ea21c291c23a8c90e389eb512d837713b72f63cfab22158a06410f",
    "HodgeDSCovered.isPrimitiveTuple": "bc9224720b67474148c45c8637b8c465159ed933d4c84eee385816e5f1f32867",
    "HodgeDSCovered.mod2Supp110": "4d8a02839c4e22093145f40dfadb08006aa1dd6a4ce6f44268231c43e50c9130",
    "HodgeDSCovered.mod2Supp114": "86b82b97d8c7fd8bd5d3c3e19e39662b369c2d0b8b3c31dc3a1ed1696edce63a",
    "HodgeDSCovered.mod2Supp140": "4c50d40f6ad86e2f593396113caa0c9aa62d48a042f7bc3d4c97a7a5d9806079",
    "HodgeDSCovered.mod2Supp70": "f81d23d53974f49b972ceb330d27aaa6a2870dc6cfdda183a8425bbe971dbc53",
    "HodgeDSCovered.orbW110a": "dab52cf3aa61a650777a0ce4ac25ebe46b0e01266e23c653171c09184175c15f",
    "HodgeDSCovered.orbW110b": "189b281352669e067975cd1546cb3066698fe95e7173f66ef0acd2bc5eed5ae5",
    "HodgeDSCovered.orbW114a": "a8b535a937c5b7e0c93827042522b348da8ff924fd3c8020e879ec7996c8be36",
    "HodgeDSCovered.orbW114b": "e376ecdf90e49a03021d0fe9ea8d61e2d48db9c06b8f87d45575b5e0d41d1c70",
    "HodgeDSCovered.orbW114c": "3bc5126729ac70172d68b4ac15c45505470677828d2be74ab079bc8dde32c736",
    "HodgeDSCovered.orbW140Imprim": "0f7ebd85f4d6daf7edd5fefe156917894776b289ff1327362582fab882e13e39",
    "HodgeDSCovered.orbW70": "f557b4bbb82bacfa513c51b19821a5b5139f3bfc8cc002ae4221dc8975692054",
    "HodgeDSCovered.orbW70m210": "f050a03c96dce248382b1d6ca4485f821714594a0bc137ee6cc44d5747018f98",
    "HodgeDSCovered.orbitStabilizer": "a4dbd6a59e6324df48f6d323816f89ea101d06965cd80387962d93c7d3139e0a",
    "HodgeDSCovered.polyAddInt": "a204e86a3325381a226a2f50f89d8a9d42fa84cd7060615b4ac451a1c15d71fb",
    "HodgeDSCovered.polyAddInt.go": "b49b6927a180c1f33a5e8c560d0c32fe44722314aee83e296cc47300a9c9cc83",
    "HodgeDSCovered.polyAddInt.go._f": "9c6426461070ad9215230ce3ad501f72c54ae866a70146bf12389f29d2d28761",
    "HodgeDSCovered.polyAddInt.go.match_1": "1e410daa07d4f49622da0eaa38d8814401a84588096b5228bc2c9af9e04bf253",
    "HodgeDSCovered.polyIsConstInt": "beaf997e9b7c6cca1503425513cacfa52f516b67bd5e7012b81b22217c1d5d52",
    "HodgeDSCovered.polyMulInt": "9e3d7729946344f04cbed2372c312f2b202648716b7436778561ad3afc4c58b1",
    "HodgeDSCovered.polyMulInt.go": "f1be2ee718d0a201e3f03d34129781b26f10ac6ade400e3d7b053501e95dd629",
    "HodgeDSCovered.polyMulInt.go._f": "4dce6e1ef883db971acc332a058428c412a568530fd8edb7c06a7e152527e143",
    "HodgeDSCovered.polyMulInt.go.match_1": "8f195d09d79c5406f4148efb7cb928b27348c19c577f50c79550a0b99dcb8ee1",
    "HodgeDSCovered.polyScaleInt": "eb0bbbf8b819001cbaf6aff6090b65d7d262896c478c470abc2d4966a8914296",
    "HodgeDSCovered.scaleSorted": "70695640b4d2aa9e79f2d75d0c281da5c73f946b9556ac7eda93f08f63b424ac",
    "HodgeDSCovered.signedCoordAt": "197e6631d28808312668a58effc525b58e3152f14144a851a917ac0430d3ab39",
    "HodgeDSCovered.sortNat": "f818ef187ff1e3d094b052803f8a925b02e626f383a869f5a722a18ffa52b7c7",
    "HodgeDSCovered.surfaceSplitMinPg": "4b5a026814d5e84b80f3ab1435c339bc5a2ac32fd599dde9d0afa5dde8ac6be1",
    "HodgeDSCovered.surfaceSplitMinPg.match_1": "ccfbd1e4acf498c94fc026c4beabd890d5d4c8cac5c4ac8f844e9e692aeea0b0",
    "HodgeDSCovered.tupleWeight": "45545e53b2bf975707403becae940c4b292e1df3956c3a9fa2f1fd5df06ded97",
    "HodgeDSCovered.twistedQuotientHodge": "24e96d04552fd2bd44da6e09411d11c8805827d229dbf75fa1f94cac5399a498",
    "HodgeDSCovered.twistedQuotientHodgePair": "42557afab1ba4c5f16e9faa62152680fd19d4d9ff5cd3f549835ed2f2baec75c",
    "HodgeDSCovered.unitsHalfList": "5bb8fa796323de924aadd181bd776a2ed75d3160a9302075d0a2590f5574fbfb",
    "HodgeDSCovered.unitsList": "9501f2b26d3855b85f0e7df378ab4705c61d0366ca7d0c0c5acd8e5fac50a8d5",
}
HELPER_DEF_SHA: dict[str, str] = PINNED_LEAN_HELPER_SHA256
PINNED_LEAN_HELPER_BUNDLE_SHA256 = "eaaf017bd8ea3db0161f2a3edbe36978741ce97dd345597c43e1fa5e870b8aec"

FORBIDDEN_LEAN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bofReduceBool\b",
    r"\btrustCompiler\b",
    r"\bimplemented_by\b",
    r"@\[extern\b",
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|local|scoped)\s+)*axiom\s+",
    r"\bopaque\b",
    r"\bunsafe\b",
    r"\bClassical\.choice\b",
]


class VerificationError(Exception):
    """Raised on any verification failure (never uses Python `assert`)."""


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


# ---------------------------------------------------------------------------
# Pure-Stdlib Exact Mathematical Primitives
# ---------------------------------------------------------------------------

def units_all(m: int) -> List[int]:
    return [t for t in range(1, m) if math.gcd(t, m) == 1]


def units_half(m: int) -> List[int]:
    return [t for t in range(1, (m // 2) + 1) if math.gcd(t, m) == 1]


def prime_factors(n: int) -> List[int]:
    out: List[int] = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        out.append(x)
    return out


def is_hodge_tuple(m: int, tup: Sequence[int], uh: List[int] | None = None) -> bool:
    k = len(tup)
    if k == 0 or (k % 2) != 0:
        return False
    if any(a <= 0 or a >= m for a in tup):
        return False
    if sum(tup) % m != 0:
        return False
    target = (k // 2) * m
    if uh is None:
        uh = units_half(m)
    for t in uh:
        if sum((t * a) % m for a in tup) != target:
            return False
    return True


def canon_orbit(m: int, tup: Sequence[int], us: List[int]) -> Tuple[int, ...]:
    return min(tuple(sorted((t * a) % m for a in tup)) for t in us)


def orbit_stabilizer(m: int, tup: Sequence[int], us: List[int]) -> List[int]:
    base = tuple(sorted(a % m for a in tup))
    return [t for t in us if tuple(sorted((t * a) % m for a in base)) == base]


def is_decomposable(m: int, tup: Sequence[int]) -> bool:
    cnt = Counter(tup)
    for a, c in cnt.items():
        b = m - a
        if a == b:
            if c >= 2:
                return True
        elif cnt[b] > 0:
            return True
    return False


def has_star_split(m: int, tup: Sequence[int]) -> bool:
    for comb in itertools.combinations(range(6), 3):
        if 0 not in comb:
            continue
        if (tup[comb[0]] + tup[comb[1]] + tup[comb[2]]) % m == 0:
            return True
    return False


def has_quasi_decomp(m: int, tup: Sequence[int], uh: List[int]) -> bool:
    for comb in itertools.combinations(range(6), 3):
        if 0 not in comb:
            continue
        c = (-(tup[comb[0]] + tup[comb[1]] + tup[comb[2]])) % m
        if c == 0:
            continue
        q1 = tuple(sorted([tup[i] for i in comb] + [c]))
        q2 = tuple(sorted([tup[i] for i in range(6) if i not in comb] + [m - c]))
        if is_hodge_tuple(m, q1, uh) and is_hodge_tuple(m, q2, uh):
            return True
    return False


def is_aoki_5dist(m: int, tup: Sequence[int]) -> bool:
    if m % 5 != 0:
        return False
    s = m // 5
    base = tuple(sorted(tup))
    for a in range(1, s):
        neg5 = (-5 * a) % m
        if neg5 == 0:
            continue
        cand = tuple(sorted([(a + k * s) % m for k in range(5)] + [neg5]))
        if 0 not in cand and cand == base:
            return True
    return False


def enumerate_hodge_quads(m: int, uh: List[int]) -> List[Tuple[int, int, int, int]]:
    target = 2 * m
    f_units = [1]
    for u in uh:
        if u != 1 and len(f_units) < 4:
            f_units.append(u)
    t_len = len(f_units)
    res = [[(u * a) % m for a in range(m)] for u in f_units]
    pair_map: Dict[Tuple[int, ...], List[Tuple[int, int]]] = defaultdict(list)
    for a0 in range(1, m):
        for a1 in range(a0, m):
            if a0 + a1 > target:
                break
            sig = tuple(res[k][a0] + res[k][a1] for k in range(t_len))
            pair_map[sig].append((a0, a1))
    out: Set[Tuple[int, int, int, int]] = set()
    for a2 in range(1, m):
        for a3 in range(a2, m):
            need = tuple(target - res[k][a2] - res[k][a3] for k in range(t_len))
            matches = pair_map.get(need)
            if matches:
                for a0, a1 in matches:
                    if a1 <= a2:
                        q = (a0, a1, a2, a3)
                        if is_hodge_tuple(m, q, uh):
                            out.add(q)
    return sorted(out)


def enumerate_prim_indecomp_even(m: int) -> List[Tuple[int, ...]]:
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
        n_left = len(left_vals)
        for i1 in range(n_left):
            a1 = left_vals[i1]
            for i2 in range(i1, n_left):
                a2 = left_vals[i2]
                if a1 + a2 == m:
                    continue
                if g + a1 + 4 * a2 > target:
                    break
                sig = tuple(r_g[k] + res[k][a1] + res[k][a2] for k in range(t_len))
                pair_map[sig].append((a1, a2))
        if not pair_map:
            continue
        n_v = len(vals)
        max_r_sum = target - 3 * g
        max_v = vals[-1]
        pm_get = pair_map.get
        for i3 in range(n_v):
            a3 = vals[i3]
            if 3 * a3 > max_r_sum:
                break
            min_r_sum_a3 = target - g - 2 * a3
            if a3 + 2 * max_v < min_r_sum_a3:
                continue
            a3_r = [target - res[k][a3] for k in range(t_len)]
            for i4 in range(i3, n_v):
                a4 = vals[i4]
                if a3 + a4 == m:
                    continue
                s34 = a3 + a4
                if s34 + a4 > max_r_sum:
                    break
                if s34 + max_v < min_r_sum_a3:
                    continue
                s34_r = [a3_r[k] - res[k][a4] for k in range(t_len)]
                for i5 in range(i4, n_v):
                    a5 = vals[i5]
                    s345 = s34 + a5
                    if s345 > max_r_sum:
                        break
                    if s345 < min_r_sum_a3:
                        continue
                    if a3 + a5 == m or a4 + a5 == m:
                        continue
                    need = tuple(s34_r[k] - res[k][a5] for k in range(t_len))
                    matches = pm_get(need)
                    if matches:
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


def signed_vec(m: int, tup: Sequence[int]) -> List[int]:
    K = (m - 1) // 2
    v = [0] * K
    half = m // 2 if m % 2 == 0 else -1
    for a in tup:
        a = a % m
        if a == 0 or a == half:
            continue
        if a <= K:
            v[a - 1] += 1
        else:
            v[m - a - 1] -= 1
    return v


def prime_p_distributions(m: int, p: int) -> List[Tuple[int, ...]]:
    if m % p != 0:
        return []
    s = m // p
    out: List[Tuple[int, ...]] = []
    if p == 2:
        half = m // 2
        for a in range(1, m):
            neg2 = (-2 * a) % m
            if neg2 == 0 or a == half:
                continue
            tup = tuple(sorted([a, (a + half) % m, neg2, half]))
            if 0 not in tup:
                out.append(tup)
    else:
        for a in range(1, m):
            negp = (-p * a) % m
            if negp == 0:
                continue
            tup = tuple(sorted([(a + k * s) % m for k in range(p)] + [negp]))
            if 0 not in tup:
                out.append(tup)
    return sorted(set(out))


def poly_add_int(a: List[int], b: List[int]) -> List[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i, x in enumerate(a):
        out[i] += x
    for i, y in enumerate(b):
        out[i] += y
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_mul_int(a: List[int], b: List[int]) -> List[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def twisted_quotient_hodge(m: int, alpha: Sequence[int]) -> List[int]:
    cnt: Counter[int] = Counter()
    for k in range(1, m):
        b = [(k * a) % m for a in alpha]
        if 0 in b:
            continue
        cnt[sum(b) // m] += 1
    return [cnt[1], cnt[2], cnt[3], cnt[4], cnt[5]]


# ---------------------------------------------------------------------------
# Stage 0: Manifest, AST Zero-Assert, SHA256SUMS.txt, MANIFEST.json, Data Pin
# ---------------------------------------------------------------------------

def run_stage0_integrity(bundle_root: Path = BUNDLE_ROOT, check_self_ast: bool = True) -> dict[str, Any]:
    assert_count = 0
    if check_self_ast:
        self_path = Path(__file__).resolve()
        tree = ast.parse(self_path.read_text(encoding="utf-8"), filename=str(self_path))
        assert_count = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        require(assert_count == 0, f"Forbidden Python AST assert statements found: {assert_count}")

    files_map, dirs_set = snapshot_tree(bundle_root)
    actual_files = sorted(files_map.keys())
    actual_dirs = sorted(dirs_set)
    require(
        actual_files == EXPECTED_FILES,
        f"Bundle file manifest mismatch: extra={sorted(set(actual_files) - set(EXPECTED_FILES))}, "
        f"missing={sorted(set(EXPECTED_FILES) - set(actual_files))}",
    )
    require(
        actual_dirs == EXPECTED_DIRS,
        f"Bundle directory manifest mismatch: got={actual_dirs}, expected={EXPECTED_DIRS}",
    )

    sums_path = bundle_root / "SHA256SUMS.txt"
    require(sums_path.is_file(), "Missing SHA256SUMS.txt")
    listed: dict[str, str] = {}
    for line_no, raw_ln in enumerate(sums_path.read_text(encoding="utf-8").splitlines(), 1):
        s = raw_ln.strip()
        if not s:
            continue
        m = re.match(r"^([0-9a-f]{64})\s+(.+)$", s)
        require(m is not None, f"Malformed SHA256SUMS.txt line {line_no}: {s!r}")
        digest, rel = m.group(1), m.group(2).strip().replace("\\", "/")
        require(rel not in listed, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        listed[rel] = digest

    expected_sealed = sorted(rel for rel in EXPECTED_FILES if rel != "SHA256SUMS.txt")
    require(sorted(listed.keys()) == expected_sealed, "SHA256SUMS.txt coverage mismatch")
    for rel, want in listed.items():
        got = files_map[rel]
        require(got == want, f"SHA256SUMS mismatch on {rel}: expected {want}, got {got}")

    man_path = bundle_root / "MANIFEST.json"
    man = json.loads(man_path.read_text(encoding="utf-8"))
    require(man.get("bundle_id") == BUNDLE_ID, "MANIFEST.json bundle_id mismatch")
    require(man.get("title") == EXPECTED_TITLE, "MANIFEST.json title mismatch")
    man_entries = {e["path"]: e for e in man.get("files", [])}
    expected_man_files = sorted(rel for rel in EXPECTED_FILES if rel not in ("SHA256SUMS.txt", "MANIFEST.json"))
    require(sorted(man_entries.keys()) == expected_man_files, "MANIFEST.json file list mismatch")
    for rel, entry in man_entries.items():
        raw = (bundle_root / rel).read_bytes()
        require(entry["bytes"] == len(raw), f"MANIFEST.json byte size mismatch on {rel}")
        require(entry["sha256"] == sha256_bytes(raw), f"MANIFEST.json sha256 mismatch on {rel}")

    for rel, want in EXPECTED_DATA_SHA256.items():
        got = files_map.get(rel)
        require(got == want, f"Pinned data SHA-256 mismatch on {rel}: expected {want}, got {got}")

    master = json.loads((bundle_root / "data" / "hodge_ds_certificates.json").read_text(encoding="utf-8"))
    require(
        master.get("predictions_sha256") == EXPECTED_PREDICTIONS_SHA256,
        f"Master JSON predictions_sha256 mismatch: {master.get('predictions_sha256')!r}",
    )

    return {
        "ast_asserts": assert_count,
        "files_count": len(actual_files),
        "dirs_count": len(actual_dirs),
        "sha256sums_ok": len(listed),
        "manifest_ok": len(man_entries),
        "data_pins_ok": len(EXPECTED_DATA_SHA256),
        "pre_snapshot": (files_map, dirs_set),
    }


# ---------------------------------------------------------------------------
# Stage 1: Live From-Scratch Phase 0 Orbit Enumeration & Two-Pair BFS
# ---------------------------------------------------------------------------

def run_stage1_phase0_replay(master: dict[str, Any]) -> dict[str, Any]:
    expected_counts = {70: (33, 1), 110: (41, 2), 114: (87, 3), 140: (92, 0)}
    p0 = master["phase0_orbit_anatomy"]
    total_prim = 0
    for m, (exp_prim, exp_walls) in expected_counts.items():
        prim = enumerate_prim_indecomp_even(m)
        require(len(prim) == exp_prim, f"m={m}: prim_indecomp count {len(prim)} != {exp_prim}")
        total_prim += len(prim)
        us = units_all(m)
        uh = units_half(m)
        quads = enumerate_hodge_quads(m, uh)
        qmap: Dict[Tuple[int, int], List[Tuple[int, int]]] = defaultdict(list)
        for q in quads:
            seen_p: Set[Tuple[int, int]] = set()
            for i in range(4):
                for j in range(i + 1, 4):
                    p = (q[i], q[j]) if q[i] <= q[j] else (q[j], q[i])
                    if p not in seen_p:
                        seen_p.add(p)
                        rem = [q[k] for k in range(4) if k not in (i, j)]
                        qmap[p].append((rem[0], rem[1]))
        surv = [o for o in prim if not has_star_split(m, o) and not has_quasi_decomp(m, o, uh) and not is_aoki_5dist(m, o)]
        adj: Dict[Tuple[int, ...], Set[Tuple[int, ...]]] = defaultdict(set)
        closed: Set[Tuple[int, ...]] = set()
        vis = set(surv)
        dq = deque(surv)
        while dq:
            cur = dq.popleft()
            if cur in closed:
                continue
            found = False
            for i in range(6):
                for j in range(i + 1, 6):
                    p = (cur[i], cur[j]) if cur[i] <= cur[j] else (cur[j], cur[i])
                    rem4 = [cur[k] for k in range(6) if k not in (i, j)]
                    for r0, r1 in qmap.get(p, []):
                        nxt_raw = tuple(sorted(rem4 + [m - r0, m - r1]))
                        if nxt_raw == cur:
                            continue
                        if is_decomposable(m, nxt_raw) or has_star_split(m, nxt_raw) or has_quasi_decomp(m, nxt_raw, uh) or is_aoki_5dist(m, nxt_raw):
                            closed.add(cur)
                            found = True
                            break
                        nxt = canon_orbit(m, nxt_raw, us)
                        if nxt != cur:
                            adj[cur].add(nxt)
                            adj[nxt].add(cur)
                            if nxt not in vis:
                                vis.add(nxt)
                                dq.append(nxt)
                    if found:
                        break
                if found:
                    break
        pq = deque(closed)
        while pq:
            u = pq.popleft()
            for v in adj[u]:
                if v not in closed:
                    closed.add(v)
                    pq.append(v)
        rem_walls = sorted(o for o in surv if o not in closed)
        require(len(rem_walls) == exp_walls, f"m={m}: surviving primitive walls {len(rem_walls)} != {exp_walls}")

        anats = p0[str(m)]["stubborn_anatomy"]
        for oa in anats:
            orb = tuple(oa["orbit"])
            require(is_hodge_tuple(m, orb, uh), f"Stubborn orbit {orb} failed Hodge check at m={m}")
            stab = orbit_stabilizer(m, orb, us)
            require(stab == oa["stabilizer"], f"Stabilizer mismatch on {orb} at m={m}: {stab} != {oa['stabilizer']}")
            require(len(us) // len(stab) == oa["galois_orbit_size_dim_Q"], f"dim_Q mismatch on {orb}")

    # Exhaustive check at m = 35: unique primitive orbit [1, 8, 15, 22, 29, 30] is an Aoki 5-dist
    us35, uh35 = units_all(35), units_half(35)
    orbs35: Set[Tuple[int, ...]] = set()
    for a0 in range(1, 35):
        if 6 * a0 > 105:
            break
        for a1 in range(a0, 35):
            if a0 + a1 == 35 or a0 + 5 * a1 > 105:
                continue
            for a2 in range(a1, 35):
                if a0 + a2 == 35 or a1 + a2 == 35 or a0 + a1 + 4 * a2 > 105:
                    continue
                for a3 in range(a2, 35):
                    if a0 + a3 == 35 or a1 + a3 == 35 or a2 + a3 == 35 or a0 + a1 + a2 + 3 * a3 > 105:
                        continue
                    for a4 in range(a3, 35):
                        a5 = 105 - (a0 + a1 + a2 + a3 + a4)
                        if a5 < a4 or a5 >= 35:
                            continue
                        t = (a0, a1, a2, a3, a4, a5)
                        if not is_decomposable(35, t) and math.gcd(35, math.gcd(a0, math.gcd(a1, math.gcd(a2, math.gcd(a3, math.gcd(a4, a5)))))) == 1:
                            if is_hodge_tuple(35, t, uh35):
                                orbs35.add(canon_orbit(35, t, us35))
    require(orbs35 == {(1, 8, 15, 22, 29, 30)}, f"m=35 unexpected prim orbits: {orbs35}")
    require(is_aoki_5dist(35, (1, 8, 15, 22, 29, 30)), "m=35 unique prim orbit not 5-dist")

    return {"prim_total": total_prim, "m35_prim": 1}


# ---------------------------------------------------------------------------
# Stage 2: Mechanism M1 Live Replay (Y_{W_70}, Delsarte, h^{4,0}=1, 72/74)
# ---------------------------------------------------------------------------

def run_stage2_m1_replay(master: dict[str, Any]) -> dict[str, Any]:
    u70 = master["mechanism_m1_twisted_cubic_uniruled_W70"]
    alpha = tuple(u70["alpha"])
    m = int(u70["m"])
    require(m == 70 and alpha == (1, 20, 24, 42, 61, 62), "Unexpected W_70 anchor")
    ds = [math.gcd(m, a) for a in alpha]
    es = [m // d for d in ds]
    require(ds == u70["reflection_orders_d"] and es == u70["ramification_orders_e"], "d/e mismatch on W_70")
    require(twisted_quotient_hodge(70, alpha) == [0, 4, 40, 4, 0], "Y_{W_70} Hodge diamond mismatch")

    # Stratum A: Hirzebruch-Jung 1/35(1, 3)
    sA = u70["stratum_A_Pi25"]
    gA = sA["ray_gA"]
    require(sum(gA[i] * alpha[i] for i in range(6)) % 70 == 0, "gA . alpha != 0 mod 70")
    vA, w0 = sA["cone_vA"], sA["cone_w0"]
    detA = vA[0] * w0[1] - vA[1] * w0[0]
    require(detA == 35, f"Stratum A live det {detA} != 35")
    require(int(sA["det_scaled"]) == detA, f"Stratum A det_scaled mismatch: json={sA['det_scaled']} != live={detA}")
    X1A, X2A = sA["dual_X1_y_exp"], sA["dual_X2_y_exp"]
    require(X1A[0] * vA[0] + X1A[1] * vA[1] == 35 and X1A[0] * w0[0] + X1A[1] * w0[1] == 0, "Stratum A dual X1 failed")
    require(X2A[0] * vA[0] + X2A[1] * vA[1] == 0 and X2A[0] * w0[0] + X2A[1] * w0[1] == 35, "Stratum A dual X2 failed")
    ageA_num = sum(ds[i] * gA[i] for i in range(6))
    require(ageA_num == 8, f"ageA_num {ageA_num} != 8")

    # Stratum B: Smooth 3D cone in L_024
    sB = u70["stratum_B_l024"]
    gB = sB["ray_gB"]
    require(sum(gB[i] * alpha[i] for i in range(6)) % 70 == 0, "gB . alpha != 0 mod 70")
    vB, w2, w3 = sB["cone_vB"], sB["cone_w2"], sB["cone_w3"]
    for vec in (vB, w2, w3):
        require(vec[1] % 2 == 0 and (vec[0] + 12 * vec[1] + 61 * vec[2]) % 70 == 0, f"Vec {vec} not in L_024")
    detB = (
        vB[0] * (w2[1] * w3[2] - w2[2] * w3[1])
        - vB[1] * (w2[0] * w3[2] - w2[2] * w3[0])
        + vB[2] * (w2[0] * w3[1] - w2[1] * w3[0])
    )
    require(detB == 140, f"Stratum B live det {detB} != 140")
    require(int(sB["det_scaled"]) == detB, f"Stratum B det_scaled mismatch: json={sB['det_scaled']} != live={detB}")
    dualsB = [sB["dual_X1_y_exp"], sB["dual_X2_y_exp"], sB["dual_X3_y_exp"]]
    coneB = [vB, w2, w3]
    for i in range(3):
        for j in range(3):
            dot = sum(dualsB[i][k] * coneB[j][k] for k in range(3))
            require(dot == (70 if i == j else 0), f"Stratum B dual M*M^T failed at ({i},{j}): {dot}")
    ageB_num = sum(ds[i] * gB[i] for i in range(6))
    require(ageB_num == 8, f"ageB_num {ageB_num} != 8")

    # Canonical intersection per component C_pm
    deg_C = int(u70["twisted_cubic_degree"])
    cleared_70 = deg_C * (70 - sum(ds)) + (ageA_num - 70) + (ageB_num - 70)
    require(cleared_70 == -4, f"Cleared canonical intersection {cleared_70} != -4")
    n_comp = math.gcd(70, math.gcd(20, math.gcd(24, 42)))
    require(n_comp == 2 and cleared_70 // n_comp == -2 and u70["canonical_intersection_per_component"] == -2, "Canonical intersection per component mismatch")

    # Concrete twisted cubic sum=0 and 5 exact Z[t] Bezout identities
    cc = u70["concrete_curve"]
    u0p = [cc["u0"][0], 0, 0, 0]
    u1p = cc["u1"]
    u2p = [0, cc["u2_factor"][0], cc["u2_factor"][1], 0]
    u3p = cc["u3"]
    u4p = [cc["u4"][0], 0, 0, 0]
    u5p = [0, 0, 0, cc["u5_coeff"]]
    sum_p = [u0p[i] + u1p[i] + u2p[i] + u3p[i] + u4p[i] + u5p[i] for i in range(4)]
    require(sum_p == [0, 0, 0, 0], f"Concrete twisted cubic sum != 0: {sum_p}")
    bezout_count = 0
    for bname, bc in cc["bezout_coprimality"].items():
        R = int(bc["R"])
        require(R > 0, f"Bezout {bname} non-positive R={R}")
        lhs = poly_add_int(poly_mul_int(bc["P"], bc["a"]), poly_mul_int(bc["Q"], bc["b"]))
        require(lhs == [R], f"Bezout identity {bname} failed: {lhs} != {[R]}")
        bezout_count += 1
    require(bezout_count == 5, f"Expected 5 Bezout checks, got {bezout_count}")

    # Bonus m = 210 direct two-pair link to 3*W_70_1
    part = master["even_4_150_partition_updated"]
    b210 = part["bonus_closed_higher_gap"]
    orb210 = tuple(b210["orbit"])
    t_link = int(b210["link_unit"])
    q_link = tuple(b210["link_quad"])
    require(is_hodge_tuple(210, orb210) and is_hodge_tuple(210, q_link), "m=210 link tuples not Hodge")
    scaled = tuple(sorted((t_link * x) % 210 for x in orb210))
    require(sorted([3 * x for x in alpha] + [94, 164]) == sorted(list(scaled) + [72, 186]), "m=210 two-pair multiset identity failed")
    require(twisted_quotient_hodge(210, orb210) == [0, 26, 92, 26, 0], "Y_{W_70, 210} Hodge mismatch")

    # W_110 and W_114 h^{4,0} = 1 birational obstructions + W_110_2 Riemann-Hurwitz ample K_Y = psi^* O(5/11)
    m1_obs = master["mechanism_m1_delsarte_and_h40_obstructions"]
    for lab, hw in m1_obs["h40_witnesses"].items():
        mm = int(hw["m"])
        aa = tuple(hw["alpha"])
        kk = int(hw["k"])
        form = [(kk * x) % mm for x in aa]
        require(form == hw["form"] and 0 not in form and sum(form) == mm, f"h40 witness failed on {lab}")
        hd = twisted_quotient_hodge(mm, aa)
        require(hd[0] == 1, f"Expected h40=1 on {lab}, got {hd}")
        require(hd == m1_obs["twisted_quotients_hodge"][lab]["hodge_diamond_eff"], f"Hodge diamond mismatch on {lab}")

    w2_can = m1_obs["W_110_2_canonical_class_and_h40"]
    require(int(w2_can["m"]) == 110 and tuple(w2_can["alpha"]) == (1, 31, 55, 71, 81, 91), "W_110_2 anchor mismatch")
    ds110b = [math.gcd(110, a) for a in w2_can["alpha"]]
    es110b = [110 // d for d in ds110b]
    require(ds110b == w2_can["reflection_orders_d"] and es110b == w2_can["ramification_orders_e"], "W_110_2 d/e mismatch")
    rh_num = (-5) * 110 + sum(110 - ds110b[i] for i in range(6))
    require(rh_num == 50 and rh_num * 11 == 5 * 110 and w2_can["K_Y_O_P4_degree"] == "5/11", "W_110_2 Riemann-Hurwitz 5/11 mismatch")
    require(w2_can["K_Y_ample"] is True and int(w2_can["h40"]) == 1 and w2_can["hodge_diamond_eff"] == [1, 6, 41, 6, 1], "W_110_2 canonical/h40 mismatch")

    # Exhaustive linear-column check & ledger consistency across all 7 orbits + cubic lifts
    de = m1_obs["delsarte_exhaustive"]
    for lab, m_val, orb_val in (
        ("W_70_1", 70, (1, 20, 24, 42, 61, 62)),
        ("W_110_1", 110, (1, 24, 62, 71, 81, 91)),
        ("W_110_2", 110, (1, 31, 55, 71, 81, 91)),
        ("W_114_1", 114, (1, 7, 78, 79, 86, 91)),
        ("W_114_2", 114, (1, 13, 43, 72, 103, 110)),
        ("W_114_3", 114, (1, 13, 43, 80, 102, 103)),
        ("W_140_imprim_2x70", 140, (2, 40, 48, 84, 122, 124)),
    ):
        for mask in range(1, 63):
            s = sum(orb_val[i] for i in range(6) if (mask >> i) & 1)
            require(s % m_val != 0, f"Unexpected linear Delsarte column mask={mask} on {lab}")
        rec_de = de[lab]
        for deg_key in ("deg2_exhaustive", "deg3_exhaustive", "deg4_exhaustive"):
            dblock = rec_de[deg_key]
            require(int(dblock["nonsingular_matrices_found"]) == 0, f"Nonsingular Delsarte hit on {lab} {deg_key}")
            require(int(dblock["dominated_matrices_found"]) == 0, f"Dominated Delsarte hit on {lab} {deg_key}")

    for c_key, c_rec in m1_obs["cubic_lifts"].items():
        d3 = c_rec["deg3_exhaustive"]
        require(int(d3["nonsingular_matrices_found"]) == 0 and int(d3["dominated_matrices_found"]) == 0, f"Cubic lift hit on {c_key}")
    require(m1_obs["d50_extension_m70"]["extends_to_smooth_delsarte"] is False, "d=50 extension mismatch")

    # Updated [4, 150] 72/74 summary bookkeeping (not standalone geometric proof)
    evens = list(range(4, 151, 2))
    require(part["total_even_levels"] == 74 and len(evens) == 74, "Expected 74 even levels")
    require(part["closed_count"] == 72 and part["open_count"] == 2, "Expected 72 closed / 2 open summary bookkeeping")
    require(part["open_levels"] == [110, 114], "Expected open_levels = [110, 114]")
    require(sorted(part["closed_levels"] + part["open_levels"]) == evens, "Even [4, 150] partition incomplete")
    require(70 in part["closed_levels"] and 140 in part["closed_levels"], "70 and 140 must be in closed_levels")

    return {"bezout_ok": bezout_count, "K_C_pm": -2, "closed_levels": 72}


# ---------------------------------------------------------------------------
# Stage 3: Live Mechanisms M2, M3, M4 Replay
# ---------------------------------------------------------------------------

def run_stage3_m2_m3_m4_replay(master: dict[str, Any]) -> dict[str, Any]:
    m2 = master["mechanism_m2_aoki_and_mod2"]
    mod2_supps = m2["mod2_supports"]
    decomps = m2["exact_2v_decompositions"]
    fmods = m2["formal_modules"]

    by_m_orbs = {
        70: [(1, 20, 24, 42, 61, 62)],
        110: [(1, 24, 62, 71, 81, 91), (1, 31, 55, 71, 81, 91)],
        114: [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)],
        140: [(2, 40, 48, 84, 122, 124)],
    }
    total_quads_checked = 0
    for m, orbs in by_m_orbs.items():
        uh = units_half(m)
        supp = mod2_supps[str(m)]
        quads = enumerate_hodge_quads(m, uh)
        total_quads_checked += len(quads)
        for q in quads:
            v = signed_vec(m, q)
            require(sum(v[idx - 1] for idx in supp) % 2 == 0, f"m={m}: quad {q} broke mod-2 support {supp}")
        for p in prime_factors(m):
            for d in prime_p_distributions(m, p):
                v = signed_vec(m, d)
                require(sum(v[idx - 1] for idx in supp) % 2 == 0, f"m={m}: p={p} dist {d} broke mod-2 support {supp}")
        for orb in orbs:
            vo = signed_vec(m, orb)
            require(sum(vo[idx - 1] for idx in supp) % 2 == 1, f"m={m}: stubborn orbit {orb} even under {supp}")
        fm = fmods[str(m)]
        require(int(fm["index_len4_plus_all_pdist_in_H"]) == 2 and int(fm["index_with_composite_dists_in_H"]) == 2, f"m={m}: Z_idx != 2")
        require(fm["composite_dists_add_anything_over_Z"] is False, f"m={m}: composite_dists_add_anything_over_Z != False")
        for pso in fm["per_stubborn_orbit"]:
            require(int(pso["N_in_len4_plus_all_pdist"]) == 2 and int(pso["N_in_len4_plus_all_pdist_and_comp"]) == 2, f"m={m}: N != 2")

    hl = m2["higher_lifts"]
    require(len(hl) == 4 and all(item["closes"] is False and item["exhausted_component"] is True for item in hl), "Higher lifts unexpected closure")

    for lab, m, orb in (
        ("W_70_1", 70, (1, 20, 24, 42, 61, 62)),
        ("W_110_1", 110, (1, 24, 62, 71, 81, 91)),
        ("W_114_1", 114, (1, 7, 78, 79, 86, 91)),
        ("W_140_imprim_2x70", 140, (2, 40, 48, 84, 122, 124)),
    ):
        terms = decomps[lab]["decomp_terms"]
        uh = units_half(m)
        K = (m - 1) // 2
        acc = [0] * K
        for t in terms:
            c = int(t["coeff"])
            tup = tuple(t["tuple"])
            require(is_hodge_tuple(m, tup, uh), f"Invalid Hodge generator {tup} in 2*v decomp of {lab}")
            vt = signed_vec(m, tup)
            for j in range(K):
                acc[j] += c * vt[j]
        target = [2 * x for x in signed_vec(m, orb)]
        require(acc == target, f"2*v integer decomposition mismatch on {lab}")

    # Replay M3: all 70 surface splits + all 105 threefold splits on 7 stubborn orbits + 20 splits on m=210, 220 + M4!
    surface_splits_replayed = 0
    threefold_splits_replayed = 0
    for lab, m, orb, exp_min_pg in (
        ("W_70_1", 70, (1, 20, 24, 42, 61, 62), 1),
        ("W_110_1", 110, (1, 24, 62, 71, 81, 91), 2),
        ("W_110_2", 110, (1, 31, 55, 71, 81, 91), 2),
        ("W_114_1", 114, (1, 7, 78, 79, 86, 91), 2),
        ("W_114_2", 114, (1, 13, 43, 72, 103, 110), 2),
        ("W_114_3", 114, (1, 13, 43, 80, 102, 103), 2),
        ("W_140_imprim_2x70", 140, (2, 40, 48, 84, 122, 124), 1),
    ):
        us = units_all(m)
        require(not is_decomposable(m, orb) and not has_star_split(m, orb) and not is_aoki_5dist(m, orb), f"M4 failed on {lab}")
        min_pg = 10**9
        for comb in itertools.combinations(range(6), 3):
            if 0 not in comb:
                continue
            surface_splits_replayed += 1
            c = (-(orb[comb[0]] + orb[comb[1]] + orb[comb[2]])) % m
            require(c != 0, f"Unexpected *-split on {lab}")
            q1 = tuple([orb[i] for i in comb] + [c])
            orb1 = {tuple((t * a) % m for a in q1) for t in us}
            pg = sum(1 for q in orb1 if sum(q) == m)
            min_pg = min(min_pg, pg)
            if pg == 1:
                require(len(orb1) == 24 and len(orb1) > 23, f"Unexpected low-rank K3 split on {lab}: dim={len(orb1)}")
        require(min_pg == exp_min_pg, f"M3 min_pg mismatch on {lab}: {min_pg} != {exp_min_pg}")
        for i, j in itertools.combinations(range(6), 2):
            threefold_splits_replayed += 1
            c = (-(orb[i] + orb[j])) % m
            require(c != 0, f"Decomposable pair on {lab}")
            f5 = [orb[k] for k in range(6) if k not in (i, j)] + [m - c]
            for t in us:
                w = sum((t * x) % m for x in f5)
                require(w in (2 * m, 3 * m), f"Non-level-1 threefold split on {lab}")

    k3_cases = master["mechanism_m3_motive_k3_weil"]["k3_hyperkahler_rank_barrier"]["cases"]
    require(len(k3_cases) == 9, f"Expected 9 K3 rank-barrier cases, got {len(k3_cases)}")
    for kc in k3_cases:
        require(kc["embeds_in_any_projective_K3_or_HK_dim_le_23"] is False, f"Unexpected K3/HK embedding in {kc['label']}")

    m4 = master["mechanism_m4_explicit_cycles"]
    for lab, m4rec in m4.items():
        require(
            m4rec["linear_P2_hit"] is False
            and m4rec["monomial_scroll_toric_hit"] is False
            and m4rec["untwisted_curve_product_hit"] is False
            and m4rec["aoki_5plus1_sym_ci_hit"] is False,
            f"Unexpected M4 explicit cycle hit on {lab}",
        )

    return {
        "quads_checked": total_quads_checked,
        "surface_splits": surface_splits_replayed,
        "threefold_splits": threefold_splits_replayed,
    }


# ---------------------------------------------------------------------------
# Stage 4: Lean-to-JSON Parity, Citation, Title, Root Anchor & Prose Hygiene
# ---------------------------------------------------------------------------

def run_stage4_lean_json_and_prose_parity(master: dict[str, Any]) -> dict[str, Any]:
    lean_text = (LEAN_DIR / "HodgeDSCovered.lean").read_text(encoding="utf-8")

    def extract_def(name: str) -> str:
        m = re.search(rf"def {re.escape(name)}\s*:[^\n]*:=\s*(.+)", lean_text)
        require(m is not None, f"Missing Lean def {name}")
        return m.group(1).strip()

    require(extract_def("orbW70") == "[1, 20, 24, 42, 61, 62]", "orbW70 parity mismatch")
    require(extract_def("orbW110a") == "[1, 24, 62, 71, 81, 91]", "orbW110a parity mismatch")
    require(extract_def("orbW110b") == "[1, 31, 55, 71, 81, 91]", "orbW110b parity mismatch")
    require(extract_def("orbW114a") == "[1, 7, 78, 79, 86, 91]", "orbW114a parity mismatch")
    require(extract_def("orbW114b") == "[1, 13, 43, 72, 103, 110]", "orbW114b parity mismatch")
    require(extract_def("orbW114c") == "[1, 13, 43, 80, 102, 103]", "orbW114c parity mismatch")
    require(extract_def("orbW140Imprim") == "[2, 40, 48, 84, 122, 124]", "orbW140Imprim parity mismatch")
    require(extract_def("orbW70m210") == "[2, 9, 129, 142, 168, 180]", "orbW70m210 parity mismatch")

    m2 = master["mechanism_m2_aoki_and_mod2"]
    for m_str, nm in (("70", "mod2Supp70"), ("110", "mod2Supp110"), ("114", "mod2Supp114"), ("140", "mod2Supp140")):
        expected_str = "[" + ", ".join(str(x) for x in m2["mod2_supports"][m_str]) + "]"
        require(extract_def(nm) == expected_str, f"{nm} parity mismatch")
    for m_str, nm in (("70", "basisQuads70"), ("110", "basisQuads110"), ("114", "basisQuads114"), ("140", "basisQuads140")):
        expected_str = "[" + ", ".join("[" + ", ".join(str(x) for x in q) + "]" for q in m2["basis_quads"][m_str]) + "]"
        require(extract_def(nm) == expected_str, f"{nm} parity mismatch")

    decomps = m2["exact_2v_decompositions"]
    for jkey, nm in (("W_70_1", "decomp2W70"), ("W_110_1", "decomp2W110a"), ("W_114_1", "decomp2W114a"), ("W_140_imprim_2x70", "decomp2W140")):
        expected_str = "[" + ", ".join(
            f"(({t['coeff']} : Int), [" + ", ".join(str(x) for x in t["tuple"]) + "])"
            for t in decomps[jkey]["decomp_terms"]
        ) + "]"
        require(extract_def(nm) == expected_str, f"{nm} verbatim parity mismatch")

    pins_json = json.loads((LEAN_DIR / "b3_expr_pins.json").read_text(encoding="utf-8"))
    require(pins_json.get("summary_line") == EXPECTED_KERNEL_SUMMARY, "b3_expr_pins.json summary_line mismatch")
    require(pins_json.get("decl_type_sha256") == PINNED_LEAN_TARGET_TYPE_SHA256, "b3_expr_pins.json decl_type_sha256 mismatch")
    require(pins_json.get("local_decl_sha256") == PINNED_LEAN_HELPER_SHA256, "b3_expr_pins.json local_decl_sha256 mismatch")
    require(pins_json.get("axioms") == EXPECTED_TARGET_AXIOMS, "b3_expr_pins.json axioms mismatch")

    tc = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(tc == f"leanprover/lean4:v{EXPECTED_LEAN_VERSION}", f"Unexpected lean-toolchain: {tc!r}")

    # Title, root anchor, citation 1-to-1 parity, and hygiene across all packaged docs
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

    sec8_idx = ms.index("## 8. References")
    body_cites = sorted(set(int(x) for x in re.findall(r"\[(\d+)\]", ms[:sec8_idx])))
    ref_ids = [int(m.group(1)) for m in re.finditer(r"^- \[(\d+)\]\s+", ms[sec8_idx:], re.M)]
    require(ref_ids == list(range(1, 34)) and body_cites == ref_ids, f"1-to-1 [1]-[33] citation mismatch: body={body_cites}, refs={ref_ids}")

    for tok in ("72 / 74", "K_{\\widetilde{Y_{W_{70}}}}", "10.5281/zenodo.24641541", "10.5281/zenodo.24626067", "trustLevel = 0"):
        require(tok in ms, f"Required token {tok!r} missing from MANUSCRIPT.md")
    for tok in ("72 / 74", "10.5281/zenodo.24641541", "10.5281/zenodo.24626067", "trustLevel = 0"):
        require(tok in rd, f"Required token {tok!r} missing from README.md")

    email_rx = re.compile(r"\b([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,})\b")
    local_rx = re.compile(r"(?<![A-Za-z0-9_])[CDEFSTcdefst]:(?:\\(?![nrt\"'\\])|/(?!/))|(?:/" + r"Users/|/" + r"home/|research-" + r"outputs\\)")
    restricted_rx = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.I)
    md_files = ["MANUSCRIPT.md", "README.md", "EXPLAINER_EVERYONE.md", "EXPLAINER_KIDS.md", "PROVENANCE.md"]
    for rel in md_files:
        txt = (BUNDLE_ROOT / rel).read_text(encoding="utf-8")
        in_fence = False
        for idx_ln, ln in enumerate(txt.splitlines(), 1):
            if ln.strip().startswith("```"):
                in_fence = not in_fence
                continue
            for em in email_rx.finditer(ln):
                addr = em.group(1).lower()
                require(addr == "hello@gocheckyourself.org", f"Hygiene non-public email {addr!r} in {rel}:{idx_ln}")
            require(local_rx.search(ln) is None, f"Hygiene local path hit in {rel}:{idx_ln}")
            if not in_fence and not re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", ln):
                m_res = restricted_rx.search(ln)
                if m_res is not None:
                    raise VerificationError(f"Hygiene restricted word {m_res.group(1)!r} in {rel}:{idx_ln}")

    return {"citations_checked": len(ref_ids), "md_files_audited": len(md_files)}


# ---------------------------------------------------------------------------
# Stage 5: 14 Isolated Planted Python Negative Controls
# ---------------------------------------------------------------------------

def run_planted_python_control_child(case_id: int, tmp_dir: Path) -> None:
    """Execute one isolated mutated verification case inside tmp_dir (MUST raise VerificationError)."""
    master = json.loads(MASTER_CERT_PATH.read_text(encoding="utf-8"))

    if case_id == 1:
        copy_root = tmp_dir / "bundle"
        shutil.copytree(BUNDLE_ROOT, copy_root)
        rd = copy_root / "README.md"
        rd.write_bytes(rd.read_bytes() + b"\nTAMPER\n")
        run_stage0_integrity(copy_root, check_self_ast=False)
    elif case_id == 2:
        copy_root = tmp_dir / "bundle"
        shutil.copytree(BUNDLE_ROOT, copy_root)
        mj = copy_root / "data" / "hodge_ds_certificates.json"
        mj.write_bytes(mj.read_bytes() + b" ")
        run_stage0_integrity(copy_root, check_self_ast=False)
    elif case_id == 3:
        m3 = copy.deepcopy(master)
        m3["phase0_orbit_anatomy"]["70"]["stubborn_anatomy"][0]["orbit"] = [1, 20, 24, 42, 60, 63]
        run_stage1_phase0_replay(m3)
    elif case_id == 4:
        m4 = copy.deepcopy(master)
        m4["phase0_orbit_anatomy"]["110"]["stubborn_anatomy"][1]["stabilizer"] = [1]
        run_stage1_phase0_replay(m4)
    elif case_id == 5:
        m5 = copy.deepcopy(master)
        m5["mechanism_m1_twisted_cubic_uniruled_W70"]["stratum_B_l024"]["det_scaled"] = 70
        run_stage2_m1_replay(m5)
    elif case_id == 6:
        m6 = copy.deepcopy(master)
        m6["mechanism_m1_twisted_cubic_uniruled_W70"]["canonical_intersection_per_component"] = 2
        run_stage2_m1_replay(m6)
    elif case_id == 7:
        m7 = copy.deepcopy(master)
        m7["mechanism_m1_twisted_cubic_uniruled_W70"]["concrete_curve"]["bezout_coprimality"]["u1_u3"]["R"] = 9999
        run_stage2_m1_replay(m7)
    elif case_id == 8:
        m8 = copy.deepcopy(master)
        m8["mechanism_m1_delsarte_and_h40_obstructions"]["h40_witnesses"]["W_110_2"]["k"] = 1
        run_stage2_m1_replay(m8)
    elif case_id == 9:
        m9 = copy.deepcopy(master)
        m9["mechanism_m1_delsarte_and_h40_obstructions"]["twisted_quotients_hodge"]["W_114_1"]["hodge_diamond_eff"] = [0, 18, 70, 18, 0]
        run_stage2_m1_replay(m9)
    elif case_id == 10:
        m10 = copy.deepcopy(master)
        m10["mechanism_m2_aoki_and_mod2"]["mod2_supports"]["70"] = [14]
        run_stage3_m2_m3_m4_replay(m10)
    elif case_id == 11:
        m11 = copy.deepcopy(master)
        m11["mechanism_m2_aoki_and_mod2"]["exact_2v_decompositions"]["W_110_1"]["decomp_terms"][0]["coeff"] += 1
        run_stage3_m2_m3_m4_replay(m11)
    elif case_id == 12:
        m12 = copy.deepcopy(master)
        m12["mechanism_m2_aoki_and_mod2"]["mod2_supports"]["114"] = [7, 13, 25]
        run_stage3_m2_m3_m4_replay(m12)
    elif case_id == 13:
        m13 = copy.deepcopy(master)
        m13["even_4_150_partition_updated"]["bonus_closed_higher_gap"]["link_unit"] = 49
        run_stage2_m1_replay(m13)
    elif case_id == 14:
        # Summary-table bookkeeping negative control (NOT a Lean geometric closure test)
        m14 = copy.deepcopy(master)
        m14["even_4_150_partition_updated"]["closed_count"] = 74
        run_stage2_m1_replay(m14)
    else:
        raise VerificationError(f"Unknown planted control {case_id}")


def run_stage5_planted_python_controls() -> dict[str, Any]:
    script = Path(__file__).resolve()
    rejected = 0
    for cid in range(1, 15):
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-I", str(script), "--internal-planted", str(cid)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(proc.returncode == 1, f"Planted Python negative control #{cid} did NOT exit 1 (got rc={proc.returncode})")
        rejected += 1
    return {"planted_python_rejected": rejected}


# ---------------------------------------------------------------------------
# Stage 6: Standalone Zero-Mathlib Lean 4.34.1 B3+/B4+ Verification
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


def run_stage6_lean_b3plus(explicit_lean: str | None) -> dict[str, Any]:
    lean_bin = locate_lean_binary(explicit_lean)
    main_lean = LEAN_DIR / "HodgeDSCovered.lean"
    replay_lean = LEAN_DIR / "CheckReplay.lean"
    planted_lean = LEAN_DIR / "HodgeDSCovered_planted_fail.lean"
    for p in (main_lean, replay_lean, planted_lean):
        require(p.is_file(), f"Missing Lean file: {p.name}")

    cleaned = strip_lean_comments(main_lean.read_text(encoding="utf-8"))
    for pat in FORBIDDEN_LEAN_TOKENS:
        m = re.search(pat, cleaned, re.M)
        require(m is None, f"Forbidden Lean escape token {pat!r} found in {main_lean.name}")

    with tempfile.TemporaryDirectory(prefix="gcy_p82_lean_") as td:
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
                str(tmp / "HodgeDSCovered.olean"),
                str(tmp / "HodgeDSCovered.lean"),
            ],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(cp.returncode == 0, f"Lean compile failed:\n{cp.stdout}\n{cp.stderr}")

        target_csv = ",".join(PINNED_LEAN_TARGET_TYPE_SHA256.keys())
        rp = subprocess.run(
            [str(lean_bin), "--run", str(tmp / "CheckReplay.lean"), "HodgeDSCovered", target_csv],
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

        # Planted Lean negative controls (12/12 genuine kernel `decide` refutations — inspect stderr/stdout!)
        pf = subprocess.run(
            [str(lean_bin), str(tmp / "HodgeDSCovered_planted_fail.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(pf.returncode != 0, "Planted Lean negative controls unexpectedly compiled with rc == 0")
        p_out = pf.stdout + "\n" + pf.stderr
        refutations = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(
            refutations == 12 and "error" in p_out.lower(),
            f"Expected 12 kernel `decide` refutations in planted_fail output, got {refutations}:\n{p_out}",
        )

    return {
        "lean_version": lean_ver,
        "constants": EXPECTED_LEAN_CONSTANTS,
        "targets_pinned": len(PINNED_LEAN_TARGET_TYPE_SHA256),
        "helpers_pinned": len(PINNED_LEAN_HELPER_SHA256),
        "planted_lean_refuted": 12,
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
        help="Skip Stage 6 standalone Lean 4.34.1 compilation and kernel replay.",
    )
    parser.add_argument(
        "--only-lean",
        action="store_true",
        help="Run Stage 0 integrity and Stage 6 Lean 4.34.1 B3+/B4+ verification only.",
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
            with tempfile.TemporaryDirectory(prefix="gcy_p82_nc_") as td:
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
            f"SHA256SUMS {s0['sha256sums_ok']}/15 | MANIFEST {s0['manifest_ok']}/14 | data pins {s0['data_pins_ok']}/1",
            flush=True,
        )

        if not args.only_lean:
            master = json.loads(MASTER_CERT_PATH.read_text(encoding="utf-8"))

            t1 = time.perf_counter()
            s1 = run_stage1_phase0_replay(master)
            dt1 = time.perf_counter() - t1
            print(
                f"Stage 1 PASS ({dt1:.3f}s) | Live Phase 0 replay | "
                f"{s1['prim_total']} prim orbits on {{70,110,114,140}} + {s1['m35_prim']} on m=35 | "
                f"two-pair BFS walls (1,2,3,0)",
                flush=True,
            )

            t2 = time.perf_counter()
            s2 = run_stage2_m1_replay(master)
            dt2 = time.perf_counter() - t2
            print(
                f"Stage 2 PASS ({dt2:.3f}s) | M1 Y_{{W_70}} uniruled (K.C_pm={s2['K_C_pm']}, "
                f"{s2['bezout_ok']}/5 Bezout, 2 cones) | m=210 link | W_110/W_114 h40=1 | {s2['closed_levels']}/74 closed",
                flush=True,
            )

            t3 = time.perf_counter()
            s3 = run_stage3_m2_m3_m4_replay(master)
            dt3 = time.perf_counter() - t3
            print(
                f"Stage 3 PASS ({dt3:.3f}s) | M2 {s3['quads_checked']:,} live quads + prime p-dists mod-2 + 4/4 2*v | "
                f"M3 {s3['surface_splits']} surface + {s3['threefold_splits']} threefold splits | M4 0/7 hits",
                flush=True,
            )

            t4 = time.perf_counter()
            s4 = run_stage4_lean_json_and_prose_parity(master)
            dt4 = time.perf_counter() - t4
            print(
                f"Stage 4 PASS ({dt4:.3f}s) | Verbatim Lean-JSON parity | "
                f"1-to-1 citations [1]-[{s4['citations_checked']}] | title, root anchor & hygiene OK ({s4['md_files_audited']}/5 docs)",
                flush=True,
            )

            t5 = time.perf_counter()
            s5 = run_stage5_planted_python_controls()
            dt5 = time.perf_counter() - t5
            print(
                f"Stage 5 PASS ({dt5:.3f}s) | Planted Python stdlib negative controls: "
                f"{s5['planted_python_rejected']}/14 rejected (rc=1)",
                flush=True,
            )

        if args.skip_lean:
            print("Stage 6 SKIP (--skip-lean mode)", flush=True)
        else:
            t6 = time.perf_counter()
            s6 = run_stage6_lean_b3plus(args.lean)
            dt6 = time.perf_counter() - t6
            print(
                f"Stage 6 PASS ({dt6:.3f}s) | {s6['lean_version']} | "
                f"constants={s6['constants']} | targets={s6['targets_pinned']}/22 | "
                f"helpers={s6['helpers_pinned']}/65 | trustLevel=0 | classicalChoice=0 | "
                f"planted Lean {s6['planted_lean_refuted']}/12 refuted",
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
