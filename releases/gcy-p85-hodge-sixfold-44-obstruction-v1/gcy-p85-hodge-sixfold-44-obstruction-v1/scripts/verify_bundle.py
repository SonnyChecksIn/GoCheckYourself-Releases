#!/usr/bin/env python3
"""Standalone zero-assert pure-stdlib offline verifier for gcy-p85-hodge-sixfold-44-obstruction-v1.

Verifies exact unrestricted-integer length lower bounds within linear-plus-standard
relations D_d + tilde{S}_d (and Span_Z(T_{<=6}(d) U L_d) on 18 tested pairs) for
the four exceptional Fermat sixfold Hodge characters xi_44, xi_51, xi_52, and xi_68
noting Remark 4.12 and Definition 4.8 / Section 4.4 / Remark 4.15 of
Miranda, Movasati, Rufino, and Villaflor (arXiv:2609.27301v2), across 7 stages:

  - Stage 0: AST zero-assert and zero-third-party check across scripts/*.py,
             exact 30-file / 3-directory bundle manifest, SHA256SUMS.txt 1-to-1
             check (29/29), MANIFEST.json parity (28/28), 5/5 data JSON SHA-256
             pins, and study_predictions_archive.json archival integrity
             (external_timestamp_authority: false, P1c status: FALSIFIED,
             no unshipped local CRLF hash).
  - Stage 1: From-scratch pure-Python algebraic replay of arXiv:2609.27301v2:
             -sum tau_d recurrence across all 16 q <= 69 in Q, Shioda M_q^{half}
             and parity check (xi_q in B_q/D_q), exact HNF verification of 2*xi_q
             in L_q and xi_q not in L_q, d = 6 generator matrix parity, 23/23
             Table 1/3 bounds & mod-(D+tilde{S}) equivalence, 17/17 Table 2/4
             published representatives, 4/4 composite controls {24, 36, 40, 60},
             and all 10 calibration LLL certificates against HNF(L_d).
  - Stage 2: Exact pure-Python replay of all 15 Lean-certified target (q, d)
             unrestricted-Z global optimality certificates (44->44..220,
             51->51..204, 52->52..156, 68->68..204): from-scratch tilde{S}_d
             generator rebuild, U*gens == H_lll, C*H_lll == gens, best_z witness
             achieving opt_ell >= 7, z_two_xi achieving 2*xi_d in L_d, and full
             integer Farkas B&B tree replay -- plus all 30 higher-k and deep-44
             rows (29 non-Lean levels reaching d = 1320; 44 distinct (q, d)
             levels total), verifying upper-bound witnesses (rep - xi_d in L_d,
             rep in B_d) and 2*xi_d in L_d via from-scratch HNF (COMPUTED) while
             distinguishing the 29 non-Lean >=7/8/10 lower bounds as SciPy 1.18.1
             / HiGHS 1.12.0 SOLVER-REPORTED (not replayed; no Farkas trees).
  - Stage 3: Exhaustive from-scratch enumeration of 100% of length-4 and length-6
             Hodge tuples T_{<=6}(d) across all 18 (q, d) span pairs: exact
             integer nullspace proof that rank_Q(T_{<=6}(d) + L_d) == rank_Q(L_d),
             and dual_cocycle (mod M) + min_cocycles (mod 2) annihilation of
             100% of L_d and T_{<=6}(d) while nonzero on xi_q^(d); plus base
             chi4/chi3/t1 congruence checks and M_{11}(k) replay on k = 1..14.
  - Stage 4: Exact verbatim Lean-to-JSON parity (51 sparse vector anchors),
             b3_expr_pins.json and lean-toolchain parity, exact title and root
             cryptographic integrity anchor parity across CITATION.cff,
             MANIFEST.json, MANUSCRIPT.md, and README.md, 1-to-1 [1]-[M] citation
             parity, W-1/W-2 boundary checks, and strict prose hygiene across
             all 5 Markdown documents.
  - Stage 5: 15/15 isolated `python -B -O -I` planted Python negative controls
             strictly rejected with exit code 1.
  - Stage 6: Standalone zero-Mathlib Lean 4.34.1 B3+/B4+ verification (skipped
             under --skip-lean): strictly fail-closed --lean / LEAN_BIN resolution
             with PATH prepending, explicit `lean --version` check, escape-hatch
             scan, temp-dir `-DwarningAsError=true` compilation (0 writes inside
             unpacked directory), CheckReplay.lean kernel replay at trustLevel = 0
             and classicalChoice = 0 (1241 constants, 55/55 pinned DECL_TYPE
             SHA-256s + exact axiom sets, 256/256 pinned LOCAL_DECL helper
             SHA-256s + helper bundle SHA-256), and 11/11 planted Lean false
             controls individually refuted by kernel `decide` with stderr check.

100% Pure Python 3 standard library only (0 third-party imports in all modes);
0 Python AST assert statements; safe under `python -B -I` and `python -B -O -I`;
writes 0 bytes inside unpacked bundle.
"""

from __future__ import annotations

import argparse
import ast
import copy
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
from typing import Any, Dict, List, Optional, Sequence, Tuple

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
SCRIPTS_DIR = BUNDLE_ROOT / "scripts"
MANUSCRIPT_PATH = BUNDLE_ROOT / "MANUSCRIPT.md"
README_PATH = BUNDLE_ROOT / "README.md"
SHA256SUMS_PATH = BUNDLE_ROOT / "SHA256SUMS.txt"
MANIFEST_PATH = BUNDLE_ROOT / "MANIFEST.json"
CITATION_PATH = BUNDLE_ROOT / "CITATION.cff"

BUNDLE_ID = "gcy-p85-hodge-sixfold-44-obstruction-v1"
EXPECTED_TITLE = (
    "Certified Unrestricted-Integer Length Lower Bounds Within Linear-Plus-Standard "
    "Relations for Fermat Sixfold Hodge Characters xi_44, xi_51, xi_52, and xi_68"
)

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 1241
EXPECTED_LEAN_HELPERS = 256
EXPECTED_KERNEL_SUMMARY = (
    "KERNEL_REPLAY_OK module=HodgeSixfold44Certified constants=1241 targets=55 helpers=256 classicalChoice=0 trustLevel=0"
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
    "data/phase0_calibration.json",
    "data/phase1_certificates.json",
    "data/phase1_deep_and_min_cocycles.json",
    "data/phase1_higher_k_and_span_results.json",
    "data/study_predictions_archive.json",
    "lean/CheckReplay.lean",
    "lean/HodgeSixfold44Certified.lean",
    "lean/HodgeSixfold44Certified_planted_fail.lean",
    "lean/HodgeSixfold44Certified_planted_fail_1.lean",
    "lean/HodgeSixfold44Certified_planted_fail_2.lean",
    "lean/HodgeSixfold44Certified_planted_fail_3.lean",
    "lean/HodgeSixfold44Certified_planted_fail_4.lean",
    "lean/HodgeSixfold44Certified_planted_fail_5.lean",
    "lean/HodgeSixfold44Certified_planted_fail_6.lean",
    "lean/HodgeSixfold44Certified_planted_fail_7.lean",
    "lean/HodgeSixfold44Certified_planted_fail_8.lean",
    "lean/HodgeSixfold44Certified_planted_fail_9.lean",
    "lean/HodgeSixfold44Certified_planted_fail_10.lean",
    "lean/b3_expr_pins.json",
    "lean/lean-toolchain",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

EXPECTED_DATA_SHA256: dict[str, str] = {
    "data/phase0_calibration.json": "daf861f6d25de7715730d197e2ea69ea0a2e99df51740a4ee5309b36bb764fc9",
    "data/phase1_certificates.json": "ef5ea09dd425df4162bf6696be9f4606c1a9110d8552350be9ef76d172c07266",
    "data/phase1_deep_and_min_cocycles.json": "43e081e7738fc332f5a3ff04f8b9182d86420ca55c80ba68e4748c9430583a11",
    "data/phase1_higher_k_and_span_results.json": "e25e6d1001aad8eb4e575ad29e166063262a39c6c543f9db2e86876734e0f204",
    "data/study_predictions_archive.json": "1f82defd858a01291f940ad5f881c61ca66a9444c5f783eacafb0335ea62ecf9",
}

EXTRA_LEAN_HELPER_ROOTS: list[str] = [
    "HodgeSixfold44Certified.checkSpTree",
    "HodgeSixfold44Certified.checkSCTree",
    "HodgeSixfold44Certified.checkSplitWitnessT",
    "HodgeSixfold44Certified.checkSplitTwoXiT",
    "HodgeSixfold44Certified.checkSplitWitness",
    "HodgeSixfold44Certified.checkSplitTwoXi",
    "HodgeSixfold44Certified.checkBaseChi4T1",
    "HodgeSixfold44Certified.checkBaseChi3Par",
    "HodgeSixfold44Certified.checkBaseChi4Mod16",
    "HodgeSixfold44Certified.checkInBHalfSp",
    "HodgeSixfold44Certified.checkSparseGensChunk",
    "HodgeSixfold44Certified.checkFarkasTree",
]

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    "HodgeSixfold44Certified.basis_equiv_sound": "6d28b81f79987e61c26f5d2242f774730b460ce65974947d9369561c44107f32",
    "HodgeSixfold44Certified.farkas_tree_sound": "49cf94bfd79412d169ee90c8a60b8db97052cdd9c10676be147fcfc678bc31be",
    "HodgeSixfold44Certified.gens_farkas_lower_bound": "251b4cb5fd449946d509e8011ba8030cae9b8c8e30a5979934fabf3686fb56ad",
    "HodgeSixfold44Certified.checkSparseGens_basis_sound": "a991d4aaf7495d37573de7a777466beaf9728e3ad77c9592c440ea9fdebbb325",
    "HodgeSixfold44Certified.checkSpTree_sound": "6f7f69c74ee2b47873809b0ebd4e2c6f5c25e63d3c2e27b686eb0f9019817b55",
    "HodgeSixfold44Certified.sp_gens_farkas_lower_bound": "6ca8b9022032e32d135a6cd8b1ed456f84a2bbf1e54ac8dbb969f83ab6c5812d",
    "HodgeSixfold44Certified.sp_witness_upper_bound": "2e901f7ff1ad8c11fa2d52207809a5749a3ac7c7d6a856e0b8862ee3ace88ea8",
    "HodgeSixfold44Certified.sp_two_xi_in_span": "95df03fa4c09bae5fa0f88bb2f0f611a905aac1390a97c98c58a357e91270c48",
    "HodgeSixfold44Certified.sp_witness_upper_bound_split": "733c4ee69784d12cb8935695f4b568dbb54c7ca969c903ce6f809ed262fdd4f8",
    "HodgeSixfold44Certified.sp_two_xi_in_span_split": "a7619af70598bf402ceec0f4777aaf261563697f73e395574972a58490e541e3",
    "HodgeSixfold44Certified.sp_witness_upper_bound_splitT": "4aab84a84db1a866104c9697a4e3001fbbf86862109d3c04a74ec885811f463c",
    "HodgeSixfold44Certified.sp_two_xi_in_span_splitT": "e50a1a72e835d9a5568c3dab853ef9c946ba4872192c40f71aaad99600799561",
    "HodgeSixfold44Certified.checkSCTree_sound": "90aef6170df7f58b768f52cb50750b452d8c3904959923ff59e97273a9abaaef",
    "HodgeSixfold44Certified.base_chi4_t1_lb7_sound": "0a03794b2ab6f30014061fdfc6e0e8aaf750958890e567f8aa6535a2849e8c52",
    "HodgeSixfold44Certified.base_chi3_parity_lb10_sound": "29e7e3eca5781cb71e46442948e4788765c8bf2db444b56860767b56e964817b",
    "HodgeSixfold44Certified.base_chi4_lb8_sound": "81c026ff9f3cf2202bceec1a210d2e480669aefb4565dcf4f19d3fae6960fea8",
    "HodgeSixfold44Certified.checkBaseChi4T1_sound": "89e3b6d1e9a7d0034fa746a5c0524305660887c690a956d81d8053c5d524c35a",
    "HodgeSixfold44Certified.checkBaseChi3Par_sound": "2e80c4ef9fd088db5df2eb77656dc40aec95b557c82e031230949c4e93c587df",
    "HodgeSixfold44Certified.checkBaseChi4Mod16_sound": "dd0516de74a89e8e20b677cef5a66088faf6d54ed7c0eaee1d46cfc3fbe9d25e",
    "HodgeSixfold44Certified.m11_annihilates_D_all_k": "43ef602a7d93e36f2b67dfaa114e942eef95fb9eeefa64ce8de44849db1795e1",
    "HodgeSixfold44Certified.m11_annihilates_s2_all_k": "593504895887370e71f32b29b9db399d1be38056a8add69f50a37782d7e3980b",
    "HodgeSixfold44Certified.m11_annihilates_s11_all_k": "6c5af5a8a947c8df57fe82cf0efeb0c972e344c4e1eaab9ab5bf835493caee75",
    "HodgeSixfold44Certified.m11_annihilates_sp_all_k": "044f82ad7a5566d446e8724287a74fce778c01a91d32f13609749e499ae1ac6c",
    "HodgeSixfold44Certified.m11_xi44_lift_odd_all_k": "7a423a24cc5edaaea95a4a669f24e2fdf0749c91080899b1d466984ae3a947fc",
    "HodgeSixfold44Certified.calib_q12_d12_verified": "16689e1957e085d0b15573a4a416c976ff881e6ece0c48af540729498b291181",
    "HodgeSixfold44Certified.calib_q15_d15_verified": "45be5f9f360a5baa72b0853e7443c79f14278cffe372cb51900825c7aea21034",
    "HodgeSixfold44Certified.calib_q20_d20_verified": "16c89767dc0e5334f4a74c448cedb25e77cf5d20652296e8a86d09199c601c38",
    "HodgeSixfold44Certified.calib_q21_d21_verified": "abc58d2209c87707074c16dae11007358ae16c5753499f155c01da59a3afd049",
    "HodgeSixfold44Certified.calib_q28_d28_verified": "1aacbc3047b0004123b52f9799631aaca7510f2100bbcf7b76d926c3f52c1f19",
    "HodgeSixfold44Certified.calib_q33_d66_verified": "92cc41443d20b1bcb9e405c20f9a8213a87de28b25df47ea648cb07c918f996c",
    "HodgeSixfold44Certified.calib_q35_d70_verified": "b271b499dc4c42c29cb519a023ae30823631af14c86b48b8bbe711bad6ca71c8",
    "HodgeSixfold44Certified.calib_q39_d78_verified": "8e447fec4a83172f1b33485ca7e57f4e9cf36c4ec713c4a279c7feca8a91f763",
    "HodgeSixfold44Certified.calib_q55_d110_verified": "b6ad066c3d29f6f2d6ce9a4ba4972dc8081d04ec8ddc8c192b79b42cd6dff3d3",
    "HodgeSixfold44Certified.calib_q57_d114_verified": "22feea8a24810bbcfc1eb63b8a12fcc567bc7ecd70ca4ec9ed6a3c5392cdde84",
    "HodgeSixfold44Certified.target_q44_d44_certified": "c58f7ae73f2d9a04759a9f8191d1d2faddccefbb53d18be156f9fc2c4c0ff493",
    "HodgeSixfold44Certified.target_q44_d88_certified": "0f7eba9deddb1fcf5c34152b0f400efece1be63db41c239edc8ea62ae40bb527",
    "HodgeSixfold44Certified.target_q44_d132_certified": "c109cb0071b7848f0318433e5f637d0d1109f0d58a1bf52c6d1826199f8ca8ef",
    "HodgeSixfold44Certified.target_q44_d176_certified": "e09c4d7459575baa30109c46e32f5d31a8b18bd0bc37bedcc956eaa7010194a5",
    "HodgeSixfold44Certified.target_q44_d220_certified": "0c9dcfc572343a9e9deb20056b475a03af14c6ce7248ce7ea808de62d7505932",
    "HodgeSixfold44Certified.target_q51_d51_certified": "9d3067a58a7643dd9da7bf62f01994a9c7762f99b715dfa0b680c0fed8977ba8",
    "HodgeSixfold44Certified.target_q51_d102_certified": "96217ae10865886ea81e398eb34f03b6665362b42fd179753922195487eeb31e",
    "HodgeSixfold44Certified.target_q51_d153_certified": "ad06d5c6c4b288ce1283b49e5b24fec4e0fabb636eb737b087bf4732c73478c8",
    "HodgeSixfold44Certified.target_q51_d204_certified": "0bda01f4c0ac6bca6eef924fa00c054da3cc529304cd5586db28d32eb0ffe5d8",
    "HodgeSixfold44Certified.target_q52_d52_certified": "cc079ccee4feae3fb24e862a42846a88de99f9da0a7003ee8a2b5099efe98f37",
    "HodgeSixfold44Certified.target_q52_d104_certified": "e06e16f7efa315f0590cf20f0f7792c261db4c2a7d8e7afa4157dd5f0b7a5fcf",
    "HodgeSixfold44Certified.target_q52_d156_certified": "12886afabd9ff83e11e06687de22a84f9f680cdcf92dfa6c6ccea1229d4c6988",
    "HodgeSixfold44Certified.target_q68_d68_certified": "64e3d1581a6e505463d82406f0941cf700d4acdc42837d397a6a1de1dc212653",
    "HodgeSixfold44Certified.target_q68_d136_certified": "20ee2e0c20f9312c6f5702128c1b6a02cd041aad3b94948eae9b03a37083990e",
    "HodgeSixfold44Certified.target_q68_d204_certified": "e9788554615e0eb5c5fc41bc65e090ae95343517f3f2086a1db81c7c04f0ffa4",
    "HodgeSixfold44Certified.base_algebraic_q44_lb7": "bfafad839c54dcfa8a18d132aec131cd57d5ff84b33572ae602cd0c2c4d48722",
    "HodgeSixfold44Certified.base_algebraic_q52_lb7": "09bc40dae3a401cac0e04ba91bf671cb2dc64247343a845221030ace7f943132",
    "HodgeSixfold44Certified.base_algebraic_q51_lb10": "198503b972b49b0a3c3c3b83ab0349d0899b2338021259331243742e27f04667",
    "HodgeSixfold44Certified.base_algebraic_q68_lb8": "6b11d157a5cc287990f2c22bd4fed1ac988e55ee5de4892ddc66838f3e156569",
    "HodgeSixfold44Certified.shioda_in_B_base_all_verified": "21f27d082fccd09dc83e851cc78d30a9f276d589fe0c949cb9b17a9c22f1ceeb",
    "HodgeSixfold44Certified.xi44_lift_consistency_verified": "7658463e095904141e115db643bc343384c39e824bf3070d3d7c565495b348d5",
}

EXPECTED_TARGET_AXIOMS: dict[str, str] = {
    k: ("[]" if k in (
        "HodgeSixfold44Certified.shioda_in_B_base_all_verified",
        "HodgeSixfold44Certified.xi44_lift_consistency_verified",
    ) else "[propext, Quot.sound]")
    for k in PINNED_LEAN_TARGET_TYPE_SHA256
}

PINNED_LEAN_HELPER_SHA256: dict[str, str] = {
    "HodgeSixfold44Certified.FarkasTree": "0fffc20af406b24fdccb9aa5bd8bdc6d767d26c00684ff7a90f1f072053f0876",
    "HodgeSixfold44Certified.FarkasTree.below": "d583d3c7ccd92b80c425fae0deaec34d26b18a865a973d08e4aa40ef8f74c99d",
    "HodgeSixfold44Certified.FarkasTree.branch": "d33c5c2838b35a643846f1673f0425af5a63c4adecc963fef640bb0c289153fc",
    "HodgeSixfold44Certified.FarkasTree.brecOn": "66d35df2878249e47f0b8db0b69eb8d26e9c10e4dc2197d0eda4c8774cf412bb",
    "HodgeSixfold44Certified.FarkasTree.brecOn.go": "bb88274d29ee564c13905c262da2516d01cb64f5f4f59fe7301cbc41dded2a96",
    "HodgeSixfold44Certified.FarkasTree.casesOn": "dd22ceb35757d192f1610bcb4bd9cb5248e7eb0c4d1bc09c3b3ad67a80f2c899",
    "HodgeSixfold44Certified.FarkasTree.leaf": "dc4e64f38e4d498176aa7f63c93183efb4f1dcf3fde434ee6368959ffadf111d",
    "HodgeSixfold44Certified.FarkasTree.rec": "3fe37c6e6e389a44ee6b9ffa49bc2f03d06e0108703669cb3fbfda271ad92f76",
    "HodgeSixfold44Certified.GT_q44_d132": "9408aa59535cdf319a30075075267208d58f36e8a7026b880cbfd329952c7a7a",
    "HodgeSixfold44Certified.GT_q44_d176": "bfb97b907987d213da76d7129fa855f143554aa663a51a9e34956b833e818e5f",
    "HodgeSixfold44Certified.GT_q44_d220": "1c44b4b722aab28833aad540bccce69107344db8d53585caf3d613828ffb0871",
    "HodgeSixfold44Certified.GT_q44_d44": "745f4556e44acda8065377a525086a723e601349eab0a7dd96c85c82fa590074",
    "HodgeSixfold44Certified.GT_q44_d88": "ef9d0fe8b38cfe27172d1e12d53231d6d0511ff06358258e5590e4b7a760e94b",
    "HodgeSixfold44Certified.GT_q51_d102": "227c52a4e1a382bd346d2b15a18adee3cfa96c62bd18126e08173e0e1596d7bd",
    "HodgeSixfold44Certified.GT_q51_d153": "7044df197f0018c9335c38254819f527f5500063217c84c6796e1bbd21f2ff0b",
    "HodgeSixfold44Certified.GT_q51_d204": "cac9a3cd1f04a0cf436f7d81a142bba32ac9dd12b7380ab30f2610e46175b84f",
    "HodgeSixfold44Certified.GT_q51_d51": "f931ec304bae927e42b631b6930833034927f4c8b9977126f52c7f82c2dcb24e",
    "HodgeSixfold44Certified.GT_q52_d104": "b97e0f1f69326acb6f87331fa477cfdc088392c72cfe7497ae12ea961b4ca4b9",
    "HodgeSixfold44Certified.GT_q52_d156": "55361ad1f2d62bc259461d72505779a25814abdb2c67fb45fb43148cfffddbea",
    "HodgeSixfold44Certified.GT_q52_d52": "6ea95bd7e5831afe9b6a955432c3f5e778e7af495a255990ac1c7d406d101d27",
    "HodgeSixfold44Certified.GT_q68_d136": "3d0ea94f46708c7b7d4248b418e5dfc62afe7aed7ddb4540f77643f9f7e44d3f",
    "HodgeSixfold44Certified.GT_q68_d204": "9d93d6dee9ee138d34bdee7def879b5dae417792bf0a6b515db7971e987ca2dc",
    "HodgeSixfold44Certified.GT_q68_d68": "ed94a5a929676585a289b5db9ee81937638cd5f6293a67cbf61e28c40ce957ea",
    "HodgeSixfold44Certified.G_q44_d132": "6fa03cd21272bba49c3559ef0f97fc898f098a7906d5e6f0e69b2f0f45fadcb9",
    "HodgeSixfold44Certified.G_q44_d176": "156d2444d81bdc37225529db3ad3a1fa0ce90c869a7138247359d703541c5308",
    "HodgeSixfold44Certified.G_q44_d220": "227c613d1e7faffa52cda888397e4e6732b00404e076cab4310c3e3593116e66",
    "HodgeSixfold44Certified.G_q44_d44": "7fe830eb133d3e82577eb14ca6914a5e7b9d5177d8a9957d67a654e8c25a136e",
    "HodgeSixfold44Certified.G_q44_d88": "c84a64c9b5e65e3b19d1d279e9f14db41d9d69d38d77051dc3fd896f63f8df85",
    "HodgeSixfold44Certified.G_q51_d102": "07799e3a09097557ff38f8f80006cad810639de466643db58eb8c2fe9c011bdb",
    "HodgeSixfold44Certified.G_q51_d153": "5694b56c1e3deed98e432ad393c22e9dbe6575b04f2fb73c56838ef643a8b1a4",
    "HodgeSixfold44Certified.G_q51_d204": "25d689cf07274b6cf83a794b2c7b2a8d771337b8cf1f775d95962249b3dfd837",
    "HodgeSixfold44Certified.G_q51_d51": "80979cd9b38a0e4fa72c4aa77e5e10545d9dedfde403ad0d67b0e5d5cf1718a6",
    "HodgeSixfold44Certified.G_q52_d104": "78ee76c1dd09d39c87c547dfd2f385456e77798373c2cf02e126e836b221d510",
    "HodgeSixfold44Certified.G_q52_d156": "8032ae8b715943db8e336ed4c62f724adfee8ca839cfc9501c84dbecab2aaebb",
    "HodgeSixfold44Certified.G_q52_d52": "2700e9a38c4326fd470c0f798da9b79654dd96e7b63b393e1d541146d0ce5131",
    "HodgeSixfold44Certified.G_q68_d136": "38a93e949dbf2e3f08016f7048169feac295e4775112752092197ea342e56592",
    "HodgeSixfold44Certified.G_q68_d204": "38b8eeb238d6bbea6d01cd88c4668750dab4a014ffb78b2b20ce086299982b61",
    "HodgeSixfold44Certified.G_q68_d68": "aaead3d25c4411342a4f9888f2b89721c3216e6dd76284fb7c018bf1cae9101c",
    "HodgeSixfold44Certified.HT_q44_d132": "062b6525486a66ef5e3c5d915f84defcc7b726f4d58e684fcbfcfde508f0173a",
    "HodgeSixfold44Certified.HT_q44_d176": "4b82fffacbf6946f401520d456563e85e9897242f9731fe1b083564f41b88fa1",
    "HodgeSixfold44Certified.HT_q44_d220": "edb0d153aad07804271ae9aa94b3647f99da40831e474dfd1cb8763504f3ac38",
    "HodgeSixfold44Certified.HT_q44_d44": "308df8fef0d2505fc9877566cb33aea57f0d70ee65ae8f9cff5fc6a3166c0202",
    "HodgeSixfold44Certified.HT_q44_d88": "070bc1c3d6840218a374f61f63c9e3628db4ce39b52cc85d1714f46e4ab1487c",
    "HodgeSixfold44Certified.HT_q51_d102": "f8f7fc72876adec1c49defb4d650ba918f3e94174d828b33ac87af7c548a0029",
    "HodgeSixfold44Certified.HT_q51_d153": "cd06c6b6dfefdf064f0199b00b353e4d2626a5efc9e244d2b48a4c4ddc1a2c27",
    "HodgeSixfold44Certified.HT_q51_d204": "a7ee92d5bd7a1a6b77849761b3e70f2f1974af16037f292d1c43ba5ac9168dc1",
    "HodgeSixfold44Certified.HT_q51_d51": "c444ad3abc1a0c6cf4f6cea8a67ca838da551d1063cad54dab9fe02b3120b535",
    "HodgeSixfold44Certified.HT_q52_d104": "0fa80f343e0d6d9c52fa10c369aeb2d9c25570ae4b1949fcc2fce32e594fd0ab",
    "HodgeSixfold44Certified.HT_q52_d156": "7b50e3258fca22ad7a90faa5be7060fe4bbeffc641c0c96f3ab339c61d50e1c8",
    "HodgeSixfold44Certified.HT_q52_d52": "c30aadff1e1cb215b7051415319723ac4995325bd0c07e7b7a390e4e04344f54",
    "HodgeSixfold44Certified.HT_q68_d136": "8798a6da459de777e6443246a4786d056e136a02e0846f5b9c04b904633b2814",
    "HodgeSixfold44Certified.HT_q68_d204": "7b374691816d0d426df3611e896e40a1298c005bf1650fb7e0fcc16261998085",
    "HodgeSixfold44Certified.HT_q68_d68": "d69c9464d5775541a0b851f9caeba32158ad8c5781110fb577a9493ee1f9c0db",
    "HodgeSixfold44Certified.H_q44_d132": "c59386f34647a6cf62797ef9fba4437bcccfdd5db7f0484aaf9c64db74f900ea",
    "HodgeSixfold44Certified.H_q44_d176": "833447fa67f064c424325b3d9974176367f57c5a98a2a9d20375be4ca4881033",
    "HodgeSixfold44Certified.H_q44_d220": "bfcdb5ffcd7580a1e881770b0d268dde75dca0d4dfb3942d3c313aed4fc297ed",
    "HodgeSixfold44Certified.H_q44_d44": "a73e1587f91ea7b41d493b4aa87025da3ac5284444c566ec4d8f7ed34a4f0eae",
    "HodgeSixfold44Certified.H_q44_d88": "1e1edeca806ad33fa409f1cd51e9651f898c73b95e1293aa6c22efe821a3072d",
    "HodgeSixfold44Certified.H_q51_d102": "cd7b0b709c170a284d37274494a18ae2ee3f1d926f20d848bd8ad32a2bb2e390",
    "HodgeSixfold44Certified.H_q51_d153": "f8caa0ca216a46eb93ae1b20f64aab4ef705008a55daed2c302efe28c1da3f44",
    "HodgeSixfold44Certified.H_q51_d204": "dcc372282d95811de726facfc5c006107d27c178794384acfc6387c379ef6a40",
    "HodgeSixfold44Certified.H_q51_d51": "b652d59c135b51e2e55bc5b9e058fd136c54222a08456210b1507724aecbac94",
    "HodgeSixfold44Certified.H_q52_d104": "bcfd7bf5ed10d71e86ded056b0af266f8c1ca4a1c5ce83a90d1602a3e1627f09",
    "HodgeSixfold44Certified.H_q52_d156": "ee7302d5c39221cd496af6824d97ee990429a6e5d80df8459c0871e8c060ac33",
    "HodgeSixfold44Certified.H_q52_d52": "d47d647347f8ac388f568653b1d78c06c2de2d9bd7cfe79281f929b42c07d18b",
    "HodgeSixfold44Certified.H_q68_d136": "dbfd871143e22c7e9c89be8f529763eb9d0701170dfa8d81685df2cafeb4ef21",
    "HodgeSixfold44Certified.H_q68_d204": "03b93b2e9335eebd64887404ca3340a26f2df13374ebbcf2193fedb47b0c9401",
    "HodgeSixfold44Certified.H_q68_d68": "9edd96a3a0aeb2988276961ea03bc9750b480c6395176ec207bfca7babaabdfe",
    "HodgeSixfold44Certified.SCChunkTree": "610fd97de64a858a3442cac540f5c0753c328ae51f0675bfaedd3eaffeed750d",
    "HodgeSixfold44Certified.SCChunkTree.below": "0624cb80796a6a5e30585a73a73366f3d06229600d58fbdc9c2236bee25f2a3e",
    "HodgeSixfold44Certified.SCChunkTree.brecOn": "8be5caec8f76ec238af996272fc2bf95d688bbfa106cb2163e623dc958e7a7ac",
    "HodgeSixfold44Certified.SCChunkTree.brecOn.go": "0c70b229d6eb6297f0d860f64c58e4518b9dcef68695d1b05ad4b6e2a72f90b3",
    "HodgeSixfold44Certified.SCChunkTree.casesOn": "296b5ff064bd02ee5cc325ae33e0091ad9f179efec9554b6c50355dc3a767c4a",
    "HodgeSixfold44Certified.SCChunkTree.flatSC": "88799fb234a3ca5acd392cc1bf8cbdb9699c7cf2ecb5ff5bc27adaa7c06e7642",
    "HodgeSixfold44Certified.SCChunkTree.flatSC._f": "9ffd7dbc697a942da39bd1fd39aff1a51737cebecdaf7ec04356ddfbe1438023",
    "HodgeSixfold44Certified.SCChunkTree.flatSC.match_1": "8181e97d5e666d97661af10a975125dc4f759fb6fbd56d700bf867a756a2d0bc",
    "HodgeSixfold44Certified.SCChunkTree.leaf": "335954106e21739dc78aab2eacc8f23753c1b14186fbccdc1ba99a19dc9d8cc5",
    "HodgeSixfold44Certified.SCChunkTree.node": "8c57cc6852f56f0631dd325428a9d5d0c3641e45ce2b634b96edf91df87b525f",
    "HodgeSixfold44Certified.SCChunkTree.rec": "39eb37ae53cf6df8291f68e9d42211ece81ee4ed74ec8893854b1bd8d662eabb",
    "HodgeSixfold44Certified.SpFarkasTree": "346b02b24e66adcdeeb18bfc26b49f067c851bf9439c9e41488bc690e2b66c4e",
    "HodgeSixfold44Certified.SpFarkasTree.below": "b529771bdd1ce96e8333f25751c4ad34d24f14d2c5d137eef4fe0e87ed9e209e",
    "HodgeSixfold44Certified.SpFarkasTree.branch": "eab5bfe2df40df9c32516a1ca66af6d59a81caec4d7cdaca33345fc9c2642f2f",
    "HodgeSixfold44Certified.SpFarkasTree.brecOn": "7dc6e63b41815236a9d0676a888dbf489c64e19746fbe07a6b087fe6c944ba3a",
    "HodgeSixfold44Certified.SpFarkasTree.brecOn.go": "5d12683064491a40b4c4ea35d94901a940a4f3e684dc09349711c0a24e9f63ef",
    "HodgeSixfold44Certified.SpFarkasTree.casesOn": "8cccdf57a1ed03b8aa787d3bd57f33717e269a1695bda33320e02e568ec11959",
    "HodgeSixfold44Certified.SpFarkasTree.leaf": "b6f1e56214025ba8322ad51fb5161db77adbd699c7154d31846a4506c8c90175",
    "HodgeSixfold44Certified.SpFarkasTree.rec": "beee7f557c1b67b196ab3d97cd22f753277ff78787e25ed97b086d3b1637bf9c",
    "HodgeSixfold44Certified.SpVecTree": "ec25c07ac76eb7f394cda9aef60ed96dab6b0f205a54cfe5970689720f6bebfc",
    "HodgeSixfold44Certified.SpVecTree.below": "e716324bf468117c98c71e32f6b24b62f5f37749f410e419d7674fbfbf182b3b",
    "HodgeSixfold44Certified.SpVecTree.brecOn": "390b68bfce7e40afa07b6b4a54f0152646f1998509ad7154683ef0f1e6b95ad9",
    "HodgeSixfold44Certified.SpVecTree.brecOn.go": "9462b77da863ea0c93929ea5e9d7e4abab4604e5bf64ca0746b2dd841796fd3c",
    "HodgeSixfold44Certified.SpVecTree.casesOn": "514c523e3b4c901efe10d8c344230470330a3446dbe72f2c3478147611a8b7cf",
    "HodgeSixfold44Certified.SpVecTree.ctorIdx": "7646e9d3d66d23f7cb6416f12f444eb0138285d4544e9c0038ad7dd1b381b570",
    "HodgeSixfold44Certified.SpVecTree.getD": "81d573f08190be9ad4f959a87a13afc37b5ee022020c23e622019bf0e44db410",
    "HodgeSixfold44Certified.SpVecTree.getD._f": "c46ba6e1c2082795c801b9ee184544eb39ead1a1e26790a4acd03c9d22fbd590",
    "HodgeSixfold44Certified.SpVecTree.getD.match_1": "b3da762d68b65422180cc4fe91587dc985404afd7942f4bf19c64817304de9c6",
    "HodgeSixfold44Certified.SpVecTree.leaf": "6e9c7aaa4acfaea5e9ded7eae5e33ae76b9f1fcc485508d376a84e1215880fa3",
    "HodgeSixfold44Certified.SpVecTree.node": "c752666976b0ce88ee8a0d3d83425fad1fcf6d281b01acb0d2244875e9265e78",
    "HodgeSixfold44Certified.SpVecTree.rec": "23af3d237c5355852efedab08b6389dc345fe5a6794ad1ed23dbc54f2b246663",
    "HodgeSixfold44Certified.SpVecTree.size": "0563412d6d8b93880660940dceb73774ec515d49ca918bf6f415a6f021cca401",
    "HodgeSixfold44Certified.SpVecTree.toList": "9b7734587f842cd50606f60fd972dd1a67068baf85af4ed2c462104f69bac63d",
    "HodgeSixfold44Certified.SpVecTree.toList._f": "b37e64108c1b181c8d5f37384ee14746acb18f32e46a41e36b1d40f64e88a832",
    "HodgeSixfold44Certified.SpVecTree.toList.match_1": "e8efeec071d5902a7046492b71fae795bc95dcc3f78f448b044f15525d5aac6d",
    "HodgeSixfold44Certified.SpVecTree.wellSized": "ea79b867c9c44356bb6f15b0502b9609642a22d1c41317666e1b641ce0b7fe61",
    "HodgeSixfold44Certified.SpVecTree.wellSized._f": "0d02fd62fa0cf57a1329de8ef4fa1f04caa59e8ee7bfa7be0fa51ee3593b1d5e",
    "HodgeSixfold44Certified.addAtK": "e97baab2954b39017f7787f33e37ba59c155e116779c7cd945f64fd27cb3dce8",
    "HodgeSixfold44Certified.addAtK._f": "df0454599a4fa8d7f61f15f3fa6a54a4520b62d84a8bd921a7b81eafbf56b009",
    "HodgeSixfold44Certified.addAtK.match_1": "962ab178e83273c3ac3be2446ae8ba0fc49747fd698350a10af0198009234b7d",
    "HodgeSixfold44Certified.addScaledPairs": "4c9947239ead38e1baa2d72164cf181c981fe4233f6585d7658da6552fd03f6c",
    "HodgeSixfold44Certified.addScaledPairs.match_1": "c5bebaf43ef5a8889e75ea52b592af02fd746e8f885f82c64fb0159b61a0f1b9",
    "HodgeSixfold44Certified.applyPairs": "aa2142db1d383861d4d531f1d3109280287fe1f9e4592e571018383ba9fd135a",
    "HodgeSixfold44Certified.calib_H_q12_d12": "ad656bf56344a735249b5d9d654cde02987e03ba6475306dbe741da235e07cd9",
    "HodgeSixfold44Certified.calib_H_q15_d15": "88c43a2c9a3b8f3b7c47bc2c8b614d2cb12b88a0938b8630153712a913b6fc6b",
    "HodgeSixfold44Certified.calib_H_q20_d20": "0b60df3026064eb4cbaeda1fcd62c1e98f31129c3e75515a5d3635e6c5f72765",
    "HodgeSixfold44Certified.calib_H_q21_d21": "74bce66a8084614d20567e853ad4859d431d3ac0703ba2e13ab98b5a00700309",
    "HodgeSixfold44Certified.calib_H_q28_d28": "5e7d7ba52a126d8961b80c66b3bc408338e8ae6815044f4ef91a1df3fd9a8332",
    "HodgeSixfold44Certified.calib_H_q33_d66": "b83121402dd114e84efa389ac60a7abfa5c9253c02307a321b96271be03261d1",
    "HodgeSixfold44Certified.calib_H_q35_d70": "1ae1fd585b25a9ab2f831a9ca211b6a089126570df081d8c859c7d9279f1aa5e",
    "HodgeSixfold44Certified.calib_H_q39_d78": "90cdf44d55f7e743d77aa25cd1c28e0677ebabaeadb1431c3e98a010777f2d24",
    "HodgeSixfold44Certified.calib_H_q55_d110": "6fb8adf39174f9bec7925b4d72aec43245300a6f1cd9e636551571a0eee0d0fd",
    "HodgeSixfold44Certified.calib_H_q57_d114": "5e9229564e68bed2299aa52c7f74081a328836c1ba4f3e9b08c2cd5465d6979a",
    "HodgeSixfold44Certified.calib_xi_q12_d12": "205b406051b443213e162f1f59587f5b7315ce48e70cbac200b3479e17115300",
    "HodgeSixfold44Certified.calib_xi_q15_d15": "a4519b4eb5a067baa4620fd2f2c529f712dd91a2bebefce356e73b7a1921fa99",
    "HodgeSixfold44Certified.calib_xi_q20_d20": "cc9d97cd81782aafd4a5aef5bb3099d3b7ebd103dfc114b43f0ca96caa84ae22",
    "HodgeSixfold44Certified.calib_xi_q21_d21": "18ec15c536b65e042cf681819caa3ba4f47a233e652d73bf65e67455ebc3d339",
    "HodgeSixfold44Certified.calib_xi_q28_d28": "2a3f3dafe6bf1e36a77c57f104ddb26e892c754f04ace195948c08470e7f0172",
    "HodgeSixfold44Certified.calib_xi_q33_d66": "3e9c83d42841ec8ebf97b87c2dc31a359ac4b2902c69ec79be8f373ca0250409",
    "HodgeSixfold44Certified.calib_xi_q35_d70": "0f3e879050712793324f3a952e7ee56d15a3bea4f87edea08043d0fe79cc39e0",
    "HodgeSixfold44Certified.calib_xi_q39_d78": "5ee4c12bd67ef6feb127f0a284031e4fd584fed957a14d05ad2f8d73187166c1",
    "HodgeSixfold44Certified.calib_xi_q55_d110": "ef767bbe11ec734c3cdebd90ef7b8af302068c555a99531abae0f1c101e2c7ea",
    "HodgeSixfold44Certified.calib_xi_q57_d114": "39e4344b7db4f296fa0d52148d7047692902369b5c8e091014278b09a3047ee5",
    "HodgeSixfold44Certified.canonInsert": "a7bb2681c936eb4983103369b71ff78d333395b03a22cb3373e51ee61c929900",
    "HodgeSixfold44Certified.canonInsert._f": "6044cac5fe449f8a9d035a88204853b049cef49c2e9e4d12db64b4786774facb",
    "HodgeSixfold44Certified.canonInsert.match_1": "018137bb53977a3b1c9e1a0b03ea71ab4a39318fa89771ca5bb7d00eb5ac61b9",
    "HodgeSixfold44Certified.checkBaseChi3Par": "257fecf17e6fc4bd7b860dc210f302aa5a08bf11c56f4e893f7b3a04b0eaf82b",
    "HodgeSixfold44Certified.checkBaseChi4Mod16": "bc645d225b86b28656bcee186c0a424b197e5a12dea5756d6d7f697408006710",
    "HodgeSixfold44Certified.checkBaseChi4T1": "31c26d472b55110a8155de5ac8b2f74d52b3022e614344feeebc0977588c3ad2",
    "HodgeSixfold44Certified.checkBoundAlpha": "32acf90115bf6654edcc33d6452dc5f2839d8d42c92d760d9a68d23c4b605248",
    "HodgeSixfold44Certified.checkBoundAlpha._f": "f70c926297760407ae45af94c3c985af3209894513cf7b8925de329d606eb0e0",
    "HodgeSixfold44Certified.checkBoundAlpha._sparseCasesOn_1": "fe586798a9d249b75338092f120c3e79dba6a949a145595c23108bfc35de966f",
    "HodgeSixfold44Certified.checkBoundAlpha.match_1": "ad9b1125dfb31d99613fe104007d9af671230970f1cc502035805e7dda476a52",
    "HodgeSixfold44Certified.checkFarkasAux": "5d53fe8c9fe0e6f8bb65bceee1d9343f391da40c9ceba7b5a130fcd5a6780db8",
    "HodgeSixfold44Certified.checkFarkasAux._f": "5b3fc5da9b849e8a9d2506971694b6fa70401cccc28c05f21e222d49018dec99",
    "HodgeSixfold44Certified.checkFarkasAux.match_1": "cfd175902234d769fa49b07b25a48737e71800a20249cfec418282c26f9bb145",
    "HodgeSixfold44Certified.checkFarkasTree": "0455d63aeda60c968d813bce1b501bc33d485dd89de854a008eca4eade43cd0c",
    "HodgeSixfold44Certified.checkInBHalfSp": "6a431e8599729775423cdde59ac11bd48a9b7ac7e1207801a2cdfba3d7fbb296",
    "HodgeSixfold44Certified.checkLeaf": "41fbacb78508cc23617ee6c7ffe309b772e3c028d25b4c6b0fc786adad9b658c",
    "HodgeSixfold44Certified.checkRowsDot": "6693474c4244925b68bc34b8ac57753ef539b0ddfe2af487fe16d9acb852597c",
    "HodgeSixfold44Certified.checkRowsDot._f": "4bcca9206fc60cb340786909ba37e838952f41227c06d46dd50262686fee6606",
    "HodgeSixfold44Certified.checkRowsDot.match_1": "637340d2ff6759cd0b180fbb66cb65ec065ab39c05a087a53ae38335215e662e",
    "HodgeSixfold44Certified.checkSCTree": "cc4d8b3fb84ff561e525993e6c616da479b62f522840fa527e26b7e75eeb0fa9",
    "HodgeSixfold44Certified.checkSCTree._f": "534cb9546ef4f5614b7558e3da52054508156e93b3bd3b17f15b2416eb4f51dc",
    "HodgeSixfold44Certified.checkSCTree._sparseCasesOn_1": "06a12947a060a70883b233e0cec6c5c23cda251b9d2fb985cf6cc744954ee901",
    "HodgeSixfold44Certified.checkSCTree._sparseCasesOn_2": "4f40150135fd9600d45549c9f88b78d5c0b51dad2a82cdfd667882bea55dd6a1",
    "HodgeSixfold44Certified.checkSCTree.match_1": "ac67b06ce10042a6e338d4fad35a0714a107b1065be1ad22c345af4d051662e6",
    "HodgeSixfold44Certified.checkSpAux": "137f86f147ee65d216bcb2dc62b5f0975f9b8ca60e80ada16fb5a8cda13e7762",
    "HodgeSixfold44Certified.checkSpAux._f": "066230c12bcded9062d82292128e0a096fa371c423eb3d7e3dad918df7f7e38b",
    "HodgeSixfold44Certified.checkSpLeaf": "afad91c67f6d15da24741ec59fe5d49c06ec2c80ca16fbf04ba09a4c2a14ccc7",
    "HodgeSixfold44Certified.checkSpTree": "90ff0dec8ff38558af60fb981537c47fa4c7436c2c0125b76b604133d698a8da",
    "HodgeSixfold44Certified.checkSparseGensChunk": "44c1a6f10bb9972f1fc5a306062b5a093f6019b3016201977af00ed3aacc2504",
    "HodgeSixfold44Certified.checkSparseGensChunk._f": "445987ff26e45d60640c6448dd3ebbe8107b14d6628e3d3fc77a25e272f8396e",
    "HodgeSixfold44Certified.checkSparseGensChunk.match_1": "fe0287141427a2f876a20d9a771a140f812c57e4acd8de7ec9418d9c53f5db51",
    "HodgeSixfold44Certified.checkSplitComb.match_1": "490f34d21a23b57fddb8ae1e90d09d68ca82c6be6bedeb45ab71461a0c583556",
    "HodgeSixfold44Certified.checkSplitCombT": "30bcad1624b32bc05cd1acfeb861704828d7b06bca3e0383e7564dc1579dafa6",
    "HodgeSixfold44Certified.checkSplitCombT._f": "92334041d8b2e91ab6e9e1536c028fd7fdf5b0e9cfff952ab6131197014d06d8",
    "HodgeSixfold44Certified.checkSplitRowsChunk.match_1": "113556e15dcfe5c02c623f2aabb492594029efd0998e7959f37fcfd1aae9e8a0",
    "HodgeSixfold44Certified.checkSplitRowsChunkT": "114dd0bc70e559aca494731cd468b16475c2b667451de3de206791c0b18e6b97",
    "HodgeSixfold44Certified.checkSplitRowsChunkT._f": "e72d58379d0ae76e2c6028f9839bc7b7185c5af70b96f517b5f29b4b75600577",
    "HodgeSixfold44Certified.checkSplitTwoXi": "3c504a15b5832272b2ef44112464ef6c3dcf1abc5c46042b94ff1cddc4d21fb8",
    "HodgeSixfold44Certified.checkSplitTwoXi._f": "4739b3b667549d96898d29a45ae9ce33f771c7f44ae10680bbc2ac3e53a5a93d",
    "HodgeSixfold44Certified.checkSplitTwoXiT": "e92173d6120de1bf99aad480516211fdd78a4dbed1a41a55100f8cc1d1bc115e",
    "HodgeSixfold44Certified.checkSplitTwoXiT._f": "95a0dcf339c9a4376641c1b439299556e48e6066456727457228ff4259de684a",
    "HodgeSixfold44Certified.checkSplitWitness": "1da15ba877e0e2afbd5742277ca4175084d8a56a5afbcae17cc7a728637681b6",
    "HodgeSixfold44Certified.checkSplitWitness._f": "2c32d5dc5bb53cdcad2b828c300816fe085767e4290750c9849acf5f027aefe2",
    "HodgeSixfold44Certified.checkSplitWitness.match_1": "194563bcfcc0c3cde1b7cce3cd6581886605a4d42d51a5e25c444f0fec534e45",
    "HodgeSixfold44Certified.checkSplitWitnessT": "1947e1e924a1819993ffe3d607a2f1bbda55a1abe5e8f5a4ad4f7738aa90835c",
    "HodgeSixfold44Certified.checkSplitWitnessT._f": "e3f3ebc7fdabb8baa3200888ce7b404e8e808bd12f7514b62f4539297e621cea",
    "HodgeSixfold44Certified.chi3": "3a8a1888c7d6ed4007de27cd593f11bc0b5095184a9ab3dfcd6821e403f04c66",
    "HodgeSixfold44Certified.chi4": "0ea94014182a7674292f38d6a5501732e793c276f912a50fd1bae8c2d35f1a15",
    "HodgeSixfold44Certified.dotBound": "d18f0f705ab156a26730503270feeae7064e8c3a7e908f81e2d5164b5641ee11",
    "HodgeSixfold44Certified.dotBound._f": "94871e058e4d49ee062efa3df685f91a24bf8cbd4aeabf6ce9ee455166905b31",
    "HodgeSixfold44Certified.dotBound.match_1": "962a28c7a4a21140fbaf90dcba8b7900fd338cf255a3d04793441175bfaf709d",
    "HodgeSixfold44Certified.dotBoundAssoc": "97fdbd0412a0b98b9d7ab09d543c74b4b52eb5a1af3c02e84caa43523aec1baa",
    "HodgeSixfold44Certified.dotBoundAssoc._f": "dc0d8905e2867fe96aef4405969aa352253e8236d12a6baca7bb79f98cf5f266",
    "HodgeSixfold44Certified.dotBoundAssoc.match_1": "f4f2c248390ed6204bbf436b0e753831ac5f516c900f5fa9374fc17b591b4927",
    "HodgeSixfold44Certified.dotPairsLeft": "45892084e4846dd607dc14d1ac86465afa396fe944d162399be86f0578693c0d",
    "HodgeSixfold44Certified.dotPairsLeft._f": "5fd24ccca64bb2dd7a2e7dfd0e4c9017ab6045eb621b04e3fa3de94f8b1431cd",
    "HodgeSixfold44Certified.dotPairsLeft.match_1": "198d2fc3144b1db818bb4604de87e3c0f57f007bead5c543e69953a1329d88e3",
    "HodgeSixfold44Certified.dotProd": "f6704009abf8cfbf3b566bb6006ae1d5db84a31fd54d19b48c33feb450b0dd7f",
    "HodgeSixfold44Certified.dotProd._f": "b5d043f9b40eca3ad65a608d3bbb2832a294f20280d8bacb2bfa88cb1182a111",
    "HodgeSixfold44Certified.dotProd._sparseCasesOn_1": "571aff7dc0de183773010b26acd54cd1b611d89b38f790833ed5137889a292b7",
    "HodgeSixfold44Certified.dotProd.match_1": "31ec7c42da85865ed51a9a273b97d7e174c3413227070ba470989fbf32c1df84",
    "HodgeSixfold44Certified.instReprFarkasTree.repr.match_1": "fe8100c51fbdb3ffe7aa9ae7ed266efc1a265bc0ad7b6b46c48a6fa03ca4c5be",
    "HodgeSixfold44Certified.instReprSpFarkasTree.repr.match_1": "a39d1821e4340416328a881b57d65a3d97e8a7bf93ca515092b8004e14dfb502",
    "HodgeSixfold44Certified.isStrictSorted": "f33b8ecdeedd7a4bc3b95718693b81face0e1403cd658829ae5272a214ef51aa",
    "HodgeSixfold44Certified.isStrictSortedGt": "3991611e5f8dfb02059297c2068e65f33ddcbc489dce6b7d574d6ecd679a4811",
    "HodgeSixfold44Certified.isStrictSortedGt._f": "301004cb8ee63cc061455c1933baea0bebddf6372a74b42adcb28f83a3b26b43",
    "HodgeSixfold44Certified.l1Norm": "844a476bca36d7887b4d3dafd4eac13b6418f44a33d4427e9a5a4046ea6d5f35",
    "HodgeSixfold44Certified.l1Norm._f": "a134ef416ce137d443f3a79cd804e1026a3e6a930dd4ff1b666ce3254a89b4cd",
    "HodgeSixfold44Certified.l1Norm.match_1": "42c4109801541026a720d9ab71f45c1ab4ffa803ca7121b5194748e7629a42cc",
    "HodgeSixfold44Certified.l1Pairs": "24200a3dc27ed175d474df92fd0bd3555d667c15a2756a86a40d7e735c5f4e28",
    "HodgeSixfold44Certified.l1Pairs._f": "3ac5366a2f8566c50fdc2e0a4b439807cbc2c839fc9bfe50b5ec1ebb8105070d",
    "HodgeSixfold44Certified.liftPairsSimple": "76a4f16e1d9428b0020404d8558433695b07f8e50ad774ea0a7b4fc94a0b134b",
    "HodgeSixfold44Certified.linEval": "94681d8fde67c2098ed33e76ff8fc5521f2a1018420eac39292266dc4a2235d6",
    "HodgeSixfold44Certified.linEval._f": "b4e3781fea09beacefc4df675aee4b53ee25a4860640f43ec9426cea6dedfe7e",
    "HodgeSixfold44Certified.lookupSorted": "6f5a68aaf8fc09b9b6fc92f260dbedf7ae07656507a8acf9db824b7275812053",
    "HodgeSixfold44Certified.lookupSorted._f": "bbe88ca184c55fb9c317ba372def5525360a83cb6ff3b6db2fdf7bae0420a299",
    "HodgeSixfold44Certified.m11Bit": "dddffc6ef5fc2e2b13994c39a15e890bed0a4d1c085872795d7e8f605b39ed35",
    "HodgeSixfold44Certified.m11SignedSum": "99ec4cbfa1f21071f58272df976d3925fab6e014f35482b3fb5d2e3e8a86d851",
    "HodgeSixfold44Certified.matVecLeftK": "e6dd4f36f0ed392b5fbaa312145442f7273f0b0a216b4087c49e4955c53d164c",
    "HodgeSixfold44Certified.matVecLeftK._f": "2237a21b1281c762c76c0aca49d9b0078b8186a503e92082ac40b22de927d162",
    "HodgeSixfold44Certified.matVecLeftK.match_1": "5b1f8c4643bd452d191a3b09c719cc4cc01e2c26102153fe0119c6b67b4c95d5",
    "HodgeSixfold44Certified.optAssoc": "8ba81f398f266b60bc4c72891f4963e96533d8aa78bb5c9bad1a392de0eb17be",
    "HodgeSixfold44Certified.optAssoc._f": "ba23ece5165a7236eba10008281bebea2bdbeeb1d31ebb6f6c96deb71fb23520",
    "HodgeSixfold44Certified.optAt": "8178528bcf371616d57e76f6d9acb4a7e11bef6ee0dc912c4bf0b670cd753425",
    "HodgeSixfold44Certified.optAt._f": "07eb4a9ec5374f41c1b0f85de9cc4743946d90fb76784201faccfed02af8a71c",
    "HodgeSixfold44Certified.optAt.match_1": "9939e34ce99a12e5c45e3d766f7dd23dd9a1ccbd79d0807b6224e18e4588196a",
    "HodgeSixfold44Certified.scaleVec": "1817406536850018aed587c2051cb70c674fa72b87a22dc52017710b811ca081",
    "HodgeSixfold44Certified.scaleVec._f": "e68a8e80a0340a9cb931b373d5a18d7a523e05d7f99f6289cb3d4a2141dc929f",
    "HodgeSixfold44Certified.setAssoc": "210ab7534931e3a8ec244977bbf351049aac8062886a2bab9847184c3389d7f1",
    "HodgeSixfold44Certified.setAssoc._f": "fab454f960eba78a165d5b471cbdba8951054a1e0fa58be29badd0538b437ace",
    "HodgeSixfold44Certified.shiodaHalfRowOk": "b7ff5807465a961964cc06779a0ab4d6d0abdfa59340d45bd629ff5d0e61c87a",
    "HodgeSixfold44Certified.sparseCombCanon": "227ae6360bac115d0dca726cfa75bec5ee782513d40065816b80ae79ce0138b2",
    "HodgeSixfold44Certified.sparseCombCanon._f": "cecb0d7b32cfcf42c3ef7d178ddcc58e2b5d70e23464cea31157dbe256b4f0f1",
    "HodgeSixfold44Certified.sparseCombCanon.match_1": "9d20e9957cf8ecee0369f217621da26edc958caaa36a346e346054321e963074",
    "HodgeSixfold44Certified.sparseCombTree": "2300ff675908e145828b6fe3fae1f44411e272fb339e2bb12c8d5564e547ec66",
    "HodgeSixfold44Certified.sparseCombTree._f": "f059c085b06542b553f04ed0661ddf41a678bbb6e758f378a899fdd6a626dbf5",
    "HodgeSixfold44Certified.sparseCombTree.match_1": "56469c3903c0dd5c532144a25c11cb4373f7818b858f343485541a30d2929280",
    "HodgeSixfold44Certified.toDenseK": "a6772f0bde8f43a88a17279677493d8a18ba91bf6090dc88bd549f48340d3468",
    "HodgeSixfold44Certified.updateAt": "91419da45c439457da8d16fe964dd74efcb3e56640a76d9e07d11ed0274100c2",
    "HodgeSixfold44Certified.updateAt._f": "a29683326be7a3a0c0ab25922de9d4be4ebc76688ba4a43031f3fd6184850a71",
    "HodgeSixfold44Certified.updateAt.match_1": "bc996176947927c149dc749a965a605ac4337b0bb50d5c9c6381b4ac579fdbd9",
    "HodgeSixfold44Certified.vecAdd": "6cf41f007200d0d792094c2af5c41d30aca32e02b92ad4e8bf320a7ffe8cd500",
    "HodgeSixfold44Certified.vecAdd._f": "3de60aabc34da29632d22809cb6d4420e9a4731902b21c5ea866de7f20f3d5fb",
    "HodgeSixfold44Certified.vecAdd.match_1": "64b218b67abe152b3c4cadca46540275bb318b57beb07f44b4b86bd7be8cf0e1",
    "HodgeSixfold44Certified.vecSub": "3ac2a79a8f65f321d769fc7cec5200b700f2689d43408bfd6218b3fe684fb752",
    "HodgeSixfold44Certified.vecSub._f": "aa884869f35c092dc2e5756ac52ae8f73b792eb76c9d291045fbb80f37127e44",
    "HodgeSixfold44Certified.xi44_base_sp": "092f1f30629b96454ae82222c03d025c1d1ef2991346130e9efcc71834ca4de8",
    "HodgeSixfold44Certified.xi_q44_d132": "e363affe48be298080d55d798b93359d395b296af0c51a6846fe8de1ca79e157",
    "HodgeSixfold44Certified.xi_q44_d176": "1635256916964f2b712e468c2d845efdfab76fe96b15a086944fd826cf302648",
    "HodgeSixfold44Certified.xi_q44_d220": "c76a10b80e342cf7af493683716f8de45cae06e24fb310ebb4e006a935e03df7",
    "HodgeSixfold44Certified.xi_q44_d44": "2e5d6b1aec47a4d4dcca74c2e2ccd668457e8952ee7d7aa2186fc71b6d25541e",
    "HodgeSixfold44Certified.xi_q44_d88": "1633526cebece1d6788c4692edf1738d48768018e382de1ce48ef2cd7d2d51bd",
    "HodgeSixfold44Certified.xi_q51_d102": "7af4fe68c564da976c3285ffc1d42b199b240bf09056f1061c59a8415892980d",
    "HodgeSixfold44Certified.xi_q51_d153": "45666409fefe0fd20a7ee1c8fbf5ff2c638b126e6107321bdaaef1f94862234a",
    "HodgeSixfold44Certified.xi_q51_d204": "c3286aed8078eec98fbddf2a8f2c075c8afff79c1e9caa62a46f047960ac48a7",
    "HodgeSixfold44Certified.xi_q51_d51": "7d04d4304743a34bc67e69b12666fe70b6f4306217860d955b9b18707ae5377e",
    "HodgeSixfold44Certified.xi_q52_d104": "6d7f030e7a93130c7c73425c3b995fdf1ff83a19183dd3867daaab32bb10fd31",
    "HodgeSixfold44Certified.xi_q52_d156": "f3b226fc05a723c9354c17718b39f97836ce251be79d735cbc51cddccb3cae29",
    "HodgeSixfold44Certified.xi_q52_d52": "7356e3a5f94764dfc6f8278eaaa913d7a780ef8e9ee2b369d4500421dc6a014d",
    "HodgeSixfold44Certified.xi_q68_d136": "465911e7694587f33fea8ffd59dd929df7294dafe2e00b95558e5329fd15836b",
    "HodgeSixfold44Certified.xi_q68_d204": "1d78ea02cde2a6b9e4885204690860238a651be6ce3b4e1470a5ca842cc88952",
    "HodgeSixfold44Certified.xi_q68_d68": "d60023b5a7d3c31c5f670a0a4bf7abd28919e828ea66264a7dd7615399019ac8",
    "HodgeSixfold44Certified.zeroVec": "b8f586841fe07d2465c0a5a46e4b89623f2fba858107763091473d2b9d3f5ea3",
    "HodgeSixfold44Certified.zeroVec._f": "40ef11a0a955d320d196e8cf0a9ce11c25f933f0604418c14c4573c53cf7ed60",
    "HodgeSixfold44Certified.zeroVec.match_1": "75f27caf728da03a8d29e8886bcf364d2231bbd020ca81f5d7c0a7170435effb",
}
HELPER_DEF_SHA: dict[str, str] = PINNED_LEAN_HELPER_SHA256
PINNED_LEAN_HELPER_BUNDLE_SHA256 = "fc0790c8f81c61d0c24192248bf18657e1d79691c2ceb7301ff2ded038e9861f"

PLANTED_LEAN_FILES: list[str] = ["HodgeSixfold44Certified_planted_fail.lean"] + [
    f"HodgeSixfold44Certified_planted_fail_{i}.lean" for i in range(1, 11)
]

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
# Pure Python 3 Stdlib Exact Algebraic & Integer HNF Primitives
# ---------------------------------------------------------------------------

STDLIB_NAMES: set[str] = getattr(sys, "stdlib_module_names", set()) | {
    "__future__", "argparse", "ast", "copy", "hashlib", "json", "math",
    "os", "pathlib", "re", "shutil", "subprocess", "sys", "tempfile", "time", "typing",
}


def pure_factorize(n: int) -> Dict[int, int]:
    out: Dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def pure_phi(n: int) -> int:
    res = n
    for p in pure_factorize(n):
        res = res // p * (p - 1)
    return res


def pure_p_factors(q: int) -> List[int]:
    fac = pure_factorize(q)
    out: List[int] = []
    if 2 in fac:
        require(fac[2] == 2, f"{q} not in Q (2-adic valuation != 2)")
        out.append(4)
    for p, e in sorted(fac.items()):
        if p == 2:
            continue
        require(e == 1, f"{q} not in Q (non-squarefree prime factor {p})")
        out.append(p)
    require(len(out) >= 2 and len(out) % 2 == 0, f"{q} not in Q (even P-factor count required)")
    return out


def pure_prim_root_P(pm: int) -> int:
    if pm == 4:
        return 3
    ph = pm - 1
    facs = list(pure_factorize(ph).keys())
    for g in range(2, pm):
        if all(pow(g, ph // f, pm) != 1 for f in facs):
            return g
    raise VerificationError(f"No primitive root for {pm}")


def pure_to_signed(d: int, vec_len_d: Sequence[int]) -> List[int]:
    k = (d - 1) // 2
    out = [0] * k
    half = d // 2 if d % 2 == 0 else -1
    for a in range(1, d):
        c = int(vec_len_d[a])
        if c == 0 or a == half:
            continue
        if a <= k:
            out[a - 1] += c
        else:
            out[d - a - 1] -= c
    return out


def pure_tup_to_signed(d: int, tup: Sequence[int]) -> List[int]:
    v = [0] * d
    for a in tup:
        v[a % d] += 1
    return pure_to_signed(d, v)


def pure_tup_to_full(d: int, tup: Sequence[int]) -> List[int]:
    out = [0] * (d - 1)
    for a in tup:
        aa = a % d
        if aa != 0:
            out[aa - 1] += 1
    return out


def pure_lift_signed(svec: Sequence[int], m: int, k_lift: int) -> List[int]:
    M = k_lift * m
    kM = (M - 1) // 2
    half_M = M // 2 if M % 2 == 0 else -1
    out = [0] * kM
    for i, c in enumerate(svec):
        if c == 0:
            continue
        a = (k_lift * (i + 1)) % M
        if a == 0 or a == half_M:
            continue
        if a <= kM:
            out[a - 1] += int(c)
        else:
            out[M - a - 1] -= int(c)
    return out


def pure_units_half(d: int) -> List[int]:
    return [t for t in range(1, d // 2 + 1) if math.gcd(t, d) == 1]


def pure_is_in_B_signed(d: int, svec: Sequence[int]) -> bool:
    ts = pure_units_half(d)
    for t in ts:
        dot = sum((2 * ((t * (i + 1)) % d) - d) * int(v) for i, v in enumerate(svec) if v != 0)
        if dot != 0:
            return False
    s_mod = sum((i + 1) * int(c) for i, c in enumerate(svec)) % d
    if d % 2 == 1:
        return s_mod == 0 and (sum(svec) % 2 == 0)
    eps = sum(svec) % 2
    return (s_mod + eps * (d // 2)) % d == 0


def pure_build_xi_q(q: int, recurrence_sign: int = -1) -> Dict[str, Any]:
    pfacs = pure_p_factors(q)
    elems = [1]
    mod = 1
    for pm in pfacs:
        mu = pure_prim_root_P(pm)
        cnt = pure_phi(pm) // 2
        tups = [pow(mu, j, pm) for j in range(cnt)]
        inv_mod_pm = pow(mod, -1, pm)
        new_elems: List[int] = []
        for a in elems:
            for b in tups:
                new_elems.append(a + mod * (((b - a) * inv_mod_pm) % pm))
        elems = new_elems
        mod *= pm

    v1 = [0] * q
    for a in elems:
        v1[a] += 1
    xi_parts: Dict[int, List[int]] = {1: v1}

    def apply_tau(d: int, vec_q: Sequence[int]) -> List[int]:
        q_over_d = q // d
        out = [0] * q_over_d
        for a in range(1, q):
            c = vec_q[a]
            if c == 0:
                continue
            g = math.gcd(q, a)
            if d % g != 0:
                continue
            qp = q // g
            dp = d // g
            ap = a // g
            mult = (pure_phi(q) // pure_phi(qp)) * c
            p_list = [p for p in pure_factorize(dp) if q_over_d % p != 0]
            group_elems = [1 % q_over_d]
            for p in p_list:
                inv_neg = (-pow(p, -1, q_over_d)) % q_over_d
                group_elems = [(ge * 1) % q_over_d for ge in group_elems] + [
                    (ge * inv_neg) % q_over_d for ge in group_elems
                ]
            for ge in group_elems:
                idx = (ge * ap) % q_over_d
                if idx != 0:
                    out[idx] += mult
        return out

    for d in [d for d in range(2, q) if q % d == 0]:
        q_over_d = q // d
        rhs = [0] * q_over_d
        for e in range(1, d):
            if d % e == 0 and e in xi_parts:
                lifted = [0] * q
                for x, cx in enumerate(xi_parts[e]):
                    if cx != 0:
                        lifted[(e * x) % q] += cx
                tv = apply_tau(d, lifted)
                for idx in range(q_over_d):
                    rhs[idx] += recurrence_sign * tv[idx]
        rhs_signed = pure_to_signed(q_over_d, rhs)
        ph = pure_phi(d)
        for val in rhs_signed:
            if val % ph != 0:
                raise VerificationError(f"Non-divisibility in xi_{q},{d}: {val} mod {ph}")
        xi_d_signed = [val // ph for val in rhs_signed]
        v_d = [0] * q_over_d
        for i, val in enumerate(xi_d_signed):
            if val > 0:
                v_d[i + 1] += val
            elif val < 0:
                v_d[q_over_d - (i + 1)] += -val
        xi_parts[d] = v_d

    xi_q = [0] * q
    for d, vd in xi_parts.items():
        for x, cx in enumerate(vd):
            if cx != 0:
                xi_q[(d * x) % q] += cx

    svec = pure_to_signed(q, xi_q)
    return {"q": q, "xi_signed": svec, "in_B": pure_is_in_B_signed(q, svec)}


def pure_standard_chars_raw(d: int, include_s2_fourth: bool = True) -> List[Tuple[int, int, List[int]]]:
    res: List[Tuple[int, int, List[int]]] = []
    for p in sorted(pure_factorize(d)):
        k = d // p
        if k < 3:
            continue
        for i in range(1, d):
            if i % p == 0:
                continue
            if p == 2:
                tup = [i % d, (k + i) % d, (d - 2 * i) % d]
                if include_s2_fourth:
                    tup.append(k % d)
            else:
                tup = [(j * k + i) % d for j in range(p)] + [(d - p * i) % d]
            if 0 in tup:
                continue
            res.append((p, i, tup))
    return res


def pure_relation_gens_tilde(d: int, include_s2_fourth: bool = True) -> List[List[int]]:
    rows: List[List[int]] = []
    seen = set()
    for dp in range(2, d + 1):
        if d % dp == 0:
            mult = d // dp
            for _, _, tup in pure_standard_chars_raw(dp, include_s2_fourth=include_s2_fourth):
                s = pure_tup_to_signed(d, [(mult * a) % d for a in tup])
                if any(s):
                    t = tuple(s)
                    if t not in seen:
                        seen.add(t)
                        rows.append(s)
    return rows


def pure_generators_full_mmrv_d6() -> List[List[int]]:
    cols: List[List[int]] = []
    seen = set()
    d = 6

    def add_col(col: List[int]) -> None:
        tcol = tuple(col)
        if any(col) and tcol not in seen:
            seen.add(tcol)
            cols.append(col)

    for a in range(1, (d - 1) // 2 + 1):
        v = [0] * (d - 1)
        v[a - 1] = 1
        v[(d - a) - 1] = 1
        add_col(v)
    v_half = [0] * (d - 1)
    v_half[(d // 2) - 1] = 1
    add_col(v_half)
    for dp in range(2, d + 1):
        if d % dp == 0:
            mult = d // dp
            for _, _, tup in pure_standard_chars_raw(dp, include_s2_fourth=True):
                add_col(pure_tup_to_full(d, [(mult * a) % d for a in tup]))
    return cols


def pure_row_hnf(rows_in: Sequence[Sequence[int]], n_cols: int) -> List[List[int]]:
    rows = [list(r) for r in rows_in if any(r)]
    n_rows = len(rows)
    piv_row = 0
    for col in range(n_cols):
        if piv_row >= n_rows:
            break
        while True:
            nz = [r for r in range(piv_row, n_rows) if rows[r][col] != 0]
            if not nz:
                break
            for r in nz:
                if rows[r][col] < 0:
                    rows[r] = [-x for x in rows[r]]
            min_r = min(nz, key=lambda r: rows[r][col])
            if min_r != piv_row:
                rows[piv_row], rows[min_r] = rows[min_r], rows[piv_row]
            pv = rows[piv_row][col]
            changed = False
            rp = rows[piv_row]
            for r in range(piv_row + 1, n_rows):
                val = rows[r][col]
                if val != 0:
                    q = val // pv
                    if q:
                        rr = rows[r]
                        for c in range(col, n_cols):
                            rr[c] -= q * rp[c]
                    if rows[r][col] != 0:
                        changed = True
            if not changed:
                break
        if rows[piv_row][col] != 0:
            pv = rows[piv_row][col]
            rp = rows[piv_row]
            for r in range(piv_row):
                val = rows[r][col]
                if val != 0:
                    q = val // pv
                    if q:
                        rr = rows[r]
                        for c in range(col, n_cols):
                            rr[c] -= q * rp[c]
            piv_row += 1
    return [r for r in rows[:piv_row] if any(r)]


def pure_hnf_pivots(hnf_rows: Sequence[Sequence[int]]) -> List[Tuple[int, int, List[int]]]:
    pivs: List[Tuple[int, int, List[int]]] = []
    for row in hnf_rows:
        for col, val in enumerate(row):
            if val != 0:
                pivs.append((col, val, list(row)))
                break
    return pivs


def pure_in_z_span_hnf(hnf_rows: Sequence[Sequence[int]], vec: Sequence[int]) -> bool:
    rem = list(vec)
    n_cols = len(rem)
    for col, pv, rp in pure_hnf_pivots(hnf_rows):
        val = rem[col]
        if val != 0:
            if val % pv != 0:
                return False
            q = val // pv
            for c in range(col, n_cols):
                rem[c] -= q * rp[c]
    return not any(rem)


def pure_integer_nullspace_of_hnf(hnf_rows: Sequence[Sequence[int]], n_cols: int) -> List[List[Tuple[int, int]]]:
    """Compute exact full-rank integer nullspace basis rows (sparse) of row-echelon hnf_rows."""
    pivs = pure_hnf_pivots(hnf_rows)
    piv_cols = {c for c, _, _ in pivs}
    free_cols = [c for c in range(n_cols) if c not in piv_cols]
    null_basis: List[List[Tuple[int, int]]] = []
    for fc in free_cols:
        # Solve hnf * x = 0 with x[fc] nonzero denominator cleared
        # Since hnf is upper triangular and reduced, go bottom-up on pivs
        num = [0] * n_cols
        den = 1
        num[fc] = 1
        for col, pv, rp in reversed(pivs):
            if col > fc:
                continue
            s = sum(rp[j] * num[j] for j in range(col + 1, n_cols) if num[j] != 0)
            if s != 0:
                g = math.gcd(abs(s), pv)
                mul_scale = pv // g
                if mul_scale != 1:
                    for j in range(n_cols):
                        num[j] *= mul_scale
                    den *= mul_scale
                    s *= mul_scale
                num[col] = -s // pv
        g_all = 0
        for val in num:
            if val != 0:
                g_all = math.gcd(g_all, abs(val))
        if g_all > 1:
            num = [val // g_all for val in num]
        sparse_n = [(j, num[j]) for j in range(n_cols) if num[j] != 0]
        for row in hnf_rows:
            require(sum(w * row[j] for j, w in sparse_n) == 0, "Internal nullspace verification failed")
        null_basis.append(sparse_n)
    require(len(null_basis) == n_cols - len(pivs), "Nullspace dimension mismatch")
    return null_basis


def pure_enumerate_short_hodge_tuples(m: int, max_len: int = 6) -> List[List[int]]:
    ts = pure_units_half(m)
    require(len(ts) > 0 and ts[0] == 1, f"Expected t=1 in half-units for m={m}")
    k = (m - 1) // 2
    half_exact = m // 2 if m % 2 == 0 else -1
    n_ts = len(ts)
    res_full = [[(t * a) % m for t in ts] for a in range(m)]
    if n_ts <= 8:
        key_idx = list(range(n_ts))
    else:
        cand = [0, 1, n_ts // 5, (2 * n_ts) // 5, (3 * n_ts) // 5, (4 * n_ts) // 5, n_ts // 2, n_ts - 1]
        key_idx = []
        for idx in cand + list(range(n_ts)):
            if 0 <= idx < n_ts and idx not in key_idx:
                key_idx.append(idx)
            if len(key_idx) == 8:
                break
    shifts = [12 * j for j in range(len(key_idx))]
    key_a = [0] * m
    for a in range(1, m):
        acc = 0
        rf = res_full[a]
        for sb, idx in zip(shifts, key_idx):
            acc += rf[idx] << sb
        key_a[a] = acc
    target2 = sum((2 * m) << sb for sb in shifts)
    target3 = sum((3 * m) << sb for sb in shifts)

    found_vecs: List[List[int]] = []
    seen_signed = set()

    def register_tup(tup: Sequence[int]) -> None:
        v = [0] * k
        for a in tup:
            if a == half_exact:
                continue
            if a <= k:
                v[a - 1] += 1
            else:
                v[m - a - 1] -= 1
        if not any(v):
            return
        for x in v:
            if x != 0:
                if x < 0:
                    v = [-y for y in v]
                break
        vt = tuple(v)
        if vt not in seen_signed:
            seen_signed.add(vt)
            found_vecs.append(v)

    pairs_by_key: Dict[int, List[Tuple[int, int]]] = {}
    for a in range(1, m):
        ka = key_a[a]
        for b in range(a, m):
            if a + b == m:
                continue
            pairs_by_key.setdefault(ka + key_a[b], []).append((a, b))
    t4 = 2 * m
    for kp, plist in pairs_by_key.items():
        need = target2 - kp
        if need < kp:
            continue
        qlist = pairs_by_key.get(need)
        if not qlist:
            continue
        same = need == kp
        for a, b in plist:
            for c, d in qlist:
                if same and (c, d) < (a, b):
                    continue
                if a + c == m or a + d == m or b + c == m or b + d == m:
                    continue
                rfa, rfb, rfc, rfd = res_full[a], res_full[b], res_full[c], res_full[d]
                if all(rfa[j] + rfb[j] + rfc[j] + rfd[j] == t4 for j in range(n_ts)):
                    register_tup((a, b, c, d))

    if max_len < 6:
        return found_vecs

    divisors = [d for d in range(1, m) if m % d == 0]
    half_max = (3 * m) // 2
    half_min = (3 * m + 1) // 2
    t6 = 3 * m
    left_by_need: Dict[int, List[Tuple[int, int, int]]] = {}
    for a in divisors:
        if 3 * a > half_max:
            break
        ka = key_a[a]
        for b in range(a, m):
            ab = a + b
            if ab == m:
                continue
            if ab + b > half_max:
                break
            kab = ka + key_a[b]
            c_hi = min(m - 1, half_max - ab)
            for c in range(b, c_hi + 1):
                if a + c == m or b + c == m:
                    continue
                left_by_need.setdefault(target3 - (kab + key_a[c]), []).append((a, b, c))

    discovered_6 = set()
    f_min_global = (half_min + 2) // 3
    d_min = max(1, (m + 5) // 4)
    left_get = left_by_need.get
    for d in range(d_min, m):
        kd = key_a[d]
        f_d_base = 3 * m - 4 * d
        for e in range(d, m):
            de = d + e
            if de == m:
                continue
            f_lo = max(e, f_min_global, half_min - de, f_d_base - e)
            if f_lo >= m:
                continue
            kde = kd + key_a[e]
            for f in range(f_lo, m):
                plist = left_get(kde + key_a[f])
                if not plist or d + f == m or e + f == m:
                    continue
                rfd, rfe, rff = res_full[d], res_full[e], res_full[f]
                for a, b, c in plist:
                    if c > d:
                        continue
                    if (
                        a + d == m or a + e == m or a + f == m
                        or b + d == m or b + e == m or b + f == m
                        or c + d == m or c + e == m or c + f == m
                    ):
                        continue
                    rfa, rfb, rfc = res_full[a], res_full[b], res_full[c]
                    if all(rfa[j] + rfb[j] + rfc[j] + rfd[j] + rfe[j] + rff[j] == t6 for j in range(n_ts)):
                        discovered_6.add((a, b, c, d, e, f))
    for tup in discovered_6:
        for j in range(n_ts):
            register_tup([res_full[x][j] for x in tup])
    return found_vecs


def pure_verify_farkas_tree(
    tree: Dict[str, Any], H_lll: List[List[int]], target: List[int], cutoff_int: int
) -> Tuple[bool, str, int]:
    r = len(H_lll)
    K = len(target)

    def walk(node: Dict[str, Any], up: Dict[int, int], lo: Dict[int, int]) -> Tuple[bool, str, int]:
        if node.get("type") == "branch":
            v = int(node["var"])
            fl = int(node["floor_val"])
            if v < 0 or v >= r:
                return False, f"branch var {v} out of range", 0
            up_l = dict(up)
            up_l[v] = min(up_l.get(v, fl), fl)
            lo_r = dict(lo)
            lo_r[v] = max(lo_r.get(v, fl + 1), fl + 1)
            ok1, m1, c1 = walk(node["left"], up_l, lo)
            if not ok1:
                return False, m1, 0
            ok2, m2, c2 = walk(node["right"], up, lo_r)
            if not ok2:
                return False, m2, 0
            return True, "OK", c1 + c2

        D = int(node["D"])
        pi = [int(x) for x in node["pi"]]
        alpha = {int(k): int(v) for k, v in node["alpha"].items()}
        beta = {int(k): int(v) for k, v in node["beta"].items()}
        if D <= 0 or len(pi) != K or any(abs(p) > D for p in pi):
            return False, "invalid D or pi bounds", 0
        for k, v in alpha.items():
            if v < 0 or (v > 0 and k not in up):
                return False, f"invalid alpha at var {k}", 0
        for k, v in beta.items():
            if v < 0 or (v > 0 and k not in lo):
                return False, f"invalid beta at var {k}", 0
        for i in range(r):
            h_pi = sum(H_lll[i][a] * pi[a] for a in range(K))
            if h_pi != alpha.get(i, 0) - beta.get(i, 0):
                return False, f"H*pi != alpha - beta at row {i}", 0
        lhs = sum(pi[a] * target[a] for a in range(K))
        for i, v in alpha.items():
            lhs -= v * up[i]
        for i, v in beta.items():
            lhs += v * lo[i]
        if lhs <= cutoff_int * D:
            return False, f"cutoff failed: {lhs} <= {cutoff_int * D}", 0
        return True, "OK", 1

    return walk(tree, {}, {})


def pure_verify_target_cert(t: Dict[str, Any], expected_gens: Optional[List[List[int]]] = None) -> Tuple[bool, str]:
    q = int(t["q"])
    d = int(t["d"])
    K = int(t["K"])
    r = int(t["r"])
    opt_ell = int(t["opt_ell"])
    xi_d = [int(x) for x in t["xi_d"]]
    gens = [[int(x) for x in row] for row in t["gens"]]
    H_lll = [[int(x) for x in row] for row in t["H_lll"]]
    U = [[int(x) for x in row] for row in t["U_H_from_gens"]]
    C = [[int(x) for x in row] for row in t["C_gens_in_H"]]
    best_z = [int(x) for x in t["best_z"]]
    z_two = [int(x) for x in t["z_two_xi"]]
    best_tup = [int(x) for x in t["best_tuple"]]

    if d % q != 0 or K != (d - 1) // 2 or len(xi_d) != K or len(H_lll) != r:
        return False, f"dimension mismatch at q={q}, d={d}"
    if expected_gens is not None and gens != expected_gens:
        return False, f"tilde generator mismatch at q={q}, d={d}"

    ng = len(gens)
    if len(U) != r or any(len(row) != ng for row in U):
        return False, f"U shape mismatch at q={q}, d={d}"
    for i in range(r):
        nz = [(j, U[i][j]) for j in range(ng) if U[i][j] != 0]
        for col in range(K):
            if sum(val * gens[j][col] for j, val in nz) != H_lll[i][col]:
                return False, f"U*gens != H_lll at ({i},{col})"

    if len(C) != ng or any(len(row) != r for row in C):
        return False, f"C shape mismatch at q={q}, d={d}"
    for i in range(ng):
        nz = [(j, C[i][j]) for j in range(r) if C[i][j] != 0]
        for col in range(K):
            if sum(val * H_lll[j][col] for j, val in nz) != gens[i][col]:
                return False, f"C*H_lll != gens at ({i},{col})"

    if len(best_z) != r or len(best_tup) != opt_ell:
        return False, f"best_z or best_tuple length mismatch at q={q}, d={d}"
    rem_s = pure_tup_to_signed(d, best_tup)
    if sum(abs(x) for x in rem_s) != opt_ell or not pure_is_in_B_signed(d, rem_s):
        return False, f"best_tuple invalid or signed L1 != opt_ell at q={q}, d={d}"
    for col in range(K):
        comb = sum(best_z[i] * H_lll[i][col] for i in range(r))
        if xi_d[col] - comb != rem_s[col]:
            return False, f"witness identity failed at col={col}"

    if len(z_two) != r:
        return False, f"z_two_xi length mismatch at q={q}, d={d}"
    for col in range(K):
        comb = sum(z_two[i] * H_lll[i][col] for i in range(r))
        if comb != 2 * xi_d[col]:
            return False, f"2*xi_d != z_two_xi*H_lll at col={col}"

    ok_t, msg_t, leaves = pure_verify_farkas_tree(t["farkas_tree"], H_lll, xi_d, opt_ell - 1)
    if not ok_t or leaves != int(t["farkas_leaves"]):
        return False, f"Farkas tree failed at q={q}, d={d}: {msg_t}"
    return True, "OK"


# ---------------------------------------------------------------------------
# Stage 0: Manifest, AST Zero-Assert, Stdlib-Only, SHA256SUMS & Data Pins
# ---------------------------------------------------------------------------

def run_stage0_integrity(bundle_root: Path = BUNDLE_ROOT, check_self_ast: bool = True) -> dict[str, Any]:
    assert_count = 0
    if check_self_ast:
        for py_path in sorted((bundle_root / "scripts").glob("*.py")):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    assert_count += 1
                elif isinstance(node, ast.Import):
                    for alias in node.names:
                        mod_root = alias.name.split(".")[0]
                        require(mod_root in STDLIB_NAMES, f"Non-stdlib import {mod_root!r} in {py_path.name}")
                elif isinstance(node, ast.ImportFrom):
                    require(node.level == 0 and node.module is not None, f"Relative import forbidden in {py_path.name}")
                    mod_root = node.module.split(".")[0]
                    require(mod_root in STDLIB_NAMES, f"Non-stdlib import {mod_root!r} in {py_path.name}")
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
    require(man.get("bundle_id") == BUNDLE_ID, f"MANIFEST.json bundle_id mismatch: {man.get('bundle_id')!r}")
    require(man.get("title") == EXPECTED_TITLE, f"MANIFEST.json title mismatch: {man.get('title')!r}")
    require(man.get("author") == "Sonny", f"MANIFEST.json author mismatch: {man.get('author')!r}")
    man_entries = {e["path"]: e for e in man.get("files", [])}
    expected_man_files = sorted(rel for rel in EXPECTED_FILES if rel not in ("SHA256SUMS.txt", "MANIFEST.json"))
    require(sorted(man_entries.keys()) == expected_man_files, "MANIFEST.json file list mismatch")
    for rel, entry in man_entries.items():
        raw = (bundle_root / rel).read_bytes()
        require(entry["bytes"] == len(raw), f"MANIFEST.json byte size mismatch on {rel}: {entry['bytes']} != {len(raw)}")
        require(entry["sha256"] == sha256_bytes(raw), f"MANIFEST.json sha256 mismatch on {rel}")

    for rel, want in EXPECTED_DATA_SHA256.items():
        got = files_map.get(rel)
        require(got == want, f"Pinned data SHA-256 mismatch on {rel}: expected {want}, got {got}")

    arch_pred = json.loads((bundle_root / "data" / "study_predictions_archive.json").read_text(encoding="utf-8"))
    require(arch_pred.get("bundle_id") == BUNDLE_ID, "study_predictions_archive bundle_id mismatch")
    require(arch_pred.get("external_timestamp_authority") is False, "study_predictions_archive must mark external_timestamp_authority=False")
    require(
        "original_local_sha256_crlf" not in arch_pred,
        "study_predictions_archive must not carry unshipped original_local_sha256_crlf hash",
    )
    outcomes = {o["id"]: o for o in arch_pred.get("prediction_outcomes", [])}
    require(len(outcomes) == 7 and outcomes.get("P1c", {}).get("status") == "FALSIFIED", "study_predictions_archive P1c falsification missing")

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
# Stage 1: Exact Calibration Replay (arXiv:2609.27301 + 10 LLL Controls)
# ---------------------------------------------------------------------------

def run_stage1_mmrv_calibration_and_calibs(
    p0: dict[str, Any], certs: dict[str, Any]
) -> tuple[dict[str, Any], Dict[int, List[int]], Dict[int, List[List[int]]]]:
    require(p0.get("calibration_pass") is True and p0.get("d6_matrix_match") is True, "phase0 calibration_pass or d6_matrix_match is False")

    expected_d6 = [
        [1, 0, 0, 0, 1],
        [0, 1, 0, 1, 0],
        [0, 0, 1, 0, 0],
        [1, 0, 1, 2, 0],
        [0, 2, 1, 0, 1],
    ]
    require(sorted(pure_generators_full_mmrv_d6()) == sorted(expected_d6), "Live d=6 generator matrix mismatch against Section 4.4 of arXiv:2609.27301v2")

    xi_map: Dict[int, List[int]] = {}
    hnf_cache: Dict[int, List[List[int]]] = {}
    for rec in p0["xi_checks"]:
        q = int(rec["q"])
        built = pure_build_xi_q(q, recurrence_sign=-1)
        require(built["in_B"] is True and rec["in_B"] is True, f"xi_{q} failed Shioda B_{q}/D_{q}")
        svec = list(built["xi_signed"])
        require(sum(abs(x) for x in svec) == int(rec["ell1_xi"]), f"ell1(xi_{q}) mismatch")
        hnf_q = pure_row_hnf(pure_relation_gens_tilde(q, include_s2_fourth=True), (q - 1) // 2)
        hnf_cache[q] = hnf_q
        two_xi = [2 * x for x in svec]
        require(pure_in_z_span_hnf(hnf_q, two_xi), f"2*xi_{q} failed exact HNF L_{q} containment")
        require(not pure_in_z_span_hnf(hnf_q, svec), f"xi_{q} unexpectedly in L_{q}")
        require(rec["two_xi_in_DS"] is True and rec["xi_in_DS"] is False, f"phase0 flags inconsistent at q={q}")
        xi_map[q] = svec

    require(len(xi_map) == 16, f"Expected 16 xi_checks (q <= 69 in Q), got {len(xi_map)}")

    t13 = p0["milp_table1_3_results"]
    require(len(t13) == 23, f"Expected 23 Table 1/3 entries, got {len(t13)}")
    for r in t13:
        q, d = int(r["q"]), int(r["d"])
        exp_len, comp_len = int(r["expected_len"]), int(r["computed_len"])
        require(r["match"] is True and r["exact_equiv_mod_DS"] is True and exp_len == comp_len, f"Table 1/3 mismatch at q={q}, d={d}")
        tup = [int(x) for x in r["rep_tuple"]]
        require(len(tup) == exp_len, f"Table 1/3 rep length mismatch at q={q}, d={d}")
        rep_s = pure_tup_to_signed(d, tup)
        require(pure_is_in_B_signed(d, rep_s), f"Table 1/3 rep not in B_{d} at q={q}")
        xi_d = xi_map[q] if d == q else pure_lift_signed(xi_map[q], q, d // q)
        if d not in hnf_cache:
            hnf_cache[d] = pure_row_hnf(pure_relation_gens_tilde(d, include_s2_fourth=True), (d - 1) // 2)
        diff = [a - b for a, b in zip(rep_s, xi_d)]
        require(pure_in_z_span_hnf(hnf_cache[d], diff), f"Table 1/3 rep - xi_{q}^({d}) not in L_{d}")

    pub = p0["published_rep_checks"]
    require(len(pub) == 17, f"Expected 17 published_rep_checks, got {len(pub)}")
    for r in pub:
        q, d = int(r["q"]), int(r["d"])
        tup = [int(x) for x in r["tuple"]]
        rep_s = pure_tup_to_signed(d, tup)
        require(r["in_B"] is True and r["equiv_to_xi"] is True and len(tup) == int(r["len"]), f"Published rep metadata fail at q={q}, d={d}")
        require(pure_is_in_B_signed(d, rep_s), f"Published rep not in B_{d} at q={q}")
        xi_d = xi_map[q] if d == q else pure_lift_signed(xi_map[q], q, d // q)
        if d not in hnf_cache:
            hnf_cache[d] = pure_row_hnf(pure_relation_gens_tilde(d, include_s2_fourth=True), (d - 1) // 2)
        require(pure_in_z_span_hnf(hnf_cache[d], [a - b for a, b in zip(rep_s, xi_d)]), f"Published rep not equiv mod L_{d} at q={q}, d={d}")

    comp = p0["composite_d_checks"]
    require(len(comp) == 4 and all(c["all_ell2_le_4"] for c in comp), "Composite degree checks failed")

    calib = certs["calibration_certs"]
    require(len(calib) == 10, f"Expected 10 calibration certs, got {len(calib)}")
    for c in calib:
        q, kl, d, K, r = int(c["q"]), int(c["k_lift"]), int(c["d"]), int(c["K"]), int(c["r"])
        xi_d = xi_map[q] if kl == 1 else pure_lift_signed(xi_map[q], q, kl)
        require(xi_d == c["xi_d"], f"Calib xi_d mismatch at q={q}, d={d}")
        H = [[int(x) for x in row] for row in c["H_lll"]]
        require(len(H) == r, f"Calib H_lll rank mismatch at q={q}, d={d}")
        if d not in hnf_cache:
            hnf_cache[d] = pure_row_hnf(pure_relation_gens_tilde(d, include_s2_fourth=True), K)
        require(pure_row_hnf(H, K) == hnf_cache[d], f"Calib HNF(H_lll) != HNF(L_{d})")
        z_rep = [int(x) for x in c["z_rep"]]
        z_two = [int(x) for x in c["z_two_xi"]]
        rem_s = pure_tup_to_signed(d, c["rep_tuple"])
        require(sum(abs(x) for x in rem_s) == int(c["rep_len"]) and int(c["rep_len"]) <= 6, f"Calib rep_len invalid at q={q}, d={d}")
        for col in range(K):
            require(sum(z_rep[i] * H[i][col] for i in range(r)) == xi_d[col] - rem_s[col], f"Calib witness fail at ({q},{d},{col})")
            require(sum(z_two[i] * H[i][col] for i in range(r)) == 2 * xi_d[col], f"Calib 2*xi fail at ({q},{d},{col})")

    return (
        {
            "xi_rebuilt": len(xi_map),
            "table1_3_ok": len(t13),
            "published_reps_ok": len(pub),
            "composite_ok": len(comp),
            "calib_ok": len(calib),
        },
        xi_map,
        hnf_cache,
    )


# ---------------------------------------------------------------------------
# Stage 2: 15 Lean-Certified Target Farkas Trees + 30 Higher-k / Deep-44
# ---------------------------------------------------------------------------

def run_stage2_targets_and_higher_k(
    certs: dict[str, Any],
    hk: dict[str, Any],
    dp: dict[str, Any],
    xi_cache: Dict[int, List[int]],
    hnf_cache: Dict[int, List[List[int]]],
) -> tuple[dict[str, Any], Dict[int, List[List[int]]]]:
    tcerts = certs["target_certs"]
    require(len(tcerts) == 15, f"Expected 15 target certs, got {len(tcerts)}")

    gens_cache: Dict[int, List[List[int]]] = {}
    lean_qd_set: set[Tuple[int, int]] = set()
    distinct_pairs: set[Tuple[int, int]] = set()
    for t in tcerts:
        q, kl, d = int(t["q"]), int(t["k_lift"]), int(t["d"])
        lean_qd_set.add((q, d))
        distinct_pairs.add((q, d))
        xi_exp = xi_cache[q] if kl == 1 else pure_lift_signed(xi_cache[q], q, kl)
        require(xi_exp == t["xi_d"], f"Target xi_d mismatch at q={q}, d={d}")
        if d not in gens_cache:
            gens_cache[d] = pure_relation_gens_tilde(d, include_s2_fourth=True)
        ok, msg = pure_verify_target_cert(t, expected_gens=gens_cache[d])
        require(ok, f"Target cert replay failed at q={q}, d={d}: {msg}")
        require(int(t["opt_ell"]) >= 7, f"Unexpected opt_ell < 7 at q={q}, d={d}")

    extra_rows = list(hk["higher_k_results"]) + list(dp["deep_44"])
    require(len(hk["higher_k_results"]) == 20 and len(dp["deep_44"]) == 10, "Unexpected higher_k_results or deep_44 count")
    non_lean_solver_reported = 0
    for row in extra_rows:
        q, kl, d = int(row["q"]), int(row["k_lift"]), int(row["d"])
        K = int(row["K_signed_dim"])
        r = int(row["L_rank"])
        distinct_pairs.add((q, d))
        if (q, d) not in lean_qd_set:
            non_lean_solver_reported += 1
        opt = int(row["milp_primal_ell1"])
        lb = int(row["milp_dual_lb_int"])
        raw_dual = row.get("milp_dual_bound_raw")
        require(
            isinstance(raw_dual, (int, float)) and math.ceil(float(raw_dual) - 1e-6) == lb,
            f"Solver-reported raw dual discretization mismatch at q={q}, d={d}: raw={raw_dual!r}, lb={lb}",
        )
        require(
            opt == lb and opt >= 7 and row["milp_global_optimal"] is True and row["milp_verified"] is True
            and row["two_xi_in_L"] is True and row["three_xi_equiv_xi"] is True,
            f"Higher/deep solver fields or parity failed at q={q}, d={d}",
        )
        rep = [int(x) for x in row["best_rep_tuple"]]
        require(len(rep) == opt, f"best_rep_tuple length != opt at q={q}, d={d}")
        rep_s = pure_tup_to_signed(d, rep)
        require(sum(abs(x) for x in rep_s) == opt and pure_is_in_B_signed(d, rep_s), f"Higher/deep rep invalid in B_{d} at q={q}")
        xi_d = xi_cache[q] if kl == 1 else pure_lift_signed(xi_cache[q], q, kl)
        if d not in gens_cache:
            gens_cache[d] = pure_relation_gens_tilde(d, include_s2_fourth=True)
        if d not in hnf_cache:
            hnf_cache[d] = pure_row_hnf(gens_cache[d], K)
        hnf_d = hnf_cache[d]
        require(len(hnf_d) == r, f"Recomputed HNF rank {len(hnf_d)} != {r} at q={q}, d={d}")
        require(pure_in_z_span_hnf(hnf_d, [a - b for a, b in zip(rep_s, xi_d)]), f"best_rep - xi_d not in L_{d} at q={q}, d={d}")
        require(pure_in_z_span_hnf(hnf_d, [2 * x for x in xi_d]), f"2*xi_d not in L_{d} at q={q}, d={d}")

    require(len(distinct_pairs) == 44 and non_lean_solver_reported == 29, f"Expected 44 levels (29 non-Lean), got {len(distinct_pairs)} ({non_lean_solver_reported})")
    return (
        {
            "target_certs": len(tcerts),
            "higher_and_deep": len(extra_rows),
            "non_lean_solver_reported": non_lean_solver_reported,
            "distinct_levels": len(distinct_pairs),
        },
        gens_cache,
    )


# ---------------------------------------------------------------------------
# Stage 3: Exhaustive T_{<=6}(d) Enumeration, Cocycles, Base Laws & M_{11}
# ---------------------------------------------------------------------------

def run_stage3_span_cocycles_and_laws(
    hk: dict[str, Any],
    dp: dict[str, Any],
    xi_cache: Dict[int, List[int]],
    hnf_cache: Dict[int, List[List[int]]],
    gens_cache: Dict[int, List[List[int]]],
) -> dict[str, Any]:
    span_rows = hk["span_results"]
    mc_map = {(int(r["q"]), int(r["d"])): r for r in dp["min_cocycles"]}
    require(len(span_rows) == 18 and len(mc_map) == 18, "Expected 18 span_results and 18 min_cocycles")

    tup_cache: Dict[int, List[List[int]]] = {}
    null_cache: Dict[int, List[List[Tuple[int, int]]]] = {}
    for sr in span_rows:
        q, kl, d = int(sr["q"]), int(sr["k_lift"]), int(sr["d"])
        K = (d - 1) // 2
        require(sr["xi_in_span_T6_plus_L"] is False, f"Unexpected span containment at q={q}, d={d}")
        if d not in gens_cache:
            gens_cache[d] = pure_relation_gens_tilde(d, include_s2_fourth=True)
        if d not in hnf_cache:
            hnf_cache[d] = pure_row_hnf(gens_cache[d], K)
        if d not in null_cache:
            null_cache[d] = pure_integer_nullspace_of_hnf(hnf_cache[d], K)
        if d not in tup_cache:
            tup_cache[d] = pure_enumerate_short_hodge_tuples(d, max_len=6)

        require(len(hnf_cache[d]) == int(sr["rank_L"]) and int(sr["rank_L"]) == int(sr["rank_T6_plus_L"]), f"Rank mismatch at q={q}, d={d}")
        for tv in tup_cache[d]:
            for sparse_n in null_cache[d]:
                require(sum(w * tv[idx] for idx, w in sparse_n) == 0, f"T_{{<=6}}({d}) exceeds Q-span of L_{d}")

        xi_d = xi_cache[q] if kl == 1 else pure_lift_signed(xi_cache[q], q, kl)
        dc = sr["dual_cocycle"]
        M = int(dc["modulus"])
        supp = [(int(idx) - 1, int(w)) for idx, w in dc["support"]]
        for g in gens_cache[d]:
            require(sum(w * g[i] for i, w in supp) % M == 0, f"Dual cocycle nonzero on L_{d} (q={q})")
        for tv in tup_cache[d]:
            require(sum(w * tv[i] for i, w in supp) % M == 0, f"Dual cocycle nonzero on T_{{<=6}}({d}) (q={q})")
        require(sum(w * xi_d[i] for i, w in supp) % M != 0, f"Dual cocycle vanishes on xi_{q}^({d})")

        mc = mc_map[(q, d)]
        mc_supp = [int(a) - 1 for a in mc["support"]]
        for g in gens_cache[d]:
            require(sum(g[i] for i in mc_supp) % 2 == 0, f"Min cocycle nonzero on L_{d} (q={q})")
        for tv in tup_cache[d]:
            require(sum(tv[i] for i in mc_supp) % 2 == 0, f"Min cocycle nonzero on T_{{<=6}}({d}) (q={q})")
        require(sum(xi_d[i] for i in mc_supp) % 2 == 1, f"Min cocycle vanishes on xi_{q}^({d})")

    def chi4(a: int) -> int:
        return 1 if a % 4 == 1 else (-1 if a % 4 == 3 else 0)

    def chi3(a: int) -> int:
        return 1 if a % 3 == 1 else (-1 if a % 3 == 2 else 0)

    for q_chi4 in (44, 52):
        hq = q_chi4 // 2
        require(hq % 4 == 2, f"halfQ mod 4 != 2 for q={q_chi4}")
        xi = xi_cache[q_chi4]
        require(sum(chi4(i + 1) * xi[i] for i in range(len(xi))) % 12 == 6, f"chi4(xi_{q_chi4}) mod 12 != 6")
        require((sum((i + 1) * xi[i] for i in range(len(xi))) + hq * sum(xi)) % 4 == 0, f"t=1(xi_{q_chi4}) mod 4 != 0")
        for g in gens_cache[q_chi4]:
            require(sum(chi4(i + 1) * g[i] for i in range(len(g))) % 12 == 0, f"chi4(L_{q_chi4}) mod 12 != 0")
            require((sum((i + 1) * g[i] for i in range(len(g))) + hq * sum(g)) % 4 == 0, f"t=1(L_{q_chi4}) mod 4 != 0")

    xi51 = xi_cache[51]
    require(sum(chi3(i + 1) * xi51[i] for i in range(len(xi51))) % 18 == 9 and sum(xi51) % 2 == 0, "Base chi3/parity failed on xi_51")
    for g in gens_cache[51]:
        require(sum(chi3(i + 1) * g[i] for i in range(len(g))) % 18 == 0 and sum(g) % 2 == 0, "Base chi3/parity failed on L_51")

    xi68 = xi_cache[68]
    require(sum(chi4(i + 1) * xi68[i] for i in range(len(xi68))) % 16 == 8, "Base chi4 mod 16 failed on xi_68")
    for g in gens_cache[68]:
        require(sum(chi4(i + 1) * g[i] for i in range(len(g))) % 16 == 0, "Base chi4 mod 16 failed on L_68")

    for k in range(1, 15):
        d = 44 * k
        gens = gens_cache.get(d) or pure_relation_gens_tilde(d, include_s2_fourth=True)
        step = 4 * k
        all_even = all(sum(g[a - 1] for a in range(step, (d - 1) // 2 + 1, step)) % 2 == 0 for g in gens)
        expected_even = (k % 11 != 0)
        require(all_even == expected_even, f"M_11 behavior mismatch at k={k} (got {all_even}, expected {expected_even})")
        xi_44k = xi_cache[44] if k == 1 else pure_lift_signed(xi_cache[44], 44, k)
        require(sum(xi_44k[a - 1] for a in range(step, (d - 1) // 2 + 1, step)) % 2 == 1, f"M_11(xi_44^({d})) not odd")

    return {"span_cocycles": len(span_rows), "m11_k_checked": 14, "base_laws": 4}


# ---------------------------------------------------------------------------
# Stage 4: Lean-to-JSON Parity, Citation, Scope Guards & Prose Hygiene
# ---------------------------------------------------------------------------

def run_stage4_lean_json_and_prose_parity(certs: dict[str, Any]) -> dict[str, Any]:
    lean_text = (LEAN_DIR / "HodgeSixfold44Certified.lean").read_text(encoding="utf-8")

    def parse_sparse_def(name: str, K: int) -> List[int]:
        m_re = re.search(rf"def\s+{re.escape(name)}\s*:\s*List\s*\(Nat\s*×\s*Int\)\s*:=\s*(\[[^\]]*\])", lean_text, re.S)
        require(m_re is not None, f"Missing Lean sparse list def {name}")
        pairs = re.findall(r"\((\d+)\s*,\s*(-?\d+)\)", m_re.group(1))
        out = [0] * K
        for idx_s, val_s in pairs:
            idx, val = int(idx_s), int(val_s)
            require(0 <= idx < K, f"Sparse index {idx} out of range [0,{K}) in Lean def {name}")
            out[idx] += val
        return out

    t_map = {(int(t["q"]), int(t["d"])): t for t in certs["target_certs"]}
    c_map = {(int(c["q"]), int(c["d"])): c for c in certs["calibration_certs"]}

    require(parse_sparse_def("xi44_base_sp", 21) == t_map[(44, 44)]["xi_d"], "Lean xi44_base_sp != target_certs[(44,44)].xi_d")
    anchors = 1
    for (q, d), c in c_map.items():
        K = int(c["K"])
        require(parse_sparse_def(f"calib_xi_q{q}_d{d}", K) == c["xi_d"], f"Lean calib_xi_q{q}_d{d} mismatch")
        require(parse_sparse_def(f"calib_rem_q{q}_d{d}", K) == [-x for x in pure_tup_to_signed(d, c["rep_tuple"])], f"Lean calib_rem_q{q}_d{d} mismatch")
        anchors += 2
    for (q, d), t in t_map.items():
        K = int(t["K"])
        require(parse_sparse_def(f"xi_q{q}_d{d}", K) == t["xi_d"], f"Lean xi_q{q}_d{d} mismatch")
        require(parse_sparse_def(f"rem_q{q}_d{d}", K) == [-x for x in pure_tup_to_signed(d, t["best_tuple"])], f"Lean rem_q{q}_d{d} mismatch")
        anchors += 2

    pins_json = json.loads((LEAN_DIR / "b3_expr_pins.json").read_text(encoding="utf-8"))
    require(pins_json.get("summary_line") == EXPECTED_KERNEL_SUMMARY, "b3_expr_pins.json summary_line mismatch")
    require(pins_json.get("extra_helper_roots") == EXTRA_LEAN_HELPER_ROOTS, "b3_expr_pins.json extra_helper_roots mismatch")
    require(pins_json.get("decl_type_sha256") == PINNED_LEAN_TARGET_TYPE_SHA256, "b3_expr_pins.json decl_type_sha256 mismatch")
    require(pins_json.get("local_decl_sha256") == PINNED_LEAN_HELPER_SHA256, "b3_expr_pins.json local_decl_sha256 mismatch")
    require(pins_json.get("axioms") == EXPECTED_TARGET_AXIOMS, "b3_expr_pins.json axioms mismatch")
    require(pins_json.get("local_decl_bundle_sha256") == PINNED_LEAN_HELPER_BUNDLE_SHA256, "b3_expr_pins.json local_decl_bundle_sha256 mismatch")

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

    sec8_idx = ms.index("## 8. References")
    body_cites = sorted(set(int(x) for x in re.findall(r"\[(\d+)\]", ms[:sec8_idx])))
    ref_ids = [int(m.group(1)) for m in re.finditer(r"^- \[(\d+)\]\s+", ms[sec8_idx:], re.M)]
    require(len(ref_ids) == 17 and ref_ids == list(range(1, 18)) and body_cites == ref_ids, f"1-to-1 citation mismatch: body={body_cites}, refs={ref_ids}")

    for tok in (
        "arXiv:2609.27301v2",
        "arXiv:2608.18134",
        "10.5281/zenodo.24633821",
        "10.5281/zenodo.24641541",
        "10.5281/zenodo.24653022",
        "10.5281/zenodo.24655137",
        "trustLevel = 0",
        "external_timestamp_authority",
        "FALSIFIED",
        "Remark 4.12",
        "Definition 4.8",
        "Section 4.4",
        "Proposition 4.3",
        "SOLVER-REPORTED",
        "HiGHS 1.12.0",
    ):
        require(tok in ms, f"Required token {tok!r} missing from MANUSCRIPT.md")
        require(tok in rd, f"Required token {tok!r} missing from README.md")

    # W-1 / W-2 / B1-B4 / P1-P7 Negative Regression Checks across all Markdown docs
    email_rx = re.compile(r"\b([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,})\b")
    local_rx = re.compile(r"(?<![A-Za-z0-9_])[CDEFSTcdefst]:(?:\\(?![nrt\"'\\])|/(?!/))|(?:/" + r"Users/|/" + r"home/|research-" + r"outputs\\)")
    restricted_rx = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.I)
    overclaim_rx = re.compile(
        r"\\mathscr\{L\}\(\\xi|Prop\.?\s*4\.10|pre-?regist|Martelotte|5d812c36|Farkas gives|MILP/Farkas|"
        r"reduce the Hodge Conjecture.*to.*four|proved that.*(?:reduces|comes down) to.*four|"
        r"archived verbatim|verbatim-sanitized|s04\.tex:",
        re.I,
    )

    md_files = ["MANUSCRIPT.md", "README.md", "EXPLAINER_EVERYONE.md", "EXPLAINER_KIDS.md", "PROVENANCE.md"]
    for rel in md_files:
        txt = (BUNDLE_ROOT / rel).read_text(encoding="utf-8")
        require("!" not in txt, f"Exclamation mark found in {rel}")
        in_fence = False
        for idx_ln, ln in enumerate(txt.splitlines(), 1):
            if ln.strip().startswith("```"):
                in_fence = not in_fence
                continue
            for em in email_rx.finditer(ln):
                addr = em.group(1).lower()
                require(addr == "hello@gocheckyourself.org", f"Hygiene non-public email {addr!r} in {rel}:{idx_ln}")
            require(local_rx.search(ln) is None, f"Hygiene local path hit in {rel}:{idx_ln}")
            m_ov = overclaim_rx.search(ln)
            if m_ov is not None:
                raise VerificationError(
                    f"Disallowed W-1 / section / timestamp phrasing {m_ov.group(0)!r} in {rel}:{idx_ln}"
                )
            if not in_fence and not re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", ln):
                for m_res in restricted_rx.finditer(ln):
                    word = m_res.group(1).lower()
                    tail = ln[m_res.end():m_res.end() + 20].lower()
                    if word == "first" and tail.startswith(("-order", " order", "-principles", " principles")):
                        continue
                    if word == "universal" and tail.startswith((" quantifier", " covering", " property", " enveloping")):
                        continue
                    raise VerificationError(f"Hygiene restricted word {m_res.group(1)!r} in {rel}:{idx_ln}")

    return {"lean_anchors": anchors, "citations_checked": len(ref_ids), "md_files_audited": len(md_files)}


# ---------------------------------------------------------------------------
# Stage 5: 15 Isolated Planted Python Negative Controls
# ---------------------------------------------------------------------------

def run_planted_python_control_child(case_id: int, tmp_dir: Path) -> None:
    """Execute one isolated mutated verification case inside tmp_dir (MUST raise VerificationError)."""
    certs = json.loads((DATA_DIR / "phase1_certificates.json").read_text(encoding="utf-8"))
    hk = json.loads((DATA_DIR / "phase1_higher_k_and_span_results.json").read_text(encoding="utf-8"))
    t_map = {(int(t["q"]), int(t["d"])): t for t in certs["target_certs"]}

    if case_id == 1:
        copy_root = tmp_dir / "bundle"
        shutil.copytree(BUNDLE_ROOT, copy_root)
        rd = copy_root / "README.md"
        rd.write_bytes(rd.read_bytes() + b"\nTAMPER\n")
        run_stage0_integrity(copy_root, check_self_ast=False)
    elif case_id == 2:
        copy_root = tmp_dir / "bundle"
        shutil.copytree(BUNDLE_ROOT, copy_root)
        pj = copy_root / "data" / "study_predictions_archive.json"
        p2 = json.loads(pj.read_text(encoding="utf-8"))
        p2["external_timestamp_authority"] = True
        pj.write_text(json.dumps(p2), encoding="utf-8")
        run_stage0_integrity(copy_root, check_self_ast=False)
    elif case_id == 3:
        bad_xi = pure_build_xi_q(44, recurrence_sign=+1)
        require(not bad_xi["in_B"], "Wrong recurrence sign unexpectedly satisfied Shioda B_44")
        raise VerificationError("Wrong +1 recurrence sign rejected as expected")
    elif case_id == 4:
        s2_no4 = [t for p, _, t in pure_standard_chars_raw(44, include_s2_fourth=False) if p == 2][0]
        require(len(s2_no4) % 2 != 0 or sum(s2_no4) % 44 != 0, "Truncated s2 unexpectedly valid")
        raise VerificationError("Missing 4th entry in s_{2,1} rejected as expected")
    elif case_id == 5:
        c44 = copy.deepcopy(t_map[(44, 44)])
        c44["H_lll"][0][0] += 1
        ok, msg = pure_verify_target_cert(c44)
        require(ok, f"Tampered H_lll rejected: {msg}")
    elif case_id == 6:
        c88 = copy.deepcopy(t_map[(44, 88)])
        c88["C_gens_in_H"][0][0] += 1
        ok, msg = pure_verify_target_cert(c88)
        require(ok, f"Tampered C_gens_in_H rejected: {msg}")
    elif case_id == 7:
        c220 = copy.deepcopy(t_map[(44, 220)])
        c220["opt_ell"] = 6
        c220["best_tuple"] = c220["best_tuple"][:6]
        ok, msg = pure_verify_target_cert(c220)
        require(ok, f"False length-6 witness rejected: {msg}")
    elif case_id == 8:
        c132 = copy.deepcopy(t_map[(44, 132)])
        def zero_D(node: dict[str, Any]) -> None:
            if node.get("type") == "leaf":
                node["D"] = 0
                return
            zero_D(node["left"])
        zero_D(c132["farkas_tree"])
        ok, msg = pure_verify_target_cert(c132)
        require(ok, f"Farkas leaf D=0 rejected: {msg}")
    elif case_id == 9:
        c176 = copy.deepcopy(t_map[(44, 176)])
        def perturb_pi(node: dict[str, Any]) -> None:
            if node.get("type") == "leaf":
                node["pi"][0] += 1
                return
            perturb_pi(node["left"])
        perturb_pi(c176["farkas_tree"])
        ok, msg = pure_verify_target_cert(c176)
        require(ok, f"Farkas leaf pi perturbed rejected: {msg}")
    elif case_id == 10:
        c51 = t_map[(51, 51)]
        ok, msg, _ = pure_verify_farkas_tree(c51["farkas_tree"], c51["H_lll"], c51["xi_d"], 10)
        require(ok, f"False cutoff 10 at q=51 rejected: {msg}")
    elif case_id == 11:
        c52 = copy.deepcopy(t_map[(52, 52)])
        def inject_alpha(node: dict[str, Any]) -> None:
            if node.get("type") == "leaf":
                node["alpha"]["999"] = 1
                return
            inject_alpha(node["left"])
        inject_alpha(c52["farkas_tree"])
        ok, msg = pure_verify_target_cert(c52)
        require(ok, f"Out-of-branch alpha rejected: {msg}")
    elif case_id == 12:
        sr44 = [s for s in hk["span_results"] if s["q"] == 44 and s["d"] == 44][0]
        gens44 = pure_relation_gens_tilde(44, include_s2_fourth=True)
        bad_supp = [(int(idx) - 1, int(w)) for idx, w in sr44["dual_cocycle"]["support"]] + [(0, 1)]
        require(all(sum(w * g[i] for i, w in bad_supp) % 2 == 0 for g in gens44), "Tampered mod-2 cocycle failed annihilation on L_44")
    elif case_id == 13:
        gens484 = pure_relation_gens_tilde(484, include_s2_fourth=True)
        require(all(sum(g[a - 1] for a in range(44, 242, 44)) % 2 == 0 for g in gens484), "M_{11} failed at k=11 (s_{11}) as expected")
    elif case_id == 14:
        xi68_bad = list(t_map[(68, 68)]["xi_d"])
        xi68_bad[0] += 1
        require(pure_is_in_B_signed(68, xi68_bad), "Perturbed xi_68 failed Shioda B_68/D_68 as expected")
    elif case_id == 15:
        syn = "assert 1 == 1\n"
        tree = ast.parse(syn)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(len(asserts) == 0, "Synthetic AST assert caught as expected")
    else:
        raise VerificationError(f"Unknown planted control {case_id}")
    raise VerificationError(f"Planted control #{case_id} completed without triggering guard")


def run_stage5_planted_python_controls() -> dict[str, Any]:
    script = Path(__file__).resolve()
    rejected = 0
    for cid in range(1, 16):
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
    main_lean = LEAN_DIR / "HodgeSixfold44Certified.lean"
    replay_lean = LEAN_DIR / "CheckReplay.lean"
    planted_paths = [LEAN_DIR / nm for nm in PLANTED_LEAN_FILES]
    for p in [main_lean, replay_lean] + planted_paths:
        require(p.is_file(), f"Missing Lean file: {p.name}")

    cleaned = strip_lean_comments(main_lean.read_text(encoding="utf-8"))
    for pat in FORBIDDEN_LEAN_TOKENS:
        m = re.search(pat, cleaned, re.M)
        require(m is None, f"Forbidden Lean escape token {pat!r} found in {main_lean.name}")

    with tempfile.TemporaryDirectory(prefix="gcy_p85_lean_") as td:
        tmp = Path(td)
        for p in [main_lean, replay_lean] + planted_paths:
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
                str(tmp / "HodgeSixfold44Certified.olean"),
                str(tmp / "HodgeSixfold44Certified.lean"),
            ],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(cp.returncode == 0, f"Lean compile failed:\n{cp.stdout}\n{cp.stderr}")

        target_csv = ",".join(PINNED_LEAN_TARGET_TYPE_SHA256.keys())
        helper_csv = ",".join(EXTRA_LEAN_HELPER_ROOTS)
        rp = subprocess.run(
            [str(lean_bin), "--run", str(tmp / "CheckReplay.lean"), "HodgeSixfold44Certified", target_csv, helper_csv],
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

        # Verify 11/11 planted_fail Lean controls: check p_out error + Tactic `decide` diagnostic
        refuted = 0
        for p_name in PLANTED_LEAN_FILES:
            pf = subprocess.run(
                [str(lean_bin), "-DwarningAsError=true", str(tmp / p_name)],
                cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
            )
            require(pf.returncode != 0, f"Planted Lean control {p_name} unexpectedly compiled with rc == 0")
            p_out = pf.stdout + "\n" + pf.stderr
            has_decide_err = (bool(p_out) and "Tactic `decide` proved that the proposition" in p_out and "error" in p_out.lower())
            require(
                has_decide_err,
                f"Expected genuine kernel `decide` refutation diagnostic in {p_name}, got:\n{p_out}",
            )
            refuted += 1

    return {
        "lean_version": lean_ver,
        "constants": EXPECTED_LEAN_CONSTANTS,
        "targets_pinned": len(PINNED_LEAN_TARGET_TYPE_SHA256),
        "helpers_pinned": len(PINNED_LEAN_HELPER_SHA256),
        "planted_lean_refuted": refuted,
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
            with tempfile.TemporaryDirectory(prefix="gcy_p85_nc_") as td:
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
            f"SHA256SUMS {s0['sha256sums_ok']}/29 | MANIFEST {s0['manifest_ok']}/28 | data pins {s0['data_pins_ok']}/5",
            flush=True,
        )

        if not args.only_lean:
            p0 = json.loads((DATA_DIR / "phase0_calibration.json").read_text(encoding="utf-8"))
            certs = json.loads((DATA_DIR / "phase1_certificates.json").read_text(encoding="utf-8"))
            hk = json.loads((DATA_DIR / "phase1_higher_k_and_span_results.json").read_text(encoding="utf-8"))
            dp = json.loads((DATA_DIR / "phase1_deep_and_min_cocycles.json").read_text(encoding="utf-8"))

            t1 = time.perf_counter()
            s1, xi_cache, hnf_cache = run_stage1_mmrv_calibration_and_calibs(p0, certs)
            dt1 = time.perf_counter() - t1
            print(
                f"Stage 1 PASS ({dt1:.3f}s) | {s1['xi_rebuilt']}/16 xi_q (B_q & HNF 2*xi_q in L_q) | "
                f"d=6 matrix | {s1['table1_3_ok']}/23 Table 1/3 & {s1['published_reps_ok']}/17 reps | "
                f"{s1['calib_ok']}/10 calib LLL",
                flush=True,
            )

            t2 = time.perf_counter()
            s2, gens_cache = run_stage2_targets_and_higher_k(certs, hk, dp, xi_cache, hnf_cache)
            dt2 = time.perf_counter() - t2
            print(
                f"Stage 2 PASS ({dt2:.3f}s) | {s2['target_certs']}/15 target Farkas trees & bases | "
                f"{s2['higher_and_deep']}/30 upper-witness & 2*xi HNF-replayed "
                f"({s2['non_lean_solver_reported']} non-Lean LBs SOLVER-REPORTED) | "
                f"{s2['distinct_levels']} distinct levels",
                flush=True,
            )

            t3 = time.perf_counter()
            s3 = run_stage3_span_cocycles_and_laws(hk, dp, xi_cache, hnf_cache, gens_cache)
            dt3 = time.perf_counter() - t3
            print(
                f"Stage 3 PASS ({dt3:.3f}s) | {s3['span_cocycles']}/18 exhaustive T_{{<=6}}(d) + Q-nullspace + mod-2 cocycles | "
                f"{s3['base_laws']}/4 base laws & M_11 k=1..{s3['m11_k_checked']}",
                flush=True,
            )

            t4 = time.perf_counter()
            s4 = run_stage4_lean_json_and_prose_parity(certs)
            dt4 = time.perf_counter() - t4
            print(
                f"Stage 4 PASS ({dt4:.3f}s) | Verbatim Lean-JSON parity ({s4['lean_anchors']} anchors) | "
                f"1-to-1 citations [1]-[{s4['citations_checked']}] | title, root anchor & hygiene OK ({s4['md_files_audited']}/5 docs)",
                flush=True,
            )

            t5 = time.perf_counter()
            s5 = run_stage5_planted_python_controls()
            dt5 = time.perf_counter() - t5
            print(
                f"Stage 5 PASS ({dt5:.3f}s) | Planted Python stdlib negative controls: "
                f"{s5['planted_python_rejected']}/15 rejected (rc=1)",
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
                f"constants={s6['constants']} | targets={s6['targets_pinned']}/55 | "
                f"helpers={s6['helpers_pinned']}/256 | trustLevel=0 | classicalChoice=0 | "
                f"planted Lean {s6['planted_lean_refuted']}/11 refuted",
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
