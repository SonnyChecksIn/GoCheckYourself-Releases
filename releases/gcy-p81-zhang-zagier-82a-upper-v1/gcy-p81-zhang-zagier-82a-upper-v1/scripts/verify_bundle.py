#!/usr/bin/env python3
"""Standalone zero-assert offline verifier for gcy-p81-zhang-zagier-82a-upper-v1.

Verifies the PR-#330-free certified upper bound C_{82a} <= 0.251873024384 < 2518731/10000000
and multi-lattice sixth-polynomial negative search across 7 complete stages:

  - Stage 0: Zero Python AST assert statements, exact bundle manifest (19 files, 3 dirs),
             SHA256SUMS.txt 1-to-1 verification (18/18 sealed payload files), MANIFEST.json
             parity, and exact pinned SHA-256 digests of all 4 data/ JSON files.
  - Stage 1: Zero-install pure-Python 3 stdlib verification (ZERO third-party packages):
             exact structural invariants of data/upper_certificate_zz_lll.json (5 monic deg-112
             denominators, 19 numerators, D = 999,999,952, exact Fraction deg A < D), exact
             pure-stdlib Q[w] coprimality gcd(S_i, R_j) = 1 for all 95/95 pairs, exact pure-stdlib
             unit resultants |Res(R_j, Q_k)| = 1 (k in {1,2,4,5}) and |Res(R_j, Q_3)| via exact
             modular reduction + Bareiss determinant, strict outward-rounding audit of
             data/arb_certification_receipt.json, and Phase 1 multi-lattice ledger audit
             (4/4 positive controls, 125,911 factored vectors, 0 violators).
  - Stage 2: Exact 100% verbatim Lean-to-JSON integer parity across structural-specification tuples
             `(deg, mult, lc)` in zzUpperRecordDens (5 denoms) and `(deg, qNum, qDen, lc)` in
             zzUpperRecordNums (19 nums) (Lean does not embed the 113-entry degree-112 denominator
             coefficient vectors), plus full ascending coefficient lists for polyQ1..polyQ5 and
             polyP1BestD16, input target rationals, and lean/b3_expr_pins.json.
  - Stage 3: Strict title, root cryptographic integrity anchor, numeric, 1-to-1 [1]-[18]
             citation, and hygiene parity across all packaged Markdown files and CITATION.cff.
  - Stage 4: 9/9 isolated planted Python stdlib negative controls strictly rejected with expected
             diagnostics (structural invariants, coprimality, unit resultant, downward receipt UB).
  - Stage 5: Live 384-bit strictly outward-rounded FLINT/Arb certification (lazily imports `flint`
             ONLY inside Stage 5; skipped under --exact-stdlib or --only-lean): proves exact
             irreducibility over Z[w] of all 5 deg-112 denominators, cross-checks 95/95 flint
             coprime pairs and Sylvester resultants, isolates all 1,120 lifted z-roots safely,
             certifies Mahler + 3,302-panel dyadic integral (0 singularity panels) strictly below
             2518731/10000000, asserts every stored bound in data/arb_certification_receipt.json
             strictly outward against the live intervals, and rejects 4/4 Arb planted controls
             (13/13 Python/Arb planted controls total).
  - Stage 6: Standalone zero-Mathlib Lean 4.34.1 B3+/B4+ verification (skipped under --skip-lean):
             strictly fail-closed --lean / LEAN_BIN resolution with PATH prepending, explicit
             `lean --version` check, escape-hatch scan, temp-dir `-DwarningAsError=true` compile
             (0 bytes written inside unpacked bundle), `CheckReplay.lean` kernel replay at
             trustLevel = 0 and classicalChoice = 0 (183 constants, 16/16 pinned DECL_TYPE SHA-256s
             and exact per-theorem axiom sets, 123/123 pinned individual LOCAL_DECL helper SHA-256s
             and bundle SHA-256), and 8/8 individual kernel refutations of planted Lean controls in
             lean/ZhangZagierLLLCertified_planted_fail.lean.

Safe under `python -B -O -I`; 0 Python AST assert statements; writes 0 bytes inside unpacked bundle.
"""

from __future__ import annotations

import argparse
import ast
import copy
import decimal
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

UPPER_CERT_PATH = DATA_DIR / "upper_certificate_zz_lll.json"
RECEIPT_PATH = DATA_DIR / "arb_certification_receipt.json"
PHASE1_LLL_PATH = DATA_DIR / "phase1_deep_lll_results.json"
PHASE1_DIR_PATH = DATA_DIR / "phase1_dirichlet_cvp_results.json"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 183
EXPECTED_LEAN_HELPERS = 123

EXPECTED_TITLE = (
    "PR-#330-Free Certified Upper Bound Below 0.2518731 and Multi-Lattice "
    "Sixth-Polynomial Exclusion Evidence for the Zhang-Zagier Height Essential Minimum"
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
    "data/arb_certification_receipt.json",
    "data/phase1_deep_lll_results.json",
    "data/phase1_dirichlet_cvp_results.json",
    "data/upper_certificate_zz_lll.json",
    "lean/CheckReplay.lean",
    "lean/ZhangZagierLLLCertified.lean",
    "lean/ZhangZagierLLLCertified_planted_fail.lean",
    "lean/b3_expr_pins.json",
    "lean/lean-toolchain",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

EXPECTED_DATA_SHA256: dict[str, str] = {
    "data/arb_certification_receipt.json": "8506500e78fc8204f608a0918616bb31dd2a8931674ea52ae882c632d725b3e1",
    "data/phase1_deep_lll_results.json": "e297c9fc4ab38b5e49cb696ab7c00b97156b7cb6655995aeca6091c9283960c4",
    "data/phase1_dirichlet_cvp_results.json": "0d503099e5cc1281ab7824e416678db644b8ea726ea0f9f77e9baeaf5fa9c854",
    "data/upper_certificate_zz_lll.json": "a4f80e0e935dd7f3445e97d4f21624f595c5aa2e5247a8e896d86d44882d3b65"
}

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    "ZhangZagierLLL.T_sym_conj": "f50c2eecb85f1daf076e03fefc87e39965bcc5751bb0dc89c3c6b1cf8fbe8f01",
    "ZhangZagierLLL.T_sym_one_minus": "369655a895f2659c040ce7365fdfa8c6ad446a6f04a37993fadd28a6e3957a15",
    "ZhangZagierLLL.active_and_runnerup_monic_distinct": "ee1779c206e50c80190c3de95f8bde464c1a79e257d730cd6ca08c64f927d605",
    "ZhangZagierLLL.bezout_M6_Q5_exact": "64995d7ced1155e70ba3a1cc9c2b7fa88582f4e2b90bfea9df4c26464a4d0f5c",
    "ZhangZagierLLL.bezout_Q12_Q4_exact": "115ed6c0ac520936975094f012efd183ddd9fda0c9648903e3aa09b7b6c21344",
    "ZhangZagierLLL.bezout_Q1_Q2_exact": "4fcc5b3e509e57e3e0227f0b8df21cd1857a6a2d99b27bde96b2ce60d640e34f",
    "ZhangZagierLLL.doche_degree_margin": "e244c236642cec6ddc4734a9ff74cf9db50e3fa098eb8d64f3d16bf9a846a51e",
    "ZhangZagierLLL.fundamental_domain_valid": "91b9e1e0615260bbeca517d4ef5800ec2892966bdcf4183f761f87066525ee35",
    "ZhangZagierLLL.nonzero_int_resultant_ge_one": "8575b0ecd615c7f69d147d46124c9f15b1bfb6d5e143836034965097b25eb5bf",
    "ZhangZagierLLL.norm_conj_invariant": "fe458ff639c406e8fc233efda9d8225dbbc7fcb7cb9f835ab0ed6c83af0c2456",
    "ZhangZagierLLL.norm_swap_one_minus": "c88ddd91b281df6a52fbdbe456fc0c9c9fe5029208bfe1fb1bb8e659918a2883",
    "ZhangZagierLLL.qLt_trans": "c5cf372099c59517057f5892bbd85de861fcdf190d05b02b4877fc7df018b816",
    "ZhangZagierLLL.upper_zz_lll_beats_pr330_gcy_p77_pin26": "09f9bbfae5d5ebf8abf43fbca35b34745f284cd6e3ab04bd07cfdb85d4413024",
    "ZhangZagierLLL.upper_zz_lll_degrees_exact": "9f878e4e4a5895c35f3e730c5c78fd707e3a9680e83cd45c463653216efe9190",
    "ZhangZagierLLL.upper_zz_lll_margin_and_bracket_width": "021739f9bea0cb2c08cae28b4a200fd0a6cfec0d4bdd588faaed21c2b8b2617f",
    "ZhangZagierLLL.upper_zz_lll_structural_valid": "0a2a26465b09caf93653f35389c50bc05b3c04412a543caabad5c0b93288d185"
}

EXPECTED_TARGET_AXIOMS: dict[str, str] = {
    "ZhangZagierLLL.T_sym_conj": "propext",
    "ZhangZagierLLL.T_sym_one_minus": "Quot.sound, propext",
    "ZhangZagierLLL.active_and_runnerup_monic_distinct": "propext",
    "ZhangZagierLLL.bezout_M6_Q5_exact": "",
    "ZhangZagierLLL.bezout_Q12_Q4_exact": "",
    "ZhangZagierLLL.bezout_Q1_Q2_exact": "",
    "ZhangZagierLLL.doche_degree_margin": "Quot.sound, propext",
    "ZhangZagierLLL.fundamental_domain_valid": "Quot.sound, propext",
    "ZhangZagierLLL.nonzero_int_resultant_ge_one": "Quot.sound, propext",
    "ZhangZagierLLL.norm_conj_invariant": "propext",
    "ZhangZagierLLL.norm_swap_one_minus": "Quot.sound, propext",
    "ZhangZagierLLL.qLt_trans": "propext",
    "ZhangZagierLLL.upper_zz_lll_beats_pr330_gcy_p77_pin26": "",
    "ZhangZagierLLL.upper_zz_lll_degrees_exact": "",
    "ZhangZagierLLL.upper_zz_lll_margin_and_bracket_width": "",
    "ZhangZagierLLL.upper_zz_lll_structural_valid": ""
}

PINNED_LEAN_HELPER_SHA256: dict[str, str] = {
    "ZhangZagierLLL.ScaledC": "2f078857847418a64e7fc07f3e6013e6fcaa1ce43ef25e17cfd81c6c79b4af06",
    "ZhangZagierLLL.ScaledC._sizeOf_1": "9eab65462ea7f4fb00a4a847825b1597cfe1dcffa4a576e4f676d5877b9f4652",
    "ZhangZagierLLL.ScaledC._sizeOf_inst": "da47e724faf903f5151f1b3d19c13343acc1a9a07ce124f9bd2916763c449ff3",
    "ZhangZagierLLL.ScaledC.casesOn": "d61becdd7a53e7c897ba5b7c4d834107d632ee14151014dd3caa99301aa2ba35",
    "ZhangZagierLLL.ScaledC.ctorIdx": "6f0a4a196f60a43245fd08f858ddddf0675355e636c061a23dea6f76d0f32b81",
    "ZhangZagierLLL.ScaledC.mk": "ab72efe1bb497a29ac1ce44e7a6e6b15704d205dff3c2c3bf7244065e3f80f6f",
    "ZhangZagierLLL.ScaledC.mk._flat_ctor": "fa7387c9541bae70c1b9a59f6f09afd2faf2b9bc46911227064a576010ac0fd1",
    "ZhangZagierLLL.ScaledC.mk.noConfusion": "14e9d98cae8f3445bc3bbd24b9e71a37fb33a1af30d4f3e2657f0319b8b9d36d",
    "ZhangZagierLLL.ScaledC.noConfusion": "b61c7340779365806f842ca5d19de3b756ba880dcac6e48c95cdd54210291697",
    "ZhangZagierLLL.ScaledC.noConfusionType": "f2441da011ec066320838d82f4fe6c9a0e98dc12b50749d593d104da976a3a8a",
    "ZhangZagierLLL.ScaledC.rec": "e2ecb3d819f9689398c964a7197151783cdda6d6b06f31b08b0ad2ae20e16fb9",
    "ZhangZagierLLL.ScaledC.recOn": "638b728562ae535a174da9be2fb8102e6fbed0b8676d8887ba5a4c4a65aebb1e",
    "ZhangZagierLLL.ScaledC.s": "9a5ce7f2e16dab58a12fe45e4a45e483f720f37bf4532232d2b58122cf8c849c",
    "ZhangZagierLLL.ScaledC.x": "86c7d2b8522dda3b3d44cfabbb4a761e82f36c2ed4a74b4d34cc0810e89bb288",
    "ZhangZagierLLL.ScaledC.y": "cc8ed1460803ca0525527722c44a78c5804727e0eb3236d95ecbef985a5a9663",
    "ZhangZagierLLL.Tmap": "ecf8a4cf0a10c46ee1b51cf89647f6772cbb1db61b879f92728392791ac898b4",
    "ZhangZagierLLL.UpperDenSpec": "a9905058cfc6252ae4fce7059de0e0b6deb3dba415af7caa3f363520a3a4e057",
    "ZhangZagierLLL.UpperDenSpec._sizeOf_1": "7ff527844ecc47055c5a21d35141b6e2bf266a32ecbc4ea2935799ba385c92e4",
    "ZhangZagierLLL.UpperDenSpec._sizeOf_inst": "b075a3f567c4553843a5025e6d08725b242fab4d3dcf17d6fcb5e629a7ffac19",
    "ZhangZagierLLL.UpperDenSpec.casesOn": "4f3f0a606e6ed593c9d1348cffe9126fe0b308cc69ebb98c3c758ec98722078b",
    "ZhangZagierLLL.UpperDenSpec.ctorIdx": "31b9a9aab97051f8f45c7af813030d7dbf00a3f7299464527c1e75fc1a0dfea9",
    "ZhangZagierLLL.UpperDenSpec.deg": "689be1e11f42d653983b7313bd0813b7c0112f9e79ca7e359d7d80d6df89bf4a",
    "ZhangZagierLLL.UpperDenSpec.lc": "004bdf6eb7c07dfce1f748bbf2e67f67f6ae062fda32f3fa38f4dc91133ab5fc",
    "ZhangZagierLLL.UpperDenSpec.mk": "d4505d79b87db3ed1ea2bb60fa98398e18c14a4fda6261a7f400da45ffcfaae5",
    "ZhangZagierLLL.UpperDenSpec.mk._flat_ctor": "372ce0ce0e855885fc4f8ade1ae0597aeb2b5b51d51a065c8200a420d841774d",
    "ZhangZagierLLL.UpperDenSpec.mk.noConfusion": "af3c745aceab664766539eeb865a6cbcf2cc66dffa80138841f6101002d9b0c9",
    "ZhangZagierLLL.UpperDenSpec.mult": "5a955efe9faded4159c93d563b04d5d2c6a439936ccfa3f11e9d3fd0a09f62f8",
    "ZhangZagierLLL.UpperDenSpec.noConfusion": "b94dee7eac5fe2a3d0b0fd576b962d04685909c675c05165b83a30d58517b6d3",
    "ZhangZagierLLL.UpperDenSpec.noConfusionType": "417bb78d2436f37a20d0ce9781a931975e8384a0a12acbe2017c9cb43fa40c2c",
    "ZhangZagierLLL.UpperDenSpec.rec": "aac4b62706cef7e271995426beb4ef28ae35baf3748485af61185dec60184cee",
    "ZhangZagierLLL.UpperDenSpec.recOn": "9f4b977ebf105520fa06896b77fe837df9c70991b1c1353ed3ca613314a5f671",
    "ZhangZagierLLL.UpperNumSpec": "68624338e70a336937c74af58c3c847bc0ed18e25a954e47377fc06e0ceca544",
    "ZhangZagierLLL.UpperNumSpec._sizeOf_1": "acdf3eb63647bc04dd2934202adcb7347c4decb1e89d90edd2d0bd6245c90614",
    "ZhangZagierLLL.UpperNumSpec._sizeOf_inst": "e3fadd5d74e9e4cfc0042e3ab8e12bc723b40ec955486c758f055421e8325995",
    "ZhangZagierLLL.UpperNumSpec.casesOn": "7d865aafdc491f43bd6ad8b2fb88368e747ef8bfd0ffc0537582555a9286de59",
    "ZhangZagierLLL.UpperNumSpec.ctorIdx": "90e47d46a65a7fa4ef7e7a180f93f6622de01412fe8f69fbc677836665f23e90",
    "ZhangZagierLLL.UpperNumSpec.deg": "32bc4e1e5f1c52792c989d1b76509dcdcc85a0a6a0a19b47ae1655995902d72a",
    "ZhangZagierLLL.UpperNumSpec.lc": "e1ab89d4a2ba4c7f1585a421c41c408dbae3f6eaec94c7ab976efcfd2fd01274",
    "ZhangZagierLLL.UpperNumSpec.mk": "028e0f55a8d6cbc749f87e03b8d36f79d1a2ed5cad4737d58047422c7444ef47",
    "ZhangZagierLLL.UpperNumSpec.mk._flat_ctor": "3a7c976cd931b9b59f59b325d3605a87269a2c600da00a0b20827f55e4b3a97e",
    "ZhangZagierLLL.UpperNumSpec.mk.noConfusion": "b5f9f35d6c4540805ed1696be9f061a7371d3b3724f6b19c016fc3c3144ef329",
    "ZhangZagierLLL.UpperNumSpec.noConfusion": "2009c8661de7ba2a4624305e19b577eea4ffd0d71200c040be900655c2b016f7",
    "ZhangZagierLLL.UpperNumSpec.noConfusionType": "197dd9c032ab1e54fd082de332d8e98a4555b09b3366887c74b555f1fe98c92e",
    "ZhangZagierLLL.UpperNumSpec.qDen": "a6c96226cdc29055ff969d69af4fdcc96a8360adab42b97ed44811fb4d9b0a09",
    "ZhangZagierLLL.UpperNumSpec.qNum": "d60208532c6c9a829e4c8bf2c3daec7e3fa2944ccc246ccbea4a5b59e7fcfc6b",
    "ZhangZagierLLL.UpperNumSpec.rec": "9c071c21eeb778127c9825590427c32071bd92f6a0f110b768f51cfcce5448e2",
    "ZhangZagierLLL.UpperNumSpec.recOn": "943f4562edac3a8d1dcbd8eae6cef4e0c76939473cb42f2db207500e327507a0",
    "ZhangZagierLLL.allDenMonicPos": "4a6aed50b45a0bdc8e886764082e3a5cb627ab4a02555cbe264a2540334cac02",
    "ZhangZagierLLL.allPairwiseDistinct": "1ea34a41aaf5a40392bf494e597cb42efacb86819e58f22460bd41d5fba93a89",
    "ZhangZagierLLL.allPairwiseDistinct._f": "902f475b57fdee36490245f38487fa1029cfedce8d4ec9627082371c21906ab4",
    "ZhangZagierLLL.allPairwiseDistinct._sunfold": "07c0da6ec1e34c41de11dc264b108ca12869b66cb7c3bce5e4d41ba55425e59b",
    "ZhangZagierLLL.allPairwiseDistinct.match_1": "eae733d01302f073f70fad7eb564da96f207fe820d88c3bafeb2ea04610dc923",
    "ZhangZagierLLL.bezU12": "3f45e005e4168930d34523ae075132f845bad6d6c7e325d31119f94e5e3695d2",
    "ZhangZagierLLL.bezU124": "6e3014c15534ef1f07ac32c3b0cd6365f6f7231dd30c836556a0aa1e99795f8b",
    "ZhangZagierLLL.bezU65": "65dd99e7ed3d88f30b748fd6767b6c3e93de37ec926f30765254b8a67c14b46a",
    "ZhangZagierLLL.bezV12": "ebe827349b98dd9e6c5c33b421262a08d6e995970eb7dd469a4698b4caed13b6",
    "ZhangZagierLLL.bezV124": "3f45e005e4168930d34523ae075132f845bad6d6c7e325d31119f94e5e3695d2",
    "ZhangZagierLLL.bezV65": "51f32c255d688354d1d85c2db46a14b626da3e653a99793c57ef785411b05080",
    "ZhangZagierLLL.conjC": "7fb503d05e7c2104213aafe9c882c1455f61b4986948cdeabe381e7aa5a81367",
    "ZhangZagierLLL.gcyLowerTargetDen": "d96601ff667f971b293d94d22d57ac6fd87b3712233487f4c5d9084d10f4c98d",
    "ZhangZagierLLL.gcyLowerTargetNum": "1987763b25e8a7e82f3a1603bd13e0a5a264a0c029a81ea6b65a993e9e7e0711",
    "ZhangZagierLLL.instDecidableEqScaledC": "5becb1a57c8dc48ef23a6469ad4f6160a5e85949f93daa8030f4016b797e1f23",
    "ZhangZagierLLL.instDecidableEqScaledC.decEq": "e6a1625258c8b26e758eff009693c06aad4499f7500f5bf976c5c379d755f5d9",
    "ZhangZagierLLL.instDecidableEqScaledC.decEq.match_1": "048095e234a180ed002a4af9e6b77936ac41d8c6df76f8644e7725fba469a8ee",
    "ZhangZagierLLL.instDecidableEqUpperDenSpec": "64bd5a454aa4a8c9d3715f905f37737220a4712f9770f7103c5f05fba6701b2b",
    "ZhangZagierLLL.instDecidableEqUpperDenSpec.decEq": "b1c908f1c061d577666bb87e20e71c1d64a60219fea275bb69a2abc3d342fce5",
    "ZhangZagierLLL.instDecidableEqUpperDenSpec.decEq.match_1": "56bfa92be298ed858b50ac054a9a52e26095217bfbc5a56d55a17ba18e45e4b6",
    "ZhangZagierLLL.instDecidableEqUpperNumSpec": "a85ab5cd21dd1642ca5e62d43a5f37ce740a64569b3f43f5c45eeff17fe2e9fe",
    "ZhangZagierLLL.instDecidableEqUpperNumSpec.decEq": "eae87a7d9c246b514c179d8fef9d8b400ea477a682396418de6799e2534b7e3c",
    "ZhangZagierLLL.instDecidableEqUpperNumSpec.decEq.match_1": "0801a78741e654dd9314d117893243e6494f7cce8da383bf4ea2ea1ddee19304",
    "ZhangZagierLLL.instReprScaledC": "37660a4193a82bb9db94d8675b24dac4ecf00f34e942b232374f9350e9da0732",
    "ZhangZagierLLL.instReprScaledC.repr": "65226a57c545989c1deefaa13d819f7cb0c14e2b85940d312889f38690a7c4e3",
    "ZhangZagierLLL.instReprUpperDenSpec": "ea19a603292623cbfc17c5296bf984503e60802dde56f19a89149c25b43f0d92",
    "ZhangZagierLLL.instReprUpperDenSpec.repr": "843ba9df2d8293255c4b13e628b34ea83f9ce82e55355b8dcc3ef9ada5781834",
    "ZhangZagierLLL.instReprUpperNumSpec": "9db31ab4d053407e703f2b954f27744b4097a9fd792fad4370177e1d21748a0b",
    "ZhangZagierLLL.instReprUpperNumSpec.repr": "5c45097ed79e63f11bf987d2c58a7074f9d3499124673cf059013cfa0e2cea64",
    "ZhangZagierLLL.invOneMinus": "1071ba6886804a03d0663347f663bd724fd49df103433c3b4e56789018ecd203",
    "ZhangZagierLLL.isMonicPrimitive": "f73fb6752c4bdac6217fffc197ff926721e92ece0c9ef215303bb1c0e78cbac8",
    "ZhangZagierLLL.lastCoeff": "50d14458bcfd119802d712f094739196d14a67619eb2696ab9bc6ff266fe6eda",
    "ZhangZagierLLL.lastCoeff._f": "58762aae33bb17dee7e2edd544057d0201d7e9a7c276f12451b99be8ba81a1b7",
    "ZhangZagierLLL.lastCoeff._sparseCasesOn_1": "11f066049d784d1eb08094af47ac7e28b94f1484ab27e8e02da5fa2111315080",
    "ZhangZagierLLL.lastCoeff._sunfold": "c004f2165d89031bc1196b0d9f5ff4eb2acdd735d7d4478fe543c968c3e90ff0",
    "ZhangZagierLLL.lastCoeff.match_1": "0d5a91d63562fe1315352402a70c51f87691798e7e20ecef76afcf0c5d4bd605",
    "ZhangZagierLLL.listGcd": "6eeaa09ba25be109160c4d263b0dd21181fb2dfb7b247e54400184aafe1c1555",
    "ZhangZagierLLL.listGcd._f": "0362f11ffee0dad9d83f22f3e471a21a62f9400c12ec486c4178b27ab8962416",
    "ZhangZagierLLL.listGcd._sunfold": "6ac48cb951aa1ede44e2e52c5f94c4335f973099209f28cb657d9ffa3f6fc500",
    "ZhangZagierLLL.listGcd.match_1": "20d57303c46941b4ace697538109fd10f4f55a0764b37a8519b235878e593de0",
    "ZhangZagierLLL.normSqNum": "9770f4e03a2ef42b7769afd31826b71fcda8e12631f788bf8568e5fcb92c584b",
    "ZhangZagierLLL.oneMinusNormSqNum": "3276ae06bcf3b19a22c4eb943024c716e606d938a1b04be9963eaec935998833",
    "ZhangZagierLLL.polyAdd": "26f45ffb01ae988ef802837076e5b9844502f1a0637bf291f0261ed5786ef286",
    "ZhangZagierLLL.polyAddRaw": "ea4416e9e3d972e355d79dfe3017f32ba084b7a78776479c97d364c65ded87b3",
    "ZhangZagierLLL.polyAddRaw._f": "4c623dbca8138fd8a90c0e94f37edbf91c0e6e37b60c766e47b0a55688414df6",
    "ZhangZagierLLL.polyAddRaw._sunfold": "694d9a3f0ca2e2938c2539ccc4c15c4cffebf997db4a155809c6bf4d7e801eb2",
    "ZhangZagierLLL.polyAddRaw.match_1": "06d76f82e8670739229798b8ce5f4078b4c1ecbfcee5791ba9a4ca0284a6e8c3",
    "ZhangZagierLLL.polyM6": "e760c185cd7ab422059733ac77a8b9f34ccb3f1049b31fee64b44a9e95340b96",
    "ZhangZagierLLL.polyMul": "68a84072931eccf80323b30ac757004032e89960c5886829bb6995b601f057b4",
    "ZhangZagierLLL.polyMulRaw": "636062240fa4b23029c9de061d2d5c4314bf52cac51a2e01cb55d78a055db1dd",
    "ZhangZagierLLL.polyMulRaw._f": "0f33fdf4cc3232331867aae091761672d114420c08cc07c8b93b543bcae2f071",
    "ZhangZagierLLL.polyMulRaw._sunfold": "59874bdf49cde68bf86a13036b03255b5d3ef1850aafef7c7e564ba5603f8ee7",
    "ZhangZagierLLL.polyMulRaw.match_1": "f1bf8d8190c9ca75155ca37c188b8ba5e535afa974444677cc4feeb784849ca4",
    "ZhangZagierLLL.polyNorm": "9412cfadfd6077e3c75a767e5e01aa4af11f202ac6c72988c4d4744bc9159355",
    "ZhangZagierLLL.polyP1BestD16": "3be9c91b6997789fe92f39a34082200bab6002f35e2292c654322b4612d22f23",
    "ZhangZagierLLL.polyQ1": "f4aac19913ba229008f2cadd620c9c7a914be0690e1b6b9175259ab986487908",
    "ZhangZagierLLL.polyQ12": "4113eb09ff368e94d26f994908cda0b46081f80cd195224433fa67d00050eadf",
    "ZhangZagierLLL.polyQ2": "1417ea4a5486bed2709f4dfa4eda0c43d3f87aa88c72e82acea4f0132f7537c5",
    "ZhangZagierLLL.polyQ3": "a59fc00f68f233f89fcc53f5c794d0ea43f53e42ea080f6a1314415bbdf74791",
    "ZhangZagierLLL.polyQ4": "c77547cae626ddc2b39ee261add16eba33bc04ac383363f844fbc7b5e4e3f59c",
    "ZhangZagierLLL.polyQ5": "52eb133967404bb5e4d87d4086ddba29c0d6ededd5e9c450d93c9cc02251e81f",
    "ZhangZagierLLL.polyScale": "2a0df702e51061ae3e8b7c857082720e76510fff64b66be53b329c006fc637ba",
    "ZhangZagierLLL.qLt": "a49b6719bb508a10dd55f301bcce4cd6616683ffbd8d58ed075665329f22cf38",
    "ZhangZagierLLL.stripTrailRev": "2dd3425057a88ddf5419f95ea9e95cae696a37ea9970aff5dc98b1782c7f41f4",
    "ZhangZagierLLL.stripTrailRev._f": "1172cf8b67efa35c3b8666ccc40e63e5c6e042cd7e5eebbb0af5fffe3391baf3",
    "ZhangZagierLLL.stripTrailRev._sunfold": "aa4a5e6650fedc88726151580696c9f661ca41278927f24aea028c5240eaa3c2",
    "ZhangZagierLLL.stripTrailRev.match_1": "2cd07b4c8b11d8aaa40eab6e871faa2f74f8ba03f667023b1293c16c137adfe1",
    "ZhangZagierLLL.toFundamentalDomain": "7570a5e2992dc2346ace05545a8da74bb9eebc8c6dddc7aba794b8dfe9e43b22",
    "ZhangZagierLLL.upperCertStructuralValid": "cb79849b69745004eb16926978598b5ccd03acf524e358f06ff16b8f65dd780a",
    "ZhangZagierLLL.upperNumDegScaled": "c7aa28161651efeec66417993f848043247006c4312f85283f3b72c5ae9a2684",
    "ZhangZagierLLL.upperTotalDegree": "ae6b48b466cc545f7af0717b34cd176256d0874abbbbad4f29d0e26933aeba7d",
    "ZhangZagierLLL.zzUpperQDen": "fd2dd75bbae36c320dc13853f0f36eab1c998c2909edbbd06324c741e1b767a5",
    "ZhangZagierLLL.zzUpperRecordDens": "176f1ef7be0c8121373fd19eadedb6b0c194374b9dccfc132bab73707f30244c",
    "ZhangZagierLLL.zzUpperRecordNums": "ae3c4d538ab14abe919f0d4f7420814cc06ae7609e9dd0dbd66b16b60df9668e",
    "ZhangZagierLLL.zzUpperTargetDen": "626e14fd3d6904900ab5fd0879c80ea56ca77d41ea02d747b262dfa1ee5ee85d",
    "ZhangZagierLLL.zzUpperTargetNum": "5780edf61595cdb4f656723f588a92f1746580b20bc7087adc3322eae56b826e"
}
HELPER_DEF_SHA: dict[str, str] = PINNED_LEAN_HELPER_SHA256

PINNED_LEAN_HELPER_BUNDLE_SHA256 = "bfc34ce3922546ebde8ad0ca285144157c09addaf5c5cb1d10561f9a93177745"

ACTIVE_Q_ASC: dict[str, list[int]] = {
    "Q1": [0, 1],
    "Q2": [-1, 1],
    "Q3": [1, -2, 1, 1],
    "Q4": [1, -3, 4, -2, 1],
    "Q5": [1, -6, 17, -27, 26, -16, 8, -3, 1],
}

EXPECTED_RES_Q3: dict[str, int] = {
    "SP_d112_e85_q55_s101_a52b49_p_d0": 143,
    "SW_d112_e85_q7_s100_a48b52_m_d0": 73,
    "SP_d112_e85_q25_s101_a52b49_p_d0": 151,
    "SP_d112_e85_q25_s101_a52b49_p_d1": 47,
    "SP_d112_e90_q40_s98_a49b49_m_d0": 227,
}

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


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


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
# Pure-Stdlib Exact Integer Polynomial Algebra (Zero Third-Party Deps)
# ---------------------------------------------------------------------------

def poly_trim_asc(p: list[int]) -> list[int]:
    q = list(p)
    while q and q[-1] == 0:
        q.pop()
    return q


def poly_prim_asc(p: list[int]) -> list[int]:
    q = poly_trim_asc(p)
    if not q:
        return []
    g = 0
    for c in q:
        g = math.gcd(g, abs(c))
        if g == 1:
            break
    if g > 1:
        q = [c // g for c in q]
    if q[-1] < 0:
        q = [-c for c in q]
    return q


def poly_pseudo_rem_asc(a: list[int], b: list[int]) -> list[int]:
    """Exact pseudo-remainder of a(w) divided by b(w) over Z[w] (ascending)."""
    r = poly_trim_asc(a)
    b = poly_trim_asc(b)
    require(bool(b), "Polynomial division by zero")
    db = len(b) - 1
    lc_b = b[-1]
    while len(r) - 1 >= db and r:
        dr = len(r) - 1
        shift = dr - db
        lc_r = r[-1]
        g = math.gcd(abs(lc_r), abs(lc_b))
        m_r = lc_b // g
        m_b = lc_r // g
        r = [c * m_r for c in r]
        for k in range(db + 1):
            r[shift + k] -= m_b * b[k]
        r = poly_trim_asc(r)
    return r


def poly_gcd_is_one_stdlib(a_asc: list[int], b_asc: list[int]) -> bool:
    """Exact pure-stdlib check for gcd(a, b) == 1 in Q[w] via primitive pseudo-Euclidean algorithm."""
    u = poly_prim_asc(a_asc)
    v = poly_prim_asc(b_asc)
    if not u or not v:
        return False
    while v:
        if len(v) == 1:
            return True
        rem = poly_pseudo_rem_asc(u, v)
        u, v = v, poly_prim_asc(rem)
    return len(u) == 1


def poly_mod_monic_asc(a_asc: list[int], mod_monic_asc: list[int]) -> list[int]:
    """Exact integer remainder of a(w) modulo a monic polynomial mod_monic(w) in Z[w]."""
    require(bool(mod_monic_asc) and mod_monic_asc[-1] == 1, "Modulus must be monic")
    r = poly_trim_asc(a_asc)
    dm = len(mod_monic_asc) - 1
    while len(r) - 1 >= dm:
        dr = len(r) - 1
        shift = dr - dm
        lc = r[-1]
        for k in range(dm + 1):
            r[shift + k] -= lc * mod_monic_asc[k]
        r = poly_trim_asc(r)
    return r


def bareiss_det_int(mat: list[list[int]]) -> int:
    """Exact fraction-free Bareiss integer matrix determinant (pure stdlib)."""
    n = len(mat)
    if n == 0:
        return 1
    a = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap_row = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    swap_row = i
                    break
            if swap_row is None:
                return 0
            a[k], a[swap_row] = a[swap_row], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * piv - a[i][k] * a[k][j]
                a[i][j] = num // prev_pivot
            a[i][k] = 0
        prev_pivot = piv
    return sign * a[n - 1][n - 1]


def abs_resultant_with_monic_stdlib(r_asc: list[int], q_monic_asc: list[int]) -> int:
    """Exact pure-stdlib |Res(R, Q)| for monic Q in Z[w]:
    Since Q is monic, |Res(R, Q)| = |Res(R mod Q, Q)| = |det(Sylvester(R mod Q, Q))|."""
    q = poly_trim_asc(q_monic_asc)
    require(len(q) >= 2 and q[-1] == 1, "Q must be monic with deg >= 1")
    rem = poly_mod_monic_asc(r_asc, q)
    if not rem:
        return 0
    dq = len(q) - 1
    dr = len(rem) - 1
    if dr == 0:
        return abs(rem[0]) ** dq
    n = dq + dr
    mat = [[0] * n for _ in range(n)]
    q_desc = list(reversed(q))
    rem_desc = list(reversed(rem))
    for i in range(dr):
        for k, val in enumerate(q_desc):
            mat[i][i + k] = val
    for i in range(dq):
        for k, val in enumerate(rem_desc):
            mat[dr + i][i + k] = val
    return abs(bareiss_det_int(mat))


# ---------------------------------------------------------------------------
# Stage 0: Manifest, AST Zero-Assert, SHA256SUMS.txt, MANIFEST.json, Data Pins
# ---------------------------------------------------------------------------

def run_stage0_integrity() -> dict[str, Any]:
    self_path = Path(__file__).resolve()
    tree = ast.parse(self_path.read_text(encoding="utf-8"), filename=str(self_path))
    assert_count = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(assert_count == 0, f"Forbidden Python AST assert statements found: {assert_count}")

    files_map, dirs_set = snapshot_tree(BUNDLE_ROOT)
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

    require(SHA256SUMS_PATH.is_file(), "Missing SHA256SUMS.txt")
    listed: dict[str, str] = {}
    for line_no, raw_ln in enumerate(SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines(), 1):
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

    # Verify MANIFEST.json parity
    man = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    require(man.get("bundle_id") == "gcy-p81-zhang-zagier-82a-upper-v1", "MANIFEST.json bundle_id mismatch")
    man_entries = {e["path"]: e for e in man.get("files", [])}
    expected_man_files = sorted(rel for rel in EXPECTED_FILES if rel not in ("SHA256SUMS.txt", "MANIFEST.json"))
    require(sorted(man_entries.keys()) == expected_man_files, "MANIFEST.json file list mismatch")
    for rel, entry in man_entries.items():
        raw = (BUNDLE_ROOT / rel).read_bytes()
        require(entry["bytes"] == len(raw), f"MANIFEST.json byte size mismatch on {rel}")
        require(entry["sha256"] == sha256_bytes(raw), f"MANIFEST.json sha256 mismatch on {rel}")

    # Verify pinned data/ hashes
    for rel, want in EXPECTED_DATA_SHA256.items():
        got = files_map.get(rel)
        require(got == want, f"Pinned data SHA-256 mismatch on {rel}: expected {want}, got {got}")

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
# Stage 1: Pure-Python 3 Stdlib Structural, Coprimality, Resultant & Receipt Audit
# ---------------------------------------------------------------------------

def validate_upper_cert_stdlib(cert: dict[str, Any], check_unit_resultants: bool = True) -> dict[str, Any]:
    dens = cert.get("denominator", [])
    nums = cert.get("numerator", [])
    require(isinstance(dens, list) and len(dens) > 0, "Stdlib check: empty denominator list")
    require(isinstance(nums, list) and len(nums) > 0, "Stdlib check: empty numerator list")

    D_exact = 0
    den_polys_asc: list[tuple[str, list[int], int, int]] = []
    for j, d_item in enumerate(dens):
        c_desc = [int(x) for x in d_item["coeffs_desc"]]
        require(len(c_desc) >= 2, f"Stdlib check: denominator {j} degree < 1")
        require(abs(c_desc[0]) == 1, f"Stdlib check: denominator {j} non-monic lc={c_desc[0]}")
        mult = int(d_item["multiplicity"])
        require(mult > 0, f"Stdlib check: denominator {j} non-positive multiplicity {mult}")
        deg = len(c_desc) - 1
        D_exact += mult * deg
        c_asc = list(reversed(c_desc))
        den_polys_asc.append((str(d_item.get("name", f"D{j}")), c_asc, mult, deg))

    if "D_exact" in cert:
        require(int(cert["D_exact"]) == D_exact, f"Stdlib check: D_exact mismatch ({cert['D_exact']} != {D_exact})")

    deg_A = Fraction(0)
    num_polys_asc: list[tuple[str, list[int], Fraction, int]] = []
    for i, n_item in enumerate(nums):
        c_desc = [int(x) for x in n_item["coeffs_desc"]]
        require(len(c_desc) >= 2 and c_desc[0] != 0, f"Stdlib check: numerator {i} invalid coefficients")
        q_num = int(n_item["q_num"])
        q_den = int(n_item["q_den"])
        require(q_den > 0, f"Stdlib check: numerator {i} non-positive q_den {q_den}")
        qf = Fraction(q_num, q_den)
        if "q_rational" in n_item:
            require(Fraction(str(n_item["q_rational"])) == qf, f"Stdlib check: numerator {i} q_rational mismatch")
        require(qf >= 0, f"Stdlib check: numerator {i} negative exponent {qf}")
        if qf == 0:
            continue
        deg = len(c_desc) - 1
        deg_A += qf * deg
        num_polys_asc.append((str(n_item.get("name", f"N{i}")), list(reversed(c_desc)), qf, deg))

    require(deg_A < Fraction(D_exact), f"Stdlib check: H2 violated deg_A={deg_A} >= D={D_exact}")

    # Exact pure-stdlib coprimality gcd(S_i, R_j) == 1 for ALL active pairs
    coprime_pairs = 0
    for n_name, s_asc, _, _ in num_polys_asc:
        for d_name, r_asc, _, _ in den_polys_asc:
            require(
                poly_gcd_is_one_stdlib(s_asc, r_asc),
                f"Stdlib check: H3 violated gcd({n_name}, {d_name}) != 1",
            )
            coprime_pairs += 1

    # Exact pure-stdlib unit resultants |Res(R_j, Q_k)| == 1 for k in {1,2,4,5} and exact |Res(R_j, Q_3)|
    unit_res_ok = 0
    q3_res_map: dict[str, int] = {}
    if check_unit_resultants:
        for d_name, r_asc, _, _ in den_polys_asc:
            for qk in ("Q1", "Q2", "Q4", "Q5"):
                rv = abs_resultant_with_monic_stdlib(r_asc, ACTIVE_Q_ASC[qk])
                require(rv == 1, f"Stdlib check: |Res({d_name}, {qk})| = {rv} != 1")
                unit_res_ok += 1
            rv3 = abs_resultant_with_monic_stdlib(r_asc, ACTIVE_Q_ASC["Q3"])
            q3_res_map[d_name] = rv3

    return {
        "D_exact": D_exact,
        "deg_A": deg_A,
        "n_denoms": len(den_polys_asc),
        "n_nums": len(num_polys_asc),
        "coprime_pairs": coprime_pairs,
        "unit_res_ok": unit_res_ok,
        "q3_res_map": q3_res_map,
    }


def parse_arb_ball_endpoints(ball_str: str) -> tuple[decimal.Decimal, decimal.Decimal]:
    m = re.search(
        r"\[\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*\+/-\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*\]",
        ball_str,
    )
    require(m is not None, f"Malformed Arb ball string: {ball_str!r}")
    decimal.getcontext().prec = 150
    mid = decimal.Decimal(m.group(1))
    rad = decimal.Decimal(m.group(2))
    return mid - rad, mid + rad


def validate_receipt_outward_stdlib(receipt: dict[str, Any]) -> dict[str, Any]:
    decimal.getcontext().prec = 150
    arb = receipt["arb_certification_zz_lll"]
    require(arb["certified"] is True, "Receipt arb_certification_zz_lll.certified != True")
    require(int(arb["prec_bits"]) == 384, f"Unexpected receipt prec_bits: {arb['prec_bits']}")
    require(int(arb["D_exact"]) == 999999952, f"Unexpected receipt D_exact: {arb['D_exact']}")
    require(int(arb["coprime_pairs_verified"]) == 95, "Receipt coprime_pairs_verified != 95")
    require(arb["target_exact"] == "2518731/10000000", "Receipt target_exact mismatch")

    ball_lo, ball_hi = parse_arb_ball_endpoints(arb["total_upper_str"])
    stored_tot = decimal.Decimal.from_float(float(arb["total_upper"]))
    require(
        stored_tot >= ball_hi,
        f"Receipt outward violation (downward-rounded total_upper): {stored_tot} < {ball_hi}",
    )
    target_dec = decimal.Decimal(2518731) / decimal.Decimal(10000000)
    require(stored_tot < target_dec, f"Receipt total_upper {stored_tot} not < target {target_dec}")

    stored_margin = decimal.Decimal.from_float(float(arb["margin_below_target"]))
    require(
        stored_margin > 0 and stored_margin <= target_dec - stored_tot,
        "Receipt outward violation: margin_below_target exceeds target - total_upper",
    )

    stored_mahler = decimal.Decimal.from_float(float(arb["mahler_upper"]))
    stored_integ = decimal.Decimal.from_float(float(arb["integral_upper"]))
    require(stored_mahler > 0 and stored_integ > 0, "Receipt non-positive mahler/integral")
    require(
        stored_mahler + stored_integ >= ball_hi,
        "Receipt outward violation: mahler_upper + integral_upper < total_upper ball_hi",
    )

    for d_rep in arb["denom_hz_report"]:
        lo = decimal.Decimal.from_float(float(d_rep["h_Z_lower"]))
        hi = decimal.Decimal.from_float(float(d_rep["h_Z_upper"]))
        require(lo <= hi, f"Receipt denom {d_rep['name']} h_Z_lower > h_Z_upper")

    stats = arb["stats"]
    require(
        int(stats["panels"]) == 3302
        and int(stats["zero_panels"]) == 2023
        and int(stats["pos_panels"]) == 1198
        and int(stats["mix_panels"]) == 81
        and int(stats["sing_panels"]) == 0
        and int(stats["max_depth"]) == 13
        and stats["zero_panels"] + stats["pos_panels"] + stats["mix_panels"] + stats["sing_panels"] == stats["panels"],
        f"Receipt panel stats mismatch: {stats}",
    )

    # Check comparison margins strictly downward
    cm = receipt["comparison_margins"]
    best_hz_hi = decimal.Decimal.from_float(float(arb["denom_hz_report"][0]["h_Z_upper"]))
    require(
        decimal.Decimal.from_float(float(cm["vs_pr330_0.2519694759"])) <= decimal.Decimal("0.2519694759") - stored_tot,
        "Receipt outward violation: vs_pr330 margin overstated",
    )
    require(
        decimal.Decimal.from_float(float(cm["vs_gcy_p77_0.253383"])) <= decimal.Decimal("0.253383") - stored_tot,
        "Receipt outward violation: vs_gcy_p77 margin overstated",
    )
    require(
        decimal.Decimal.from_float(float(cm["vs_pin26_0.2534449"])) <= decimal.Decimal("0.2534449") - stored_tot,
        "Receipt outward violation: vs_pin26 margin overstated",
    )
    require(
        decimal.Decimal.from_float(float(cm["best_denom_hz_vs_pr330_C82r10"])) <= decimal.Decimal("0.25196419") - best_hz_hi,
        "Receipt outward violation: best_denom_hz_vs_pr330 margin overstated",
    )

    # Check provenance audit fields
    prov = receipt["provenance_independence"]
    require(
        prov["pr330"]["denom_overlap_count"] == 0
        and prov["pr330"]["non_Q1toQ5_num_overlap_count"] == 0
        and prov["pr330"]["completely_disjoint_beyond_Q1toQ5"] is True,
        "Receipt PR #330 provenance audit unexpected",
    )
    require(
        prov["pin26"]["denom_overlap_count"] == 0
        and prov["pin26"]["non_Q1toQ5_num_overlap_count"] == 1
        and prov["pin26"]["completely_disjoint_beyond_Q1toQ5"] is False,
        "Receipt [Pin26] provenance audit unexpected",
    )

    # Check receipt internal data/ sha256 pins
    for rel in ("data/upper_certificate_zz_lll.json", "data/phase1_deep_lll_results.json", "data/phase1_dirichlet_cvp_results.json"):
        require(
            receipt["sha256"].get(rel) == EXPECTED_DATA_SHA256[rel],
            f"Receipt internal sha256 mismatch for {rel}",
        )

    return {"total_upper": float(arb["total_upper"]), "ball_hi": str(ball_hi)[:30]}


def run_stage1_stdlib(
    upper_cert: dict[str, Any],
    receipt: dict[str, Any],
    p1_lll: dict[str, Any],
    p1_dir: dict[str, Any],
) -> dict[str, Any]:
    cert_res = validate_upper_cert_stdlib(upper_cert, check_unit_resultants=True)
    require(cert_res["D_exact"] == 999999952, "Unexpected D_exact")
    require(cert_res["n_denoms"] == 5 and cert_res["n_nums"] == 19, "Unexpected denom/num count")
    require(cert_res["coprime_pairs"] == 95, "Expected 95 coprime pairs")
    require(cert_res["unit_res_ok"] == 20, "Expected 20 unit resultants")
    require(cert_res["q3_res_map"] == EXPECTED_RES_Q3, f"Q3 resultant mismatch: {cert_res['q3_res_map']}")
    require(
        cert_res["deg_A"] == Fraction(239025036396327, 262144),
        f"Unexpected exact deg_A: {cert_res['deg_A']}",
    )

    rec_res = validate_receipt_outward_stdlib(receipt)

    # Audit Phase 1 ledgers
    ctrls = p1_lll["positive_controls"]
    require(len(ctrls) == 4 and all(bool(v["hit"]) for v in ctrls.values()), "Phase 1 positive controls incomplete")
    require(float(ctrls["ctrl_1a_mu4_Q5_Zw"]["integ"]) < -0.085, "CTRL 1A threshold failed")
    require(float(ctrls["ctrl_1b_mu3_Q4_Zw"]["integ"]) < -0.10, "CTRL 1B threshold failed")
    require(float(ctrls["ctrl_1c1_mu3_Q4_Zz"]["integ"]) < -0.10, "CTRL 1C-1 threshold failed")
    require(float(ctrls["ctrl_1c2_mu4_Q5_Zz"]["integ"]) < -0.085, "CTRL 1C-2 threshold failed")

    tot_fac = int(p1_lll["total_factored"]) + int(p1_dir["total_factored"])
    tot_viol = int(p1_lll["total_violators_found"]) + int(p1_dir["total_violators_found"])
    require(tot_fac == 125911 and tot_viol == 0, f"Phase 1 totals mismatch: fac={tot_fac}, viol={tot_viol}")
    best_p1 = p1_lll["top_25_smallest_nonactive"][0]
    best_dir = p1_dir["top_20_smallest_nonactive"][0]
    require(best_p1["deg"] == 16 and best_p1["coeffs_asc"] == best_dir["coeffs_asc"], "Phase 1 best runner-up mismatch")
    require(float(best_p1["integ"]) > 0.069, "Phase 1 best runner-up integral unexpectedly small")

    return {
        "D_exact": cert_res["D_exact"],
        "coprime_pairs": cert_res["coprime_pairs"],
        "unit_res_ok": cert_res["unit_res_ok"],
        "phase1_factored": tot_fac,
        "receipt_total_upper": rec_res["total_upper"],
    }


# ---------------------------------------------------------------------------
# Stage 2: Exact Verbatim Lean-to-JSON Integer Parity
# ---------------------------------------------------------------------------

def run_stage2_lean_json_parity(upper_cert: dict[str, Any], p1_lll: dict[str, Any]) -> dict[str, Any]:
    lean_src = (LEAN_DIR / "ZhangZagierLLLCertified.lean").read_text(encoding="utf-8")

    def parse_int_list(def_name: str) -> list[int]:
        m = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s+Int\s*:=\s*\[([^\]]+)\]", lean_src, re.S)
        require(m is not None, f"Missing Lean list definition {def_name}")
        return [int(tok.strip()) for tok in m.group(1).split(",") if tok.strip()]

    for idx_q, qk in enumerate(("Q1", "Q2", "Q3", "Q4", "Q5")):
        lean_q = parse_int_list(f"poly{qk}")
        require(lean_q == ACTIVE_Q_ASC[qk], f"Lean poly{qk} mismatch vs active definition")
        json_q = list(reversed([int(x) for x in upper_cert["numerator"][idx_q]["coeffs_desc"]]))
        require(lean_q == json_q, f"Lean poly{qk} mismatch vs upper_certificate_zz_lll.json")

    lean_p16 = parse_int_list("polyP1BestD16")
    json_p16_phase1 = [int(x) for x in p1_lll["top_25_smallest_nonactive"][0]["coeffs_asc"]]
    json_p16_upper = list(reversed([int(x) for x in upper_cert["numerator"][5]["coeffs_desc"]]))
    require(lean_p16 == json_p16_phase1 == json_p16_upper, "Lean polyP1BestD16 mismatch vs JSON")

    m_dens = re.search(r"def\s+zzUpperRecordDens\s*:\s*List\s+UpperDenSpec\s*:=\s*\[(.*?)\]", lean_src, re.S)
    require(m_dens is not None, "Missing Lean zzUpperRecordDens")
    lean_dens = [
        (int(d), int(mu), int(lc))
        for d, mu, lc in re.findall(r"deg\s*:=\s*(\d+)\s*,\s*mult\s*:=\s*(\d+)\s*,\s*lc\s*:=\s*(-?\d+)", m_dens.group(1))
    ]
    json_dens = [
        (len(d["coeffs_desc"]) - 1, int(d["multiplicity"]), int(d["coeffs_desc"][0]))
        for d in upper_cert["denominator"]
    ]
    require(lean_dens == json_dens and len(lean_dens) == 5, f"Lean zzUpperRecordDens mismatch: {lean_dens} != {json_dens}")

    m_nums = re.search(r"def\s+zzUpperRecordNums\s*:\s*List\s+UpperNumSpec\s*:=\s*\[(.*?)\]", lean_src, re.S)
    require(m_nums is not None, "Missing Lean zzUpperRecordNums")
    lean_nums = [
        (int(d), int(qn), int(qd), int(lc))
        for d, qn, qd, lc in re.findall(
            r"deg\s*:=\s*(\d+)\s*,\s*qNum\s*:=\s*(\d+)\s*,\s*qDen\s*:=\s*(\d+)\s*,\s*lc\s*:=\s*(-?\d+)",
            m_nums.group(1),
        )
    ]
    json_nums = [
        (len(n["coeffs_desc"]) - 1, int(n["q_num"]), int(n["q_den"]), int(n["coeffs_desc"][0]))
        for n in upper_cert["numerator"]
    ]
    require(lean_nums == json_nums and len(lean_nums) == 19, "Lean zzUpperRecordNums mismatch vs JSON")

    for name, expected_val in (
        ("zzUpperTargetNum", 2518731),
        ("zzUpperTargetDen", 10000000),
        ("zzUpperQDen", 1048576),
        ("gcyLowerTargetNum", 999329),
        ("gcyLowerTargetDen", 4000000),
    ):
        m_val = re.search(rf"def\s+{name}\s*:\s*(?:Int|Nat)\s*:=\s*(\d+)", lean_src)
        require(m_val is not None and int(m_val.group(1)) == expected_val, f"Lean literal {name} mismatch")

    pins_json = json.loads((LEAN_DIR / "b3_expr_pins.json").read_text(encoding="utf-8"))
    require(
        pins_json["target_decl_type_sha256"] == PINNED_LEAN_TARGET_TYPE_SHA256,
        "lean/b3_expr_pins.json target_decl_type_sha256 mismatch",
    )
    require(
        int(pins_json["local_decl_count"]) == EXPECTED_LEAN_HELPERS
        and pins_json["local_decl_bundle_sha256"] == PINNED_LEAN_HELPER_BUNDLE_SHA256,
        "lean/b3_expr_pins.json local_decl pin mismatch",
    )
    tc = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(tc == f"leanprover/lean4:v{EXPECTED_LEAN_VERSION}", f"Unexpected lean-toolchain: {tc!r}")

    return {
        "denoms_matched": len(lean_dens),
        "nums_matched": len(lean_nums),
        "polys_matched": 6,
    }


# ---------------------------------------------------------------------------
# Stage 3: Prose, Title, Root Anchor, Citation, and Hygiene Parity
# ---------------------------------------------------------------------------

def run_stage3_prose_parity() -> dict[str, Any]:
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

    # 1-to-1 bibliography [1]-[18] parity in MANUSCRIPT.md
    ref_ids = [int(m.group(1)) for m in re.finditer(r"^- \[(\d+)\]\s+", ms, re.M)]
    require(ref_ids == list(range(1, 19)), f"MANUSCRIPT.md bibliography numbering mismatch: {ref_ids}")

    # Verify key certified figures appear in both MANUSCRIPT.md and README.md
    for tok in ("0.2518731", "0.24983225", "0.00204085", "3,302", "125,911", "10.5281/zenodo.24638084", "10.5281/zenodo.24640795"):
        require(tok in ms and tok in rd, f"Required figure/DOI {tok!r} missing from MANUSCRIPT.md or README.md")

    # Hygiene scan on all packaged Markdown files (generic patterns only; zero literal PII tokens)
    email_rx = re.compile(r"\b([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,})\b")
    local_rx = re.compile(r"(?<![A-Za-z0-9_])[CDEFSTcdefst]:[\\/]|/Users/|/home/|Workbench\\|research-outputs\\")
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
                require(
                    addr == "hello@gocheckyourself.org" or addr.endswith("@example.com") or addr.endswith("@example.org"),
                    f"Hygiene non-public email {addr!r} in {rel}:{idx_ln}",
                )
            require(local_rx.search(ln) is None, f"Hygiene local path hit in {rel}:{idx_ln}")
            if not in_fence and not re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", ln):
                m_res = restricted_rx.search(ln)
                if m_res is not None:
                    raise VerificationError(f"Hygiene restricted word {m_res.group(1)!r} in {rel}:{idx_ln}")

    return {"citations_checked": len(ref_ids), "md_files_audited": len(md_files)}


# ---------------------------------------------------------------------------
# Stage 4: 9 Isolated Planted Python Stdlib Negative Controls
# ---------------------------------------------------------------------------

def run_stage4_planted_stdlib_controls(upper_cert: dict[str, Any], receipt: dict[str, Any]) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []

    def expect_reject(name: str, fn, expected_substr: str) -> None:
        t0 = time.perf_counter()
        try:
            fn()
        except VerificationError as exc:
            msg = str(exc)
            require(
                expected_substr.lower() in msg.lower(),
                f"Planted control {name} rejected with unexpected message {msg!r} (expected {expected_substr!r})",
            )
            results.append({"control": name, "rejected": True, "elapsed_sec": round(time.perf_counter() - t0, 4)})
            return
        raise VerificationError(f"Planted stdlib negative control {name} was NOT rejected")

    # P1: Non-monic denominator (lc = 2)
    u1 = copy.deepcopy(upper_cert)
    u1["denominator"][0]["coeffs_desc"][0] = 2
    expect_reject("P1_non_monic_denom", lambda: validate_upper_cert_stdlib(u1), "non-monic")

    # P2: Zero denominator multiplicity
    u2 = copy.deepcopy(upper_cert)
    u2["denominator"][0]["multiplicity"] = 0
    expect_reject("P2_zero_multiplicity", lambda: validate_upper_cert_stdlib(u2), "multiplicity")

    # P3: Doche H2 violation (deg A >= D)
    u3 = copy.deepcopy(upper_cert)
    u3["numerator"][0]["q_num"] = int(u3["numerator"][0]["q_num"]) + 10**15
    u3["numerator"][0]["q_rational"] = f"{u3['numerator'][0]['q_num']}/{u3['numerator'][0]['q_den']}"
    expect_reject("P3_degA_ge_D", lambda: validate_upper_cert_stdlib(u3), "H2 violated")

    # P4: Negative numerator exponent
    u4 = copy.deepcopy(upper_cert)
    u4["numerator"][0]["q_num"] = -1
    u4["numerator"][0]["q_rational"] = f"-1/{u4['numerator'][0]['q_den']}"
    expect_reject("P4_negative_q_num", lambda: validate_upper_cert_stdlib(u4), "negative")

    # P5: Corrupted D_exact header
    u5 = copy.deepcopy(upper_cert)
    u5["D_exact"] = int(u5["D_exact"]) + 1
    expect_reject("P5_corrupted_D_exact", lambda: validate_upper_cert_stdlib(u5), "D_exact mismatch")

    # P6: Shared factor gcd(S_i, R_j) != 1 (H3 violation)
    u6 = copy.deepcopy(upper_cert)
    u6["numerator"][-1]["coeffs_desc"] = copy.deepcopy(u6["denominator"][0]["coeffs_desc"])
    u6["numerator"][-1]["q_num"] = 1
    u6["numerator"][-1]["q_rational"] = f"1/{u6['numerator'][-1]['q_den']}"
    expect_reject("P6_shared_factor_gcd", lambda: validate_upper_cert_stdlib(u6), "H3 violated")

    # P7: Empty denominator list
    u7 = copy.deepcopy(upper_cert)
    u7["denominator"] = []
    expect_reject("P7_empty_denominator", lambda: validate_upper_cert_stdlib(u7), "empty")

    # P8: Non-unit resultant |Res(R, Q4)| != 1 (replace denom 0 with monic w^2 - w + 1 times Q4)
    u8 = copy.deepcopy(upper_cert)
    # Build synthetic cert where denominator shares factor Q4 -> check_unit_resultants fails on Q4
    # Use a numerator list without Q4 so coprimality passes and unit-resultant check specifically fires!
    u8["numerator"] = [u8["numerator"][0]]  # only Q1 = w
    q4_desc = [1, -2, 4, -3, 1]
    u8["denominator"] = [{"name": "BAD_Q4", "multiplicity": 100, "coeffs_desc": q4_desc}]
    u8["D_exact"] = 400
    u8["numerator"][0]["q_num"] = 1
    u8["numerator"][0]["q_rational"] = f"1/{u8['numerator'][0]['q_den']}"
    expect_reject("P8_non_unit_resultant_Q4", lambda: validate_upper_cert_stdlib(u8, check_unit_resultants=True), "|Res(")

    # P9: Downward-rounded stored total_upper in receipt JSON
    r9 = copy.deepcopy(receipt)
    r9["arb_certification_zz_lll"]["total_upper"] = math.nextafter(
        float(r9["arb_certification_zz_lll"]["total_upper"]), -math.inf
    )
    expect_reject("P9_downward_receipt_ub", lambda: validate_receipt_outward_stdlib(r9), "downward")

    require(len(results) == 9, f"Expected 9 stdlib planted controls, got {len(results)}")
    return results


# ---------------------------------------------------------------------------
# Stage 5: Live 384-Bit FLINT/Arb Certification & 4 Arb Planted Controls
#          (Lazy `import flint` ONLY here — zero top-level third-party imports!)
# ---------------------------------------------------------------------------

def run_stage5_arb(upper_cert: dict[str, Any], receipt: dict[str, Any]) -> dict[str, Any]:
    import flint  # noqa: PLC0415  (intentionally lazy for --exact-stdlib zero-install mode)

    def arb_is_gt(a: Any, b: Any) -> bool:
        return bool(a > b)

    def arb_is_lt(a: Any, b: Any) -> bool:
        return bool(a < b)

    def fmpz_resultant(a_asc: list[int], b_asc: list[int]) -> int:
        pa = flint.fmpz_poly(a_asc)
        pb = flint.fmpz_poly(b_asc)
        da, db = pa.degree(), pb.degree()
        if da < 0 or db < 0:
            return 0
        if da == 0:
            return int(pa[0]) ** db
        if db == 0:
            return int(pb[0]) ** da
        n = da + db
        mat = [[0] * n for _ in range(n)]
        a_desc = [int(pa[da - k]) for k in range(da + 1)]
        b_desc = [int(pb[db - k]) for k in range(db + 1)]
        for i in range(db):
            for k, v in enumerate(a_desc):
                mat[i][i + k] = v
        for i in range(da):
            for k, v in enumerate(b_desc):
                mat[db + i][i + k] = v
        return int(flint.fmpz_mat(mat).det())

    def certify_upper_bound_arb(cert: dict[str, Any], target_num: int, target_den: int, prec: int = 384, tol: float = 2e-6) -> dict[str, Any]:
        validate_upper_cert_stdlib(cert, check_unit_resultants=False)
        old_prec = flint.ctx.prec
        max_deg = max(
            [len(d["coeffs_desc"]) - 1 for d in cert["denominator"]]
            + [len(n["coeffs_desc"]) - 1 for n in cert["numerator"]]
            + [0]
        )
        eff_prec = max(prec, 384 if max_deg >= 100 else 256)
        flint.ctx.prec = eff_prec
        try:
            den_polys = []
            D_exact = 0
            for j, d_item in enumerate(cert["denominator"]):
                c_desc = [int(x) for x in d_item["coeffs_desc"]]
                require(len(c_desc) >= 2 and abs(c_desc[0]) == 1, f"Arb: denominator {j} non-monic")
                mult = int(d_item["multiplicity"])
                require(mult > 0, f"Arb: denominator {j} non-positive multiplicity")
                fp = flint.fmpz_poly(list(reversed(c_desc)))
                deg = fp.degree()
                D_exact += mult * deg
                den_polys.append((str(d_item.get("name", f"D{j}")), fp, mult, deg))

            num_polys = []
            deg_A_frac = Fraction(0)
            for i, n_item in enumerate(cert["numerator"]):
                c_desc = [int(x) for x in n_item["coeffs_desc"]]
                require(len(c_desc) >= 2 and c_desc[0] != 0, f"Arb: numerator {i} invalid")
                qf = Fraction(int(n_item["q_num"]), int(n_item["q_den"]))
                require(qf >= 0, f"Arb: numerator {i} negative")
                if qf == 0:
                    continue
                fp = flint.fmpz_poly(list(reversed(c_desc)))
                deg = fp.degree()
                deg_A_frac += qf * deg
                num_polys.append((str(n_item.get("name", f"N{i}")), fp, qf, deg))

            require(deg_A_frac < Fraction(D_exact), f"Arb: H2 violated deg_A={deg_A_frac} >= D={D_exact}")

            n_coprime = 0
            for n_name, sp, _, _ in num_polys:
                for d_name, rp, _, _ in den_polys:
                    require(sp.gcd(rp).degree() == 0, f"Arb: H3 violated gcd({n_name}, {d_name}) != 1")
                    n_coprime += 1

            D_arb = flint.arb(D_exact)
            mahler_ball = flint.arb(0)
            I_unit = flint.acb(0, 1)

            def isolate_z_roots(fp: Any):
                _, facs = fp.factor()
                roots_out = []
                for fac, rmult in facs:
                    f_deg = fac.degree()
                    if f_deg == 0:
                        continue
                    coeffs = [int(fac[k]) for k in range(f_deg + 1)]
                    wr_list = None
                    for p_try in (max(prec, 384), 512, 768, 1024):
                        flint.ctx.prec = p_try
                        try:
                            wr_list = flint.acb_poly([flint.acb(c) for c in coeffs]).roots(tol=2 ** (-180))
                            break
                        except ValueError:
                            continue
                    flint.ctx.prec = eff_prec
                    require(wr_list is not None and len(wr_list) == f_deg, f"Arb root isolation failed for deg {f_deg}")
                    for wr in wr_list:
                        disc_arg = 1 - 4 * wr
                        require(not (flint.acb(0) in disc_arg), "Root ball overlaps branch point w = 1/4")
                        pos_arg = 4 * wr - 1
                        if arb_is_gt(pos_arg.real, flint.arb(0)):
                            sq = I_unit * pos_arg.sqrt()
                        else:
                            sq = disc_arg.sqrt()
                        z1 = (1 + sq) / 2
                        z2 = (1 - sq) / 2
                        require(z1.is_finite() and z2.is_finite(), "Non-finite lifted z-root")
                        roots_out.append((z1, rmult))
                        roots_out.append((z2, rmult))
                require(sum(m for _, m in roots_out) == 2 * fp.degree(), "Lifted root count mismatch")
                return roots_out

            den_factors = []
            denom_hz_balls = []
            for d_name, rp, mult, deg in den_polys:
                y_arb = flint.arb(mult) / D_arb
                z_list = isolate_z_roots(rp)
                fac_lm = flint.arb(0)
                for zr, rmult in z_list:
                    az = abs(zr)
                    if arb_is_gt(az, flint.arb(1)):
                        fac_lm += flint.arb(rmult) * az.log()
                    elif not arb_is_lt(az, flint.arb(1)):
                        hi_l = flint.arb(az.upper()).log()
                        fac_lm += flint.arb(rmult) * (
                            hi_l * flint.arb("0.5") + flint.arb(0, (hi_l * flint.arb("0.5")).upper())
                        )
                mahler_ball += y_arb * fac_lm
                denom_hz_balls.append((d_name, fac_lm / flint.arb(deg)))
                den_factors.append((y_arb, flint.acb_poly([flint.acb(int(rp[k])) for k in range(deg + 1)])))

            target_arb = flint.arb(target_num) / flint.arb(target_den)
            require(
                not arb_is_gt(mahler_ball, target_arb),
                f"Arb: Mahler measure alone ({mahler_ball}) exceeds target {target_num}/{target_den}",
            )

            num_factors = []
            for _, sp, qf, deg in num_polys:
                x_arb = (flint.arb(qf.numerator) / flint.arb(qf.denominator)) / D_arb
                num_factors.append((x_arb, flint.acb_poly([flint.acb(int(sp[k])) for k in range(deg + 1)])))

            pi_arb = flint.arb.pi()
            half_arb = flint.arb("0.5")
            tol_arb = flint.arb(tol)
            ub_stats = {"panels": 0, "zero_panels": 0, "pos_panels": 0, "mix_panels": 0, "sing_panels": 0, "max_depth": 0}

            def eval_poly_taylor(qp: Any, shift_p: Any, rad_w: Any):
                qs = qp(shift_p)
                d_q = qs.degree()
                q0 = qs[0]
                q1_0 = qs[1] if d_q >= 1 else flint.acb(0)
                err_q = flint.arb(0)
                q1_b = flint.arb(0)
                q2_b = flint.arb(0)
                rm2 = flint.arb(1)
                rm1 = flint.arb(1)
                rm = rad_w
                for m in range(1, d_q + 1):
                    cm_abs = abs(qs[m])
                    err_q += cm_abs * rm
                    q1_b += flint.arb(m) * cm_abs * rm1
                    if m >= 2:
                        q2_b += flint.arb(m * (m - 1)) * cm_abs * rm2
                        rm2 = rm2 * rad_w
                    rm1 = rm
                    rm = rm * rad_w
                qa0 = abs(q0)
                return q0, q1_0, qa0, qa0 - err_q, qa0 + err_q, q1_b, q2_b

            def integrate_panel(t_L: Any, t_R: Any, depth: int):
                w = t_R - t_L
                h = flint.arb((w * half_arb).upper())
                c = (t_L + t_R) * half_arb
                z0 = (I_unit * flint.acb(c)).exp()
                z0_sq = z0 * z0
                w0 = z0 - z0_sq
                wp0 = I_unit * (z0 - 2 * z0_sq)
                rad_w = flint.arb((flint.arb(3) * h).upper())
                shift_p = flint.acb_poly([w0, flint.acb(1)])

                g_up = flint.arb(0)
                all_den_pos = True
                all_pos = True
                den_evals = []
                num_evals = []

                for y_arb, rp in den_factors:
                    ev = eval_poly_taylor(rp, shift_p, rad_w)
                    den_evals.append((y_arb, ev))
                    q_lo = ev[3]
                    if not (q_lo > 0):
                        all_den_pos = False
                        all_pos = False
                    else:
                        g_up -= y_arb * flint.arb(q_lo.lower()).log()

                for x_arb, sp in num_factors:
                    ev = eval_poly_taylor(sp, shift_p, rad_w)
                    num_evals.append((x_arb, ev))
                    q_lo, q_hi = ev[3], ev[4]
                    if not (q_lo > 0):
                        all_pos = False
                    q_hi_pt = flint.arb(q_hi.upper())
                    if q_hi_pt > 0:
                        g_up += x_arb * q_hi_pt.log()
                    else:
                        g_up = flint.arb(float("-inf"))

                if all_den_pos and arb_is_lt(g_up, flint.arb(0)):
                    ub_stats["panels"] += 1
                    ub_stats["zero_panels"] += 1
                    ub_stats["max_depth"] = max(ub_stats["max_depth"], depth)
                    return flint.arb(0)

                if all_den_pos and (not all_pos):
                    g_hi_pos = flint.arb(g_up.upper()) if (g_up.upper() > 0) else flint.arb(0)
                    num_sing_ub = w * g_hi_pos
                    if arb_is_lt(num_sing_ub, tol_arb * flint.arb("1e-2")) or depth >= 26:
                        ub_stats["panels"] += 1
                        ub_stats["sing_panels"] += 1
                        ub_stats["max_depth"] = max(ub_stats["max_depth"], depth)
                        return flint.arb(num_sing_ub.upper())

                if all_pos:
                    gc = flint.arb(0)
                    gp = flint.arb(0)
                    M2 = flint.arb(0)
                    for y_arb, (q0, q1_0, qa0, q_lo, _, q1_b, q2_b) in den_evals:
                        gc -= y_arb * qa0.log()
                        gp -= y_arb * ((q1_0 * wp0) / q0).real
                        ql = flint.arb(q_lo.lower())
                        M2 += y_arb * ((flint.arb(9) * q2_b + flint.arb(5) * q1_b) / ql + flint.arb(9) * (q1_b / ql) ** 2)
                    for x_arb, (q0, q1_0, qa0, q_lo, _, q1_b, q2_b) in num_evals:
                        gc += x_arb * qa0.log()
                        gp += x_arb * ((q1_0 * wp0) / q0).real
                        ql = flint.arb(q_lo.lower())
                        M2 += x_arb * ((flint.arb(9) * q2_b + flint.arb(5) * q1_b) / ql + flint.arb(9) * (q1_b / ql) ** 2)

                    abs_gp = abs(gp)
                    reach = abs_gp * h + half_arb * M2 * (h * h)
                    err_quad = M2 * (w ** 3) / flint.arb(24)
                    panel_tol = tol_arb * w

                    if arb_is_lt(gc + reach, flint.arb(0)):
                        ub_stats["panels"] += 1
                        ub_stats["zero_panels"] += 1
                        ub_stats["max_depth"] = max(ub_stats["max_depth"], depth)
                        return flint.arb(0)

                    if arb_is_gt(gc - reach, flint.arb(0)):
                        if arb_is_lt(err_quad, panel_tol) or depth >= 26:
                            ub_stats["panels"] += 1
                            ub_stats["pos_panels"] += 1
                            ub_stats["max_depth"] = max(ub_stats["max_depth"], depth)
                            return flint.arb((w * gc + err_quad).upper())
                    else:
                        gc_pos = flint.arb(gc.upper()) if (gc.upper() > 0) else flint.arb(0)
                        err_mix = abs_gp * (w * w) / flint.arb(4) + err_quad
                        if arb_is_lt(err_mix, panel_tol * flint.arb(4)) or depth >= 26:
                            ub_stats["panels"] += 1
                            ub_stats["mix_panels"] += 1
                            ub_stats["max_depth"] = max(ub_stats["max_depth"], depth)
                            return flint.arb((w * gc_pos + err_mix).upper())

                require(depth < 34, f"Arb panel failed to resolve at depth {depth}")
                return integrate_panel(t_L, c, depth + 1) + integrate_panel(c, t_R, depth + 1)

            N_init = 256
            int_upper = flint.arb(0)
            for i in range(N_init):
                t_L = pi_arb * flint.arb(i) / flint.arb(N_init)
                t_R = pi_arb * flint.arb(i + 1) / flint.arb(N_init)
                int_upper += integrate_panel(t_L, t_R, 0)
            int_upper = int_upper / pi_arb

            total_upper = flint.arb((mahler_ball + int_upper).upper())
            require(
                arb_is_lt(total_upper, target_arb),
                f"Arb: certified bound {total_upper} is not strictly below target {target_num}/{target_den}",
            )
            return {
                "prec_bits": eff_prec,
                "coprime_pairs": n_coprime,
                "mahler_ball": mahler_ball,
                "int_upper": int_upper,
                "total_upper": total_upper,
                "denom_hz_balls": denom_hz_balls,
                "stats": ub_stats,
            }
        finally:
            flint.ctx.prec = old_prec

    # 1. Exact irreducibility over Z[w] and FLINT Sylvester resultants for all 5 deg-112 denominators
    for d_item in upper_cert["denominator"]:
        c_asc = list(reversed([int(x) for x in d_item["coeffs_desc"]]))
        fp = flint.fmpz_poly(c_asc)
        cont, facs = fp.factor()
        is_irred = abs(int(cont)) == 1 and len(facs) == 1 and facs[0][1] == 1 and facs[0][0].degree() == 112
        require(is_irred, f"Arb: denominator {d_item['name']} failed deg-112 irreducibility check")
        for qk in ("Q1", "Q2", "Q4", "Q5"):
            require(abs(fmpz_resultant(c_asc, ACTIVE_Q_ASC[qk])) == 1, f"Arb: |Res({d_item['name']}, {qk})| != 1")
        require(
            abs(fmpz_resultant(c_asc, ACTIVE_Q_ASC["Q3"])) == EXPECTED_RES_Q3[d_item["name"]],
            f"Arb: |Res({d_item['name']}, Q3)| mismatch",
        )

    # 2. Full 384-bit FLINT/Arb live certification
    live = certify_upper_bound_arb(upper_cert, 2518731, 10000000, prec=384, tol=2e-6)
    require(live["stats"]["sing_panels"] == 0, f"Unexpected singularity panels: {live['stats']}")
    require(live["stats"]["panels"] == 3302 and live["stats"]["max_depth"] == 13, f"Panel stats drift: {live['stats']}")

    # 3. Actively assert EVERY stored bound in data/arb_certification_receipt.json strictly outward vs live Arb
    old_p = flint.ctx.prec
    flint.ctx.prec = 384
    try:
        rec_arb = receipt["arb_certification_zz_lll"]
        require(
            flint.arb(float(rec_arb["total_upper"])) >= live["total_upper"].upper(),
            "Receipt total_upper is strictly below live 384-bit Arb upper endpoint",
        )
        require(
            flint.arb(float(rec_arb["mahler_upper"])) >= live["mahler_ball"].upper(),
            "Receipt mahler_upper is strictly below live 384-bit Arb Mahler upper endpoint",
        )
        require(
            flint.arb(float(rec_arb["integral_upper"])) >= live["int_upper"].upper(),
            "Receipt integral_upper is strictly below live 384-bit Arb integral upper endpoint",
        )
        for idx_d, (d_name, hz_ball) in enumerate(live["denom_hz_balls"]):
            rec_d = rec_arb["denom_hz_report"][idx_d]
            require(rec_d["name"] == d_name, f"Receipt denom order mismatch at {idx_d}")
            require(
                flint.arb(float(rec_d["h_Z_lower"])) <= hz_ball.lower()
                and flint.arb(float(rec_d["h_Z_upper"])) >= hz_ball.upper(),
                f"Receipt h_Z bracket does not enclose live 384-bit Arb ball for {d_name}",
            )
    finally:
        flint.ctx.prec = old_p

    # 4. 4 live Arb planted negative controls (A1-A4)
    arb_controls = []

    def expect_arb_reject(name: str, fn, expected_substr: str) -> None:
        try:
            fn()
        except VerificationError as exc:
            msg = str(exc)
            require(expected_substr.lower() in msg.lower(), f"Arb control {name} unexpected msg: {msg!r}")
            arb_controls.append(name)
            return
        raise VerificationError(f"Arb planted negative control {name} was NOT rejected")

    # A1: Unattainable target below Mahler alone (0.251800 < 0.251867)
    expect_arb_reject(
        "A1_unattainable_target_mahler",
        lambda: certify_upper_bound_arb(upper_cert, 251800, 1000000, prec=384, tol=2e-6),
        "Mahler measure alone",
    )

    # A2: Unattainable target ABOVE Mahler (0.260386) but BELOW Mahler + dyadic integral (0.278571)
    synth_cert = {
        "D_exact": 8,
        "denominator": [{"name": "Q5", "multiplicity": 1, "coeffs_desc": [1, -3, 8, -16, 26, -27, 17, -6, 1]}],
        "numerator": [
            {"name": "Q1", "q_num": 3, "q_den": 1, "coeffs_desc": [1, 0]},
            {"name": "Q2", "q_num": 3, "q_den": 1, "coeffs_desc": [1, -1]},
        ],
    }
    expect_arb_reject(
        "A2_unattainable_target_integral",
        lambda: certify_upper_bound_arb(synth_cert, 270000, 1000000, prec=256, tol=1e-4),
        "not strictly below target",
    )

    # A3: Non-monic denominator in Arb certifier
    u_a3 = copy.deepcopy(upper_cert)
    u_a3["denominator"][0]["coeffs_desc"][0] = 2
    expect_arb_reject("A3_non_monic_arb", lambda: certify_upper_bound_arb(u_a3, 2518731, 10000000), "non-monic")

    # A4: Shared factor gcd != 1 in Arb certifier
    u_a4 = copy.deepcopy(upper_cert)
    u_a4["numerator"][-1]["coeffs_desc"] = copy.deepcopy(u_a4["denominator"][0]["coeffs_desc"])
    u_a4["numerator"][-1]["q_num"] = 1
    u_a4["numerator"][-1]["q_rational"] = f"1/{u_a4['numerator'][-1]['q_den']}"
    expect_arb_reject("A4_shared_factor_arb", lambda: certify_upper_bound_arb(u_a4, 2518731, 10000000), "H3 violated")

    require(len(arb_controls) == 4, f"Expected 4 Arb planted controls, got {len(arb_controls)}")

    return {
        "prec_bits": live["prec_bits"],
        "total_upper_float": float(live["total_upper"].upper()),
        "mahler_upper_float": float(live["mahler_ball"].upper()),
        "integral_upper_float": float(live["int_upper"].upper()),
        "panels": live["stats"]["panels"],
        "sing_panels": live["stats"]["sing_panels"],
        "arb_controls_rejected": len(arb_controls),
    }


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
    main_lean = LEAN_DIR / "ZhangZagierLLLCertified.lean"
    replay_lean = LEAN_DIR / "CheckReplay.lean"
    planted_lean = LEAN_DIR / "ZhangZagierLLLCertified_planted_fail.lean"
    for p in (main_lean, replay_lean, planted_lean):
        require(p.is_file(), f"Missing Lean file: {p.name}")

    cleaned = strip_lean_comments(main_lean.read_text(encoding="utf-8"))
    for pat in FORBIDDEN_LEAN_TOKENS:
        m = re.search(pat, cleaned, re.M)
        require(m is None, f"Forbidden Lean escape token {pat!r} found in {main_lean.name}")

    with tempfile.TemporaryDirectory(prefix="gcy_p81_lean_") as td:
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
                str(tmp / "ZhangZagierLLLCertified.olean"),
                str(tmp / "ZhangZagierLLLCertified.lean"),
            ],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(cp.returncode == 0, f"Lean compile failed:\n{cp.stdout}\n{cp.stderr}")

        target_list = list(PINNED_LEAN_TARGET_TYPE_SHA256.keys())
        rp = subprocess.run(
            [str(lean_bin), "--run", str(tmp / "CheckReplay.lean"), "ZhangZagierLLLCertified", *target_list],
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
                parts = s.split(" ", 2)
                seen_axioms[parts[1]] = parts[2].split("axioms=[", 1)[1][:-1]
            elif s.startswith("DECL_TYPE "):
                parts = s.split(" ", 2)
                seen_types[parts[1]] = sha256_bytes(parts[2].encode("utf-8"))
            elif s.startswith("LOCAL_DECL "):
                parts = s.split(" ", 2)
                seen_helpers[parts[1]] = sha256_bytes(parts[2].encode("utf-8"))
                local_lines.append(s)
            elif s.startswith("KERNEL_REPLAY_OK "):
                replay_ok_line = s

        require(
            f"constants={EXPECTED_LEAN_CONSTANTS}" in replay_ok_line
            and f"targets={len(PINNED_LEAN_TARGET_TYPE_SHA256)}" in replay_ok_line
            and f"localDefs={EXPECTED_LEAN_HELPERS}" in replay_ok_line
            and "classicalChoice=0" in replay_ok_line
            and "trustLevel=0" in replay_ok_line,
            f"Unexpected KERNEL_REPLAY_OK summary: {replay_ok_line!r}",
        )
        require(seen_types == PINNED_LEAN_TARGET_TYPE_SHA256, "B3 DECL_TYPE SHA-256 mismatch")
        require(seen_axioms == EXPECTED_TARGET_AXIOMS, f"B4+ per-theorem axiom set mismatch: {seen_axioms}")
        require(seen_helpers == PINNED_LEAN_HELPER_SHA256, "B3+ individual LOCAL_DECL helper SHA-256 mismatch")
        got_bundle = sha256_bytes("\n".join(local_lines).encode("utf-8"))
        require(
            got_bundle == PINNED_LEAN_HELPER_BUNDLE_SHA256,
            f"B3+ helper bundle SHA-256 mismatch: got {got_bundle}, expected {PINNED_LEAN_HELPER_BUNDLE_SHA256}",
        )

        # Planted Lean negative controls (8/8 genuine kernel `decide` refutations — inspect stderr/stdout!)
        pf = subprocess.run(
            [str(lean_bin), str(tmp / "ZhangZagierLLLCertified_planted_fail.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(pf.returncode != 0, "Planted Lean negative controls unexpectedly compiled with rc == 0")
        p_out = pf.stdout + "\n" + pf.stderr
        refutations = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(
            refutations == 8 and "error" in p_out.lower(),
            f"Expected 8 kernel `decide` refutations in planted_fail output, got {refutations}:\n{p_out}",
        )

    return {
        "lean_version": lean_ver,
        "constants": EXPECTED_LEAN_CONSTANTS,
        "targets_pinned": len(PINNED_LEAN_TARGET_TYPE_SHA256),
        "helpers_pinned": len(PINNED_LEAN_HELPER_SHA256),
        "planted_lean_refuted": 8,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Offline zero-assert verifier for gcy-p81-zhang-zagier-82a-upper-v1."
    )
    parser.add_argument(
        "--exact-stdlib",
        action="store_true",
        help="Run zero-install pure-Python 3 stdlib verification (skips Stage 5 FLINT/Arb).",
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
    args = parser.parse_args(argv)

    t_total = time.perf_counter()
    try:
        t0 = time.perf_counter()
        s0 = run_stage0_integrity()
        dt0 = time.perf_counter() - t0
        pre_files, pre_dirs = s0["pre_snapshot"]
        print(
            f"Stage 0 PASS ({dt0:.3f}s) | AST_ASSERTS={s0['ast_asserts']} | "
            f"{s0['files_count']} files & {s0['dirs_count']} dirs | "
            f"SHA256SUMS {s0['sha256sums_ok']}/18 | MANIFEST {s0['manifest_ok']}/17 | data pins {s0['data_pins_ok']}/4"
        )

        if not args.only_lean:
            upper_cert = json.loads(UPPER_CERT_PATH.read_text(encoding="utf-8"))
            receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
            p1_lll = json.loads(PHASE1_LLL_PATH.read_text(encoding="utf-8"))
            p1_dir = json.loads(PHASE1_DIR_PATH.read_text(encoding="utf-8"))

            t1 = time.perf_counter()
            s1 = run_stage1_stdlib(upper_cert, receipt, p1_lll, p1_dir)
            dt1 = time.perf_counter() - t1
            print(
                f"Stage 1 PASS ({dt1:.3f}s) | Pure-stdlib exact | D={s1['D_exact']:,} | "
                f"Q[w] gcd {s1['coprime_pairs']}/95 | unit Res {s1['unit_res_ok']}/20 + Q3 5/5 | "
                f"Phase 1 4/4 controls & {s1['phase1_factored']:,} vectors (0 viol) | receipt outward OK"
            )

            t2 = time.perf_counter()
            s2 = run_stage2_lean_json_parity(upper_cert, p1_lll)
            dt2 = time.perf_counter() - t2
            print(
                f"Stage 2 PASS ({dt2:.3f}s) | Verbatim Lean-JSON parity | "
                f"{s2['denoms_matched']}/5 denom (deg,mult,lc) specs | {s2['nums_matched']}/19 num (deg,qNum,qDen,lc) specs | "
                f"{s2['polys_matched']}/6 full polys | pins OK"
            )

            t3 = time.perf_counter()
            s3 = run_stage3_prose_parity()
            dt3 = time.perf_counter() - t3
            print(
                f"Stage 3 PASS ({dt3:.3f}s) | Prose, citation [1]-[{s3['citations_checked']}], "
                f"title, root anchor & hygiene OK ({s3['md_files_audited']}/5 docs)"
            )

            t4 = time.perf_counter()
            s4 = run_stage4_planted_stdlib_controls(upper_cert, receipt)
            dt4 = time.perf_counter() - t4
            print(f"Stage 4 PASS ({dt4:.3f}s) | Planted Python stdlib negative controls: {len(s4)}/9 rejected")

            if args.exact_stdlib:
                print("Stage 5 SKIP (--exact-stdlib mode; zero third-party packages imported)")
            else:
                t5 = time.perf_counter()
                s5 = run_stage5_arb(upper_cert, receipt)
                dt5 = time.perf_counter() - t5
                print(
                    f"Stage 5 PASS ({dt5:.3f}s) | 384-bit FLINT/Arb | 5/5 irred deg-112 | "
                    f"total_upper={s5['total_upper_float']:.12f} < 2518731/10000000 | "
                    f"panels={s5['panels']} (sing={s5['sing_panels']}) | Arb controls {s5['arb_controls_rejected']}/4 rejected"
                )

        if args.skip_lean:
            print("Stage 6 SKIP (--skip-lean mode)")
        else:
            t6 = time.perf_counter()
            s6 = run_stage6_lean_b3plus(args.lean)
            dt6 = time.perf_counter() - t6
            print(
                f"Stage 6 PASS ({dt6:.3f}s) | {s6['lean_version']} | "
                f"constants={s6['constants']} | targets={s6['targets_pinned']}/16 | "
                f"helpers={s6['helpers_pinned']}/123 | trustLevel=0 | classicalChoice=0 | "
                f"planted Lean {s6['planted_lean_refuted']}/8 refuted"
            )

        post_files, post_dirs = snapshot_tree(BUNDLE_ROOT)
        require(pre_files == post_files and pre_dirs == post_dirs, "Zero-write integrity check failed")
        dt_total = time.perf_counter() - t_total
        print(f"ALL REQUESTED STAGES PASSED ({dt_total:.3f}s) | zero_write=True | ast_asserts=0")
        return 0
    except VerificationError as exc:
        print(f"VERIFICATION FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
