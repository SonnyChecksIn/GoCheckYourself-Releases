#!/usr/bin/env python3
"""Standalone zero-assert offline verifier for gcy-p77-zhang-zagier-82a-v1.

Verifies the complete Zhang-Zagier height essential minimum (C_82a) release deposit:
  - Stage 0: Zero Python AST assert statements, exact bundle manifest (12 files, 3 dirs),
             SHA256SUMS.txt 1-to-1 verification (11/11 sealed payload files), and exact
             pinned SHA-256 digests of all 4 data/ files.
  - Stage 1: Zero-install pure-Python stdlib verification of data/lower_record_K1600.cert
             and data/lower_certificate.json: exact C82F1 <-> JSON integer identity,
             positive weights, positive leading coefficients, exact primitivity (gcd == 1),
             pairwise distinctness, strict leading-coefficient budget B = 5102044669424564/10^16 < 1,
             exact rational target comparisons (beating merged Flammang 0.24874 and open PR #440
             19518/78125 = 0.2498304 while strictly below 1/4), exact rational same-circle
             energy sum -sum_{k=1}^{1600} a_k^2 / k, and strict outward-rounding validation of
             data/arb_certification_receipt.json.
  - Stage 2: Zero-install pure-Python stdlib verification of data/upper_certificate.json:
             exact monicity (lc == 1) of all 10 denominators, positive multiplicities, exact
             total degree D = 99,999,964, positive rational exponents q_i > 0 with q_den = 2^20,
             exact deg A = 97,104,926,568,715 / 1,048,576 < D, exact target bracket
             999329/4000000 < 253383/1000000 < 2534449/10000000, exact coprimality
             gcd(S_i, R_j) = 1 over Q[w] for all 19 x 10 = 190 active pairs (Gauss-lemma
             prime-modulus witness with exact Euclidean fallback), and exact coefficient/parameter
             parity against lean/ZhangZagier82aCertified.lean.
  - Stage 3: Strict numeric, citation, and structural parity across data/, lean/,
             MANUSCRIPT.md, and README.md.
  - Stage 4: 10/10 isolated `python -O -I` planted Python stdlib negative controls rejected
             with exit code 1.
  - Stage 5: Full 256-bit FLINT/Arb global certification (lazily imports `flint`; skipped only
             with --exact-stdlib or --only-lean):
               * Lower bound: exact energy E = L I(nu) via exact same-circle sum + Composite
                 Simpson on [0, pi/3] and [pi/3, pi] with Peano remainder + 98,323 gap-free
                 circle panels + analytical |z| >= 8 tail + 35 off-circle 2D check points,
                 certifying inf_C F(z) >= 0.2498322507... > 999329/4000000 = 0.24983225.
               * Upper bound: complete composed root isolation + strict outward-upper Mahler
                 measure + gap-free dyadic-panel Taylor integration across 5,229 panels,
                 certifying C_82a <= 0.2533827595... < 253383/1000000 = 0.253383.
               * Strict outward-rounding parity against data/arb_certification_receipt.json.
               * 2 additional isolated Arb planted numerical negative controls (12/12 total).
  - Stage 6: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true, 0 errors,
             0 warnings) inside a temporary directory (0 bytes written to unpacked bundle),
             trustLevel = 0 kernel replay (lean/CheckReplay.lean: 184 constants, 16/16 pinned
             canonical DECL_TYPE SHA-256 digests, 119/119 pinned canonical LOCAL_DECL helper
             SHA-256 digests + bundle SHA-256, 0 Classical.choice, exact target axiom breakdown
             5 [], 5 [propext], 6 [Quot.sound, propext]), and 8/8 planted Lean negative controls
             in lean/ZhangZagier82aCertified_planted_fail.lean individually refuted by `decide`.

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

LOWER_CERT_PATH = DATA_DIR / "lower_record_K1600.cert"
LOWER_JSON_PATH = DATA_DIR / "lower_certificate.json"
UPPER_JSON_PATH = DATA_DIR / "upper_certificate.json"
RECEIPT_JSON_PATH = DATA_DIR / "arb_certification_receipt.json"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 184
EXPECTED_LEAN_HELPERS = 119
EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/arb_certification_receipt.json",
    "data/lower_certificate.json",
    "data/lower_record_K1600.cert",
    "data/upper_certificate.json",
    "lean/CheckReplay.lean",
    "lean/ZhangZagier82aCertified.lean",
    "lean/ZhangZagier82aCertified_planted_fail.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

EXPECTED_DATA_SHA256: dict[str, str] = {
    "data/arb_certification_receipt.json": "950ffc5038595d829fc50efbfa76a1d08f20a3a8369ad44f364f38856345ea53",
    "data/lower_certificate.json": "cdd57c6ceb4563728a8c591b20e28999f750035ee755f6f27034a19c0f48a40c",
    "data/lower_record_K1600.cert": "c282366247ef2db8df4771a7db04025cb7594852f3da8959bba00426505623e5",
    "data/upper_certificate.json": "866e383436b21bcb024de71251fda70454c4011cb8780f8bab4333abf749db3b"
}

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    "ZhangZagier82a.T_sym_conj": "931d9753fcf46bd41ff1869bd4f0e4b3d62d03f1a066d655ab96d221f57fc361",
    "ZhangZagier82a.T_sym_one_minus": "63a53b1c2f17969ecb22a6bf27c62ba70fea78661ac91fa13aedc83435ccf47b",
    "ZhangZagier82a.fundamental_domain_valid": "e504a7054f0e3a037c151058dab80f75437826e03b67dd95b899237307407d3c",
    "ZhangZagier82a.lower_record_beats_flammang_and_pr440": "addd4ed5e7b7520203e1ef44073a62e239f72c269dcaf5f97c235de9c442d73a",
    "ZhangZagier82a.lower_record_budget_exact": "39ed7d5578aa03893b118297612ff166456f4a76813763346aa21d8f923d2da5",
    "ZhangZagier82a.lower_record_structural_valid": "6e63572f64235f785e96cbafc584717a84598175d930d7e6b2b262841ed9533e",
    "ZhangZagier82a.lucas_norm_identity": "4aa41f4438918f4ac069edf8dc5506f8f32a4e9ccad211c1e8e015fd4d92492d",
    "ZhangZagier82a.nonzero_int_resultant_ge_one": "8575b0ecd615c7f69d147d46124c9f15b1bfb6d5e143836034965097b25eb5bf",
    "ZhangZagier82a.norm_conj_invariant": "c844d8a761393efe168bf192a99ac9069fa9e6bd0b4689e735f259eceb621626",
    "ZhangZagier82a.norm_swap_one_minus": "4b345983d545ab48a87e8268f42a2182d55a765252c2d4246c2e76de83d0ba00",
    "ZhangZagier82a.qLt_trans": "c5cf372099c59517057f5892bbd85de861fcdf190d05b02b4877fc7df018b816",
    "ZhangZagier82a.strict_budget_implies_pos_tail_slope": "2e30dc754afe36938dab11b804b475353e94275ffd14043eb99f9ef2d5d31cf8",
    "ZhangZagier82a.superharmonic_global_bound": "0b486daeb377d6fe3fd2cba8255a1be8261a41f41ae3e27b3354a4a11be6aa8b",
    "ZhangZagier82a.upper_record_beats_pin26_and_brackets": "3d8e4b335ec1ed41b1cf084301bbf0340779a0d24018922a96ef22926dadca0f",
    "ZhangZagier82a.upper_record_degrees_exact": "6d29af401e9353cd268bab80ca1b032fbcd66382e55144b54b80557465225ee5",
    "ZhangZagier82a.upper_record_structural_valid": "767023848b09132b1172d5548002c5ab7731472482dee065eae380dc27105db3"
}

EXPECTED_TARGET_AXIOMS: dict[str, str] = {
    "ZhangZagier82a.T_sym_conj": "propext",
    "ZhangZagier82a.T_sym_one_minus": "Quot.sound, propext",
    "ZhangZagier82a.fundamental_domain_valid": "Quot.sound, propext",
    "ZhangZagier82a.lower_record_beats_flammang_and_pr440": "",
    "ZhangZagier82a.lower_record_budget_exact": "",
    "ZhangZagier82a.lower_record_structural_valid": "propext",
    "ZhangZagier82a.lucas_norm_identity": "Quot.sound, propext",
    "ZhangZagier82a.nonzero_int_resultant_ge_one": "Quot.sound, propext",
    "ZhangZagier82a.norm_conj_invariant": "propext",
    "ZhangZagier82a.norm_swap_one_minus": "Quot.sound, propext",
    "ZhangZagier82a.qLt_trans": "propext",
    "ZhangZagier82a.strict_budget_implies_pos_tail_slope": "Quot.sound, propext",
    "ZhangZagier82a.superharmonic_global_bound": "propext",
    "ZhangZagier82a.upper_record_beats_pin26_and_brackets": "",
    "ZhangZagier82a.upper_record_degrees_exact": "",
    "ZhangZagier82a.upper_record_structural_valid": ""
}

HELPER_DEF_SHA: dict[str, str] = {
    "ZhangZagier82a.LowerPolySpec": "b3b1c0ed3507db9c85e04e632bdc0db2953bae8308c78a57e98604622ef51402",
    "ZhangZagier82a.LowerPolySpec._sizeOf_1": "19a24a47fc4713d7a77ebb882a1e6c3da013d142c2d0240202171c2f739a05cc",
    "ZhangZagier82a.LowerPolySpec._sizeOf_inst": "b41fe4cf5bbe36e07493adac5b1f8f4deae6f589e4d619aad7b3b6c8ea58e03d",
    "ZhangZagier82a.LowerPolySpec.casesOn": "33037fef92d20adfc3ad58e93287d1e3f9c85b7b7334d7c7f0b008c5f7059c97",
    "ZhangZagier82a.LowerPolySpec.coeffsAsc": "e352f7828f797328b3a99de3a0f66db61710947fb708afe6b0284849b2e68338",
    "ZhangZagier82a.LowerPolySpec.ctorIdx": "131eb12bd26b875a173e104bdaa72c7302c778f7a3f2f5f5222bc33f822cdc6f",
    "ZhangZagier82a.LowerPolySpec.deg": "8bc9afb07ae261d12cd6175837beb1810c477e8c11147bc7cf3740af2a8d8d26",
    "ZhangZagier82a.LowerPolySpec.mk": "6455b67a68c21b4eaef57eb51b23b4aecb848260729c5cbd3b8645a2cc2ee43b",
    "ZhangZagier82a.LowerPolySpec.mk._flat_ctor": "7dfd82d1e234d79c43d903d2dc80e0fe184b979de8113d5d95f7e0534c7bb2ba",
    "ZhangZagier82a.LowerPolySpec.mk.noConfusion": "a6195464540f3d7db62d7b0be3d43185dfff4c9910ca8a6bbb94c32d0fa6c3a7",
    "ZhangZagier82a.LowerPolySpec.noConfusion": "a0790cf5cd2eeea4a2c2320eec6a74354be149df033493791beb413cbe45412c",
    "ZhangZagier82a.LowerPolySpec.noConfusionType": "01de67c6196a1d440db8ae0409307f284a247ebc7e2a425fc49e4d6d58d20c5d",
    "ZhangZagier82a.LowerPolySpec.rec": "db5e256ee739c2e9adcbd6b0423b57fcb5ab7c20d015a3d15f5a8b2183101ad0",
    "ZhangZagier82a.LowerPolySpec.recOn": "09d579d27f927ad632ae79764fd38959a8e4d8d457ac867fa5dc3f6a923a3a08",
    "ZhangZagier82a.LowerPolySpec.weightNum": "e10ed54214212d9e9b069a078ae4f84bb4a151cf3702fd2d4c9c18bf4b43468e",
    "ZhangZagier82a.ScaledC": "237500688307fa640e5551e12b1a485c513fc6c529101f98608195087195b595",
    "ZhangZagier82a.ScaledC._sizeOf_1": "4997374f1fe8499950fba8aa0ec0d5c3e15dcb591182432a3f8dc18f6748b0ba",
    "ZhangZagier82a.ScaledC._sizeOf_inst": "1223ed14201c7dde14e1205de41a82c99c5cfe55427da78ee4eb12ecf8421ee0",
    "ZhangZagier82a.ScaledC.casesOn": "60fce2dd4838413fc7082515829f731b55554aaa1a62a3a3ab33d9ff16e92c52",
    "ZhangZagier82a.ScaledC.ctorIdx": "d2e213630118d6c767c6fce77a613c9e5ed19a81e983fb6d7ae65e380a500ca6",
    "ZhangZagier82a.ScaledC.mk": "1ba81ae24c93ef92ca6b979fc01ad4c97317ff411597f44f5b498715cd9a251d",
    "ZhangZagier82a.ScaledC.mk._flat_ctor": "84f6df5c4e7f23fb335296d3a44c7f0d1be8ff37e5e0e298fa822083dd6fe0c1",
    "ZhangZagier82a.ScaledC.mk.noConfusion": "d372596a292e1f3fca1f287869a9ee64d6f2ab5f4a4061ff0cea10d5515db344",
    "ZhangZagier82a.ScaledC.noConfusion": "b60187896965fcee541fad4a370745e0427af83cfff8131ccf2cdb67a70b8930",
    "ZhangZagier82a.ScaledC.noConfusionType": "bc43c9ddb5f47e9de9fc8715534a0e50dff8a3c72300386eb96d18d9d6202b2c",
    "ZhangZagier82a.ScaledC.rec": "fab9fe157a6c926ae105cb5abb27ae56fbc7691abc661db42628ad3c7025867e",
    "ZhangZagier82a.ScaledC.recOn": "8a83f446a71414a3c0bd9a73bc8c8afcbbf869109f9c07b8a4847efcf2f4b948",
    "ZhangZagier82a.ScaledC.s": "4d2973f7e916feea704a9760bcd3910f12581badc12d03105ab9a134eabd4fc5",
    "ZhangZagier82a.ScaledC.x": "b8061ad06f70ccb9e492ae2984f6fcbca564141dcad505a87107062ba66a7603",
    "ZhangZagier82a.ScaledC.y": "c249f5738a2a2fa2e45c228a7ed01d201addf9bc9f50d7ec456610c57985cfdc",
    "ZhangZagier82a.Tmap": "37227e47fdb19bf9c651eb5d32c7e3d6c0060768ee6e9f91bcb42cba2c3c9781",
    "ZhangZagier82a.UpperDenSpec": "a888870dad5a87eb84cb44b4559b1080b21ef78a4d0d0f3cc1291536878935fb",
    "ZhangZagier82a.UpperDenSpec._sizeOf_1": "af8d60c48ea4dd5dd3bcc79e18f7f9903c36875a85725bf804c3a8f478f8b2e9",
    "ZhangZagier82a.UpperDenSpec._sizeOf_inst": "9ee3e67ab7a593964705c42188a1e1842c01379031f0d43cc3556ed3a897d7e3",
    "ZhangZagier82a.UpperDenSpec.casesOn": "3fca6735d5ca340edc72c8f7502c47cad13c8439238bddd3936efcf74d934189",
    "ZhangZagier82a.UpperDenSpec.ctorIdx": "7f607781562db4f311b8e8c6928a343f3a0a378d4d5c4948ab4bdb9465eb0468",
    "ZhangZagier82a.UpperDenSpec.deg": "85692942f1e79444d72c4a81db87d5c99f45adf55fea08e92afc39f4ebf89d80",
    "ZhangZagier82a.UpperDenSpec.lc": "894139c3a9a916efd27e7f19bde433d1c5fb1aa2f25c84772a89e96f2d3808de",
    "ZhangZagier82a.UpperDenSpec.mk": "de41ad5d6c2b8582c52141db68f96c2dcc5052405ee4e4372fbaa3d81f87ed47",
    "ZhangZagier82a.UpperDenSpec.mk._flat_ctor": "2635f99622048947daceadabfe608cb3bd7764f630583ca83e6c32e37c7a9631",
    "ZhangZagier82a.UpperDenSpec.mk.noConfusion": "9153ad9ea9804f0eb917d58bbab4a66a3d43d8ebf6621d61c2b9f596b97b074a",
    "ZhangZagier82a.UpperDenSpec.mult": "28244ca61b71fa1b3a8d43ac353e39989f0d649da6ab0ca7893456d169613813",
    "ZhangZagier82a.UpperDenSpec.noConfusion": "51c560a0bca5922b5f444aa03f0ab1b7f3ab511467d76f03146c42b9ea9443ae",
    "ZhangZagier82a.UpperDenSpec.noConfusionType": "3c97d938a5715efaee3522489928a903c78c7f7519133157f5894b314ac4b5fd",
    "ZhangZagier82a.UpperDenSpec.rec": "ac67226b8a756de931a5cc526d66ef19cb764352e8125e5f4c21dd4a14c3d98e",
    "ZhangZagier82a.UpperDenSpec.recOn": "31476dadf67b701a9f5e650cf1baab8bf86f3ad99dea2f1e62386e31212b884d",
    "ZhangZagier82a.UpperNumSpec": "ef35352dba47c4135b8a4639f526bd53438c43cb773fddb473a518fde6110793",
    "ZhangZagier82a.UpperNumSpec._sizeOf_1": "29cf46ef34f4661ddb36230755606bbc3717025b683fa5e281133d84912d42b6",
    "ZhangZagier82a.UpperNumSpec._sizeOf_inst": "6ffb09400094b8e0bd31b5739b6ca521135fe1841bc8f247281c1829f456de8e",
    "ZhangZagier82a.UpperNumSpec.casesOn": "c81378c1a0f88cb59257ff7c1ac78210bf26da5ffb92410fc0632fa7b92eb4b8",
    "ZhangZagier82a.UpperNumSpec.ctorIdx": "3027f69c75f111cf3add0c4933c4a2b47d578d37367fd9df0c2a082861379721",
    "ZhangZagier82a.UpperNumSpec.deg": "bee16f4c526d150e821cbb0a3be0f7b83510585b928344e8679eea14fe821e65",
    "ZhangZagier82a.UpperNumSpec.lc": "482b0d5978cad4954e68c88ed913a26fa56e2e5a1ab6e50d287fcbe82ad1d53c",
    "ZhangZagier82a.UpperNumSpec.mk": "2fa0cef9cf267788d6c657abd0389f6a929d817ec869450b54ba8c48938aea14",
    "ZhangZagier82a.UpperNumSpec.mk._flat_ctor": "7fe9f4b45e1acf858fcb9665a190540a644a58e26019531f132dac538088d11c",
    "ZhangZagier82a.UpperNumSpec.mk.noConfusion": "627876e0cc78e01b881248df559ec6b52a06db420cd88d8ccb8a60933b589bbe",
    "ZhangZagier82a.UpperNumSpec.noConfusion": "d6291467aa31ea27f57f12ad95f8e1de8352f882d7139b2bf4cbc0dcb0ac0eea",
    "ZhangZagier82a.UpperNumSpec.noConfusionType": "9ffb67bdc6be5bee78d6a1023cf44ed55c0c94c33f0d55058202c9c87ff345d4",
    "ZhangZagier82a.UpperNumSpec.qDen": "07885058ad2cfecba3ac0f35bec1e3239c6e5f346f6db18b9ac5f21ee2d09191",
    "ZhangZagier82a.UpperNumSpec.qNum": "095e4607cfad924fa0003759e70b830e0ba4a5cf92cf51aa11c0163b8beb0ce7",
    "ZhangZagier82a.UpperNumSpec.rec": "1c647781a5643f005717eec262e195ef905582d1055576609fbccc89c5196a6d",
    "ZhangZagier82a.UpperNumSpec.recOn": "e73997b1946b832b4703b3bff191ff49596394714cedbbbbf4304ff58626c1a0",
    "ZhangZagier82a.allDenMonicPos": "aa7c760f0af1766ba6c7aae3c52ef9e2100bb74791e553dd7235a1b036861de2",
    "ZhangZagier82a.allDistinctCoeffs": "5597d7580689c6088b254c871e7a5c846616fb85156001f65430b0be3ae2b5e4",
    "ZhangZagier82a.allDistinctCoeffs._f": "777c59a65aa0b3216bc74ca1e47c5cbbcc2f6dfbc088141b6855a555cc3bb501",
    "ZhangZagier82a.allDistinctCoeffs._sunfold": "85b8dbe39e516b4d1399a5aa8d92a120c1c4303c907d1cc317d766d9167f7c1f",
    "ZhangZagier82a.allDistinctCoeffs.match_1": "64a990a55313d9588d53cd24726571b1f99fcfcd3877d4ffc576db853abc21da",
    "ZhangZagier82a.conjC": "7292570811700460be77745cb8ebffa4baef13bf79077f915a079347de8fcac4",
    "ZhangZagier82a.instDecidableEqLowerPolySpec": "b58ae6293a8ebe1ce20690957290eab868051731d90c9fee3d37ee3838129996",
    "ZhangZagier82a.instDecidableEqLowerPolySpec.decEq": "49813a62b39011f6c172b4e77382493110c02da1d5a52a9d75fce71355351176",
    "ZhangZagier82a.instDecidableEqLowerPolySpec.decEq.match_1": "62177f527b192725483d2a4916390c202f80614340b0cf2d2452f5f6dfb9dcfa",
    "ZhangZagier82a.instDecidableEqScaledC": "325b5fc6110e5093bf4c46ab3c8c0b46d4992cd7d51be53541eadbacd1e7f23d",
    "ZhangZagier82a.instDecidableEqScaledC.decEq": "0a25b36d6a9d5d04e2bd983aca217ef7ed6a4ed0e457e164cf15d9e3791c0236",
    "ZhangZagier82a.instDecidableEqScaledC.decEq.match_1": "6013e340971973353de1194fe78c7e5338d54720ed7f493f0a87cc9cc6c4fa8e",
    "ZhangZagier82a.instDecidableEqUpperDenSpec": "7b8f52b3ab0eaf3b587d40b0599e39e7017bcafe3455af3edef9e086971f67d7",
    "ZhangZagier82a.instDecidableEqUpperDenSpec.decEq": "99790ac77358b9ea278a7be6cb58ff85e6e709ba25d8ac0ab28c2519b04ff018",
    "ZhangZagier82a.instDecidableEqUpperDenSpec.decEq.match_1": "5727f53a11a869a0e8a4871865007d92c9d429243537ef7e11b9aa53dfda6ba2",
    "ZhangZagier82a.instDecidableEqUpperNumSpec": "a101921603703dfc7285ae02fbc66653e6a546604b9c0ce96d8d150443d88af9",
    "ZhangZagier82a.instDecidableEqUpperNumSpec.decEq": "f117735fc7612f0754399e8fff766e8e01f9e5cb7e4fb157d2bd399b96f04655",
    "ZhangZagier82a.instDecidableEqUpperNumSpec.decEq.match_1": "a077fa97daa6fd7f65b3cc38140b55c9f24ae4b2f83be994697ba897bc07e971",
    "ZhangZagier82a.instReprLowerPolySpec": "9c882c108580faaa0ddbad49194e4dfb5c49272106e516d0cbf0f8636f676d27",
    "ZhangZagier82a.instReprLowerPolySpec.repr": "f46587289c70574faa3b8e053a2817e17444d6e7c81eb96c550dfabb3023c697",
    "ZhangZagier82a.instReprScaledC": "65bac5bea61959753657437c8ee42f5d2e0b5f8b1e4323be6e7921305a56013f",
    "ZhangZagier82a.instReprScaledC.repr": "512f14bb03bbe562a9259ba9c45c9476048cbf273b49c4372e226bfb71b9179e",
    "ZhangZagier82a.instReprUpperDenSpec": "a3fc0adf520ecdc647fd3f44f1ede024d2c249313555aca2672aff092c69f824",
    "ZhangZagier82a.instReprUpperDenSpec.repr": "aa5fdbcfea32b148e57a39184eee924f91db787b581915f398c7cfdb1a20593d",
    "ZhangZagier82a.instReprUpperNumSpec": "805c1783f487d9ed8e63fd614ed5413ee2625eaf0a7e565dfda329f1b92712db",
    "ZhangZagier82a.instReprUpperNumSpec.repr": "0f2326bf026188af58e09282deafca95254aac4cde2350d7a59c2190b8ff0d0d",
    "ZhangZagier82a.invOneMinus": "0ff75b507c49476ded5bd96c606cc0d9974b28963ad38332818dc0612f7d47cd",
    "ZhangZagier82a.isPrimitivePosLead": "a9e6117cbdb1c22fd92f012230398a28d42e55d0fda6452326bbbfd1c01a9a20",
    "ZhangZagier82a.lastCoeff": "30ea3387cc4c2ce90e2472b5d997f60a3607a252593e8f5b9f7d18f4a8119d9e",
    "ZhangZagier82a.lastCoeff._f": "7434f63ad7a04b16d750a6869ebe0cc284ab7c3b1b00bddd6e9e0bb58f296d6f",
    "ZhangZagier82a.lastCoeff._sparseCasesOn_1": "11f066049d784d1eb08094af47ac7e28b94f1484ab27e8e02da5fa2111315080",
    "ZhangZagier82a.lastCoeff._sunfold": "97b11a0adf9fe4f9b05f0fb4e7d79d29d3a312ba90af955cd8ee32436fd3aaed",
    "ZhangZagier82a.lastCoeff.match_1": "f2ca2045595eacdc73b7cd043574650eb3163334c287a9558271f16627dbc1a3",
    "ZhangZagier82a.listGcd": "d1a0092ee55f5cb1c0be0aa960ba8c362fd90182d1226a2377a19d604c7174ab",
    "ZhangZagier82a.listGcd._f": "ebcc469000b527a86192383e0eb101d5a0cbe0adf697de03f7f1f7f44d1a723c",
    "ZhangZagier82a.listGcd._sunfold": "c71e216e3a3074cff134c79a90ddda4eed1d726c92ad7311c089c7b1f8fa7a06",
    "ZhangZagier82a.listGcd.match_1": "20d57303c46941b4ace697538109fd10f4f55a0764b37a8519b235878e593de0",
    "ZhangZagier82a.lowerA0Num": "210473b17ba1c1fc7c7157f39f9edde173e5531b4e9765836fdc9d41dc751c23",
    "ZhangZagier82a.lowerBudgetNum": "80aa208c35afaccdb0750e2984901ab3968dfdc64342201ea5ddff5995067472",
    "ZhangZagier82a.lowerCertStructuralValid": "be5b99a2dd546d1db919af30c0a1c2949789cd221cd6183ca60ebb598ed2d322",
    "ZhangZagier82a.lowerDenom": "b65f6387b1a61d4e0fe6ea2cb36d9fdf01810be3465952f5502eaba428533b77",
    "ZhangZagier82a.lowerRecordPolys": "9b5fda4dd9c97bd7696c277eeefa53b9c94ac79f719b9ae93008f90803eafd09",
    "ZhangZagier82a.lowerTargetDen": "d96601ff667f971b293d94d22d57ac6fd87b3712233487f4c5d9084d10f4c98d",
    "ZhangZagier82a.lowerTargetNum": "1987763b25e8a7e82f3a1603bd13e0a5a264a0c029a81ea6b65a993e9e7e0711",
    "ZhangZagier82a.normSqNum": "a50cf85ed963ffbc30eb3b0587771e6711d69dc56dc170d78ba07e1331823756",
    "ZhangZagier82a.oneMinusNormSqNum": "71fa382a9654870091daf184e528fa687eaf6a93fe9e04c471bc1261445ff57f",
    "ZhangZagier82a.qLe": "a94f752771e09dd013d6fa2de9e71266dcd7f2321b320cb9a4330370bef4f4a6",
    "ZhangZagier82a.qLt": "a49b6719bb508a10dd55f301bcce4cd6616683ffbd8d58ed075665329f22cf38",
    "ZhangZagier82a.toFundamentalDomain": "d0bfc99a9cab1d132a64d55684deb85faf33bbc594764bb105adca90264e7acf",
    "ZhangZagier82a.upperCertStructuralValid": "48d0037f9ed9b0e26f01533bbedb750ccbe70730287dd04199dfa024b267bad7",
    "ZhangZagier82a.upperNumDegScaled": "d7533a1aa1e1cb779f635c2f4dbb7cc208ddd644d30bbaf766acbe71bf6021d1",
    "ZhangZagier82a.upperQDen": "fd2dd75bbae36c320dc13853f0f36eab1c998c2909edbbd06324c741e1b767a5",
    "ZhangZagier82a.upperRecordDens": "8955ce0df99d82035ed379d06e5eb26629ae9fedb32feacc63ec133f23733bc8",
    "ZhangZagier82a.upperRecordNums": "fb396035fe85fbbc165646b46fd4e7c5c96065a51b86027378e080961f597ff9",
    "ZhangZagier82a.upperTargetDen": "45e2b9e3503865e7325a89def366b5ce7effbb361e0dd45a5e8b96f003b50b25",
    "ZhangZagier82a.upperTargetNum": "55f9e174a104962e960e196a45c2d1b5512959467e288de55445ebdda390e737",
    "ZhangZagier82a.upperTotalDegree": "062b4a822b8a0a9f46d9cfcebfc808f3d3dca8378deee509dd14aaf9af7aa0d4"
}

PINNED_LEAN_HELPER_BUNDLE_SHA256 = "be591109ccdac83617752f0d5b6e3be10ed0cb8939135a7cc6831b4564441df6"

FORBIDDEN_LEAN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bofReduceBool\b",
    r"\btrustCompiler\b",
    r"\bimplemented_by\b",
    r"@\[extern\b",
    r"\baxiom\b",
    r"\bopaque\b",
    r"\bunsafe\b",
    r"\bClassical\.choice\b",
]


class VerificationError(Exception):
    """Raised on any verification failure (never uses Python assert)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


# ---------------------------------------------------------------------------
# Stage 0: AST Zero-Assert Audit, Manifest & SHA256SUMS.txt Integrity
# ---------------------------------------------------------------------------

def check_zero_asserts() -> None:
    src_path = Path(__file__).resolve()
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(n_assert == 0, f"Found {n_assert} Python AST assert statement(s) in {src_path.name}")


def check_manifest_and_sha256(plant: int = 0) -> int:
    actual_files: list[str] = []
    actual_dirs: list[str] = []
    for dp, dns, fns in os.walk(BUNDLE_ROOT):
        p = Path(dp)
        for d in dns:
            actual_dirs.append(str((p / d).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
        for fn in fns:
            actual_files.append(str((p / fn).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
    actual_files.sort()
    actual_dirs.sort()

    if plant == 2:
        actual_files = sorted(actual_files + ["stray_unmanifested_file.txt"])

    require(
        actual_files == EXPECTED_FILES,
        f"Bundle file manifest mismatch: got {actual_files}, expected {EXPECTED_FILES}",
    )
    require(
        actual_dirs == EXPECTED_DIRS,
        f"Bundle directory manifest mismatch: got {actual_dirs}, expected {EXPECTED_DIRS}",
    )

    sums_text = SHA256SUMS_PATH.read_text(encoding="utf-8")
    listed: dict[str, str] = {}
    for line_no, raw_ln in enumerate(sums_text.splitlines(), 1):
        s = raw_ln.strip()
        if not s:
            continue
        m = re.fullmatch(r"([0-9a-f]{64})\s+(.+)", s)
        require(m is not None, f"Malformed SHA256SUMS.txt line {line_no}: {s!r}")
        digest, rel = m.group(1), m.group(2).strip().replace("\\", "/")
        require(rel not in listed, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        listed[rel] = digest

    expected_sealed = sorted(rel for rel in EXPECTED_FILES if rel != "SHA256SUMS.txt")
    require(
        sorted(listed.keys()) == expected_sealed,
        f"SHA256SUMS.txt coverage mismatch: got {sorted(listed.keys())}, expected {expected_sealed}",
    )

    if plant == 1:
        listed["README.md"] = "0" * 64

    for rel, want in sorted(listed.items()):
        got = sha256_file(BUNDLE_ROOT / rel)
        require(got == want, f"SHA-256 mismatch on {rel}: got {got}, expected {want}")

    for rel, want in sorted(EXPECTED_DATA_SHA256.items()):
        got = sha256_file(BUNDLE_ROOT / rel)
        require(got == want, f"Pinned data SHA-256 mismatch on {rel}: got {got}, expected {want}")

    return len(listed)


# ---------------------------------------------------------------------------
# Stage 1: Pure-Python Stdlib Lower-Bound Certificate & Receipt Verification
# ---------------------------------------------------------------------------

def parse_c82f1(path: Path) -> dict:
    lines = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    require(len(lines) >= 3 and lines[0] == "C82F1", f"Invalid C82F1 header in {path}")
    hdr = lines[1].split()
    require(len(hdr) == 7, f"Invalid header token count: {len(hdr)}")
    denom, target_num, grid_n, ep0, ep1, n_polys, K = [int(x) for x in hdr]
    require(ep0 == 0 and ep1 == 1, f"Expected endpoints 0 1, got {ep0} {ep1}")
    expected_lines = 2 + n_polys + (K + 1)
    require(len(lines) == expected_lines, f"Trailing or missing data: got {len(lines)}, expected {expected_lines}")

    polys = []
    for i in range(n_polys):
        toks = [int(x) for x in lines[2 + i].split()]
        require(len(toks) >= 3, f"Malformed polynomial line {i}")
        w_num, deg = toks[0], toks[1]
        coeffs = toks[2:]
        require(len(coeffs) == deg + 1, f"Polynomial {i} degree mismatch: deg={deg}, coeffs={len(coeffs)}")
        polys.append({"weight_num": w_num, "deg": deg, "coeffs_asc": coeffs})

    a_nums = []
    for k in range(K + 1):
        toks = lines[2 + n_polys + k].split()
        require(len(toks) == 1, f"Malformed Fourier coeff line {k}")
        a_nums.append(int(toks[0]))

    return {
        "denom": denom,
        "target_num": target_num,
        "target_den": denom,
        "grid_n": grid_n,
        "polys": polys,
        "K": K,
        "a_nums": a_nums,
    }


def validate_lower_structural_exact(cert: dict) -> dict:
    D = int(cert["denom"])
    target_num = int(cert["target_num"])
    target_den = int(cert.get("target_den", D))
    K = int(cert["K"])
    polys = cert["polys"]
    a_nums = [int(x) for x in cert["a_nums"]]

    require(D > 0 and target_den > 0, "Non-positive denominator in lower certificate")
    require(K >= 0 and len(a_nums) == K + 1, "Invalid K or a_nums length in lower certificate")
    a0_num = a_nums[0]
    require(a0_num >= 0, "Negative measure mass a0")
    if K > 0:
        require(a0_num > 0, "Zero measure mass a0 with K > 0")

    seen_polys: set[tuple[int, ...]] = set()
    budget_num = a0_num
    for idx, p in enumerate(polys):
        w_num = int(p["weight_num"])
        deg = int(p["deg"])
        coeffs = [int(x) for x in p["coeffs_asc"]]
        require(w_num > 0, f"Polynomial {idx} weight must be positive, got {w_num}")
        require(deg >= 1 and len(coeffs) == deg + 1, f"Polynomial {idx} invalid degree/coefficients")
        require(coeffs[-1] > 0, f"Polynomial {idx} leading coefficient must be positive, got {coeffs[-1]}")
        g = 0
        for c in coeffs:
            g = math.gcd(g, abs(c))
        require(g == 1, f"Polynomial {idx} is not primitive (gcd={g})")
        key = tuple(coeffs)
        require(key not in seen_polys, f"Duplicate polynomial {idx} in lower certificate")
        seen_polys.add(key)
        budget_num += w_num * deg

    require(budget_num < D, f"Strict degree budget violated: B = {budget_num}/{D} >= 1")
    return {
        "D": D,
        "K": K,
        "n_polys": len(polys),
        "budget_num": budget_num,
        "slack_num": D - budget_num,
        "target_frac": Fraction(target_num, target_den),
    }


def parse_arb_ball_endpoints(ball_str: str) -> tuple[decimal.Decimal, decimal.Decimal]:
    decimal.getcontext().prec = 110
    m = re.search(
        r"\[\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*\+/-\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*\]",
        ball_str,
    )
    require(m is not None, f"Malformed Arb ball string: {ball_str!r}")
    c = decimal.Decimal(m.group(1))
    r = decimal.Decimal(m.group(2))
    return c - r, c + r


def run_stage_1_lower_stdlib(plant: int = 0) -> dict:
    cert = parse_c82f1(LOWER_CERT_PATH)
    ljson = json.loads(LOWER_JSON_PATH.read_text(encoding="utf-8"))
    require(
        cert["denom"] == ljson["denom"]
        and cert["target_num"] == ljson["target_num"]
        and cert["K"] == ljson["K"]
        and cert["polys"] == ljson["polys"]
        and cert["a_nums"] == ljson["a_nums"],
        "Mismatch between data/lower_record_K1600.cert and data/lower_certificate.json",
    )

    if plant == 3:
        cert = copy.deepcopy(cert)
        cert["a_nums"][0] += 4897955330575436  # B == 1
    elif plant == 4:
        cert = copy.deepcopy(cert)
        cert["polys"][1]["coeffs_asc"] = [-2, 2]  # non-primitive gcd = 2
    elif plant == 5:
        cert = copy.deepcopy(cert)
        cert["polys"][1]["coeffs_asc"] = [1, -1]  # negative leading coeff
    elif plant == 6:
        cert = copy.deepcopy(cert)
        cert["polys"].append(copy.deepcopy(cert["polys"][0]))  # duplicate

    st = validate_lower_structural_exact(cert)
    require(st["D"] == 10**16, f"Unexpected lower denom: {st['D']}")
    require(st["K"] == 1600 and st["n_polys"] == 5, f"Unexpected K/n_polys: {st}")
    require(st["budget_num"] == 5102044669424564, f"Budget numerator mismatch: {st['budget_num']}")
    require(st["slack_num"] == 4897955330575436, f"Budget slack mismatch: {st['slack_num']}")
    require(st["target_frac"] == Fraction(999329, 4000000), f"Lower target mismatch: {st['target_frac']}")
    require(Fraction(24874, 100000) < st["target_frac"], "Target fails to beat Flammang 2018")
    require(Fraction(19518, 78125) < st["target_frac"], "Target fails to beat PR #440")
    require(st["target_frac"] < Fraction(1, 4), "Target must lie strictly below 1/4")

    # Exact high-precision Decimal same-circle energy sum -sum_{k=1}^{1600} a_k^2 / k
    decimal.getcontext().prec = 80
    D_dec = decimal.Decimal(st["D"])
    D2_dec = D_dec * D_dec
    same_sum = decimal.Decimal(0)
    for k in range(1, st["K"] + 1):
        ak = decimal.Decimal(cert["a_nums"][k])
        same_sum -= (ak * ak) / (D2_dec * decimal.Decimal(k))
    require(same_sum < decimal.Decimal(0), f"Same-circle sum must be strictly negative, got {same_sum}")

    # Validate receipt outward-rounding invariants & hashes
    rec = json.loads(RECEIPT_JSON_PATH.read_text(encoding="utf-8"))
    rl = rec["record_lower"]
    require(rl["file"] == "data/lower_record_K1600.cert", "Receipt lower file path mismatch")
    require(rl["sha256"] == EXPECTED_DATA_SHA256["data/lower_record_K1600.cert"], "Receipt lower cert sha256 mismatch")
    require(rl["json_sha256"] == EXPECTED_DATA_SHA256["data/lower_certificate.json"], "Receipt lower json sha256 mismatch")
    require(rl["budget_exact"] == "5102044669424564/10000000000000000", "Receipt lower budget_exact mismatch")
    lo_ball_lo, _ = parse_arb_ball_endpoints(rl["global_circle_min_lower_str"])
    stored_lo_dec = decimal.Decimal.from_float(float(rl["global_circle_min_lower"]))
    require(
        stored_lo_dec <= lo_ball_lo,
        f"Receipt global_circle_min_lower {rl['global_circle_min_lower']!r} exceeds Arb ball lower endpoint",
    )
    require(
        stored_lo_dec > decimal.Decimal(999329) / decimal.Decimal(4000000),
        "Receipt global_circle_min_lower does not strictly exceed 999329/4000000",
    )

    return {
        "K": st["K"],
        "n_polys": st["n_polys"],
        "budget_exact": f"{st['budget_num']}/{st['D']}",
        "same_sum_approx": float(same_sum),
    }


# ---------------------------------------------------------------------------
# Stage 2: Pure-Python Stdlib Upper-Bound Certificate, Exact 190-Pair GCD & Lean Parity
# ---------------------------------------------------------------------------

def _poly_trim_mod(p: list[int], mod: int) -> list[int]:
    q = [c % mod for c in p]
    while q and q[-1] == 0:
        q.pop()
    return q


def _poly_gcd_mod_prime(a_asc: list[int], b_asc: list[int], p: int) -> list[int]:
    a = _poly_trim_mod(a_asc, p)
    b = _poly_trim_mod(b_asc, p)
    while b:
        deg_b = len(b) - 1
        inv_lb = pow(b[-1], p - 2, p)
        while len(a) >= len(b):
            shift = len(a) - len(b)
            factor = (a[-1] * inv_lb) % p
            if factor:
                for i in range(deg_b + 1):
                    a[shift + i] = (a[shift + i] - factor * b[i]) % p
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    return a


def _poly_gcd_exact_q(a_asc: list[int], b_asc: list[int]) -> list[Fraction]:
    a = [Fraction(x) for x in a_asc]
    b = [Fraction(x) for x in b_asc]
    while a and a[-1] == 0:
        a.pop()
    while b and b[-1] == 0:
        b.pop()
    while b:
        deg_b = len(b) - 1
        lb = b[-1]
        while len(a) >= len(b):
            shift = len(a) - len(b)
            factor = a[-1] / lb
            for i in range(deg_b + 1):
                a[shift + i] -= factor * b[i]
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    return a


def polys_coprime_exact_stdlib(a_asc: list[int], b_asc: list[int]) -> bool:
    """Exact proof of gcd(a, b) == 1 in Q[w] using pure Python stdlib.
    If gcd_{F_p}(a mod p, b mod p) has degree 0 for any prime p not dividing lc(a)*lc(b),
    then by Gauss's lemma gcd_{Q[w]}(a, b) == 1 rigorously. Falls back to exact Fraction GCD."""
    lc_a = abs(a_asc[-1])
    lc_b = abs(b_asc[-1])
    for p in (1000000007, 1000000009, 1000000021):
        if lc_a % p == 0 or lc_b % p == 0:
            continue
        g_mod = _poly_gcd_mod_prime(a_asc, b_asc, p)
        if len(g_mod) == 1:
            return True
    g_q = _poly_gcd_exact_q(a_asc, b_asc)
    return len(g_q) == 1


def validate_upper_structural_exact(cert: dict) -> dict:
    dens = cert["denominator"]
    nums = cert["numerator"]
    require(bool(dens), "Empty denominator list in upper certificate")

    den_list = []
    D_exact = 0
    for j, d_item in enumerate(dens):
        c_desc = [int(x) for x in d_item["coeffs_desc"]]
        require(bool(c_desc) and c_desc[0] == 1, f"Denominator {j} is not monic: lc={c_desc[0] if c_desc else None}")
        mult = int(d_item["multiplicity"])
        require(mult > 0, f"Denominator {j} non-positive multiplicity {mult}")
        deg = len(c_desc) - 1
        require(deg >= 1 and deg == int(d_item["deg"]), f"Denominator {j} degree mismatch")
        D_exact += mult * deg
        den_list.append((d_item.get("name", f"D{j}"), list(reversed(c_desc)), mult, deg, c_desc[0]))

    num_list = []
    deg_A_frac = Fraction(0)
    for i, n_item in enumerate(nums):
        c_desc = [int(x) for x in n_item["coeffs_desc"]]
        require(bool(c_desc) and c_desc[0] > 0, f"Numerator {i} non-positive leading coefficient")
        q_num = int(n_item["q_num"])
        q_den = int(n_item["q_den"])
        require(q_num > 0 and q_den > 0, f"Numerator {i} non-positive rational exponent")
        q_frac = Fraction(q_num, q_den)
        if "q_rational" in n_item:
            require(Fraction(n_item["q_rational"]) == q_frac, f"Numerator {i} q_rational mismatch")
        deg = len(c_desc) - 1
        require(deg >= 1 and deg == int(n_item["deg"]), f"Numerator {i} degree mismatch")
        deg_A_frac += q_frac * deg
        num_list.append((n_item.get("name", f"N{i}"), list(reversed(c_desc)), q_num, q_den, deg, c_desc[0]))

    require(deg_A_frac < Fraction(D_exact), f"H2 violated: deg A = {deg_A_frac} >= D = {D_exact}")

    pairs_checked = 0
    for n_name, s_asc, _, _, _, _ in num_list:
        for d_name, r_asc, _, _, _ in den_list:
            require(
                polys_coprime_exact_stdlib(s_asc, r_asc),
                f"H3 violated: gcd({n_name}, {d_name}) is nontrivial",
            )
            pairs_checked += 1

    return {
        "D_exact": D_exact,
        "deg_A_frac": deg_A_frac,
        "n_dens": len(den_list),
        "n_nums": len(num_list),
        "pairs_checked": pairs_checked,
        "den_specs": [(d[3], d[2], d[4]) for d in den_list],
        "num_specs": [(n[4], n[2], n[3], n[5]) for n in num_list],
    }


def check_lean_data_parity(lower_cert: dict, upper_st: dict) -> None:
    lean_src = (LEAN_DIR / "ZhangZagier82aCertified.lean").read_text(encoding="utf-8")
    require(f"def lowerDenom : Nat := {lower_cert['denom']}" in lean_src, "Lean lowerDenom mismatch")
    require(f"def lowerA0Num : Nat := {lower_cert['a_nums'][0]}" in lean_src, "Lean lowerA0Num mismatch")
    for p in lower_cert["polys"]:
        coeffs_s = "[" + ", ".join(str(x) for x in p["coeffs_asc"]) + "]"
        pat = rf"weightNum\s*:=\s*{p['weight_num']}\s*,\s*deg\s*:=\s*{p['deg']}\s*,\s*coeffsAsc\s*:=\s*{re.escape(coeffs_s)}"
        require(re.search(pat, lean_src) is not None, f"Lean missing lower polynomial spec {p}")
    for deg, mult, lc in upper_st["den_specs"]:
        pat = rf"deg\s*:=\s*{deg}\s*,\s*mult\s*:=\s*{mult}\s*,\s*lc\s*:=\s*{lc}"
        require(re.search(pat, lean_src) is not None, f"Lean missing upper denominator spec {(deg, mult, lc)}")
    for deg, qn, qd, lc in upper_st["num_specs"]:
        pat = rf"deg\s*:=\s*{deg}\s*,\s*qNum\s*:=\s*{qn}\s*,\s*qDen\s*:=\s*{qd}\s*,\s*lc\s*:=\s*{lc}"
        require(re.search(pat, lean_src) is not None, f"Lean missing upper numerator spec {(deg, qn, qd, lc)}")


def run_stage_2_upper_stdlib(plant: int = 0) -> dict:
    ub = json.loads(UPPER_JSON_PATH.read_text(encoding="utf-8"))
    if plant == 7:
        ub = copy.deepcopy(ub)
        ub["denominator"][0]["coeffs_desc"][0] = 2  # non-monic
    elif plant == 8:
        ub = copy.deepcopy(ub)
        ub["numerator"][0]["q_num"] = int(ub["numerator"][0]["q_num"]) + 10**14
        ub["numerator"][0]["q_rational"] = f"{ub['numerator'][0]['q_num']}/{ub['numerator'][0]['q_den']}"
    elif plant == 9:
        ub = copy.deepcopy(ub)
        idx_deg28 = [i for i, n in enumerate(ub["numerator"]) if n["deg"] == 28][0]
        ub["numerator"][idx_deg28]["coeffs_desc"] = copy.deepcopy(ub["denominator"][0]["coeffs_desc"])

    st = validate_upper_structural_exact(ub)
    require(st["D_exact"] == 99999964, f"Upper D_exact mismatch: {st['D_exact']}")
    require(st["deg_A_frac"] == Fraction(97104926568715, 1048576), f"Upper deg_A mismatch: {st['deg_A_frac']}")
    require(st["n_dens"] == 10 and st["n_nums"] == 19 and st["pairs_checked"] == 190, "Upper factor count mismatch")
    require(Fraction(999329, 4000000) < Fraction(253383, 1000000) < Fraction(2534449, 10000000), "Upper bracket mismatch")

    # Cross-check receipt upper fields & outward rounding
    rec = json.loads(RECEIPT_JSON_PATH.read_text(encoding="utf-8"))
    ru = rec["record_upper"]
    require(ru["file"] == "data/upper_certificate.json", "Receipt upper file path mismatch")
    require(ru["sha256"] == EXPECTED_DATA_SHA256["data/upper_certificate.json"], "Receipt upper sha256 mismatch")
    require(ru["D_exact"] == 99999964 and ru["deg_A_exact"] == "97104926568715/1048576", "Receipt upper degree mismatch")
    _, hi_ball_hi = parse_arb_ball_endpoints(ru["total_upper_str"])
    decimal.getcontext().prec = 110
    stored_hi_dec = decimal.Decimal.from_float(float(ru["total_upper"]))
    require(
        stored_hi_dec >= hi_ball_hi,
        f"Receipt total_upper {ru['total_upper']!r} is below Arb ball upper endpoint",
    )
    require(
        stored_hi_dec < decimal.Decimal(253383) / decimal.Decimal(1000000),
        "Receipt total_upper is not strictly below 253383/1000000",
    )

    lower_cert = parse_c82f1(LOWER_CERT_PATH)
    check_lean_data_parity(lower_cert, st)
    return st


# ---------------------------------------------------------------------------
# Stage 3: Manuscript, README & Citation Parity
# ---------------------------------------------------------------------------

def run_stage_3_parity(plant: int = 0) -> dict:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")

    if plant == 10:
        ms = ms.replace("999,329", "999,999", 1)

    for bad_tok in (
        "Yinchun Qu", "Zhang (1992)", "non-effective convergence", "exhaustive searches",
        "Theorem 4.1", "explaining why", "D:\\", "C:\\", "S:\\",
    ):
        require(bad_tok not in ms, f"Forbidden stale or local token {bad_tok!r} found in MANUSCRIPT.md")
        require(bad_tok not in rd, f"Forbidden stale or local token {bad_tok!r} found in README.md")

    ms_required = [
        "gcy-p77-zhang-zagier-82a-v1",
        "root cryptographic integrity anchor",
        "0.24983225",
        "999,329",
        "0.253383",
        "99,999,964",
        "5,102,044,669,424,564",
        "98,323",
        "5,229",
        "184",
        "119",
        "4.34.1",
        "PAPER PROOF (UNREFEREED)",
        "OPEN",
        "0.2519694759*",
        "0.2498304*",
        "0.2534449",
        "0.24874",
        "J. I. Burgos Gil, R. Menares, B. Qu, and M. Sombra",
        "S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. 8 (1995)",
        "J.-P. Serre",
        "Aguirre",
        "arXiv:2111.12660",
        "1984",
        "0.39679",
        "Proposition 4.1",
        "arithmetic guard",
        "hand-transcribed",
        "sanity check",
        "2e24",
        "finite exceptional set",
    ]
    for tok in ms_required:
        require(tok in ms, f"MANUSCRIPT.md missing required parity token: {tok!r}")

    rd_required = [
        "gcy-p77-zhang-zagier-82a-v1",
        "root cryptographic integrity anchor",
        "0.24983225",
        "0.253383",
        "0.2519694759*",
        "0.2498304*",
        "98,323",
        "5,229",
        "184",
        "119",
        "4.34.1",
        "Proposition 4.1",
        "Aguirre",
        "1984",
        "sanity check",
        "2e24",
        "PAPER PROOF (UNREFEREED)",
        "OPEN",
    ]
    for tok in rd_required:
        require(tok in rd, f"README.md missing required parity token: {tok!r}")

    return {"tokens_checked": len(ms_required) + len(rd_required)}


# ---------------------------------------------------------------------------
# Stage 4: Isolated `python -O -I` Planted Python Negative Controls
# ---------------------------------------------------------------------------

def run_planted_python_subprocesses(control_ids: list[int]) -> int:
    for cid in control_ids:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-I", str(Path(__file__).resolve()), "--plant", str(cid)],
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
            f"Planted Python control NC{cid} failed to reject cleanly (rc={proc.returncode}): "
            f"{proc.stdout[-200:]}\n{proc.stderr[-200:]}",
        )
        require(
            "VERIFICATION_FAILED:" in proc.stderr,
            f"Planted Python control NC{cid} lacked expected diagnostic prefix in stderr: {proc.stderr[-200:]}",
        )
    return len(control_ids)


# ---------------------------------------------------------------------------
# Stage 5: Full 256-Bit FLINT/Arb Global Certification (Lazy `flint` Import)
# ---------------------------------------------------------------------------

def _arb_lower_float_outward(flint_mod, x) -> float:
    lo_arb = flint_mod.arb(x.lower())
    f = float(lo_arb.mid())
    while not bool(flint_mod.arb(f) <= x):
        f = math.nextafter(f, -math.inf)
    return f


def _arb_upper_float_outward(flint_mod, x) -> float:
    hi_arb = flint_mod.arb(x.upper())
    f = float(hi_arb.mid())
    while not bool(flint_mod.arb(f) >= x):
        f = math.nextafter(f, math.inf)
    return f


def certify_lower_bound_arb(cert: dict, prec: int = 256, max_depth: int = 28, init_panels: int = 6144) -> dict:
    try:
        import flint  # noqa: PLC0415 (lazy import for zero-install --exact-stdlib mode)
    except ImportError as exc:
        raise VerificationError(
            "Stage 5 requires python-flint (FLINT/Arb). Install python-flint or pass --exact-stdlib."
        ) from exc

    def arb_is_gt(a, b) -> bool:
        return bool(a > b)

    def arb_is_lt(a, b) -> bool:
        return bool(a < b)

    t0 = time.perf_counter()
    old_prec = flint.ctx.prec
    flint.ctx.prec = prec
    try:
        st = validate_lower_structural_exact(cert)
        D = st["D"]
        target_num = int(cert["target_num"])
        target_den = int(cert.get("target_den", D))
        K = st["K"]
        polys = cert["polys"]
        a_nums = [int(x) for x in cert["a_nums"]]
        a0_num = a_nums[0]
        budget_num = st["budget_num"]

        c_arbs = []
        Q_acb_polys = []
        for p in polys:
            c_arbs.append(flint.arb(int(p["weight_num"])) / flint.arb(D))
            Q_acb_polys.append(flint.acb_poly([flint.acb(int(x)) for x in p["coeffs_asc"]]))

        target_arb = flint.arb(target_num) / flint.arb(target_den)
        a0_arb = flint.arb(a0_num) / flint.arb(D)

        BLOCK_M = 64
        if a0_num > 0 and K > 0:
            D_arb = flint.arb(D)
            p_coeffs = [flint.acb(0)] + [flint.acb(a_nums[k]) / (D_arb * flint.arb(k)) for k in range(1, K + 1)]
            p1_coeffs = [flint.acb(a_nums[k]) / D_arb for k in range(1, K + 1)]
            p_blocks = [(b, flint.acb_poly(p_coeffs[b : b + BLOCK_M])) for b in range(0, len(p_coeffs), BLOCK_M)]
            p1_blocks = [(b, flint.acb_poly(p1_coeffs[b : b + BLOCK_M])) for b in range(0, len(p1_coeffs), BLOCK_M)]

            p_tail_abs = [flint.arb(0)] * len(p_blocks)
            acc_t = flint.arb(0)
            for idx_b in range(len(p_blocks) - 1, -1, -1):
                b0_idx = p_blocks[idx_b][0]
                b1_idx = min(len(p_coeffs), b0_idx + BLOCK_M)
                for k in range(max(1, b0_idx), b1_idx):
                    acc_t += abs(flint.arb(a_nums[k])) / (D_arb * flint.arb(k))
                p_tail_abs[idx_b] = acc_t

            p1_tail_abs = [flint.arb(0)] * len(p1_blocks)
            acc_t1 = flint.arb(0)
            for idx_b in range(len(p1_blocks) - 1, -1, -1):
                b0_idx = p1_blocks[idx_b][0]
                b1_idx = min(len(p1_coeffs), b0_idx + BLOCK_M)
                for k in range(b0_idx, b1_idx):
                    acc_t1 += abs(flint.arb(a_nums[k + 1])) / D_arb
                p1_tail_abs[idx_b] = acc_t1

            same_sum = flint.arb(0)
            P1_arb = flint.arb(0)
            P2_arb = flint.arb(0)
            for k in range(1, K + 1):
                ak = flint.arb(a_nums[k]) / D_arb
                abs_ak = abs(ak)
                same_sum -= (ak * ak) / flint.arb(k)
                P1_arb += abs_ak
                if k >= 2:
                    P2_arb += flint.arb(k - 1) * abs_ak
        else:
            p_blocks = p1_blocks = p_tail_abs = p1_tail_abs = None
            same_sum = flint.arb(0)
            P1_arb = flint.arb(0)
            P2_arb = flint.arb(0)

        pi_arb = flint.arb.pi()
        pi3_arb = pi_arb / flint.arb(3)
        I_unit = flint.acb(0, 1)
        half_arb = flint.arb("0.5")
        tail_cut = flint.arb(2) ** (-110)

        def eval_blocks_polar(blocks, tails, r_arb, phi_arb):
            u = r_arb * (I_unit * flint.acb(phi_arb)).exp()
            rM = r_arb ** BLOCK_M
            r_pow = flint.arb(1)
            acc = flint.acb(0)
            for idx_b, (b, poly_b) in enumerate(blocks):
                if b == 0:
                    acc += poly_b(u)
                else:
                    r_pow = r_pow * rM
                    rem = r_pow * tails[idx_b]
                    if arb_is_lt(rem, tail_cut):
                        rad_ball = flint.arb(0, rem.upper())
                        acc += flint.acb(rad_ball, rad_ball)
                        break
                    ang = flint.arb(b) * phi_arb
                    acc += (r_pow * (I_unit * flint.acb(ang)).exp()) * poly_b(u)
            return acc

        if a0_num == 0 or K == 0:
            E_ball = flint.arb(0)
            N_sim = 0
            B0_grid = None
        else:
            D_arb = flint.arb(D)
            H_r = [flint.arb(0)] * 5
            W_r = [flint.arb(0)] * 5
            for r in range(5):
                hr = a0_arb if r == 0 else flint.arb(0)
                wr = a0_arb * (flint.arb(2 * r + 1) ** r)
                for k in range(1, K + 1):
                    ak_abs = abs(flint.arb(a_nums[k])) / D_arb
                    hr += flint.arb(2) * ak_abs * (flint.arb(k) ** r)
                    wr += (ak_abs / flint.arb(k)) * (flint.arb(k + 2 * r) ** r)
                H_r[r] = hr
                W_r[r] = wr
            binom4 = [1, 4, 6, 4, 1]
            M4_arb = flint.arb(0)
            for r in range(5):
                M4_arb += flint.arb(binom4[r]) * H_r[r] * W_r[4 - r]

            N_sim = 49152
            while N_sim < 393216:
                h_try = pi_arb / flint.arb(N_sim)
                err_try = M4_arb * (h_try ** 4) / (flint.arb(180) * flint.arb(2) * a0_arb)
                if arb_is_lt(err_try, flint.arb("5e-9")):
                    break
                N_sim *= 2
            N_join = N_sim // 3
            h_sim = pi_arb / flint.arb(N_sim)
            simp_err = M4_arb * (h_sim ** 4) / flint.arb(180)

            dft_in = [flint.acb(0)] * (2 * N_sim)
            dft_in[0] = flint.acb(a0_arb)
            for k in range(1, K + 1):
                ak_c = flint.acb(a_nums[k]) / D_arb
                dft_in[k] = ak_c
                dft_in[2 * N_sim - k] = ak_c
            D_vals_c = flint.acb.dft(dft_in)

            pi_half = pi_arb * half_arb
            Vc_grid = [flint.arb(0)] * (N_sim + 1)
            f_grid = [flint.arb(0)] * (N_sim + 1)
            simp_sum = flint.arb(0)
            for j in range(1, N_sim + 1):
                w_simp = 1 if j == N_sim else (4 if (j & 1) else 2)
                t_j = pi_arb * flint.arb(j) / flint.arb(N_sim)
                t_half = t_j * half_arb
                r_raw = flint.arb(2) * t_half.sin()
                if j <= N_join:
                    phi_j = t_half - pi_half
                    Vc_j = -eval_blocks_polar(p_blocks, p_tail_abs, r_raw, phi_j).real
                else:
                    phi_j = pi_half - t_half
                    r_inv = flint.arb(1) / r_raw
                    fj = r_raw.log()
                    f_grid[j] = fj
                    Vc_j = a0_arb * fj - eval_blocks_polar(p_blocks, p_tail_abs, r_inv, phi_j).real
                Vc_grid[j] = Vc_j
                simp_sum += flint.arb(w_simp) * D_vals_c[j].real * Vc_j

            I_cross = simp_sum / flint.arb(3 * N_sim) + flint.arb(0, simp_err.upper())
            E_ball = (same_sum + I_cross) / (flint.arb(2) * a0_arb)

            p_dft_in = [flint.acb(0)] * (2 * N_sim)
            for k in range(1, K + 1):
                p_dft_in[k] = flint.acb(a_nums[k]) / (D_arb * flint.arb(k))
            pz_vals_c = flint.acb.dft(p_dft_in)
            B0_grid = [f_grid[j] - Vc_grid[j] + pz_vals_c[j].real + E_ball for j in range(N_sim + 1)]

        require(E_ball.is_finite(), f"Non-finite energy enclosure: {E_ball}")

        M2_B0_inner = flint.arb(2) * P2_arb + flint.arb(2) * P1_arb
        M2_B0_outer_trig = flint.arb(2) * P2_arb + flint.arb(4) * P1_arb
        one_minus_a0 = flint.arb(1) - a0_arb
        pi_half_arb = pi_arb * half_arb
        one_arb = flint.arb(1)

        def eval_B0_only(t_pt, inner: bool):
            t_half = t_pt * half_arb
            r_raw = flint.arb(2) * t_half.sin()
            if inner:
                phi_v = t_half - pi_half_arb
                pz = eval_blocks_polar(p_blocks, p_tail_abs, one_arb, t_pt)
                pv = eval_blocks_polar(p_blocks, p_tail_abs, r_raw, phi_v)
                return pz.real + pv.real + E_ball
            s_v = flint.arb(2) - flint.arb(2) * t_pt.cos()
            f_v = half_arb * s_v.log()
            phi_v = pi_half_arb - t_half
            r_inv = one_arb / r_raw
            pz = eval_blocks_polar(p_blocks, p_tail_abs, one_arb, t_pt)
            pv = eval_blocks_polar(p_blocks, p_tail_abs, r_inv, phi_v)
            return one_minus_a0 * f_v + pz.real + pv.real + E_ball

        def eval_B0_and_d1(t_pt, inner: bool):
            z_v = (I_unit * flint.acb(t_pt)).exp()
            t_half = t_pt * half_arb
            r_raw = flint.arb(2) * t_half.sin()
            if inner:
                phi_v = t_half - pi_half_arb
                pz = eval_blocks_polar(p_blocks, p_tail_abs, one_arb, t_pt)
                pv = eval_blocks_polar(p_blocks, p_tail_abs, r_raw, phi_v)
                p1z = eval_blocks_polar(p1_blocks, p1_tail_abs, one_arb, t_pt)
                p1v = eval_blocks_polar(p1_blocks, p1_tail_abs, r_raw, phi_v)
                return pz.real + pv.real + E_ball, (I_unit * z_v * (p1z - p1v)).real
            s_v = flint.arb(2) - flint.arb(2) * t_pt.cos()
            f_v = half_arb * s_v.log()
            f_d1 = t_pt.sin() / s_v
            phi_v = pi_half_arb - t_half
            r_inv = one_arb / r_raw
            v_v = r_inv * (I_unit * flint.acb(phi_v)).exp()
            pz = eval_blocks_polar(p_blocks, p_tail_abs, one_arb, t_pt)
            pv = eval_blocks_polar(p_blocks, p_tail_abs, r_inv, phi_v)
            p1z = eval_blocks_polar(p1_blocks, p1_tail_abs, one_arb, t_pt)
            p1v = eval_blocks_polar(p1_blocks, p1_tail_abs, r_inv, phi_v)
            val = one_minus_a0 * f_v + pz.real + pv.real + E_ball
            d1 = one_minus_a0 * f_d1 + (I_unit * z_v * (p1z + (v_v * v_v) * p1v)).real
            return val, d1

        def eval_F_point(t_pt, inner: bool):
            b0 = eval_B0_only(t_pt, inner)
            z_v = (I_unit * flint.acb(t_pt)).exp()
            w_v = z_v * (1 - z_v)
            acc = b0
            for c_j, qp in zip(c_arbs, Q_acb_polys):
                qa = abs(qp(w_v))
                if not (qa > 0):
                    return flint.arb(float("inf"))
                acc -= c_j * qa.log()
            return acc

        def verify_panel(t_L, t_R, inner: bool, depth: int, stats: dict):
            t_mid = (t_L + t_R) * half_arb
            h = flint.arb(((t_R - t_L) * half_arb).upper())
            b0_mid, b0_d1 = eval_B0_and_d1(t_mid, inner)
            if inner:
                M2_B0 = M2_B0_inner
            else:
                s_L = flint.arb(2) - flint.arb(2) * t_L.cos()
                M2_B0 = one_minus_a0 / flint.arb(s_L.lower()) + M2_B0_outer_trig

            b0_lb = b0_mid - abs(b0_d1) * h - half_arb * M2_B0 * (h * h)
            z0 = (I_unit * flint.acb(t_mid)).exp()
            z0_sq = z0 * z0
            w0 = z0 - z0_sq
            wp0 = I_unit * (z0 - 2 * z0_sq)
            rad_w = flint.arb((flint.arb(3) * h).upper())
            shift_poly = flint.acb_poly([w0, flint.acb(1)])

            poly_ub = flint.arb(0)
            all_pos = True
            q0_list, q1_0_list, q_lo_list, q1_b_list, q2_b_list = [], [], [], [], []
            for c_j, qp in zip(c_arbs, Q_acb_polys):
                qs = qp(shift_poly)
                d_q = qs.degree()
                q0 = qs[0]
                q1_0 = qs[1] if d_q >= 1 else flint.acb(0)
                err_q = flint.arb(0)
                q1_b = flint.arb(0)
                q2_b = flint.arb(0)
                rm2, rm1, rm = flint.arb(1), flint.arb(1), rad_w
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
                q_hi = qa0 + err_q
                q_lo = qa0 - err_q
                q0_list.append(q0)
                q1_0_list.append(q1_0)
                q_lo_list.append(q_lo)
                q1_b_list.append(q1_b)
                q2_b_list.append(q2_b)
                if not (q_lo > 0):
                    all_pos = False
                q_hi_pt = flint.arb(q_hi.upper())
                if q_hi_pt > 0:
                    poly_ub += c_j * q_hi_pt.log()
                else:
                    poly_ub = flint.arb(float("-inf"))

            lb_direct = b0_lb - poly_ub
            if lb_direct.is_finite() and arb_is_gt(lb_direct, target_arb):
                stats["panels_certified"] += 1
                stats["direct_hits"] += 1
                stats["max_depth_used"] = max(stats["max_depth_used"], depth)
                return flint.arb(lb_direct.lower())

            if all_pos:
                F_mid = b0_mid
                Fp_mid = b0_d1
                M2 = M2_B0
                for idx, c_j in enumerate(c_arbs):
                    q0 = q0_list[idx]
                    q1_0 = q1_0_list[idx]
                    F_mid -= c_j * abs(q0).log()
                    Fp_mid -= c_j * ((q1_0 * wp0) / q0).real
                    q_lo_pt = flint.arb(q_lo_list[idx].lower())
                    q1_b = q1_b_list[idx]
                    q2_b = q2_b_list[idx]
                    term_d2 = (flint.arb(9) * q2_b + flint.arb(5) * q1_b) / q_lo_pt + flint.arb(9) * (q1_b / q_lo_pt) ** 2
                    M2 += c_j * term_d2

                if F_mid.is_finite() and arb_is_lt(F_mid, target_arb):
                    raise VerificationError(
                        f"Counterexample point found at t={float(t_mid.mid()):.12f}: "
                        f"F(t) <= {float(F_mid.upper()):.12f} < target={float(target_arb.lower()):.12f}"
                    )

                if arb_is_gt(Fp_mid - M2 * h, flint.arb(0)):
                    F_L = eval_F_point(t_L, inner)
                    if F_L.is_finite() and arb_is_gt(F_L, target_arb):
                        stats["panels_certified"] += 1
                        stats["mono_hits"] += 1
                        stats["max_depth_used"] = max(stats["max_depth_used"], depth)
                        return flint.arb(F_L.lower())
                elif arb_is_lt(Fp_mid + M2 * h, flint.arb(0)):
                    F_R = eval_F_point(t_R, inner)
                    if F_R.is_finite() and arb_is_gt(F_R, target_arb):
                        stats["panels_certified"] += 1
                        stats["mono_hits"] += 1
                        stats["max_depth_used"] = max(stats["max_depth_used"], depth)
                        return flint.arb(F_R.lower())

                lb_mid = F_mid - abs(Fp_mid) * h - half_arb * M2 * (h * h)
                if lb_mid.is_finite() and arb_is_gt(lb_mid, target_arb):
                    stats["panels_certified"] += 1
                    stats["taylor_hits"] += 1
                    stats["max_depth_used"] = max(stats["max_depth_used"], depth)
                    return flint.arb(lb_mid.lower())

                F_L = eval_F_point(t_L, inner)
                F_R = eval_F_point(t_R, inner)
                if F_L.is_finite() and F_R.is_finite():
                    ep_min = flint.arb(F_L.lower()) if (F_L.lower() <= F_R.lower()) else flint.arb(F_R.lower())
                    chord_lb = ep_min - half_arb * M2 * (h * h)
                    if chord_lb.is_finite() and arb_is_gt(chord_lb, target_arb):
                        stats["panels_certified"] += 1
                        stats["chord_hits"] += 1
                        stats["max_depth_used"] = max(stats["max_depth_used"], depth)
                        return flint.arb(chord_lb.lower())

            if depth >= max_depth:
                raise VerificationError(
                    f"Failed to certify lower panel [{float(t_L.mid()):.10f}, {float(t_R.mid()):.10f}] at depth {depth}"
                )
            lb1 = verify_panel(t_L, t_mid, inner, depth + 1, stats)
            lb2 = verify_panel(t_mid, t_R, inner, depth + 1, stats)
            return lb1 if (lb1.lower() <= lb2.lower()) else lb2

        stats = {
            "panels_certified": 0, "direct_hits": 0, "mono_hits": 0,
            "taylor_hits": 0, "chord_hits": 0, "grid_fast_hits": 0, "max_depth_used": 0,
        }
        global_min_lb = flint.arb(1000)

        require(B0_grid is not None and N_sim > 0, "Expected nonempty Simpson grid for K=1600 certificate")
        N_join = N_sim // 3
        h_grid = flint.arb((pi_arb / flint.arb(2 * N_sim)).upper())
        h_grid_sq = h_grid * h_grid
        rad_w_grid = flint.arb((flint.arb(3) * h_grid).upper())

        F_grid = [flint.arb(0)] * (N_sim + 1)
        for j in range(N_sim + 1):
            tj = pi_arb * flint.arb(j) / flint.arb(N_sim)
            zj = (I_unit * flint.acb(tj)).exp()
            wj = zj * (1 - zj)
            acc = B0_grid[j]
            is_inf = False
            for c_j, qp in zip(c_arbs, Q_acb_polys):
                qa = abs(qp(wj))
                if not (qa > 0):
                    is_inf = True
                    break
                acc -= c_j * qa.log()
            F_grid[j] = flint.arb(float("inf")) if is_inf else acc
            if (not is_inf) and F_grid[j].is_finite() and arb_is_lt(F_grid[j], target_arb):
                raise VerificationError(
                    f"Counterexample point found at grid node t={float(tj.mid()):.12f}: "
                    f"F(t) <= {float(F_grid[j].upper()):.12f} < target={float(target_arb.lower()):.12f}"
                )

        for j in range(N_sim):
            inner_j = j < N_join
            t_L = pi_arb * flint.arb(j) / flint.arb(N_sim)
            t_R = pi_arb * flint.arb(j + 1) / flint.arb(N_sim)
            t_mid = pi_arb * flint.arb(2 * j + 1) / flint.arb(2 * N_sim)
            if inner_j:
                M2_B0 = M2_B0_inner
            else:
                s_L = flint.arb(2) - flint.arb(2) * t_L.cos()
                M2_B0 = one_minus_a0 / flint.arb(s_L.lower()) + M2_B0_outer_trig

            b0_L, b0_R = B0_grid[j], B0_grid[j + 1]
            b0_ep_min = flint.arb(b0_L.lower()) if (b0_L.lower() <= b0_R.lower()) else flint.arb(b0_R.lower())
            b0_panel_lb = b0_ep_min - half_arb * M2_B0 * h_grid_sq

            z0 = (I_unit * flint.acb(t_mid)).exp()
            w0 = z0 * (1 - z0)
            shift_poly = flint.acb_poly([w0, flint.acb(1)])

            poly_ub = flint.arb(0)
            all_pos = True
            M2_poly = flint.arb(0)
            for c_j, qp in zip(c_arbs, Q_acb_polys):
                qs = qp(shift_poly)
                d_q = qs.degree()
                qa0 = abs(qs[0])
                err_q = flint.arb(0)
                q1_b = flint.arb(0)
                q2_b = flint.arb(0)
                rm2, rm1, rm = flint.arb(1), flint.arb(1), rad_w_grid
                for m in range(1, d_q + 1):
                    cm_abs = abs(qs[m])
                    err_q += cm_abs * rm
                    q1_b += flint.arb(m) * cm_abs * rm1
                    if m >= 2:
                        q2_b += flint.arb(m * (m - 1)) * cm_abs * rm2
                        rm2 = rm2 * rad_w_grid
                    rm1 = rm
                    rm = rm * rad_w_grid
                q_hi = qa0 + err_q
                q_lo = qa0 - err_q
                q_hi_pt = flint.arb(q_hi.upper())
                if q_hi_pt > 0:
                    poly_ub += c_j * q_hi_pt.log()
                else:
                    poly_ub = flint.arb(float("-inf"))
                if q_lo > 0:
                    q_lo_pt = flint.arb(q_lo.lower())
                    M2_poly += c_j * ((flint.arb(9) * q2_b + flint.arb(5) * q1_b) / q_lo_pt + flint.arb(9) * (q1_b / q_lo_pt) ** 2)
                else:
                    all_pos = False

            lb_dir = b0_panel_lb - poly_ub
            if lb_dir.is_finite() and arb_is_gt(lb_dir, target_arb):
                lb = flint.arb(lb_dir.lower())
                stats["panels_certified"] += 1
                stats["grid_fast_hits"] += 1
            elif all_pos and F_grid[j].is_finite() and F_grid[j + 1].is_finite():
                f_ep = flint.arb(F_grid[j].lower()) if (F_grid[j].lower() <= F_grid[j + 1].lower()) else flint.arb(F_grid[j + 1].lower())
                lb_ch = f_ep - half_arb * (M2_B0 + M2_poly) * h_grid_sq
                if lb_ch.is_finite() and arb_is_gt(lb_ch, target_arb):
                    lb = flint.arb(lb_ch.lower())
                    stats["panels_certified"] += 1
                    stats["grid_fast_hits"] += 1
                else:
                    lb = verify_panel(t_L, t_R, inner_j, 0, stats)
            else:
                lb = verify_panel(t_L, t_R, inner_j, 0, stats)

            if lb.lower() < global_min_lb.lower():
                global_min_lb = lb

        require(
            arb_is_gt(global_min_lb, target_arb),
            f"Global circle lower bound {global_min_lb} does not strictly exceed target {target_arb}",
        )

        # Analytical large-|z| tail at R = 8
        R_arb = flint.arb(8)
        one_minus_B = flint.arb(D - budget_num) / flint.arb(D)
        tail_lb = flint.arb(2) * one_minus_B * R_arb.log() + (flint.arb(1) - flint.arb(1) / R_arb).log() + E_ball
        one_plus_invR = flint.arb(1) + flint.arb(1) / R_arb
        for c_j, p in zip(c_arbs, polys):
            deg = int(p["deg"])
            coeffs = [int(x) for x in p["coeffs_asc"]]
            c_sum = flint.arb(0)
            for k, qk in enumerate(coeffs):
                c_sum += flint.arb(abs(qk)) * (one_plus_invR ** k) * (R_arb ** (-2 * (deg - k)))
            tail_lb -= c_j * c_sum.log()
        tail_lb -= a0_arb * one_plus_invR.log()
        rm1 = R_arb - flint.arb(1)
        D_arb = flint.arb(D)
        p_tail = flint.arb(0)
        for k in range(1, K + 1):
            p_tail += (flint.arb(abs(a_nums[k])) / (D_arb * flint.arb(k))) * (R_arb ** (-k) + rm1 ** (-k))
        tail_lb -= p_tail
        require(arb_is_gt(tail_lb, target_arb), f"Analytical R=8 tail bound failed: {tail_lb} <= {target_arb}")

        # 35 off-circle 2D check points in fundamental domain
        offcircle_min_lo = flint.arb(1000)
        offcircle_checked = 0
        for xr_s in ("0.5", "0.75", "1.2", "1.8", "3.0", "5.5"):
            for yr_s in ("0.0", "0.25", "0.6", "1.1", "2.2", "4.5"):
                z_pt = flint.acb(flint.arb(xr_s), flint.arb(yr_s))
                az = abs(z_pt)
                a1z = abs(1 - z_pt)
                if abs(float(az.mid()) - 1.0) < 0.03 or abs(float(a1z.mid()) - 1.0) < 0.03:
                    continue
                if float(az.mid()) > 7.9:
                    continue
                g_z = (az.log() if arb_is_gt(az, one_arb) else flint.arb(0)) + (
                    a1z.log() if arb_is_gt(a1z, one_arb) else flint.arb(0)
                )
                r1, ph1 = (az, z_pt.arg()) if arb_is_lt(az, one_arb) else (one_arb / az, -z_pt.arg())
                omz = 1 - z_pt
                r2, ph2 = (a1z, omz.arg()) if arb_is_lt(a1z, one_arb) else (one_arb / a1z, -omz.arg())
                b0_z = (
                    one_minus_a0 * g_z
                    + eval_blocks_polar(p_blocks, p_tail_abs, r1, ph1).real
                    + eval_blocks_polar(p_blocks, p_tail_abs, r2, ph2).real
                    + E_ball
                )
                w_z = z_pt * (1 - z_pt)
                fz = b0_z
                hit_zero = False
                for c_j, qp in zip(c_arbs, Q_acb_polys):
                    qa = abs(qp(w_z))
                    if not (qa > 0):
                        hit_zero = True
                        break
                    fz -= c_j * qa.log()
                if not hit_zero:
                    require(arb_is_gt(fz, target_arb), f"Off-circle 2D check failed at z={xr_s}+{yr_s}i")
                    if fz.lower() < offcircle_min_lo.lower():
                        offcircle_min_lo = flint.arb(fz.lower())
                    offcircle_checked += 1

        return {
            "global_circle_min_lower": _arb_lower_float_outward(flint, global_min_lb),
            "tail_R8_lower": _arb_lower_float_outward(flint, tail_lb),
            "offcircle_2d_points_checked": offcircle_checked,
            "offcircle_2d_min_lower": _arb_lower_float_outward(flint, offcircle_min_lo),
            "stats": stats,
            "elapsed_sec": round(time.perf_counter() - t0, 2),
        }
    finally:
        flint.ctx.prec = old_prec


def certify_upper_bound_arb(cert: dict, target_num: int, target_den: int, prec: int = 256, tol: float = 5e-7) -> dict:
    try:
        import flint  # noqa: PLC0415 (lazy import for zero-install --exact-stdlib mode)
    except ImportError as exc:
        raise VerificationError(
            "Stage 5 requires python-flint (FLINT/Arb). Install python-flint or pass --exact-stdlib."
        ) from exc

    def arb_is_gt(a, b) -> bool:
        return bool(a > b)

    def arb_is_lt(a, b) -> bool:
        return bool(a < b)

    t0 = time.perf_counter()
    old_prec = flint.ctx.prec
    flint.ctx.prec = prec
    try:
        st = validate_upper_structural_exact(cert)
        D_exact = st["D_exact"]

        den_polys = []
        for j, d_item in enumerate(cert["denominator"]):
            c_asc = list(reversed([int(x) for x in d_item["coeffs_desc"]]))
            fp = flint.fmpz_poly(c_asc)
            den_polys.append((d_item.get("name", f"D{j}"), fp, int(d_item["multiplicity"]), fp.degree()))

        num_polys = []
        for i, n_item in enumerate(cert["numerator"]):
            c_asc = list(reversed([int(x) for x in n_item["coeffs_desc"]]))
            fp = flint.fmpz_poly(c_asc)
            q_frac = Fraction(int(n_item["q_num"]), int(n_item["q_den"]))
            num_polys.append((n_item.get("name", f"N{i}"), fp, q_frac, fp.degree()))

        for n_name, s_poly, _, _ in num_polys:
            for d_name, r_poly, _, _ in den_polys:
                require(s_poly.gcd(r_poly).degree() == 0, f"FLINT H3 violated: gcd({n_name}, {d_name}) != 1")

        D_arb = flint.arb(D_exact)
        mahler_ball = flint.arb(0)

        def isolate_z_roots(fp):
            _, facs = fp.factor()
            roots_out = []
            for fac, mult in facs:
                f_deg = fac.degree()
                if f_deg == 0:
                    continue
                coeffs = [int(fac[k]) for k in range(f_deg + 1)]
                wr_list = None
                for p_try in (prec, 512, 768):
                    flint.ctx.prec = p_try
                    try:
                        wr_list = flint.acb_poly([flint.acb(c) for c in coeffs]).roots(tol=2 ** (-180))
                        break
                    except ValueError:
                        continue
                flint.ctx.prec = prec
                require(wr_list is not None and len(wr_list) == f_deg, f"Failed to isolate all {f_deg} roots")
                for wr in wr_list:
                    disc_arg = 1 - 4 * wr
                    require(flint.acb(0) not in disc_arg, "Root at branch point w = 1/4")
                    sq = disc_arg.sqrt()
                    roots_out.append(((1 + sq) / 2, mult))
                    roots_out.append(((1 - sq) / 2, mult))
            require(sum(m for _, m in roots_out) == 2 * fp.degree(), "Root count mismatch after composition with T")
            return roots_out

        den_factors = []
        for _, r_poly, mult, deg in den_polys:
            y_arb = flint.arb(mult) / D_arb
            for zr, rmult in isolate_z_roots(r_poly):
                w_eff = y_arb * flint.arb(rmult)
                az = abs(zr)
                if arb_is_gt(az, flint.arb(1)):
                    mahler_ball += w_eff * az.log()
                elif not arb_is_lt(az, flint.arb(1)):
                    hi_l = flint.arb(az.upper()).log()
                    mahler_ball += w_eff * (hi_l * flint.arb("0.5") + flint.arb(0, (hi_l * flint.arb("0.5")).upper()))
            den_factors.append((y_arb, flint.acb_poly([flint.acb(int(r_poly[k])) for k in range(deg + 1)])))

        target_arb = flint.arb(target_num) / flint.arb(target_den)
        require(
            not arb_is_gt(mahler_ball, target_arb),
            f"Certified upper bound is not strictly below target {target_arb}: Mahler alone ({mahler_ball}) exceeds target",
        )

        num_factors = []
        for _, s_poly, q_frac, deg in num_polys:
            x_arb = (flint.arb(q_frac.numerator) / flint.arb(q_frac.denominator)) / D_arb
            num_factors.append((x_arb, flint.acb_poly([flint.acb(int(s_poly[k])) for k in range(deg + 1)])))

        pi_arb = flint.arb.pi()
        I_unit = flint.acb(0, 1)
        half_arb = flint.arb("0.5")
        tol_arb = flint.arb(tol)
        ub_stats = {"panels": 0, "zero_panels": 0, "pos_panels": 0, "mix_panels": 0, "sing_panels": 0, "max_depth": 0}

        def eval_poly_taylor(qp, shift_p, rad_w):
            qs = qp(shift_p)
            d_q = qs.degree()
            q0 = qs[0]
            q1_0 = qs[1] if d_q >= 1 else flint.acb(0)
            err_q = flint.arb(0)
            q1_b = flint.arb(0)
            q2_b = flint.arb(0)
            rm2, rm1, rm = flint.arb(1), flint.arb(1), rad_w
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

        def integrate_panel(t_L, t_R, depth: int):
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
            den_evals, num_evals = [], []

            for y_arb, rp in den_factors:
                ev = eval_poly_taylor(rp, shift_p, rad_w)
                den_evals.append((y_arb, ev))
                if not (ev[3] > 0):
                    all_den_pos = False
                    all_pos = False
                else:
                    g_up -= y_arb * flint.arb(ev[3].lower()).log()

            for x_arb, sp in num_factors:
                ev = eval_poly_taylor(sp, shift_p, rad_w)
                num_evals.append((x_arb, ev))
                if not (ev[3] > 0):
                    all_pos = False
                q_hi_pt = flint.arb(ev[4].upper())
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

            require(depth < 34, f"Upper-bound panel failed to resolve at depth {depth}")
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
            f"Certified upper bound {total_upper} is not strictly below target {target_arb}",
        )
        return {
            "mahler_upper": _arb_upper_float_outward(flint, mahler_ball),
            "integral_upper": _arb_upper_float_outward(flint, int_upper),
            "total_upper": _arb_upper_float_outward(flint, total_upper),
            "stats": ub_stats,
            "elapsed_sec": round(time.perf_counter() - t0, 2),
        }
    finally:
        flint.ctx.prec = old_prec


def run_stage_5_arb(plant: int = 0) -> dict:
    lower_cert = parse_c82f1(LOWER_CERT_PATH)
    upper_cert = json.loads(UPPER_JSON_PATH.read_text(encoding="utf-8"))

    if plant == 11:
        bad_lo = copy.deepcopy(lower_cert)
        bad_lo["target_num"] = 2498330000000000  # 0.249833 > true min ~0.24983225
        certify_lower_bound_arb(bad_lo, prec=256, max_depth=28, init_panels=6144)
        raise VerificationError("Planted NC11 unexpectedly passed")
    if plant == 12:
        certify_upper_bound_arb(upper_cert, 253000, 1000000, prec=256, tol=1e-6)
        raise VerificationError("Planted NC12 unexpectedly passed")

    res_lo = certify_lower_bound_arb(lower_cert, prec=256, max_depth=28, init_panels=6144)
    res_hi = certify_upper_bound_arb(upper_cert, 253383, 1000000, prec=256, tol=5e-7)

    # Check consistency with stored receipt
    rec = json.loads(RECEIPT_JSON_PATH.read_text(encoding="utf-8"))
    require(
        abs(res_lo["global_circle_min_lower"] - float(rec["record_lower"]["global_circle_min_lower"])) < 1e-12,
        "Live Arb lower bound diverged from data/arb_certification_receipt.json",
    )
    require(
        abs(res_hi["total_upper"] - float(rec["record_upper"]["total_upper"])) < 1e-12,
        "Live Arb upper bound diverged from data/arb_certification_receipt.json",
    )
    return {"lower": res_lo, "upper": res_hi}


# ---------------------------------------------------------------------------
# Stage 6: Standalone Zero-Mathlib Lean 4.34.1 B3+/B4+ Replay
# ---------------------------------------------------------------------------

def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if src[i] == '"':
            in_str = True
            out.append(src[i])
            i += 1
        elif src[i : i + 2] == "/-":
            depth = 1
            i += 2
        elif src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def build_lean_env(lean_bin: str, tmp_dir: Path) -> dict[str, str]:
    env = os.environ.copy()
    lean_dir = str(Path(lean_bin).resolve().parent)
    env["PATH"] = f"{lean_dir}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else lean_dir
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


def verify_lean_4341(explicit_lean: str | None) -> dict:
    t0 = time.perf_counter()
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_sha = sha256_file(Path(lean_bin))
    print(f"  [Stage 6 Lean] LEAN_VERSION_OK ({ver_str} | sha256={lean_sha[:16]}...)")

    main_lean = LEAN_DIR / "ZhangZagier82aCertified.lean"
    stripped = strip_lean_comments(main_lean.read_text(encoding="utf-8"))
    for pat in FORBIDDEN_LEAN_TOKENS:
        require(re.search(pat, stripped) is None, f"Forbidden Lean token {pat!r} found in {main_lean.name}")

    with tempfile.TemporaryDirectory(prefix="gcy_p77_zz82a_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in (
            "ZhangZagier82aCertified.lean",
            "CheckReplay.lean",
            "ZhangZagier82aCertified_planted_fail.lean",
        ):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = build_lean_env(lean_bin, tmp)

        t_comp = time.perf_counter()
        c_proc = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "ZhangZagier82aCertified.olean"),
                str(tmp / "ZhangZagier82aCertified.lean"),
            ],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        require(c_proc.returncode == 0, f"Lean compile failed (rc={c_proc.returncode}): {c_proc.stdout}\n{c_proc.stderr}")
        require((c_proc.stdout + c_proc.stderr).strip() == "", f"Lean compile emitted unexpected warnings: {c_proc.stdout}\n{c_proc.stderr}")
        print(f"  [Stage 6 Lean] LEAN_COMPILE_OK (1/1 module, 0 errors, 0 warnings, {time.perf_counter() - t_comp:.2f}s)")

        t_rep = time.perf_counter()
        target_list = sorted(PINNED_LEAN_TARGET_TYPE_SHA256.keys())
        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "ZhangZagier82aCertified", *target_list],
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
        local_decl_lines: list[str] = []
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
            elif ln.startswith("DECL_TYPE "):
                _, nm, sig = ln.split(" ", 2)
                require(nm in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected canonical target: {nm}")
                py_h = sha256_bytes(sig.encode("utf-8"))
                require(
                    py_h == PINNED_LEAN_TARGET_TYPE_SHA256[nm],
                    f"Pinned B3 target type SHA-256 mismatch on {nm}: got {py_h}, expected {PINNED_LEAN_TARGET_TYPE_SHA256[nm]}",
                )
                seen_targets.add(nm)
            elif ln.startswith("LOCAL_DECL "):
                local_decl_lines.append(ln)
                _, nm, sig = ln.split(" ", 2)
                require(nm in HELPER_DEF_SHA, f"Unexpected local helper: {nm}")
                py_h = sha256_bytes(sig.encode("utf-8"))
                require(
                    py_h == HELPER_DEF_SHA[nm],
                    f"Pinned B3+ helper def SHA-256 mismatch on {nm}: got {py_h}, expected {HELPER_DEF_SHA[nm]}",
                )
                seen_helpers.add(nm)
            elif ln.startswith("KERNEL_REPLAY_OK "):
                replay_line = ln

        require(seen_decls == set(EXPECTED_TARGET_AXIOMS), "Target DECL_OK coverage mismatch")
        require(seen_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256), "Canonical target pin coverage mismatch")
        require(seen_helpers == set(HELPER_DEF_SHA), "Canonical helper pin coverage mismatch")
        got_bundle = sha256_bytes("\n".join(local_decl_lines).encode("utf-8"))
        require(
            got_bundle == PINNED_LEAN_HELPER_BUNDLE_SHA256,
            f"Helper bundle SHA-256 mismatch: got {got_bundle}, expected {PINNED_LEAN_HELPER_BUNDLE_SHA256}",
        )
        require(
            empty_cnt == 5 and propext_cnt == 5 and pq_cnt == 6,
            f"Unexpected axiom breakdown: []={empty_cnt}, [propext]={propext_cnt}, [Quot.sound, propext]={pq_cnt}",
        )
        require(
            f"constants={EXPECTED_LEAN_CONSTANTS} targets=16 localDefs={EXPECTED_LEAN_HELPERS} classicalChoice=0 trustLevel=0"
            in replay_line,
            f"Unexpected KERNEL_REPLAY_OK line: {replay_line!r}",
        )
        print(
            f"  [Stage 6 Lean] {replay_line} ({time.perf_counter() - t_rep:.2f}s; "
            f"axioms: 5 [], 5 [propext], 6 [Quot.sound, propext]; B3+ pins 16+119/135 OK)"
        )

        t_pf = time.perf_counter()
        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "ZhangZagier82aCertified_planted_fail.lean")],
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
        require(
            "decide" in p_out and refuted == 8,
            f"Expected 8/8 planted Lean controls refuted by decide in p_out, saw {refuted}:\n{p_out}",
        )
        print(
            f"  [Stage 6 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (8/8 refuted by kernel decide, "
            f"exit={plant_proc.returncode}, {time.perf_counter() - t_pf:.2f}s)"
        )

    return {"elapsed_sec": round(time.perf_counter() - t0, 2), "refuted": 8}


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert offline verifier for gcy-p77-zhang-zagier-82a-v1."
    )
    ap.add_argument("--exact-stdlib", action="store_true", help="Run zero-install pure-Python stdlib stages (skip FLINT/Arb Stage 5)")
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
            elif p in (3, 4, 5, 6):
                run_stage_1_lower_stdlib(plant=p)
            elif p in (7, 8, 9):
                run_stage_2_upper_stdlib(plant=p)
            elif p == 10:
                run_stage_3_parity(plant=p)
            elif p in (11, 12):
                run_stage_5_arb(plant=p)
            else:
                raise VerificationError(f"Unknown planted control id: {p}")
            sys.stderr.write(f"ERROR: Planted control NC{p} unexpectedly succeeded\n")
            return 2

        require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p77-zhang-zagier-82a-v1 ({mode}, exact_stdlib={args.exact_stdlib})")

        ts = time.perf_counter()
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256(plant=0)
        print(
            f"  [Stage 0 Integrity] PASS ({time.perf_counter() - ts:.2f}s): AST_ASSERTS=0 | "
            f"exact {len(EXPECTED_FILES)} files & {len(EXPECTED_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed}) | 4/4 data hashes pinned"
        )

        # Fail closed early on explicit --lean or LEAN_BIN when Lean is enabled
        if not args.skip_lean and (args.lean is not None or os.environ.get("LEAN_BIN") is not None):
            locate_lean_4341(args.lean)

        if not args.only_lean:
            ts = time.perf_counter()
            s1 = run_stage_1_lower_stdlib(plant=0)
            print(
                f"  [Stage 1 Lower Stdlib] PASS ({time.perf_counter() - ts:.2f}s): K={s1['K']} n_polys={s1['n_polys']} "
                f"budget={s1['budget_exact']} < 1 | C82F1==JSON | 999329/4000000 beats Flammang & PR #440 (< 1/4) | receipt outward OK"
            )

            ts = time.perf_counter()
            s2 = run_stage_2_upper_stdlib(plant=0)
            print(
                f"  [Stage 2 Upper Stdlib] PASS ({time.perf_counter() - ts:.2f}s): D={s2['D_exact']} deg_A={s2['deg_A_frac']} < D | "
                f"10/10 monic | {s2['pairs_checked']}/190 exact coprime gcd=1 | Lean-to-data parity OK"
            )

        ts = time.perf_counter()
        s3 = run_stage_3_parity(plant=0)
        print(
            f"  [Stage 3 Parity] PASS ({time.perf_counter() - ts:.2f}s): Data <-> Lean <-> MANUSCRIPT.md <-> README.md "
            f"({s3['tokens_checked']} required tokens matched)"
        )

        n_planted = 0
        if not args.only_lean and not args.skip_planted:
            ts = time.perf_counter()
            n_planted = run_planted_python_subprocesses(list(range(1, 11)))
            print(
                f"  [Stage 4 Planted Stdlib] PASS ({time.perf_counter() - ts:.2f}s): "
                f"{n_planted}/10 isolated `python -O -I` planted stdlib controls rejected (exit=1)"
            )

        arb_ran = False
        if not args.only_lean and not args.exact_stdlib:
            ts = time.perf_counter()
            s5 = run_stage_5_arb(plant=0)
            arb_ran = True
            lo = s5["lower"]
            hi = s5["upper"]
            print(
                f"  [Stage 5 256-bit Arb] PASS ({time.perf_counter() - ts:.2f}s): "
                f"lower={lo['global_circle_min_lower']:.15f} > 0.24983225 (panels={lo['stats']['panels_certified']}, tail_R8={lo['tail_R8_lower']:+.4f}, off2d={lo['offcircle_2d_points_checked']} pts) | "
                f"upper={hi['total_upper']:.15f} < 0.253383 (panels={hi['stats']['panels']})"
            )
            if not args.skip_planted:
                ts_ap = time.perf_counter()
                n_arb_p = run_planted_python_subprocesses([11, 12])
                n_planted += n_arb_p
                print(
                    f"  [Stage 5 Planted Arb] PASS ({time.perf_counter() - ts_ap:.2f}s): "
                    f"{n_arb_p}/2 isolated Arb numerical counterexample controls rejected (total planted Python={n_planted}/12)"
                )

        if args.skip_lean:
            print(
                f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; exact_stdlib={int(args.exact_stdlib)} "
                f"arb_ran={int(arb_ran)} planted_python={n_planted} elapsed={time.perf_counter() - t0:.2f}s "
                f"optimize_flag={int(not __debug__)})"
            )
            return 0

        ts = time.perf_counter()
        lean_info = verify_lean_4341(args.lean)
        print(
            f"ALL_BUNDLE_CHECKS_PASSED (exact_stdlib={int(args.exact_stdlib)} arb_ran={int(arb_ran)} "
            f"planted_python={n_planted} planted_lean={lean_info['refuted']} "
            f"lean_sec={lean_info['elapsed_sec']:.2f}s elapsed={time.perf_counter() - t0:.2f}s "
            f"optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
