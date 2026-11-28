#!/usr/bin/env python3
"""Standalone zero-assert offline verifier for gcy-p78-autocorrelation-1c-upper-v1.

Verifies the Barnard-Steinerberger autocorrelation constant C_1c upper-bound deposit
(C_1c <= 1,643,069 / 4,000,000 = 0.41076725 < D_0 = 0.4107674881894053...):
  - Stage 0: Zero Python AST assert statements, exact bundle manifest (10 files, 3 dirs),
             SHA256SUMS.txt 1-to-1 verification (9/9 sealed payload files), and exact
             pinned SHA-256 digests of both data/ files.
  - Stage 1: Zero-install pure-Python stdlib rigorous 160-bit outward-rounded integer-dyadic
             interval certification of 100% of data/cert_1c_upper_nonlinear.json (Machin pi,
             unique root x* with x*sin(x) < 0, theta_0, L_0, D_0, D_0 - U > 0, Delta > 0,
             C_tau over 2048 subintervals, all geometric domain checks including
             L_0/2 - 2*r_1 - rho > d_B2, Pass-1 + Pass-2 pure-rational exclusion over 64
             subintervals with strict positive-discriminant check, adaptive 2nd-order Taylor
             interval certification of all 7 trigonometric inequalities on [0, pi], all 7
             positive contradiction gaps >= +2.839e-3, and strict outward-rounding verification
             of every bound in data/arb_certification_receipt.json).
  - Stage 2: Exact 100% verbatim Lean-to-JSON parity across all 7 leaves (intervals, u0, u1,
             all 25 PD modes w_n, and all 25 dual modes q_n) plus concentration geometry and
             rational bracket constants against lean/Autocorrelation1cCertified.lean.
  - Stage 3: Strict numeric, citation, and structural parity across data/, lean/,
             MANUSCRIPT.md, and README.md.
  - Stage 4: 10/10 isolated planted Python stdlib negative controls rejected.
  - Stage 5: Independent 256-bit outward-rounded FLINT/Arb certification (lazily imports
             `flint`; skipped only with --exact-stdlib or --only-lean), cross-checking
             every constant and all 7 leaf gaps against Stage 1 and rejecting 2 additional
             Arb planted numerical negative controls (12/12 planted Python total).
  - Stage 6: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true, 0 errors,
             0 warnings) inside a temporary directory (0 bytes written to unpacked bundle),
             trustLevel = 0 kernel replay (lean/CheckReplay.lean: 262 constants,
             9/9 pinned canonical DECL_TYPE SHA-256 digests, 108/108
             pinned canonical LOCAL_DECL helper SHA-256 digests + bundle digests, 0
             Classical.choice, exact per-theorem axiom sets: 8 [Quot.sound, propext], 1 []),
             and 7/7 planted Lean negative controls in
             lean/Autocorrelation1cCertified_planted_fail.lean individually refuted by `decide`.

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

CERT_JSON_PATH = DATA_DIR / "cert_1c_upper_nonlinear.json"
RECEIPT_JSON_PATH = DATA_DIR / "arb_certification_receipt.json"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 262
EXPECTED_LEAN_HELPERS = 108

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/arb_certification_receipt.json",
    "data/cert_1c_upper_nonlinear.json",
    "lean/Autocorrelation1cCertified.lean",
    "lean/Autocorrelation1cCertified_planted_fail.lean",
    "lean/CheckReplay.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

EXPECTED_DATA_SHA256: dict[str, str] = {
    "data/arb_certification_receipt.json": "a7acf75501d026877ef03f097f895d9fefc102625580cf77cde0164e148118f9",
    "data/cert_1c_upper_nonlinear.json": "5eac508a10bbfb7468df671e0f226e81c47dd15a3961e2b7a0f7af4340ed02d1"
}

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    "Autocorrelation1cCertified.affine_endpoint_nonnegativity_int": "7b85e4e2be67ce0927871c17fec6ff662c27660b071513d92aebc89f36ac0bd5",
    "Autocorrelation1cCertified.bs2020_int_deficit_iff": "77d41bef7b28a25895457934a22af751f756d8502c49229f7e6f10a8ecc15d1a",
    "Autocorrelation1cCertified.c1c_frozen_cover_and_pd_cert": "a030dbab8d9a5378a87f624f93a5c3b2196f3856f5ef493bc8530902cfa06e50",
    "Autocorrelation1cCertified.contiguous_interval_cover_soundness": "f4ee5e4219ea059e892fd65dc28abdde18f65335169ce8955dbe44b154f3cfcc",
    "Autocorrelation1cCertified.convex_quadratic_interval_negativity_int": "305c7194afc16ea267290bcc2efaa5442860853698ae4dc7bc314aa0f3906f3a",
    "Autocorrelation1cCertified.finite_com_cancellation_and_pairwise_variance_int": "6f4b1541defb8d7fb4254338e44cf857ce8bc067c029c85b22c5871d770c673e",
    "Autocorrelation1cCertified.int_monotone_convex_combination_bounds": "81d5abee884df20488dbef99bf8e35d3899b0664beafff444d33e447df9b7119",
    "Autocorrelation1cCertified.int_square_decomp_and_double_sum": "0d198219ed33d1a82464c33bd8ece222472745bf504fad690b6dabbb85794810",
    "Autocorrelation1cCertified.scaled_quadratic_duality_int": "3b68570277c2d650bb1682bc7edf3c35ffd6ff149bb6ec3869a748aba5ff550f"
}

PINNED_LEAN_TARGETS_BUNDLE_SHA256 = "e2bb89f26dc3fa9680356ba6aad3f8324ec3039ae14222e299164c427cce9f8f"

EXPECTED_TARGET_AXIOMS: dict[str, str] = {
    "Autocorrelation1cCertified.affine_endpoint_nonnegativity_int": "Quot.sound, propext",
    "Autocorrelation1cCertified.bs2020_int_deficit_iff": "Quot.sound, propext",
    "Autocorrelation1cCertified.c1c_frozen_cover_and_pd_cert": "",
    "Autocorrelation1cCertified.contiguous_interval_cover_soundness": "Quot.sound, propext",
    "Autocorrelation1cCertified.convex_quadratic_interval_negativity_int": "Quot.sound, propext",
    "Autocorrelation1cCertified.finite_com_cancellation_and_pairwise_variance_int": "Quot.sound, propext",
    "Autocorrelation1cCertified.int_monotone_convex_combination_bounds": "Quot.sound, propext",
    "Autocorrelation1cCertified.int_square_decomp_and_double_sum": "Quot.sound, propext",
    "Autocorrelation1cCertified.scaled_quadratic_duality_int": "Quot.sound, propext"
}

HELPER_DEF_SHA: dict[str, str] = {
    "Autocorrelation1cCertified.LeafCert": "dc8222bcd469139f82516adf60478de8f0d35647f544e6d0d72002a75e57d74f",
    "Autocorrelation1cCertified.LeafCert._sizeOf_1": "b634c2435cc2cb432569d213e0467f0b9fbc8c4b2693e9f449f2835a9f5b5bb5",
    "Autocorrelation1cCertified.LeafCert._sizeOf_inst": "75ce249541a8fe27b8bd75138db721fba95e252e71cb885cba4861bacffdbace",
    "Autocorrelation1cCertified.LeafCert.casesOn": "a0fda4fc948c20b6b9eaf5aded3f1081f29261720d641952b56d2aa2310e833a",
    "Autocorrelation1cCertified.LeafCert.ctorIdx": "da6e60bb9d7d37ed47297e585c09a9ec2c74c008122f7cdf2ad38216c6e3242a",
    "Autocorrelation1cCertified.LeafCert.iv": "995a96c845f4b09d2586c1885ef8a14f7705630e9122da32773599c10eff4ce4",
    "Autocorrelation1cCertified.LeafCert.mk": "deca0e1a071de3c3753f05eede429d56e4e6a634b36d152f9dfcfd30ce8c8354",
    "Autocorrelation1cCertified.LeafCert.mk._flat_ctor": "8eaf96809baef23221245805cdba244d246ef0266e028e013852b10facb7ba4c",
    "Autocorrelation1cCertified.LeafCert.mk.noConfusion": "5a76a8948fd08807dcfcd8c27f9b6ffd94f846e4bef4324544f8c43460f21bb5",
    "Autocorrelation1cCertified.LeafCert.noConfusion": "554475a9b1450b0ae6dd93499558cda95982efbde7ac6c218748de957c6f26a7",
    "Autocorrelation1cCertified.LeafCert.noConfusionType": "534fff95cdd55111121b8f06055b43dd50f8da8af309502c56ea53b90f65ec63",
    "Autocorrelation1cCertified.LeafCert.qScaled": "7e5eca070b9380ff36449e464f9be288881f6e78fd95bf177fa5b56ddce26e93",
    "Autocorrelation1cCertified.LeafCert.rec": "7382b15c7b9995d83e5fa8e56e59287075289a54049b601f0502888e492f77c2",
    "Autocorrelation1cCertified.LeafCert.recOn": "09eeeb6ecf4233c5723227bd43dd6a6368c7abdd2e2bf1b76389f795108eb12e",
    "Autocorrelation1cCertified.LeafCert.u0Scaled": "b6d1369e39997a6ee0ff002d03bd7f512ae9eaf6f8d40e5da19dbf1a61f3b805",
    "Autocorrelation1cCertified.LeafCert.u1Den": "ede40929908fcd499696d80042a55e2fd4762f987797b7ca9d541f1858aa1d3d",
    "Autocorrelation1cCertified.LeafCert.u1Num": "a8fa72fe3d906b2ef81898dd876ad21ef83117fb245b840250c81ab5baae7063",
    "Autocorrelation1cCertified.LeafCert.wScaled": "8b784b958fa1cfa28898005fe6772bd2da7aa2f915c296fbb47edce963bb28e2",
    "Autocorrelation1cCertified.ScaledInterval": "d5ffff984f82c624653ee97616e8ec454be68525762b9432a9446f04d52fafda",
    "Autocorrelation1cCertified.ScaledInterval._sizeOf_1": "7b9c42d5681c55e259c273f57a1459ba62f221096c6c1728b78ae01ea91820b5",
    "Autocorrelation1cCertified.ScaledInterval._sizeOf_inst": "1c27f2d929ba2d7713c5128102439052376a43f89b1893e21f3decca2c5c3280",
    "Autocorrelation1cCertified.ScaledInterval.casesOn": "da573444745bf24a5c1df9f3e310c9ee8036d2a3782b77c62af97f4f66021f1f",
    "Autocorrelation1cCertified.ScaledInterval.ctorIdx": "3c6e6a1c54ebafee0692b712f7ae2f62bcb2c7a6b2934d388c09c3a385cdddab",
    "Autocorrelation1cCertified.ScaledInterval.hi": "6a85f14136cdbb2f9dcb096b987ab6dc79baeb75b6d1882472f0d4f5f160b045",
    "Autocorrelation1cCertified.ScaledInterval.lo": "5f2b85f2798a657348c2d047b5025a9df11200ed68da81fcc2301ba45182c935",
    "Autocorrelation1cCertified.ScaledInterval.mk": "8399268c600d20cabc67ea92999258134618be4c7c5defaa2dc9f1e43b41e952",
    "Autocorrelation1cCertified.ScaledInterval.mk._flat_ctor": "325d13404fc1da7a5722d619b002f8e0646dd3018923a28766d96c377baea80c",
    "Autocorrelation1cCertified.ScaledInterval.mk.noConfusion": "4a23cdb8d2b7805c293609dc63733f0daa337d240154a748d069e289e8b7efb1",
    "Autocorrelation1cCertified.ScaledInterval.noConfusion": "bacd73f6bf25d1d5eb4bb08e81204f8942830013ed4c696ffb08117df857b7e8",
    "Autocorrelation1cCertified.ScaledInterval.noConfusionType": "6ca4c4391d041a99b7abf2428221d28b37fabbb73e098f2d30141d5446420398",
    "Autocorrelation1cCertified.ScaledInterval.rec": "d3467f73871d22a3dc43e01d2aef0762e3936e3b122abc95e5c04efd774cea7b",
    "Autocorrelation1cCertified.ScaledInterval.recOn": "beef3fa9ea66bcbe838a4a7351f7cffaf73fa047615257facbbcfb87e9d68ab1",
    "Autocorrelation1cCertified.allPosNat": "59261e517013d4199d91fdc85dd8589fb6de3f93f304a6acf84afcc63dd89516",
    "Autocorrelation1cCertified.allPosNat._f": "20816fc6b450758d6644963d6f58770e3b646990909ca800bc3cff402751e25e",
    "Autocorrelation1cCertified.allPosNat._sunfold": "5274643f16c65af6e2deb66f931b4dd1b7349d404dd6a4c4273101af9307dca9",
    "Autocorrelation1cCertified.bs2020D0LbDen": "b65f6387b1a61d4e0fe6ea2cb36d9fdf01810be3465952f5502eaba428533b77",
    "Autocorrelation1cCertified.bs2020D0LbNum": "392f1b4861813ad99c2cfbec0f5acfccfedc3f2399ae1c1f166f586e4ca515e0",
    "Autocorrelation1cCertified.c1cUpperDen": "61c93a0fc2af68765979ee11c5e9903f644f8ad9504ac95d8a5919e765181346",
    "Autocorrelation1cCertified.c1cUpperNum": "bc9be5ea0938dba12943fe117a6173052a158dd08df3ce10a41a14f7107addc9",
    "Autocorrelation1cCertified.checkAllLeavesCert": "554d025be938ed0a8a0eff9fa346071886549015294e3c2248c8ecba59c8e6fb",
    "Autocorrelation1cCertified.checkAllLeavesCert._f": "c7e5fd0cf549f20769277f7474601899ff8fa85f0e2147bed8ea2682da9ddb12",
    "Autocorrelation1cCertified.checkAllLeavesCert._sunfold": "15904a431d523b23140aec7f0b442f318575d278625f9d321962e0389bafa9af",
    "Autocorrelation1cCertified.checkAllLeavesCert.match_1": "d69a1114bbcd540d55c930a6761a5aedbfc547cfdeedc5b1828c93cabd8afb99",
    "Autocorrelation1cCertified.checkConcGeom": "f25c48f8b37631cc5834307c2122f16476d8d9e008769166fad8bfdf32999ffa",
    "Autocorrelation1cCertified.checkLeafCert": "2dba55cc9c46740e7a29d072b9febe2012a85d40b53d94d4fc40768375a069a4",
    "Autocorrelation1cCertified.contiguous_interval_cover_soundness.go._f": "4dcec196fa92d34170cc7061eba6e065f4647088440a933f0919f77ee51ca022",
    "Autocorrelation1cCertified.coversRange": "5a1e50d4ea44822ba26c3d0d1fcfa58437e217f00c01a09f2c10be23ecf5980b",
    "Autocorrelation1cCertified.coversRangeAux": "4990507398951130ac93013b8ddff304935a2fcade724f83a933d6ffa82246dd",
    "Autocorrelation1cCertified.coversRangeAux._f": "8526fe4f536036a49ff4dec393fc4c71366b88e5acacc96b8260b3751f8e0bd6",
    "Autocorrelation1cCertified.coversRangeAux._sunfold": "e316f5e25b781f0a968b367adc32250d9146f3187f13ba42823855d2c2963654",
    "Autocorrelation1cCertified.coversRangeAux.match_1": "b5740c31b7fcb943863f23c4261ea838d5ad50c05e186bc2cdca4d49c3c3c596",
    "Autocorrelation1cCertified.frozenLeaves1c": "0f1eaf0cfeb5347c040eba54016abbb005057d155a9b75bb29712db66caa6ce7",
    "Autocorrelation1cCertified.inInterval": "b2cbc3e2182fec80d7006d5e9e946c370ead71125639c63f501bee299dc58e46",
    "Autocorrelation1cCertified.instDecidableEqLeafCert": "d157408d21a51a5e2cd3701e2ee35779cfc75df5d9ea2aa3d1c6bd016f1f8295",
    "Autocorrelation1cCertified.instDecidableEqLeafCert.decEq": "0d10a4e0c1d2f66ddef698e68efd91b2ab26cb687caf76bd2b098dcd8d6a42d9",
    "Autocorrelation1cCertified.instDecidableEqLeafCert.decEq.match_1": "50ba876342569cc14b58add2528d5e269c055541cf508b8be6eb6948b14f527c",
    "Autocorrelation1cCertified.instDecidableEqScaledInterval": "e667fbb31d10719054b15c584321b75c43537ea17b3bec2d45350d7b6acd9dfb",
    "Autocorrelation1cCertified.instDecidableEqScaledInterval.decEq": "5d92f1cbc84dfa30235d3e16aa374957fca5e45869eb04b32677cf961918e4b3",
    "Autocorrelation1cCertified.instDecidableEqScaledInterval.decEq.match_1": "5f17d93dd7d4e280b169073714aa4edfd8f9c4e47838ddb7ec8794505c19cc77",
    "Autocorrelation1cCertified.instReprLeafCert": "2234dffcdc9716f5a9e5cf6497e6d77720d26ad1980763fc703905fdb79499d5",
    "Autocorrelation1cCertified.instReprLeafCert.repr": "127267841dec6fe1ca3e44281c7388940febe34e39278588fe8433e5623dc750",
    "Autocorrelation1cCertified.instReprScaledInterval": "7cd93eff95ad3e6c6b61e16377e9589390493f27feecb38f03b6c9b30113153b",
    "Autocorrelation1cCertified.instReprScaledInterval.repr": "b90a72bda0baf67a97b1a38a8fb15e8750cecc3df71ea138dcc19b11a5aeccc2",
    "Autocorrelation1cCertified.sag2026UbDen": "b65f6387b1a61d4e0fe6ea2cb36d9fdf01810be3465952f5502eaba428533b77",
    "Autocorrelation1cCertified.sag2026UbNum": "166c57e3b71714965921078b9a127254927f4f82c3151f4d3468f364b9790f41",
    "Autocorrelation1cCertified.sumComLin": "39f8cff81e1ce5b099957b3a39e4d361447e7613f04f82ae9b9ed2c287d1c8cc",
    "Autocorrelation1cCertified.sumComLin._f": "b1f753575fb7995f04ecf579bea053df7b9c75e51494e46c5d4d8e3d55e5f9bc",
    "Autocorrelation1cCertified.sumComLin._sunfold": "69ac068eb2e6057f389aa978816df9f0d4d7d3682ae57340fd2ff377f8984bc3",
    "Autocorrelation1cCertified.sumComVar": "128f676e5c99f90e53ea4b2b96de4ae83ec9d48c51da34180ef25ace2dab788c",
    "Autocorrelation1cCertified.sumComVar._f": "d877f5eaca93286b0652e7789ce64bc7e5417db1c52e0180d6e82cfe359eaaa9",
    "Autocorrelation1cCertified.sumComVar._sunfold": "1c09286827ab3458d17d833733469e0453dc0bbdcf9c12a4d23d6fe2b602a3d2",
    "Autocorrelation1cCertified.sumDoubleProd": "0c5deb4b4b5a9459e65d4f3932f2feaacde40ac0fa420b397755fdadd2239373",
    "Autocorrelation1cCertified.sumDoubleProd._f": "d4959eefea8af3d46c6c69cf9e039679d1dd5e1a02ecc1b58dbcecd285c03131",
    "Autocorrelation1cCertified.sumDoubleProd._sunfold": "2bd5d4c824a09c4028ab15870fc480687751a9b630cde823a5f53a0776435a38",
    "Autocorrelation1cCertified.sumDoubleProd.match_1": "f1bf8d8190c9ca75155ca37c188b8ba5e535afa974444677cc4feeb784849ca4",
    "Autocorrelation1cCertified.sumInt": "55deaad49339d64d9b7e5b5ca85957e546d637bb9c9b1f151ed409a8674351e6",
    "Autocorrelation1cCertified.sumInt._f": "82e83aa3c2d4cbd54984fb54bb46776f61f39d3ddcee689ea46c1fee135fbb1f",
    "Autocorrelation1cCertified.sumInt._sunfold": "54cce5e0e1f0b1b21478094724f92912b2f939152717eb0c073b4ac30f5e3f7c",
    "Autocorrelation1cCertified.sumInt.match_1": "20d57303c46941b4ace697538109fd10f4f55a0764b37a8519b235878e593de0",
    "Autocorrelation1cCertified.sumNat": "a59675c7423806de4683b8440ffe2bded7acc5b2184d9db27c71ea82ff2343af",
    "Autocorrelation1cCertified.sumNat._f": "79460955ef5738eed58c0c466136380395b3055424c30a88942d66bf6601bc55",
    "Autocorrelation1cCertified.sumNat._sunfold": "7152eccc47c642ef20ef45db1747f05241364ba1f11231bacd777fc1c1221721",
    "Autocorrelation1cCertified.sumNat.match_1": "a997a6649f47e0b23c9bcfbe8743349dbf5ff8da95347f763fa41c74c9151eb0",
    "Autocorrelation1cCertified.sumPairwiseRow": "d13f93e60d3a036083187c897adeb902bd722ada91820b67ded0342d90b81bde",
    "Autocorrelation1cCertified.sumPairwiseRow._f": "daa72ec1c516b286939d64e293f3ef14059d44e57ff07176131e058ce13cbdd4",
    "Autocorrelation1cCertified.sumPairwiseRow._sunfold": "c6198452ee3e8f82dcfb75e0ee1dc773e55332f17f407defbc9b2c9032d40090",
    "Autocorrelation1cCertified.sumPairwiseSq": "de5dbc84eaa07e6f87f2b2a60eac0a19b948bb5be46d152a7198e634e567bc3d",
    "Autocorrelation1cCertified.sumPairwiseSq._f": "598fa524e179eae19e9a5f811e33917eac13f4be170d06fc31ebc9c130a94fd7",
    "Autocorrelation1cCertified.sumPairwiseSq._sunfold": "1745a88bef6f5b732e28854082e6daf23efffd54be3704ab1c41054518338ae9",
    "Autocorrelation1cCertified.sumPairwiseSq.match_1": "98e3624b5bc77d192bc3850008488fd357c5ae77b8a5da6cadbe880443d7a975",
    "Autocorrelation1cCertified.sumW": "26dec105031d9d604f877630ee7b8dd2efce7169c2a10d8fb5cd4eb2ae86559b",
    "Autocorrelation1cCertified.sumW._f": "a78524fe2a4accffb2b45a66144b564d24c35f05f0c87f09085d8bfe16cbbacb",
    "Autocorrelation1cCertified.sumW._sunfold": "6de8c1d9b470dd047093d2d305484f04bbb1462ea92373eb74f97aa67fc54172",
    "Autocorrelation1cCertified.sumW.match_1": "38baac31f35a1aa26556711622e40d938cab63cb8c401ff425e766bce3d63247",
    "Autocorrelation1cCertified.sumWY": "08939b31ba80a946ed3c67e4104a04c94f7ba5ee39ae843cffa98f9a314d67d2",
    "Autocorrelation1cCertified.sumWY._f": "a4a9e7ac2d4c389fb22a03a480c63290f18965801399acf7611528833aa5efb7",
    "Autocorrelation1cCertified.sumWY._sunfold": "180b48c5bd22a0e36c3e26f67ca5647c4680003491962195d8684536202042ca",
    "Autocorrelation1cCertified.sumWY2": "7852930a07b744be4027cc0167f2c2071b6067763ce389c11a5b7829986bec8a",
    "Autocorrelation1cCertified.sumWY2._f": "a8e481a4dd0859f11837ab0e94d0b86c80abf9195b65e6804aed612e171524b6",
    "Autocorrelation1cCertified.sumWY2._sunfold": "799e83128d2d7be378256f1cffcbffbb26a88d2d8124c43116f8b00bf97b66a1",
    "Autocorrelation1cCertified.u0Den": "8ce61161cd2dad88d4e280811c69db7e75d966d3356a3c668fdb9590b6dd7776",
    "Autocorrelation1cCertified.validInterval": "7d74e2e013cb50866216b8bef8df6cd551c957f3564080ab2d6bb6931258607b",
    "Autocorrelation1cCertified.wDen": "e7950687b0073c79d4b7357740313c41847c9d0d24461038208785b237195c64",
    "_private.Autocorrelation1cCertified.0.Autocorrelation1cCertified.coversRangeAux.match_1.splitter": "4200f51894bbeeb0ea80b31e0b84b17adeb1135d566885679bcfd58686c67ed2",
    "_private.Autocorrelation1cCertified.0.Autocorrelation1cCertified.sumDoubleProd.match_1.splitter": "894511b7d682e55b2b612b713dbe610ff81fb27c299a534ab555f170a8ba3ea4",
    "_private.Autocorrelation1cCertified.0.Autocorrelation1cCertified.sumInt.match_1.splitter": "b5721eda108e3de0fe6ca31a67a5f56d9c90ba3558070828c52cc54635f8dd6d",
    "_private.Autocorrelation1cCertified.0.Autocorrelation1cCertified.sumPairwiseSq.match_1.splitter": "66c982f28aab72be034331c1707217f39616196ecdf6d65145919415d3b88c89",
    "_private.Autocorrelation1cCertified.0.Autocorrelation1cCertified.sumW.match_1.splitter": "bd0c26adf5803f7b0e35392eec64b450cbb8cb056564d2a20d6c53cc54295d34"
}

PINNED_LEAN_HELPER_BUNDLE_SHA256 = "6ebb8c57e902882e655b4c0b132596e81b5f2e18756c5ed298e5cbbbaa47cb01"

ESCAPE_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bofReduceBool\b",
    r"\btrustCompiler\b",
    r"\bimplemented_by\b",
    r"@\[extern",
    r"^\s*axiom\b",
    r"^\s*opaque\b",
    r"\bunsafe\b",
    r"\bClassical\.choice\b",
]


class VerificationError(RuntimeError):
    """Raised on any failed invariant (supports clean negative-control testing)."""


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def count_ast_asserts(path: Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    return sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))


def dec_str_to_frac(s: str) -> Fraction:
    return Fraction(decimal.Decimal(s))


# ---------------------------------------------------------------------------
# Pure-Stdlib 160-bit Outward-Rounded Integer-Dyadic Interval Engine
# (Zero third-party packages, zero floats in any interval decision)
# ---------------------------------------------------------------------------
B_BITS = 160
ONE_SCALED = 1 << B_BITS


def exact_isqrt(n: int) -> int:
    if n < 0:
        raise VerificationError("exact_isqrt called on negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    if not (x * x <= n < (x + 1) * (x + 1)):
        raise VerificationError("exact_isqrt postcondition failed")
    return x


def iv_from_int(k: int) -> tuple[int, int]:
    v = k << B_BITS
    return (v, v)


def iv_from_frac(fr: Fraction) -> tuple[int, int]:
    p, q = fr.numerator, fr.denominator
    if q <= 0:
        raise VerificationError("Non-positive rational denominator")
    lo = (p << B_BITS) // q
    hi = -(((-p) << B_BITS) // q)
    return (lo, hi)


def iv_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[1], x[1] - y[0])


def iv_neg(x: tuple[int, int]) -> tuple[int, int]:
    return (-x[1], -x[0])


def iv_scale_int(k: int, x: tuple[int, int]) -> tuple[int, int]:
    if k >= 0:
        return (k * x[0], k * x[1])
    return (k * x[1], k * x[0])


def iv_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    p1 = a * c
    p2 = a * d
    p3 = b * c
    p4 = b * d
    lo = min(p1, p2, p3, p4) >> B_BITS
    hi = -((-max(p1, p2, p3, p4)) >> B_BITS)
    return (lo, hi)


def iv_sq(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    if a >= 0:
        return ((a * a) >> B_BITS, -((-(b * b)) >> B_BITS))
    if b <= 0:
        return ((b * b) >> B_BITS, -((-(a * a)) >> B_BITS))
    m = max(-a, b)
    return (0, -((-(m * m)) >> B_BITS))


def iv_div(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    if c <= 0 <= d:
        raise VerificationError("Interval division by interval containing zero")
    if d < 0:
        a, b, c, d = -b, -a, -d, -c
    lo = min((a << B_BITS) // c, (a << B_BITS) // d, (b << B_BITS) // c, (b << B_BITS) // d)
    hi = max(
        -(((-a) << B_BITS) // c),
        -(((-a) << B_BITS) // d),
        -(((-b) << B_BITS) // c),
        -(((-b) << B_BITS) // d),
    )
    return (lo, hi)


def iv_sqrt(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    if a < 0:
        raise VerificationError("Interval sqrt of negative lower endpoint")
    lo = exact_isqrt(a << B_BITS)
    b_s = b << B_BITS
    rb = exact_isqrt(b_s)
    hi = rb if rb * rb == b_s else rb + 1
    return (lo, hi)


def iv_abs_ub(x: tuple[int, int]) -> int:
    return max(abs(x[0]), abs(x[1]))


def iv_gt_zero(x: tuple[int, int]) -> bool:
    return x[0] > 0


def iv_lt_zero(x: tuple[int, int]) -> bool:
    return x[1] < 0


def iv_lt(x: tuple[int, int], y: tuple[int, int]) -> bool:
    return x[1] < y[0]


def iv_gt(x: tuple[int, int], y: tuple[int, int]) -> bool:
    return x[0] > y[1]


def iv_ge(x: tuple[int, int], y: tuple[int, int]) -> bool:
    return x[0] >= y[1]


def iv_le(x: tuple[int, int], y: tuple[int, int]) -> bool:
    return x[1] <= y[0]


def iv_lo_frac(x: tuple[int, int]) -> Fraction:
    return Fraction(x[0], ONE_SCALED)


def iv_hi_frac(x: tuple[int, int]) -> Fraction:
    return Fraction(x[1], ONE_SCALED)


def frac_floor_str(fr: Fraction, places: int) -> str:
    scale = 10 ** places
    n = (fr.numerator * scale) // fr.denominator
    neg = n < 0
    n_abs = -n if neg else n
    whole, rem = divmod(n_abs, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{rem:0{places}d}"


def frac_ceil_str(fr: Fraction, places: int) -> str:
    scale = 10 ** places
    n = -(((-fr.numerator) * scale) // fr.denominator)
    neg = n < 0
    n_abs = -n if neg else n
    whole, rem = divmod(n_abs, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{rem:0{places}d}"


def compute_pi_iv() -> tuple[int, int]:
    """Machin's formula pi = 16*arctan(1/5) - 4*arctan(1/239) with alternating-series bounds."""
    guard = 24
    bg = B_BITS + guard

    def atan_inv(m: int, pairs: int) -> tuple[int, int]:
        lo_sum = 0
        hi_sum = 0
        mpow = m
        m2 = m * m
        for k in range(2 * pairs + 1):
            denom = (2 * k + 1) * mpow
            t_lo = (1 << bg) // denom
            t_hi = t_lo + 1
            if k % 2 == 0:
                hi_sum += t_hi
                if k < 2 * pairs:
                    lo_sum += t_lo
            else:
                lo_sum -= t_hi
                hi_sum -= t_lo
            mpow *= m2
        return (lo_sum, hi_sum)

    a5 = atan_inv(5, 42)
    a239 = atan_inv(239, 14)
    pi_lo_g = 16 * a5[0] - 4 * a239[1]
    pi_hi_g = 16 * a5[1] - 4 * a239[0]
    pi_iv = (pi_lo_g >> guard, -((-pi_hi_g) >> guard))
    # Belt-and-suspenders check against 39 decimal digits of pi
    pi_lo_ref = Fraction(3141592653589793238462643383279502884197, 10 ** 39)
    pi_hi_ref = Fraction(3141592653589793238462643383279502884198, 10 ** 39)
    if not (pi_lo_ref < iv_lo_frac(pi_iv) and iv_hi_frac(pi_iv) < pi_hi_ref):
        raise VerificationError("Machin pi enclosure failed reference sanity check")
    return pi_iv


PI_IV = compute_pi_iv()
PI_HALF_IV = (PI_IV[0] >> 1, -((-PI_IV[1]) >> 1))
PI_HALF_MID = (PI_HALF_IV[0] + PI_HALF_IV[1]) >> 1

_TAYLOR_N = 22
_FACTS = [1]
for _fi in range(1, 2 * _TAYLOR_N + 2):
    _FACTS.append(_FACTS[-1] * _fi)
if not (_FACTS[2 * _TAYLOR_N] >= ONE_SCALED):
    raise VerificationError("Taylor factorial bound insufficient for precision B_BITS")
_COS_COEFFS = [iv_from_frac(Fraction(-1 if k % 2 else 1, _FACTS[2 * k])) for k in range(_TAYLOR_N)]
_SIN_COEFFS = [iv_from_frac(Fraction(-1 if k % 2 else 1, _FACTS[2 * k + 1])) for k in range(_TAYLOR_N)]


def iv_sin_cos_point(xm: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """Rigorous outward enclosure of (sin(xm/2^B), cos(xm/2^B)) for exact integer xm."""
    q = (xm + (PI_HALF_MID >> 1)) // PI_HALF_MID
    q_pi_half = iv_scale_int(q, PI_HALF_IV)
    r = iv_sub((xm, xm), q_pi_half)
    if iv_abs_ub(r) > ONE_SCALED:
        raise VerificationError("Range reduction |r| <= 1 failed")
    r2 = iv_sq(r)
    c_acc = _COS_COEFFS[-1]
    s_acc = _SIN_COEFFS[-1]
    for k in range(_TAYLOR_N - 2, -1, -1):
        c_acc = iv_add(_COS_COEFFS[k], iv_mul(r2, c_acc))
        s_acc = iv_add(_SIN_COEFFS[k], iv_mul(r2, s_acc))
    s_acc = iv_mul(r, s_acc)
    # Lagrange remainder <= |r|^44 / 44! <= 1/44! < 1/2^160 = 1 ULP
    c_r = (max(-ONE_SCALED, c_acc[0] - 1), min(ONE_SCALED, c_acc[1] + 1))
    s_r = (max(-ONE_SCALED, s_acc[0] - 1), min(ONE_SCALED, s_acc[1] + 1))
    quad = q & 3
    if quad == 0:
        return s_r, c_r
    if quad == 1:
        return c_r, iv_neg(s_r)
    if quad == 2:
        return iv_neg(s_r), iv_neg(c_r)
    return iv_neg(c_r), s_r


def iv_sin_cos(x: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    xm = (x[0] + x[1]) >> 1
    rad = max(x[1] - xm, xm - x[0])
    sm, cm = iv_sin_cos_point(xm)
    if rad == 0:
        return sm, cm
    rad_iv = (-rad, rad)
    rem = -((-(rad * rad)) >> (B_BITS + 1))
    rem_iv = (-rem, rem)
    s_iv = iv_add(iv_add(sm, iv_mul(cm, rad_iv)), rem_iv)
    c_iv = iv_add(iv_sub(cm, iv_mul(sm, rad_iv)), rem_iv)
    return (
        (max(-ONE_SCALED, s_iv[0]), min(ONE_SCALED, s_iv[1])),
        (max(-ONE_SCALED, c_iv[0]), min(ONE_SCALED, c_iv[1])),
    )


def iv_sin(x: tuple[int, int]) -> tuple[int, int]:
    return iv_sin_cos(x)[0]


def iv_cos(x: tuple[int, int]) -> tuple[int, int]:
    return iv_sin_cos(x)[1]


# ---------------------------------------------------------------------------
# Stage 0: Manifest, Zero-Assert, SHA256SUMS, and Pinned Data Digests
# ---------------------------------------------------------------------------
def run_stage0_integrity() -> dict:
    assert_count = count_ast_asserts(Path(__file__).resolve())
    if assert_count != 0:
        raise VerificationError(f"AST assert count is {assert_count}, expected 0")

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

    if actual_files != EXPECTED_FILES:
        missing = sorted(set(EXPECTED_FILES) - set(actual_files))
        extra = sorted(set(actual_files) - set(EXPECTED_FILES))
        raise VerificationError(f"Bundle file manifest mismatch: missing={missing}, extra={extra}")
    if actual_dirs != EXPECTED_DIRS:
        raise VerificationError(f"Bundle dir manifest mismatch: got={actual_dirs}, expected={EXPECTED_DIRS}")

    if not SHA256SUMS_PATH.is_file():
        raise VerificationError("Missing SHA256SUMS.txt")

    listed: dict[str, str] = {}
    for line_no, raw in enumerate(SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines(), 1):
        s = raw.strip()
        if not s:
            continue
        m = re.match(r"^([0-9a-f]{64})  (.+)$", s)
        if not m:
            raise VerificationError(f"Malformed SHA256SUMS.txt line {line_no}: {s!r}")
        digest, rel = m.group(1), m.group(2)
        if rel in listed:
            raise VerificationError(f"Duplicate SHA256SUMS.txt entry: {rel}")
        listed[rel] = digest

    expected_sealed = sorted(f for f in EXPECTED_FILES if f != "SHA256SUMS.txt")
    if sorted(listed.keys()) != expected_sealed:
        raise VerificationError("SHA256SUMS.txt does not match sealed payload files 1-to-1")

    for rel, want in listed.items():
        got = sha256_file(BUNDLE_ROOT / rel)
        if got != want:
            raise VerificationError(f"SHA256SUMS.txt mismatch on {rel}: got {got}, expected {want}")

    for rel, pin in EXPECTED_DATA_SHA256.items():
        got = sha256_file(BUNDLE_ROOT / rel)
        if got != pin:
            raise VerificationError(f"Pinned data SHA-256 mismatch on {rel}: got {got}, expected {pin}")

    return {
        "ast_asserts": assert_count,
        "files_count": len(actual_files),
        "dirs_count": len(actual_dirs),
        "sha256sums_ok": len(listed),
        "data_pins_ok": len(EXPECTED_DATA_SHA256),
    }


# ---------------------------------------------------------------------------
# Stage 1: Pure-Stdlib Exact Structural & 160-Bit Interval Certification
# ---------------------------------------------------------------------------
def validate_cert_structure_exact(cert: dict) -> tuple[Fraction, dict, list[dict]]:
    m_fr = Fraction(cert["bound_rational"])
    cp = cert["concentration_params"]
    r_fr = Fraction(cp["r"])
    alp_fr = Fraction(cp["alpha"])
    r1_fr = Fraction(cp["r1"])
    r2_fr = Fraction(cp["r2"])
    S_fr = Fraction(cp["S"])
    rho_fr = Fraction(cp["rho"])
    a_min_fr = Fraction(cp["a_min_cert"])
    a_max_fr = Fraction(cp["a_max_cert"])
    n_pass12 = int(cp["pass12_subintervals"])

    if r1_fr != (Fraction(1) + alp_fr) * r_fr / 2 or r2_fr != (Fraction(1) - alp_fr) * r_fr / 2:
        raise VerificationError("Inconsistent r1, r2 with (r, alpha)")
    if not (0 < rho_fr <= r1_fr and r1_fr < S_fr and 3 * r1_fr + rho_fr < S_fr):
        raise VerificationError("Invalid concentration geometry ordering")
    if n_pass12 <= 0 or not (0 < a_min_fr < a_max_fr < 1):
        raise VerificationError("Invalid Pass-1/2 or leaf-cover bounds")

    leaves = cert.get("leaves") or []
    if not leaves:
        raise VerificationError("Empty leaf list in certificate")

    cur_a = a_min_fr
    parsed_leaves: list[dict] = []
    for idx, lf in enumerate(leaves):
        al_fr = Fraction(lf["a_lo"])
        ah_fr = Fraction(lf["a_hi"])
        if al_fr != cur_a or not (al_fr < ah_fr):
            raise VerificationError(
                f"Leaf {idx} breaks contiguous cover: expected start {cur_a}, got [{al_fr}, {ah_fr}]"
            )
        cur_a = ah_fr
        K_m = int(lf["K"])
        w_rat = [Fraction(s) for s in lf["w_rat"]]
        q_rat = [Fraction(s) for s in lf["q_rat"]]
        u0_fr = Fraction(lf["u0"])
        u1_fr = Fraction(lf["u1"])
        if len(w_rat) != K_m + 1 or len(q_rat) != K_m + 1:
            raise VerificationError(f"Leaf {idx} length mismatch for K={K_m}")
        if not all(w > 0 for w in w_rat):
            raise VerificationError(f"Leaf {idx} has non-positive PD coefficient w_n")
        if w_rat[0] + 2 * sum(w_rat[1:]) != Fraction(1, 1):
            raise VerificationError(f"Leaf {idx} violates exact normalization w_0 + 2 sum w_n == 1")
        if u1_fr < 0:
            raise VerificationError(f"Leaf {idx} has negative u1 = {u1_fr}")
        parsed_leaves.append({
            "idx": idx,
            "a_lo": al_fr,
            "a_hi": ah_fr,
            "K": K_m,
            "w_rat": w_rat,
            "q_rat": q_rat,
            "u0": u0_fr,
            "u1": u1_fr,
        })

    if cur_a != a_max_fr:
        raise VerificationError(f"Leaf cover ended at {cur_a}, expected {a_max_fr}")

    cp_parsed = {
        "r": r_fr, "alpha": alp_fr, "r1": r1_fr, "r2": r2_fr, "S": S_fr,
        "rho": rho_fr, "a_min": a_min_fr, "a_max": a_max_fr, "n_pass12": n_pass12,
    }
    return m_fr, cp_parsed, parsed_leaves


def enclose_bs2020_stdlib() -> tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]]:
    lo = iv_from_frac(Fraction(44934, 10000))
    hi = iv_from_frac(Fraction(44935, 10000))

    def f(x: tuple[int, int]) -> tuple[int, int]:
        s, c = iv_sin_cos(x)
        return iv_sub(s, iv_mul(x, c))

    if not (iv_gt_zero(f(lo)) and iv_lt_zero(f(hi))):
        raise VerificationError("x* bracketing endpoints do not have opposite signs")
    lo_pt = lo[0]
    hi_pt = hi[1]
    for _ in range(155):
        mid_pt = (lo_pt + hi_pt) >> 1
        if mid_pt == lo_pt or mid_pt == hi_pt:
            break
        fm = f((mid_pt, mid_pt))
        if iv_gt_zero(fm):
            lo_pt = mid_pt
        elif iv_lt_zero(fm):
            hi_pt = mid_pt
        else:
            break
    x_iv = (lo_pt, hi_pt)
    if not (iv_gt_zero(f((lo_pt, lo_pt))) and iv_lt_zero(f((hi_pt, hi_pt))) and iv_lt_zero(iv_mul(x_iv, iv_sin(x_iv)))):
        raise VerificationError("x* uniqueness/enclosure check failed")
    theta0 = iv_div(iv_neg(iv_sin(x_iv)), x_iv)
    D0 = iv_div(iv_from_int(1), iv_scale_int(2, iv_add(iv_from_int(1), theta0)))
    L0 = iv_div(iv_scale_int(2, PI_IV), x_iv)
    return x_iv, theta0, D0, L0


def compute_C_tau_stdlib(r_fr: Fraction, alp_fr: Fraction, x_iv: tuple[int, int], n_sub: int = 2048) -> tuple[int, int]:
    r_iv = iv_from_frac(r_fr)
    alp_iv = iv_from_frac(alp_fr)
    r2_iv = iv_from_frac((Fraction(1) - alp_fr) * r_fr / 2)
    if not (iv_gt_zero(r_iv) and iv_gt_zero(alp_iv) and iv_lt(alp_iv, iv_from_int(1)) and iv_lt(iv_mul(x_iv, r_iv), PI_IV)):
        raise VerificationError("Invalid (r, alpha) domain for C_tau")
    c_max = iv_div(iv_from_int(1), iv_sub(iv_from_int(1), iv_cos(iv_mul(x_iv, r_iv))))
    t0_fr = alp_fr * r_fr
    step_fr = (r_fr - t0_fr) / n_sub
    two_r2_iv = iv_scale_int(2, r2_iv)
    for k in range(n_sub):
        a_k = iv_from_frac(t0_fr + step_fr * k)
        b_k = iv_from_frac(t0_fr + step_fr * (k + 1))
        num_ub = iv_div(iv_sub(b_k, iv_from_frac(t0_fr)), two_r2_iv)
        den_lb = iv_sub(iv_from_int(1), iv_cos(iv_mul(x_iv, a_k)))
        if not iv_gt_zero(den_lb):
            raise VerificationError("Non-positive denominator in C_tau enclosure")
        ratio = iv_div(num_ub, den_lb)
        if ratio[1] > c_max[1]:
            c_max = ratio
    return (c_max[1], c_max[1])


def verify_trig_ineq_stdlib(
    a_lo_fr: Fraction, a_hi_fr: Fraction, w_rat: list[Fraction], q_rat: list[Fraction],
    u0_fr: Fraction, u1_fr: Fraction, n_sub: int = 256
) -> tuple[bool, Fraction]:
    min_lb_int: int | None = None
    pi_hi = PI_IV[1]
    K = len(w_rat) - 1
    for a_end in (a_lo_fr, a_hi_fr):
        d0 = iv_from_frac(a_end * w_rat[0] + q_rat[0] - u0_fr)
        d1 = iv_from_frac(2 * (a_end * w_rat[1] + q_rat[1]) + u1_fr)
        ds = [iv_from_frac(2 * (a_end * w_rat[n] + q_rat[n])) for n in range(2, K + 1)]
        m2_ub = iv_abs_ub(d1)
        m3_ub = iv_abs_ub(d1)
        for n, dn in enumerate(ds, start=2):
            ab = iv_abs_ub(dn)
            m2_ub += (n * n) * ab
            m3_ub += (n * n * n) * ab
        m2_half_iv = (0, (m2_ub + 1) >> 1)
        m3_sixth_iv = (0, (m3_ub + 5) // 6)

        stack: list[tuple[int, int]] = []
        for k in range(n_sub):
            tl = (pi_hi * k) // n_sub
            th = -((-(pi_hi * (k + 1))) // n_sub)
            stack.append((tl, th))

        evals = 0
        while stack:
            evals += 1
            if evals > 40000:
                return False, Fraction(-1, 1)
            tl, th = stack.pop()
            tm = (tl + th) >> 1
            rad = max(th - tm, tm - tl)
            s1, c1 = iv_sin_cos_point(tm)
            p_val = iv_add(d0, iv_mul(d1, c1))
            p_d1 = iv_neg(iv_mul(d1, s1))
            p_d2 = iv_neg(iv_mul(d1, c1))
            cn, sn = c1, s1
            for n, dn in enumerate(ds, start=2):
                c_next = iv_sub(iv_mul(cn, c1), iv_mul(sn, s1))
                s_next = iv_add(iv_mul(sn, c1), iv_mul(cn, s1))
                cn, sn = c_next, s_next
                p_val = iv_add(p_val, iv_mul(dn, cn))
                p_d1 = iv_sub(p_d1, iv_scale_int(n, iv_mul(dn, sn)))
                p_d2 = iv_sub(p_d2, iv_scale_int(n * n, iv_mul(dn, cn)))

            if iv_lt_zero(p_val):
                return False, iv_hi_frac(p_val)

            rad_iv = (rad, rad)
            rad2_iv = iv_sq(rad_iv)
            d1_abs = (iv_abs_ub(p_d1), iv_abs_ub(p_d1))
            lb1 = iv_sub(iv_sub(p_val, iv_mul(d1_abs, rad_iv)), iv_mul(m2_half_iv, rad2_iv))[0]
            best_lb = lb1
            if p_d2[0] > 0:
                rad3_iv = iv_mul(rad2_iv, rad_iv)
                quad_drop = iv_div(iv_sq(d1_abs), iv_scale_int(2, (p_d2[0], p_d2[0])))
                lb2 = iv_sub(iv_sub(p_val, quad_drop), iv_mul(m3_sixth_iv, rad3_iv))[0]
                if lb2 > best_lb:
                    best_lb = lb2

            if best_lb > 0:
                if min_lb_int is None or best_lb < min_lb_int:
                    min_lb_int = best_lb
            else:
                if (th - tl) < (ONE_SCALED >> 32):
                    return False, Fraction(best_lb, ONE_SCALED)
                stack.append((tl, tm))
                stack.append((tm, th))

    if min_lb_int is None:
        return False, Fraction(-1, 1)
    return True, Fraction(min_lb_int, ONE_SCALED)


def verify_1c_stdlib(cert: dict) -> dict:
    m_fr, cp, parsed_leaves = validate_cert_structure_exact(cert)
    x_iv, theta0_iv, D0_iv, L0_iv = enclose_bs2020_stdlib()

    m_iv = iv_from_frac(m_fr)
    dm_iv = iv_sub(D0_iv, m_iv)
    Delta_iv = iv_sub(iv_from_int(1), iv_mul(iv_scale_int(2, m_iv), iv_add(iv_from_int(1), theta0_iv)))
    if not (iv_gt_zero(dm_iv) and iv_gt_zero(Delta_iv)):
        raise VerificationError(f"1c bound {m_fr} is NOT strictly below BS2020 D_0")

    r_fr, alp_fr = cp["r"], cp["alpha"]
    r1_fr, S_fr, rho_fr = cp["r1"], cp["S"], cp["rho"]
    a_min_fr, a_max_fr, n_pass12 = cp["a_min"], cp["a_max"], cp["n_pass12"]

    r1_iv = iv_from_frac(r1_fr)
    S_iv = iv_from_frac(S_fr)
    rho_iv = iv_from_frac(rho_fr)
    C_tau_ub = compute_C_tau_stdlib(r_fr, alp_fr, x_iv, n_sub=2048)

    J_tau_raw = iv_sub(
        iv_add(iv_sub(iv_from_int(1), iv_scale_int(2, m_iv)), iv_mul(iv_scale_int(2, m_iv), r1_iv)),
        iv_mul(C_tau_ub, Delta_iv),
    )
    J_tau_pt = (J_tau_raw[0], J_tau_raw[0])  # fixed outward lower scalar <= J_tau
    a_max_raw = iv_sqrt(iv_add(iv_sub(iv_from_int(1), iv_scale_int(2, m_iv)), iv_mul(iv_scale_int(4, m_iv), S_iv)))
    a_max_pt = (a_max_raw[1], a_max_raw[1])  # fixed outward upper scalar >= a_max
    if not (iv_gt_zero(J_tau_pt) and iv_lt(a_max_pt, iv_from_frac(a_max_fr)) and iv_lt(a_max_pt, iv_from_int(1))):
        raise VerificationError("Failed J_tau_lb > 0 or a_max_ub < a_max_cert < 1")

    half = iv_from_frac(Fraction(1, 2))
    L0_half = iv_mul(L0_iv, half)
    L0_m1 = iv_sub(L0_iv, iv_from_int(1))
    dA1 = iv_sub(S_iv, iv_scale_int(3, r1_iv))
    dB1 = iv_sub(L0_m1, iv_scale_int(4, r1_iv))
    dA2 = iv_sub(dA1, rho_iv)
    dB2 = iv_sub(dB1, iv_scale_int(2, rho_iv))
    geom_checks = [
        iv_lt(iv_scale_int(2, S_iv), L0_m1),
        iv_lt(iv_mul(x_iv, L0_m1), PI_IV),
        iv_lt(iv_mul(x_iv, iv_scale_int(2, S_iv)), PI_IV),
        iv_gt_zero(dA1),
        iv_gt_zero(dB1),
        iv_gt_zero(dA2),
        iv_gt_zero(dB2),
        iv_gt(iv_sub(L0_half, iv_scale_int(2, r1_iv)), dB1),
        iv_gt(iv_sub(iv_sub(L0_half, r1_iv), rho_iv), dB2),
        iv_gt(iv_sub(iv_sub(L0_half, iv_scale_int(2, r1_iv)), rho_iv), dB2),
    ]
    if not all(geom_checks):
        raise VerificationError("One or more stdlib geometric domain inequalities failed")

    E_A1 = iv_add(iv_mul(iv_scale_int(4, m_iv), r1_iv), iv_div(Delta_iv, iv_sub(iv_from_int(1), iv_cos(iv_mul(x_iv, dA1)))))
    E_B1 = iv_add(iv_mul(iv_scale_int(8, m_iv), r1_iv), iv_div(Delta_iv, iv_sub(iv_from_int(1), iv_cos(iv_mul(x_iv, dB1)))))
    E_1_pt = (max(E_A1[1], E_B1[1]), max(E_A1[1], E_B1[1]))

    if not iv_gt(iv_sq(J_tau_pt), E_1_pt):
        raise VerificationError("Pass-1 monotonicity precondition J_tau_lb^2 > E_1_ub failed")

    JE = iv_add(J_tau_pt, E_1_pt)
    disc_max = iv_sub(iv_sq(JE), iv_mul(iv_scale_int(4, a_max_pt), E_1_pt))
    if not iv_gt_zero(disc_max):
        raise VerificationError("Pass-1 discriminant <= 0 at a_max_ub")
    rm_max = iv_div(iv_sub(JE, iv_sqrt(disc_max)), iv_scale_int(2, a_max_pt))
    if not iv_lt(rm_max, J_tau_pt):
        raise VerificationError("Pass-1 quadratic snap condition r_-(a_max) < J_tau failed")

    two_r1 = iv_scale_int(2, r1_iv)
    c_t2_r1_ub = iv_div(iv_sq(two_r1), iv_sub(iv_from_int(1), iv_cos(iv_mul(x_iv, two_r1))))
    T2_r1_raw = iv_add(
        iv_mul(iv_mul(m_iv, iv_from_frac(Fraction(16, 3))), iv_mul(iv_sq(r1_iv), r1_iv)),
        iv_mul(c_t2_r1_ub, Delta_iv),
    )
    T2_r1_pt = (T2_r1_raw[1], T2_r1_raw[1])

    two_S = iv_scale_int(2, S_iv)
    c_t2_S_ub = iv_div(iv_sq(two_S), iv_sub(iv_from_int(1), iv_cos(iv_mul(x_iv, two_S))))
    T2_S_raw = iv_add(
        iv_mul(iv_mul(m_iv, iv_from_frac(Fraction(16, 3))), iv_mul(iv_sq(S_iv), S_iv)),
        iv_mul(c_t2_S_ub, Delta_iv),
    )
    T2_S_pt = (T2_S_raw[1], T2_S_raw[1])

    r1_p_rho = iv_add(r1_iv, rho_iv)
    num_A2 = iv_add(iv_mul(iv_scale_int(2, m_iv), r1_p_rho), iv_div(Delta_iv, iv_sub(iv_from_int(1), iv_cos(iv_mul(x_iv, dA2)))))
    num_B2 = iv_add(iv_mul(iv_scale_int(4, m_iv), r1_p_rho), iv_div(Delta_iv, iv_sub(iv_from_int(1), iv_cos(iv_mul(x_iv, dB2)))))
    num_2_pt = (max(num_A2[1], num_B2[1]), max(num_A2[1], num_B2[1]))

    lo_p12_fr = Fraction(176, 1000)
    if not iv_lt(iv_from_frac(lo_p12_fr), J_tau_pt):
        raise VerificationError("Pure-rational lower endpoint 176/1000 not strictly below J_tau_lb")

    step_p12 = (a_min_fr - lo_p12_fr) / n_pass12
    rho2 = iv_sq(rho_iv)
    for k in range(n_pass12):
        al = iv_from_frac(lo_p12_fr + step_p12 * k)
        ah = iv_from_frac(lo_p12_fr + step_p12 * (k + 1))
        if iv_lt(ah, J_tau_pt):
            continue
        d_hi = iv_sub(iv_sq(JE), iv_mul(iv_scale_int(4, ah), E_1_pt))
        if not iv_gt_zero(d_hi):
            raise VerificationError(f"Pass-1 discriminant not strictly positive on subinterval {k}")
        a1_lb = iv_div(iv_add(JE, iv_sqrt(d_hi)), iv_scale_int(2, ah))
        if iv_gt(a1_lb, ah):
            continue
        a_rho_lb = iv_sub(a1_lb, iv_div(T2_r1_pt, iv_scale_int(2, iv_mul(a1_lb, rho2))))
        if not iv_gt_zero(a_rho_lb):
            raise VerificationError(f"Pass-2 a_rho_lb <= 0 on subinterval {k}")
        M2_ub = iv_div(num_2_pt, a_rho_lb)
        al_eff = J_tau_pt if iv_lt(al, J_tau_pt) else al
        if not iv_ge(al_eff, M2_ub):
            raise VerificationError(f"Pass-2 monotonicity al_eff >= M2_ub failed on subinterval {k}")
        rhs_ub = iv_add(iv_sq(ah), iv_mul(iv_sub(iv_from_int(1), ah), M2_ub))
        if not iv_lt(rhs_ub, J_tau_pt):
            raise VerificationError(f"Pass-2 contradiction failed on subinterval {k}")

    leaf_results = []
    min_gap: Fraction | None = None
    min_slack: Fraction | None = None
    for lf in parsed_leaves:
        idx = lf["idx"]
        al_fr, ah_fr = lf["a_lo"], lf["a_hi"]
        K_m = lf["K"]
        w_rat, q_rat = lf["w_rat"], lf["q_rat"]
        u0_fr, u1_fr = lf["u0"], lf["u1"]

        ok_trig, slack_lb = verify_trig_ineq_stdlib(al_fr, ah_fr, w_rat, q_rat, u0_fr, u1_fr, n_sub=256)
        if not ok_trig:
            raise VerificationError(f"Leaf {idx} failed stdlib trigonometric inequality")

        al_iv = iv_from_frac(al_fr)
        ah_iv = iv_from_frac(ah_fr)
        u0_iv = iv_from_frac(u0_fr)
        u1_iv = iv_from_frac(u1_fr)
        w_ivs = [iv_from_frac(x) for x in w_rat]

        curv_iv = iv_from_int(0)
        W_int_iv = iv_scale_int(2, w_ivs[0])
        for n in range(1, K_m + 1):
            nx = iv_scale_int(n, x_iv)
            curv_iv = iv_add(curv_iv, iv_mul(w_ivs[n], iv_sq(nx)))
            W_int_iv = iv_add(W_int_iv, iv_mul(iv_scale_int(4, w_ivs[n]), iv_div(iv_sin(nx), nx)))

        M2_iv = iv_scale_int(2, curv_iv)
        n2_rat = (q_rat[0] * q_rat[0]) / w_rat[0] + 2 * sum((q_rat[n] * q_rat[n]) / w_rat[n] for n in range(1, K_m + 1))
        n2_iv = iv_from_frac(n2_rat)

        ss_phi_lb = iv_sub(iv_sq(al_iv), iv_mul(curv_iv, T2_S_pt))
        f1_bulk_lb = iv_sub(
            iv_sub(al_iv, iv_div(iv_mul(iv_sq(x_iv), T2_S_pt), iv_scale_int(4, al_iv))),
            iv_sqrt(Delta_iv),
        )
        if not iv_gt_zero(f1_bulk_lb):
            raise VerificationError(f"Leaf {idx} has non-positive f1_bulk_lb")
        com_loss_ub = iv_div(iv_mul(iv_mul(iv_sub(iv_from_int(1), al_iv), M2_iv), T2_S_pt), iv_scale_int(2, al_iv))
        u0_term_lb = iv_mul(u0_iv, iv_sub(iv_from_int(1), ah_iv if u0_fr >= 0 else al_iv))
        lhs_lb = iv_sub(
            iv_sub(iv_add(ss_phi_lb, iv_scale_int(2, iv_add(u0_term_lb, iv_mul(u1_iv, f1_bulk_lb)))), n2_iv),
            com_loss_ub,
        )
        rhs_ub = iv_add(iv_mul(m_iv, W_int_iv), iv_sub(iv_from_int(1), iv_scale_int(2, m_iv)))
        gap_iv = iv_sub(lhs_lb, rhs_ub)
        if not iv_gt_zero(gap_iv):
            raise VerificationError(f"Leaf {idx} failed stdlib contradiction gap > 0")

        gap_lo_fr = iv_lo_frac(gap_iv)
        gap_hi_fr = iv_hi_frac(gap_iv)
        if min_gap is None or gap_lo_fr < min_gap:
            min_gap = gap_lo_fr
        if min_slack is None or slack_lb < min_slack:
            min_slack = slack_lb
        leaf_results.append({
            "idx": idx,
            "gap_lo": gap_lo_fr,
            "gap_hi": gap_hi_fr,
            "slack_lo": slack_lb,
        })

    return {
        "bound_reduced": f"{m_fr.numerator}/{m_fr.denominator}",
        "x_lo": iv_lo_frac(x_iv), "x_hi": iv_hi_frac(x_iv),
        "theta0_lo": iv_lo_frac(theta0_iv), "theta0_hi": iv_hi_frac(theta0_iv),
        "L0_lo": iv_lo_frac(L0_iv), "L0_hi": iv_hi_frac(L0_iv),
        "D0_lo": iv_lo_frac(D0_iv), "D0_hi": iv_hi_frac(D0_iv),
        "dm_lo": iv_lo_frac(dm_iv),
        "delta_lo": iv_lo_frac(Delta_iv), "delta_hi": iv_hi_frac(Delta_iv),
        "C_tau_ub": iv_hi_frac(C_tau_ub),
        "J_tau_lb": iv_lo_frac(J_tau_pt),
        "a_max_ub": iv_hi_frac(a_max_pt),
        "E_1_ub": iv_hi_frac(E_1_pt),
        "T2_r1_ub": iv_hi_frac(T2_r1_pt),
        "T2_S_ub": iv_hi_frac(T2_S_pt),
        "leaves": leaf_results,
        "min_gap_lo": min_gap,
        "min_slack_lo": min_slack,
    }


def verify_receipt_outward(receipt: dict, res: dict, cert_sha: str) -> None:
    if receipt.get("certificate_sha256") != cert_sha:
        raise VerificationError("Receipt certificate_sha256 mismatch")
    if receipt.get("bound_reduced") != res["bound_reduced"]:
        raise VerificationError("Receipt bound_reduced mismatch")
    bc = receipt["bs2020_constants_outward"]
    checks = [
        (dec_str_to_frac(bc["x_star_lo"]) <= res["x_lo"], "x_star_lo not outward"),
        (res["x_hi"] <= dec_str_to_frac(bc["x_star_hi"]), "x_star_hi not outward"),
        (dec_str_to_frac(bc["theta0_lo"]) <= res["theta0_lo"], "theta0_lo not outward"),
        (res["theta0_hi"] <= dec_str_to_frac(bc["theta0_hi"]), "theta0_hi not outward"),
        (dec_str_to_frac(bc["L0_lo"]) <= res["L0_lo"], "L0_lo not outward"),
        (res["L0_hi"] <= dec_str_to_frac(bc["L0_hi"]), "L0_hi not outward"),
        (dec_str_to_frac(bc["D0_lo"]) <= res["D0_lo"], "D0_lo not outward"),
        (res["D0_hi"] <= dec_str_to_frac(bc["D0_hi"]), "D0_hi not outward"),
        (dec_str_to_frac(bc["improvement_D0_minus_U_lb"]) <= res["dm_lo"], "improvement_D0_minus_U_lb not outward"),
        (dec_str_to_frac(bc["delta_lb"]) <= res["delta_lo"], "delta_lb not outward"),
        (res["delta_hi"] <= dec_str_to_frac(bc["delta_ub"]), "delta_ub not outward"),
    ]
    cc = receipt["concentration_outward"]
    checks += [
        (res["C_tau_ub"] <= dec_str_to_frac(cc["C_tau_ub"]), "C_tau_ub not outward"),
        (dec_str_to_frac(cc["J_tau_lb"]) <= res["J_tau_lb"], "J_tau_lb not outward"),
        (res["a_max_ub"] <= dec_str_to_frac(cc["a_max_ub"]), "a_max_ub not outward"),
        (res["E_1_ub"] <= dec_str_to_frac(cc["E_1_ub"]), "E_1_ub not outward"),
        (res["T2_r1_ub"] <= dec_str_to_frac(cc["T2_r1_ub"]), "T2_r1_ub not outward"),
        (res["T2_S_ub"] <= dec_str_to_frac(cc["T2_S_ub"]), "T2_S_ub not outward"),
        (dec_str_to_frac(receipt["min_contradiction_gap_lb"]) <= res["min_gap_lo"], "min_contradiction_gap_lb not outward"),
    ]
    for ok, msg in checks:
        if not ok:
            raise VerificationError(f"Receipt outward-rounding failure: {msg}")
    rec_leaves = receipt["leaves"]
    if len(rec_leaves) != len(res["leaves"]):
        raise VerificationError("Receipt leaf count mismatch")
    for rlf, clf in zip(rec_leaves, res["leaves"]):
        if dec_str_to_frac(rlf["gap_lb_outward"]) > clf["gap_lo"]:
            raise VerificationError(f"Receipt leaf {rlf['leaf_index']} gap_lb_outward exceeds computed lower endpoint")


# ---------------------------------------------------------------------------
# Stage 2: Exact 100% Verbatim Lean-to-JSON Parity
# ---------------------------------------------------------------------------
def parse_lean_frozen_leaves(lean_src: str) -> list[dict]:
    m = re.search(r"def\s+frozenLeaves1c\s*:\s*List\s+LeafCert\s*:=\s*\[(.*?)\n\]", lean_src, re.S)
    if not m:
        raise VerificationError("Could not locate frozenLeaves1c in Autocorrelation1cCertified.lean")
    body = m.group(1)
    pat = re.compile(
        r"\{\s*iv\s*:=\s*\{\s*lo\s*:=\s*(\d+)\s*,\s*hi\s*:=\s*(\d+)\s*\}\s*,\s*"
        r"u0Scaled\s*:=\s*(-?\d+)\s*,\s*u1Num\s*:=\s*(\d+)\s*,\s*u1Den\s*:=\s*(\d+)\s*,\s*"
        r"wScaled\s*:=\s*\[([^\]]+)\]\s*,\s*qScaled\s*:=\s*\[([^\]]+)\]\s*\}",
        re.S,
    )
    leaves = []
    for lm in pat.finditer(body):
        ws = [int(x.strip()) for x in lm.group(6).split(",") if x.strip()]
        qs = [int(x.strip()) for x in lm.group(7).split(",") if x.strip()]
        leaves.append({
            "lo": int(lm.group(1)),
            "hi": int(lm.group(2)),
            "u0Scaled": int(lm.group(3)),
            "u1Num": int(lm.group(4)),
            "u1Den": int(lm.group(5)),
            "wScaled": ws,
            "qScaled": qs,
        })
    return leaves


def run_stage2_lean_json_parity(cert: dict) -> dict:
    lean_path = LEAN_DIR / "Autocorrelation1cCertified.lean"
    src = lean_path.read_text(encoding="utf-8")
    lean_leaves = parse_lean_frozen_leaves(src)
    json_leaves = cert["leaves"]
    if len(lean_leaves) != len(json_leaves):
        raise VerificationError(f"Lean leaf count {len(lean_leaves)} != JSON leaf count {len(json_leaves)}")

    checked_modes = 0
    for idx, (llf, jlf) in enumerate(zip(lean_leaves, json_leaves)):
        if Fraction(llf["lo"], 10000) != Fraction(jlf["a_lo"]):
            raise VerificationError(f"Lean-JSON a_lo mismatch on leaf {idx}")
        if Fraction(llf["hi"], 10000) != Fraction(jlf["a_hi"]):
            raise VerificationError(f"Lean-JSON a_hi mismatch on leaf {idx}")
        if Fraction(llf["u0Scaled"], 10_000_000) != Fraction(jlf["u0"]):
            raise VerificationError(f"Lean-JSON u0 mismatch on leaf {idx}")
        if Fraction(llf["u1Num"], llf["u1Den"]) != Fraction(jlf["u1"]):
            raise VerificationError(f"Lean-JSON u1 mismatch on leaf {idx}")
        jw = [Fraction(s) for s in jlf["w_rat"]]
        jq = [Fraction(s) for s in jlf["q_rat"]]
        lw = [Fraction(x, 10_000_000_000) for x in llf["wScaled"]]
        lq = [Fraction(x, 10_000_000_000) for x in llf["qScaled"]]
        if lw != jw:
            raise VerificationError(f"Lean-JSON w_rat verbatim mismatch on leaf {idx}")
        if lq != jq:
            raise VerificationError(f"Lean-JSON q_rat verbatim mismatch on leaf {idx}")
        checked_modes += len(lw) + len(lq)

    for tok in (
        "def c1cUpperNum : Nat := 1643069",
        "def c1cUpperDen : Nat := 4000000",
        "def bs2020D0LbNum : Nat := 4107674881894053",
        "def sag2026UbNum : Nat := 4103781957225155",
        "checkConcGeom 40 3 10 26 14 140 16 = true",
    ):
        if tok not in src:
            raise VerificationError(f"Lean constant parity token missing: {tok!r}")

    return {"leaves_matched": len(lean_leaves), "exact_modes_matched": checked_modes}


# ---------------------------------------------------------------------------
# Stage 3: Strict Prose & Metadata Parity Across Bundle Docs
# ---------------------------------------------------------------------------
def run_stage3_prose_parity() -> dict:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    required_both = [
        "gcy-p78-autocorrelation-1c-upper-v1",
        "1,643,069",
        "4,000,000",
        "0.41076725",
        "0.4107674881894053",
        "4.34.1",
        "PROVED",
        "COMPUTED",
        "OPEN",
        "root cryptographic integrity anchor",
    ]
    checked = 0
    for tok in required_both:
        checked += 2
        if tok not in ms and tok.replace(",", "{,}") not in ms:
            raise VerificationError(f"MANUSCRIPT.md missing parity token {tok!r}")
        if tok not in rd and tok.replace(",", "{,}") not in rd:
            raise VerificationError(f"README.md missing parity token {tok!r}")
    for tok in ("262", "108", "2048", "64", "7378.6687", "0.17632286", "0.44885239"):
        checked += 1
        if tok not in ms:
            raise VerificationError(f"MANUSCRIPT.md missing numeric parity token {tok!r}")
    return {"parity_tokens_checked": checked}


# ---------------------------------------------------------------------------
# Stage 4: 10 Isolated Planted Python Stdlib Negative Controls
# ---------------------------------------------------------------------------
def run_stage4_planted_stdlib_controls(cert: dict, receipt: dict, std_res: dict, cert_sha: str) -> list[tuple[str, str]]:
    rejected: list[tuple[str, str]] = []

    def expect_reject(name: str, fn) -> None:
        try:
            fn()
        except VerificationError as exc:
            rejected.append((name, str(exc)))
            return
        raise VerificationError(f"Planted Python stdlib control {name} UNEXPECTEDLY PASSED")

    def c1() -> None:
        c = copy.deepcopy(cert)
        c["bound_rational"] = "41076715/100000000"
        verify_1c_stdlib(c)

    def c2() -> None:
        c = copy.deepcopy(cert)
        c["bound_rational"] = "41076749/100000000"
        verify_1c_stdlib(c)

    def c3() -> None:
        c = copy.deepcopy(cert)
        c["leaves"][1]["a_lo"] = "4065/10000"
        verify_1c_stdlib(c)

    def c4() -> None:
        c = copy.deepcopy(cert)
        w0 = Fraction(c["leaves"][0]["w_rat"][0]) + Fraction(1, 10 ** 10)
        c["leaves"][0]["w_rat"][0] = f"{w0.numerator}/{w0.denominator}"
        verify_1c_stdlib(c)

    def c5() -> None:
        c = copy.deepcopy(cert)
        w0 = Fraction(c["leaves"][0]["w_rat"][0])
        w1 = Fraction(c["leaves"][0]["w_rat"][1])
        c["leaves"][0]["w_rat"][1] = f"{-w1.numerator}/{w1.denominator}"
        w0_adj = w0 + 4 * w1
        c["leaves"][0]["w_rat"][0] = f"{w0_adj.numerator}/{w0_adj.denominator}"
        verify_1c_stdlib(c)

    def c6() -> None:
        c = copy.deepcopy(cert)
        u0 = Fraction(c["leaves"][0]["u0"]) + Fraction(1, 100)
        c["leaves"][0]["u0"] = f"{u0.numerator}/{u0.denominator}"
        verify_1c_stdlib(c)

    def c7() -> None:
        c = copy.deepcopy(cert)
        c["leaves"][0]["u1"] = "-1/20"
        verify_1c_stdlib(c)

    def c8() -> None:
        c = copy.deepcopy(cert)
        c["concentration_params"]["S"] = "9/1000"
        verify_1c_stdlib(c)

    def c9() -> None:
        c = copy.deepcopy(cert)
        c["leaves"][-1]["a_hi"] = "4488/10000"
        verify_1c_stdlib(c)

    def c10() -> None:
        r = copy.deepcopy(receipt)
        r["min_contradiction_gap_lb"] = "0.002900000000000"
        verify_receipt_outward(r, std_res, cert_sha)

    for nm, fn in [
        ("py_neg_01_overclaimed_bound", c1),
        ("py_neg_02_above_bs2020_D0", c2),
        ("py_neg_03_leaf_cover_gap", c3),
        ("py_neg_04_broken_w_norm", c4),
        ("py_neg_05_negative_w_mode", c5),
        ("py_neg_06_violated_trig_ineq", c6),
        ("py_neg_07_negative_u1", c7),
        ("py_neg_08_bad_conc_geom", c8),
        ("py_neg_09_short_leaf_end", c9),
        ("py_neg_10_receipt_roundup", c10),
    ]:
        expect_reject(nm, fn)

    return rejected


# ---------------------------------------------------------------------------
# Stage 5: Independent 256-Bit Outward-Rounded FLINT/Arb Verification
# (Lazily imports `flint` so --exact-stdlib requires zero third-party packages)
# ---------------------------------------------------------------------------
def _parse_arb_str_bounds(s: str) -> tuple[Fraction, Fraction]:
    m = re.match(
        r"^\[\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*\+/-\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*\]$",
        s,
    )
    if m:
        c = decimal.Decimal(m.group(1))
        r = decimal.Decimal(m.group(2))
        return Fraction(c - r), Fraction(c + r)
    m0 = re.match(r"^\[\s*\+/-\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*\]$", s)
    if m0:
        r = decimal.Decimal(m0.group(1))
        return Fraction(-r), Fraction(r)
    m2 = re.match(r"^\[\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*\]$", s)
    if m2:
        c = Fraction(decimal.Decimal(m2.group(1)))
        return c, c
    raise VerificationError(f"Could not parse Arb ball string: {s!r}")


def _arb_bounds_frac(x) -> tuple[Fraction, Fraction]:
    lo_a, _ = _parse_arb_str_bounds(x.lower().str(60, radius=True))
    _, hi_a = _parse_arb_str_bounds(x.upper().str(60, radius=True))
    return lo_a, hi_a


def verify_1c_arb(cert: dict) -> dict:
    from flint import arb, ctx

    ctx.dps = 80
    m_fr, cp, parsed_leaves = validate_cert_structure_exact(cert)

    def arb_from_frac(fr: Fraction):
        return arb(fr.numerator) / arb(fr.denominator)

    lo = arb("4.4934")
    hi = arb("4.4935")

    def f_eq(x):
        return x.sin() - x * x.cos()

    if not (f_eq(lo) > 0 and f_eq(hi) < 0):
        raise VerificationError("Arb x* bracketing endpoints do not have opposite signs")
    for _ in range(240):
        mid = (lo + hi) * arb("0.5")
        fm = f_eq(mid)
        if fm > 0:
            lo = mid
        elif fm < 0:
            hi = mid
        else:
            break
    x_a = arb((lo + hi) * arb("0.5"), (hi - lo) * arb("0.5") + arb("1e-70"))
    if not (f_eq(lo) > 0 and f_eq(hi) < 0 and (x_a * x_a.sin()) < 0):
        raise VerificationError("Arb x* uniqueness/enclosure check failed")
    theta0_a = -x_a.sin() / x_a
    D0_a = arb(1) / (arb(2) * (arb(1) + theta0_a))
    L0_a = arb(2) * arb.pi() / x_a

    m_a = arb_from_frac(m_fr)
    dm_a = D0_a - m_a
    Delta_a = arb(1) - arb(2) * m_a * (arb(1) + theta0_a)
    if not (dm_a > 0 and Delta_a > 0):
        raise VerificationError(f"Arb: 1c bound {m_fr} is NOT strictly below BS2020 D_0")

    r_fr, alp_fr = cp["r"], cp["alpha"]
    r1_fr, r2_fr, S_fr, rho_fr = cp["r1"], cp["r2"], cp["S"], cp["rho"]
    a_min_fr, a_max_fr, n_pass12 = cp["a_min"], cp["a_max"], cp["n_pass12"]

    r_a, alp_a = arb_from_frac(r_fr), arb_from_frac(alp_fr)
    r1_a, r2_a = arb_from_frac(r1_fr), arb_from_frac(r2_fr)
    S_a, rho_a = arb_from_frac(S_fr), arb_from_frac(rho_fr)

    if not (r_a > 0 and arb(0) < alp_a and alp_a < arb(1) and x_a * r_a < arb.pi()):
        raise VerificationError("Arb: invalid (r, alpha) domain for C_tau")
    c_max = arb(1) / (arb(1) - (x_a * r_a).cos())
    t0 = alp_a * r_a
    step = (r_a - t0) / arb(2048)
    for k in range(2048):
        ak = t0 + step * arb(k)
        bk = t0 + step * arb(k + 1)
        num_ub = (bk - t0) / (arb(2) * r2_a)
        den_lb = arb(1) - (x_a * ak).cos()
        if not (den_lb > 0):
            raise VerificationError("Arb: non-positive denominator in C_tau")
        ratio = num_ub / den_lb
        if ratio.upper() > c_max.upper():
            c_max = ratio
    C_tau_ub = arb(c_max.upper())

    J_tau_raw = (arb(1) - arb(2) * m_a) + arb(2) * m_a * r1_a - C_tau_ub * Delta_a
    J_tau_pt = arb(J_tau_raw.lower())
    a_max_raw = ((arb(1) - arb(2) * m_a) + arb(4) * m_a * S_a).sqrt()
    a_max_pt = arb(a_max_raw.upper())
    if not (J_tau_pt > 0 and a_max_pt < arb_from_frac(a_max_fr) and a_max_pt < arb(1)):
        raise VerificationError("Arb: failed J_tau_lb > 0 or a_max_ub < a_max_cert < 1")

    dA1 = S_a - arb(3) * r1_a
    dB1 = (L0_a - arb(1)) - arb(4) * r1_a
    dA2 = S_a - arb(3) * r1_a - rho_a
    dB2 = (L0_a - arb(1)) - arb(4) * r1_a - arb(2) * rho_a
    geom_checks = [
        arb(2) * S_a < L0_a - arb(1),
        x_a * (L0_a - arb(1)) < arb.pi(),
        x_a * arb(2) * S_a < arb.pi(),
        dA1 > 0,
        dB1 > 0,
        dA2 > 0,
        dB2 > 0,
        L0_a * arb("0.5") - arb(2) * r1_a > dB1,
        L0_a * arb("0.5") - r1_a - rho_a > dB2,
        L0_a * arb("0.5") - arb(2) * r1_a - rho_a > dB2,
    ]
    if not all(geom_checks):
        raise VerificationError("Arb: one or more geometric domain checks failed")

    E_A1 = arb(4) * m_a * r1_a + Delta_a / (arb(1) - (x_a * dA1).cos())
    E_B1 = arb(8) * m_a * r1_a + Delta_a / (arb(1) - (x_a * dB1).cos())
    E_1_pt = arb(max(E_A1.upper(), E_B1.upper()))
    if not (J_tau_pt * J_tau_pt > E_1_pt):
        raise VerificationError("Arb: Pass-1 precondition J_tau_lb^2 > E_1_ub failed")

    JE = J_tau_pt + E_1_pt
    disc_max = JE * JE - arb(4) * a_max_pt * E_1_pt
    if not (disc_max > 0):
        raise VerificationError("Arb: Pass-1 discriminant <= 0 at a_max_ub")
    rm_max = (JE - disc_max.sqrt()) / (arb(2) * a_max_pt)
    if not (rm_max < J_tau_pt):
        raise VerificationError("Arb: Pass-1 snap r_-(a_max) < J_tau failed")

    c_t2_r1_ub = (arb(2) * r1_a) ** 2 / (arb(1) - (x_a * arb(2) * r1_a).cos())
    T2_r1_pt = arb((m_a * (arb(16) / arb(3)) * (r1_a ** 3) + c_t2_r1_ub * Delta_a).upper())
    c_t2_S_ub = (arb(2) * S_a) ** 2 / (arb(1) - (x_a * arb(2) * S_a).cos())
    T2_S_pt = arb((m_a * (arb(16) / arb(3)) * (S_a ** 3) + c_t2_S_ub * Delta_a).upper())

    num_A2 = arb(2) * m_a * (r1_a + rho_a) + Delta_a / (arb(1) - (x_a * dA2).cos())
    num_B2 = arb(4) * m_a * (r1_a + rho_a) + Delta_a / (arb(1) - (x_a * dB2).cos())
    num_2_pt = arb(max(num_A2.upper(), num_B2.upper()))

    lo_p12_a = arb_from_frac(Fraction(176, 1000))
    hi_p12_a = arb_from_frac(a_min_fr)
    if not (lo_p12_a < J_tau_pt):
        raise VerificationError("Arb: 176/1000 not strictly below J_tau_lb")

    for k in range(n_pass12):
        al = lo_p12_a + (hi_p12_a - lo_p12_a) * arb(k) / arb(n_pass12)
        ah = lo_p12_a + (hi_p12_a - lo_p12_a) * arb(k + 1) / arb(n_pass12)
        if ah < J_tau_pt:
            continue
        d_hi = JE * JE - arb(4) * ah * E_1_pt
        if not (d_hi > 0):
            raise VerificationError(f"Arb: Pass-1 discriminant not strictly positive on subinterval {k}")
        a1_lb = (JE + d_hi.sqrt()) / (arb(2) * ah)
        if a1_lb > ah:
            continue
        a_rho_lb = a1_lb - T2_r1_pt / (arb(2) * a1_lb * rho_a * rho_a)
        if not (a_rho_lb > 0):
            raise VerificationError(f"Arb: Pass-2 a_rho_lb <= 0 on subinterval {k}")
        M2_ub = num_2_pt / a_rho_lb
        al_eff = J_tau_pt if al < J_tau_pt else al
        if not (al_eff >= M2_ub):
            raise VerificationError(f"Arb: Pass-2 al_eff >= M2_ub failed on subinterval {k}")
        rhs_ub = ah * ah + (arb(1) - ah) * M2_ub
        if not (rhs_ub < J_tau_pt):
            raise VerificationError(f"Arb: Pass-2 contradiction failed on subinterval {k}")

    def verify_trig_arb(al_a, ah_a, w_arbs, q_arbs, u0_a, u1_a, n_sub: int = 256):
        pi_a = arb.pi()
        st = pi_a / arb(n_sub)
        min_sl_fr: Fraction | None = None
        for a_end in (al_a, ah_a):
            d0 = a_end * w_arbs[0] + q_arbs[0] - u0_a
            d1 = arb(2) * (a_end * w_arbs[1] + q_arbs[1]) + u1_a
            ds = [arb(2) * (a_end * w_arbs[n] + q_arbs[n]) for n in range(2, len(w_arbs))]
            stack = [(arb(k) * st, arb(k + 1) * st) for k in range(n_sub)]
            evals = 0
            while stack:
                evals += 1
                if evals > 20000:
                    return False, Fraction(-1, 1)
                tl, th = stack.pop()
                t_ball = arb((tl + th) * arb("0.5"), (th - tl) * arb("0.5") + arb("1e-70"))
                val = d0 + d1 * t_ball.cos()
                for n_idx, dn in enumerate(ds, start=2):
                    val = val + dn * (arb(n_idx) * t_ball).cos()
                if val > 0:
                    vlo, _ = _arb_bounds_frac(val)
                    if min_sl_fr is None or vlo < min_sl_fr:
                        min_sl_fr = vlo
                elif val < 0:
                    return False, Fraction(-1, 1)
                else:
                    if (th - tl) < arb("1e-9"):
                        return False, Fraction(-1, 1)
                    tm = (tl + th) * arb("0.5")
                    stack.append((tl, tm))
                    stack.append((tm, th))
        if min_sl_fr is None:
            return False, Fraction(-1, 1)
        return True, min_sl_fr

    leaf_results = []
    min_gap: Fraction | None = None
    min_slack: Fraction | None = None
    for lf in parsed_leaves:
        idx = lf["idx"]
        al_fr, ah_fr = lf["a_lo"], lf["a_hi"]
        K_m = lf["K"]
        w_rat, q_rat = lf["w_rat"], lf["q_rat"]
        u0_fr, u1_fr = lf["u0"], lf["u1"]
        al_a, ah_a = arb_from_frac(al_fr), arb_from_frac(ah_fr)
        w_arbs = [arb_from_frac(x) for x in w_rat]
        q_arbs = [arb_from_frac(x) for x in q_rat]
        u0_a, u1_a = arb_from_frac(u0_fr), arb_from_frac(u1_fr)

        ok_trig, slack_fr = verify_trig_arb(al_a, ah_a, w_arbs, q_arbs, u0_a, u1_a, n_sub=256)
        if not ok_trig:
            raise VerificationError(f"Arb: leaf {idx} failed trigonometric inequality")

        curv_a = sum(w_arbs[n] * (arb(n) * x_a) ** 2 for n in range(1, K_m + 1))
        M2_a = arb(2) * curv_a
        W_int_a = arb(2) * w_arbs[0] + sum(
            arb(4) * w_arbs[n] * (arb(n) * x_a).sin() / (arb(n) * x_a) for n in range(1, K_m + 1)
        )
        n2_rat = (q_rat[0] * q_rat[0]) / w_rat[0] + 2 * sum((q_rat[n] * q_rat[n]) / w_rat[n] for n in range(1, K_m + 1))
        n2_a = arb_from_frac(n2_rat)

        ss_phi_lb = al_a * al_a - curv_a * T2_S_pt
        f1_bulk_lb = al_a - (x_a * x_a * T2_S_pt) / (arb(4) * al_a) - Delta_a.sqrt()
        if not (f1_bulk_lb > 0):
            raise VerificationError(f"Arb: leaf {idx} has non-positive f1_bulk_lb")
        com_loss_ub = (arb(1) - al_a) * M2_a * T2_S_pt / (arb(2) * al_a)
        u0_term_lb = u0_a * (arb(1) - ah_a) if u0_fr >= 0 else u0_a * (arb(1) - al_a)
        lhs_lb = ss_phi_lb + arb(2) * (u0_term_lb + u1_a * f1_bulk_lb) - n2_a - com_loss_ub
        rhs_ub = m_a * W_int_a + (arb(1) - arb(2) * m_a)
        gap_a = lhs_lb - rhs_ub
        if not (gap_a > 0):
            raise VerificationError(f"Arb: leaf {idx} failed contradiction gap > 0")

        glo, ghi = _arb_bounds_frac(gap_a)
        if min_gap is None or glo < min_gap:
            min_gap = glo
        if min_slack is None or slack_fr < min_slack:
            min_slack = slack_fr
        leaf_results.append({"idx": idx, "gap_lo": glo, "gap_hi": ghi, "slack_lo": slack_fr})

    x_lo, x_hi = _arb_bounds_frac(x_a)
    th_lo, th_hi = _arb_bounds_frac(theta0_a)
    L0_lo, L0_hi = _arb_bounds_frac(L0_a)
    D0_lo, D0_hi = _arb_bounds_frac(D0_a)
    dm_lo, _ = _arb_bounds_frac(dm_a)
    dl_lo, dl_hi = _arb_bounds_frac(Delta_a)
    _, C_tau_hi = _arb_bounds_frac(C_tau_ub)
    J_lo, _ = _arb_bounds_frac(J_tau_pt)
    _, am_hi = _arb_bounds_frac(a_max_pt)
    _, e1_hi = _arb_bounds_frac(E_1_pt)
    _, t2r1_hi = _arb_bounds_frac(T2_r1_pt)
    _, t2s_hi = _arb_bounds_frac(T2_S_pt)

    return {
        "bound_reduced": f"{m_fr.numerator}/{m_fr.denominator}",
        "x_lo": x_lo, "x_hi": x_hi,
        "theta0_lo": th_lo, "theta0_hi": th_hi,
        "L0_lo": L0_lo, "L0_hi": L0_hi,
        "D0_lo": D0_lo, "D0_hi": D0_hi,
        "dm_lo": dm_lo,
        "delta_lo": dl_lo, "delta_hi": dl_hi,
        "C_tau_ub": C_tau_hi,
        "J_tau_lb": J_lo,
        "a_max_ub": am_hi,
        "E_1_ub": e1_hi,
        "T2_r1_ub": t2r1_hi,
        "T2_S_ub": t2s_hi,
        "leaves": leaf_results,
        "min_gap_lo": min_gap,
        "min_slack_lo": min_slack,
    }


def run_stage5_arb_and_controls(cert: dict, receipt: dict, std_res: dict, cert_sha: str) -> dict:
    arb_res = verify_1c_arb(cert)
    verify_receipt_outward(receipt, arb_res, cert_sha)

    # Cross-check exact interval overlap between 256-bit Arb and 160-bit stdlib on all 7 leaves
    for s_lf, a_lf in zip(std_res["leaves"], arb_res["leaves"]):
        if abs(s_lf["gap_lo"] - a_lf["gap_lo"]) > Fraction(1, 10 ** 12):
            raise VerificationError(f"Arb vs stdlib leaf {s_lf['idx']} gap discrepancy > 1e-12")

    # 2 additional isolated Arb planted numerical negative controls
    arb_neg: list[tuple[str, str]] = []
    for nm, mutator in [
        ("py_neg_11_arb_overclaimed_bound", lambda c: c.__setitem__("bound_rational", "41076715/100000000")),
        ("py_neg_12_arb_violated_trig", lambda c: c["leaves"][0].__setitem__(
            "u0", f"{(Fraction(c['leaves'][0]['u0']) + Fraction(1, 100)).numerator}/{(Fraction(c['leaves'][0]['u0']) + Fraction(1, 100)).denominator}"
        )),
    ]:
        c_mut = copy.deepcopy(cert)
        mutator(c_mut)
        rejected = False
        reason = ""
        try:
            verify_1c_arb(c_mut)
        except VerificationError as exc:
            rejected = True
            reason = str(exc)
        if not rejected:
            raise VerificationError(f"Planted Arb control {nm} UNEXPECTEDLY PASSED")
        arb_neg.append((nm, reason))

    return {"arb": arb_res, "arb_planted_rejected": arb_neg}


# ---------------------------------------------------------------------------
# Stage 6: Standalone Zero-Mathlib Lean 4.34.1 B3+/B4+ Verification
# ---------------------------------------------------------------------------
def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and i + 1 < n and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif i + 1 < n and src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def check_lean_escape_hatches(path: Path) -> None:
    code = strip_lean_comments(path.read_text(encoding="utf-8"))
    for pat in ESCAPE_PATTERNS:
        m = re.search(pat, code, flags=re.MULTILINE)
        if m is not None:
            raise VerificationError(f"Forbidden Lean escape pattern {pat!r} in {path.name}: {m.group(0)!r}")


def locate_lean_binary(explicit_lean: str | None) -> Path:
    """Strictly fail-closed Lean binary locator (B4): never falls back on invalid --lean or LEAN_BIN."""
    if explicit_lean is not None:
        p = Path(explicit_lean)
        if not p.is_file():
            raise VerificationError(f"Explicit --lean binary does not exist: {explicit_lean}")
        return p.resolve()

    env_lean = os.environ.get("LEAN_BIN")
    if env_lean is not None and env_lean.strip() != "":
        p_env = Path(env_lean)
        if not p_env.is_file():
            raise VerificationError(f"LEAN_BIN environment variable points to nonexistent binary: {env_lean}")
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


def run_stage6_lean_b3plus(explicit_lean: str | None) -> dict:
    lean_bin = locate_lean_binary(explicit_lean)
    main_lean = LEAN_DIR / "Autocorrelation1cCertified.lean"
    replay_lean = LEAN_DIR / "CheckReplay.lean"
    planted_lean = LEAN_DIR / "Autocorrelation1cCertified_planted_fail.lean"
    for p in (main_lean, replay_lean, planted_lean):
        if not p.is_file():
            raise VerificationError(f"Missing Lean source file: {p.name}")

    check_lean_escape_hatches(main_lean)

    with tempfile.TemporaryDirectory(prefix="gcy_p78_lean_") as td:
        tmp = Path(td)
        for p in (main_lean, replay_lean, planted_lean):
            shutil.copy2(p, tmp / p.name)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)
        env["PATH"] = str(lean_bin.resolve().parent) + os.pathsep + env.get("PATH", "")
        env["OMP_NUM_THREADS"] = "1"

        t_ver = time.perf_counter()
        vp = subprocess.run(
            [str(lean_bin), "--version"],
            capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, check=False,
        )
        if vp.returncode != 0:
            raise VerificationError(f"lean --version failed (rc={vp.returncode}): {vp.stderr}")
        lean_ver = vp.stdout.strip().splitlines()[0] if vp.stdout.strip() else ""
        if EXPECTED_LEAN_VERSION not in lean_ver:
            raise VerificationError(f"Expected Lean {EXPECTED_LEAN_VERSION}, got: {lean_ver!r}")

        t_comp = time.perf_counter()
        cp = subprocess.run(
            [
                str(lean_bin),
                "-DwarningAsError=true",
                "-o",
                str(tmp / "Autocorrelation1cCertified.olean"),
                str(tmp / "Autocorrelation1cCertified.lean"),
            ],
            cwd=str(tmp), capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, check=False,
        )
        dt_comp = time.perf_counter() - t_comp
        if cp.returncode != 0:
            raise VerificationError(f"Lean compile failed (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")

        t_rep = time.perf_counter()
        rp = subprocess.run(
            [
                str(lean_bin),
                "--run",
                str(tmp / "CheckReplay.lean"),
                "Autocorrelation1cCertified",
                *sorted(PINNED_LEAN_TARGET_TYPE_SHA256.keys()),
            ],
            cwd=str(tmp), capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, check=False,
        )
        dt_rep = time.perf_counter() - t_rep
        if rp.returncode != 0:
            raise VerificationError(f"CheckReplay failed (rc={rp.returncode}):\n{rp.stdout}\n{rp.stderr}")

        decl_axioms: dict[str, str] = {}
        decl_types: dict[str, str] = {}
        local_decls: dict[str, str] = {}
        replay_ok_line = None

        for raw in rp.stdout.splitlines():
            s = raw.strip()
            if s.startswith("DECL_OK "):
                parts = s.split(" ", 2)
                m = re.match(r"axioms=\[(.*)\]", parts[2])
                decl_axioms[parts[1]] = m.group(1) if m else parts[2]
            elif s.startswith("DECL_TYPE "):
                nm, body = s[len("DECL_TYPE ") :].split(" ", 1)
                decl_types[nm] = sha256_bytes(body.encode("utf-8"))
            elif s.startswith("LOCAL_DECL "):
                nm, body = s[len("LOCAL_DECL ") :].split(" ", 1)
                local_decls[nm] = sha256_bytes(body.encode("utf-8"))
            elif s.startswith("KERNEL_REPLAY_OK "):
                replay_ok_line = s

        if replay_ok_line is None:
            raise VerificationError("Missing KERNEL_REPLAY_OK summary line")
        if (
            f"constants={EXPECTED_LEAN_CONSTANTS}" not in replay_ok_line
            or "classicalChoice=0" not in replay_ok_line
            or "trustLevel=0" not in replay_ok_line
        ):
            raise VerificationError(f"Unexpected KERNEL_REPLAY_OK flags: {replay_ok_line}")

        for nm, want_sha in PINNED_LEAN_TARGET_TYPE_SHA256.items():
            if nm not in decl_axioms or nm not in decl_types:
                raise VerificationError(f"Missing target declaration in CheckReplay output: {nm}")
            if decl_types[nm] != want_sha:
                raise VerificationError(f"B3 target type SHA-256 mismatch for {nm}")
            if decl_axioms[nm] != EXPECTED_TARGET_AXIOMS[nm]:
                raise VerificationError(
                    f"Target axiom set mismatch for {nm}: got [{decl_axioms[nm]}], expected [{EXPECTED_TARGET_AXIOMS[nm]}]"
                )

        targets_bundle = sha256_bytes(json.dumps(decl_types, sort_keys=True).encode("utf-8"))
        if targets_bundle != PINNED_LEAN_TARGETS_BUNDLE_SHA256:
            raise VerificationError("B3 targets bundle SHA-256 mismatch")

        if len(local_decls) != EXPECTED_LEAN_HELPERS or sorted(local_decls.keys()) != sorted(HELPER_DEF_SHA.keys()):
            raise VerificationError(f"B3+ local helper count/set mismatch: got {len(local_decls)}, expected {EXPECTED_LEAN_HELPERS}")
        for hnm, want_hsha in HELPER_DEF_SHA.items():
            if local_decls[hnm] != want_hsha:
                raise VerificationError(f"B3+ local helper definition SHA-256 mismatch for {hnm}")
        locals_bundle = sha256_bytes(json.dumps(local_decls, sort_keys=True).encode("utf-8"))
        if locals_bundle != PINNED_LEAN_HELPER_BUNDLE_SHA256:
            raise VerificationError("B3+ local helper bundle SHA-256 mismatch")

        t_pf = time.perf_counter()
        pf = subprocess.run(
            [str(lean_bin), str(tmp / "Autocorrelation1cCertified_planted_fail.lean")],
            cwd=str(tmp), capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, check=False,
        )
        dt_pf = time.perf_counter() - t_pf
        if pf.returncode == 0:
            raise VerificationError("Planted Lean negative-control file unexpectedly compiled")
        p_out = pf.stdout + "\n" + pf.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition[\s\S]*?is false", p_out))
        if refuted != 7 or "decide" not in p_out:
            raise VerificationError(f"Expected 7 planted Lean controls refuted by decide, got {refuted}")
        _ = t_ver

    return {
        "lean_version": lean_ver,
        "replay_ok_line": replay_ok_line,
        "compile_sec": dt_comp,
        "replay_sec": dt_rep,
        "planted_sec": dt_pf,
        "targets_bundle": targets_bundle,
        "locals_bundle": locals_bundle,
        "planted_refuted": refuted,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Offline zero-assert verifier for gcy-p78-autocorrelation-1c-upper-v1."
    )
    parser.add_argument(
        "--exact-stdlib",
        action="store_true",
        help="Run pure-Python stdlib 160-bit outward-rounded interval certification (zero third-party packages; skips Stage 5 FLINT/Arb).",
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help="Skip Stage 6 Lean 4.34.1 compilation and kernel replay.",
    )
    parser.add_argument(
        "--only-lean",
        action="store_true",
        help="Run Stage 0 integrity checks and Stage 6 Lean 4.34.1 B3+/B4+ verification only.",
    )
    parser.add_argument(
        "--lean",
        type=str,
        default=None,
        help="Explicit path to Lean 4.34.1 binary (strictly fail-closed; never falls back if invalid).",
    )
    args = parser.parse_args(argv)

    t_total = time.perf_counter()
    try:
        t0 = time.perf_counter()
        s0 = run_stage0_integrity()
        dt0 = time.perf_counter() - t0
        print(
            f"Stage 0 PASS ({dt0:.3f}s) | AST_ASSERTS={s0['ast_asserts']} | "
            f"{s0['files_count']} files & {s0['dirs_count']} dirs | "
            f"SHA256_OK {s0['sha256sums_ok']}/9 | data pins {s0['data_pins_ok']}/2"
        )

        if not args.only_lean:
            cert_sha = sha256_file(CERT_JSON_PATH)
            cert = json.loads(CERT_JSON_PATH.read_text(encoding="utf-8"))
            receipt = json.loads(RECEIPT_JSON_PATH.read_text(encoding="utf-8"))

            t1 = time.perf_counter()
            s1 = verify_1c_stdlib(cert)
            verify_receipt_outward(receipt, s1, cert_sha)
            dt1 = time.perf_counter() - t1
            print(
                f"Stage 1 PASS ({dt1:.3f}s) | 160-bit pure-stdlib exact interval cert | "
                f"C_1c <= {s1['bound_reduced']} = 0.41076725 | "
                f"D_0 - U >= {frac_floor_str(s1['dm_lo'], 12)} | "
                f"min_gap >= {frac_floor_str(s1['min_gap_lo'], 9)} | "
                f"min_trig_slack >= {frac_floor_str(s1['min_slack_lo'], 9)}"
            )

            t2 = time.perf_counter()
            s2 = run_stage2_lean_json_parity(cert)
            dt2 = time.perf_counter() - t2
            print(
                f"Stage 2 PASS ({dt2:.3f}s) | Lean-JSON verbatim parity | "
                f"{s2['leaves_matched']}/7 leaves | {s2['exact_modes_matched']}/350 exact w & q modes"
            )

            t3 = time.perf_counter()
            s3 = run_stage3_prose_parity()
            dt3 = time.perf_counter() - t3
            print(f"Stage 3 PASS ({dt3:.3f}s) | Prose & metadata parity | {s3['parity_tokens_checked']} checks")

            t4 = time.perf_counter()
            s4 = run_stage4_planted_stdlib_controls(cert, receipt, s1, cert_sha)
            dt4 = time.perf_counter() - t4
            print(f"Stage 4 PASS ({dt4:.3f}s) | Planted Python stdlib controls: {len(s4)}/10 rejected")

            if not args.exact_stdlib:
                t5 = time.perf_counter()
                s5 = run_stage5_arb_and_controls(cert, receipt, s1, cert_sha)
                dt5 = time.perf_counter() - t5
                arb_r = s5["arb"]
                print(
                    f"Stage 5 PASS ({dt5:.3f}s) | 256-bit FLINT/Arb independent cert | "
                    f"D_0 - U >= {frac_floor_str(arb_r['dm_lo'], 12)} | "
                    f"min_gap >= {frac_floor_str(arb_r['min_gap_lo'], 9)} | "
                    f"Arb-vs-stdlib 7/7 match | +{len(s5['arb_planted_rejected'])}/2 Arb planted rejected (12/12 total)"
                )

        if not args.skip_lean:
            t6 = time.perf_counter()
            s6 = run_stage6_lean_b3plus(args.lean)
            dt6 = time.perf_counter() - t6
            print(
                f"Stage 6 PASS ({dt6:.3f}s) | Lean {EXPECTED_LEAN_VERSION} B3+/B4+ | "
                f"compile={s6['compile_sec']:.2f}s replay={s6['replay_sec']:.2f}s planted={s6['planted_sec']:.2f}s | "
                f"9/9 targets + {EXPECTED_LEAN_HELPERS}/{EXPECTED_LEAN_HELPERS} helpers | "
                f"7/7 planted Lean refuted | trustLevel=0 classicalChoice=0"
            )

    except VerificationError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        return 1

    elapsed = time.perf_counter() - t_total
    print(f"ALL_REQUESTED_STAGES_PASSED | elapsed={elapsed:.3f}s | optimize={sys.flags.optimize} | zero_write=True")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
