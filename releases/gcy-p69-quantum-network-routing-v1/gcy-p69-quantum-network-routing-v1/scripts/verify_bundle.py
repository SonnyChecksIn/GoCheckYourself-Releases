#!/usr/bin/env python3
"""Standalone zero-assert, zero-write GCY-2 offline verifier for gcy-p69-quantum-network-routing-v1.

Pure Python 3 standard library only (zero third-party imports); safe under `python -O -I`.
Verifies:
  - Stage 0: Zero AST assert self-check, exact 14-file & 3-directory disk manifest, SHA256SUMS.txt 1-to-1 integrity.
  - Stage 1A: Exact dual-prime Gaussian-integer validity (1000033 / 350504 and 1000081 / 111009),
              exact n = 3 untwisted all-rung-cut polynomial closure (5 H_C = -5 I + 14 H_0 + 3 H_0^2 - 2 H_0^3),
              disconnected 2-dimer positive control, connected 3-path full-rank control,
              and n = 8 twisted balanced code splitter orthogonality, 16-moment parking & rail-exchange symmetry.
  - Stage 1B: Full-scope replay of all 80,843 symmetry-reduced pair certificates in data/pair_certificates.jsonl
              covering all 21,518,402 labelled configurations (2,209,690 two-catcher + 19,308,712 three-catcher)
              across all 28 (n, closure) families (n = 3..16), using exact 48-bit lane-packed modular Krylov rank
              lower bounds (independent second prime 1000081 across all 80,843 rows + primary prime 1000033 cross-check
              on n = 3..8), exact cleared-denominator (scale 60) rational invariant-kernel upper bounds on all 19,453
              rank-deficient rows, exact automorphism-group invariance and disjoint key/pair orbit partitions,
              and exact parity with data/census_summary.json.
  - Stage 2: Exact parity across MANUSCRIPT.md, README.md, CITATION.cff, data/census_summary.json,
             Section 2.1 Formal-to-Informal Bridge table (27 targets), Lean source header docstring axiom breakdown,
             root cryptographic anchor, OPEN boundaries, required citations, and clean-room hygiene scan.
  - Stage 3: 7/7 isolated `python -O -I` planted Python negative controls rejected (exit=1 with expected error).
  - Stage 4: Live standalone zero-Mathlib Lean 4.34.1 compile (-DwarningAsError=true, 0 warnings),
             fail-closed --lean / LEAN_BIN resolution with PATH prepend and LEAN_SYSROOT detection (B4+),
             CheckReplay.lean --emit-canonical at trustLevel=0 (619 constants, 27/27 pinned canonical Expr
             target types + 206/206 pinned transitive local helper definitions independently re-hashed in Python,
             0 Classical.choice, live Section 2.1 Bridge & Lean-header axiom cross-check), and 4/4 planted Lean
             controls refuted by kernel `decide` with explicit stderr verification.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

BUNDLE = Path(__file__).resolve().parent.parent
DATA_DIR = BUNDLE / "data"
LEAN_DIR = BUNDLE / "lean"
EXPECTED_LEAN_VERSION = "4.34.1"

P1, IM1 = 1000033, 350504
P2, IM2 = 1000081, 111009
LANE_SHIFT = 48
LANE_MASK = (1 << LANE_SHIFT) - 1
SHIFTS_CACHE: dict[int, tuple[int, ...]] = {
    n: tuple(i * LANE_SHIFT for i in range(n)) for n in range(1, 35)
}

EXPECTED_DIRS = frozenset({
    "data",
    "lean",
    "scripts",
})

EXPECTED_FILES = frozenset({
    "CITATION.cff",
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/census_summary.json",
    "data/pair_certificates.jsonl",
    "lean/CheckReplay.lean",
    "lean/PolyClosure_planted_fail.lean",
    "lean/QuantumRoutingCertified.lean",
    "lean/QuantumRoutingCertified_planted_fail.lean",
    "lean/RankOverclaim_planted_fail.lean",
    "lean/SplitterAndPrime_planted_fail.lean",
    "scripts/verify_bundle.py",
})

COMPILE_ORDER = [
    "QuantumRoutingCertified",
]

EXPECTED_LEAN_CONSTANTS = 619
EXPECTED_EMPTY_AXIOM_TARGETS = 8
EXPECTED_PROPEXT_AXIOM_TARGETS = 9
EXPECTED_QP_AXIOM_TARGETS = 10
LEAN_TARGETS = [
    "QuantumRoutingCertified.invisible_add_damping",
    "QuantumRoutingCertified.jointInvisible_add_feedback",
    "QuantumRoutingCertified.jointInvisible_add_port_damping",
    "QuantumRoutingCertified.invisibleUpTo_eq_invisible_of_monic",
    "QuantumRoutingCertified.column_iff",
    "QuantumRoutingCertified.captureIsIdentity_iff",
    "QuantumRoutingCertified.captureIsIdentity_iff_finite_moments",
    "QuantumRoutingCertified.routingSpace_disjoint",
    "QuantumRoutingCertified.routingSpace_orthogonal_of_output_balance",
    "QuantumRoutingCertified.routes_iff_diagonal_and_no_cross",
    "QuantumRoutingCertified.route_from_balance",
    "QuantumRoutingCertified.bridge_multiport_dark_of_gen_orth",
    "QuantumRoutingCertified.bridge_multiport_re_inner_gen",
    "QuantumRoutingCertified.bridge_multiport_dissipative_nonpos",
    "QuantumRoutingCertified.bridge_discrete_telescoping_balance",
    "QuantumRoutingCertified.gaussInt_modP_add",
    "QuantumRoutingCertified.gaussInt_modP_mul",
    "QuantumRoutingCertified.gaussInt_nonzero_of_modP_nonzero",
    "QuantumRoutingCertified.census_primes_i_square_valid",
    "QuantumRoutingCertified.rational_invariant_basis_sound",
    "QuantumRoutingCertified.exceptional_n3_poly_identity",
    "QuantumRoutingCertified.poly_invariance_preserves_dark",
    "QuantumRoutingCertified.halfSplit_planted_shortcut_fails",
    "QuantumRoutingCertified.passive_copy_and_overlap_obstruction",
    "QuantumRoutingCertified.positive_dimer_and_connected_path_controls",
    "QuantumRoutingCertified.stepH0_16_eq_matVecInt",
    "QuantumRoutingCertified.balanced_splitter_n8_certified",
]
PINNED_LEAN_TARGET_AXIOMS: dict[str, str] = {
    "QuantumRoutingCertified.invisible_add_damping": "propext",
    "QuantumRoutingCertified.jointInvisible_add_feedback": "propext",
    "QuantumRoutingCertified.jointInvisible_add_port_damping": "Quot.sound, propext",
    "QuantumRoutingCertified.invisibleUpTo_eq_invisible_of_monic": "propext",
    "QuantumRoutingCertified.column_iff": "propext",
    "QuantumRoutingCertified.captureIsIdentity_iff": "propext",
    "QuantumRoutingCertified.captureIsIdentity_iff_finite_moments": "propext",
    "QuantumRoutingCertified.routingSpace_disjoint": "",
    "QuantumRoutingCertified.routingSpace_orthogonal_of_output_balance": "",
    "QuantumRoutingCertified.routes_iff_diagonal_and_no_cross": "propext",
    "QuantumRoutingCertified.route_from_balance": "propext",
    "QuantumRoutingCertified.bridge_multiport_dark_of_gen_orth": "Quot.sound, propext",
    "QuantumRoutingCertified.bridge_multiport_re_inner_gen": "Quot.sound, propext",
    "QuantumRoutingCertified.bridge_multiport_dissipative_nonpos": "Quot.sound, propext",
    "QuantumRoutingCertified.bridge_discrete_telescoping_balance": "",
    "QuantumRoutingCertified.gaussInt_modP_add": "Quot.sound, propext",
    "QuantumRoutingCertified.gaussInt_modP_mul": "Quot.sound, propext",
    "QuantumRoutingCertified.gaussInt_nonzero_of_modP_nonzero": "propext",
    "QuantumRoutingCertified.census_primes_i_square_valid": "",
    "QuantumRoutingCertified.rational_invariant_basis_sound": "Quot.sound, propext",
    "QuantumRoutingCertified.exceptional_n3_poly_identity": "",
    "QuantumRoutingCertified.poly_invariance_preserves_dark": "",
    "QuantumRoutingCertified.halfSplit_planted_shortcut_fails": "",
    "QuantumRoutingCertified.passive_copy_and_overlap_obstruction": "Quot.sound, propext",
    "QuantumRoutingCertified.positive_dimer_and_connected_path_controls": "Quot.sound, propext",
    "QuantumRoutingCertified.stepH0_16_eq_matVecInt": "Quot.sound, propext",
    "QuantumRoutingCertified.balanced_splitter_n8_certified": "",
}
PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    "QuantumRoutingCertified.invisible_add_damping": "f41177813e8327803f4bf78f48e664dcbf2347343dd2f81b14b950f0eae7a23b",
    "QuantumRoutingCertified.jointInvisible_add_feedback": "5e234004cee6340ae82d58ab7e57f6350c14aa4dd6d395d4ff99cc57d8a5f1dd",
    "QuantumRoutingCertified.jointInvisible_add_port_damping": "cff92c7818633655b34f984de953cebadb21145d402b60f4463d6573ae2cd924",
    "QuantumRoutingCertified.invisibleUpTo_eq_invisible_of_monic": "b975126d50c62e7544c09971355a6816dc81639225a72d181bb5c15c145c484a",
    "QuantumRoutingCertified.column_iff": "ad933e32bb38d1d718333c53dd4c0d466185cdc8b052aa023bfa65b5e3176c92",
    "QuantumRoutingCertified.captureIsIdentity_iff": "b65259b631d25034d4c6c85e3587272693048719b2aaf76e7fc7439241974173",
    "QuantumRoutingCertified.captureIsIdentity_iff_finite_moments": "439805c9271a47b52d7b4101f8e9ee155c49bf1d0275f9349bb472e45f52821e",
    "QuantumRoutingCertified.routingSpace_disjoint": "1cb51f691722dbac1611e99f8132f07d9c56de9e92bd09a164de79d8325ce455",
    "QuantumRoutingCertified.routingSpace_orthogonal_of_output_balance": "27bd355fb54fad0f09c77f226b939a2f762fd7ab69a1b381f09409875495abbe",
    "QuantumRoutingCertified.routes_iff_diagonal_and_no_cross": "4920ffcad2b5ab7bccdeffa9318f696bddc83f565b714598678689f18528b8fa",
    "QuantumRoutingCertified.route_from_balance": "8cf7cc15c265becd43b696d2971b6f3343c37fcd6bb3bdd00c6a7538b8c43d46",
    "QuantumRoutingCertified.bridge_multiport_dark_of_gen_orth": "694ab64434775e30d321c96918ebf1d0daddb3b45e6c9cdff299b8bece685d42",
    "QuantumRoutingCertified.bridge_multiport_re_inner_gen": "68cb000e93c281b0e2c8955d1cf30d2f03af5c405d5025e93d717dd622be4bb4",
    "QuantumRoutingCertified.bridge_multiport_dissipative_nonpos": "93ec34b2936f908ca7d92082c3e22974b4686ff1d7320e3fb1abe2dd070a9d7a",
    "QuantumRoutingCertified.bridge_discrete_telescoping_balance": "c07b1357186288f8588a13a36b98c14fe479de96af665c2ee0f3bb71c8a19fdb",
    "QuantumRoutingCertified.gaussInt_modP_add": "e27a30f731f3e6adc50c0cd522360c498d1681cb0d2db76535171a1a466a4dea",
    "QuantumRoutingCertified.gaussInt_modP_mul": "c21fb69946feae1b79ecbb3212258254b05c826b68ba862d8d963e37e604c5fc",
    "QuantumRoutingCertified.gaussInt_nonzero_of_modP_nonzero": "3df7932c34971b506b582c359345f7e9e69fe066693fa0e9c93df5c422310cef",
    "QuantumRoutingCertified.census_primes_i_square_valid": "74ad3f216b1a857e7a595b8d8a9c86463ee2fb7432c650238e05edaf648d46fa",
    "QuantumRoutingCertified.rational_invariant_basis_sound": "b8e13a4e8eefc6814cd709f1958010065e27d7a218d0bd36c8b9fe6cb376f63b",
    "QuantumRoutingCertified.exceptional_n3_poly_identity": "40026b8e01da522b6cd7f0a8c6bd09be23cc3766e67e6e1201faeb63f3beec68",
    "QuantumRoutingCertified.poly_invariance_preserves_dark": "7edf79f290588298e0e514c3c2a3ca5549b097edacb3813d5c952b319e0f8279",
    "QuantumRoutingCertified.halfSplit_planted_shortcut_fails": "8a4d6313a38705233204dba41944229c7d7c9ee8f0b354a95c31e372d8565b31",
    "QuantumRoutingCertified.passive_copy_and_overlap_obstruction": "4cc02718a1f535939d418d9063b77ef563ba7d39de6ab71112cea664e58377cd",
    "QuantumRoutingCertified.positive_dimer_and_connected_path_controls": "86886afc44c447c4fbdbc98c3cdd8216b3fadd76e845cf6fa68c1a07ff6ded8b",
    "QuantumRoutingCertified.stepH0_16_eq_matVecInt": "c78b9af8788132946ee07031ad13e944839f3b060cbcd79e2c946592846e9875",
    "QuantumRoutingCertified.balanced_splitter_n8_certified": "16546994b749c240b5609d15b54583d34383dac0be6b4884ba07fefc5425d30e",
}
PINNED_LEAN_HELPER_DEF_SHA256: dict[str, str] = {
    "QuantumRoutingCertified.CaptureIsIdentity": "e01c1eab9b21ed6bdbf4a4416a86a1b83ee22efe525cf2433fc1b7cbed41ad3e",
    "QuantumRoutingCertified.CaptureModel": "1a701e26452c8ceaa086d6a9b83a314d1db5cf24b41d35cd4c32f14d942a78c9",
    "QuantumRoutingCertified.CaptureModel.bright": "b14f1b01be0313847121b20a6306973cda47ea218f16ae8c4f052b99825b7e53",
    "QuantumRoutingCertified.CaptureModel.mk": "9225d8bac02be2c0f7eed6f5d977d324e0188c1df80a484d4b3d1b35aa9e0ae7",
    "QuantumRoutingCertified.CaptureModel.normSq": "eac0ad4762c9c4b326f98f703e6b5d3375359ad13c34388019afdd370783fc0e",
    "QuantumRoutingCertified.CaptureModel.q": "b58b706d95a45675260db6e7ca2086ef3b19c54a617cd38537716817615895a4",
    "QuantumRoutingCertified.CommRingCore": "51cd58866d02dce821dbfd0312cea5bbba7a10e714470af7b9cd3277ad3b6424",
    "QuantumRoutingCertified.CommRingCore.add": "c7222bd3369d5bbcdf39c79e5b57a785d83cb00ed64b8ce953b575fa9cd3d68b",
    "QuantumRoutingCertified.CommRingCore.add_assoc": "e17d232b5f72d02d8d044a8e9dbbc28cadc95656cf6008986dab5c4cfeeebc99",
    "QuantumRoutingCertified.CommRingCore.add_comm": "423152816c6f6d6cda84d90789fd9db558412e12db3d0fe4203ceeb2ca03e7ac",
    "QuantumRoutingCertified.CommRingCore.add_neg_cancel": "951f267516dc446b0b00482053be84a60867c5b32ac8c9e3ee1d5fad2f07916e",
    "QuantumRoutingCertified.CommRingCore.add_zero": "9c8b02cff9a21d9cd801fb617fa581624f2b65110a3af61e26255eb9bd07e1e1",
    "QuantumRoutingCertified.CommRingCore.left_distrib": "b082288bfa946ff0b1a8bf8f764ee1c1a6f63ce25beb827e02bd977544389ffa",
    "QuantumRoutingCertified.CommRingCore.mk": "b9796322bb959928cd142fa317ab962077b967a6b53ce687f47fef8dcdb60618",
    "QuantumRoutingCertified.CommRingCore.mul": "604182b17cd3e2ac04599332520f702482df552c51f8a799c295a0f2e0c78043",
    "QuantumRoutingCertified.CommRingCore.mul_assoc": "725ec13f0f6802e8d3f8a85a4cd3ffbaf2212aa0cf5ddebf3ef1fdbb8e5e1d3e",
    "QuantumRoutingCertified.CommRingCore.mul_comm": "37c67dfcf8e402848aa366f2eb228131acccf5d37043604450a8a79204c616c2",
    "QuantumRoutingCertified.CommRingCore.mul_neg": "758e62db8576171941a935ac582252f49452cac4fba51260660c286a2739c7a5",
    "QuantumRoutingCertified.CommRingCore.mul_zero": "7566cd1922bfabe04b4ec7f50caf07aa157e8d0186ba5248e18d1a4ed44cebc9",
    "QuantumRoutingCertified.CommRingCore.neg": "155a2ff0e6830f02f2de4ea0c9ef71646d1a4f8e696878339eee34a3bd27796d",
    "QuantumRoutingCertified.CommRingCore.neg_add": "9cf7da5e1ac9ea75e0b0ccd97229b8bcbea1a928a3985f2ac864689c190788d6",
    "QuantumRoutingCertified.CommRingCore.neg_add_cancel": "4f7e3c9358a20da299017169ceae730f223b8c5279052e67cf04651119c66351",
    "QuantumRoutingCertified.CommRingCore.neg_eq_of_add_eq_zero": "8cbec93be3bb400db02728d2b5c83993ef9c44bcf9616a132ecfc1437b9b5f52",
    "QuantumRoutingCertified.CommRingCore.neg_mul": "713897dc5b4bc679deaed20910a410aedf2943ac3426ead5f466b9e11089aa4a",
    "QuantumRoutingCertified.CommRingCore.neg_zero": "ee9ae9868febce01ef045b46969614e5a7efdec5b37a93f571ba1e2ceb867425",
    "QuantumRoutingCertified.CommRingCore.one": "8a4d57281c0fd39d73ecd7f7666bf8148491abddf9b8edb33a57b70c335c1408",
    "QuantumRoutingCertified.CommRingCore.one_mul": "ad2461fc5ec79e8cf5e2f9f9a00d587a8321346596cbbac1c00f0c3dd36595a6",
    "QuantumRoutingCertified.CommRingCore.right_distrib": "3858c2728c9cf059a7a5f65a1d8f8f4237116c764852cf8728416ee44d81f254",
    "QuantumRoutingCertified.CommRingCore.sub": "1a9cddcf21aefea767e763ded609a9482c0d5a8fa9ca4b6151c5ef529e92fe0e",
    "QuantumRoutingCertified.CommRingCore.zero": "9dde99d96e3a31abd02d444513a6545517643df1046dc456333dbfc49f75872e",
    "QuantumRoutingCertified.CommRingCore.zero_add": "6e41c881eb7c07a9e3aefede294a2f0b95b13759648cff2f9989f1ff8dfbd7ea",
    "QuantumRoutingCertified.CommRingCore.zero_mul": "95a7e38a79ba9d867e6253594b821b3aab9d5442b09be7fb4faea4114ffd87a6",
    "QuantumRoutingCertified.ComplexInnerCore": "85b6df1624bd08ab34056f9f5386c205a77d01c45d5241023ebb2ee11059b5a0",
    "QuantumRoutingCertified.ComplexInnerCore.inner": "2624ef43070dcf74555d8326f6d59bba31672ccdece1bc42f969970ec07570e7",
    "QuantumRoutingCertified.ComplexInnerCore.mk": "d283779d589ce639d8494abb51f3e461a78034f0213cadf84d1dfa9474a2df9c",
    "QuantumRoutingCertified.ComplexPair": "288ca010eea3e6130c9abe8ac56829a89df2558065d38351c6e095a877ea260d",
    "QuantumRoutingCertified.ComplexPair.add": "a3ea2c8187b8409fe7ad12892f4a7c223ba48b43c0f2138e338e43b387105e92",
    "QuantumRoutingCertified.ComplexPair.casesOn": "ed299006616b075be8c5907ff9b3da93fe97fa8cd117504c265b3b1b2d49cf8e",
    "QuantumRoutingCertified.ComplexPair.conj": "02baa1cb8e995c568ce1412a71f02a8e8d2315dec9d0c6e8d1b0b32bab2d0522",
    "QuantumRoutingCertified.ComplexPair.im": "4da477834aa43953378673c154ec7efb38b309be1a4b0a6e87ae5dae7b790a69",
    "QuantumRoutingCertified.ComplexPair.mk": "2a168d8e85ee61f716f9e680238c8d9903c698f4a77dc8ace9d056c975ff5457",
    "QuantumRoutingCertified.ComplexPair.mul": "8f457601a91272b4d4a406f7615efc4832333dbdfb71ddd06f0bb248e96a0745",
    "QuantumRoutingCertified.ComplexPair.neg": "b16babb86c7a5de72653e637f95f9ad22fa249d6893d8a9655d5d6b00f3cf892",
    "QuantumRoutingCertified.ComplexPair.negImagI": "6454dab25479ba5c68f15848e34d43cf1a96f5713fb0af86f095bd77d02e85f3",
    "QuantumRoutingCertified.ComplexPair.normSq": "26eb9e96aafbf616eefc84697d62dcfad991294133f0730f3fb4424819880333",
    "QuantumRoutingCertified.ComplexPair.ofReal": "7c0bbed9810e3134028667264c5af1e305423bb754103426d3d8b021ff486bf9",
    "QuantumRoutingCertified.ComplexPair.one": "48f62ebfc5c4bd1e51b2a97aa8f75f109b4b75f8115fc5707343f6073de06493",
    "QuantumRoutingCertified.ComplexPair.powC": "edcfc88bf4807fedb0b457579a18d8a5e87879bf72478339748afb76be7aa2f1",
    "QuantumRoutingCertified.ComplexPair.powC._f": "85613c31ec2a2d3d24ee983663686720fbc23d0acd44e9c560c0ea6921dcadb3",
    "QuantumRoutingCertified.ComplexPair.powC.match_1": "027cdaa80309951fc2570eb26cbfa000e0e3141028cbcd877ab84fbc40bbef1b",
    "QuantumRoutingCertified.ComplexPair.re": "3f672960264797b99f012786c87dee603376d4c7a86333d06e65f14289c62dd1",
    "QuantumRoutingCertified.ComplexPair.rec": "073ec9f2169790167cf1e55d2a202b709e77935dca1093da49a97c4e5fe0bc4e",
    "QuantumRoutingCertified.ComplexPair.ringCore": "131942a58f5dc5ccdee4697e6179f06ab0c8d2208cf226c8e063b606323a8725",
    "QuantumRoutingCertified.ComplexPair.ringCore._proof_1": "9573b0fd1cf1ce9cbabaea5069a222cb0d2d7cc302176d4643220244de3cbee4",
    "QuantumRoutingCertified.ComplexPair.ringCore._proof_2": "d4e8420dc395443f6ba145e4c3887f3e1e53957aeb206494a19d46452927153e",
    "QuantumRoutingCertified.ComplexPair.ringCore._proof_3": "ab1240637b7fafb1cb80ee74f0d6ca04340067b1d6d61a5d852951f6da809778",
    "QuantumRoutingCertified.ComplexPair.ringCore._proof_4": "4800e7321956d5b2f3d3d6d403c6a1727d60f9d26eff6aec329b09132d3a525e",
    "QuantumRoutingCertified.ComplexPair.ringCore._proof_5": "a934f5e82247f1ec7d48209873e507e4b2d3a8366d0f33f79b03a3d1cced7b19",
    "QuantumRoutingCertified.ComplexPair.ringCore._proof_6": "9851bc092e6a1e90978d482169618e03ced7862bc348988a775600c2af78b062",
    "QuantumRoutingCertified.ComplexPair.ringCore._proof_7": "f8bfcf1c6465c61bfd34fa75e42b281d2a3dee1084652d219e7a845c4f791bd8",
    "QuantumRoutingCertified.ComplexPair.ringCore._proof_8": "53f4b0a5d8c6daf859820acb33d4e9350d853489371d1de00d5788d67e604973",
    "QuantumRoutingCertified.ComplexPair.ringCore._proof_9": "42bfa3972c6883bfca0d2ec3497a8b470fca876b29d457251f740d6163e35f44",
    "QuantumRoutingCertified.ComplexPair.zero": "573f9aeb613051ef0f08d00aecba55f2b59c288d2ce371ae129d7d9a011965c1",
    "QuantumRoutingCertified.GaussInt": "9fcdd111c887dad0f7c0dcefe2edfdbac6f7651a71795aaada63f4d6902c58d1",
    "QuantumRoutingCertified.H0_n3_untwisted": "c1e67e3a6102192e9abb4664efa5d2457dfceee66ee5097de2013f458775e3fd",
    "QuantumRoutingCertified.H0_n8_twisted": "fa76cd38763f141a847bbbe5405897e5ee4bcad978d36ebba2598fa7ad21c75a",
    "QuantumRoutingCertified.HC_n3_cut123": "61b1b632fb228a3fe727d3c1c10e5684cb818664535a321071b68a48f6193064",
    "QuantumRoutingCertified.HC_n8_twisted_key2": "ed82041bfa295d8abb31ad87856027f0d04da56ca09d9529992e0ddd307969d8",
    "QuantumRoutingCertified.H_two_dimer": "985cc782693a4e8124554ab1fd36e59fa1d460b899ea21d2bafa3bf625ab4b23",
    "QuantumRoutingCertified.InRoutingSpace": "dcf0691ff7a2711bde152a8b1a274e2da288df65eaaecd69ec1b15a570c5485c",
    "QuantumRoutingCertified.InWrongPortKernel": "bc9789bf6f7326b707e2cc48fca3e77dd3e16703d121388d71357f48bc6202be",
    "QuantumRoutingCertified.IsInvisible": "d4bc9523800056aea26bc2870a8f9e5949bf8eac129d280e48177b26c8c896da",
    "QuantumRoutingCertified.IsInvisibleUpTo": "885309c0ec61c750344c4e95ed3753b2f85b6e9c20f2ef9e3fe979cce2e26985",
    "QuantumRoutingCertified.IsJointInvisible": "f0a13b927ddd0b96a4fc37e63767bc49eda25ae550008d80f4d6a7b04718c59a",
    "QuantumRoutingCertified.LinEndCore": "4aeb769c03a62ac37f743b1df5ea076424df99e0538dffc3dfa5debed97ba704",
    "QuantumRoutingCertified.LinFuncCore": "8add324b523c1b642f647773af6520ea2af2b296133d02cf470e5bad731d39b6",
    "QuantumRoutingCertified.LinFuncCore.apply": "e3ed6ca1b127de2f95121b9d4c178bcdd513a34af3450c0bdedf15eda276e68f",
    "QuantumRoutingCertified.LinFuncCore.map_add": "444edde98fb893605080ec30011f35a66c161907da00f9808ef7f83672d0375c",
    "QuantumRoutingCertified.LinFuncCore.map_smul": "895e447289e0d03117fc4b7d71c849bf7eadf0fe100d632e8c27333b2f65f49d",
    "QuantumRoutingCertified.LinFuncCore.map_zero": "7e1d66469b798f6138d0dd79517d7c53ff031b7e2f5fc6475d03d5f82a46b66d",
    "QuantumRoutingCertified.LinFuncCore.mk": "ed2468ed54eedeffa7277fc781cd2be44e3610d99a4c4d4e0eb4a590483fda2d",
    "QuantumRoutingCertified.LinMapCore": "fb9e4f4d35d30f1e17207f881f4af08e523e86b4c68f3dd3288ccc85290649e0",
    "QuantumRoutingCertified.LinMapCore.apply": "1a545c1cc520ea489caca34805f75fc737269214d651e5993be56371004d467d",
    "QuantumRoutingCertified.LinMapCore.map_add": "95b6e6eb270b21dc5589afbc2666fcfa5e4679999cec87be528fb9296a1137d3",
    "QuantumRoutingCertified.LinMapCore.map_smul": "b5331b3f8b5f944c65fdf79363a4d283b28990695013a6d9447c04969fab4e71",
    "QuantumRoutingCertified.LinMapCore.map_zero": "4a545e4e5ab9f13c7b71dd62a1e464eec51f0ed14988bbc933780a826f451f7b",
    "QuantumRoutingCertified.LinMapCore.mk": "89520d7a93981c52c418452f7365c85e5bff988f971a9689ac09a77245e04730",
    "QuantumRoutingCertified.LinearSpaceCore": "09f9083e9e3a56cafa9ab098185c1abbbbe4d9ccb0cf9bd2fef4126c9db25e3f",
    "QuantumRoutingCertified.LinearSpaceCore.add": "47407d091d51e36f9de91c61c9c2bf8cbd41461dbd3205f24128161780bf7698",
    "QuantumRoutingCertified.LinearSpaceCore.add_assoc": "83348829302d2285e8cb7a13d90194ee9eccc4cc5af831dd2039e7d450c9901d",
    "QuantumRoutingCertified.LinearSpaceCore.add_comm": "ca83d63c101a8069e3102e0b166f8d85bcb4c44b06ea0fc9d93a5505995eeecc",
    "QuantumRoutingCertified.LinearSpaceCore.add_neg_cancel": "3e8d67c2d3b62dca5dda56d6234480b571c21ef8ddf41c30d7057ae81e793a6e",
    "QuantumRoutingCertified.LinearSpaceCore.add_smul": "f92be4b9bd3e8cdd85263e33452e1ff384a4c231d2c9a105824f28f784e79886",
    "QuantumRoutingCertified.LinearSpaceCore.add_zero": "9e19a4fe7f563f636ac33b5e066a403e5f160726ed29c575a13a4c4a8099ad5b",
    "QuantumRoutingCertified.LinearSpaceCore.mk": "703cb06e42a59f4f321b805b1772ea758ec44275f5ce3266373f2d661acdf4df",
    "QuantumRoutingCertified.LinearSpaceCore.mul_smul": "54236bc46f49eaf04c9e65bcc16dc73bd9772669fee9307c32e8fc78f2c0d1cc",
    "QuantumRoutingCertified.LinearSpaceCore.neg": "7ca8721d4b518fae795c8db9f0600e5c1cf95bb71c1d9cab320bbe0da5ef8eb4",
    "QuantumRoutingCertified.LinearSpaceCore.neg_add_cancel": "a7098233228420aeba10558310a9cad1fac7cc123bd2bde44292c72368e6645a",
    "QuantumRoutingCertified.LinearSpaceCore.neg_eq_of_add_eq_zero": "4cf939103d3486178a57cfc49063bebc695a94b1f6805225618f683cf70e91b9",
    "QuantumRoutingCertified.LinearSpaceCore.neg_zero": "596f47baf838fbe6ff64f5d879e9305a272713e966c82b86ddeecc01d748a95f",
    "QuantumRoutingCertified.LinearSpaceCore.smul": "7327b917672c3f9b0282c987dae0c083ca6d79c717bbd08c62e358379080daac",
    "QuantumRoutingCertified.LinearSpaceCore.smul_add": "cd1f340ad920a0ce3b908be20f141b80b97180855339534d9846bf3c187dece7",
    "QuantumRoutingCertified.LinearSpaceCore.smul_neg": "cda3ae8ce233d353a4e9b3e2ded5ccd299bdf201f1952d8de25c95869902e492",
    "QuantumRoutingCertified.LinearSpaceCore.smul_zero": "81383680b4b004929d85733524d3f8b9e77f536dc9588cabcd830700464b8335",
    "QuantumRoutingCertified.LinearSpaceCore.sub": "c2f4bb547b4b0b510f2d0fdab94ea20ff4146068bebbd987f69af69f29a5a7c5",
    "QuantumRoutingCertified.LinearSpaceCore.sub_zero": "a44a1c813f060c169ae3a28a1fccf083cf286b31713937f4a7ce693e19b1d993",
    "QuantumRoutingCertified.LinearSpaceCore.zero": "1b847cfc3d0380ae438c4e60a1f5d9d3c716cbc87f32df489f3e8d4f5c39bebd",
    "QuantumRoutingCertified.LinearSpaceCore.zero_add": "e83f446afe80b7e9d98bed4c4b0a77733b461ff4d9c8014855b8f80bede8f473",
    "QuantumRoutingCertified.LinearSpaceCore.zero_smul": "1c387cddf044de07e7738dcae041e89b64e11079a283ab769bd7ed10e421ce4f",
    "QuantumRoutingCertified.MatInt": "d69b702b384dfe2b1e8e7ef4399a9a2fbc56574de2d63bc4c29dc82bbc4ac65c",
    "QuantumRoutingCertified.MatrixRoutes": "c0c85a8a24efc344dfc54677593f2e3d6c4da358ce04d90e1e3844ff3620709d",
    "QuantumRoutingCertified.OrderedCommRingCore": "f3723a675dfbcb445da9c29d14c8206e789118fba54a83c1cba96582102414dc",
    "QuantumRoutingCertified.OrderedCommRingCore.le": "332d9d787e254807c59c797c5621fd409c9a9896590e7a94f724ef99e9c1322d",
    "QuantumRoutingCertified.OrderedCommRingCore.mk": "56a5102a12136ce960d1692cb2b2fc7ed6bc0eb8c1062eee287eb4fb2862c0b5",
    "QuantumRoutingCertified.OrderedCommRingCore.toCommRingCore": "95b833e384d143e0b55edab8e77a748c3bb398571dab375d7bd708b160a06bd1",
    "QuantumRoutingCertified.SatisfiesMonicPoly": "2aaa070d65cb9eade28761be9700a7cffffc2b7b3f9490e3c21cda5cd356e71a",
    "QuantumRoutingCertified.Vec16": "864bdf49f15d29164e061815e53260c0df0b10035e284debac4edb2aa9a2c592",
    "QuantumRoutingCertified.Vec16.mk": "366377c6353bd8e3de0e79c72368838dc16a79b3effd39eeca49886669b41596",
    "QuantumRoutingCertified.Vec16.v0": "f8ffb8e14457fa7addf1411c10dddb9b362abf95638524561972927ad6b9c783",
    "QuantumRoutingCertified.Vec16.v1": "b291daf63e99771d751763e8d44ebeb25825e391b87736b432b382f384b3b9de",
    "QuantumRoutingCertified.Vec16.v10": "fc1c94115af46a62d03bacfee9db07fdf8b1a16654e4b186de7506375f26e68a",
    "QuantumRoutingCertified.Vec16.v11": "098cc7371963c08f74b107825d2d387359f41f4531b0a8497d274cece9b020ed",
    "QuantumRoutingCertified.Vec16.v12": "fd6f676d431e142fec3e2d0486b077591677112b7f97a9bb436b1fb0863549bc",
    "QuantumRoutingCertified.Vec16.v13": "521f405c5b8578d4ddbc6a9c8a1ad85252837a7b91ec105623739b787ab755c6",
    "QuantumRoutingCertified.Vec16.v14": "95eb160ec47d5f7d1b8bae1a3a17d92e83e6d8514043cab1a74ae857eb009829",
    "QuantumRoutingCertified.Vec16.v15": "8e515587c9de352c731d4facc85d78e3a18bd0c456eb8b79e0aa4f4eee87996c",
    "QuantumRoutingCertified.Vec16.v2": "0bfae79434baae2367599757e86525f94eb4c2e0764dec7dc7047819322a9228",
    "QuantumRoutingCertified.Vec16.v3": "4f4ffe94cc1df878d229eb1f95798d815342a80a2f982ee1082e7813dd1d5298",
    "QuantumRoutingCertified.Vec16.v4": "0853a8bf38f95312708baaed797e38698c6611ba1a695a4b2edbd990366dfd30",
    "QuantumRoutingCertified.Vec16.v5": "ab90f2bfed4b5ccd58a2d94fd23e216b07b188c97a7fe14fec8eb9feb002a0a0",
    "QuantumRoutingCertified.Vec16.v6": "7575cf4dd3a75756f5f0ae3d9311a699b41845e68e54addb32142e216f6b659e",
    "QuantumRoutingCertified.Vec16.v7": "66c9b93bdd4fa0b67a98c633f59775ca59222f49c403029ac9905e0ecd9c1491",
    "QuantumRoutingCertified.Vec16.v8": "6eafc3f3011663acf3ada0c5e4392cfb58e91e75c833a70661738c7c0bfc0792",
    "QuantumRoutingCertified.Vec16.v9": "5c5460950edc69c63073fa07f5635bfcb5c8c679f3a4e8616814589206e00bfd",
    "QuantumRoutingCertified.det3Gauss": "beb93e4746734b992f0daaa9f7c6d5705480ef841d0113467e9d0b4a8186fba8",
    "QuantumRoutingCertified.endAdd": "bb408ddaa54b0783a9f8bbb54200b72f519d2a850a3c01bc125382582576902a",
    "QuantumRoutingCertified.endAdd._proof_1": "86731f65097799f2e231bdac84f46da12c77d8e1bc34feb16bdfe084be50f053",
    "QuantumRoutingCertified.endAdd._proof_2": "eae4fc63fb9dd6504e70f3571a5694d2f040fab0b3047958c4861c340e8cbe8b",
    "QuantumRoutingCertified.endAdd._proof_3": "206f42fb970b998c0394fa0e3f9c866d7e04a672377d71988adda598b6a543f2",
    "QuantumRoutingCertified.endSub": "1d0546b81570b30e9fca244a16480333b8abd9976b5b2bf725299a7c45e4a50c",
    "QuantumRoutingCertified.endSub._proof_1": "7801ff2c271a3e58e0a49473205e56a8775e3d6809d40263030d207e464a63e2",
    "QuantumRoutingCertified.endSub._proof_2": "05ec037ecd914ac7b63a10c1e2ebd6054d501c7ee64098348e67e00928beccd1",
    "QuantumRoutingCertified.endSub._proof_3": "0344f37451adc6381869edf89cb331ea87cf2a7a66f3ab8264ef5c1fd383a1ed",
    "QuantumRoutingCertified.evalModP": "21423f4b6adf80742ac71ed51f341ceec9e4a0781be06e90aeb39a62e40e5bb4",
    "QuantumRoutingCertified.finSumInt": "1c872d10cc55c90ec785c4dffde5b091ed42152eee6bf52622ce216ce5e176f5",
    "QuantumRoutingCertified.finSumInt._f": "4c86259c4490fbd0e82512fc3208e2697c4551cc06fe59702a23d2fbd29f4a5c",
    "QuantumRoutingCertified.finSumInt.match_1": "3d3ed78b2c373e17211c9abaca078309bc79cebe0d574638fb4d2a84793cc3b4",
    "QuantumRoutingCertified.finSumR": "3aa59352d04f726062b4f4b233638817de4de1dd0d2c419dead2d7e013f62819",
    "QuantumRoutingCertified.finSumR._f": "59f336af65742ee5f9e2106cb60489817531f86a1bdba2907070eb7d843488ee",
    "QuantumRoutingCertified.finSumR._proof_1": "9de9f8d93b30ab075eda26a916b5338a263eea7718daeda5a3a12779559c5af9",
    "QuantumRoutingCertified.finSumR.match_1": "96c60fc0a17c8b46f3a793433e7d7c0d087952334ad3c78de4d00a7e77d87c87",
    "QuantumRoutingCertified.finSumV": "54bba28ea13b577b4895711f770d422ba34d1f8e49b7cde6e54d93bcdf25ccf1",
    "QuantumRoutingCertified.finSumV._f": "e6544059334d9e674c60b7766907c7ece24bf760f46686152835ba9a60a0c21a",
    "QuantumRoutingCertified.finSumV_zero": "d116958fa72413eaa35e42b21079c0179163ebe088fc8f4900b3c0b04ef34e74",
    "QuantumRoutingCertified.finSumV_zero._f": "b6bd12231f1d2199967cc2899e1dcfba3a4d5afeca021e0a7dd2d2094a374d7d",
    "QuantumRoutingCertified.finSumV_zero.match_1_1": "191c81937d5b76129278f2c55b563a290c961a23f90b551f5d48fc0745c789f2",
    "QuantumRoutingCertified.gAdd": "f1ac1a72f73e5313d393f0263ca19e4eb49e012cb1479d77ef7f728f7b28c86d",
    "QuantumRoutingCertified.gMul": "f9f2aeca7de4a3ac7c3ea14f680f43e5b7677f4eadeb1f51a7002223cc375608",
    "QuantumRoutingCertified.gOne": "0c249f7e04b6f308e76cf5e9870ad4d44c7b8051b57ae585fbfd2d0a3a27eb0e",
    "QuantumRoutingCertified.gSub": "1b8e6dd3dc7f92d56beb50346041bbb89935a6035b55336b6b55d8708b1233f8",
    "QuantumRoutingCertified.gZero": "8bb6737426abbbb2950611a57e4db1e7cd60a35f38d054c781cce455652ce195",
    "QuantumRoutingCertified.halfSplitScaledQ": "ac6c3b731d80a864b6f89300ab1badbc10bc335f6a8266353743328774e8179d",
    "QuantumRoutingCertified.intOrderedRingCore": "103e0f769af9f90c0f19f3e3cbc7871a57ea5e43a53f64fa20733b4b55cbee90",
    "QuantumRoutingCertified.intOrderedRingCore._proof_1": "ceb6e6801a6c538c2c35b25f4ef1c9cf36da892e4a48d3b558618abb0deb77cd",
    "QuantumRoutingCertified.intOrderedRingCore._proof_2": "0e557560dc21cfd1674af0bab69ee72050bf45db8e5ba7f3a146b08244ec0af4",
    "QuantumRoutingCertified.intOrderedRingCore._proof_3": "04b106b6aa6ccbabb740b5dc937557ba3025fe8bdefc0878544a47e95d6f622b",
    "QuantumRoutingCertified.intOrderedRingCore._proof_4": "5af46e78a38330f5141b8aca996f5112e35a3ffbffa890280e429b6ca724d3f3",
    "QuantumRoutingCertified.intOrderedRingCore._proof_5": "c3e42791c61911e5790ad29b950a3d1834a6f45522b9d8726341fb711e650a96",
    "QuantumRoutingCertified.intRingCore": "e891527a887e525bc6315c2950d5effb71c805a4f75b3e4b9d0d396306ef581e",
    "QuantumRoutingCertified.int_sq_nonneg": "3ff114fbae480d6fb0716dc9515b414dca763c0ffac9ce5f773473cbd46a6c2e",
    "QuantumRoutingCertified.int_sq_nonneg._proof_1_1": "5f7a8979f5576b89af1ad5df2ffab15395cd1821b0ba0cb04b8c9cac7f828b11",
    "QuantumRoutingCertified.iterEnd": "fd75743f4a6e459a452f21e8d205786b80dc48dfe23070e989ba7c865008e278",
    "QuantumRoutingCertified.iterEnd._f": "d4f2c01b712f2dc27e901a538609c192d146132efdc63e99b9dd5fe8f42748cc",
    "QuantumRoutingCertified.iterEnd.match_1": "9953ac5177f00043444f2a0da5e77008824a3d77bb30f98519c89b1d4936d7e4",
    "QuantumRoutingCertified.matEyeInt": "d8da1d1c531e4b01353ee6885b1fd1ad3f4cf58af53be6564ecf649d10a5ed2c",
    "QuantumRoutingCertified.matMulInt": "ac42c956b7a13b08f84dc5a66535ded3088f562c7d1f4059881b7bd87c3b4625",
    "QuantumRoutingCertified.matPowVecInt": "bef919ae5ae55164a57171147b5f7d29560b9482d01f4f0b3cd712a8ce7f2716",
    "QuantumRoutingCertified.matPowVecInt._f": "10882e31de5ad0215596058d8fafdd538ab109a84c08280dc79fefd53a151896",
    "QuantumRoutingCertified.matPowVecInt.match_1": "49684e4bd8535bb60deccd54a36837c68071877869417f5050959ab2aafb4c7f",
    "QuantumRoutingCertified.matVecInt": "dc58822a69bcd30185cb6f81c02b570ce6ed0284a731c9596bc842d8661d2c13",
    "QuantumRoutingCertified.multiPortDampingEnd": "851172d75ca9646752ef5632da4b23df3f20217d6cbf3eef141712da070c9e0f",
    "QuantumRoutingCertified.multiPortDampingEnd._proof_1": "77a5c277eb38a5e79b9f83c4a65988a091503dbc5916c2cb180c70430419c1fe",
    "QuantumRoutingCertified.multiPortDampingEnd._proof_2": "785a9b27be9766100656c9839e3ffdcd7418260c4fbbd383aa4f2c4b4af01858",
    "QuantumRoutingCertified.multiPortDampingEnd._proof_3": "842673f1db7eacf52fec339136a851a9948dbae9b5bd87b1648b821d23a05a33",
    "QuantumRoutingCertified.powStepH0_16": "b34fd984066a716b917c374ce45b53b61dae974258fd9a549d1b1507e2d6ca6d",
    "QuantumRoutingCertified.powStepH0_16._f": "38c3ed9f9fb65bfc67b97fe7924fc49f1b6d248db3bc1c943655ffb57cbf1a87",
    "QuantumRoutingCertified.powStepH0_16.match_1": "bf05c9d11fd6675c621e602774ff559ac57f96e603ed619f21d7e027b55f79cf",
    "QuantumRoutingCertified.railSwap16": "3a37586258b550dbbcb5cdba3f5d8288df1df487dcfe69b56bf67275662f3e24",
    "QuantumRoutingCertified.railSwap16._proof_1": "c71c90071d769aeffd94f176b0f212c3576dbb2d4a5c7f499c6d30fad20cfabe",
    "QuantumRoutingCertified.rankOneEnd": "4f2eacc44c3cdd06994e7c7f1aed22d8a1fb3de380a50587a799cef270943c03",
    "QuantumRoutingCertified.rankOneEnd._proof_1": "09d412d2ccf28cfd8bd9c0a0469adeab81ffcd1ae620de92d4840b3fbb0291e6",
    "QuantumRoutingCertified.rankOneEnd._proof_2": "3768ed14ae7a51e358027fc96418b79ba9386f4b0971f65d35a6f4e6423a7c5d",
    "QuantumRoutingCertified.rankOneEnd._proof_3": "69f83fb3c787c5a5493e3c859ca439366435e089d5eff74298a7caba34349c9c",
    "QuantumRoutingCertified.scaledMultiPortGen": "35c6e0011ad79e7832b3b0925709b9c25e5a6fb929613243af85cbdbecfc9db4",
    "QuantumRoutingCertified.scaledMultiPortGen._proof_1": "41d42d4079162ee98138f05a66a7ce2f2469186258659a41f4d93f59171de6ec",
    "QuantumRoutingCertified.scaledMultiPortGen._proof_2": "85a711c3f5f7e4ce37e9a0d8d6d17172377754858f944043dda933b3b88f482a",
    "QuantumRoutingCertified.scaledMultiPortGen._proof_3": "5c3834c1c6640a4052fe078761072fa9664484b1ac19e0daefd2a4da6d69f385",
    "QuantumRoutingCertified.splitterX0": "fbd22d94286b3201f4959af589e2968983a2d5b76638d9a2f2c7d97f0df74094",
    "QuantumRoutingCertified.splitterX0Vec": "61d21c2a9281cfa05b39d2f1b434f7d9328bcbab242df7bef187a4d03f2d48b1",
    "QuantumRoutingCertified.splitterX1": "5fe0a1c37bb90447e907a0d00bdab208c1eb9421cb3102e05b3b3c1f64584ee6",
    "QuantumRoutingCertified.splitterX1Vec": "700c9643abe169f9f1f35f0a38399bb0e7659f0ce73877248315f11bfa403b3e",
    "QuantumRoutingCertified.stepAccum": "88d74a712bf9d06860027f9cd4585f040fac26cc5bba717573a9a43bdb62342a",
    "QuantumRoutingCertified.stepAccum._f": "973782b0de483c01e379dfbe26554c99f15b0317c4e6e99ccd175defa5c4442a",
    "QuantumRoutingCertified.stepH0_16": "f0b6366cf0d5dbfeb5b85a68b2db6f246455e911c7721a3a71bb8e401e1b15b6",
    "QuantumRoutingCertified.vecAt16": "5eeede38750efcd33ab9e992a911a11aa77e750d62e926e74ab59ac4fb5b71a5",
    "QuantumRoutingCertified.vecAt16.match_1": "9ea183846e1e19d71e97dc494fb615bb44861afd6be35a58fd143c25b3067c7c",
}

PLANTED_LEAN_CONTROLS = [
    ("QuantumRoutingCertified_planted_fail.lean", "halfSplitScaledQ"),
    ("PolyClosure_planted_fail.lean", "HC_n3_cut123"),
    ("RankOverclaim_planted_fail.lean", "H_two_dimer"),
    ("SplitterAndPrime_planted_fail.lean", "350505"),
]

PLANT_EXPECTED_SUBSTR = {
    1: "Rational invariant kernel check failed",
    2: "Rank overclaim rejected",
    3: "Exceptional n=3 polynomial closure mismatch",
    4: "Census summary total mismatch",
    5: "Lean header axiom parity mismatch",
    6: "Manuscript parity mismatch",
    7: "Balanced n=8 splitter check failed",
}


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# =============================================================================
# STAGE 0: ZERO-ASSERT SELF-CHECK, EXACT DISK MANIFEST & SHA256SUMS.txt
# =============================================================================
def check_zero_asserts() -> None:
    self_path = Path(__file__).resolve()
    tree = ast.parse(self_path.read_text(encoding="utf-8"), filename=self_path.name)
    assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(len(assert_lines) == 0, f"Verifier contains Python AST assert statements at lines {assert_lines}")


def check_manifest_and_sha256() -> int:
    actual_files: set[str] = set()
    actual_dirs: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(BUNDLE):
        dp = Path(dirpath)
        for d in dirnames:
            actual_dirs.add((dp / d).relative_to(BUNDLE).as_posix())
        for fn in filenames:
            actual_files.add((dp / fn).relative_to(BUNDLE).as_posix())

    require(
        actual_dirs == EXPECTED_DIRS,
        f"Bundle directory manifest mismatch: extra={sorted(actual_dirs - EXPECTED_DIRS)}, "
        f"missing={sorted(EXPECTED_DIRS - actual_dirs)}",
    )
    require(
        actual_files == EXPECTED_FILES,
        f"Bundle file manifest mismatch: extra={sorted(actual_files - EXPECTED_FILES)}, "
        f"missing={sorted(EXPECTED_FILES - actual_files)}",
    )

    sums_path = BUNDLE / "SHA256SUMS.txt"
    require(sums_path.is_file(), "Missing SHA256SUMS.txt")
    listed: dict[str, str] = {}
    for line_no, raw in enumerate(sums_path.read_text(encoding="utf-8").splitlines(), 1):
        s = raw.strip()
        if not s:
            continue
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", s)
        require(m is not None, f"Malformed SHA256SUMS.txt line {line_no}: {s!r}")
        digest, rel = m.group(1), m.group(2)
        require(rel not in listed, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        listed[rel] = digest

    expected_sealed = EXPECTED_FILES - {"SHA256SUMS.txt"}
    require(
        set(listed.keys()) == expected_sealed,
        f"SHA256SUMS.txt coverage mismatch: extra={sorted(set(listed) - expected_sealed)}, "
        f"missing={sorted(expected_sealed - set(listed))}",
    )
    for rel, want in sorted(listed.items()):
        got = sha256_file(BUNDLE / rel)
        require(got == want, f"SHA-256 mismatch on {rel}: expected {want}, got {got}")
    return len(listed)


# =============================================================================
# EXACT GRAPH, MODULAR KRYLOV RANK (48-BIT PACKED) & RATIONAL KERNEL HELPERS
# =============================================================================
def is_prime(p: int) -> bool:
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    for d in range(3, math.isqrt(p) + 1, 2):
        if p % d == 0:
            return False
    return True


def ladder_adj(n: int, closure: str, key: tuple[int, ...] = ()) -> list[tuple[int, ...]]:
    num_sites = 2 * n
    adj: list[list[int]] = [[] for _ in range(num_sites)]
    if closure == "twisted":
        for i in range(num_sites):
            j = (i + 1) % num_sites
            adj[i].append(j)
            adj[j].append(i)
    elif closure == "untwisted":
        for base in (0, n):
            for i in range(n):
                j = base + (i + 1) % n
                adj[base + i].append(j)
                adj[j].append(base + i)
    else:
        raise VerificationError(f"Unknown closure: {closure}")
    key_set = set(key)
    for i in range(n):
        if (i + 1) not in key_set:
            adj[i].append(i + n)
            adj[i + n].append(i)
    return [tuple(nb) for nb in adj]


def adj_to_dense(adj: list[tuple[int, ...]]) -> list[list[int]]:
    n = len(adj)
    mat = [[0] * n for _ in range(n)]
    for i, nbs in enumerate(adj):
        for j in nbs:
            mat[i][j] = 1
    return mat


def mat_mul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    m, k, p = len(a), len(b), len(b[0])
    return [[sum(a[i][t] * b[t][j] for t in range(k)) for j in range(p)] for i in range(m)]


def mat_vec_int(a: list[list[int]], v: list[int]) -> list[int]:
    return [sum(row[j] * v[j] for j in range(len(v))) for row in a]


def ladder_automorphisms(n: int, closure: str) -> list[tuple[int, ...]]:
    num_sites = 2 * n
    if closure == "twisted":
        perms = {
            tuple((t + s * i) % num_sites for i in range(num_sites))
            for t in range(num_sites)
            for s in (1, -1)
        }
    elif closure == "untwisted":
        perms = {
            tuple((((i // n) + sw) % 2) * n + (t + s * (i % n)) % n for i in range(num_sites))
            for t in range(n)
            for s in (1, -1)
            for sw in (0, 1)
        }
    else:
        raise VerificationError(f"Unknown closure: {closure}")
    return sorted(perms)


def verify_automorphism_group(n: int, closure: str, perms: list[tuple[int, ...]]) -> None:
    require(len(perms) == 4 * n, f"Expected 4n={4*n} automorphisms for ({n}, {closure}), got {len(perms)}")
    adj0 = ladder_adj(n, closure, ())
    edge_sets = [frozenset(nbs) for nbs in adj0]
    num_sites = 2 * n
    for p in perms:
        for i in range(num_sites):
            pi = p[i]
            for nb in edge_sets[i]:
                require(p[nb] in edge_sets[pi], f"Permutation fails H_0 invariance on ({n}, {closure})")


def key_image(key: tuple[int, ...], perm: tuple[int, ...], n: int) -> tuple[int, ...]:
    return tuple(sorted(perm[k - 1] % n + 1 for k in key))


def make_adj3(adj: list[tuple[int, ...]]) -> list[tuple[int, int, int]]:
    n = len(adj)
    adj3: list[tuple[int, int, int]] = []
    for nbs in adj:
        ln = len(nbs)
        if ln == 3:
            adj3.append((nbs[0], nbs[1], nbs[2]))
        elif ln == 2:
            adj3.append((nbs[0], nbs[1], n))
        elif ln == 1:
            adj3.append((nbs[0], n, n))
        else:
            adj3.append((n, n, n))
    return adj3


def rank_krylov_packed(
    adj3: list[tuple[int, int, int]],
    a: int,
    b: int,
    p: int,
    im: int,
) -> int:
    """Exact modular Krylov observability rank of M = H_C + im |a><a| from wrong port b over F_p.

    Uses 48-bit additive integer lanes (strictly carry-free for N <= 32, p < 2^20 since 32 * p^2 < 2^45 < 2^48).
    """
    n = len(adj3)
    shifts = SHIFTS_CACHE[n]
    lane_mask = LANE_MASK
    v = [0] * (n + 1)  # sentinel zero at index n
    v[b] = 1
    basis: list[tuple[int, int]] = []

    for step in range(n):
        z = 0
        for i in range(n):
            vi = v[i]
            if vi:
                z |= vi << shifts[i]
        for sh_j, q_neg in basis:
            zj = ((z >> sh_j) & lane_mask) % p
            if zj:
                z += zj * q_neg
        piv = -1
        piv_val = 0
        nz: list[tuple[int, int]] = []
        for i in range(n):
            x = ((z >> shifts[i]) & lane_mask) % p
            if x:
                nz.append((shifts[i], x))
                if piv == -1:
                    piv = i
                    piv_val = x
        if piv == -1:
            break
        inv = pow(piv_val, -1, p)
        q_neg = 0
        for sh_i, vi in nz:
            q_neg |= (p - (vi * inv) % p) << sh_i
        basis.append((shifts[piv], q_neg))
        if step + 1 == n:
            break
        nv = [0] * (n + 1)
        for i in range(n):
            u0, u1, u2 = adj3[i]
            s = v[u0] + v[u1] + v[u2]
            if i == a:
                s += im * v[a]
            nv[i] = s % p
        v = nv
    return len(basis)


def parse_scaled_60(tok: str) -> int:
    if "/" in tok:
        num_s, den_s = tok.split("/", 1)
        num, den = int(num_s), int(den_s)
        require(den > 0 and 60 % den == 0, f"Rational invariant kernel check failed: unsupported denominator {den}")
        return num * (60 // den)
    return int(tok) * 60


def check_rational_kernel_exact(
    adj: list[tuple[int, ...]],
    a: int,
    b: int,
    rank: int,
    cert: object,
) -> None:
    n = len(adj)
    if rank == n:
        require(cert == [], f"Rational invariant kernel check failed: expected [] for full rank, got {type(cert)}")
        return
    require(isinstance(cert, dict), "Rational invariant kernel check failed: missing dict certificate")
    free = cert["free"]
    raw_basis = cert["basis"]
    d = n - rank
    require(
        isinstance(free, list) and len(free) == d and len(set(free)) == d,
        f"Rational invariant kernel check failed: invalid free coordinates {free}",
    )
    require(
        isinstance(raw_basis, list) and len(raw_basis) == n,
        f"Rational invariant kernel check failed: invalid basis row count {len(raw_basis)} != {n}",
    )
    b60: list[list[int]] = []
    for row in raw_basis:
        require(len(row) == d, "Rational invariant kernel check failed: row width mismatch")
        b60.append([parse_scaled_60(x) for x in row])

    for idx, fi in enumerate(free):
        require(0 <= fi < n, f"Rational invariant kernel check failed: free index out of range {fi}")
        row = b60[fi]
        for j in range(d):
            want = 60 if j == idx else 0
            require(
                row[j] == want,
                f"Rational invariant kernel check failed: identity block mismatch at free[{idx}]={fi}, col={j}",
            )
    for port in (a, b):
        for j in range(d):
            require(
                b60[port][j] == 0,
                f"Rational invariant kernel check failed: nonzero entry at port {port}, col {j}",
            )

    hb60 = [[sum(b60[nb][j] for nb in adj[i]) for j in range(d)] for i in range(n)]
    t60 = [hb60[fi] for fi in free]
    for i in range(n):
        bi = b60[i]
        hbi = hb60[i]
        for j in range(d):
            lhs = 60 * hbi[j]
            rhs = 0
            for k in range(d):
                rhs += bi[k] * t60[k][j]
            require(
                lhs == rhs,
                f"Rational invariant kernel check failed: 60*(H B)[{i},{j}]={lhs} != (B T)[{i},{j}]={rhs}",
            )


# =============================================================================
# STAGE 1A: EXACT DUAL PRIMES, n=3 POLYNOMIAL CLOSURE & BOUNDARY CONTROLS
# =============================================================================
def run_stage_1a_algebraic_and_controls(plant: int = 0) -> dict[str, int]:
    # 1. Dual primes
    for p, im in ((P1, IM1), (P2, IM2)):
        require(is_prime(p) and p % 4 == 1, f"Invalid census prime {p}")
        require((im * im + 1) % p == 0, f"Invalid root of -1: {im}^2 + 1 != 0 mod {p}")

    # 2. Exceptional n = 3 untwisted all-rung-cut polynomial closure
    h0 = adj_to_dense(ladder_adj(3, "untwisted", ()))
    hc = adj_to_dense(ladder_adj(3, "untwisted", (1, 2, 3)))
    h0_2 = mat_mul_int(h0, h0)
    h0_3 = mat_mul_int(h0, h0_2)
    c3 = -1 if plant == 3 else -2
    for i in range(6):
        for j in range(6):
            eye_ij = 1 if i == j else 0
            lhs = 5 * hc[i][j]
            rhs = -5 * eye_ij + 14 * h0[i][j] + 3 * h0_2[i][j] + c3 * h0_3[i][j]
            require(
                lhs == rhs,
                f"Exceptional n=3 polynomial closure mismatch at ({i},{j}): {lhs} != {rhs}",
            )

    # 3. Disconnected 2-dimer positive control (rank 2 < 4 mod both primes; zero common darkness)
    dimer_adj3 = make_adj3([(1,), (0,), (3,), (2,)])
    for p, im in ((P1, IM1), (P2, IM2)):
        rk = rank_krylov_packed(dimer_adj3, 0, 2, p, im)
        require(rk == 2, f"Disconnected 2-dimer control rank mismatch mod {p}: got {rk}, expected 2")

    # 4. Connected 3-site path negative control (full rank 3 mod both primes)
    path3_adj3 = make_adj3([(1,), (0, 2), (1,)])
    for p, im in ((P1, IM1), (P2, IM2)):
        rk = rank_krylov_packed(path3_adj3, 0, 2, p, im)
        require(rk == 3, f"Connected 3-path control rank mismatch mod {p}: got {rk}, expected 3")

    # 5. Balanced n = 8 twisted code splitter (sites 4 and 12, key rung 2)
    h0_8 = adj_to_dense(ladder_adj(8, "twisted", ()))
    hc_8 = adj_to_dense(ladder_adj(8, "twisted", (2,)))
    x0 = [1 if i in (1, 9) else (-1 if i in (7, 15) else 0) for i in range(16)]
    x1 = [1 if i in (2, 10) else (-1 if i in (6, 14) else 0) for i in range(16)]
    if plant == 7:
        x0[4] = 1
    require(sum(a * a for a in x0) == 4, "Balanced n=8 splitter check failed: ||x0||^2 != 4")
    require(sum(a * a for a in x1) == 4, "Balanced n=8 splitter check failed: ||x1||^2 != 4")
    require(sum(a * b for a, b in zip(x0, x1)) == 0, "Balanced n=8 splitter check failed: <x0, x1> != 0")
    v0, v1 = x0[:], x1[:]
    for k in range(16):
        require(
            v0[4] == 0 and v0[12] == 0 and v1[4] == 0 and v1[12] == 0,
            f"Balanced n=8 splitter check failed: nonzero parked moment at k={k}",
        )
        v0 = mat_vec_int(h0_8, v0)
        v1 = mat_vec_int(h0_8, v1)
    for i in range(16):
        si = (i + 8) % 16
        require(x0[si] == x0[i] and x1[si] == x1[i], "Balanced n=8 splitter check failed: rail swap did not fix x0/x1")
        for j in range(16):
            sj = (j + 8) % 16
            require(hc_8[si][sj] == hc_8[i][j], "Balanced n=8 splitter check failed: rail swap did not commute with H_C")
    require((4 + 8) % 16 == 12 and (12 + 8) % 16 == 4, "Balanced n=8 splitter check failed: port swap mismatch")

    return {"primes_checked": 2, "controls_checked": 4}


# =============================================================================
# STAGE 1B: FULL-SCOPE 80,843-REPRESENTATIVE / 21,518,402-CONFIG CENSUS REPLAY
# =============================================================================
def run_stage_1b_full_census(plant: int = 0) -> dict:
    cert_path = DATA_DIR / "pair_certificates.jsonl"
    summary_path = DATA_DIR / "census_summary.json"
    require(cert_path.is_file() and summary_path.is_file(), "Missing census data files under data/")
    summary = json.loads(summary_path.read_text(encoding="utf-8"))

    # Fast isolated planted controls 1, 2, 4 exercise real certificate & summary paths immediately
    if plant in (1, 2):
        with cert_path.open("r", encoding="utf-8") as fh:
            for line in fh:
                rec = json.loads(line)
                if rec["null_certificate"] and not rec["unresolved"]:
                    n, c, key = rec["n"], rec["closure"], tuple(rec["key"])
                    a, b, rk = rec["own"], rec["wrong"], rec["rank"]
                    adj = ladder_adj(n, c, key)
                    if plant == 1:
                        bad = json.loads(json.dumps(rec["null_certificate"]))
                        bad["basis"][a][0] = "1"
                        check_rational_kernel_exact(adj, a, b, rk, bad)
                        return {}
                    if plant == 2:
                        got = rank_krylov_packed(make_adj3(adj), a, b, P2, IM2)
                        claimed_full = 2 * n
                        require(
                            got >= claimed_full,
                            f"Rank overclaim rejected: modular Krylov rank {got} < claimed full rank {claimed_full}",
                        )
                        return {}
        raise VerificationError("No rank-deficient certificate found for planted control")

    if plant == 4:
        summary["total_labelled_configurations"] += 1

    # Exact binomial combinatorial target totals checked immediately (independent of jsonl scan)
    comb_2c = 0
    comb_3c = 0
    for n in range(3, 17):
        n_keys = sum(math.comb(n, k) for k in (1, 2, 3))
        num_sites = 2 * n
        comb_2c += 2 * n_keys * math.comb(num_sites, 2)
        comb_3c += 2 * n_keys * math.comb(num_sites, 3)
    comb_all = comb_2c + comb_3c
    require(
        summary["total_2_catcher_configurations"] == comb_2c
        and summary["total_3_catcher_configurations"] == comb_3c
        and summary["total_labelled_configurations"] == comb_all,
        f"Census summary total mismatch: summary={summary['total_labelled_configurations']} vs combinatorial={comb_all}",
    )
    if plant == 4:
        return {}

    groups: dict[tuple[int, str], list[tuple[int, ...]]] = {}
    adj_cache: dict[tuple[int, str, tuple[int, ...]], tuple[list[tuple[int, ...]], list[tuple[int, int, int]]]] = {}
    stab_cache: dict[tuple[int, str, tuple[int, ...]], tuple[int, list[tuple[int, ...]]]] = {}
    family_pairs: dict[tuple[int, str, tuple[int, ...]], set[tuple[int, int]]] = {}
    per_family_counts: dict[tuple[int, str], dict[str, int]] = {}

    row_count = 0
    full_rank_count = 0
    rat_kernel_count = 0
    exception_count = 0
    dual_prime_cross_checked = 0
    fallback_count = 0

    with cert_path.open("r", encoding="utf-8") as fh:
        for line_no, raw in enumerate(fh, 1):
            s = raw.strip()
            if not s:
                continue
            rec = json.loads(s)
            n = rec["n"]
            c = rec["closure"]
            key = tuple(rec["key"])
            a = rec["own"]
            b = rec["wrong"]
            rk = rec["rank"]
            km = rec["key_multiplicity"]
            pm = rec["pair_multiplicity"]
            num_sites = 2 * n

            if (n, c) not in groups:
                perms = ladder_automorphisms(n, c)
                verify_automorphism_group(n, c, perms)
                groups[(n, c)] = perms
                per_family_counts[(n, c)] = {
                    "key_orbits": 0,
                    "pair_orbits": 0,
                    "labelled_ordered_pairs": 0,
                    "unresolved": 0,
                }
            perms = groups[(n, c)]

            k_id = (n, c, key)
            cached_adj = adj_cache.get(k_id)
            if cached_adj is None:
                adj = ladder_adj(n, c, key)
                adj3 = make_adj3(adj)
                adj_cache[k_id] = (adj, adj3)
                key_orb = {key_image(key, p, n) for p in perms}
                stab = [p for p in perms if key_image(key, p, n) == key]
                stab_cache[k_id] = (len(key_orb), stab)
                family_pairs[k_id] = set()
                per_family_counts[(n, c)]["key_orbits"] += 1
            else:
                adj, adj3 = cached_adj

            expected_km, stab = stab_cache[k_id]
            require(km == expected_km, f"Key multiplicity mismatch at line {line_no}: {km} != {expected_km}")

            pair_orb = {(p[a], p[b]) for p in stab}
            require(pm == len(pair_orb), f"Pair multiplicity mismatch at line {line_no}: {pm} != {len(pair_orb)}")
            require(
                not (family_pairs[k_id] & pair_orb),
                f"Overlapping pair orbits at line {line_no} for ({n}, {c}, {key})",
            )
            family_pairs[k_id] |= pair_orb

            # Independent second-prime modular Krylov rank lower bound (all 80,843 rows)
            got_p2 = rank_krylov_packed(adj3, a, b, P2, IM2)
            if got_p2 < rk:
                got_p1 = rank_krylov_packed(adj3, a, b, P1, IM1)
                fallback_count += 1
                require(
                    got_p1 >= rk,
                    f"Rank lower bound failed at line {line_no}: P2={got_p2}, P1={got_p1} < claimed {rk}",
                )
            elif n <= 8:
                got_p1 = rank_krylov_packed(adj3, a, b, P1, IM1)
                require(got_p1 >= rk, f"Primary-prime cross-check failed at line {line_no}: P1={got_p1} < {rk}")
                dual_prime_cross_checked += 1

            if rec["unresolved"]:
                require(
                    n == 3 and c == "untwisted" and key == (1, 2, 3) and a == 0 and b in (3, 4),
                    f"Unexpected unresolved row at line {line_no}: {rec}",
                )
                exception_count += 1
                per_family_counts[(n, c)]["unresolved"] += 1
            elif rk == num_sites:
                check_rational_kernel_exact(adj, a, b, rk, rec["null_certificate"])
                full_rank_count += 1
            else:
                check_rational_kernel_exact(adj, a, b, rk, rec["null_certificate"])
                rat_kernel_count += 1

            per_family_counts[(n, c)]["pair_orbits"] += 1
            per_family_counts[(n, c)]["labelled_ordered_pairs"] += km * pm
            row_count += 1

    require(fallback_count == 0, f"Unexpected primary-prime fallback count {fallback_count} != 0")
    require(row_count == 80843, f"Pair representative count mismatch: {row_count} != 80843")
    require(full_rank_count == 61388, f"Full-rank count mismatch: {full_rank_count} != 61388")
    require(rat_kernel_count == 19453, f"Rational-kernel count mismatch: {rat_kernel_count} != 19453")
    require(exception_count == 2, f"Polynomial-exception count mismatch: {exception_count} != 2")

    # Exhaustive orbit coverage check across all 28 (n, closure) families
    total_2c = 0
    total_3c = 0
    total_ord_pairs = 0
    expected_families: dict[tuple[int, str], dict[str, int]] = {}
    for n in range(3, 17):
        all_keys = {k for sz in (1, 2, 3) for k in itertools.combinations(range(1, n + 1), sz)}
        n_keys = len(all_keys)
        num_sites = 2 * n
        exp_ord_pairs = n_keys * num_sites * (num_sites - 1)
        exp_2c = n_keys * math.comb(num_sites, 2)
        exp_3c = n_keys * math.comb(num_sites, 3)
        for c in ("twisted", "untwisted"):
            perms = groups[(n, c)]
            covered_keys: set[tuple[int, ...]] = set()
            for (nn, cc, key), pairs in family_pairs.items():
                if (nn, cc) != (n, c):
                    continue
                require(
                    len(pairs) == num_sites * (num_sites - 1),
                    f"Incomplete pair orbit coverage on ({n}, {c}, {key}): {len(pairs)}",
                )
                orb = {key_image(key, p, n) for p in perms}
                require(not (covered_keys & orb), f"Overlapping key orbits on ({n}, {c})")
                covered_keys |= orb
            require(covered_keys == all_keys, f"Incomplete key coverage on ({n}, {c}): {len(covered_keys)} != {n_keys}")
            fc = per_family_counts[(n, c)]
            require(
                fc["labelled_ordered_pairs"] == exp_ord_pairs,
                f"Ordered pair total mismatch on ({n}, {c}): {fc['labelled_ordered_pairs']} != {exp_ord_pairs}",
            )
            expected_families[(n, c)] = {
                "n": n,
                "closure": c,
                "key_orbits": fc["key_orbits"],
                "pair_orbits": fc["pair_orbits"],
                "labelled_ordered_pairs": exp_ord_pairs,
                "unresolved": fc["unresolved"],
                "requested_2_catcher_configurations": exp_2c,
                "requested_3_catcher_configurations": exp_3c,
            }
            total_ord_pairs += exp_ord_pairs
            total_2c += exp_2c
            total_3c += exp_3c

    total_all = total_2c + total_3c
    require(total_2c == 2209690, f"Census summary total mismatch: 2-catcher {total_2c} != 2209690")
    require(total_3c == 19308712, f"Census summary total mismatch: 3-catcher {total_3c} != 19308712")
    require(total_all == 21518402, f"Census summary total mismatch: total {total_all} != 21518402")

    # Exact cross-check against data/census_summary.json
    require(
        summary["pair_representatives"] == row_count
        and summary["full_rank_representatives"] == full_rank_count
        and summary["rational_kernel_representatives"] == rat_kernel_count
        and summary["polynomial_exception_representatives"] == exception_count
        and summary["total_2_catcher_configurations"] == total_2c
        and summary["total_3_catcher_configurations"] == total_3c
        and summary["total_labelled_configurations"] == total_all,
        "Census summary total mismatch between recomputed totals and data/census_summary.json",
    )
    require(len(summary["families"]) == 28, "Census summary total mismatch: expected 28 family rows")
    for row in summary["families"]:
        key_fc = (row["n"], row["closure"])
        require(row == expected_families[key_fc], f"Census summary family row mismatch on {key_fc}")

    return {
        "pair_representatives": row_count,
        "full_rank": full_rank_count,
        "rational_kernel": rat_kernel_count,
        "exceptions": exception_count,
        "dual_prime_cross_checked": dual_prime_cross_checked,
        "total_2c": total_2c,
        "total_3c": total_3c,
        "total_configs": total_all,
        "total_ord_pairs": total_ord_pairs,
        "families": expected_families,
    }


# =============================================================================
# STAGE 2: MANUSCRIPT / README / CITATION / LEAN-HEADER PARITY & HYGIENE AUDIT
# =============================================================================
def _first_h1(text: str) -> str:
    for ln in text.splitlines():
        if ln.startswith("# "):
            return ln[2:].strip()
    return ""


def check_lean_header_axiom_parity(
    lean_src: str,
    expected_empty: int,
    expected_propext: int,
    expected_qp: int,
) -> None:
    """Enforce exact parity between lean/QuantumRoutingCertified.lean header docstring and axiom breakdown."""
    m = re.match(r"\s*/-(.*?)-/", lean_src, re.S)
    require(m is not None, "Lean header axiom parity mismatch: missing leading /- ... -/ comment")
    header = m.group(1)
    require(
        bool(re.search(r"(?:zero|0)\s+`?Classical\.choice`?", header, re.I)),
        "Lean header axiom parity mismatch: missing explicit zero Classical.choice declaration",
    )
    if expected_qp > 0:
        require(
            not re.search(r"(?:zero|0)\s+`?Quot\.sound`?", header, re.I),
            "Lean header axiom parity mismatch: header falsely claims zero Quot.sound while targets use Quot.sound",
        )
    expected_phrase = (
        f"{expected_empty} targets axiom-free (`[]`), "
        f"{expected_propext} targets `[propext]`, "
        f"{expected_qp} targets `[Quot.sound, propext]`"
    )
    require(
        expected_phrase in header,
        f"Lean header axiom parity mismatch: missing exact breakdown {expected_phrase!r}",
    )


def run_stage_2_parity_and_hygiene(
    census_summary_data: dict | None = None,
    plant: int = 0,
) -> dict[str, str]:
    ms = (BUNDLE / "MANUSCRIPT.md").read_text(encoding="utf-8")
    rd = (BUNDLE / "README.md").read_text(encoding="utf-8")
    cff = (BUNDLE / "CITATION.cff").read_text(encoding="utf-8")
    lean_src = (LEAN_DIR / "QuantumRoutingCertified.lean").read_text(encoding="utf-8")

    # 1. Exact H1 title parity across MANUSCRIPT.md, README.md, CITATION.cff
    ms_h1 = _first_h1(ms)
    rd_h1 = _first_h1(rd)
    require(bool(ms_h1) and ms_h1 == rd_h1, f"Title mismatch: MANUSCRIPT={ms_h1!r} vs README={rd_h1!r}")
    require(f'title: "{ms_h1}"' in cff, "CITATION.cff title does not match MANUSCRIPT.md H1")

    # 2. Parse Section 2.1 Formal-to-Informal Bridge table & verify exact 27 declarations and axioms
    bridge_axioms: dict[str, str] = {}
    row_rx = re.compile(
        r"^\|\s*`([^`]+\.lean)`\s*\|\s*`(QuantumRoutingCertified\.[A-Za-z0-9_]+)`\s*\|\s*`\[([^\]]*)\]`\s*\|"
    )
    for ln in ms.splitlines():
        m = row_rx.match(ln.strip())
        if m:
            bridge_axioms[m.group(2)] = m.group(3).strip()

    if plant == 6:
        bridge_axioms["QuantumRoutingCertified.routingSpace_disjoint"] = "propext"

    require(
        set(bridge_axioms.keys()) == set(LEAN_TARGETS),
        f"Manuscript parity mismatch: Section 2.1 bridge targets {len(bridge_axioms)} != {len(LEAN_TARGETS)}",
    )
    for tgt, want_ax in PINNED_LEAN_TARGET_AXIOMS.items():
        require(
            bridge_axioms[tgt] == want_ax,
            f"Manuscript parity mismatch on {tgt}: bridge has [{bridge_axioms[tgt]}], expected [{want_ax}]",
        )

    # 3. Lean-header docstring axiom parity
    if plant == 5:
        lean_src = lean_src.replace(
            "zero `Classical.choice`",
            "zero `Classical.choice`, zero `Quot.sound`",
            1,
        )
    b_empty = sum(1 for v in bridge_axioms.values() if v == "")
    b_propext = sum(1 for v in bridge_axioms.values() if v == "propext")
    b_qp = sum(1 for v in bridge_axioms.values() if v == "Quot.sound, propext")
    check_lean_header_axiom_parity(lean_src, b_empty, b_propext, b_qp)

    # 4. Exact 28-family census table parity against MANUSCRIPT.md
    if census_summary_data is None:
        summary_json = json.loads((DATA_DIR / "census_summary.json").read_text(encoding="utf-8"))
        fam_rows = {(r["n"], r["closure"]): r for r in summary_json["families"]}
    else:
        fam_rows = census_summary_data["families"]
    for n in range(3, 17):
        for c in ("twisted", "untwisted"):
            fr = fam_rows[(n, c)]
            expected_row = (
                f"| `{n}` | `{c}` | `{fr['key_orbits']}` | `{fr['pair_orbits']:,}` | "
                f"`{fr['labelled_ordered_pairs']:,}` | `{fr['unresolved']}` | "
                f"`{fr['requested_2_catcher_configurations']:,}` | "
                f"`{fr['requested_3_catcher_configurations']:,}` | `0` |"
            )
            require(
                expected_row in ms,
                f"Manuscript parity mismatch: missing Section 4.3 census row {expected_row!r}",
            )
    for tok in ("21,518,402", "2,209,690", "19,308,712", "80,843", "61,388", "19,453", "1,000,033", "1,000,081"):
        require(tok in ms, f"Manuscript parity mismatch: missing census figure {tok!r}")

    # 5. Required citations, root cryptographic anchor, and OPEN boundaries
    for tok in ("Lanczos", "Kalman", "Hautus", "Wootters", "Pemberton-Ross", "Danieli", "2508.01846", "OPEN"):
        require(tok in ms, f"Manuscript parity mismatch: required token {tok!r} missing from MANUSCRIPT.md")
    require("root cryptographic integrity anchor" in rd.lower(), "README.md missing root cryptographic integrity anchor statement")
    require("root cryptographic integrity anchor" in ms.lower(), "MANUSCRIPT.md missing root cryptographic integrity anchor statement")
    require("OPEN" in rd, "README.md missing OPEN boundary statement")

    # 6. Clean-room hygiene & Bucket B boundary scan across bundle files
    local_pat = re.compile(
        r"(?<![A-Za-z0-9_])[CDEFSTcdefst]:(?:\\(?![nrt\"'\\])|/(?!/))|"
        r"(?:^|[\s'\"(`])(?:/" + r"Users/|/" + r"home/|\\" + r"Users\\)"
    )
    email_pat = re.compile(r"\b([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,})\b")
    restricted_pat = re.compile(r"\b(?:solved|first|novel|breakthrough|universal)\b", re.I)
    bucket_b_pat = re.compile(
        r"64/" + r"150,588|64/" + r"178,245|"
        r"\bpat" + r"ent\b|"
        r"\bthree[-_]" + r"trim\b|"
        r"\bRouter\." + r"lean\b|"
        r"\btraffic[-_]" + r"guard\b|"
        r"\b3,400," + r"016,392\b|"
        r"\bdark\s+" + r"space\b|"
        r"\bThe\s+" + r"Protocol\b",
        re.I,
    )

    for rel in sorted(EXPECTED_FILES):
        if rel in ("SHA256SUMS.txt", "scripts/verify_bundle.py", "data/pair_certificates.jsonl"):
            continue
        txt = (BUNDLE / rel).read_text(encoding="utf-8")
        is_prose = rel.endswith(".md") or rel == "LICENSE-CC-BY-4.0.txt"
        in_fence = False
        for idx, line in enumerate(txt.splitlines(), 1):
            if is_prose and line.strip().startswith("```"):
                in_fence = not in_fence
                continue
            m_loc = local_pat.search(line)
            if m_loc is not None:
                raise VerificationError(f"Hygiene violation (LOCAL_PATH) at {rel}:{idx}: {m_loc.group(0)!r}")
            for em in email_pat.finditer(line):
                addr = em.group(1).lower()
                if addr != "hello@gocheckyourself.org":
                    raise VerificationError(f"Hygiene violation (NON_PUBLIC_EMAIL) at {rel}:{idx}: {addr!r}")
            m_bb = bucket_b_pat.search(line)
            if m_bb is not None:
                raise VerificationError(f"Hygiene violation (BUCKET_B_BOUNDARY) at {rel}:{idx}: {m_bb.group(0)!r}")
            if is_prose and not in_fence:
                if not re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", line):
                    rm = restricted_pat.search(line)
                    if rm is not None:
                        raise VerificationError(f"Hygiene violation (RESTRICTED_WORD) at {rel}:{idx}: {rm.group(0)!r}")
                no_code = re.sub(r"`[^`]*`", "", line)
                if "!" in no_code:
                    raise VerificationError(f"Hygiene violation (EXCLAMATION_MARK) at {rel}:{idx}")

    return bridge_axioms


# =============================================================================
# STAGE 3: ISOLATED PLANTED PYTHON NEGATIVE CONTROLS (7/7)
# =============================================================================
def run_stage_3_planted_python() -> int:
    self_path = str(Path(__file__).resolve())
    for pid, expected_sub in sorted(PLANT_EXPECTED_SUBSTR.items()):
        cmd = [sys.executable, "-O", "-I", self_path, "--plant", str(pid)]
        proc = subprocess.run(
            cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=60
        )
        require(
            proc.returncode == 1,
            f"Planted Python control #{pid} exited with {proc.returncode} (expected 1); stderr={proc.stderr}",
        )
        require(
            expected_sub in proc.stderr,
            f"Planted Python control #{pid} failed with unexpected stderr: {proc.stderr}",
        )
    return len(PLANT_EXPECTED_SUBSTR)


# =============================================================================
# STAGE 4: STANDALONE ZERO-MATHLIB LEAN 4.34.1 COMPILE, B3+ REPLAY & PLANTED FAIL
# =============================================================================
def build_lean_env(lean_bin: str, lean_path: Path) -> dict[str, str]:
    lean_exe = Path(lean_bin).resolve()
    lean_dir = str(lean_exe.parent)
    env = os.environ.copy()
    existing_path = env.get("PATH", "")
    env["PATH"] = f"{lean_dir}{os.pathsep}{existing_path}" if existing_path else lean_dir
    env["LEAN_PATH"] = str(lean_path)
    pref = subprocess.run(
        [str(lean_exe), "--print-prefix"],
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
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


def verify_lean_4341(
    explicit_lean: str | None,
    bridge_axioms: dict[str, str],
    prechecked_lean: tuple[str, str] | None = None,
) -> None:
    lean_bin, ver_str = prechecked_lean if prechecked_lean is not None else locate_lean_4341(explicit_lean)
    print(f"  [Stage 4 Lean] LEAN_VERSION_OK ({ver_str})")

    with tempfile.TemporaryDirectory(prefix="gcy_p69_routing_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for p in sorted(LEAN_DIR.glob("*.lean")):
            shutil.copyfile(p, tmp / p.name)

        env = build_lean_env(lean_bin, tmp)

        for mod in COMPILE_ORDER:
            comp = subprocess.run(
                [lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                 "-o", str(tmp / f"{mod}.olean"),
                 str(tmp / f"{mod}.lean")],
                cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
            )
            require(comp.returncode == 0, f"Lean compile failed on {mod}.lean (rc={comp.returncode}): {comp.stdout}\n{comp.stderr}")
            require(
                (comp.stdout + comp.stderr).strip() == "",
                f"Lean compile emitted unexpected warnings/output on {mod}.lean: {comp.stdout}\n{comp.stderr}",
            )
        print("  [Stage 4 Lean] LEAN_COMPILE_OK (1/1 zero-Mathlib module, 0 errors, 0 warnings)")

        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "--emit-canonical", *LEAN_TARGETS],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, f"Unexpected Classical.choice in replay output: {rep.stdout}")

        decl_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
        require(len(decl_lines) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}")

        seen_decls: set[str] = set()
        live_empty = 0
        live_propext = 0
        live_qp = 0
        for dl in decl_lines:
            m = re.fullmatch(r"DECL_OK (\S+) axioms=\[(.*?)\] type_sha256=([0-9a-f]{64})", dl)
            require(m is not None, f"Malformed DECL_OK line: {dl}")
            decl_name, ax_str, type_hash = m.group(1), m.group(2), m.group(3)
            require(decl_name in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected target declaration: {decl_name}")
            require(
                type_hash == PINNED_LEAN_TARGET_TYPE_SHA256[decl_name],
                f"Pinned type hash mismatch on {decl_name}: got {type_hash}, expected {PINNED_LEAN_TARGET_TYPE_SHA256[decl_name]}",
            )
            expected_ax = PINNED_LEAN_TARGET_AXIOMS[decl_name]
            require(
                ax_str == expected_ax,
                f"Exact axiom set mismatch on {decl_name}: live DECL_OK has [{ax_str}], expected [{expected_ax}]",
            )
            require(
                decl_name in bridge_axioms and ax_str == bridge_axioms[decl_name],
                f"Live DECL_OK axioms [{ax_str}] != MANUSCRIPT.md Section 2.1 Bridge axioms "
                f"[{bridge_axioms.get(decl_name, '<missing>')}] on {decl_name}",
            )
            if ax_str == "":
                live_empty += 1
            elif ax_str == "propext":
                live_propext += 1
            elif ax_str == "Quot.sound, propext":
                live_qp += 1
            seen_decls.add(decl_name)
        require(seen_decls == set(LEAN_TARGETS), f"Target set mismatch: {sorted(seen_decls)}")
        check_lean_header_axiom_parity(
            (LEAN_DIR / "QuantumRoutingCertified.lean").read_text(encoding="utf-8"),
            live_empty,
            live_propext,
            live_qp,
        )

        # Independently re-hash every emitted canonical target type and helper definition with Python SHA-256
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
            seen_canon_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256.keys()),
            f"Missing canonical target emissions: {sorted(set(PINNED_LEAN_TARGET_TYPE_SHA256) - seen_canon_targets)}",
        )
        require(
            seen_canon_helpers == set(PINNED_LEAN_HELPER_DEF_SHA256.keys()),
            f"Missing canonical helper emissions: {sorted(set(PINNED_LEAN_HELPER_DEF_SHA256) - seen_canon_helpers)}",
        )

        replay_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("KERNEL_REPLAY_OK")]
        require(len(replay_lines) == 1, f"Missing KERNEL_REPLAY_OK: {rep.stdout}")
        rl = replay_lines[0]
        require(
            "modules=1" in rl
            and f"constants={EXPECTED_LEAN_CONSTANTS}" in rl
            and f"targets={len(LEAN_TARGETS)}" in rl
            and f"pinnedTypes={len(LEAN_TARGETS)}" in rl
            and f"pinnedHelpers={len(PINNED_LEAN_HELPER_DEF_SHA256)}" in rl
            and "classicalChoice=0" in rl
            and "trustLevel=0" in rl,
            f"Unexpected replay summary: {rl}",
        )
        print(
            f"  [Stage 4 Lean] {rl} (Section 2.1 bridge + Lean-header axiom cross-check 27/27 OK, "
            f"Python SHA-256 cross-check {len(LEAN_TARGETS)}+{len(PINNED_LEAN_HELPER_DEF_SHA256)}/"
            f"{len(LEAN_TARGETS) + len(PINNED_LEAN_HELPER_DEF_SHA256)} OK)"
        )

        for pf_name, expected_tok in PLANTED_LEAN_CONTROLS:
            require("planted_fail" in pf_name, f"Invalid planted control filename: {pf_name}")
            plant_proc = subprocess.run(
                [lean_bin, "-R", str(tmp), str(tmp / pf_name)],
                cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
            )
            require(plant_proc.returncode != 0, f"Planted Lean control {pf_name} unexpectedly compiled with exit 0")
            p_out = plant_proc.stdout + "\n" + plant_proc.stderr
            require(
                "Tactic `decide` proved that the proposition" in p_out and "is false" in p_out and expected_tok in p_out,
                f"Planted Lean control {pf_name} failed without expected `decide` refutation error diagnostic:\n{p_out}",
            )
        print(
            f"  [Stage 4 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK "
            f"({len(PLANTED_LEAN_CONTROLS)}/{len(PLANTED_LEAN_CONTROLS)} refuted by kernel decide)"
        )


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert, zero-write GCY-2 offline verifier for gcy-p69-quantum-network-routing-v1."
    )
    ap.add_argument("--plant", type=int, default=0, help="Run isolated planted Python negative control 1..7")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation and replay stage")
    ap.add_argument("--only-lean", action="store_true", help="Run integrity, Lean-header/Bridge parity, and live Lean replay only")
    ap.add_argument("--exact-stdlib", action="store_true", help="Explicitly select pure Python 3 stdlib exact mode (always active)")
    ap.add_argument("--skip-planted", action="store_true", help="Skip spawning planted Python subprocesses")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fails closed if invalid)")
    args = ap.parse_args()

    t0 = time.perf_counter()
    try:
        if args.plant != 0:
            p = args.plant
            if p in (1, 2, 4):
                run_stage_1b_full_census(plant=p)
            elif p in (3, 7):
                run_stage_1a_algebraic_and_controls(plant=p)
            elif p in (5, 6):
                run_stage_2_parity_and_hygiene(census_summary_data=None, plant=p)
            else:
                raise VerificationError(f"Unknown plant id: {p}")
            sys.stderr.write(f"ERROR: Planted control {p} unexpectedly succeeded\n")
            return 2

        require(not (args.skip_lean and args.only_lean), "Cannot pass both --skip-lean and --only-lean")

        mode = "python -O -I" if not __debug__ else "python -I"
        stdlib_note = " exact-stdlib" if args.exact_stdlib else ""
        print(f"Verifying bundle: gcy-p69-quantum-network-routing-v1 ({mode}{stdlib_note})")

        ts = time.perf_counter()
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256()
        dt0 = time.perf_counter() - ts
        print(
            f"  [Stage 0 Integrity] PASS ({dt0:.2f}s): AST_ASSERTS=0 | exact {len(EXPECTED_FILES)} files & "
            f"{len(EXPECTED_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed} sealed)"
        )

        # Fail-fast B4+ binary validation before heavy Stage 1B replay
        prechecked_lean: tuple[str, str] | None = None
        if not args.skip_lean:
            prechecked_lean = locate_lean_4341(args.lean)

        census_res: dict | None = None
        if not args.only_lean:
            ts = time.perf_counter()
            s1a = run_stage_1a_algebraic_and_controls(plant=0)
            dt1a = time.perf_counter() - ts
            print(
                f"  [Stage 1A Algebra & Controls] PASS ({dt1a:.2f}s): {s1a['primes_checked']}/2 primes valid | "
                f"n=3 5*H_C poly closure OK | 2-dimer + 3-path + n=8 balanced splitter verified"
            )

            ts = time.perf_counter()
            census_res = run_stage_1b_full_census(plant=0)
            dt1b = time.perf_counter() - ts
            print(
                f"  [Stage 1B Full Census] PASS ({dt1b:.2f}s): {census_res['pair_representatives']:,} pair reps "
                f"({census_res['full_rank']:,} full-rank + {census_res['rational_kernel']:,} rational-kernel + "
                f"{census_res['exceptions']} n=3 poly; P2=1000081 0 fallbacks + P1=1000033 {census_res['dual_prime_cross_checked']:,} cross-checks) | "
                f"28/28 automorphism orbit partitions -> {census_res['total_configs']:,} labelled configs capacity=0"
            )

        ts = time.perf_counter()
        bridge_axioms = run_stage_2_parity_and_hygiene(census_summary_data=census_res, plant=0)
        dt2 = time.perf_counter() - ts
        print(
            f"  [Stage 2 Parity & Hygiene] PASS ({dt2:.2f}s): MANUSCRIPT <-> README <-> CITATION <-> census_summary "
            f"<-> Lean header parity OK (27/27 bridge axioms parsed, hygiene=0 hits)"
        )

        n_planted = 0
        if not args.only_lean and not args.skip_planted:
            ts = time.perf_counter()
            n_planted = run_stage_3_planted_python()
            dt3 = time.perf_counter() - ts
            print(
                f"  [Stage 3 Planted Python] PASS ({dt3:.2f}s): {n_planted}/{n_planted} isolated "
                f"`python -O -I` planted controls rejected (exit=1)"
            )

        if args.skip_lean:
            print(
                f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; planted_python={n_planted} "
                f"elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
            )
            return 0

        ts = time.perf_counter()
        verify_lean_4341(args.lean, bridge_axioms, prechecked_lean=prechecked_lean)
        dt4 = time.perf_counter() - ts
        tag = "LEAN_ONLY_CHECKS_PASSED" if args.only_lean else "ALL_BUNDLE_CHECKS_PASSED"
        print(
            f"{tag} (planted_python={n_planted} planted_lean={len(PLANTED_LEAN_CONTROLS)} "
            f"lean_sec={dt4:.2f}s elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
