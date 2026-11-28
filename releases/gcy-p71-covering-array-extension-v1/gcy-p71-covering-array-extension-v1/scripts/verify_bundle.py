#!/usr/bin/env python3
"""Standalone zero-assert, zero-dependency exact-stdlib offline verifier for gcy-p71-covering-array-extension-v1.

Verifies One-Column Covering-Array Extension (monotone hypergraph duality, strength-3 hub-row
reduction, cubic row-count/padding bounds, PaddingFour tightness, and small-parameter witnesses):
  - Stage 0: AST assert count == 0, exact bundle file/directory manifest (10 files, 3 dirs),
             SHA256SUMS.txt (9/9 sealed files), and pinned SHA-256 of both JSON data certificates.
  - Stage 1: Hub-row reduction benchmarks (all 11 instances in data/hub_row_benchmarks.json from
             empty cube and malformed odd-parity through Fano plane and K_5^(3)), exact column
             count k = 4m + 2, exact padding formula P_exact(m) = (32m^3 - 12m^2 + 16m + 9)/3,
             cubic bounds P <= (k^3 + 5k + 6)/6 and R <= n + (k^3 + 8k + 6)/3, brute-force NAE-3SAT
             verdicts, exhaustive strength-3 checks on small instances (m <= 2) plus structural
             verification and explicit extending column checks on YES instances, m = 1..6 raising
             arithmetic table, and PaddingFour tightness control at m = 4, k = 18 (1,120 > 988;
             2,258 > 1,994).
  - Stage 2: Small-parameter witnesses & strength-2 monotone hypergraph duality
             (data/small_exact_witnesses.json): CA(12; 3, 6, 2) rep 7 raw array.txt SHA-256,
             exhaustive strength-3 check (160 triple-words) and exhaustive 4,096-column search
             (0 extensions), Cube 8x3 YES, OddParity 8x4 NO, EvenParity 16x5 strength-4 &
             non-extendible at strength 4, Tiny 4x4 not strength 4, and all 7 strength-2 forward/
             reverse duality cases (including exact clutter minimization, minimal hitting-set
             local transversal verification, and the 6-vertex 3-matching LocalPair non-dual control).
  - Stage 3: Strict parity across computed constants, Lean target axioms, Lean source header
             comment, MANUSCRIPT.md, and README.md.
  - Stage 4: 9/9 isolated `python -O -I` planted negative controls rejected (exit 1).
  - Stage 5: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true),
             trustLevel = 0 kernel replay (CheckReplay.lean), independent Python SHA-256
             verification of all 12 pinned theorem types and 188 pinned transitive
             local helpers, live Bridge & Lean-header axiom cross-check (0 Classical.choice), and
             6/6 standalone planted Lean controls individually refuted by kernel `decide`.

Standard library only; 0 Python AST assert statements; writes 0 bytes inside unpacked bundle.
"""

import argparse
import ast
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

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = BUNDLE_ROOT / "data"
LEAN_DIR = BUNDLE_ROOT / "lean"
HUB_BENCH_PATH = DATA_DIR / "hub_row_benchmarks.json"
WITNESSES_PATH = DATA_DIR / "small_exact_witnesses.json"
MANUSCRIPT_PATH = BUNDLE_ROOT / "MANUSCRIPT.md"
README_PATH = BUNDLE_ROOT / "README.md"
SHA256SUMS_PATH = BUNDLE_ROOT / "SHA256SUMS.txt"

EXPECTED_HUB_BENCH_SHA256 = "3986b8b3dbc7bfe50e00037dc5855ec635e76feb72e729a8efcb6b5935f5ebe3"
EXPECTED_WITNESSES_SHA256 = "026e55f44a42e67de572ebdcce0a93f6b17e7a17506f561a8762caf13dfe79da"
EXPECTED_CA12_RAW_SHA256 = "4ae1cb38635dadc1f89c6f46f46026c46e18bbc96adce9459ad634692d8531a3"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 948

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/hub_row_benchmarks.json",
    "data/small_exact_witnesses.json",
    "lean/CheckReplay.lean",
    "lean/CoveringArrayExtensionCertified.lean",
    "lean/CoveringArrayExtensionCertified_planted_fail.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

LEAN_TARGETS = [
    "CoveringArrayExtensionCertified.class_lemma_and_extension_iff",
    "CoveringArrayExtensionCertified.strength_four_defs_equiv_and_width_bound",
    "CoveringArrayExtensionCertified.repeated_row_and_uncolorable_class_cover",
    "CoveringArrayExtensionCertified.minimal_hitting_set_and_duality_foundations",
    "CoveringArrayExtensionCertified.strength2_forward_clutter_reduction",
    "CoveringArrayExtensionCertified.strength2_total_reverse_reduction",
    "CoveringArrayExtensionCertified.raising_reduction_and_size_bound",
    "CoveringArrayExtensionCertified.hub_strength_and_extension_iff_nae3sat",
    "CoveringArrayExtensionCertified.hub_total_output_reduction",
    "CoveringArrayExtensionCertified.hub_row_count_and_padding_cubic_bound",
    "CoveringArrayExtensionCertified.padding_four_tightness_witness_and_counterexample",
    "CoveringArrayExtensionCertified.small_parameter_nonextendible_and_exact_witnesses",
]

EXPECTED_TARGET_AXIOMS = {
    "CoveringArrayExtensionCertified.class_lemma_and_extension_iff": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.strength_four_defs_equiv_and_width_bound": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.repeated_row_and_uncolorable_class_cover": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.minimal_hitting_set_and_duality_foundations": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.strength2_forward_clutter_reduction": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.strength2_total_reverse_reduction": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.raising_reduction_and_size_bound": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.hub_strength_and_extension_iff_nae3sat": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.hub_total_output_reduction": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.hub_row_count_and_padding_cubic_bound": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.padding_four_tightness_witness_and_counterexample": "propext, Quot.sound",
    "CoveringArrayExtensionCertified.small_parameter_nonextendible_and_exact_witnesses": "propext, Quot.sound",
}

PINNED_LEAN_TARGET_TYPE_SHA256 = {
    "CoveringArrayExtensionCertified.class_lemma_and_extension_iff": "f81e76df88e30f8cee24abda413763ce55fffd6d329f851ceb59ff7a24857e83",
    "CoveringArrayExtensionCertified.strength_four_defs_equiv_and_width_bound": "6b6238677787519b4125865600d3b7db6fc555b66e6c753765a3f0235a714b00",
    "CoveringArrayExtensionCertified.repeated_row_and_uncolorable_class_cover": "6001380c469b802e0109efe0936cdd4e4e7e6b140dbab6890c9c7a85fff3cf6e",
    "CoveringArrayExtensionCertified.minimal_hitting_set_and_duality_foundations": "e5d1440a4d4443807bc6ef4e2f7bf72169e83a7d24f716c894e7705dc1ec029c",
    "CoveringArrayExtensionCertified.strength2_forward_clutter_reduction": "c96e9e76c8fad2795c6585cbd53d49f9f1c86c25fc00a4758e9ed1c74af70f51",
    "CoveringArrayExtensionCertified.strength2_total_reverse_reduction": "997e414620ae9576a6b830995d1d5ed90db040a8963952a655d5dcb5fbae8aa1",
    "CoveringArrayExtensionCertified.raising_reduction_and_size_bound": "20c5cca451413cf6b870eaaae9bd136b13548f1b7a5c518b3aabe8da467e6fb0",
    "CoveringArrayExtensionCertified.hub_strength_and_extension_iff_nae3sat": "40a3e39472ba35bdb1aec963d823a3ac66fbc51f0a9ec57c7bb203049f859da8",
    "CoveringArrayExtensionCertified.hub_total_output_reduction": "a0c6110d0ba16f68b8269d2c28f04acbedde2b2f583c6c5a8544d4f64cbebb25",
    "CoveringArrayExtensionCertified.hub_row_count_and_padding_cubic_bound": "ed7bf11436746eda9feab0006ebd3248982df7e9e2a4db88b9852197bb57cf51",
    "CoveringArrayExtensionCertified.padding_four_tightness_witness_and_counterexample": "c8a2b70bd7deb511b2bdec4b431039a018c7c85a07be570627f70d501488e7c5",
    "CoveringArrayExtensionCertified.small_parameter_nonextendible_and_exact_witnesses": "364a6558a166abb26bad2188b848ca41feb11f1bba43966f03e57d4ed85bbdcb",
}

PINNED_LEAN_HELPER_DEF_SHA256 = {
    "CoveringArrayExtensionCertified.AppendCol3": "b339b03da6d7c8442bda5eb5949323457af0f2410cb872eb06535992f4040c68",
    "CoveringArrayExtensionCertified.AppendCol3.match_1": "b773572dfb219549f8c9fa66afb7a7cf66dede48fc19bfe62771889e3402c90c",
    "CoveringArrayExtensionCertified.CA4": "b8161f355434693805a49642c5f64632219d239edb7ac401b8e450363189a330",
    "CoveringArrayExtensionCertified.Clutter": "e0590e5e35765b45508ef1e20ea89447a8ba25df609fc02d60e794f3aec3033f",
    "CoveringArrayExtensionCertified.Covers": "78cde64df8a2e33824b029b4cec4c0c0fa721544cffa9a24bb236a93b814b780",
    "CoveringArrayExtensionCertified.CubeArr": "aa44241d4ca0ad6046d5d4f0cf87e94ce11fecb688fb4a47412d2c0a9d884b33",
    "CoveringArrayExtensionCertified.CubeArr.match_1": "29c9ac09eff4f744500e932a32e794c2d2c468aefb9ee84bd0d6fd8a8b4ee695",
    "CoveringArrayExtensionCertified.CubeParity": "defe461ad3e4ce8b5f490298123c07be5471387ed7c97a45b8f313b50bcea4c8",
    "CoveringArrayExtensionCertified.CubeParity._proof_1": "4d1e8c000f3d67c33d2c30f2c45fc36754e4c843654dbaf82e51d7267bfa266a",
    "CoveringArrayExtensionCertified.Extends": "aab1e5492e12812c1b29474aa26c942f303204923c5b0204f6f8dcc4a1e8b948",
    "CoveringArrayExtensionCertified.Extends3": "bd6b157faef12db1c877809f13f8bdc4f8be935003d28cf50ec85a6c72877871",
    "CoveringArrayExtensionCertified.FiniteBinTable": "10dc10901cff7b9ee65fd122b7f61d375d454b9fd9c954c6bf5a0a587f01dee7",
    "CoveringArrayExtensionCertified.FiniteBinTable.cols": "24cc7200ed69430ca4081229b5c4a21fe1c5d2b1923fc55d4c590e36bc024682",
    "CoveringArrayExtensionCertified.FiniteBinTable.entry": "b8e080aa94f966aa19bf3957319e4d04f304cfd7bd992d45ed3b7cb208ebd9ef",
    "CoveringArrayExtensionCertified.FiniteBinTable.mk": "854544fed33f74d1d659ed0a77dbe2fc6e14e88e6689b55ea268caea4f3d37a2",
    "CoveringArrayExtensionCertified.FiniteBinTable.rows": "2eb0af6e1e7416c27afb8f3bb659a5b300232a778fd5875a2f76a18777844180",
    "CoveringArrayExtensionCertified.FiniteStr3Array": "bc1bb31233f856dad11e71b264c88ff93e6e46d6ec8f213ab83d4dfbca62afad",
    "CoveringArrayExtensionCertified.FiniteStr3Array.ColT": "bdd26902fe43cc52e636b0433e77fc405c57acd14704988767500eb8918f6d00",
    "CoveringArrayExtensionCertified.FiniteStr3Array.RowT": "2b8074803f2e08edcc3ee36a792cf9238b4085f7989a630032909063c8310ff7",
    "CoveringArrayExtensionCertified.FiniteStr3Array.entry": "e21927a676f2935ded51b4ea797416a5c4264642cf968b847f80207d59157990",
    "CoveringArrayExtensionCertified.FiniteStr3Array.mk": "616a97631831c70de0bba9829cd8fd3e468b6878ad82791a0c77d6301684c919",
    "CoveringArrayExtensionCertified.Hits": "824858197353ee8a47f2cce51bf11b158ef3903f20222ff70cb8aa29ca1fa9d3",
    "CoveringArrayExtensionCertified.HubArray": "369ec23ef1c26700675721036cf46b45b8aa6377cb258bf814d94a06b0646127",
    "CoveringArrayExtensionCertified.HubCol": "200746f743181a85b844ccbf25a895c21555a09bedf3d516ed4a62542ad1b007",
    "CoveringArrayExtensionCertified.HubCol.casesOn": "562795f2e0df9b827a501f5c5e290061c1804c13b8fb2109160521fd586fbb45",
    "CoveringArrayExtensionCertified.HubCol.ctorIdx": "32b022703c263e9da3a8609f2cab80afc2b4e1e523389b169a4240cbfd775601",
    "CoveringArrayExtensionCertified.HubCol.noConfusion": "9ccfe72c3867fd40e8df081467e4c8c69e89608a7702cd37ae7e872dc0a8503a",
    "CoveringArrayExtensionCertified.HubCol.noConfusionType": "e1b1c727a3f5bd2841cda3a3110df1b9e6738617999527bdbb88d53b947e16eb",
    "CoveringArrayExtensionCertified.HubCol.ofFin": "fd31e95b64954bfdda88574a5c15deaf0f07529a21e5984d2a486fab3e621628",
    "CoveringArrayExtensionCertified.HubCol.ofFin._proof_1": "58ca6352654c71a83d54774cb7ab5a871d99c3af9a7223aa85bd995c2376d26a",
    "CoveringArrayExtensionCertified.HubCol.ofFin._proof_3": "9a490bf0ae650d260708cf7be5ae75f0a058303f4e647d346c9488ef9e051739",
    "CoveringArrayExtensionCertified.HubCol.ofFin.match_1": "9f640510d540d036e66291bdc3010de0ce2994494720839f17c096d0e9f0cc24",
    "CoveringArrayExtensionCertified.HubCol.owned": "6da1fe97c56f1381ec4d4f3c7867b981bbb19f3dd7e285c44742cc1126c21457",
    "CoveringArrayExtensionCertified.HubCol.owned.noConfusion": "32eee1247d187ebf3d9400ec761057d246daf9bc268b0989d214e2f3c5d12a97",
    "CoveringArrayExtensionCertified.HubCol.owner": "0a23f369424dbcb0db37d73967cdc5ccd0e1e84bd3a2c144d02f739092e86ef4",
    "CoveringArrayExtensionCertified.HubCol.rec": "96c0d6619feb55c1f54924f1ef3f13eba4c770f7f26011a84bff3f0bcf4dc01c",
    "CoveringArrayExtensionCertified.HubCol.root": "9d9c39404ebcaf86e4efd87e5a34a0e79becd610b3a475cbe416de67b320f7b8",
    "CoveringArrayExtensionCertified.HubCol.root.noConfusion": "2e750b75c9511d931eb2bb9ad1da3839daee4018d6a92a48af9bd8af2e9fe722",
    "CoveringArrayExtensionCertified.HubCol.side": "b40c15323d762d319328e6b61de68e90e7989b15fc4734de01d5c881738b0b7b",
    "CoveringArrayExtensionCertified.HubCol.side.match_1": "1b52b8a2bfa7ee9706d9c987beb521024e861546fe60614bf9bb5486ef14bc15",
    "CoveringArrayExtensionCertified.HubCol.toFin": "a502eb85583bfc850b6e3a84987fd40767b1d281abb97fd309e1015463a7be74",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_1": "283a15dd4aaa4fb395fbba0210a64dac12c11ef24ba5bd2d855697a7b9cd3a48",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_10": "5ce414c49baa8e2f7e7a94ab3bb4097431152e469156f74506e328936837cc59",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_11": "a22266b9a193de8f1bc008fc25689d0df67b4952843b56217b7719db848055aa",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_12": "873d651cfedd00199cf184f83e9ca23d8a5ca3ef0587ec5e6d7fa30ac79500ff",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_2": "4673a321d14c7d5c6c9d0ad0d61796fcd986c7d7a4e0b8ea874c6fef8d552f19",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_3": "aa747158d00016a51f7a43c6bd8db7d6d9db233a6703f8f2a7111ce3a6c05f38",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_4": "75dd43d63273c174c996d3a82cd04229af99600c8df067c948899ef895312592",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_5": "1ed4fa853ab147c1fcbd49ca80de6d690b8f62182185074da88390af5773935e",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_6": "08ee5cac0aee2ad3a5f26a4c526b32268a38f1cb277fb25087722fdf2127f8fb",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_7": "225e9eb92bccc9b370dea77ac95751b851d8526de452776ce0bf8192aea05276",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_8": "40ffa6a69239dc65a1b1af1d0876c7412dc4ab6985c865ef66b4d6ea66bf06a1",
    "CoveringArrayExtensionCertified.HubCol.toFin._proof_9": "2fbe2b928290e7d42c451baee1e34e162487258b15583a4a8c56fbba0f4c542f",
    "CoveringArrayExtensionCertified.HubCol.toFin.match_1": "f94ef16244c74bed8eab01308bab7e0463dedacec31bec2015cf68fb41998ec6",
    "CoveringArrayExtensionCertified.HubRow": "0db100990140534772691300138d2930f45c6fe80352538755a653ed2fcd026d",
    "CoveringArrayExtensionCertified.HubRow.casesOn": "87da8b24d1d1000fc03e13950754c55f9b25122f56eecfe59c8da4d96a36c822",
    "CoveringArrayExtensionCertified.HubRow.hub": "777938f9faa072ef1ad02feb1e1ac88fa546b2eeafae13521fe840f86700f859",
    "CoveringArrayExtensionCertified.HubRow.padding": "77cdeea165d27b399f813d16854b6645ef9528a2d0f711990f5a1cd3c977e279",
    "CoveringArrayExtensionCertified.HubRow.rec": "407e3c91b270d5cb47573f702f54090770847af3b283e7bca028292f1beec3ab",
    "CoveringArrayExtensionCertified.HubRow.vertex": "3fe99a633c171bea7b9964e852a99f58cfffd33b915e2d75712fbe3d53be6e93",
    "CoveringArrayExtensionCertified.ListedInput": "6005f8105d87ebd91a64bfc4fc1bdb1c4ea73fd3dd2529340ba161d1de713dff",
    "CoveringArrayExtensionCertified.ListedInput.HasColouring": "d509394cc7d3ff26ef1a4bdc10fd6fb737bc89ebabccac4842671b3977eab5a1",
    "CoveringArrayExtensionCertified.ListedInput.Output": "1e63b175196b42207e3e2772747079a823e7397cc319bb90302b885a11e19970",
    "CoveringArrayExtensionCertified.ListedInput.Output._proof_1": "19716def5addcd01177acd3091fd2a93c80c56735720776d8404163eba319acc",
    "CoveringArrayExtensionCertified.ListedInput.SourceSatisfiable": "6a4c53a70d132ecc625582a74f794211af6db23f937bf6bda843cca73445531a",
    "CoveringArrayExtensionCertified.ListedInput.WellFormed": "9d1ac0596c766b3b48adbb7b23a17b5eb70ab75d623b98b13e2d227e435f9414",
    "CoveringArrayExtensionCertified.ListedInput.clauses": "bca69531c7397a67117f0ddc59c5822177467e4b86265e31b2c0417e18de1260",
    "CoveringArrayExtensionCertified.ListedInput.dedupClauses": "d284427ac38807e105c7d7b3357b9c77bb8c9291cbd317b35d94e3eb7d842bf2",
    "CoveringArrayExtensionCertified.ListedInput.mk": "3355672ffd16b0c9e215bc1ec80231615123bf2fc8bce8cda9d2b90821f7dc17",
    "CoveringArrayExtensionCertified.ListedInput.varCount": "b42119f86e4da595b08754776ee3dfa1eefbac87f8bda32c0ac68dc7d47bb018",
    "CoveringArrayExtensionCertified.ListedInput.wellFormedBool": "8913584c1f9da9b8a46cc015523cd6415dc6913a61568636a145a3b37add2ea8",
    "CoveringArrayExtensionCertified.Mask": "f980607165b7c03f963383adc5e06adb178e0a1fe25b338f7c0f68ca3291b668",
    "CoveringArrayExtensionCertified.MinHit": "2c0357f27235b295704b4ee36942810b740e36fb531fe8d55118e6f0860a3d85",
    "CoveringArrayExtensionCertified.MinHitPred": "05cc22ea67d0ffdcb54b24c58c7524abc4e9f7304536bae185ec395664e61a60",
    "CoveringArrayExtensionCertified.NAESatisfiable": "43603080544cc601ed36a96d79045c829986c21c48d6acf570be1a84f1035f55",
    "CoveringArrayExtensionCertified.NonDuality": "a552c4d88e82b4567685426dbf323b6b68a295f20b8ae1884d21b5423917d29e",
    "CoveringArrayExtensionCertified.NonemptyMask": "a8b1736ced2707b0ff7d93e7034f7c401f5c780d688e63c6b4d4fab98d0d30e8",
    "CoveringArrayExtensionCertified.OddParityArr": "fa93a9eb2f3c9d3d40094815176c8362e9ff1803a7e9e5a7d6630fdd181feab1",
    "CoveringArrayExtensionCertified.SameMask": "758eb5ed1da95c6a54e1fc5246c2c50cc73f78d81e17161a0bbb96d54e3a5fbe",
    "CoveringArrayExtensionCertified.Splits": "f37a99126ffe6fe393ace873930371aaadc88a8315ce9aa899f3dccb7863a611",
    "CoveringArrayExtensionCertified.Strength": "24ce1006e7bd4f054067557d864929d3ded8d40c66f9364268c6223cff7d2a83",
    "CoveringArrayExtensionCertified.Strength3": "73b33675236db3b39bbab8b497b5f2f38e3ce98f6c7b2d851fc4ff90ffdfc1cf",
    "CoveringArrayExtensionCertified.StrengthLe": "48cd950922ee6207fe1840f64516e8c2fa829794e45a9e7e1c9195db0343314b",
    "CoveringArrayExtensionCertified.SubMask": "2d209f20cd61051b4cc31ffb2c4415c7d91edc0a4d0e2efa02a37693ba184f07",
    "CoveringArrayExtensionCertified.allHubCols": "340c369ff80805d1cc59fa1e091923ee20d23bf0e47677581390174ec8ae4b08",
    "CoveringArrayExtensionCertified.anchoredArr": "fb3ee50f6a066c494dc69c998e8ec63b9b36bd034a9fd46d0479c000e3bd57c6",
    "CoveringArrayExtensionCertified.anchoredArr._proof_1": "7a50d10675744d1880be84ee98721437be22abcd781f4663b9ee9071f26c672b",
    "CoveringArrayExtensionCertified.anchoredArr._proof_2": "d51cb3be57b34eebf5ff7580a61b0864a59fbace5bfa23e5e8b9f509091cefbe",
    "CoveringArrayExtensionCertified.appendCol": "8420eea2232fe3368d5a2673fdcad3bca18e6011fadc4e8dace7a85fbe9690d9",
    "CoveringArrayExtensionCertified.badCandidatesList": "c2a62eff9844e3db697dbb04b9b98eb1e5740c486f3b62d3b3dfe7ed2a41005d",
    "CoveringArrayExtensionCertified.badListOf": "7f57beab93cb5c7239b4dcb944d15517c000bb1c72731b60a6448093861758ad",
    "CoveringArrayExtensionCertified.bitAt": "5cd254b516c54838cf407ebf0f82e55f3b473934bd7bbf37f41320963f279d66",
    "CoveringArrayExtensionCertified.ca12Rows": "113e6adabd07257d38a50ea28bdba2c128c0269e4d9675e6cace16a1a0b87f11",
    "CoveringArrayExtensionCertified.ca12x6": "abda357d5b51a64f71a85efebb99863d52755dabd7f5858aacbe2aa867809b85",
    "CoveringArrayExtensionCertified.cardMask": "bf19417926844612b76d5ef15a2e699f553cde5e27b8fa103ec1d86b059a2557",
    "CoveringArrayExtensionCertified.chooseNat": "7a97c226585ab7fd723f3252fce628fe08e3a951eace21e8bca6c70e757cad50",
    "CoveringArrayExtensionCertified.chooseNat._f": "51e8d58d930e885d00770295886075b6fe2ea8cce076b748de4a7d4cc313d618",
    "CoveringArrayExtensionCertified.chooseNat.match_1": "aab6f5ba2fb2ea1620715f5a72730279685f9af5df1e3cd677daf1925eecf6d5",
    "CoveringArrayExtensionCertified.clauseListToMask": "9c3935f6b5d21f8fac01237bcc4f51ef99e164ab90329164e30e952d7fe87af5",
    "CoveringArrayExtensionCertified.complMask": "546d86b1e4c8b1ae4acaf17e222fb36f1622907dfb9e9ae7244f71a0c32c55d7",
    "CoveringArrayExtensionCertified.countAux": "35969cef4bc01d94c1eee1132ee2d3d35135213311bd3f8fd7ebef6234649273",
    "CoveringArrayExtensionCertified.countAux._f": "1c8147be1d178c778f9585dd9cb0043dbebb910d832c99fa4e680b29a1137591",
    "CoveringArrayExtensionCertified.dedupMasks": "afbc0548e1533a151aa4006562ec998ee65299418987d68881cf6d198c51a2bc",
    "CoveringArrayExtensionCertified.dedupMasks._f": "18019fc6de78004eae95650b9326ce1344a73f95230f2f453f1a97ec412c3049",
    "CoveringArrayExtensionCertified.dedupMasks.match_1": "2cf8231d679bdcab55a90cd84e2270da2af9ff6ebddf9b2396c8f3a1ef94cc22",
    "CoveringArrayExtensionCertified.designatedBool": "63d90688fc77f991f76dd38b26b90be77f362a74511811e97c4ea6666c54a579",
    "CoveringArrayExtensionCertified.designatedBool._sparseCasesOn_1": "cd19fa65ad09388ec349bbf5317577192eb045f922c1b5cd40a005b7f8f4dc59",
    "CoveringArrayExtensionCertified.designatedBool.match_1": "2e5b14823860e41e922a50828e5ae59b84e505a52d523ce1c33ac4c101608413",
    "CoveringArrayExtensionCertified.emptyMask": "75d12e4374ec27735d94a10c82851963aed305d745346aa69df40ccc9ac026d0",
    "CoveringArrayExtensionCertified.eraseMask": "41a2518acbfb195daded0e95ae441799a7f85c5ddd9c7b1a9be1c44aa79686c5",
    "CoveringArrayExtensionCertified.exactSmallTableCheck": "62ac87eaa5ef1ac28b2e27af363680e1063a32a0449e8b1f3a284b899ef59652",
    "CoveringArrayExtensionCertified.extendMask": "ea1a883eed8d67ed3eed0f16c76d3ae93b237308c16016f7a02a02b48f125db1",
    "CoveringArrayExtensionCertified.fanoClauses": "c1d28415940025eeaa78b1659e44265b1fa878c70aebdea35a62de7cf5a6de2f",
    "CoveringArrayExtensionCertified.fanoClauses._proof_1": "911afda8c45aba929172dcdc0897fb3bca4901777219f900554689c8b5ef3a7d",
    "CoveringArrayExtensionCertified.fanoLines": "cab9f5db80018c4ec0c18caa8b329fc09fcee03065391e5ef9916e9606a3a832",
    "CoveringArrayExtensionCertified.fanoLines._proof_1": "dcd3edf78c325d2c2e80b6cdd71d809e5018961394be94e473f3a38f3eb9ec4b",
    "CoveringArrayExtensionCertified.fanoMinusOneClauses": "22448701483a7e2ce7dc2a3c66d799ec2ce2991f01b3ea05cc721566cf409fb7",
    "CoveringArrayExtensionCertified.fanoMinusOneClauses._proof_1": "62579cee2704cd9ff3ab695232aa6aca3bc4df30524fedf317482565757e0aa6",
    "CoveringArrayExtensionCertified.finAll": "a0c97567401b4c26c41343188a69992b46e678e078faf8ed0a8586f22a8767e1",
    "CoveringArrayExtensionCertified.finAllAux": "907b3c271764976a734354ee89f56b6574608faa312a98bc14bc6a83157619bc",
    "CoveringArrayExtensionCertified.finAllAux._f": "f7417de18d3db44cf08aea46824bdba71f3b603fc9053c3941b2b85f9c8c9939",
    "CoveringArrayExtensionCertified.finAllAux.match_1": "55c0bd2a481a95e71a0f514c12274a02fa3a1134d7d25481799de18ebe584c25",
    "CoveringArrayExtensionCertified.finAny": "06ca2409b6d3022adc6e99733677e2455035d1bd1297df3606e9b83a776e8a27",
    "CoveringArrayExtensionCertified.finAnyAux": "afbb03e1a47fb4b645407a11e8fbe96141f2ab119005b2dfe1c155df5d159f27",
    "CoveringArrayExtensionCertified.finAnyAux._f": "41db8a6d582111f0a73987c10bc2cf3036ef39eb452a5d2f369e3dc0ab2a30f6",
    "CoveringArrayExtensionCertified.finList": "3d0eab2e4018eb9869bc141a650ab780c64406681723d69d387efbf6b20642e0",
    "CoveringArrayExtensionCertified.finList._f": "c005f4f06f087816297b668ee0ec43270859853d433f144632c7f4d1715d9959",
    "CoveringArrayExtensionCertified.fixedYesArr": "9b695c1391eaf140aad6e814d97a13374e4bfe41bbea2c99f69539b67fd80a96",
    "CoveringArrayExtensionCertified.flipArr": "9fd5fbc08b42731e319d8784a07c827551cf82b0e531a08f919128db9069adad",
    "CoveringArrayExtensionCertified.fourSlotList": "2c4b1be28903c39c0678c0259dff34ebbd9322abf124506ddde0834248690102",
    "CoveringArrayExtensionCertified.fourSlotList_len": "bc7ec9c5764bee4328023504dc67aeaeca332e6456be2d5ad268a71807c1c6d3",
    "CoveringArrayExtensionCertified.hitsBool": "70795e3693f79a2fc43feb439fd69623546e9f58a437bed154ae5a4c910a5cd2",
    "CoveringArrayExtensionCertified.hubPadIndepBool": "af4c8112d8b8bf4de37e04cd55c74bac3120d1474d64a164fb528e7534ca7fba",
    "CoveringArrayExtensionCertified.hubPadList": "a107e0833431e6c5d31de780b6e2980d651bd0938aab1ef3c1b2fda4dca6a77e",
    "CoveringArrayExtensionCertified.hubZero": "98f03b53d3a4a5472099d40e01a45fded3738a1fc835f465eae71a9e21581dbe",
    "CoveringArrayExtensionCertified.hubZero._proof_1": "b8e0f34b675b19b31e4b8245bee92886f592a4c9f00d9715236aeaad1c34b21e",
    "CoveringArrayExtensionCertified.hubZero.match_1": "8959c785d07f4d5b3589afbff85750848269977aa33e6b1538ec9fd3e82cbf25",
    "CoveringArrayExtensionCertified.hubZero.match_3": "cb9f0ac938a90b73364090655b5e33e48ff3326e99482c77f69f41c8addfc918",
    "CoveringArrayExtensionCertified.insertMask": "8fc8a1a2652e68d5387aad4f8b47be574d5ad09ccc937a1d00444963156ce87e",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol": "3f7e0747e3bbe71f9ae85cdc95be90764d2c94c34e0605d6143e55ce97ada77c",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq": "1b3835d3569580f48adde9f0785783da0f1302daaca9993fca97f1fb7a84bd51",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_1": "5e261be145f0cc4ba048f2def84f7b36616fcc0b31b707742454414e6edcc332",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_2": "4ed580f90b073b255e8635b79f5ade59ab4eb89e510f5a80cdc850ce5c6a46d3",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_3": "a128bffdefe21759beddea53ef2780e3c334b142f469aa9d2687eb775c60ee85",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_4": "5e2262b61102d9a6587e287103c09253abbc2b0957c3d08679b62107628e0108",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_5": "de6beb9092bf1b2e18a844b7af614415a1fd3586ff82ce2485f9ac075c70db15",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_6": "862edd41f839e8fc3ef4b50bea398817f307f9fd69071b7f8cf1c99fd0c3626d",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_7": "81d4de0a5f8dc5e9ce01eac4c10c95cc9ae218b23bda0938aab50d33eb07ff5a",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_8": "a7f04311ac1961cdc64490bf5192e06df5aaaa6de07ef6a1de8a03bc3cb39c79",
    "CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq.match_1": "1087138fabc93d7a8a713685381a70abf7ff5d6f3a4e2198b5bb99aabd544f03",
    "CoveringArrayExtensionCertified.localPairBool": "7ca7a51290bcbc030a0b3d77728f3d79a1bdc46d6d1b3d17e5dbafde2b9b1764",
    "CoveringArrayExtensionCertified.minHitBool": "807b065417129face93a3a9d2e1e08afaef0cfc983366f02c82e2653412225aa",
    "CoveringArrayExtensionCertified.minimize": "766d3f8827b38a028e85244c93e5006201266ce74cb56e88b827c76d919a5d54",
    "CoveringArrayExtensionCertified.normalizedFam": "b3ac866c1343ff6a26e97dd1dad134e2e2e08440428253bd22a058764d095481",
    "CoveringArrayExtensionCertified.normalizedFam._proof_1": "9f529340f6f4072038d2b7d5d6298ade8fbde6a611192cffe8ea5b4685abe116",
    "CoveringArrayExtensionCertified.pad4SelectionCount": "d3f2bf22331eb694cea84731bf3a3732fd995d77b911cbd0272b2cf7c2f32651",
    "CoveringArrayExtensionCertified.padMasks": "0279afccf9c70938c8eadcaad99ece5859f0ba12947e8a07645ef43322532b91",
    "CoveringArrayExtensionCertified.padMasks._f": "b3455e7537ef1117105447ff0785d281c7e669b5dc0ef59b62ce652b0f72308b",
    "CoveringArrayExtensionCertified.padMasks.match_1": "2b8648b6afd989a5e257048e920ef5df8b83a4a4e40d866c7e2c26d18ee53373",
    "CoveringArrayExtensionCertified.paritySeed16x5": "03150eb80a6d4cf9ee9b3f91ac2171bdbc44e15c89a49267a6e6c22dcd4a1c34",
    "CoveringArrayExtensionCertified.paritySeed16x5.match_1": "c2964258b75e0d535828c1086a0e436d8cb5ccae064cb852c99453a7aadc31bf",
    "CoveringArrayExtensionCertified.primalList": "98b08bb546b5ae6f451851176bb533f1603a412d6860c36e6aadf29619c1b69a",
    "CoveringArrayExtensionCertified.raisedArr": "c3d30ba43f64e96236dd5aa35dbe45345a97e984dfab8afcfb0b8cbba3e0f27c",
    "CoveringArrayExtensionCertified.raisedArr._proof_1": "baed2d8dfe45042da2cc258edb25a72277f33cbdf3adc9d8d0fe943f95d746dd",
    "CoveringArrayExtensionCertified.raisedArr._proof_2": "198504157902baaef9f6af7d6e177b7bfebfd8922fc3b2528c213c0dacb35b11",
    "CoveringArrayExtensionCertified.reverseTable": "93e37b947172bdf25cdccf8d3743a74c0ff4fde567b53428b9ec2db05d2c7575",
    "CoveringArrayExtensionCertified.sameMaskBool": "cdf9396e6afa2be0f3551c87bfc8086259ed02480a6698b1588b97d1e69aaaea",
    "CoveringArrayExtensionCertified.selectionMask4": "7625e7860c55ba59db40df0c04255a1ba86657459ab3b5fc5a7ba228930bb0e5",
    "CoveringArrayExtensionCertified.selectionMask4._sparseCasesOn_1": "0c978ce33be0403d6ce603cc045a9db9fc0bebf9f16121dea3d0e85b936ccfe9",
    "CoveringArrayExtensionCertified.selectionMask4._sparseCasesOn_2": "8cc6c22323b8a03f1b4e6deb510e6458e0aa9417014ebfb475529b189de1641f",
    "CoveringArrayExtensionCertified.selectionMask4.match_1": "30e608ddaf01d3b94a0bd46d708b1f7e7af45d5b84fd0cfe8aff33dd7cf1a701",
    "CoveringArrayExtensionCertified.selectionMaskOfIdx": "9807ede835d9ea8a9b33244eb9758dff9fb999d44e1a01c45b5efb705a20dfb9",
    "CoveringArrayExtensionCertified.selectionMaskOfIdx._proof_1": "f8ec89447803408aee3ab8db2ecfbc96492394f76b0328d0ed498b26f41f2267",
    "CoveringArrayExtensionCertified.selectionMaskOfIdx._proof_2": "ae3951a806e79df6e467897ab9261afed0c20145adf7b6a68fff75d97220f011",
    "CoveringArrayExtensionCertified.selectionMaskOfIdx._proof_3": "d3bb3e32a9414fdbedd227560f9de8cb69a4b9b3a671baf69d1a8397801714ce",
    "CoveringArrayExtensionCertified.selectionMaskOfIdx._proof_4": "fdcabe0d53db91946386df864309c0f98b883345a4755969fb32253afe9e012c",
    "CoveringArrayExtensionCertified.slotToHubCol4": "d73427dcf059cd800dbf1ec6f339f93927c5bfacc439697bd43529f134f0b2d7",
    "CoveringArrayExtensionCertified.slotToHubCol4._proof_1": "5285b33fe0d7e16ed0e9deee933c82e43431cdb3c6afbd8883904546ea686aeb",
    "CoveringArrayExtensionCertified.slotToHubCol4._proof_2": "fe9900e98ac0289b528d726dd8d621a0bdc552d16866b5eb231ff70dddcea2f9",
    "CoveringArrayExtensionCertified.subMaskBool": "3616b3ebdcdc10aae1469806f92e99eaf1e8ad8f46534fcf3706b4abce422420",
    "CoveringArrayExtensionCertified.sumChoose": "e8d7622f8b1fd36a328f45710991bfb5117d0ce208b5b6e89e0ec8a6dca234c4",
    "CoveringArrayExtensionCertified.sumChoose._f": "47a7e83e1dc9312a71d40bd0a8e009746b31ac2e40ae838827fd598dfd5f176a",
    "CoveringArrayExtensionCertified.sumChoose.match_1": "e7c0bd0aa9525d756ed1aac925d1e0e270e184ad0850f5ab022d3b9e6c4b2ed3",
    "CoveringArrayExtensionCertified.symFam": "32d2dbfe0db7b249d893e680e6757894cc86fa2c563a13687cc55e8baf96d74c",
    "CoveringArrayExtensionCertified.symFam._proof_1": "7f0d64ac87d69ca53cf077dd14e838e1910cb656049d6ca19c6f35f250ca2d63",
    "CoveringArrayExtensionCertified.symFam._proof_2": "36d8d604a75afe44e2e3d1e62036ebd1dfcc3a68a3531b49260ecf82452ccac2",
    "CoveringArrayExtensionCertified.tiny4x4": "7007704640d3e82999de5d69bd3929f73aafbc86bfe520b389bcd8d29557e91f",
    "CoveringArrayExtensionCertified.validPad4At4": "4300fcceb9e775710826d8f69e3559317d4990782fcc84df524b0cb21d88732d",
}


class VerificationError(RuntimeError):
    """Raised on any failed invariant check (never relies on Python assert)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


# ---------------------------------------------------------------------------
# Stage 0: Zero AST Asserts, Exact Manifest & SHA256SUMS Integrity
# ---------------------------------------------------------------------------

def check_zero_asserts() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(Path(__file__)))
    n_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(n_asserts == 0, f"Forbidden Python AST assert statements found: {n_asserts}")


def check_manifest_and_sha256(plant: int = 0) -> int:
    actual_files: list[str] = []
    actual_dirs: list[str] = []
    for dirpath, dirnames, filenames in os.walk(BUNDLE_ROOT):
        dp = Path(dirpath)
        for d in dirnames:
            actual_dirs.append(str((dp / d).relative_to(BUNDLE_ROOT)).replace("\\", "/"))
        for f in filenames:
            actual_files.append(str((dp / f).relative_to(BUNDLE_ROOT)).replace("\\", "/"))

    require(
        sorted(actual_files) == EXPECTED_FILES,
        f"Bundle file manifest mismatch: got {sorted(actual_files)}, expected {EXPECTED_FILES}",
    )
    require(
        sorted(actual_dirs) == EXPECTED_DIRS,
        f"Bundle directory manifest mismatch: got {sorted(actual_dirs)}, expected {EXPECTED_DIRS}",
    )

    lines = [ln.strip() for ln in SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines() if ln.strip()]
    expected_sealed = [f for f in EXPECTED_FILES if f != "SHA256SUMS.txt"]
    require(len(lines) == len(expected_sealed), f"SHA256SUMS.txt count mismatch: {len(lines)} != {len(expected_sealed)}")

    seen: set[str] = set()
    for ln in lines:
        parts = ln.split()
        require(len(parts) == 2 and len(parts[0]) == 64, f"Malformed SHA256SUMS line: {ln!r}")
        want_h, rel = parts[0], parts[1]
        require(rel in expected_sealed and rel not in seen, f"Unexpected or duplicate SHA256SUMS entry: {rel!r}")
        got_h = sha256_file(BUNDLE_ROOT / rel)
        require(got_h == want_h, f"SHA-256 mismatch on {rel}: got {got_h}, expected {want_h}")
        seen.add(rel)

    hub_sha = sha256_file(HUB_BENCH_PATH)
    if plant == 7:
        hub_sha = "0" * 64
    require(hub_sha == EXPECTED_HUB_BENCH_SHA256, f"hub_row_benchmarks.json SHA-256 mismatch: {hub_sha}")
    wit_sha = sha256_file(WITNESSES_PATH)
    require(wit_sha == EXPECTED_WITNESSES_SHA256, f"small_exact_witnesses.json SHA-256 mismatch: {wit_sha}")
    return len(seen)


# ---------------------------------------------------------------------------
# Combinatorial Helpers (Covering Arrays, Splitting, Hypergraphs)
# ---------------------------------------------------------------------------

def has_strength(rows: list[tuple[int, ...]], k: int, t: int) -> bool:
    if t > k:
        return True
    full = (1 << t)
    for cols in itertools.combinations(range(k), t):
        seen: set[int] = set()
        for r in rows:
            code = 0
            for c in cols:
                code = (code << 1) | r[c]
            seen.add(code)
            if len(seen) == full:
                break
        if len(seen) < full:
            return False
    return True


def column_splits(rows: list[tuple[int, ...]], k: int, t_minus_1: int, col: list[int]) -> bool:
    n = len(rows)
    if len(col) != n:
        return False
    for cols in itertools.combinations(range(k), t_minus_1):
        # Track bitmask of seen colors (bit 0 -> color 0, bit 1 -> color 1) for each tuple
        color_mask: dict[tuple[int, ...], int] = {}
        for r_idx, r in enumerate(rows):
            key = tuple(r[c] for c in cols)
            color_mask[key] = color_mask.get(key, 0) | (1 << col[r_idx])
        if len(color_mask) != (1 << t_minus_1):
            return False
        for m in color_mask.values():
            if m != 3:
                return False
    return True


def find_extending_column_exhaustive(rows: list[tuple[int, ...]], k: int, t: int) -> list[int] | None:
    """Exact exhaustive search over all 2^N binary columns (for small N <= 16)."""
    n = len(rows)
    # Build all (t-1)-pattern classes as bitmasks over rows
    classes: list[int] = []
    for cols in itertools.combinations(range(k), t - 1):
        buckets: dict[tuple[int, ...], int] = {}
        for r_idx, r in enumerate(rows):
            key = tuple(r[c] for c in cols)
            buckets[key] = buckets.get(key, 0) | (1 << r_idx)
        if len(buckets) != (1 << (t - 1)):
            return None
        for bm in buckets.values():
            if bm == 0:
                return None
            classes.append(bm)
    # Deduplicate classes
    uniq_classes = sorted(set(classes), key=lambda x: x.bit_count())
    for mask in range(1 << n):
        ok = True
        for bm in uniq_classes:
            inter = mask & bm
            if inter == 0 or inter == bm:
                ok = False
                break
        if ok:
            return [(mask >> r) & 1 for r in range(n)]
    return None


def solve_nae_3sat(clauses: list[list[str]]) -> tuple[bool, dict[str, int] | None]:
    vars_sorted = sorted({v for cl in clauses for v in cl})
    n = len(vars_sorted)
    v_idx = {v: i for i, v in enumerate(vars_sorted)}
    clause_idx = [tuple(v_idx[v] for v in cl) for cl in clauses]
    for mask in range(1 << n):
        ok = True
        for a, b, c in clause_idx:
            ba = (mask >> a) & 1
            bb = (mask >> b) & 1
            bc = (mask >> c) & 1
            if ba == bb == bc:
                ok = False
                break
        if ok:
            return True, {v: (mask >> i) & 1 for i, v in enumerate(vars_sorted)}
    return False, None


def hub_designated_pairs(m: int) -> set[tuple[int, int]]:
    """Exact designated pairs on k = 4m + 2 columns: 0=a0, 1=b0, 2+4j..5+4j=(e_j, e'_j, f_j, f'_j)."""
    pairs: set[tuple[int, int]] = set()
    # Root link {a0, b0}
    pairs.add((0, 1))
    for j in range(m):
        ej = 2 + 4 * j
        ejp = 3 + 4 * j
        fj = 4 + 4 * j
        fjp = 5 + 4 * j
        # Clause pairs
        pairs.add((ej, ejp))
        pairs.add((fj, fjp))
        # Link pairs: Side A with b0 (1), Side B with a0 (0)
        pairs.add((1, ej))
        pairs.add((1, ejp))
        pairs.add((0, fj))
        pairs.add((0, fjp))
    return pairs


def build_hub_array(clauses_raw: list[list[str]]) -> tuple[list[tuple[int, ...]], int, int, int, list[str]]:
    """Build exact hub-row array rows, k, P, desig_count, active_vars for well-formed m >= 1 clauses."""
    dedup_sets: list[frozenset[str]] = []
    seen_sets: set[frozenset[str]] = set()
    for cl in clauses_raw:
        fs = frozenset(cl)
        if fs not in seen_sets:
            seen_sets.add(fs)
            dedup_sets.append(fs)
    m = len(dedup_sets)
    vars_sorted = sorted({v for fs in dedup_sets for v in fs})
    k = 4 * m + 2
    desig = hub_designated_pairs(m)

    # Column metadata: side (0=A, 1=B) and owner (None or clause index)
    side = [0] * k
    owner: list[int | None] = [None] * k
    side[0] = 0
    side[1] = 1
    for j in range(m):
        side[2 + 4 * j] = 0
        owner[2 + 4 * j] = j
        side[3 + 4 * j] = 0
        owner[3 + 4 * j] = j
        side[4 + 4 * j] = 1
        owner[4 + 4 * j] = j
        side[5 + 4 * j] = 1
        owner[5 + 4 * j] = j

    rows: list[tuple[int, ...]] = []
    # k hub rows
    for g in range(k):
        rows.append(tuple(1 if (side[c] == side[g] and c != g) else 0 for c in range(k)))
    # n variable rows
    for v in vars_sorted:
        rows.append(tuple(0 if (owner[c] is not None and v in dedup_sets[owner[c]]) else 1 for c in range(k)))
    # Padding rows: every subset Y of size <= 3 containing no designated pair, written TWICE
    pad_count = 0
    # Size 0
    rows.append(tuple([1] * k))
    rows.append(tuple([1] * k))
    pad_count += 1
    # Size 1
    for a in range(k):
        row = [1] * k
        row[a] = 0
        rt = tuple(row)
        rows.append(rt)
        rows.append(rt)
        pad_count += 1
    # Size 2
    for a in range(k):
        for b in range(a + 1, k):
            if (a, b) not in desig:
                row = [1] * k
                row[a] = 0
                row[b] = 0
                rt = tuple(row)
                rows.append(rt)
                rows.append(rt)
                pad_count += 1
    # Size 3
    for a in range(k):
        for b in range(a + 1, k):
            if (a, b) in desig:
                continue
            for c in range(b + 1, k):
                if (a, c) in desig or (b, c) in desig:
                    continue
                row = [1] * k
                row[a] = 0
                row[b] = 0
                row[c] = 0
                rt = tuple(row)
                rows.append(rt)
                rows.append(rt)
                pad_count += 1
    return rows, k, pad_count, len(desig), vars_sorted


# ---------------------------------------------------------------------------
# Stage 1: Hub-Row Benchmarks, Cubic Padding Bounds & PaddingFour Tightness
# ---------------------------------------------------------------------------

def run_stage_1_hub_and_padding(plant: int = 0) -> dict:
    data = json.loads(HUB_BENCH_PATH.read_text(encoding="utf-8"))
    benches = data["benchmarks"]
    require(len(benches) == 11, f"Expected 11 hub-row benchmarks, got {len(benches)}")

    cube_rows = [tuple(int(ch) for ch in f"{x:03b}") for x in range(8)]
    odd_rows = [
        (0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (0, 1, 1, 1),
        (1, 0, 0, 0), (1, 0, 1, 1), (1, 1, 0, 1), (1, 1, 1, 0),
    ]

    exact_checked_small = 0
    for b in benches:
        name = b["name"]
        clauses = b["clauses"]
        wf = all(len(cl) == 3 and len(set(cl)) == 3 for cl in clauses)
        require(wf == b["well_formed"], f"Well-formed mismatch on {name}")

        if not wf:
            require(b["branch"] == "malformed_odd_parity", f"Unexpected branch on {name}")
            require(b["rows"] == 8 and b["columns"] == 4, f"Unexpected malformed shape on {name}")
            require(has_strength(odd_rows, 4, 3), "OddParityArr failed strength-3 check")
            require(find_extending_column_exhaustive(odd_rows, 4, 3) is None, "OddParityArr unexpectedly extended")
            exact_checked_small += 1
            continue

        if len(clauses) == 0:
            require(b["branch"] == "empty_cube", f"Unexpected branch on {name}")
            require(b["rows"] == 8 and b["columns"] == 3, f"Unexpected empty cube shape on {name}")
            require(has_strength(cube_rows, 3, 3), "CubeArr failed strength-3 check")
            ext = find_extending_column_exhaustive(cube_rows, 3, 3)
            require(ext is not None and column_splits(cube_rows, 3, 2, ext), "CubeArr failed extension check")
            exact_checked_small += 1
            continue

        require(b["branch"] == "hub_array", f"Unexpected branch on {name}")
        dedup_m = len({frozenset(cl) for cl in clauses})
        active_n = len({v for cl in clauses for v in cl})
        k = 4 * dedup_m + 2
        desig = hub_designated_pairs(dedup_m)
        require(len(desig) == 6 * dedup_m + 1 == b["designated_pairs"], f"Designated pairs mismatch on {name}")

        # Exact padding count via fast graph counting AND direct enumeration for m <= 5
        p_cubic = (k**3 + 5 * k + 6) // 6
        require(6 * p_cubic == k**3 + 5 * k + 6, f"Exact div-6 failed at k={k}")
        r_cubic_off = (k**3 + 8 * k + 6) // 3
        require(3 * r_cubic_off == k**3 + 8 * k + 6, f"Exact div-3 failed at k={k}")
        r_cubic = active_n + r_cubic_off

        p_exact_formula = (32 * dedup_m**3 - 12 * dedup_m**2 + 16 * dedup_m + 9) // 3
        require(3 * p_exact_formula == 32 * dedup_m**3 - 12 * dedup_m**2 + 16 * dedup_m + 9, f"Exact P formula div-3 failed at m={dedup_m}")

        # Direct enumeration of independent subsets of size <= 3 for ALL 9 hub benchmarks (k <= 42 is fast!)
        indep_cnt = 1 + k
        for a_i in range(k):
            for b_i in range(a_i + 1, k):
                if (a_i, b_i) in desig:
                    continue
                indep_cnt += 1
                for c_i in range(b_i + 1, k):
                    if (a_i, c_i) not in desig and (b_i, c_i) not in desig:
                        indep_cnt += 1

        if plant == 6 and dedup_m == 1:
            indep_cnt -= 1  # NC6: falsely claim m=1 padding is 14
        require(indep_cnt == p_exact_formula == b["padding_sets"], f"Padding count mismatch on {name}: {indep_cnt} vs {p_exact_formula} vs {b['padding_sets']}")

        p_ub_check = (p_cubic - 10000) if (plant == 2 and dedup_m == 10) else p_cubic
        require(indep_cnt <= p_ub_check, f"Cubic padding UB violated on {name}: {indep_cnt} > {p_ub_check}")
        require(p_cubic == b["padding_cubic_ub"], f"Cubic padding UB field mismatch on {name}")

        r_exact = active_n + k + 2 * indep_cnt
        require(r_exact == b["rows"] and r_cubic == b["rows_cubic_ub"], f"Row count mismatch on {name}")
        require(r_exact <= r_cubic and 3 * r_exact <= 3 * active_n + k**3 + 8 * k + 6, f"Cubic row bound violated on {name}")

        sat, assign = solve_nae_3sat(clauses)
        if plant == 5 and name == "Fano plane":
            sat = True  # NC5: falsely claim Fano plane is NAE-satisfiable
        require(sat == b["source_satisfiable"] == b["extends"], f"NAE-3SAT verdict mismatch on {name}: got {sat}")

        # Full explicit hub-array construction + exhaustive strength-3 & extension verification for m <= 2
        if dedup_m <= 2:
            rows, k_built, p_built, d_built, v_list = build_hub_array(clauses)
            require(k_built == k and p_built == indep_cnt and d_built == len(desig) and len(rows) == r_exact, f"Hub build mismatch on {name}")
            require(has_strength(rows, k_built, 3), f"Exhaustive strength-3 check FAILED on {name}")
            if sat and assign is not None:
                side = [0, 1] + [0, 0, 1, 1] * dedup_m
                ext_col = (
                    [side[g] for g in range(k_built)]
                    + [assign[v] for v in v_list]
                    + [bit for _ in range(p_built) for bit in (0, 1)]
                )
                require(column_splits(rows, k_built, 2, ext_col), f"Constructed HubExtColour failed to split {name}")
            exact_checked_small += 1

    # Small-m arithmetic & strength-raising table (m = 1..6)
    tbl = data["small_m_table"]
    require(len(tbl) == 6, f"Expected 6 small_m_table entries, got {len(tbl)}")
    for row in tbl:
        m = int(row["m"])
        k = 4 * m + 2
        require(k == row["k"], f"k mismatch at m={m}")
        require(6 * m + 1 == row["designated_pairs"], f"desig mismatch at m={m}")
        p_ex = (32 * m**3 - 12 * m**2 + 16 * m + 9) // 3
        p_ub = (k**3 + 5 * k + 6) // 6
        r_off = (k**3 + 8 * k + 6) // 3
        raise4 = sum(math.comb(k, i) for i in range(5))
        require(24 * raise4 + 2 * k**3 == k**4 + 11 * k**2 + 14 * k + 24, f"Quartic raising identity failed at k={k}")
        require(
            p_ex == row["padding_exact"]
            and p_ub == row["padding_cubic_ub"]
            and r_off == row["rows_cubic_ub_offset"]
            and raise4 == row["raising_t3_to_t4_padding_sets"]
            and 2 * raise4 == row["raising_t3_to_t4_extra_rows"]
            and 2 * (k + 1) ** 4 == row["raising_t3_to_t4_poly_ub_extra_rows"],
            f"small_m_table mismatch at m={m}",
        )

    # PaddingFour tightness control at m = 4, k = 18
    p4 = data["padding_four_tightness_control"]
    m4, k4 = 4, 18
    desig4 = hub_designated_pairs(m4)
    slots = [(2 + 4 * j, 3 + 4 * j) for j in range(4)] + [(4 + 4 * j, 5 + 4 * j) for j in range(4)]
    seen_masks: set[frozenset[int]] = set()
    for chosen_slots in itertools.combinations(slots, 4):
        for picks in itertools.product((0, 1), repeat=4):
            s_mask = frozenset(chosen_slots[i][picks[i]] for i in range(4))
            require(len(s_mask) == 4, "PaddingFour mask did not have size 4")
            for a_i, b_i in itertools.combinations(sorted(s_mask), 2):
                require((a_i, b_i) not in desig4, f"PaddingFour mask hit designated pair {(a_i, b_i)}")
            seen_masks.add(s_mask)
    inj_lb = len(seen_masks)
    cubic_ub4 = (k4**3 + 5 * k4 + 6) // 6
    cubic_row4 = (k4**3 + 8 * k4 + 6) // 3
    require(
        inj_lb == 1120 == p4["injected_selections_lower_bound"]
        and cubic_ub4 == 988 == p4["unchanged_cubic_padding_ub"]
        and 18 + 2 * inj_lb == 2258 == p4["injected_row_lower_bound_n0"]
        and cubic_row4 == 1994 == p4["unchanged_cubic_row_ub_n0"],
        "PaddingFour tightness control constants mismatch",
    )
    if plant == 3:
        require(inj_lb <= cubic_ub4, f"NC3 planted PaddingFour cubic check rejected: {inj_lb} > {cubic_ub4}")
    else:
        require(inj_lb > cubic_ub4 and 18 + 2 * inj_lb > cubic_row4, "PaddingFour failed to beat cubic ceilings")

    return {
        "benchmarks": len(benches),
        "exact_small_arrays": exact_checked_small,
        "padding4_lb": inj_lb,
    }


# ---------------------------------------------------------------------------
# Stage 2: Small-Parameter Witnesses & Strength-2 Monotone Hypergraph Duality
# ---------------------------------------------------------------------------

def minimize_family(fam: list[frozenset[int]]) -> list[frozenset[int]]:
    uniq = sorted(set(fam), key=lambda s: (len(s), sorted(s)))
    out: list[frozenset[int]] = []
    for s in uniq:
        if not any(t < s for t in uniq):
            out.append(s)
    return out


def hits_family(fam: list[frozenset[int]], s: frozenset[int]) -> bool:
    return all(bool(s & e) for e in fam)


def is_min_hit_local(fam: list[frozenset[int]], s: frozenset[int]) -> bool:
    if not hits_family(fam, s):
        return False
    for v in s:
        if not any((e & s) == frozenset([v]) for e in fam):
            return False
    return True


def all_min_transversals(fam: list[frozenset[int]], n: int) -> set[frozenset[int]]:
    res: set[frozenset[int]] = set()
    for r in range(n + 1):
        for comb in itertools.combinations(range(n), r):
            s = frozenset(comb)
            if hits_family(fam, s):
                # Check minimality via BOTH subset test and local transversal test
                min_sub = not any(hits_family(fam, s - {v}) for v in s)
                min_loc = is_min_hit_local(fam, s)
                require(min_sub == min_loc, f"Local transversal test disagreed with subset minimality on {s}")
                if min_sub:
                    res.add(s)
    return res


def is_clutter(fam: list[frozenset[int]]) -> bool:
    if len(fam) != len(set(fam)):
        return False
    for i, a in enumerate(fam):
        for j, b in enumerate(fam):
            if i != j and a <= b:
                return False
    return True


def is_local_pair(G: list[frozenset[int]], H: list[frozenset[int]]) -> bool:
    if not G or not H:
        return False
    if not is_clutter(G) or not is_clutter(H):
        return False
    if any(len(a) == 0 for a in G) or any(len(b) == 0 for b in H):
        return False
    return all(is_min_hit_local(G, b) for b in H) and all(is_min_hit_local(H, a) for a in G)


def run_stage_2_witnesses_and_duality(plant: int = 0) -> dict:
    data = json.loads(WITNESSES_PATH.read_text(encoding="utf-8"))

    # 1. CA(12; 3, 6, 2) rep 7 non-extendible witness
    ca12 = data["ca12_t3_k6_nonextendible"]
    raw_txt = ("\n".join(ca12["rows"]) + "\n").encode("utf-8")
    require(sha256_bytes(raw_txt) == EXPECTED_CA12_RAW_SHA256 == ca12["raw_array_txt_sha256"], "CA(12;3,6,2) raw array SHA-256 mismatch")
    ca12_rows = [tuple(int(ch) for ch in row) for row in ca12["rows"]]
    require(len(ca12_rows) == 12 and all(len(r) == 6 for r in ca12_rows), "CA(12;3,6,2) shape mismatch")
    require(has_strength(ca12_rows, 6, 3), "CA(12;3,6,2) failed strength-3 check")
    ext12 = find_extending_column_exhaustive(ca12_rows, 6, 3)
    if plant == 1:
        require(ext12 is not None, "NC1 planted CA(12;3,6,2) extendibility rejected")
    else:
        require(ext12 is None and ca12["extends"] is False and ca12["total_candidate_columns_checked"] == 4096, "CA(12;3,6,2) unexpectedly extended")

    # 2. Fixed hub outputs & strength-4 parity controls
    fx = data["fixed_hub_outputs"]
    cube_rows = [tuple(int(ch) for ch in r) for r in fx["cube_8x3"]["rows"]]
    odd_rows = [tuple(int(ch) for ch in r) for r in fx["odd_parity_8x4"]["rows"]]
    require(has_strength(cube_rows, 3, 3) and find_extending_column_exhaustive(cube_rows, 3, 3) is not None, "Cube 8x3 control failed")
    require(has_strength(odd_rows, 4, 3) and find_extending_column_exhaustive(odd_rows, 4, 3) is None, "OddParity 8x4 control failed")

    s4 = data["strength_four_controls"]
    ep_rows = [tuple(int(ch) for ch in r) for r in s4["even_parity_16x5"]["rows"]]
    tiny_rows = [tuple(int(ch) for ch in r) for r in s4["tiny_identity_4x4"]["rows"]]
    require(has_strength(ep_rows, 5, 4) and find_extending_column_exhaustive(ep_rows, 5, 4) is None, "EvenParity 16x5 control failed")
    require(not has_strength(tiny_rows, 4, 4), "Tiny 4x4 control unexpectedly had strength 4")

    # 3. Strength-2 monotone hypergraph duality (8 cases: forward & reverse)
    cases = data["strength_two_duality_cases"]
    require(len(cases) == 8, f"Expected 8 strength-2 duality cases, got {len(cases)}")
    for c in cases:
        cname = c["name"]
        mode = c["mode"]
        if mode == "forward_array":
            rows = [tuple(int(ch) for ch in r) for r in c["rows"]]
            N, k = len(rows), len(rows[0])
            s2 = has_strength(rows, k, 2)
            ext2 = find_extending_column_exhaustive(rows, k, 2) is not None
            require(s2 == c["expected_strength_2"] and ext2 == c["expected_extends_2"], f"Forward array check failed on {cname}")

            # Anchor by flipping columns where row 0 is 1
            m = N - 1
            F_fam = [
                frozenset(r - 1 for r in range(1, N) if (rows[r][j] ^ rows[0][j]) == 1)
                for j in range(k)
            ]
            all_v = frozenset(range(m))
            G = minimize_family([f for f in F_fam] + [all_v - f for f in F_fam])
            raw_H = [f | {v} for f in F_fam for v in range(m) if v not in f]
            H = [b for b in minimize_family(raw_H) if is_min_hit_local(G, b)]
            require(len(G) <= 2 * k and len(H) <= k * m, f"Forward clutter size bound failed on {cname}")
            tr_G = all_min_transversals(G, m)
            nondual = (tr_G != set(H))
            require(nondual == ext2 == c["expected_nondual"], f"Forward duality mismatch on {cname}: nondual={nondual}, ext2={ext2}")
        elif mode == "reverse_clutters":
            n = int(c["n"])
            G = [frozenset(e) for e in c["G"]]
            H = [frozenset(e) for e in c["H"]]
            lp = is_local_pair(G, H)
            require(lp == c["expected_local_pair"], f"LocalPair mismatch on {cname}: got {lp}")
            tr_G = all_min_transversals(G, n)
            nondual = (tr_G != set(H))
            if plant == 4 and cname == "local_pair_nondual_3matching_6v":
                nondual = False  # NC4: flip LocalPair non-dual control verdict
            require(nondual == c["expected_nondual"], f"Reverse non-duality mismatch on {cname}")

            # Build totalized reverseTable
            if not lp:
                rev_rows = [(0, 0), (0, 1), (1, 0), (1, 1)]
                rev_k = 2
            else:
                # n + 3 rows (row 0 all zeros, rows 1..n vertices, n+1=y, n+2=z), 1 + |G| + |H| cols
                rev_k = 1 + len(G) + len(H)
                rev_rows = [tuple([0] * rev_k)]
                for v in range(n + 2):
                    r = [0] * rev_k
                    r[0] = 1 if v in (n, n + 1) else 0
                    for gi, a in enumerate(G):
                        r[1 + gi] = 1 if (v in a or v == n) else 0
                    for hi, b in enumerate(H):
                        r[1 + len(G) + hi] = 1 if (v in b or v == n + 1) else 0
                    rev_rows.append(tuple(r))
            require(4 <= len(rev_rows) <= n + 4 and 2 <= rev_k <= len(G) + len(H) + 2, f"Reverse table size bound failed on {cname}")
            require(has_strength(rev_rows, rev_k, 2), f"Reverse table failed strength-2 on {cname}")
            rev_ext = find_extending_column_exhaustive(rev_rows, rev_k, 2) is not None
            require(rev_ext == nondual == c["expected_extends_2"], f"Reverse extension equivalence failed on {cname}")
        else:
            raise VerificationError(f"Unknown duality case mode: {mode!r}")

    return {"ca12_checked": 4096, "duality_cases": len(cases)}


# ---------------------------------------------------------------------------
# Stage 3: Manuscript, README, Bridge & Lean Header Axiom Parity
# ---------------------------------------------------------------------------

def check_lean_header_axiom_parity(
    lean_src: str,
    expected_empty_count: int,
    expected_propext_count: int,
    expected_pq_count: int,
) -> None:
    m = re.search(r"/-(.*?)-/", lean_src, re.S)
    require(m is not None, "lean/CoveringArrayExtensionCertified.lean missing leading /- ... -/ header comment")
    header = m.group(1)
    require(
        bool(re.search(r"(?:zero|0)\s+`?Classical\.choice`?", header, re.I)),
        "lean/CoveringArrayExtensionCertified.lean header missing explicit zero Classical.choice statement",
    )
    if expected_pq_count > 0:
        require(
            not re.search(r"(?:zero|0)\s+`?Quot\.sound`?", header, re.I),
            "lean/CoveringArrayExtensionCertified.lean header falsely claims zero Quot.sound while "
            f"{expected_pq_count} target theorem(s) depend on [propext, Quot.sound]",
        )
        require(
            f"{expected_pq_count} targets `[propext, Quot.sound]`" in header
            and f"{expected_empty_count} targets `[]`" in header
            and f"{expected_propext_count} targets `[propext]`" in header,
            "lean/CoveringArrayExtensionCertified.lean header missing exact axiom breakdown "
            f"({expected_pq_count} [propext, Quot.sound], {expected_empty_count} [], {expected_propext_count} [propext])",
        )


def run_stage_3_parity(plant: int = 0) -> dict[str, str]:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    lean_src = (LEAN_DIR / "CoveringArrayExtensionCertified.lean").read_text(encoding="utf-8")

    if plant == 8:
        ms = ms.replace("1,120 > 988", "1,120 > 987", 1)
    elif plant == 9:
        lean_src = lean_src.replace(
            "Zero `Classical.choice`; 12 targets `[propext, Quot.sound]` (0 targets `[]`, 0 targets `[propext]`).",
            "Zero `Classical.choice`, zero `Quot.sound`.",
            1,
        )

    for label, txt in (("MANUSCRIPT.md", ms), ("README.md", rd)):
        for tok in (
            "4m + 2",
            "1,120",
            "988",
            "2,258",
            "1,994",
            "3,503",
            "7,043",
            "10,323",
            "20,693",
            "4,096",
            str(EXPECTED_LEAN_CONSTANTS),
            str(len(PINNED_LEAN_HELPER_DEF_SHA256)),
            EXPECTED_HUB_BENCH_SHA256,
            EXPECTED_WITNESSES_SHA256,
            EXPECTED_CA12_RAW_SHA256,
            "10.5281/zenodo.24574179",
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

    # Specifically verify every sharp PaddingFour inequality occurrence in MANUSCRIPT.md
    p4_pad_matches = re.findall(r"1,120\s*>\s*([0-9,]+)", ms)
    p4_row_matches = re.findall(r"2,258\s*>\s*([0-9,]+)", ms)
    require(
        bool(p4_pad_matches) and all(m == "988" for m in p4_pad_matches),
        f"MANUSCRIPT.md PaddingFour padding bound drift: {p4_pad_matches!r}",
    )
    require(
        bool(p4_row_matches) and all(m == "1,994" for m in p4_row_matches),
        f"MANUSCRIPT.md PaddingFour row bound drift: {p4_row_matches!r}",
    )

    ms_h1 = next((ln for ln in ms.splitlines() if ln.startswith("# ")), "")
    rd_h1 = next((ln for ln in rd.splitlines() if ln.startswith("# ")), "")
    require(bool(ms_h1) and ms_h1 == rd_h1, f"H1 title mismatch between MANUSCRIPT.md and README.md: {ms_h1!r} vs {rd_h1!r}")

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
    require(
        n_empty == 0 and n_propext == 0 and n_pq == 12,
        f"Bridge axiom breakdown mismatch: []={n_empty}, [propext]={n_propext}, [propext, Quot.sound]={n_pq}",
    )
    check_lean_header_axiom_parity(lean_src, n_empty, n_propext, n_pq)
    return bridge_axioms


# ---------------------------------------------------------------------------
# Stage 4: Planted Python Negative Controls (Isolated `python -O -I`)
# ---------------------------------------------------------------------------

def run_stage_4_planted_python() -> int:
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
# Stage 5: Standalone Zero-Mathlib Lean 4.34.1 Kernel Replay (B3+ & B4+)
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
    print(f"  [Stage 5 Lean] LEAN_VERSION_OK ({ver_str} | sha256={lean_sha[:16]}...)")

    with tempfile.TemporaryDirectory(prefix="gcy_ca_ext_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in (
            "CoveringArrayExtensionCertified.lean",
            "CoveringArrayExtensionCertified_planted_fail.lean",
            "CheckReplay.lean",
        ):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = build_lean_env(lean_bin, tmp)

        comp = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "CoveringArrayExtensionCertified.olean"),
                str(tmp / "CoveringArrayExtensionCertified.lean"),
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
        print("  [Stage 5 Lean] LEAN_COMPILE_OK (0 errors, 0 warnings)")

        rep = subprocess.run(
            [
                lean_bin, "--run", str(tmp / "CheckReplay.lean"),
                "--emit-canonical", "CoveringArrayExtensionCertified", *LEAN_TARGETS,
            ],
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
        require(
            empty_cnt == 0 and propext_cnt == 0 and pq_cnt == 12,
            f"Unexpected axiom breakdown: []={empty_cnt}, [propext]={propext_cnt}, [propext, Quot.sound]={pq_cnt}",
        )
        check_lean_header_axiom_parity(
            (LEAN_DIR / "CoveringArrayExtensionCertified.lean").read_text(encoding="utf-8"),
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
            f"  [Stage 5 Lean] {rl} (12 axioms=[propext, Quot.sound], "
            f"bridge axiom cross-check 12/12 OK, Python SHA-256 cross-check 12+{len(PINNED_LEAN_HELPER_DEF_SHA256)}/"
            f"{12 + len(PINNED_LEAN_HELPER_DEF_SHA256)} OK)"
        )

        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "CoveringArrayExtensionCertified_planted_fail.lean")],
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
        print(f"  [Stage 5 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK (6/6 standalone controls refuted, exit={plant_proc.returncode})")


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert pure-Python stdlib + Lean 4.34.1 offline verifier for gcy-p71-covering-array-extension-v1."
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
            elif p in (2, 3, 5, 6):
                run_stage_1_hub_and_padding(plant=p)
            elif p in (1, 4):
                run_stage_2_witnesses_and_duality(plant=p)
            elif p in (8, 9):
                run_stage_3_parity(plant=p)
            else:
                raise VerificationError(f"Unknown planted control id: {p}")
            sys.stderr.write(f"ERROR: Planted control NC{p} unexpectedly succeeded\n")
            return 2

        require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p71-covering-array-extension-v1 ({mode}, exact-stdlib=True)")

        ts = time.perf_counter()
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256(plant=0)
        dt0 = time.perf_counter() - ts
        print(
            f"  [Stage 0 Integrity] PASS ({dt0:.2f}s): AST_ASSERTS=0 | exact {len(EXPECTED_FILES)} files & "
            f"{len(EXPECTED_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed} sealed) | 2/2 data JSON hashes pinned"
        )

        if not args.only_lean:
            ts = time.perf_counter()
            s1 = run_stage_1_hub_and_padding(plant=0)
            dt1 = time.perf_counter() - ts
            print(
                f"  [Stage 1 Hub-Row & Cubic Padding] PASS ({dt1:.2f}s): {s1['benchmarks']}/11 benchmarks & exact P_exact(m) OK | "
                f"{s1['exact_small_arrays']} full arrays verified | m=1..6 raising table OK | "
                f"PaddingFour m=4,k=18 counterexample ({s1['padding4_lb']} > 988, 2258 > 1994) OK"
            )

            ts = time.perf_counter()
            s2 = run_stage_2_witnesses_and_duality(plant=0)
            dt2 = time.perf_counter() - ts
            print(
                f"  [Stage 2 Witnesses & Strength-2 Duality] PASS ({dt2:.2f}s): CA(12;3,6,2) strength-3 & {s2['ca12_checked']:,}/4,096 cols 0 ext OK | "
                f"Cube/OddParity/EvenParity16x5/Tiny4x4 OK | {s2['duality_cases']}/8 forward+reverse duality & LocalPair controls OK"
            )

        ts = time.perf_counter()
        bridge_axioms = run_stage_3_parity(plant=0)
        dt3 = time.perf_counter() - ts
        print(
            f"  [Stage 3 Parity] PASS ({dt3:.2f}s): Computed <-> Lean header & axioms <-> MANUSCRIPT.md <-> README.md exact parity "
            f"({len(bridge_axioms)}/12 bridge axioms parsed)"
        )

        n_planted = 0
        if not args.only_lean and not args.skip_planted:
            ts = time.perf_counter()
            n_planted = run_stage_4_planted_python()
            dt4 = time.perf_counter() - ts
            print(
                f"  [Stage 4 Planted Python] PASS ({dt4:.2f}s): {n_planted}/{n_planted} isolated "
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
        dt5 = time.perf_counter() - ts
        print(
            f"ALL_BUNDLE_CHECKS_PASSED (exact_stdlib=1 planted_python={n_planted} planted_lean=6 "
            f"lean_sec={dt5:.2f}s elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
