#!/usr/bin/env python3
"""
Standalone, zero-assert, pure-Python-stdlib offline verifier for gcy-ens-count3-v1 (GCY-2).

Enforces:
  Stage 0: Zero Python AST assert statements, exact 14-file / 2-directory manifest, zero symlinks,
           13/13 SHA256SUMS.txt verification, lean/lean-toolchain check, and pinned Lean file SHA-256s.
  Stage 1: From-scratch exact integer and packed-bitset F_2 recomputation of Modules 1, 3, 4, and 2:
           - Module 1: Step-r binomial exhaustive check (r=1..6, s=r..30), exact ceilings (11,48,97,144),
             and sparse cubic RREF (s=14, R3=20 -> dual4 = 1171/1471).
           - Module 3: All-rank symplectic annihilators (t=1..4), dummy-variable lifts (19 vs 7,
             60 vs 36), Arf-1 (t=3), and composite disjoint NAND_2 / OR_2 exact RREF.
           - Module 4: Exhaustive Reed-Muller check across s=1..4 (65,808 nonzero functions; 65,535 at s=4),
             300 random low-degree checks across s=10 and s=12, and illustrative Seam-1B parameter arithmetic
             (s'=56, d'=2, r_1B=10 => M_1B >= 256; d_NS >= 4 computed from 1 not in I_3, Seam-1B placement
             12 > d_NS conditional on d_NS < 12).
           - Module 2: Matching-complex loose-triangle Euler law (exact integer multiplication, no // 3)
             and exact F_2 RREF across linear vertex-degree-6-regular (c=2, 6 sizes) and vertex-degree-9-regular
             (c=3, 5 sizes + n=26 60k-step SA search T3: 846 -> 785) + exact Goodman floor 702.
  Stage 2: Hardened structured section & table parity across MANUSCRIPT.md and README.md.
  Stage 3: 15/15 real-path built-in planted Python mutation controls exercising actual verifier routines.
  Stage 4: Live standalone zero-Mathlib Lean 4.34.1 check inside tempfile.TemporaryDirectory() (0 writes
           inside bundle; skippable via --skip-lean): fail-closed --lean / LEAN_BIN with explicit
           `lean --version` exact semantic version regex (== 4.34.1) and printed binary path + SHA-256,
           PATH prepend + LEAN_SYSROOT, -DwarningAsError=true compile of
           ENSCount3.lean and 5/5 paired true twins (ENSCount3_planted_twins_ok.lean), trustLevel = 0
           kernel replay via CheckReplay.lean --emit-canonical (799 constants, 0 Classical.choice across
           all local declarations, exact == axiom sets on 6/6 targets, independent Python SHA-256
           cross-check of 6/6 target types and 112/112 transitive local helper definitions), and
           5/5 planted Lean negative controls refuted with exact expected decide/rfl kernel diagnostics.

Cryptographic Integrity Note: The published archive SHA-256 digest is the root cryptographic integrity
anchor (since anyone editing a local unpacked copy could also edit scripts/verify_bundle.py), while the
verifier's manifest, pinned Lean file hashes, B3+ kernel hashes, and structured parity checks guard
against accidental drift.

Author: Sonny
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import math
import os
import random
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

ROOT = Path(__file__).resolve().parent.parent
EXPECTED_LEAN_VERSION = "4.34.1"
LEAN_VERSION_RX = re.compile(r"^Lean\s*\(version\s+([0-9]+\.[0-9]+\.[0-9]+(?:[-+][0-9A-Za-z.-]+)?)(?:,|\))")
EXPECTED_TOOLCHAIN_LINE = "leanprover/lean4:v4.34.1"

EXPECTED_PAYLOAD = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "lean/CheckReplay.lean",
    "lean/ENSCount3.lean",
    "lean/ENSCount3_planted_fail_1.lean",
    "lean/ENSCount3_planted_fail_2.lean",
    "lean/ENSCount3_planted_fail_3.lean",
    "lean/ENSCount3_planted_fail_4.lean",
    "lean/ENSCount3_planted_fail_5.lean",
    "lean/ENSCount3_planted_twins_ok.lean",
    "lean/lean-toolchain",
    "scripts/verify_bundle.py",
])
EXPECTED_ALL = sorted(EXPECTED_PAYLOAD + ["SHA256SUMS.txt"])
EXPECTED_DIRS = ["lean", "scripts"]

EXPECTED_LEAN_CONSTANTS = 799

PINNED_LEAN_FILE_SHA256 = {
    "lean/CheckReplay.lean": "ee7bf9b8dd94639cabb403d7b1ffdb3c22b55d6d0a9cd690fa81ce79b82fd223",
    "lean/ENSCount3.lean": "e4f5383e304ca100d912b66a2517b5234f3a3d9b1a21003155bf667a87a45929",
    "lean/ENSCount3_planted_fail_1.lean": "0e4a8863674b3f4c24fde4f2090359e60e762eb313d459e08385b9b8f7a9f29b",
    "lean/ENSCount3_planted_fail_2.lean": "46d355a32c6d66f1f4a854e3ff5baee322f3f74c13d7c90113d95111657ed279",
    "lean/ENSCount3_planted_fail_3.lean": "9e3a37d313ebd8e6b47ca4e92cb54b525df2f6a7cea408f71f86cbfc3eb17334",
    "lean/ENSCount3_planted_fail_4.lean": "c8e4c9cdbddc771064f2e1c18d873483adf122b5534cf4061bc1862ce6d6b3c3",
    "lean/ENSCount3_planted_fail_5.lean": "5b183f715ff7019be10b7f2e7defd40749a3389bf7f1075598d0d2c1bb72346f",
    "lean/ENSCount3_planted_twins_ok.lean": "06195a59372bddd5ec1c48746a1b9670901da80cf7a78d1cc5247ac4480f3326",
    "lean/lean-toolchain": "d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b",
}

LEAN_TARGETS = [
    "ENSCount3.theorem1_all_arity_step_r_mixed_degree_and_decay_nogo",
    "ENSCount3.theorem2_matching_complex_koszul_and_triangle_euler_law",
    "ENSCount3.theorem3_symplectic_nonfactorable_annihilators_ai_and_composite_additivity",
    "ENSCount3.theorem4_constructive_reed_muller_seam1b_and_recursion",
    "ENSCount3.theorem4_zero_axiom_seam1b_arithmetic_and_recursion",
    "ENSCount3.theorem4_zero_axiom_finite_witness_ledger",
]

PINNED_LEAN_TARGET_EXACT_AXIOMS = {
    "ENSCount3.theorem1_all_arity_step_r_mixed_degree_and_decay_nogo": {"Quot.sound", "propext"},
    "ENSCount3.theorem2_matching_complex_koszul_and_triangle_euler_law": {"Quot.sound", "propext"},
    "ENSCount3.theorem3_symplectic_nonfactorable_annihilators_ai_and_composite_additivity": {"Quot.sound", "propext"},
    "ENSCount3.theorem4_constructive_reed_muller_seam1b_and_recursion": {"propext"},
    "ENSCount3.theorem4_zero_axiom_seam1b_arithmetic_and_recursion": set(),
    "ENSCount3.theorem4_zero_axiom_finite_witness_ledger": set(),
}

PINNED_LEAN_TARGET_TYPE_SHA256 = {
    "ENSCount3.theorem1_all_arity_step_r_mixed_degree_and_decay_nogo":
        "d7fff9ba852aa32be0d04473070585251ad7dedef9f98c29717d837ff20869a3",
    "ENSCount3.theorem2_matching_complex_koszul_and_triangle_euler_law":
        "1e6f114049229666525de66614e6960edbb07a47e2f46bc9bcdeef21ae0dcdde",
    "ENSCount3.theorem3_symplectic_nonfactorable_annihilators_ai_and_composite_additivity":
        "6c8699065611ad7a5f3474c8be42e9be976bd66d5b400f1c4a1db817f670579c",
    "ENSCount3.theorem4_constructive_reed_muller_seam1b_and_recursion":
        "c6f43219d95a8a56436ea8da7292cfce535d5c0e1a97d37be66b114ec7ef69ba",
    "ENSCount3.theorem4_zero_axiom_seam1b_arithmetic_and_recursion":
        "8fcc96902321fb42ac722aa4b5cde3b7092eb43abdb1057e762566d2d33c3da1",
    "ENSCount3.theorem4_zero_axiom_finite_witness_ledger":
        "9c3e947bfa344d90524025665c6db41daf186f791cd65628cff7fffcb3654985",
}

PINNED_LEAN_HELPER_DEF_SHA256 = {
    "ENSCount3.BoolPoly":
        "43405833fe9c44b53234b499763870efc62348841c69b7691a3cb4d61b3516bf",
    "ENSCount3.BoolPoly.below":
        "200fb0af4dbb1525792748fdd1d9077419d8a0c53e6933781d770890aa4e7ae7",
    "ENSCount3.BoolPoly.brecOn":
        "2d6135f936933be29ad41b0eaa9c7ee667af1ba902d75dc5ba07858978d9edaf",
    "ENSCount3.BoolPoly.brecOn.go":
        "0f4885656c442f6de4b0b1b4ec7335a42df485efa3a21e3bf457904db4a51ef7",
    "ENSCount3.BoolPoly.casesOn":
        "2670355429c17b098ddcf27f8c823298a5359ce62fce647ad3485bc51abb12bf",
    "ENSCount3.BoolPoly.const":
        "30056c455ba50e368d6d4320dc94110d089c7348e9ae778742670e24041ebad6",
    "ENSCount3.BoolPoly.rec":
        "c4226e20ffa2cb5f790bb644186cec49d9bb2f53376126a0af4f4070be91b036",
    "ENSCount3.BoolPoly.split":
        "e237718f1ca061ea3c46d7a0ceef890a526f58e35e30865d8594a183772fab52",
    "ENSCount3.GenPoly":
        "55a8b3c570953d43349a015382bb3043e3cd8216d89688b16b4e640caa0f22dd",
    "ENSCount3.GenPoly.base":
        "e485a02d5d2f2c5ab48e309bedea8b11e5c13ad723700d7c178f7315e8b0bc3a",
    "ENSCount3.GenPoly.below":
        "6db733d0911c56980c29cab940f1f44a9506335a4d5e16848bc0420a99ccf801",
    "ENSCount3.GenPoly.brecOn":
        "ffc1ffc4ad719207048de65a5ebbff829dbf6c3db72e07ab69d72da3d91f2f03",
    "ENSCount3.GenPoly.brecOn.go":
        "9ea7f65883149b91454bc07b20bba4e955efdb06575579416c223f322bd12073",
    "ENSCount3.GenPoly.casesOn":
        "ae72cfd0a2abda66bbfffa9efc1b92655f57accbe3ac9de7f94fecb5a9c0c1aa",
    "ENSCount3.GenPoly.rec":
        "6de7c4c5b55ca96064a62941549b5e1b29bf17f3c7f1b3101a4064aa8198f7fd",
    "ENSCount3.GenPoly.split":
        "3474de0699aeadbb7a88bab62262168b5f296f2a4f0ca7e3b0f0b7adf42060ee",
    "ENSCount3.HasF2Dim":
        "f49864d8f1bb634cf5b0a0b46a565794036e515bd68e2fbe32c04f3aaf43a075",
    "ENSCount3.VecBool":
        "fb6a270ba3e789716d0e5e5eca3f890e64b96b249ff20de4b57549b6d9afe1cf",
    "ENSCount3.VecBool.below":
        "1c30f72ccf08eb3dbc973777238ecf9af9a823e205e0ada4e637fd63d8e9d4aa",
    "ENSCount3.VecBool.brecOn":
        "b5e5fa8ffe22abfe8d8b6fba81351d435840b44a966fd55da2410728bec4e8d2",
    "ENSCount3.VecBool.brecOn.go":
        "0d6673cea18b629db6de5be774ec35fc718c7ed238785d135417a833b9a84023",
    "ENSCount3.VecBool.casesOn":
        "93023ce63aac86f4c9214f3d4f7a8c4714be626c0c2cf7a88b34204bc4d89233",
    "ENSCount3.VecBool.cons":
        "208c2767d665525e69b269a2eea8300b9aaf367ecd953daf333e3744139773a5",
    "ENSCount3.VecBool.nil":
        "c043bc5258493269e020787f2adedbc45c7e6398f0a6fe0507dde68707542bd3",
    "ENSCount3.VecBool.rec":
        "9c9130e480b687107de7b4e93971f9a323d5d1e28f744b69f8cbc1d8c8b2de24",
    "ENSCount3.addPoly":
        "92db30d0cd16119f6a9ba32dd29a81ecb5f7b76ffaa9e109d2e0d8d541b9f8f1",
    "ENSCount3.addPoly._f":
        "6f237c0d6e88c49a787774dd33b49a5f08f54ecba5f844ad14ab6bca37ba784a",
    "ENSCount3.addPoly.match_1":
        "518a3d6e1cdbc24c1133a4cd48227485bdd24f60e4870c37ce5d9824ac00c152",
    "ENSCount3.altBinomSum":
        "13786e442d5f09cde80af6aed1d0c4104b366790523554926d5bbc3250ae9386",
    "ENSCount3.altBinomSum._f":
        "35a40a527f197c7e3ee84526788aa74dbe044334150090ab365caaf06d6f8be7",
    "ENSCount3.altSign":
        "58c32863181b010749606eb80b69b3abbd0b7e3ebe27225ddf7f523b7b16efa1",
    "ENSCount3.altSign._f":
        "63d38606410d208a75383fcda20e84b84d7ca507b41686482991687be8f3528a",
    "ENSCount3.andEdgeList":
        "973ec3e0d5f52ac71b502b2ae1ed4d23c19d1c78ef80eaaf026d01d6cb47c6d3",
    "ENSCount3.andEdgeList._f":
        "fc6b1eeb81c4fd9bf23cae249239803d5779ec6e8a2e770d3d2af4bb6766ef86",
    "ENSCount3.andEdgeList.match_1":
        "bbeabc559389bfbab95f22cd380e6fbd9c96b76fab0ad4b99fc071134c3f3dfa",
    "ENSCount3.annEvenDim":
        "fa18dfd7741ef312fac21f9a0db640878117d20b140993ebe4c0464ca48559b7",
    "ENSCount3.annEvenDim._f":
        "183f9dfd9434a4ecb484533f2540020b83aaf949f3a74c45e4782fa88878e2f7",
    "ENSCount3.annEvenDim.match_1":
        "fed848c1c1198551576fcef9219eb3e78bce3b5e380637a3cfe5403ab758ce5f",
    "ENSCount3.annOddDim":
        "36bd02e79c354580a3cdfdb9c6690a6f5795b49e63b90008447a6861de459683",
    "ENSCount3.annOddDim._f":
        "9c2f785bc928dd2dcfeeccab956c274666afb5cf111e953b8d1732551fd81226",
    "ENSCount3.arf1Poly":
        "a9608e89405c77c6c1dbcfba2088d5e8f65d7e696f7074b43e4f0163b0630903",
    "ENSCount3.choose":
        "66cf6162c43e2c6fd4674d5bfbfe47667690ab1b270812f099934f2fd93a03b2",
    "ENSCount3.choose._f":
        "9332e3a44d742a97c4c39f379ca9459237e09efb84a664d73db90248e2a303e2",
    "ENSCount3.choose.match_1":
        "479dce209abb69257d42a6e85f59322f0833aeff9fe402e55c342fa390aa54a1",
    "ENSCount3.dummyLift":
        "cc02933456d2fb1fa7188711f3a56abca2201b26bd004cc3d10816a8c709fcf5",
    "ENSCount3.dummyLift._f":
        "c400036c81be65c3ef19f6e260d1ef3ef527d33d2cbf56b5b231726a58b40f43",
    "ENSCount3.evalBoolPoly":
        "cb1ef4c8b15fc265bb63f09b7b4a9beabdccfa5aaefbf6e09f2add3f0f9c4a2f",
    "ENSCount3.evalBoolPoly._f":
        "6ef13d8277e606839a1da3575e831f3bf3f139643bfa36be6c75a2027f4e02fa",
    "ENSCount3.evalBoolPoly.match_1":
        "356c5f6787a0f3ae677f40c0819d34236f649f61acec33903576aa0665ecdf1f",
    "ENSCount3.fallFact":
        "08952ddf4e5e60b13f5a1cfdc6c7a970ce33b5c38c51a2a575f9d897cdc3201e",
    "ENSCount3.fallFact._f":
        "a895cb4afeec501098a72bde67180d4997cb2f12721e7d69996a3d01d7772582",
    "ENSCount3.finiteWitnessLedger":
        "1af835104fc58a70378269f6783bb1de9136464b422f1e543255dcf2b7a87c01",
    "ENSCount3.flipLeadPair":
        "7654b4b59fc42fc5c49519749da4e90df5614c079943aee21327c00a84eeca9d",
    "ENSCount3.flipLeadPair.match_1":
        "d6933d22badcda171468efeb1e1b88dd1e7ebd7a654d83325188b51555d7b836",
    "ENSCount3.genIsZero":
        "70f03a0be395d5e91d231e292c47b8071d67bcb98713fa3285e2163ca9b4141f",
    "ENSCount3.genIsZero._f":
        "ed83a60210e7407b21f399da58a915fa2814b85cb2aa7581f00f6be88532c18f",
    "ENSCount3.genIsZero.match_1":
        "b1f5d2c2f208a56aab1e557f2fedba1a15cd866e994c5da380c07169a3c818a4",
    "ENSCount3.genTotalDeg":
        "000cf5891edf3377b42d1615c02ebb5d7083d6599708884cdfe293635d9742bb",
    "ENSCount3.genTotalDeg._f":
        "fc8b2ee3188fc49f716dc2978a8f1a56e84844d5232fff9842220942a28535f0",
    "ENSCount3.isZero":
        "d4fbf4c4708356d0b2efb9d48750d9f6e0e9c7996f02d43ceb306510eb124320",
    "ENSCount3.isZero._f":
        "e74cb126362da68c933621e2c44eeb9826a11172bdddf31cadf56bcaeeb535a0",
    "ENSCount3.isZero.match_1":
        "1d152efeb192ca7d76a097c4be1c3bd081d4ac095e57805f81aedb7732d5bb81",
    "ENSCount3.liftDummy":
        "493190a45068f071cef5a2d516e751b1ef2d76cfbcf06583e8c4285ccb28ef3a",
    "ENSCount3.liftDummy._f":
        "a0ccd2bf3afa87da4338a7956462a96282200a44f1cc395eea593f140c05ea10",
    "ENSCount3.liftDummy.match_1":
        "a56cf1d99cacd3ebfaf3cc88c2d06c04103a0ec81e75d329d1c0772e28eac551",
    "ENSCount3.maxNat":
        "6248940475e7dce17521d7d0c3fae895373c703bfa1a7e6267d997cf2a5e828a",
    "ENSCount3.maxNat._f":
        "d37b0945563f8990406050299a8a19f918ff55fc179ee39c97e42e78cb5625b4",
    "ENSCount3.maxNat.match_1":
        "b576989ce7ee73b349dd3e2d41073f8bebb58e757b26085c485c00280f319296",
    "ENSCount3.minWeightWitnessPoly":
        "9f29a81a44d3ea13224b639dc3f43a7b7c5d3f0e0fcf472f4bf9d7aec316e657",
    "ENSCount3.minWeightWitnessPoly._f":
        "28a1fc4615bddef5de2d5cc792ed957a6a7d20098551179024f41f65c128c5af",
    "ENSCount3.monDim":
        "5fddad09c2405df2adf3414c412de29ff9b23022740eacafe583b0a171e613b5",
    "ENSCount3.monDim._f":
        "d58708b2f2f068778d1e6bc4a07c85c196e61764057f5f2eb05902aa5a344dfe",
    "ENSCount3.monDim.match_1":
        "165f05b032c6e65e74f9675d12325dfe7e9cfb8c4350156935a30f2ae459cc94",
    "ENSCount3.mulPoly":
        "cfdbacb7dd460eedcc2abce950d489c7521d72b322a52f2803ff163fd2856327",
    "ENSCount3.mulPoly._f":
        "53910bcec3a198ae1a46e19f347781dc08793a6ce9b49d7600fd46a9c0f56f9c",
    "ENSCount3.oddSympPoly":
        "0f2eec45f646518f8f92264614a9b90791e2f0cc663ca88fc313aed4facc9a84",
    "ENSCount3.onePoly":
        "b4d8f8ab4dfb717ef7f55b8716325a7ca668257a4052d747c9382b91b5463a22",
    "ENSCount3.onePoly._f":
        "505e07460cccaac0119e73663059ca8dc734b34ae62c1e4015d0ec2d5bfc6ecb",
    "ENSCount3.polyDeg":
        "ebc424878bc5a2f8896e66e6ff8b190082086fed7827003006d6156b4855d29b",
    "ENSCount3.polyDeg._f":
        "f6760c5f2a73f7c4000b648263ccae28b76c272dbf673f7deae211f14abe6762",
    "ENSCount3.polyWt":
        "cff40e333b2beabc61b6b079c4315ff7676239670599b654a2986dca759dd473",
    "ENSCount3.polyWt._f":
        "f04ddd4d11914bc5c7b698754a00c25af646a58bd073d56fd2a225b0309108e9",
    "ENSCount3.polyWt.match_1":
        "383ce21d46cd2d9da0fd4ae959196b3259b8c652bed4e5d60fa6274d50fc9f8b",
    "ENSCount3.pow2":
        "03b22f7421240110875bfb98ab946ae754c6ed74e835c7c13b8cb882c4b1944a",
    "ENSCount3.pow2._f":
        "1794896c8c73889dc0856570a5b7d92435cfb4e3e2715254f8845578deecb32c",
    "ENSCount3.pow2.match_1":
        "436f81191c02c7f032d2935809de2c7b37cb0ce30aea9c7f128352c41d63a018",
    "ENSCount3.powNat":
        "4d6b14e1c03c7621ea192c70531439765496f16b33b3dfe018a9f9440368fe58",
    "ENSCount3.powNat._f":
        "4dabec75d4aa6848e5582456b05cc713d10e628a2f5f202419f67efa8a9a7765",
    "ENSCount3.slice1":
        "74abae43ad2a6ac57e649125cd65a45a6d7cd90aeaac23abd6143971a744ffa9",
    "ENSCount3.slice1._f":
        "52dd18186d489c5011d029bd9ea1777f3a6822bc6b5e751ba3a6fce287ffff84",
    "ENSCount3.slice1.match_1":
        "306429e7021b65c6e3e38b2d492b3fe1e5e433d494aaa04c9c6ce632bc034599",
    "ENSCount3.slice2":
        "a743b9ae7b1b6ecd1fd49a4f20bda06c8f4809f96e8735223cdd6c4dbef7af96",
    "ENSCount3.slice2._f":
        "c48fb3673320e408d419ddef1d1b1937d4dedadad8184e9a03e2d687ff18c61c",
    "ENSCount3.starSumEval":
        "d96c39d888b997c4ae6b1b4a76250f5ed271137289ddc7fd061e60e0974e07a3",
    "ENSCount3.sumStrataCodim":
        "65b3f7f805d34dee49b3ada1226f8c3ff06804125d215eeab7dd01930ebf0b26",
    "ENSCount3.sumStrataCodim._f":
        "ffa09a77f2583291feeb1c3b82ba4f0086ce0b8322c8c154261c76c15f4bd0b0",
    "ENSCount3.sumStrataCodim.match_1":
        "0a8ef240baefedf56387ae6c3aeffef99d9b48969b64ad352a073bae2aebc89d",
    "ENSCount3.sumStrataWeights":
        "c316d85fef389ddaa371463db7677aab7f674886180edccad126d9c0843e8d9b",
    "ENSCount3.sumStrataWeights._f":
        "f0c44b85dbbb4104f86c780d0a516bebdf296d6038ec1ca3cb21bc8ea845b7cc",
    "ENSCount3.sympPoly":
        "b41e791ac8725d96870de9fcd72cf4c8a7a282e42b0289f9fc7db99fd1f5b146",
    "ENSCount3.sympPoly._f":
        "99d9aaf106aefabb8db9e4874dfed036b4584c0087eaea05b97e84812ab2dcb6",
    "ENSCount3.twoT":
        "6fabc2f5a33d25546489d5d464ff6fc0e2800a79703530294f59e94e5eeaf96b",
    "ENSCount3.twoT._f":
        "e7dd6fc9a2a75a5a67c70106ab84b2d70e6baccb5d94e246e5d88abcaeb716f9",
    "ENSCount3.vecAdd":
        "a2632a8949680e617d1f0a1287038623c635237df99d08cde53e97cbcb20a9c3",
    "ENSCount3.vecAdd._f":
        "5f2fede3d55078a26a667ce93c860903b8fcd2001d860a2cf1d7ce2554b095bf",
    "ENSCount3.vecAdd.match_1":
        "697975780c5fc5d2ac27fcb7fb0bdc5bfee4ab0c262b639f715855d770714aee",
    "ENSCount3.vertexAxiomEval":
        "d87310ceb0d8f85ba35e3756af959b90edc1d75ad3ffdbcac55cdbc373374cf3",
    "ENSCount3.xorBoolList":
        "274705d195f14ef94d4d240656304472e38aaa7bc5a120da61de218240670568",
    "ENSCount3.xorBoolList._f":
        "7414af6d0ee846dd1b5493a847f4ea8e257b63de235db7473cf67fc82c56b74c",
    "ENSCount3.xorBoolList.match_1":
        "35346980abbe4c066b21a5f26dbf9fcb5394a78c1ac069d9ddb7d9fdd4297f86",
    "ENSCount3.zeroPoly":
        "cc66a18965bd15457b6c924a8cf2c1b78024571fa1303c509fefaa9a42174f75",
    "ENSCount3.zeroPoly._f":
        "3ec68d9b8f1582797e6f76a4d9d6616abddfc3fc1894dda6599b96d0f19d4001",
}

PLANTED_LEAN_EXPECTED_ERRORS = [
    (
        "ENSCount3_planted_fail_1.lean",
        ["Tactic `decide` proved that the proposition", "is false"],
    ),
    (
        "ENSCount3_planted_fail_2.lean",
        ["Tactic `decide` proved that the proposition", "is false"],
    ),
    (
        "ENSCount3_planted_fail_3.lean",
        ["Tactic `rfl` failed", "is not definitionally equal to"],
    ),
    (
        "ENSCount3_planted_fail_4.lean",
        ["Tactic `rfl` failed", "is not definitionally equal to"],
    ),
    (
        "ENSCount3_planted_fail_5.lean",
        ["Tactic `decide` proved that the proposition", "is false"],
    ),
]

LEAN_ESCAPE_RX = re.compile(
    r"\bsorry\b|\badmit\b|native_decide|ofReduceBool|implemented_by|@\[extern|\baxiom\b|\bunsafe\b"
)

FORBIDDEN_PROSE_PATTERNS = [
    re.compile(r"\bunconditional(?:ly)?\b[^\n]{0,80}(?:Seam[- ]?1B|gate\s+lower\s+bound|M_?\{?1B)", re.I),
    re.compile(r"(?:Seam[- ]?1B|M_?\{?1B|2\^\\Delta)[^\n]{0,80}\bunconditional(?:ly)?\b", re.I),
    re.compile(r"\bWoods\b"),
    re.compile(r"(?<![3-])\bc-regular\b", re.I),
    re.compile(r"completely\s+bypasses", re.I),
    re.compile(r"completely\s+explaining", re.I),
    re.compile(r"\bsettling\b|\bsettles\b", re.I),
    re.compile(r"\bsharp\b", re.I),
    re.compile(r"\bDIAGNOSED\b"),
    re.compile(r"PVNPWave2|gcy-pvnp|eeb0f113d982d231", re.I),
    re.compile(r"\b(?:solved|novel|breakthrough)\b", re.I),
    re.compile(r"d_\{?\\mathrm\{NS\}\}?\s*=\s*4\b|\bd_NS\s*=\s*4\b", re.I),
    re.compile(r"gcy-ens-count3-v1-rc\d+\.zip|-rc\d+\b", re.I),
]


class VerificationError(RuntimeError):
    """Explicit runtime verification failure (never stripped under python -O)."""


def fail(msg: str) -> None:
    raise VerificationError(msg)


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# =============================================================================
# STAGE 0: ZERO-ASSERT AST CHECK, DISK MANIFEST, SHA256SUMS, & PINNED LEAN FILES
# =============================================================================

def verify_self_no_asserts() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    n_asserts = sum(isinstance(node, ast.Assert) for node in ast.walk(tree))
    check(n_asserts == 0, f"Forbidden Python assert statements in verifier: {n_asserts}")


def verify_manifest_and_hashes() -> None:
    disk_dirs: list[str] = []
    disk_files: list[str] = []
    for p in sorted(ROOT.rglob("*")):
        rel = p.relative_to(ROOT).as_posix()
        check(not p.is_symlink(), f"Forbidden symlink inside bundle: {rel}")
        if p.is_dir():
            disk_dirs.append(rel)
        elif p.is_file():
            disk_files.append(rel)
        else:
            fail(f"Unexpected filesystem entry inside bundle: {rel}")
    check(sorted(disk_dirs) == EXPECTED_DIRS, f"Unexpected directory tree: {sorted(disk_dirs)}")
    check(sorted(disk_files) == EXPECTED_ALL, f"Disk manifest mismatch: {sorted(disk_files)}")

    sums_path = ROOT / "SHA256SUMS.txt"
    lines = [ln for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    check(len(lines) == len(EXPECTED_PAYLOAD), f"SHA256SUMS line count {len(lines)} != {len(EXPECTED_PAYLOAD)}")
    seen: dict[str, str] = {}
    for ln in lines:
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", ln)
        check(m is not None, f"Malformed SHA256SUMS line: {ln!r}")
        digest, rel = m.group(1), m.group(2)
        check(rel not in seen, f"Duplicate SHA256SUMS entry: {rel}")
        seen[rel] = digest
    check(sorted(seen.keys()) == EXPECTED_PAYLOAD, "SHA256SUMS file list mismatch")
    for rel, expected_digest in seen.items():
        actual_digest = sha256_file(ROOT / rel)
        check(actual_digest == expected_digest, f"SHA-256 mismatch for {rel}: {actual_digest} != {expected_digest}")

    for rel, expected_lean_hash in sorted(PINNED_LEAN_FILE_SHA256.items()):
        actual = sha256_file(ROOT / rel)
        check(
            actual == expected_lean_hash,
            f"Pinned Lean file SHA-256 mismatch for {rel}: {actual} != {expected_lean_hash}",
        )

    tc_txt = (ROOT / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    check(tc_txt == EXPECTED_TOOLCHAIN_LINE, f"lean-toolchain mismatch: {tc_txt!r} != {EXPECTED_TOOLCHAIN_LINE!r}")


def verify_lean_static_zero_escapes() -> None:
    lean_files = (
        ["ENSCount3.lean", "ENSCount3_planted_twins_ok.lean"]
        + [f"ENSCount3_planted_fail_{i}.lean" for i in range(1, 6)]
    )
    for lf in lean_files:
        txt = (ROOT / "lean" / lf).read_text(encoding="utf-8")
        m = LEAN_ESCAPE_RX.search(txt)
        if m is not None:
            fail(f"Forbidden Lean proof escape {m.group(0)!r} in lean/{lf}")


# =============================================================================
# EXACT F_2 LINEAR ALGEBRA & COMBINATORIAL ENGINE
# =============================================================================

class FastF2Basis:
    __slots__ = ("pivs", "rank")

    def __init__(self, n_cols: int):
        self.pivs = [0] * n_cols
        self.rank = 0

    def insert(self, cur: int) -> bool:
        pivs = self.pivs
        while cur:
            p = cur.bit_length() - 1
            piv = pivs[p]
            if piv:
                cur ^= piv
            else:
                pivs[p] = cur
                self.rank += 1
                return True
        return False

    def in_span(self, cur: int) -> bool:
        pivs = self.pivs
        while cur:
            p = cur.bit_length() - 1
            piv = pivs[p]
            if piv:
                cur ^= piv
            else:
                return False
        return True

    def count_pivots_below(self, limit: int) -> int:
        pivs = self.pivs
        c = 0
        for i in range(limit):
            if pivs[i]:
                c += 1
        return c


def f2_full_rref_matrix(rows, n_cols: int):
    A = [list(r) for r in rows]
    m = len(A)
    pivots = []
    r = 0
    for c in range(n_cols):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        row_r = A[r]
        for i in range(m):
            if i != r and A[i][c]:
                row_i = A[i]
                for j in range(c, n_cols):
                    row_i[j] ^= row_r[j]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    free = [c for c in range(n_cols) if c not in piv_set]
    return A, pivots, free


def mon_dim(s: int, d: int) -> int:
    if d < 0:
        return 0
    return sum(math.comb(s, j) for j in range(min(s, d) + 1))


def fall_fact(n: int, r: int) -> int:
    res = 1
    for i in range(r):
        res *= max(0, n - i)
    return res


class BoolPolyRing:
    def __init__(self, s: int, max_deg: int):
        self.s = s
        self.max_deg = max_deg
        self.mon_to_idx = {(): 0}
        self.idx_to_mon = [()]
        self.deg_end = [1]
        for d in range(1, max_deg + 1):
            for comb in itertools.combinations(range(s), d):
                self.mon_to_idx[comb] = len(self.idx_to_mon)
                self.idx_to_mon.append(comb)
            self.deg_end.append(len(self.idx_to_mon))
        self.dim = self.deg_end[max_deg]
        self.sub_dim = self.deg_end[max_deg - 1] if max_deg >= 1 else 0
        self.var_mul = []
        for a in range(s):
            row_a = [0] * self.sub_dim
            for col in range(self.sub_dim):
                mon = self.idx_to_mon[col]
                if a in mon:
                    row_a[col] = 1 << col
                else:
                    new_mon = tuple(sorted(mon + (a,)))
                    row_a[col] = 1 << self.mon_to_idx[new_mon]
            self.var_mul.append(row_a)

    def mul_by_var(self, poly_bits: int, a: int) -> int:
        row_a = self.var_mul[a]
        out = 0
        tmp = poly_bits
        while tmp:
            lsb = tmp & -tmp
            col = lsb.bit_length() - 1
            out ^= row_a[col]
            tmp ^= lsb
        return out

    def mul_by_aff(self, poly_bits: int, const: int, lin_mask: int) -> int:
        out = poly_bits if (const & 1) else 0
        tmp = lin_mask
        while tmp:
            lsb = tmp & -tmp
            a = lsb.bit_length() - 1
            out ^= self.mul_by_var(poly_bits, a)
            tmp ^= lsb
        return out

    def prod_aff_list(self, affs) -> int:
        p = 1
        for (c, m) in affs:
            p = self.mul_by_aff(p, c, m)
        return p

    def insert_ideal_gen(self, basis: FastF2Basis, gen_bits: int, gen_deg: int, target_deg: int):
        rem = target_deg - gen_deg
        if rem < 0:
            return
        basis.insert(gen_bits)
        if rem == 0:
            return

        def dfs(cur_bits: int, start_var: int, depth_left: int):
            if depth_left == 0:
                return
            for a in range(start_var, self.s):
                nxt = self.mul_by_var(cur_bits, a)
                basis.insert(nxt)
                if depth_left > 1:
                    dfs(nxt, a + 1, depth_left - 1)

        dfs(gen_bits, 0, rem)


# =============================================================================
# MODULE 1: STEP-r BINOMIAL & SPARSE CUBIC RREF
# =============================================================================

def check_cubic_rref(gens: list[int], ring: BoolPolyRing, expected_dual3: int = 450, expected_dual4: int = 1171) -> tuple[int, int]:
    b3 = FastF2Basis(ring.deg_end[3])
    for g in gens:
        b3.insert(g)
    b4 = FastF2Basis(ring.deg_end[4])
    for g in gens:
        ring.insert_ideal_gen(b4, g, 3, 4)
    dual3 = ring.deg_end[3] - b3.rank
    dual4 = ring.deg_end[4] - b4.rank
    check(ring.deg_end[3] == 470 and dual3 == expected_dual3, f"cubic deg3 mismatch: {dual3}/{ring.deg_end[3]}")
    check(ring.deg_end[4] == 1471 and dual4 == expected_dual4, f"cubic deg4 mismatch: {dual4}/{ring.deg_end[4]}")
    return dual3, dual4


def check_step_r_inequality_grid(mon_dim_fn=mon_dim) -> None:
    for r in range(1, 7):
        for s in range(r, 31):
            for d in range(r, s + 1):
                lhs = fall_fact(s - d + r, r) * mon_dim_fn(s, d - r)
                rhs = fall_fact(d, r) * mon_dim_fn(s, d)
                check(lhs <= rhs, f"step-r inequality failed at r={r}, s={s}, d={d}")


def verify_module1_step_r() -> dict:
    check_step_r_inequality_grid()

    expected_ceilings = {2: 11, 3: 48, 4: 97, 5: 144}
    computed_ceilings = {}
    for r, exp_d in expected_ceilings.items():
        max_d = 0
        for d in range(r, 1001):
            if 4 * 2000 * fall_fact(d, r) <= fall_fact(1000 - d + r, r):
                max_d = d
            else:
                break
        check(max_d == exp_d, f"ceiling mismatch at r={r}: {max_d} != {exp_d}")
        computed_ceilings[r] = max_d

    s_cub, R_cub = 14, 20
    ring = BoolPolyRing(s_cub, 4)
    rng = random.Random(20261127)
    deg3_range = list(range(ring.deg_end[2], ring.deg_end[3]))
    gens = []
    for _ in range(R_cub):
        poly = 0
        for col in rng.sample(deg3_range, 8):
            poly ^= (1 << col)
        gens.append(poly)
    dual3, dual4 = check_cubic_rref(gens, ring)
    return {
        "ceilings": computed_ceilings,
        "cubic_ring": ring,
        "cubic_gens": gens,
        "cubic_dual3": dual3,
        "cubic_dual4": dual4,
        "cubic_dim4": ring.deg_end[4],
    }


# =============================================================================
# MODULE 3: ALL-RANK NON-FACTORABLE SYMPLECTIC ANNIHILATORS & COMPOSITES
# =============================================================================

def eval_ann_dims_truth_table(s: int, f_vals: list[int], max_d: int) -> dict[int, int]:
    ones = [x for x, v in enumerate(f_vals) if v == 1]
    basis = FastF2Basis(len(ones))
    dims = {}
    for d in range(max_d + 1):
        for comb in itertools.combinations(range(s), d):
            mask = 0
            for c in comb:
                mask |= (1 << c)
            vec = 0
            for idx, x in enumerate(ones):
                if (x & mask) == mask:
                    vec |= (1 << idx)
            basis.insert(vec)
        dims[d] = mon_dim(s, d) - basis.rank
    return dims


def symp_q(x: int, t: int) -> int:
    acc = 0
    for i in range(t):
        acc ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
    return acc


def arf1_q(x: int, t: int) -> int:
    y0 = x & 1
    z0 = (x >> 1) & 1
    acc = y0 ^ z0 ^ (y0 & z0)
    for i in range(1, t):
        acc ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
    return acc


def rec_ann_dim(t: int, d: int, is_even: bool) -> int:
    if d < 0:
        return 0
    if t == 0:
        return 1 if is_even else 0
    if d == 0:
        return 0
    if d == 1:
        return 2 * rec_ann_dim(t - 1, 0, is_even)
    return 2 * rec_ann_dim(t - 1, d - 1, is_even) + mon_dim(2 * t - 2, d - 2)


EXPECTED_SYMP_EVEN = {
    1: [0, 2, 3],
    2: [0, 0, 5, 9, 10],
    3: [0, 0, 1, 15, 29, 35, 36],
    4: [0, 0, 1, 9, 52, 100, 127, 135, 136],
}
EXPECTED_SYMP_ODD = {
    1: [0, 0, 1],
    2: [0, 0, 1, 5, 6],
    3: [0, 0, 1, 7, 21, 27, 28],
    4: [0, 0, 1, 9, 36, 84, 111, 119, 120],
}


def check_symp_rank_tables(t: int, vals_even: list[int], vals_odd: list[int]) -> tuple[dict[int, int], dict[int, int]]:
    s = 2 * t
    ann_e = eval_ann_dims_truth_table(s, vals_even, s)
    ann_o = eval_ann_dims_truth_table(s, vals_odd, s)
    check([ann_e[d] for d in range(s + 1)] == EXPECTED_SYMP_EVEN[t], f"Q_{t} table mismatch: {ann_e}")
    check([ann_o[d] for d in range(s + 1)] == EXPECTED_SYMP_ODD[t], f"1+Q_{t} table mismatch: {ann_o}")
    for d in range(s + 1):
        check(ann_e[d] == rec_ann_dim(t, d, True), f"rec even fail t={t} d={d}")
        check(ann_o[d] == rec_ann_dim(t, d, False), f"rec odd fail t={t} d={d}")
        exp_diff = 0 if d < t else (1 << t)
        check(ann_e[d] - ann_o[d] == exp_diff, f"diff fail t={t} d={d}")
        triv_o = (mon_dim(s, d - 2) - ann_e[d - 2]) if d >= 2 else 0
        check(ann_o[d] == triv_o, f"principal ideal <Q_{t}> fail at t={t} d={d}: {ann_o[d]} != {triv_o}")
    return ann_e, ann_o


def check_arf1_t3(vals_arf1: list[int]) -> dict[int, int]:
    ann_arf1 = eval_ann_dims_truth_table(6, vals_arf1, 6)
    check([ann_arf1[d] for d in range(7)] == EXPECTED_SYMP_ODD[3], f"Arf-1 t=3 mismatch: {ann_arf1}")
    return ann_arf1


def check_composite_or2_nand2(vals_nand2: list[int], vals_or2: list[int]) -> tuple[dict[int, int], dict[int, int]]:
    ann_nand2 = eval_ann_dims_truth_table(8, vals_nand2, 6)
    ann_or2 = eval_ann_dims_truth_table(8, vals_or2, 6)
    check([ann_nand2[d] for d in range(7)] == [0, 0, 0, 0, 1, 9, 27], f"NAND_2(Q_2,Q_2) mismatch: {ann_nand2}")
    check([ann_or2[d] for d in range(7)] == [0, 0, 0, 0, 25, 65, 91], f"OR_2(Q_2,Q_2) mismatch: {ann_or2}")
    return ann_nand2, ann_or2


def verify_module3_nonfactorable() -> dict:
    tables = {}
    for t in (1, 2, 3, 4):
        s = 2 * t
        vals_even = [symp_q(x, t) for x in range(1 << s)]
        vals_odd = [1 ^ v for v in vals_even]
        tables[t] = check_symp_rank_tables(t, vals_even, vals_odd)

    dummy_res = {}
    for (t, s, d_chk, exp_e, exp_o) in [(2, 6, 3, 19, 7), (3, 8, 4, 60, 36)]:
        vals_even = [symp_q(x, t) for x in range(1 << s)]
        vals_odd = [1 ^ v for v in vals_even]
        ae = eval_ann_dims_truth_table(s, vals_even, d_chk)[d_chk]
        ao = eval_ann_dims_truth_table(s, vals_odd, d_chk)[d_chk]
        exp_diff = (1 << t) * mon_dim(s - 2 * t, d_chk - t)
        check(ae == exp_e and ao == exp_o and (ae - ao) == exp_diff, f"dummy lift mismatch t={t} s={s}")
        dummy_res[(t, s, d_chk)] = (ae, ao, exp_diff)

    vals_arf1 = [arf1_q(x, 3) for x in range(64)]
    check_arf1_t3(vals_arf1)

    vals_nand2 = [1 ^ (symp_q(x & 15, 2) & symp_q(x >> 4, 2)) for x in range(256)]
    vals_or2 = [1 ^ ((1 ^ symp_q(x & 15, 2)) & (1 ^ symp_q(x >> 4, 2))) for x in range(256)]
    ann_nand2, ann_or2 = check_composite_or2_nand2(vals_nand2, vals_or2)
    return {
        "tables": tables,
        "dummy": dummy_res,
        "ann_nand2": ann_nand2,
        "ann_or2": ann_or2,
        "vals_nand2": vals_nand2,
        "vals_or2": vals_or2,
    }


# =============================================================================
# MODULE 4: REED-MULLER MINIMUM WEIGHT & SEAM-1B WITNESS
# =============================================================================

def anf_degree(tt: list[int], s: int) -> int:
    a = tt[:]
    for i in range(s):
        step = 1 << i
        for mask in range(1 << s):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    max_d = -1
    for mask, coeff in enumerate(a):
        if coeff:
            bc = mask.bit_count()
            if bc > max_d:
                max_d = bc
    return max_d


def check_rm_single_function(tt: list[int], s: int, claimed_deg: int | None = None) -> tuple[int, int]:
    wt = sum(tt)
    check(wt > 0, "Zero Boolean function passed to nonzero RM check")
    d = anf_degree(tt, s) if claimed_deg is None else claimed_deg
    check(wt >= (1 << (s - d)), f"RM minimum-weight violation at s={s}, d={d}: wt={wt} < {1 << (s - d)}")
    return d, wt


def verify_module4_reed_muller() -> dict:
    total_exhaustive = 0
    min_wt_s4 = None
    cnt_deg_s4 = None
    for s in (1, 2, 3, 4):
        n_pts = 1 << s
        min_wt = {d: (1 << s) + 1 for d in range(s + 1)}
        cnt_deg = {d: 0 for d in range(s + 1)}
        for tt_int in range(1, 1 << n_pts):
            tt = [(tt_int >> x) & 1 for x in range(n_pts)]
            wt = tt_int.bit_count()
            d = anf_degree(tt, s)
            cnt_deg[d] += 1
            if wt < min_wt[d]:
                min_wt[d] = wt
            check(wt >= (1 << (s - d)), f"RM violation at s={s} tt={tt_int}")
            total_exhaustive += 1
        expected_min = {d: 1 << (s - d) for d in range(s + 1)}
        check(min_wt == expected_min, f"RM min_wt mismatch at s={s}: {min_wt} != {expected_min}")
        if s == 4:
            min_wt_s4 = min_wt
            cnt_deg_s4 = cnt_deg
    check(total_exhaustive == 65808, f"Expected 65808 exhaustive nonzero functions for s=1..4, got {total_exhaustive}")
    check(cnt_deg_s4 == {0: 1, 1: 30, 2: 2016, 3: 30720, 4: 32768}, f"RM s=4 deg counts mismatch: {cnt_deg_s4}")

    rng = random.Random(20261127)
    s10_checked = 0
    for d in range(1, 6):
        mons = [comb for k in range(d + 1) for comb in itertools.combinations(range(10), k)]
        for _ in range(40):
            chosen = rng.sample(mons, rng.randint(1, min(12, len(mons))))
            wt = 0
            for x in range(1024):
                v = 0
                for comb in chosen:
                    ok = 1
                    for c in comb:
                        if not ((x >> c) & 1):
                            ok = 0
                            break
                    v ^= ok
                wt += v
            if wt > 0:
                check(wt >= (1 << (10 - d)), f"RM s=10 d={d} failed")
                s10_checked += 1
    check(s10_checked == 200, f"expected 200 s=10 random checks, got {s10_checked}")

    s12_checked = 0
    for d in range(1, 6):
        mons = [comb for k in range(d + 1) for comb in itertools.combinations(range(12), k)]
        for _ in range(20):
            chosen = rng.sample(mons, rng.randint(1, min(10, len(mons))))
            masks = []
            for comb in chosen:
                m = 0
                for c in comb:
                    m |= (1 << c)
                masks.append(m)
            wt = 0
            for x in range(4096):
                v = 0
                for m in masks:
                    if (x & m) == m:
                        v ^= 1
                wt += v
            if wt > 0:
                check(wt >= (1 << (12 - d)), f"RM s=12 d={d} failed")
                s12_checked += 1
    check(s12_checked == 100, f"expected 100 s=12 random checks, got {s12_checked}")

    # Illustrative parameter arithmetic anchored to the n=28, c=3 (s'=56) instance:
    # Module 2 exact F_2 RREF computes 1 not in I_3, establishing d_NS >= 4 (NOT exact equality at 4)
    # and already implying 1 not in I_{<=2} on the whole space.
    # Seam-1B placement (d' + r_1B = 12 > d_NS) is CONDITIONAL on d_NS < 12.
    s_p, d_p, d_ns_lb, r_1b = 56, 2, 4, 10
    check(d_p < d_ns_lb, "Illustrative parameter check failed: d' must be below computed d_NS lower bound 4")
    check(d_p + r_1b == 12, "Illustrative parameter sum d' + r_1B != 12")
    check(256 * (1 << (s_p - r_1b)) == (1 << (s_p - d_p)), "Illustrative Seam-1B M_min != 256")
    check((1 << (s_p - 2)) == (1 << (s_p - d_p)), "Single mid-gate saturation failed")
    return {
        "total_exhaustive": total_exhaustive,
        "min_wt_s4": min_wt_s4,
        "cnt_deg_s4": cnt_deg_s4,
        "random_checked": s10_checked + s12_checked,
        "illustrative_d_ns_lb": d_ns_lb,
    }


# =============================================================================
# MODULE 2: MATCHING-COMPLEX LOOSE-TRIANGLE EULER LAW & SEAM-3 EXACT RREF
# =============================================================================

def count_2overlaps(edge_list) -> int:
    pair_cnt = {}
    ov2 = 0
    for e in edge_list:
        for i in range(len(e)):
            for j in range(i + 1, len(e)):
                p = (e[i], e[j])
                cur = pair_cnt.get(p, 0)
                ov2 += cur
                pair_cnt[p] = cur + 1
    return ov2


def validate_linear_3uniform(edge_list, n: int, c: int) -> None:
    check(len(edge_list) == c * n, f"Edge count {len(edge_list)} != {c * n}")
    seen_edges = set()
    vdeg = [0] * n
    for e in edge_list:
        check(len(e) == 3, f"Non-3-uniform edge: {e}")
        u, v, w = e
        check(0 <= u < v < w < n, f"Invalid sorted edge vertices: {e} for n={n}")
        check(e not in seen_edges, f"Duplicate edge: {e}")
        seen_edges.add(e)
        vdeg[u] += 1
        vdeg[v] += 1
        vdeg[w] += 1
    check(all(d == 3 * c for d in vdeg), f"Vertex regularity violated (expected {3 * c}): min={min(vdeg)} max={max(vdeg)}")
    ov2 = count_2overlaps(edge_list)
    check(ov2 == 0, f"Hypergraph linearity violated: ov2={ov2} != 0")


def count_loose_triangles(edge_list, n: int) -> int:
    pair_edge = {}
    for idx, (u, v, w) in enumerate(edge_list):
        pair_edge[(u, v)] = idx
        pair_edge[(u, w)] = idx
        pair_edge[(v, w)] = idx
    adj = [set() for _ in range(n)]
    for (u, v) in pair_edge:
        adj[u].add(v)
    t3 = 0
    for a in range(n):
        na = adj[a]
        for b in na:
            if b <= a:
                continue
            eab = pair_edge[(a, b)]
            common = na & adj[b]
            for c in common:
                if c <= b:
                    continue
                eac = pair_edge[(a, c)]
                ebc = pair_edge[(b, c)]
                if eab != eac and eab != ebc and eac != ebc:
                    t3 += 1
    return t3


def count_complement_triangles(edge_list, n: int) -> int:
    adj = [0] * n
    for (u, v, w) in edge_list:
        adj[u] |= (1 << v) | (1 << w)
        adj[v] |= (1 << u) | (1 << w)
        adj[w] |= (1 << u) | (1 << v)
    full = (1 << n) - 1
    comp = [(full ^ adj[v] ^ (1 << v)) for v in range(n)]
    ctri = 0
    for a in range(n):
        ca = comp[a] >> (a + 1)
        b_off = a + 1
        while ca:
            lsb = ca & -ca
            b = b_off + lsb.bit_length() - 1
            common = (comp[a] & comp[b]) >> (b + 1)
            ctri += common.bit_count()
            ca ^= lsb
    return ctri


def count_matchings_up_to_3(edge_list):
    m = len(edge_list)
    emasks = [(1 << u) | (1 << v) | (1 << w) for (u, v, w) in edge_list]
    disj = [0] * m
    for i in range(m):
        mi = emasks[i]
        dmask = 0
        for j in range(i + 1, m):
            if not (mi & emasks[j]):
                dmask |= (1 << j)
        disj[i] = dmask
    m2 = sum(d.bit_count() for d in disj)
    m3 = 0
    for i in range(m):
        di = disj[i]
        tmp = di
        while tmp:
            lsb = tmp & -tmp
            j = lsb.bit_length() - 1
            m3 += (di & disj[j]).bit_count()
            tmp ^= lsb
    return 1, m, m2, m3


def chi3_tf_formula(n: int, c: int) -> int:
    num = (
        ((c - 1) ** 3) * (n ** 3)
        + (-27 * (c ** 3) + 54 * (c ** 2) - 33 * c + 6) * (n ** 2)
        + (216 * (c ** 3) - 297 * (c ** 2) + 116 * c - 11) * n
        + 6
    )
    q, rem = divmod(num, 6)
    check(rem == 0 and 6 * q == num, f"chi3_tf not divisible by 6 for n={n}, c={c}")
    return q


def find_k2_star_blockers(edge_list, n: int):
    m = len(edge_list)
    emasks = [(1 << u) | (1 << v) | (1 << w) for (u, v, w) in edge_list]
    stars = [[] for _ in range(n)]
    for idx, (u, v, w) in enumerate(edge_list):
        stars[u].append(emasks[idx])
        stars[v].append(emasks[idx])
        stars[w].append(emasks[idx])
    blockers = []
    for i in range(m):
        mi = emasks[i]
        for j in range(i + 1, m):
            if mi & emasks[j]:
                continue
            uij = mi | emasks[j]
            for u in range(n):
                if (uij >> u) & 1:
                    continue
                if all(em & uij for em in stars[u]):
                    blockers.append((i, j, u))
    return blockers


def build_linear_regular_3uniform(n: int, c: int, seed: int = 101, max_steps: int = 120000):
    check(n % 3 != 0 and 6 * c <= n - 1, f"invalid linear params n={n}, c={c}")
    m = c * n
    rng = random.Random(seed + 10007 * n + 97 * c)
    orbits = []
    edges_set = set()
    for d1 in range(1, n):
        for d2 in range(d1 + 1, n):
            orb = {tuple(sorted((i % n, (i + d1) % n, (i + d2) % n))) for i in range(n)}
            if len(orb) == n and not (orb & edges_set):
                orbits.append((d1, d2))
                edges_set |= orb
                if len(orbits) == c:
                    break
        if len(orbits) == c:
            break
    edge_list = sorted(edges_set)

    def ep(e):
        return ((e[0], e[1]), (e[0], e[2]), (e[1], e[2]))

    pair_cnt = {}
    ov2 = 0
    for e in edge_list:
        for p in ep(e):
            cur = pair_cnt.get(p, 0)
            ov2 += cur
            pair_cnt[p] = cur + 1

    for _ in range(max_steps):
        if ov2 == 0:
            break
        if rng.random() < 0.7:
            bad = [idx for idx, e in enumerate(edge_list) if any(pair_cnt[p] > 1 for p in ep(e))]
            i1 = rng.choice(bad)
        else:
            i1 = rng.randrange(m)
        i2 = rng.randrange(m)
        if i1 == i2:
            continue
        e1, e2 = edge_list[i1], edge_list[i2]
        p1, p2 = rng.randrange(3), rng.randrange(3)
        v1, v2 = e1[p1], e2[p2]
        if v1 in e2 or v2 in e1:
            continue
        ne1 = tuple(sorted((v2 if k == p1 else e1[k]) for k in range(3)))
        ne2 = tuple(sorted((v1 if k == p2 else e2[k]) for k in range(3)))
        if ne1 == ne2 or ne1 in edges_set or ne2 in edges_set:
            continue
        old_ps = list(ep(e1)) + list(ep(e2))
        new_ps = list(ep(ne1)) + list(ep(ne2))
        delta = 0
        for p in old_ps:
            pair_cnt[p] -= 1
            delta -= pair_cnt[p]
        for p in new_ps:
            cur = pair_cnt.get(p, 0)
            delta += cur
            pair_cnt[p] = cur + 1
        if delta <= 0 or (delta == 1 and rng.random() < 0.02):
            edges_set.remove(e1)
            edges_set.remove(e2)
            edges_set.add(ne1)
            edges_set.add(ne2)
            edge_list[i1], edge_list[i2] = ne1, ne2
            ov2 += delta
        else:
            for p in new_ps:
                pair_cnt[p] -= 1
            for p in old_ps:
                pair_cnt[p] += 1
    check(ov2 == 0, f"failed ov2==0 for n={n}, c={c}")

    for _ in range(4000):
        i1 = rng.randrange(m)
        i2 = rng.randrange(m)
        if i1 == i2:
            continue
        e1, e2 = edge_list[i1], edge_list[i2]
        p1, p2 = rng.randrange(3), rng.randrange(3)
        v1, v2 = e1[p1], e2[p2]
        if v1 in e2 or v2 in e1:
            continue
        ne1 = tuple(sorted((v2 if k == p1 else e1[k]) for k in range(3)))
        ne2 = tuple(sorted((v1 if k == p2 else e2[k]) for k in range(3)))
        if ne1 == ne2 or ne1 in edges_set or ne2 in edges_set:
            continue
        old_ps = list(ep(e1)) + list(ep(e2))
        new_ps = list(ep(ne1)) + list(ep(ne2))
        for p in old_ps:
            pair_cnt[p] -= 1
        ok = True
        for p in new_ps:
            if pair_cnt.get(p, 0) >= 1:
                ok = False
            pair_cnt[p] = pair_cnt.get(p, 0) + 1
        if ok:
            edges_set.remove(e1)
            edges_set.remove(e2)
            edges_set.add(ne1)
            edges_set.add(ne2)
            edge_list[i1], edge_list[i2] = ne1, ne2
        else:
            for p in new_ps:
                pair_cnt[p] -= 1
            for p in old_ps:
                pair_cnt[p] += 1

    edge_list.sort()
    validate_linear_3uniform(edge_list, n, c)
    A = [[0] * m for _ in range(n)]
    for j, (u, v, w) in enumerate(edge_list):
        A[u][j] = A[v][j] = A[w][j] = 1
    _, pivots, _ = f2_full_rref_matrix(A, m)
    check(len(pivots) == n, f"rank deficient A for linear n={n}, c={c}")
    return edge_list, A


def minimize_loose_triangles_linear(edge_list, n: int, c: int, steps: int = 60000, seed: int = 20261127):
    rng = random.Random(seed)
    m = len(edge_list)
    cur_edges = list(edge_list)
    edges_set = set(cur_edges)
    adj = [0] * n
    for (u, v, w) in cur_edges:
        adj[u] |= (1 << v) | (1 << w)
        adj[v] |= (1 << u) | (1 << w)
        adj[w] |= (1 << u) | (1 << v)

    cur_t3 = count_loose_triangles(cur_edges, n)
    best_t3 = cur_t3
    best_edges = list(cur_edges)

    def ep(e):
        return ((e[0], e[1]), (e[0], e[2]), (e[1], e[2]))

    for step in range(steps):
        i1 = rng.randrange(m)
        i2 = rng.randrange(m)
        if i1 == i2:
            continue
        e1, e2 = cur_edges[i1], cur_edges[i2]
        p1, p2 = rng.randrange(3), rng.randrange(3)
        v1, v2 = e1[p1], e2[p2]
        if v1 in e2 or v2 in e1:
            continue
        ne1 = tuple(sorted((v2 if k == p1 else e1[k]) for k in range(3)))
        ne2 = tuple(sorted((v1 if k == p2 else e2[k]) for k in range(3)))
        if ne1 == ne2 or ne1 in edges_set or ne2 in edges_set:
            continue
        old_ps = list(ep(e1)) + list(ep(e2))
        new_ps = list(ep(ne1)) + list(ep(ne2))
        delta_tri = 0
        for (a, b) in old_ps:
            adj[a] ^= (1 << b)
            adj[b] ^= (1 << a)
            delta_tri -= (adj[a] & adj[b]).bit_count()
        ok = True
        added = []
        for (a, b) in new_ps:
            if (adj[a] >> b) & 1:
                ok = False
                break
            delta_tri += (adj[a] & adj[b]).bit_count()
            adj[a] |= (1 << b)
            adj[b] |= (1 << a)
            added.append((a, b))
        temp = max(0.05, 1.5 * (1.0 - step / steps))
        if ok and (delta_tri <= 0 or rng.random() < math.exp(-delta_tri / temp)):
            edges_set.remove(e1)
            edges_set.remove(e2)
            edges_set.add(ne1)
            edges_set.add(ne2)
            cur_edges[i1], cur_edges[i2] = ne1, ne2
            cur_t3 += delta_tri
            if cur_t3 < best_t3:
                best_t3 = cur_t3
                best_edges = sorted(cur_edges)
        else:
            for (a, b) in reversed(added):
                adj[a] ^= (1 << b)
                adj[b] ^= (1 << a)
            for (a, b) in old_ps:
                adj[a] |= (1 << b)
                adj[b] |= (1 << a)

    best_edges.sort()
    validate_linear_3uniform(best_edges, n, c)
    exact_t3 = count_loose_triangles(best_edges, n)
    check(exact_t3 == best_t3, f"incremental T3 drift: {exact_t3} != {best_t3}")
    A = [[0] * m for _ in range(n)]
    for j, (u, v, w) in enumerate(best_edges):
        A[u][j] = A[v][j] = A[w][j] = 1
    _, pivots, _ = f2_full_rref_matrix(A, m)
    check(len(pivots) == n, "minimized hypergraph incidence rank deficient")
    return best_edges, A, exact_t3


def build_free_param(A):
    n = len(A)
    m = len(A[0])
    aug = [row + [1] for row in A]
    R, pivots, free_all = f2_full_rref_matrix(aug, m + 1)
    check(m not in pivots, "linear system inconsistent")
    free = [c for c in free_all if c < m]
    s_eff = len(free)
    free_pos = {c: idx for idx, c in enumerate(free)}
    x_const = [0] * m
    x_lin = [0] * m
    for idx, c in enumerate(free):
        x_const[c] = 0
        x_lin[c] = 1 << idx
    for row_idx, pcol in enumerate(pivots):
        x_const[pcol] = R[row_idx][m]
        mask = 0
        for c in free:
            if R[row_idx][c]:
                mask |= (1 << free_pos[c])
        x_lin[pcol] = mask
    return s_eff, x_const, x_lin


def verify_matching_and_euler_identities(edge_list, n: int, c: int, t3_override: int | None = None) -> dict:
    validate_linear_3uniform(edge_list, n, c)
    m = len(edge_list)
    m0, m1, m2, m3 = count_matchings_up_to_3(edge_list)
    t3 = count_loose_triangles(edge_list, n) if t3_override is None else t3_override
    delta = 3 * c
    check(2 * m2 == m * (m - 9 * c + 2), f"2*M2 identity failed at n={n}, c={c}")
    check(
        3 * m3 + 3 * t3 == m2 * (m - 6 * delta + 4) + 3 * m * ((delta - 1) ** 2),
        f"3*M3+3*T3 loose-triangle identity failed at n={n}, c={c}",
    )
    check(
        6 * m3 + 6 * t3 == 2 * m2 * (m - 6 * delta + 4) + 6 * m * ((delta - 1) ** 2),
        f"6*M3+6*T3 loose-triangle identity failed at n={n}, c={c}",
    )
    chi3_tf = chi3_tf_formula(n, c)
    chi3 = chi3_tf - t3
    chi3_direct = (
        -math.comb(n - 1, 3) * m0
        + math.comb(n - 4, 2) * m1
        - math.comb(n - 7, 1) * m2
        + m3
    )
    check(chi3 == chi3_direct, f"chi3 direct sum mismatch at n={n}, c={c}: {chi3} != {chi3_direct}")
    return {"M2": m2, "M3": m3, "T3": t3, "chi3_tf": chi3_tf, "chi3": chi3}


def eval_free_deg3(edge_list, A, n: int, c: int, drop_b2_pivot: bool = False):
    ident = verify_matching_and_euler_identities(edge_list, n, c)
    m = len(edge_list)
    s, xc, xl = build_free_param(A)
    es = [set(e) for e in edge_list]
    ov = [(i, j) for i in range(m) for j in range(i + 1, m) if es[i] & es[j]]
    ring = BoolPolyRing(s, 3)
    n2, n3 = ring.deg_end[2], ring.deg_end[3]
    b2 = FastF2Basis(n2)
    for (i, j) in ov:
        b2.insert(ring.prod_aff_list([(xc[i], xl[i]), (xc[j], xl[j])]))
    pivs_list = sorted((q for q in b2.pivs if q), key=int.bit_count)
    if drop_b2_pivot and pivs_list:
        pivs_list = pivs_list[1:]
    b3 = FastF2Basis(n3)
    for q in pivs_list:
        ring.insert_ideal_gen(b3, q, 2, 3)
    surv23 = n2 - b3.count_pivots_below(n2)
    dual2 = n2 - b2.rank
    dual3 = n3 - b3.rank
    res = {
        "n": n,
        "c": c,
        "s_eff": s,
        "ov2": count_2overlaps(edge_list),
        "R2": b2.rank,
        "dual2": dual2,
        "dual3": dual3,
        "surv23": surv23,
        "drops": dual2 - surv23,
        "one_in_I3": b3.in_span(1),
        "M2": ident["M2"],
        "M3": ident["M3"],
        "T3": ident["T3"],
        "chi3_tf": ident["chi3_tf"],
        "chi3": ident["chi3"],
    }
    return res, (ring, xc, xl, b2, b3)


def verify_module2_seam3() -> dict:
    exp_c2 = {
        38: (380, 362, 35153, 187, -474, -661, 0, 0, 362, 2, True, None, None),
        40: (400, 421, 42767, 193, -259, -452, 0, 0, 421, 0, True, None, None),
        41: (410, 452, 46959, 191, -122, -313, 0, 0, 452, 2, True, None, None),
        43: (430, 517, 56141, 189, 216, 27, 27, 6, 511, 1, False, 41, 470),
        44: (440, 551, 61137, 199, 419, 220, 220, 220, 331, 1, False, 1, 330),
        46: (460, 622, 72044, 176, 898, 722, 722, 622, 0, 0, False, None, None),
    }
    res_store: dict = {"c2": {}, "c3": {}, "edges": {}}
    for n, exp in exp_c2.items():
        edges, A = build_linear_regular_3uniform(n, 2, seed=101)
        res, (ring, xc, xl, b2, b3) = eval_free_deg3(edges, A, n, 2)
        blk2 = len(find_k2_star_blockers(edges, n))
        res["blk2"] = blk2
        check(
            (res["R2"], res["dual2"], res["M3"], res["T3"], res["chi3_tf"], res["chi3"],
             res["dual3"], res["surv23"], res["drops"], blk2, res["one_in_I3"]) == exp[:11],
            f"lin c=2 n={n} mismatch: got {res}",
        )
        if exp[11] is not None:
            es = [set(e) for e in edges]
            single_mon = 0
            for i in range(len(edges)):
                for j in range(i + 1, len(edges)):
                    if es[i] & es[j]:
                        continue
                    q = ring.prod_aff_list([(xc[i], xl[i]), (xc[j], xl[j])])
                    if (not b2.in_span(q)) and b3.in_span(q):
                        single_mon += 1
            multi_edge = res["drops"] - single_mon
            check((single_mon, multi_edge) == (exp[11], exp[12]), f"drop split mismatch at c=2 n={n}")
            res["single_monomial_drops"] = single_mon
            res["multi_edge_syzygy_drops"] = multi_edge
        res_store["c2"][n] = res
        if n == 43:
            res_store["edges"]["c2_43"] = (edges, A)

    exp_c3 = {
        26: (728, 651, 23438, 846, 729, -117, 0, 0, 651, 0, True),
        28: (784, 813, 32634, 826, 1681, 855, 855, 813, 0, 0, False),
        29: (812, 900, 38013, 818, 2321, 1503, 1503, 900, 0, 0, False),
        31: (868, 1086, 50450, 824, 3969, 3145, 3145, 1086, 0, 0, False),
        32: (896, 1185, 57585, 815, 4993, 4178, 4178, 1185, 0, 0, False),
    }
    e26_init = None
    for n, exp in exp_c3.items():
        edges, A = build_linear_regular_3uniform(n, 3, seed=101)
        if n == 26:
            e26_init = edges
        res, _ = eval_free_deg3(edges, A, n, 3)
        blk2 = len(find_k2_star_blockers(edges, n))
        res["blk2"] = blk2
        check(
            (res["R2"], res["dual2"], res["M3"], res["T3"], res["chi3_tf"], res["chi3"],
             res["dual3"], res["surv23"], res["drops"], blk2, res["one_in_I3"]) == exp,
            f"lin c=3 n={n} mismatch: got {res}",
        )
        res_store["c3"][n] = res
        if n == 28:
            res_store["edges"]["c3_28"] = (edges, A)

    e26_min, A26_min, t3_min = minimize_loose_triangles_linear(e26_init, 26, 3, steps=60000, seed=20261127)
    res26_min, _ = eval_free_deg3(e26_min, A26_min, 26, 3)
    res26_min["blk2"] = len(find_k2_star_blockers(e26_min, 26))
    comp_tri_min = count_complement_triangles(e26_min, 26)
    check(
        t3_min == 785
        and res26_min["M3"] == 23499
        and res26_min["chi3"] == -56
        and res26_min["dual3"] == 0
        and res26_min["one_in_I3"]
        and comp_tri_min == 99
        and t3_min + comp_tri_min == 884,
        f"n=26 SA search mismatch: t3={t3_min}, comp_tri={comp_tri_min}, res={res26_min}",
    )

    # Exact Goodman regular-graph identity (multiplication only, zero truncating division)
    goodman_total = 962
    max_comp_tri = 182
    check(2 * goodman_total == 2 * math.comb(26, 3) - 26 * 18 * 7, "Goodman total identity mismatch")
    check(3 * max_comp_tri == 26 * math.comb(7, 2), "Goodman max complement triangles mismatch")
    check(goodman_total - 78 - max_comp_tri == 702, "Goodman floor != 702")

    res_store["c3_n26_min"] = res26_min
    res_store["edges"]["c3_26_min"] = (e26_min, A26_min)
    return res_store


# =============================================================================
# STAGE 2: HARDENED STRUCTURED PARITY (MANUSCRIPT.md <-> README.md <-> COMPUTED)
# =============================================================================

def extract_section(text: str, start_heading: str, end_heading: str | None) -> str:
    idx = text.find(start_heading)
    check(idx != -1, f"Missing required heading: {start_heading!r}")
    sub = text[idx:]
    if end_heading is not None:
        eidx = sub.find(end_heading, len(start_heading))
        check(eidx != -1, f"Missing terminating heading {end_heading!r} after {start_heading!r}")
        sub = sub[:eidx]
    return sub


def split_md_table_row(line: str) -> list[str]:
    inner = line.strip()
    if inner.startswith("|"):
        inner = inner[1:]
    if inner.endswith("|"):
        inner = inner[:-1]
    cells: list[str] = []
    buf: list[str] = []
    in_math = False
    in_code = False
    i = 0
    while i < len(inner):
        ch = inner[i]
        if ch == chr(92) and i + 1 < len(inner) and inner[i + 1] == "|":
            buf.append("|")
            i += 2
            continue
        if ch == "`" and not in_math:
            in_code = not in_code
            buf.append(ch)
        elif ch == "$" and not in_code:
            in_math = not in_math
            buf.append(ch)
        elif ch == "|" and not in_math and not in_code:
            cells.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
        i += 1
    cells.append("".join(buf).strip())
    return cells


def parse_markdown_table(section_text: str, expected_cols: int, label: str) -> list[list[str]]:
    table_lines = [ln.strip() for ln in section_text.splitlines() if ln.strip().startswith("|")]
    check(len(table_lines) >= 3, f"Missing or incomplete Markdown table in {label}")
    sep_cells = split_md_table_row(table_lines[1])
    check(
        len(sep_cells) == expected_cols and all(re.fullmatch(r":?-{3,}:?", c) for c in sep_cells),
        f"Malformed Markdown table separator in {label}: {table_lines[1]!r}",
    )
    rows: list[list[str]] = []
    for ln in table_lines[2:]:
        cells = split_md_table_row(ln)
        check(len(cells) == expected_cols, f"Expected {expected_cols} columns in {label} row {ln!r}, got {len(cells)}")
        rows.append(cells)
    return rows


def strip_md_cell(cell: str) -> str:
    return cell.replace("**", "").replace("`", "").replace(",", "").strip()


def verify_documents_parity(ms_txt: str, rd_txt: str, mod1: dict, mod2: dict, mod3: dict, mod4: dict) -> None:
    # 1. Global forbidden overclaim / hygiene / rename scan
    for doc_name, doc_txt in (("MANUSCRIPT.md", ms_txt), ("README.md", rd_txt)):
        for rx in FORBIDDEN_PROSE_PATTERNS:
            m = rx.search(doc_txt)
            if m is not None:
                fail(f"Forbidden phrase in {doc_name}: {m.group(0)!r}")

    # 2. Exact H1 title parity between MANUSCRIPT.md and README.md
    ms_h1 = ms_txt.splitlines()[0].strip()
    rd_h1 = rd_txt.splitlines()[0].strip()
    check(ms_h1.startswith("# ") and ms_h1 == rd_h1, "H1 title mismatch between MANUSCRIPT.md and README.md")

    # 3. Root cryptographic anchor + OPEN scope + clean filename + M1 parity in BOTH documents
    check(not mod2["c3"][28]["one_in_I3"], "Module 2 c=3 n=28 RREF must establish 1 not in I_3 (d_NS >= 4)")
    for doc_name, doc_txt in (("MANUSCRIPT.md", ms_txt), ("README.md", rd_txt)):
        check("root cryptographic integrity anchor" in doc_txt.lower(), f"{doc_name} missing root cryptographic anchor")
        check("published archive SHA-256" in doc_txt, f"{doc_name} missing published archive SHA-256 statement")
        check("gcy-ens-count3-v1.zip" in doc_txt, f"{doc_name} missing final clean archive filename gcy-ens-count3-v1.zip")
        check("Explicit Scope Statement (`OPEN`)" in doc_txt, f"{doc_name} missing Explicit Scope Statement (OPEN)")
        check("`CONDITIONAL`" in doc_txt, f"{doc_name} missing CONDITIONAL tag for Theorem 4 Seam-1B bound")
        check("illustrative parameter arithmetic" in doc_txt.lower(),
              f"{doc_name} missing illustrative parameter arithmetic framing for s'=56 example")
        check(r"d_{\mathrm{NS}} \ge 4" in doc_txt and r"d_{\mathrm{NS}} < 12" in doc_txt,
              f"{doc_name} missing honest d_NS >= 4 provenance and CONDITIONAL d_NS < 12 Seam-1B placement")
        check("Beame, Impagliazzo" in doc_txt or "BIKPP" in doc_txt, f"{doc_name} missing BIKPP (1996) citation")
        check("BIKPRS" in doc_txt, f"{doc_name} missing BIKPRS (1996/97) citation")
        check(f"`{EXPECTED_LEAN_CONSTANTS}` constants" in doc_txt, f"{doc_name} missing exact Lean constant count")
        check("112/112" in doc_txt, f"{doc_name} missing 112/112 helper pin count")

    # 4. Theorem 1 table + cubic witness parity
    sec22 = extract_section(ms_txt, "### 2.2", "### 2.3")
    rows_t1 = parse_markdown_table(sec22, 3, "Theorem 1 ceiling table")
    check(len(rows_t1) == 4, f"Expected 4 rows in Theorem 1 table, got {len(rows_t1)}")
    for idx, r in enumerate((2, 3, 4, 5)):
        check(f"r = {r}" in rows_t1[idx][0], f"Theorem 1 row {idx} arity label mismatch: {rows_t1[idx][0]!r}")
        check(strip_md_cell(rows_t1[idx][1]) == str(mod1["ceilings"][r]),
              f"Theorem 1 ceiling mismatch at r={r}: table={rows_t1[idx][1]!r} vs computed={mod1['ceilings'][r]}")
    check(f"{mod1['cubic_dual4']} / {mod1['cubic_dim4']} = 0.7961" in sec22, "Theorem 1 cubic RREF parity mismatch")

    # 5. Theorem 2 table: exact cell-by-cell verification of ALL 12 rows (15 columns)!
    sec32 = extract_section(ms_txt, "### 3.2", "## 4.")
    rows_t2 = parse_markdown_table(sec32, 15, "Theorem 2 hypergraph table")
    check(len(rows_t2) == 12, f"Expected 12 rows in Theorem 2 table, got {len(rows_t2)}")
    expected_t2_order = [
        ("c3", 26, False),
        ("c3_min", 26, True),
        ("c3", 28, False),
        ("c3", 29, False),
        ("c3", 31, False),
        ("c3", 32, False),
        ("c2", 38, False),
        ("c2", 40, False),
        ("c2", 41, False),
        ("c2", 43, False),
        ("c2", 44, False),
        ("c2", 46, False),
    ]
    for idx, (fam, n_val, is_min) in enumerate(expected_t2_order):
        rec = mod2["c3_n26_min"] if is_min else mod2[fam][n_val]
        row = rows_t2[idx]
        expected_cells = [
            str(rec["n"]),
            str(rec["s_eff"]),
            str(rec["R2"]),
            str(rec["dual2"]),
            str(rec["M3"]),
            str(rec["T3"]),
            str(rec["chi3_tf"]),
            str(rec["chi3"]),
            str(rec["dual3"]),
            f"+{rec['dual3'] - rec['chi3']}" if rec["dual3"] - rec["chi3"] > 0 else str(rec["dual3"] - rec["chi3"]),
            str(rec["surv23"]),
            str(rec["drops"]),
            str(rec["blk2"]),
            str(rec["one_in_I3"]),
        ]
        got_cells = [strip_md_cell(c) for c in row[1:]]
        check(
            got_cells == expected_cells,
            f"Theorem 2 table row {idx} ({fam} n={n_val}) mismatch: got={got_cells} expected={expected_cells}",
        )
    check("`41` single-monomial drops" in sec32 and "`470` strictly multi-edge syzygy drops" in sec32,
          "Theorem 2 n=43 drop split missing")
    check("`1` single-monomial drop" in sec32 and "`330` multi-edge syzygy drops" in sec32,
          "Theorem 2 n=44 drop split missing")
    check(r"T_3(H_{26}) \ge 702" in sec32 and "`OPEN`" in sec32 and "`CONJECTURED`" in sec32,
          "Theorem 2 Goodman 702 floor + OPEN/CONJECTURED tag missing")

    # 6. Theorem 3 table: exact cell-by-cell verification of ALL 10 rows!
    sec42 = extract_section(ms_txt, "### 4.2", "## 5.")
    rows_t3 = parse_markdown_table(sec42, 11, "Theorem 3 annihilator table")
    check(len(rows_t3) == 10, f"Expected 10 rows in Theorem 3 table, got {len(rows_t3)}")
    expected_t3_seqs = [
        [mod3["tables"][1][0][d] for d in range(3)],
        [mod3["tables"][1][1][d] for d in range(3)],
        [mod3["tables"][2][0][d] for d in range(5)],
        [mod3["tables"][2][1][d] for d in range(5)],
        [mod3["tables"][3][0][d] for d in range(7)],
        [mod3["tables"][3][1][d] for d in range(7)],
        [mod3["tables"][4][0][d] for d in range(9)],
        [mod3["tables"][4][1][d] for d in range(9)],
        [mod3["ann_nand2"][d] for d in range(7)],
        [mod3["ann_or2"][d] for d in range(7)],
    ]
    for idx, seq in enumerate(expected_t3_seqs):
        row = rows_t3[idx]
        for d, val in enumerate(seq):
            got = strip_md_cell(row[1 + d])
            check(got == str(val), f"Theorem 3 table row {idx} d={d} mismatch: got {got!r} != {val}")
    check(r"\dim \mathrm{Ann}_{\le 3}(Q_2) = \mathbf{19}" in sec42 and r"\dim \mathrm{Ann}_{\le 3}(1 + Q_2) = \mathbf{7}" in sec42,
          "Theorem 3 t=2 dummy lift parity missing")
    check(r"\dim \mathrm{Ann}_{\le 4}(Q_3) = \mathbf{60}" in sec42 and r"\dim \mathrm{Ann}_{\le 4}(1 + Q_3) = \mathbf{36}" in sec42,
          "Theorem 3 t=3 dummy lift parity missing")

    # 7. Theorem 4 counts, M1 provenance across Abstract/§1.1/§5.2/§6/§7, and §6 Bridge Table (incl. m1)
    sec_abs = extract_section(ms_txt, "## Abstract", "## 1.")
    check(
        "illustrative parameter arithmetic" in sec_abs.lower()
        and r"d_{\mathrm{NS}} \ge 4" in sec_abs
        and r"d_{\mathrm{NS}} < 12" in sec_abs,
        "Abstract missing honest d_NS >= 4 provenance / CONDITIONAL d_NS < 12 placement",
    )
    sec11 = extract_section(ms_txt, "### 1.1", "### 1.2")
    check(
        r"d_{\mathrm{NS}} \ge 4" in sec11 and r"d_{\mathrm{NS}} < 12" in sec11,
        "Section 1.1 missing honest d_NS >= 4 provenance / CONDITIONAL d_NS < 12 placement",
    )
    sec52 = extract_section(ms_txt, "### 5.2", "## 6.")
    check("`65,808`" in sec52 and "`65,535`" in sec52 and "`300` random" in sec52, "Theorem 4 RM counts missing")
    check("{0: 16, 1: 8, 2: 4, 3: 2, 4: 1}" in sec52, "Theorem 4 s=4 min-weight dict missing")
    check(
        "illustrative parameter arithmetic" in sec52.lower()
        and r"1 \notin I_3" in sec52
        and r"d_{\mathrm{NS}} \ge 4" in sec52
        and r"1 \notin I_{\le 2}" in sec52
        and r"M_{\mathrm{1B}} \ge 2^{10 - 2} = \mathbf{256}" in sec52
        and r"d_{\mathrm{NS}} < 12" in sec52
        and "`CONDITIONAL`" in sec52,
        "Theorem 4 honest d_NS >= 4 provenance / illustrative Seam-1B arithmetic missing in Section 5.2",
    )

    sec6 = extract_section(ms_txt, "## 6. Formal-to-Informal Bridge", "## 7.")
    rows_s6 = parse_markdown_table(sec6, 4, "Section 6 Formal-to-Informal Bridge table")
    check(len(rows_s6) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} rows in Bridge table, got {len(rows_s6)}")
    for idx, full_name in enumerate(LEAN_TARGETS):
        short_name = full_name.split(".", 1)[1]
        check(short_name in rows_s6[idx][0], f"Bridge table row {idx} missing target {short_name}")
    # m1 guard: Theorem 3 row specifies GenPoly s1 s2 / genTotalDeg vs BoolPoly (s1 + s2) / polyDeg paper step
    check(
        "GenPoly s1 s2" in rows_s6[2][2]
        and "genTotalDeg" in rows_s6[2][2]
        and "BoolPoly (s1 + s2)" in rows_s6[2][3]
        and "polyDeg" in rows_s6[2][3],
        "Bridge table row 2 (Theorem 3) missing GenPoly/genTotalDeg vs BoolPoly/polyDeg precision (m1)",
    )
    # M1 guard in Section 6 Bridge Table row 3 (Theorem 4) and Section 7 Frontier Ledger
    check(
        r"d_{\mathrm{NS}} \ge 4" in rows_s6[3][3] and r"d_{\mathrm{NS}} < 12" in rows_s6[3][3],
        "Bridge table row 3 (Theorem 4) missing d_NS >= 4 / CONDITIONAL d_NS < 12 precision (M1)",
    )
    sec7 = extract_section(ms_txt, "## 7.", "## 8.")
    check(
        r"d_{\mathrm{NS}} \ge 4" in sec7 and r"d_{\mathrm{NS}} < 12" in sec7,
        "Section 7 Frontier Ledger missing d_NS >= 4 / CONDITIONAL d_NS < 12 precision (M1)",
    )


# =============================================================================
# STAGE 3: 15 REAL-PATH BUILT-IN PLANTED PYTHON MUTATION CONTROLS
# =============================================================================

def expect_reject(name: str, fn, expected_substr: str) -> None:
    try:
        fn()
    except VerificationError as exc:
        msg = str(exc)
        check(
            expected_substr.lower() in msg.lower(),
            f"Planted control {name} failed with unexpected error {msg!r} (expected {expected_substr!r})",
        )
        return
    fail(f"Planted negative control {name} was NOT rejected!")


def verify_planted_python_controls(mod1: dict, mod2: dict, mod3: dict, mod4: dict) -> int:
    ms_txt = (ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8")
    rd_txt = (ROOT / "README.md").read_text(encoding="utf-8")

    # M01: Drop one generator row from the real sparse cubic RREF (s=14, R3=20)
    def m01():
        check_cubic_rref(mod1["cubic_gens"][:-1], mod1["cubic_ring"])

    # M02: Corrupt a vertex in an edge of the real linear c=3, n=28 hypergraph
    def m02():
        edges28, _ = mod2["edges"]["c3_28"]
        bad = list(edges28)
        u, v, w = bad[0]
        bad[0] = tuple(sorted((u, v, (w + 1) % 28 if (w + 1) % 28 not in (u, v) else (w + 2) % 28)))
        validate_linear_3uniform(bad, 28, 3)

    # M03: Make real linear c=2, n=43 hypergraph non-linear (inject a 2-overlap keeping regularity)
    def m03():
        edges43, _ = mod2["edges"]["c2_43"]
        e0 = edges43[0]
        # Find an edge sharing 0 vertices with e0, swap two vertices to create a shared pair
        bad = list(edges43)
        for idx in range(1, len(bad)):
            if not (set(e0) & set(bad[idx])):
                e1 = bad[idx]
                # Find another edge sharing e0[0], swap its vertex into e1 to create ov2 > 0
                bad[0] = tuple(sorted((e0[0], e0[1], e1[2])))
                bad[idx] = tuple(sorted((e1[0], e1[1], e0[2])))
                if count_2overlaps(bad) > 0:
                    break
        if count_2overlaps(bad) == 0:
            # Direct pair duplication with degree preserved by swapping across a 2-edge pair
            bad = list(edges43)
            e_a = bad[0]
            for j in range(1, len(bad)):
                if len(set(e_a) & set(bad[j])) == 1:
                    sh = (set(e_a) & set(bad[j])).pop()
                    oa = [x for x in e_a if x != sh]
                    ob = [x for x in bad[j] if x != sh]
                    bad[j] = tuple(sorted((sh, oa[0], ob[1])))
                    bad[0] = tuple(sorted((sh, oa[1], ob[0])))
                    break
        validate_linear_3uniform(bad, 43, 2)

    # M04: Perturb loose-triangle count T_3 by +1 inside the real Euler/matching verifier on c=3, n=28
    def m04():
        edges28, _ = mod2["edges"]["c3_28"]
        verify_matching_and_euler_identities(edges28, 28, 3, t3_override=mod2["c3"][28]["T3"] + 1)

    # M05: Drop a degree-2 pivot row from the real c=2, n=43 F_2 RREF basis
    def m05():
        edges43, A43 = mod2["edges"]["c2_43"]
        res_bad, _ = eval_free_deg3(edges43, A43, 43, 2, drop_b2_pivot=True)
        check(res_bad["dual3"] == 27 and res_bad["drops"] == 511, f"Dropped RREF pivot altered dual3={res_bad['dual3']}")

    # M06: Flip a single entry of the real Q_4 (s=8) truth table and run real F_2 annihilator RREF
    def m06():
        vals_even = [symp_q(x, 4) for x in range(256)]
        vals_even[0] ^= 1
        vals_odd = [1 ^ v for v in vals_even]
        check_symp_rank_tables(4, vals_even, vals_odd)

    # M07: Flip a single entry of the real 1 + Q_3 (s=6) truth table and check principal ideal
    def m07():
        vals_even = [symp_q(x, 3) for x in range(64)]
        vals_odd = [1 ^ v for v in vals_even]
        vals_odd[7] ^= 1
        check_symp_rank_tables(3, vals_even, vals_odd)

    # M08: Drop the linear y_0 term from Arf-1 form at t=3 and run real F_2 annihilator RREF
    def m08():
        bad_arf1 = [(((x >> 1) & 1) ^ ((x & 1) & ((x >> 1) & 1)) ^ symp_q(x >> 2, 2)) for x in range(64)]
        check_arf1_t3(bad_arf1)

    # M09: Flip one truth-table entry of composite OR_2(Q_2, Q_2) (s=8) and run real RREF
    def m09():
        bad_or2 = list(mod3["vals_or2"])
        bad_or2[0] ^= 1
        check_composite_or2_nand2(mod3["vals_nand2"], bad_or2)

    # M10: Corrupt the weight of a degree-2 Boolean function on s=4 (drop one support point -> wt=3 < 4)
    def m10():
        # f(x) = (1 + x0)(1 + x1) has degree 2 and exact weight 4 on s=4
        tt = [1 if ((x & 3) == 0) else 0 for x in range(16)]
        tt[0] = 0  # wt drops to 3 while claimed degree stays 2
        check_rm_single_function(tt, 4, claimed_deg=2)

    # M11: Alter mon_dim count by +1 at (s=10, d=0) and run the real step-r grid checker
    def m11():
        def bad_mon_dim(s: int, d: int) -> int:
            return mon_dim(s, d) + (500 if (s == 10 and d == 0) else 0)
        check_step_r_inequality_grid(mon_dim_fn=bad_mon_dim)

    # M12: Perturb a single cell (dual_3 = 855 -> 856) in MANUSCRIPT.md and run real structured parity
    def m12():
        bad_ms = ms_txt.replace("| **`855`** | **`855`** |", "| **`855`** | **`856`** |", 1)
        verify_documents_parity(bad_ms, rd_txt, mod1, mod2, mod3, mod4)

    # M13: Inject forbidden "unconditional" next to Seam-1B in README.md and run real structured parity
    def m13():
        bad_rd = rd_txt.replace("yields a **`CONDITIONAL`** narrow-regime Seam-1B gate lower bound",
                                "yields an unconditional narrow-regime Seam-1B gate lower bound", 1)
        verify_documents_parity(ms_txt, bad_rd, mod1, mod2, mod3, mod4)

    # M14: Pass a mutated non-linear n=26 edge list to the real hypergraph validator
    def m14():
        e26_min, _ = mod2["edges"]["c3_26_min"]
        bad26 = list(e26_min)
        bad26[0] = bad26[1]  # duplicate edge breaks linearity and distinct-edge invariant
        validate_linear_3uniform(bad26, 26, 3)

    # M15: Inject M1 regression claiming d_NS = 4 in MANUSCRIPT.md and run real structured parity
    def m15():
        bad_ms = ms_txt.replace(r"d_{\mathrm{NS}} \ge 4", r"d_{\mathrm{NS}} = 4", 1)
        verify_documents_parity(bad_ms, rd_txt, mod1, mod2, mod3, mod4)

    controls = [
        ("M01_mutated_cubic_rref_drop_row", m01, "mismatch"),
        ("M02_mutated_hypergraph_corrupt_edge", m02, "regularity"),
        ("M03_mutated_hypergraph_non_linear_ov2", m03, "violated"),
        ("M04_mutated_euler_perturbed_T3", m04, "loose-triangle identity failed"),
        ("M05_mutated_c2_n43_drop_rref_pivot", m05, "dropped rref pivot"),
        ("M06_mutated_symp_Q4_flip_truth_entry", m06, "table mismatch"),
        ("M07_mutated_oddSymp_Q3_flip_truth_entry", m07, "table mismatch"),
        ("M08_mutated_arf1_missing_linear_term", m08, "arf-1 t=3 mismatch"),
        ("M09_mutated_composite_OR2_flip_entry", m09, "or_2(q_2,q_2) mismatch"),
        ("M10_mutated_rm_s4_weight_below_floor", m10, "rm minimum-weight violation"),
        ("M11_mutated_monDim_step_r_grid", m11, "step-r inequality failed"),
        ("M12_mutated_manuscript_table_cell", m12, "theorem 2 table row"),
        ("M13_mutated_readme_unconditional_seam1b", m13, "forbidden phrase"),
        ("M14_mutated_n26_duplicate_edge", m14, "duplicate edge"),
        ("M15_mutated_manuscript_dNS_eq_4_regression", m15, "forbidden phrase"),
    ]
    for name, fn, expected_substr in controls:
        expect_reject(name, fn, expected_substr)
    return len(controls)


# =============================================================================
# STAGE 4: LIVE LEAN 4.34.1 WITH B3+ PINNING AND B4+ FAIL-CLOSED LOCATOR
# =============================================================================

def _verify_lean_version(lean_path_str: str, source_label: str) -> tuple[str, str, str]:
    lean_exe = Path(lean_path_str).resolve()
    lean_dir = str(lean_exe.parent)
    env = os.environ.copy()
    existing_path = env.get("PATH", "")
    env["PATH"] = f"{lean_dir}{os.pathsep}{existing_path}" if existing_path else lean_dir
    try:
        proc = subprocess.run(
            [str(lean_exe), "--version"],
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
            check=False,
        )
    except OSError as exc:
        fail(f"Failed to execute {source_label} binary {lean_exe}: {exc}")
    out = (proc.stdout + proc.stderr).strip()
    ver_line = out.splitlines()[0] if out else ""
    m_ver = LEAN_VERSION_RX.match(ver_line)
    parsed_ver = m_ver.group(1) if m_ver is not None else None
    check(
        proc.returncode == 0 and parsed_ver == EXPECTED_LEAN_VERSION,
        f"{source_label} binary {lean_exe} did not report exact Lean == {EXPECTED_LEAN_VERSION} "
        f"(rc={proc.returncode}, parsed={parsed_ver!r}, output={ver_line!r})",
    )
    lean_sha256 = sha256_file(lean_exe)
    return str(lean_exe), ver_line, lean_sha256


def locate_lean_4341(explicit_lean: str | None) -> tuple[str, str, str]:
    """Strictly fail-closed Lean 4.34.1 locator (B4+): zero silent fallback for --lean or LEAN_BIN."""
    if explicit_lean is not None:
        p = Path(explicit_lean)
        check(bool(explicit_lean.strip()) and p.is_file(), f"--lean binary not found: {explicit_lean!r}")
        return _verify_lean_version(str(p.resolve()), "--lean")

    env_lean = os.environ.get("LEAN_BIN")
    if env_lean is not None:
        p = Path(env_lean)
        check(bool(env_lean.strip()) and p.is_file(), f"LEAN_BIN binary not found: {env_lean!r}")
        return _verify_lean_version(str(p.resolve()), "LEAN_BIN")

    candidates: list[Path] = []
    which_lean = shutil.which("lean")
    if which_lean:
        candidates.append(Path(which_lean))
    home = Path.home()
    for rel in (
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean.exe",
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean",
        ".elan/bin/lean.exe",
        ".elan/bin/lean",
    ):
        candidates.append(home / rel)

    seen: set[str] = set()
    for cand in candidates:
        if not cand.is_file():
            continue
        cstr = str(cand.resolve())
        if cstr in seen:
            continue
        seen.add(cstr)
        try:
            return _verify_lean_version(cstr, "auto-detected lean")
        except VerificationError:
            continue

    fail(f"Lean {EXPECTED_LEAN_VERSION} binary not found (pass --lean, set LEAN_BIN, or pass --skip-lean)")
    return "", "", ""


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
        timeout=30,
        check=False,
    )
    check(
        pref.returncode == 0 and bool(pref.stdout.strip()),
        f"lean --print-prefix failed (rc={pref.returncode}): {pref.stdout} {pref.stderr}",
    )
    env["LEAN_SYSROOT"] = pref.stdout.strip()
    return env


def verify_lean_live(cli_lean: str | None = None) -> dict:
    lean_bin, ver_line, lean_sha256 = locate_lean_4341(cli_lean)
    with tempfile.TemporaryDirectory(prefix="gcy_ens_count3_lean_") as tmp:
        tdir = Path(tmp)
        for p in (ROOT / "lean").glob("*.lean"):
            shutil.copyfile(p, tdir / p.name)
        env = build_lean_env(lean_bin, tdir)

        # 1. Compile ENSCount3.lean with -DwarningAsError=true
        cproc = subprocess.run(
            [lean_bin, "-R", str(tdir), "-DwarningAsError=true",
             "-o", str(tdir / "ENSCount3.olean"), str(tdir / "ENSCount3.lean")],
            cwd=str(tdir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        check(
            cproc.returncode == 0 and not cproc.stdout.strip() and not cproc.stderr.strip(),
            f"Lean compile failed (rc={cproc.returncode}): {cproc.stdout}\n{cproc.stderr}",
        )

        # 2. Compile paired 5/5 true twins with -DwarningAsError=true (same decide/rfl tactics!)
        twproc = subprocess.run(
            [lean_bin, "-R", str(tdir), "-DwarningAsError=true",
             str(tdir / "ENSCount3_planted_twins_ok.lean")],
            cwd=str(tdir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        check(
            twproc.returncode == 0 and not twproc.stdout.strip() and not twproc.stderr.strip(),
            f"Paired true twins compile failed (rc={twproc.returncode}): {twproc.stdout}\n{twproc.stderr}",
        )

        # 3. Kernel replay with trustLevel=0 and B3+ target+helper canonical emission
        rproc = subprocess.run(
            [lean_bin, "--run", str(tdir / "CheckReplay.lean"), "--emit-canonical", "ENSCount3"] + LEAN_TARGETS,
            cwd=str(tdir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        check(
            rproc.returncode == 0,
            f"CheckReplay failed (rc={rproc.returncode}): {rproc.stdout}\n{rproc.stderr}",
        )
        check("Classical.choice" not in rproc.stdout, f"Disallowed Classical.choice in replay output: {rproc.stdout}")
        out_lines = [ln.strip() for ln in rproc.stdout.splitlines() if ln.strip()]

        expected_summary = (
            f"KERNEL_REPLAY_OK module=ENSCount3 constants={EXPECTED_LEAN_CONSTANTS} "
            f"targets={len(LEAN_TARGETS)} pinnedTypes={len(PINNED_LEAN_TARGET_TYPE_SHA256)} "
            f"pinnedHelpers={len(PINNED_LEAN_HELPER_DEF_SHA256)} allLocalClassicalChoice=0 trustLevel=0"
        )
        check(expected_summary in out_lines, f"Missing replay summary {expected_summary!r}")

        decl_lines = [ln for ln in out_lines if ln.startswith("DECL_OK ")]
        check(len(decl_lines) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}")
        seen_decls: set[str] = set()
        for dl in decl_lines:
            m = re.fullmatch(r"DECL_OK (\S+) axioms=\[(.*?)\] type_sha256=([0-9a-f]{64})", dl)
            check(m is not None, f"Malformed DECL_OK line: {dl}")
            decl_name, ax_str, type_hash = m.group(1), m.group(2).strip(), m.group(3)
            check(decl_name in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected target declaration: {decl_name}")
            actual_axs = set() if not ax_str else {x.strip() for x in ax_str.split(",") if x.strip()}
            expected_axs = PINNED_LEAN_TARGET_EXACT_AXIOMS[decl_name]
            check(
                actual_axs == expected_axs,
                f"Exact axiom set mismatch on {decl_name}: got {sorted(actual_axs)}, expected {sorted(expected_axs)}",
            )
            check(
                type_hash == PINNED_LEAN_TARGET_TYPE_SHA256[decl_name],
                f"Pinned kernel Expr type hash mismatch on {decl_name}: got {type_hash}",
            )
            seen_decls.add(decl_name)
        check(seen_decls == set(LEAN_TARGETS), f"Target set mismatch: {sorted(seen_decls)}")

        # Independent Python SHA-256 cross-check of ALL canonical targets AND ALL transitive local helpers
        seen_canon_targets: set[str] = set()
        seen_canon_helpers: set[str] = set()
        for ln in out_lines:
            if ln.startswith("CANONICAL_TARGET "):
                _, nm, sig = ln.split(" ", 2)
                check(nm in PINNED_LEAN_TARGET_TYPE_SHA256, f"Unexpected canonical target: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                check(
                    py_h == PINNED_LEAN_TARGET_TYPE_SHA256[nm],
                    f"Python SHA-256 mismatch on CANONICAL_TARGET {nm}: {py_h}",
                )
                seen_canon_targets.add(nm)
            elif ln.startswith("CANONICAL_HELPER "):
                _, nm, sig = ln.split(" ", 2)
                check(nm in PINNED_LEAN_HELPER_DEF_SHA256, f"Unexpected canonical helper: {nm}")
                py_h = hashlib.sha256(sig.encode("utf-8")).hexdigest()
                check(
                    py_h == PINNED_LEAN_HELPER_DEF_SHA256[nm],
                    f"Python SHA-256 mismatch on CANONICAL_HELPER {nm}: {py_h}",
                )
                seen_canon_helpers.add(nm)
        check(
            seen_canon_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256.keys()),
            f"Missing canonical target emissions: {sorted(set(PINNED_LEAN_TARGET_TYPE_SHA256) - seen_canon_targets)}",
        )
        check(
            seen_canon_helpers == set(PINNED_LEAN_HELPER_DEF_SHA256.keys()),
            f"Missing canonical helper emissions: {sorted(set(PINNED_LEAN_HELPER_DEF_SHA256) - seen_canon_helpers)}",
        )

        # 4. Run 5/5 planted_fail Lean negative controls and verify BOTH rc != 0 AND expected tactic diagnostics
        for planted_fail_file, expected_tokens in PLANTED_LEAN_EXPECTED_ERRORS:
            pf = tdir / planted_fail_file
            pproc = subprocess.run(
                [lean_bin, "-R", str(tdir), str(pf)],
                cwd=str(tdir),
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
            p_out = (pproc.stdout + "\n" + pproc.stderr).strip()
            check(pproc.returncode != 0, f"Planted Lean control {planted_fail_file} unexpectedly compiled with exit 0")
            for tok in expected_tokens:
                check(
                    tok in p_out and ("error:" in p_out),
                    f"Planted Lean control {planted_fail_file} failed without expected diagnostic {tok!r}; output:\n{p_out}",
                )

    return {
        "lean_version": ver_line,
        "lean_path": lean_bin,
        "lean_sha256": lean_sha256,
        "constants": EXPECTED_LEAN_CONSTANTS,
        "targets": len(LEAN_TARGETS),
        "helpers": len(PINNED_LEAN_HELPER_DEF_SHA256),
        "planted_fails": len(PLANTED_LEAN_EXPECTED_ERRORS),
    }


# =============================================================================
# CLI ENTRYPOINT
# =============================================================================

def main() -> int:
    parser = argparse.ArgumentParser(description="Standalone offline verifier for gcy-ens-count3-v1 (GCY-2).")
    parser.add_argument("--skip-lean", action="store_true", help="Skip live Lean 4.34.1 compilation/replay.")
    parser.add_argument("--lean", default=None, help="Explicit fail-closed path to Lean 4.34.1 binary.")
    args = parser.parse_args()

    t_all = time.perf_counter()
    try:
        t0 = time.perf_counter()
        verify_self_no_asserts()
        verify_manifest_and_hashes()
        verify_lean_static_zero_escapes()
        print(
            f"[PASS] Stage 0 Integrity ({time.perf_counter() - t0:.2f}s): 0 AST asserts | "
            f"14 files & 2 dirs | 13/13 SHA256SUMS | 9/9 pinned Lean files | 0 Lean escapes"
        )

        if args.skip_lean:
            print("[SKIP] Stage 1 Live Lean 4.34.1 skipped (--skip-lean)")
        else:
            t_lean = time.perf_counter()
            lean_res = verify_lean_live(args.lean)
            print(
                f"[PASS] Stage 1 Live Lean ({time.perf_counter() - t_lean:.2f}s): {lean_res['lean_version']} | "
                f"binary={lean_res['lean_path']} | sha256={lean_res['lean_sha256']} | "
                f"{lean_res['constants']} constants | 0 Classical.choice across all local decls | "
                f"{lean_res['targets']}/{lean_res['targets']} targets (exact == axioms + B3 SHA-256) | "
                f"{lean_res['helpers']}/{lean_res['helpers']} helpers (B3+ SHA-256) | "
                f"5/5 true twins OK | {lean_res['planted_fails']}/{lean_res['planted_fails']} planted fails refuted with diagnostics"
            )

        t1 = time.perf_counter()
        mod1 = verify_module1_step_r()
        print(
            f"[PASS] Module 1 ({time.perf_counter() - t1:.2f}s): Step-r grid (r=1..6, s<=30), "
            f"ceilings (11,48,97,144), cubic RREF ({mod1['cubic_dual4']}/{mod1['cubic_dim4']})"
        )

        t2 = time.perf_counter()
        mod3 = verify_module3_nonfactorable()
        print(
            f"[PASS] Module 3 ({time.perf_counter() - t2:.2f}s): Symplectic t=1..4 tables, "
            f"dummy lifts (19/7, 60/36), Arf-1 (t=3), NAND_2/OR_2 RREF"
        )

        t3 = time.perf_counter()
        mod4 = verify_module4_reed_muller()
        print(
            f"[PASS] Module 4 ({time.perf_counter() - t3:.2f}s): Exhaustive s=1..4 RM "
            f"({mod4['total_exhaustive']} nonzero funcs), {mod4['random_checked']} random s=10/12 checks, "
            f"illustrative Seam-1B arithmetic (d_NS>=4 computed, M>=256 conditional)"
        )

        t4 = time.perf_counter()
        mod2 = verify_module2_seam3()
        print(
            f"[PASS] Module 2 ({time.perf_counter() - t4:.2f}s): Linear c=2 (6 sizes) + c=3 (5 sizes + "
            f"n=26 SA T3=785) exact F_2 RREF & Goodman floor 702"
        )

        t5 = time.perf_counter()
        ms_txt = (ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8")
        rd_txt = (ROOT / "README.md").read_text(encoding="utf-8")
        verify_documents_parity(ms_txt, rd_txt, mod1, mod2, mod3, mod4)
        print(
            f"[PASS] Stage 3 Structured Parity ({time.perf_counter() - t5:.2f}s): "
            f"MANUSCRIPT.md <-> README.md <-> Computed tables exact parity"
        )

        t6 = time.perf_counter()
        n_ctrl = verify_planted_python_controls(mod1, mod2, mod3, mod4)
        print(
            f"[PASS] Stage 4 Planted Python Controls ({time.perf_counter() - t6:.2f}s): "
            f"{n_ctrl}/{n_ctrl} real-path mutation controls rejected"
        )

        elapsed = time.perf_counter() - t_all
        print(f"ELAPSED_SEC={elapsed:.2f}")
        if args.skip_lean:
            print("GCY_ENS_COUNT3_V1_PYTHON_PASS")
        else:
            print("GCY_ENS_COUNT3_V1_ALL_PASS")
        return 0
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
