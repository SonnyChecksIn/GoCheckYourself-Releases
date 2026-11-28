#!/usr/bin/env python3
"""Standalone zero-assert, zero-dependency exact-stdlib offline verifier for gcy-p72-ens-foundations-f2-v1.

Verifies Algebraic Proof Complexity Foundations over F_2 (Degree-Five Floor Thm A, Two-Bit Preservation
Thm C2, Product Survival Thm P / Cor P2, Column Theorem Thm I / I_D, Completion Floor Thm G,
Functional ~PHP_n G5/G6, TableDesigns, Pvnp Pair Survival, and Finite Witness Certificates):
  - Stage 0: AST assert count == 0, exact bundle file/directory manifest (10 files, 3 dirs),
             SHA256SUMS.txt (9/9 sealed files), and pinned SHA-256 of both JSON data certificates.
  - Stage 1: Exact F_2 witness certificate replay on data/ens_witness_certificates.json:
             SmallData (n_old=6, D=3, |ell0|=22, pseudo-completions phi1/phi2, RREF dim R_3=41=dim C_3),
             Height-4 Horn Pyramid H_4 (n_old=15, D=5, |ell0|=1,171 killing all 12,856 base rows,
             refusals cert2/3/4 = 11/10/17 rows, 502-row sum certificate 129+69+194+110 summing to 1,
             and exact D=6 RREF over 35,424 rows of rank 9,907 proving 1 in R_6(H_4)),
             and Height-5 Horn Pyramid H_5 (n_old=21, 279-row D=7 ext refutation, deg-2 completion
             sigma giving Thm G D*=13, direct 262-row D=8 base refutation, and exact 97,675-state
             reversible-pebbling Comp_7(0) base design killing all 688,325 admitted D=7 base rows).
  - Stage 2: Exact F_2 benchmark replay on data/f2_exact_benchmarks.json:
             Functional ~PHP_2..4 exact NS degrees (2, 3, 4) & RREF dims, Prop G6 parity obstruction
             table (12 pairs), exhaustive Two-Point Lemma & 3-var affine impossibility + 6 min completion
             degrees, 7 RREF preservation checks (Thm A D=1..4 & Thm C2 D=1..3), TwoBit.Three sharpness
             (D=4: 5=5, D=5: 11<12 gap=1, 13-row cert for q), TableDesigns truth tables, and 7 finite-field
             pair-survival exact matrix counts + cleared-denominator fiber identity.
  - Stage 3: Strict parity across computed constants, Lean target axioms, Lean source header
             comment, MANUSCRIPT.md, and README.md.
  - Stage 4: 9/9 isolated `python -O -I` planted negative controls rejected (exit 1).
  - Stage 5: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true),
             trustLevel = 0 kernel replay (CheckReplay.lean --emit-canonical), independent Python
             SHA-256 re-hashing of all 12 pinned theorem types and 241 transitive
             local helpers, live Bridge & Lean-header axiom cross-check (0 Classical.choice), and
             6/6 standalone planted Lean controls individually refuted by kernel `decide`.

Standard library only; 0 Python AST assert statements; writes 0 bytes inside unpacked bundle.
"""

import argparse
import ast
from collections import deque
import hashlib
import itertools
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

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = BUNDLE_ROOT / "data"
LEAN_DIR = BUNDLE_ROOT / "lean"
WITNESSES_PATH = DATA_DIR / "ens_witness_certificates.json"
BENCH_PATH = DATA_DIR / "f2_exact_benchmarks.json"
MANUSCRIPT_PATH = BUNDLE_ROOT / "MANUSCRIPT.md"
README_PATH = BUNDLE_ROOT / "README.md"
SHA256SUMS_PATH = BUNDLE_ROOT / "SHA256SUMS.txt"

EXPECTED_WITNESSES_SHA256 = "a4594b4eab1d33da385778686fa1948841f6aca738854048c6029a923c0bca70"
EXPECTED_BENCH_SHA256 = "432e7c68a492412f53666037c305e616439239c30e7c749f0abfecd13d1d67c7"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 1465
EXPECTED_EMPTY_COUNT = 0
EXPECTED_PROPEXT_COUNT = 0
EXPECTED_QUOT_COUNT = 1
EXPECTED_PQ_COUNT = 11

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/ens_witness_certificates.json",
    "data/f2_exact_benchmarks.json",
    "lean/CheckReplay.lean",
    "lean/EnsFoundationsF2Certified.lean",
    "lean/EnsFoundationsF2Certified_planted_fail.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

LEAN_TARGETS = [
    "EnsFoundationsF2Certified.boolean_ring_and_row_calculus_foundations",
    "EnsFoundationsF2Certified.theorem_a_degree_five_floor",
    "EnsFoundationsF2Certified.theorem_c2_two_bit_preservation",
    "EnsFoundationsF2Certified.theorem_p_product_survival_and_cor_p2_inert",
    "EnsFoundationsF2Certified.theorem_i_column_theorem_all_degrees",
    "EnsFoundationsF2Certified.theorem_g_completion_floor_and_mixed_substitution",
    "EnsFoundationsF2Certified.php_restriction_monotonicity_gateway_and_parity_obstruction",
    "EnsFoundationsF2Certified.table_designs_sections_stifling_and_retraction",
    "EnsFoundationsF2Certified.pair_survival_exact_counting_bounds",
    "EnsFoundationsF2Certified.small_column_theorem_product_survival_witness",
    "EnsFoundationsF2Certified.horn_pyramid_h4_degree_five_drop_and_refusals",
    "EnsFoundationsF2Certified.horn_pyramid_h5_completion_floor_certificate",
]

EXPECTED_TARGET_AXIOMS = {
    "EnsFoundationsF2Certified.boolean_ring_and_row_calculus_foundations": "propext, Quot.sound",
    "EnsFoundationsF2Certified.theorem_a_degree_five_floor": "propext, Quot.sound",
    "EnsFoundationsF2Certified.theorem_c2_two_bit_preservation": "propext, Quot.sound",
    "EnsFoundationsF2Certified.theorem_p_product_survival_and_cor_p2_inert": "propext, Quot.sound",
    "EnsFoundationsF2Certified.theorem_i_column_theorem_all_degrees": "propext, Quot.sound",
    "EnsFoundationsF2Certified.theorem_g_completion_floor_and_mixed_substitution": "propext, Quot.sound",
    "EnsFoundationsF2Certified.php_restriction_monotonicity_gateway_and_parity_obstruction": "propext, Quot.sound",
    "EnsFoundationsF2Certified.table_designs_sections_stifling_and_retraction": "Quot.sound",
    "EnsFoundationsF2Certified.pair_survival_exact_counting_bounds": "propext, Quot.sound",
    "EnsFoundationsF2Certified.small_column_theorem_product_survival_witness": "propext, Quot.sound",
    "EnsFoundationsF2Certified.horn_pyramid_h4_degree_five_drop_and_refusals": "propext, Quot.sound",
    "EnsFoundationsF2Certified.horn_pyramid_h5_completion_floor_certificate": "propext, Quot.sound",
}

PINNED_LEAN_TARGET_TYPE_SHA256 = {
    "EnsFoundationsF2Certified.boolean_ring_and_row_calculus_foundations": "d63b883f33b2c6125331b8410d907c65c64b0e44bbb2683612f14dc516edb922",
    "EnsFoundationsF2Certified.theorem_a_degree_five_floor": "5384d8b92ae8288292dc818926ce1499a313fe81f5393c0acdf2a135c58894b0",
    "EnsFoundationsF2Certified.theorem_c2_two_bit_preservation": "dfceb2f22e6da935f018def71d0ef5474acf99a4f1d7fb7c2b0172761033436d",
    "EnsFoundationsF2Certified.theorem_p_product_survival_and_cor_p2_inert": "51da5748e003cfb64e572a7f401d11ee1583bf9d8c53e8c79d1d545d309baa07",
    "EnsFoundationsF2Certified.theorem_i_column_theorem_all_degrees": "c7037fe465559c545b3825ff4b5a6c6fad748b891b6a061a981cb9e38677bd89",
    "EnsFoundationsF2Certified.theorem_g_completion_floor_and_mixed_substitution": "7c9a364b044e4a1fd5176ba6d97c26eaf28c04bcf247acf6c4f4c5ad2ca469fa",
    "EnsFoundationsF2Certified.php_restriction_monotonicity_gateway_and_parity_obstruction": "81d1f78fb43c9176c967982026e6533fa25f33bb8491a9d3b7b07ca3956fc8f2",
    "EnsFoundationsF2Certified.table_designs_sections_stifling_and_retraction": "4281e1f1e59da70ba93af044fc4f2da66104a6d2440824b77cb0cba1993db479",
    "EnsFoundationsF2Certified.pair_survival_exact_counting_bounds": "85832d142cd04bf80a3fffd9d06e9ba101e86478bac01ba56f3f01d3cea60684",
    "EnsFoundationsF2Certified.small_column_theorem_product_survival_witness": "a201b4b5a9265651a5f3e208890a2dbb97dafa36bfbb061f7b0b4f7c281bd2bc",
    "EnsFoundationsF2Certified.horn_pyramid_h4_degree_five_drop_and_refusals": "173c024bb9d66ff6cd0393b48f6f04a8ea37eb1b91586c457a73f01e483ddfe4",
    "EnsFoundationsF2Certified.horn_pyramid_h5_completion_floor_certificate": "87fdcbf809bc5c1305893e2c6f3b07787bf0523353c7735fd47c0dc056b10ae0",
}

PINNED_LEAN_HELPER_DEF_SHA256 = {
    "EnsFoundationsF2Certified.BPoly": "1a1ba7a5f4ad2e6c028c899fffb27ebbf7aade04a0d715cee622c26411a7e7bc",
    "EnsFoundationsF2Certified.BPoly.DegLE": "5ac3a4dbb0aff9809a06cbbeaf284fbc22f921733cffd4beb060a41ce72dd729",
    "EnsFoundationsF2Certified.BPoly.VarsIn": "c6a16551183c0a42b6598b404f95ef27ff69a88cdab4bdff7f3caf5e0531368c",
    "EnsFoundationsF2Certified.BPoly.X": "50b6b20b27d957ab538d7ec1812ad1a5aec542d00fbaf8631193b58c8ab6ea67",
    "EnsFoundationsF2Certified.BPoly.X._proof_1": "1aec5bd88e775af4e68838ec18ac8a89f8e4c0f416b7b37f4977621dc07555c1",
    "EnsFoundationsF2Certified.BPoly.Xv": "bcc575cb6a441e57815cffd80020f6964d7edebab1e941348fb3afcd169b0469",
    "EnsFoundationsF2Certified.BPoly.add": "70eb80f9b63a991ace1a208ef9257506721fd91c407b37d3ed59269ca053f943",
    "EnsFoundationsF2Certified.BPoly.add._proof_1": "92b2bbfe2edc797efda3e8b1315fb6afa9d808cffa147c4e2b315edb667bec36",
    "EnsFoundationsF2Certified.BPoly.deg": "549ebe2f4407de9a66a8f908ddc4e2d6a1dc3302e7f18241db2c5af9990cdd46",
    "EnsFoundationsF2Certified.BPoly.evalAt": "186aed0f9b7e42016c36c2a932258cd962415db33712f7e4408ca2783c78e9cf",
    "EnsFoundationsF2Certified.BPoly.evalMonoAt": "e90983f7a6f7aa577aa9547baf89426b5180a5b1dddb5a459d989cdf120af745",
    "EnsFoundationsF2Certified.BPoly.evalMonoAtAux": "5bd03d12ceec367bf3baa44161bcaa0fa30de24f08856e4aa0f0b709839d48aa",
    "EnsFoundationsF2Certified.BPoly.evalMonoAtAux._unary": "2c183855c470fc15e7fb682746dcde415342eac37be41342a1001ae6342420e5",
    "EnsFoundationsF2Certified.BPoly.evalMonoAtAux._unary._proof_1": "7affaac5660ba78c9980d6ad7c0fa62b3ad8ccb9ac9c511c8501baaf6ed33170",
    "EnsFoundationsF2Certified.BPoly.linMap": "e6303616d78d1d0ba50d768358d7bb69a1b7a9a237d452840a09fe3c9cff803d",
    "EnsFoundationsF2Certified.BPoly.mk": "8c697563643c7069a45cd7d8c0581d296157db7eed86c251597032c828f1ba4b",
    "EnsFoundationsF2Certified.BPoly.mul": "671c7887a47936f74f4362cd59d7a00428325a4292f6e36cd208e650ef994e0e",
    "EnsFoundationsF2Certified.BPoly.mulMono": "65b15dca05ac7e32a746b69fb542c4a09943089fb8b7a4f3bf3f87db538cf15b",
    "EnsFoundationsF2Certified.BPoly.ofList": "f5015b12b9377f5c2f5c8a8659d41c35815b0ddcfeecd199ec117f7c57870b80",
    "EnsFoundationsF2Certified.BPoly.one": "1852c9b3216f32e0faf32d582e428ecd70c667790031751b388bb7b512963d52",
    "EnsFoundationsF2Certified.BPoly.prodList": "60611eaf7b3e668a9a5b981cfac57d79df62c9bad076c722bbe704aedcb32a3a",
    "EnsFoundationsF2Certified.BPoly.prodList._f": "4cf8c5ec669a711a66addf895eeb2b35560970e2f430a40f92f436eaa06c5bf7",
    "EnsFoundationsF2Certified.BPoly.selSubst": "7f20e9a96272d0202bbbe737019743f819bdcf24ae87b0c805c7f2dbd48ddb84",
    "EnsFoundationsF2Certified.BPoly.sorted": "d41b0d3abc083b525e8ab3de475ee905ccdb2abe415268a2eebe45473064154f",
    "EnsFoundationsF2Certified.BPoly.subst": "10fb7fb74c3d925311889e97204776685e7257455a4ba98400304b7739c23c6c",
    "EnsFoundationsF2Certified.BPoly.substMono": "9b4e418ae596b58e675180dd5cd431db52ebab53f56dc7cc8da84835ccc081e4",
    "EnsFoundationsF2Certified.BPoly.substMonoAux": "46e1fcc86572376d7363b351551e81e501c7a2525ab9e082b93e35c2825a8d1b",
    "EnsFoundationsF2Certified.BPoly.substMonoAux._unary": "dc2b25b337f20f46f057602e8ae32dac34ea19c458906bd989337f31e63fcde9",
    "EnsFoundationsF2Certified.BPoly.substMonoAux._unary._proof_1": "e993abf178fab0378de788858b24373a006b496df13264a2e898b72bd3f3bba1",
    "EnsFoundationsF2Certified.BPoly.sumList": "71cbcead9de937aea4e04529a0f3326db2b6ed64e5375f32dc5efa7a87175420",
    "EnsFoundationsF2Certified.BPoly.sumList._f": "abe6fe55229d064d93c731ec6ad0647069b623afd2c0fb4aa3249a585d4588e2",
    "EnsFoundationsF2Certified.BPoly.sumList.match_1": "d50c570977a7e4fdca56eea4ee58d2247c085bc1db3b51297de1a96487ce8cea",
    "EnsFoundationsF2Certified.BPoly.terms": "c1cdb78cb8e7a065584494bc2ba5eafaf9625a3cdbb9b75407cb01692dbc71a3",
    "EnsFoundationsF2Certified.BPoly.zero": "4099281c5d02c109b678d8e34ef738b6d21957e758b3c49d46150367b3d9d914",
    "EnsFoundationsF2Certified.BPoly.zero._proof_1": "eabcd206e35a1e75305f56a907b51f67e1fdc20f8905d25177fdfcce8c3c05c2",
    "EnsFoundationsF2Certified.BaseCompletion": "de8fc840d334ff45b6e21f49c6ea22888f2feac0d6bd226c2318b77e69ebffcd",
    "EnsFoundationsF2Certified.BaseCompletion.mk": "e50a751414c432fc8cb209e566b39d58b1e089b17f537995bfb21d1d9b99688a",
    "EnsFoundationsF2Certified.Block": "eea225f14593c0af503d27e77cd8716c33fd48eafdb86d52ec4e46bcebe81aa2",
    "EnsFoundationsF2Certified.Block.WF": "c10d51faf8c4c0d994e05f8ea50a75fb9b62ba1ebd1306521282d4e0f79da758",
    "EnsFoundationsF2Certified.Block.WF.mk": "adb4b0f9a16eb529e6ed25d2745df2e07f6fe97028de821a3b6f8dbb4c749723",
    "EnsFoundationsF2Certified.Block.argDeg": "240f5b2ce3908e2732561f103baebbedcfaf99adb3beb69b798989a9228e6412",
    "EnsFoundationsF2Certified.Block.args": "6e7b43b019a5a24f453247022f2e5852da73031bc244c0d7acfcad44b2c2b179",
    "EnsFoundationsF2Certified.Block.companions": "b3a9d9de369ef88e6a908bdc0e86b6f22edb8f50b822ea2c49f328a56370e1b3",
    "EnsFoundationsF2Certified.Block.factor": "5940fa770b9126017cba88908424374c5438431f281310902f17e5f828bb390e",
    "EnsFoundationsF2Certified.Block.h": "4cfeec7c027bf1a4cb278df12fe5f39df9cf3bd44ac32d546cbd9e819b5247d6",
    "EnsFoundationsF2Certified.Block.mk": "fb956d7fd2cce2c285731827a478ddb65965c509a5cf81468eea8faead268d42",
    "EnsFoundationsF2Certified.Block.sel": "3a710a09a043a4ad249570f65d222ffcaa4eecc6beada96d50c53a632e863853",
    "EnsFoundationsF2Certified.Block.selSum": "25f149043853fe0e7ab09bbc99f737debdbcefe387cff8efc3ac8b4a01cc1c16",
    "EnsFoundationsF2Certified.Block.selectors": "15541cf98628c5188a81a46b6f7d72d088f4ef018c3a6f24c3c6d0181e990643",
    "EnsFoundationsF2Certified.C": "892c06ec50cb9e445999f6002c8a126c4ac34183b6b8675eccdf93c18ac146d3",
    "EnsFoundationsF2Certified.Gen": "9516b8ba17a33687e881eb8c5d9b46fd0841e9288a0738b01f5d5eb7343e06a8",
    "EnsFoundationsF2Certified.Gen.charge": "41d7391a414b6c95af29d2b5017a4d973cc35112d1b1ffeae5ab263fe782c7a7",
    "EnsFoundationsF2Certified.Gen.mk": "ed4564e60cb2ef8db59910df5aaf43eb2df298fea5ca8c011ad5a8538ad3f49f",
    "EnsFoundationsF2Certified.Gen.poly": "f714106b321353347dcfc8dc7384cb52385db04683b9b03abdb7992a3faedfb2",
    "EnsFoundationsF2Certified.HasExtRefutation": "d2a37be991345405b05f5b610b2896ddd062843287220559ed1acaafaa2121eb",
    "EnsFoundationsF2Certified.IsBaseDesign": "551cbb964f0f5f5cbd360ee9626bd6f632e1b9cee06ca448ccaa88fde64dd7ed",
    "EnsFoundationsF2Certified.IsCompletion": "75150527063fab9c838e27cd3246479f712116a4720e664c1447e4bdc96cba4a",
    "EnsFoundationsF2Certified.IsCompletion.mk": "29406ffa89db2a7cfd3be73150732fdb087e9500d872695feab831a55167523b",
    "EnsFoundationsF2Certified.IsDesign": "cc480ca14f736a66bc100c853e4b885c5d542f1aabe6fe720e2bcbbaa0614fea",
    "EnsFoundationsF2Certified.IsHoleSymmetric": "583ac0ce617550708b6d6845b80e18f59a865fb9b7124606aff89510f4dbc5a4",
    "EnsFoundationsF2Certified.IsPseudoCompletion": "cec3e677b27a12e6fe597b567d545b8ef2e0e66de274111853ce5f76af0878ec",
    "EnsFoundationsF2Certified.IsPseudoCompletion.mk": "df5f0b4d9e2914961c738964a2c29de46144d311acde97e3ca094face7a13d35",
    "EnsFoundationsF2Certified.LevelPackage": "28c0a8a85413d58396a5dae5fa0bc3bbfb251758412874d5d821a3515ba0fafb",
    "EnsFoundationsF2Certified.LevelPackage.WF": "033f70e519b3067ab82a371073021d5bfbfbb92761d6af57f61a2b17a0a17ce0",
    "EnsFoundationsF2Certified.LevelPackage.levels": "a445cea10777722da39454ed4af2528eb6a56d7cb38cd7b35987af35f7dd4c07",
    "EnsFoundationsF2Certified.LevelPackage.mk": "03cbaa342f85c271dbf77a873513444bc25da370d968c2e9edcb3804105f2af8",
    "EnsFoundationsF2Certified.LevelPackage.toPackage": "5e100b2a3a8e343a1bd8a564a92beee52fd662d0a24baf0312bf4ef0218c073c",
    "EnsFoundationsF2Certified.Leveled": "8ca4dfa74c80f0f99dba180d81694b28e8c396c230fcf319f4b766a4529c45a3",
    "EnsFoundationsF2Certified.Leveled._f": "dd6d3a1334794187447d8a747a8e5b0dd3c2c26241e5a93a58ffdd0e7c89b998",
    "EnsFoundationsF2Certified.Leveled.match_1": "f2e50024595d61758ea69948b5de5d9871cc16d1a23bf81bf402cd75c5ac2c37",
    "EnsFoundationsF2Certified.LevelsOK": "5d73225600653dd04662056040177e1b73d83ff07e39fefabd768ce606dfccd6",
    "EnsFoundationsF2Certified.LevelsOK._f": "b917d5700a2541737470931f0aeb9eaa181230d91c0984cdb5dc94558ea95dd9",
    "EnsFoundationsF2Certified.LevelsOK.match_1": "263b9b117fbe59480aa4a352061cd7bec09a780ac23c3c944ce3a44d81c45b05",
    "EnsFoundationsF2Certified.LinFun": "3569ab508e02a36a7074f3e5b8b0f4df0f2f512fe7a9c92f29ff603f13c59e23",
    "EnsFoundationsF2Certified.LinFun.eval": "80fe58e36fc02825e77d413a3549873c650248f71368496b83831114f8dab807",
    "EnsFoundationsF2Certified.LinFun.f": "e9daff4ff96995145ad1a6dae4f94d328f613f8524e6e904565f20c1e4f6a5e0",
    "EnsFoundationsF2Certified.LinFun.mk": "014b55908387ea0396331709c584caf333c3d4a65182822fc5fc7fdfa96691c4",
    "EnsFoundationsF2Certified.MaskSet": "25ec327daf36ef1bc4eedbbca379786a3f69b06fd574bf3f7d5517d8ddbe26a5",
    "EnsFoundationsF2Certified.MaskSet.bits": "89ee0476307dcbf1683b8c038aad9b7c5b51c9045892b823c1a47d7a447b0b8b",
    "EnsFoundationsF2Certified.MaskSet.mem": "1b0f4c1feff84c13d597cba0a48d87cf78c1019e1e78752054a164d598b4cc63",
    "EnsFoundationsF2Certified.MaskSet.mk": "4c3467fc99b6dbdd3278c27ba29078053b9764db127a2b947f95151dcd2fec9f",
    "EnsFoundationsF2Certified.MaskSet.toLinFun": "2be7ccea014ea98492edf0608173a8e42f4be3379420b1b1001b4f59590c1ee3",
    "EnsFoundationsF2Certified.Package": "be77b5c529e7a49c6f34a58983b300f1829e71ccd26899d2e3bf44908de4f29e",
    "EnsFoundationsF2Certified.Package.AffineL1": "be2edd3b509e5303cbe8424ea396099bef62c63361ff4412a58645c2326cbb9e",
    "EnsFoundationsF2Certified.Package.GensIn": "9e28262ae7ae9ce28cb27054caa36b912f08edb6e32ce2eaa30ff00ba3269428",
    "EnsFoundationsF2Certified.Package.blocks": "a62f986649b6d0055bae4c1fa665818a27b44b89f6b60ed9f63788e84cd85214",
    "EnsFoundationsF2Certified.Package.empty": "4e41e404b23047e3fd831caa4e40bde9157b8e17931fd64a2bd7d7f91249c1b7",
    "EnsFoundationsF2Certified.Package.gens": "d92a2bd19a3bb2de80913333c38c885464b8549213267a3a1112b3b51510b55b",
    "EnsFoundationsF2Certified.Package.mk": "c09a73f4942304c9f9d1bea64b40d3d14085aa0150044164d750092f25bebd29",
    "EnsFoundationsF2Certified.Package.sel": "7dbbd832e0fb5e9cb5cf17db7f84ed5f9f77af33daee5554379e19f90fa3075b",
    "EnsFoundationsF2Certified.Package.union": "8d9624d38e9b284f32dc2916c4f8e364c83cfc7a4fec5c9e10b9d14213787382",
    "EnsFoundationsF2Certified.Package.unionList": "70a68fda6b98323945c6272d4c4e5da50968ac38473b3b7efd2fccf958c4ff51",
    "EnsFoundationsF2Certified.Package.unionList._f": "6e2620c2d0de03f7a492d2742ec38f88fe310d887128d491a1c189a460164885",
    "EnsFoundationsF2Certified.Package.unionList.match_1": "e3bf026fbe7ff9f3f090348f1d46b0d1afd15e7b9c0a0a32adc0bf4a35f850d8",
    "EnsFoundationsF2Certified.Passes": "b98a1c28ed280a8d3307b738013d1addaf0e60c1d65e1bbc876c1a737407dcc6",
    "EnsFoundationsF2Certified.Psi": "29dbfc9f326989735e7471a1a2474e68307082f0d0f093ce51e321b3f8565f2a",
    "EnsFoundationsF2Certified.R": "574fde12f206b09d17200c936485557ffb31fd44e47735df36763e035babc3a3",
    "EnsFoundationsF2Certified.RowSelBound": "3e33bd0c7d01614ec1ede98f208005c9b443ddcaf535a26573dcf0ac0e049d14",
    "EnsFoundationsF2Certified.TwoVarBlock": "a78fef3223a8aac20eecfdfda60817410475a9afff7146701199135a47171f19",
    "EnsFoundationsF2Certified.W": "536624599902fccb420cd47b9467b522babda14cb9c17eb1d38a6b55f1e0d800",
    "EnsFoundationsF2Certified.W.add": "0421a7dfceb44fea6e38a0b42ab8744f0f5840e70f8f05b8b471c857a23db8c1",
    "EnsFoundationsF2Certified.W.row": "1edcbcb23783b8fbc64c81986cc849623241e8aeb7431afeea38768610abe8b1",
    "EnsFoundationsF2Certified.W.zero": "b589e4d47723e18d45a1ea8929ff1efaab2977d510f50c48068ca591e896d629",
    "EnsFoundationsF2Certified.Wext": "e3a412889c698126ada4cb24ddd45c0761a7172c35dc957aba401717bafe7b31",
    "EnsFoundationsF2Certified.addTerms": "c264011b6be3d0f55ae0966d7d17aa017adb65f6e3c32f51fefba2f10ba01258",
    "EnsFoundationsF2Certified.addTerms._f": "1c2a76f37f1cd82e51a1eaa302ca8dab76062bce73b5fd2441adbbb32e414a0c",
    "EnsFoundationsF2Certified.addTerms.match_1": "0a8579b3eab2976ec8d8f1f46ad83ff83e87e1e47e1fdc93823c5dd245ce36c9",
    "EnsFoundationsF2Certified.addTerms_sorted": "7e827b9b1a892bd51d4b03c041689393232cc5858b1f275e91268c59a33a0d97",
    "EnsFoundationsF2Certified.aff2": "e886f19a9a63860150b94f6febdd6bf36920591b9724faf16db1edb08c61ab4a",
    "EnsFoundationsF2Certified.aff3": "f230357b247c1807fac47b511ff83bd279724c732018ddafdee8e1c5e6ad8923",
    "EnsFoundationsF2Certified.bitCount.match_1": "1aae9ceef2d8ae15c06fc77f4dda2b67ff086ef17cbd37ef9f0ef4730c0d4576",
    "EnsFoundationsF2Certified.countOrthPairs": "1d73268edbb9e69c27ecd68d51f435b58572bc8efeaaa72f2f62a64f37c3ef51",
    "EnsFoundationsF2Certified.disjMask": "c8f4ea85ee9ba662a333b6ac5f4752fe01b0c5b9e2d61c7e75a66a2ab42cf5b0",
    "EnsFoundationsF2Certified.dotMod": "13c97222afa5af841e80728a8eccdd9de67af88161848c0c6b70611f5392a34e",
    "EnsFoundationsF2Certified.ellPhi": "8cda846eea88c8711ac35ac311ac0a5534b1dd07e842f11d4f93ee68e3cd4f7b",
    "EnsFoundationsF2Certified.h4Base": "86cb4138a03c294461bb588f56490d034dbeb0ea1e39e305746eb23130dcbb54",
    "EnsFoundationsF2Certified.h4Base._proof_1": "5461e10f6c20d6d75e756c0491640d44e8064310d8388ca5595d4fff878bd25e",
    "EnsFoundationsF2Certified.h4Base._proof_10": "f562ffba36a826f05e9b9210a9ef69ff119f39691a2f8b1568995c72be3539e8",
    "EnsFoundationsF2Certified.h4Base._proof_11": "13367a6f01fcc9510b53e892e20b2ba0255e9b6ed76adefdd3bff7fb5ac7d0a7",
    "EnsFoundationsF2Certified.h4Base._proof_12": "06caa07381e30e8916124a6673d1de6bf0072ebf8ed341d4f7ad8e1eb39dd34f",
    "EnsFoundationsF2Certified.h4Base._proof_13": "fa3a61ad3e26a156bd9b387f14be944657c01239f73925d90e8711d41ad7f2f1",
    "EnsFoundationsF2Certified.h4Base._proof_2": "d9e1aa8e9f3b0f6185a62eb2d97b255d2d97a84d77ae266bb58832548ae0e8c5",
    "EnsFoundationsF2Certified.h4Base._proof_3": "3093805e4f4f9591e0e7fa3f3840d023090c2427c1c44ef5314d71735ce9a77f",
    "EnsFoundationsF2Certified.h4Base._proof_4": "0c0dbb6a802f4afbf4e69d533105b6f2b4448ec17280acfd8c6904ba2a36030f",
    "EnsFoundationsF2Certified.h4Base._proof_5": "6fc30fa2996aa0a3543a922711b5a791359f99ab05dcd3aa7883abefa04e5c17",
    "EnsFoundationsF2Certified.h4Base._proof_6": "0f2dfe1197143446d1c9c52b08c2b74763f90df5a1c8d84cc4b9221fc4b419ce",
    "EnsFoundationsF2Certified.h4Base._proof_7": "378a8562c8d6c8ed5ddd24ef2324301fdb11ff7c22c63ac0b4de6db661edcf1b",
    "EnsFoundationsF2Certified.h4Base._proof_8": "6bcb5b7bdee108519ed7726bb73971cf349bcad8b3b5bcdfaa377e0f2c293277",
    "EnsFoundationsF2Certified.h4Base._proof_9": "adecd1ea11733c18c1864eb2d01347c026063ec6d7fbd77e11ff214d7002aec6",
    "EnsFoundationsF2Certified.h4EllSet": "7d7666311e415cc620e626799f1a7703417d2b83bdd3ab5cda0b2e7d75e98072",
    "EnsFoundationsF2Certified.h4Old": "c6198899b14468ca3c239748e081e176eb66c41ae0c2d0b9663f8f6959186076",
    "EnsFoundationsF2Certified.h4P1": "e6e10364256c77f1bc8598a91efbd807058ba42ab10de1a9efbf9027648f698b",
    "EnsFoundationsF2Certified.h4P1._proof_1": "981c39231756bdd444ad9b9b96a9dd128ce78359baca9cb5891d8fc9d1484980",
    "EnsFoundationsF2Certified.h4P1._proof_2": "78a7ebdc0b3f45ae5d2a1422a271632a5495dfe64ee585ec6bb1ba4a7237a5d5",
    "EnsFoundationsF2Certified.h4P1._proof_3": "fdea2a9067d0e70afd7b809ab0f6bbd23f680506c2cd477a64563c2cb71fd387",
    "EnsFoundationsF2Certified.h4P2": "e194077dcb174f45198da1404b0d10998073f2c88f552bba7fff070dd32cdb03",
    "EnsFoundationsF2Certified.h4P2._proof_1": "c83ad4d45afc94fb402695d97cd38ddd5027560d35b5b6a91f6fb740c15c5e23",
    "EnsFoundationsF2Certified.h4P2._proof_2": "cb14d703269ee78dbbcf81d355a3fd8b47214e6a61344048a2bed36d3928e81c",
    "EnsFoundationsF2Certified.h4P2._proof_3": "2ed8237ef1fbd375ef1ef205befab99a62e1c319c95a4b2f68c0344e3ad25516",
    "EnsFoundationsF2Certified.h4P2._proof_4": "5f20adc5e29aa51441a63e23ee416daf620683092ddfbf27d34d0c5ceaa52df4",
    "EnsFoundationsF2Certified.h4P3": "3a3e7cc5426bdf8107a067aeeba23fc564dc8b46d4ac2594038bbba48d80b32a",
    "EnsFoundationsF2Certified.h4P3._proof_1": "eea7b390898f1552dad2124d2a9faecdd415b33603b5871d4650cde08783783d",
    "EnsFoundationsF2Certified.h4P3._proof_2": "2de922691d3ceb91ab780804b80bbbea826cfaf606907bd0aa3044553f9fb55a",
    "EnsFoundationsF2Certified.h4P3._proof_3": "af53070040d637354045cd346924a0d29a26e8ab19720e91ee8fead7744c3bc3",
    "EnsFoundationsF2Certified.h4P3._proof_4": "2b96be4500e3ba5afe5cc8f6ed709a3c9943cd08de069f3fab44a72ba072b8fd",
    "EnsFoundationsF2Certified.h4P4": "134bc9114813804b730247b3d7833a71fdca1efec71bf6b4e07169b59cb1ec05",
    "EnsFoundationsF2Certified.h4P4._proof_1": "f058f5ca5b6403dd7e17ce0b58500d4a8174141cc4b4b294292e89844ed8e118",
    "EnsFoundationsF2Certified.h4P4._proof_2": "b19d90132c11008dccd7f0143b7cdbf3d6808961fd9d3371b679731449374467",
    "EnsFoundationsF2Certified.h5Base": "fa5bc1b431d58571bac3a14394097c3a50b9f1dc060d066f7b46e08a31268917",
    "EnsFoundationsF2Certified.h5Base._proof_1": "10f694a972deb4b4ea8d4ee77afd78530907237e2e8c13594d05a07552785fc9",
    "EnsFoundationsF2Certified.h5Base._proof_10": "931a7bd571e341fe113a46afb979b3774b930f9955566b90b77fda719b19d68e",
    "EnsFoundationsF2Certified.h5Base._proof_11": "3980eb262ca3df1d7c0709a1d2f4bf280bee68556cdfea9618a1c5214e7beeba",
    "EnsFoundationsF2Certified.h5Base._proof_12": "331afdd117b5ac2833add410ca6e1ccdb8295ce743a760dd0446fb0f817aa15e",
    "EnsFoundationsF2Certified.h5Base._proof_13": "331c17d76b1ce229f49444b5edc47121a4ae6eb5a6ab50b678d3fca6339e753d",
    "EnsFoundationsF2Certified.h5Base._proof_14": "89dda55f0496eebadd5720d9cef7d25f5160f10ce52a2fddff77ec6673624123",
    "EnsFoundationsF2Certified.h5Base._proof_15": "e8ca6ab08e6deaead24d85b0ed19b025e2dfdbafe5a9489b330ad46114c340bb",
    "EnsFoundationsF2Certified.h5Base._proof_16": "edb3807cdee0902013dd7a2fd2622395f3624c84a0e60f44287d8eb2e6745b2f",
    "EnsFoundationsF2Certified.h5Base._proof_2": "9fbe241f7b683a092d4c5788fdeb1aaf3523d314be1b8f0dabfc64d0dc9d4ad2",
    "EnsFoundationsF2Certified.h5Base._proof_3": "6080d1e6567bd72546b9932fce88451b8779ee9e6496ee43fac8789a52a0fab7",
    "EnsFoundationsF2Certified.h5Base._proof_4": "04fe782a2c5a20e534f0057491ca9da5fd646b9c7b5f9dd680f6509a33abbab9",
    "EnsFoundationsF2Certified.h5Base._proof_5": "896c8de4acff0f2c2f7f49c608d64ea9ecbc06318231d217dea2b63f54d9e15f",
    "EnsFoundationsF2Certified.h5Base._proof_6": "859d3fcd2842a48f8e0a0530ab716e15b6dc644435201b17827d1257e3013623",
    "EnsFoundationsF2Certified.h5Base._proof_7": "d2e71b7815b448b9a04fa8dc9e96d06b76116a3725ca24add0eab839941b2e92",
    "EnsFoundationsF2Certified.h5Base._proof_8": "6d5c08c3dfcac5e5c3c99799015f7e72c3b7315d67aee5e5221b0314e4410cb9",
    "EnsFoundationsF2Certified.h5Base._proof_9": "7930ad5f683b483d9bdd582f168b84d688c7aa047b84eb9d496a77564e8ef0a2",
    "EnsFoundationsF2Certified.h5Old": "0e1e08a9f68ce20e409a64bc77512f0b58a8cd65ccfb9932b568cf2163e8c379",
    "EnsFoundationsF2Certified.h5P25": "084af78aadfa123f3c24c428c24f19d2155ee4fbd749e573ab4a14111d4f4c42",
    "EnsFoundationsF2Certified.h5P25._proof_1": "b697a7ac06e0d1415d0ae6efbea10cfd87c89bdc34cf732344b482964cebd558",
    "EnsFoundationsF2Certified.h5P25._proof_2": "489f1f5bff4abf6ff39094cb8d6704a796e143be8a2f0411416e0d35e392b721",
    "EnsFoundationsF2Certified.h5Sigma": "05496b0a703ed0427963854a5b8e70d9b9922061bcd25a94661d8ca289fa43fd",
    "EnsFoundationsF2Certified.h5Sigma._proof_1": "e835de5cdcb74742ef7e44f8e8f9782488ad9160dd8bf291e15a3e947530e641",
    "EnsFoundationsF2Certified.h5Sigma._proof_2": "370099ce725b4b5c8f9a2bd0a60a3b84622e7a79c7c7ac8aacdefd8c350b363c",
    "EnsFoundationsF2Certified.h5Sigma._proof_3": "b6d8b42d743d6761590537cf23ee7aee326934ee897d3c7fd3c59aba664aaa5c",
    "EnsFoundationsF2Certified.insertSorted": "7f7b679ccb89e860b672568a039d23b109074d92f6ba8ea37757375b8d8090ab",
    "EnsFoundationsF2Certified.insertSorted._f": "1b1c08dc4de2f5afb375f1e44002b51dcf05c2e4fd37024748bf8ab2b6dd1fff",
    "EnsFoundationsF2Certified.insertSorted.eq_def": "725a27aac234aa15dfb2110b6e8eb3abeb16d35efb11095cdf703477797a8420",
    "EnsFoundationsF2Certified.insertSorted.match_1": "fbb29b20d8191a578f16628dac462be9fbe0387e8044e9311c45c47a15757eaa",
    "EnsFoundationsF2Certified.insertSorted_mem_subset": "d00dd05b6ce40436d13377fc3ee89509d966a62971bb09c950427bb38f086485",
    "EnsFoundationsF2Certified.insertSorted_mem_subset._simp_1_4": "a1d009212b92bd4c3e2390c6b654685c1c23b24632fbaee98823038e22ec6ccd",
    "EnsFoundationsF2Certified.insertSorted_sorted": "df641f93c97d9185e527fe28dd5b564c1c7b070b4ecb03e77f4c9c70b734b0fa",
    "EnsFoundationsF2Certified.isSorted": "bb003ee04e67c8ecb8b59120db837d07eb5d039148946f1718a033aed0eff159",
    "EnsFoundationsF2Certified.isSorted._f": "6bd3c760121e977a5c7ee2dece3261ab1d91212d5ef83305b8170798ac3f5206",
    "EnsFoundationsF2Certified.isSorted.match_1": "13176b35215cf1ac1a26b3b4ea106ede7231124ad17740610ee6d0fd84476c1c",
    "EnsFoundationsF2Certified.isSorted_cons_of_lt_all": "a836b59eca8e6d2623a8cbe9cb50db34357410e5eef714d057ca91b73e207419",
    "EnsFoundationsF2Certified.isSorted_lt_all": "cef3af34e2a60b43dacf7a2d83c71c236a6cc98d71f9d4bb362a5794e687da01",
    "EnsFoundationsF2Certified.isSorted_tail": "12f07615e71e18a53f470361fc5f1fcba25d6c00662bba0e6adec2234906acb5",
    "EnsFoundationsF2Certified.levelSels": "87927f5664f55d35fb120f4035c7997527a856f0f6deb6c21c5142dcb102fe0b",
    "EnsFoundationsF2Certified.listMask": "16cd3b500e891a5c63c2712d48ede66dabfbd9fc5c638f6ab5d77d8eeeb8c1aa",
    "EnsFoundationsF2Certified.maskDiff": "3b1513f200bb1274e03d3f99ba987155e638453dca13e2129332791f536fb15e",
    "EnsFoundationsF2Certified.matVecMod": "40d208838701709a1750913b8b542eb266c8a974cc52e3d0e9b389c0f762f20e",
    "EnsFoundationsF2Certified.monoDeg": "c470ae50257e769e283ca2608801da7d5cf192505a857e59c5503a793202bb03",
    "EnsFoundationsF2Certified.monoDeg._proof_1": "ad69823ce859a191bcf879c33af1a643689df75a770ab2fa26940c29209288d9",
    "EnsFoundationsF2Certified.monoDeg.match_1": "45d6a04670d5fca5348aa70b9221170779c0f71c85dd5b3bc9a33f343e220530",
    "EnsFoundationsF2Certified.pairGen": "fe3f5c425520918e5e02c8bc93531bc57b086665df0fd96ff4e6fe44fbde8fab",
    "EnsFoundationsF2Certified.phiOf": "2832d93c95b6781c622bef3b070351e8df886be795f58c81b0dfb0dd8570678a",
    "EnsFoundationsF2Certified.php": "4791619f4fcea5d12405779fa9ad7c87d14b3aa5359ba7d73c03db71f2ced361",
    "EnsFoundationsF2Certified.phpN": "9ad9a09ab016d746d587ed20034004a893194208e61844644a041846928e699d",
    "EnsFoundationsF2Certified.phpOldN": "91bdacf49811289c05afabc665553990ab0cbe4ee08e26c3c95279d49c81154a",
    "EnsFoundationsF2Certified.phpVars": "55c08c208a3d185379582d9a451887f8e99b73067c699f675e5a57556ff040e6",
    "EnsFoundationsF2Certified.pigeonGen": "dc732c7361e3b4ed0accc088304fd49871f92fb6f28fe5b9e2b875b8123f807b",
    "EnsFoundationsF2Certified.prodPhi": "9675d46cbb9f22647b76dbc229c4062bb9b2620d144179a04f950eded4107d30",
    "EnsFoundationsF2Certified.prodPhiList": "d421997eb8220ced586a296f07f06273758859b2af90b5caf668648c4f32befd",
    "EnsFoundationsF2Certified.prodPhiList._f": "e5ad81de994a0a99e790bc1ab0aaef835e1fe28c2916ad0432254eee497b882c",
    "EnsFoundationsF2Certified.prodPhiList.match_1": "6213864dc96985e91043e8dd69de5eb24ef0fe923d52787bfe5fe611ff6c1149",
    "EnsFoundationsF2Certified.selOf": "9f454189633100b0f7804a509106f0d38e2d516c6c4686e6e6abe125a77ea63a",
    "EnsFoundationsF2Certified.sigmaOf": "64aadfb1321eb3c2b7bb825c2cee6f632dec4b2c984c40811b6dddbd291246e5",
    "EnsFoundationsF2Certified.smBase": "c0190d03908b3805a2203cf6fb1485e8fc6b6e2d2d93beec1a6122c87f5dc87d",
    "EnsFoundationsF2Certified.smBase._proof_1": "c601ed8260052b259198c7b5eb4c400d8d45155b6194fb6aa3bf35655c281cb8",
    "EnsFoundationsF2Certified.smBase._proof_2": "6cf2fc98534dc134b3533a7870ae244e6e22630a6bb8610d39a0465e93958337",
    "EnsFoundationsF2Certified.smBase._proof_3": "196e737f93e4ddc55cc8869207e72319c8da83a6bb3b9a1273215a3cc8f1e80f",
    "EnsFoundationsF2Certified.smBase._proof_4": "4b658952107a2019517fcc54aff014bbb54e56b88ceef27636da43f18505c08e",
    "EnsFoundationsF2Certified.smBase._proof_5": "51167accb859039cb4d8687b6a5458cec8a5bff69b432e2acfb1692f9ff3050f",
    "EnsFoundationsF2Certified.smBase._proof_6": "2b8c0244e495d4ff031fbb2f16ecf67736751ac64da49ba0d6e289a553945b9a",
    "EnsFoundationsF2Certified.smBase._proof_7": "bdbd545eb8011ce97df3774937de5662cd3c604d19e6c829e641cec17aa011aa",
    "EnsFoundationsF2Certified.smEllSet": "cafa54b55e306f03cbfa8b1d99c4a57d1fd0de915e90ad7b02c68cfe130ed0ea",
    "EnsFoundationsF2Certified.smOld": "d26e4b688d33a3bdfa18dfc3074cf98b5f860d41fcf5d4e7c6ca7f53752c76f2",
    "EnsFoundationsF2Certified.smP1": "73281d47526d5afc9e8984b79f9e680cba284430a8aef7cc1d5868b77e61a051",
    "EnsFoundationsF2Certified.smP1._proof_1": "1de08592592b4d2e3ab87108315800e3c2ac1ddeb90325f90983c170964a1c6d",
    "EnsFoundationsF2Certified.smP2": "4f532099a249ec34736c22a2d4666414c31c10099aca422e85239c9ac1d81db4",
    "EnsFoundationsF2Certified.smP2._proof_1": "ff8c4092e900a558394ced4c38107e1cae94c2287c2d6d03d339620020d42501",
    "EnsFoundationsF2Certified.smP2._proof_2": "7a0d820ab4a75a90c442a4c868c143313b6df0dc045e6f9e7bec10ab9cd8d781",
    "EnsFoundationsF2Certified.smPhi1": "a53f24f6865e37a007d0a8420bb9021352b7ec8c7410f9549257f461be24b290",
    "EnsFoundationsF2Certified.smPhi1._proof_1": "b7395ac47fe2336628ece4dccba5da02c8847bdea44a599c7c63d6a1c2c279b7",
    "EnsFoundationsF2Certified.smPhi2": "517087250ed121cc2508eb4d0d65889cd822cc2d3f193a48ac36ca07ab4b1512",
    "EnsFoundationsF2Certified.subMask": "1366ff3940a83775e60bea5f5f17d5585928c15e924f0468f72b5d3dd6171177",
    "EnsFoundationsF2Certified.tbThreeBase": "752c88e0cf7482a1a6a109d223bcaf8a7efff6cebaa6dcaaaa31dc0d6751e378",
    "EnsFoundationsF2Certified.tbThreeBlock": "f1e3ebf2a1a37219d6a3504d5f745fdeaf676516fb196f3824e1e0bd65649515",
    "EnsFoundationsF2Certified.tbThreeOld": "8cef8631a4dec5dad89f2e1f510cc9b58d70476c78c6cff943fbce3f70da4c06",
    "EnsFoundationsF2Certified.tbThreePkg": "24d71e51899bfb96c0e735dcc8728bd4a1117634bfbaf883888e6855f01bb553",
    "EnsFoundationsF2Certified.tbThreeQ": "00b6cf8417f454db359df1c6fc80a41893b8eae5fbe1107d758f2dab1435404f",
    "EnsFoundationsF2Certified.tdChannel": "c6d976026128f459761177b6fb3e19ee86af1a4ba8a222deb44b95054fa969ab",
    "EnsFoundationsF2Certified.tdIdx": "c35727147ad08f22418f3c5600274ac897ac63f275506d9282fb6adde1a6c7bb",
    "EnsFoundationsF2Certified.tdIp": "641c6a7884567a85c5d09b2da9bad23326e9868a56c8aa3c0e02a95730c08851",
    "EnsFoundationsF2Certified.tdMaj": "cbbc0c4ab30312b8037ea5a318791209128e280595b513a66ffc35dd32e7033c",
    "EnsFoundationsF2Certified.updateSel.match_1": "28b3d035ad495a173ce0dc29c51f0d7dd1517b705b032a4411ebb769d13ba1de",
    "EnsFoundationsF2Certified.vecDigits": "347ad38e290f1e869498ae1effb695b93d7f87da6279f38bbd261e39db6fadd6",
    "EnsFoundationsF2Certified.vecDigits._f": "a8d2ede11863d75d55d40b2215a33eb483b0dadb7b435ac37a7491df478fc7e8",
    "EnsFoundationsF2Certified.xorList": "4abce559a5a5924f6666270e79aa851bb754c978812780bf60c3d0e3274da6ac",
    "EnsFoundationsF2Certified.xorList._f": "9150cc9a862e7fe89ec93de5615d59981acd624c3d74fd10de558ae7be0280f7",
    "EnsFoundationsF2Certified.xorList.match_1": "ec56cca8de23a217957e11fa2707f4a2ca98647ff77e9808f408e9963e3bff88",
    "_private.EnsFoundationsF2Certified.0.EnsFoundationsF2Certified.insertSorted.match_1.splitter": "38c8760207676d1af37d8f83551d36cddd5e1e68fcd11638635d734bcf39cfa4",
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

    wit_sha = sha256_file(WITNESSES_PATH)
    if plant == 7:
        wit_sha = "0" * 64
    require(wit_sha == EXPECTED_WITNESSES_SHA256, f"ens_witness_certificates.json SHA-256 mismatch: {wit_sha}")
    bench_sha = sha256_file(BENCH_PATH)
    require(bench_sha == EXPECTED_BENCH_SHA256, f"f2_exact_benchmarks.json SHA-256 mismatch: {bench_sha}")
    return len(seen)


# ---------------------------------------------------------------------------
# Pure-Python Exact F_2 Boolean Polynomial & Linear Algebra Helpers
# ---------------------------------------------------------------------------

def poly_add(a: frozenset[int], b: frozenset[int]) -> frozenset[int]:
    return a ^ b


def poly_mul(a: frozenset[int], b: frozenset[int]) -> frozenset[int]:
    out: set[int] = set()
    for x in a:
        for y in b:
            m = x | y
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return frozenset(out)


def poly_deg(p: frozenset[int]) -> int:
    return max((m.bit_count() for m in p), default=0)


def block_companions(blk: dict) -> list[tuple[frozenset[int], int]]:
    args = [frozenset(a) for a in blk["args"]]
    sel = blk["sel"]
    h = len(sel)
    arg_deg = max((poly_deg(a) for a in args), default=0)
    fac = frozenset([0])
    for row in sel:
        ssum: frozenset[int] = frozenset()
        for r, g in zip(row, args):
            ssum = poly_add(ssum, poly_mul(frozenset([1 << r]), g))
        fac = poly_mul(fac, poly_add(frozenset([0]), ssum))
    return [(poly_mul(g, fac), poly_deg(g) + h * (arg_deg + 1)) for g in args]


def pkg_sel_bits(blocks: list[dict]) -> list[int]:
    seen: list[int] = []
    for blk in blocks:
        for row in blk["sel"]:
            for v in row:
                if v not in seen:
                    seen.append(v)
    return seen


def pkg_gens(blocks: list[dict]) -> list[tuple[frozenset[int], int]]:
    out: list[tuple[frozenset[int], int]] = []
    for blk in blocks:
        out.extend(block_companions(blk))
    return out


def submasks_up_to(bits: list[int], max_deg: int) -> list[int]:
    out: list[int] = [0]
    for k in range(1, min(max_deg, len(bits)) + 1):
        for comb in itertools.combinations(bits, k):
            m = 0
            for b in comb:
                m |= (1 << b)
            out.append(m)
    return out


def eval_linfun(ell: set[int], p: frozenset[int]) -> int:
    acc = 0
    for m in p:
        if m in ell:
            acc ^= 1
    return acc


def poly_subst(p: frozenset[int], sigma: dict[int, frozenset[int]]) -> frozenset[int]:
    acc: frozenset[int] = frozenset()
    for m in p:
        term = frozenset([0])
        x = m
        v = 0
        while x:
            if x & 1:
                img = sigma.get(v, frozenset([1 << v]))
                term = poly_mul(term, img)
            x >>= 1
            v += 1
        acc = poly_add(acc, term)
    return acc


def f2_span_dim_and_old_projection(
    old_mask: int,
    rows: list[frozenset[int]],
) -> tuple[int, int, bool, dict[int, int], list[int]]:
    """Compute exact F_2 RREF over bit-ordered columns (selector-bearing monomials FIRST, then old monomials).

    Returns (total_rank, old_projection_dim, one_in_old_projection, old_pivots, old_col_order).
    """
    all_monos: set[int] = set()
    for r in rows:
        all_monos.update(r)
    if 0 not in all_monos:
        all_monos.add(0)
    old_monos = sorted(m for m in all_monos if (m & ~old_mask) == 0)
    sel_monos = sorted(m for m in all_monos if (m & ~old_mask) != 0)
    # Assign highest bit indices to selector-bearing monomials so elimination clears them first!
    col_order = old_monos + sel_monos  # bit 0..len(old)-1 are old; bit len(old).. are sel-bearing
    col_idx = {m: i for i, m in enumerate(col_order)}
    n_old_cols = len(old_monos)
    sel_cutoff = 1 << n_old_cols

    pivots: dict[int, int] = {}
    for r in rows:
        v = 0
        for m in r:
            v |= (1 << col_idx[m])
        while v:
            hb = v.bit_length() - 1
            if hb in pivots:
                v ^= pivots[hb]
            else:
                pivots[hb] = v
                break

    old_pivots = {hb: vec for hb, vec in pivots.items() if vec < sel_cutoff}
    # Check whether constant 1 (monomial 0, bit index col_idx[0]) lies in span of old_pivots
    v1 = 1 << col_idx[0]
    while v1:
        hb = v1.bit_length() - 1
        if hb in old_pivots:
            v1 ^= old_pivots[hb]
        else:
            break
    return len(pivots), len(old_pivots), (v1 == 0), old_pivots, old_monos


def build_admitted_rows(
    var_bits: list[int],
    D: int,
    gens: list[tuple[frozenset[int], int]],
) -> list[frozenset[int]]:
    rows: list[frozenset[int]] = []
    cache: dict[int, list[int]] = {}
    for gpoly, gcharge in gens:
        rem = D - gcharge
        if rem < 0:
            continue
        if rem not in cache:
            cache[rem] = submasks_up_to(var_bits, rem)
        for mu in cache[rem]:
            rows.append(poly_mul(frozenset([mu]), gpoly))
    return rows


# ---------------------------------------------------------------------------
# Stage 1: Exact F_2 Witness Certificates (SmallData, H_4, H_5)
# ---------------------------------------------------------------------------

def verify_base_design(n_old: int, D: int, base: list[tuple[frozenset[int], int]], ell: set[int]) -> int:
    require(0 in ell, "Base design functional fails ell(1) = 1")
    old_bits = list(range(n_old))
    cache: dict[int, list[int]] = {}
    checked = 0
    for gpoly, gcharge in base:
        rem = D - gcharge
        if rem < 0:
            continue
        if rem not in cache:
            cache[rem] = submasks_up_to(old_bits, rem)
        for mu in cache[rem]:
            acc = 0
            for c in gpoly:
                if (mu | c) in ell:
                    acc ^= 1
            require(acc == 0, f"Base design failed to kill row mu={mu}, gcharge={gcharge}")
            checked += 1
    return checked


def verify_pseudo_completion(
    n_old: int,
    D: int,
    blocks: list[dict],
    ell: set[int],
    phi_entries: list[list],
) -> int:
    old_mask = (1 << n_old) - 1
    sel_bits = pkg_sel_bits(blocks)
    require(all(v >= n_old for v in sel_bits), "Package selectors overlap old variables")
    phi: dict[int, frozenset[int]] = {0: frozenset([0])}
    for s_mask, p_list in phi_entries:
        p = frozenset(p_list)
        require(all((m & ~old_mask) == 0 for m in p), f"phi({s_mask}) has non-old variable")
        require(poly_deg(p) <= s_mask.bit_count(), f"phi({s_mask}) exceeds selector degree")
        phi[s_mask] = p

    u_bits = list(range(n_old)) + sel_bits
    cache: dict[int, list[int]] = {}
    checked = 0
    for gpoly, gcharge in pkg_gens(blocks):
        rem = D - gcharge
        if rem < 0:
            continue
        if rem not in cache:
            cache[rem] = submasks_up_to(u_bits, rem)
        for mu in cache[rem]:
            row = poly_mul(frozenset([mu]), gpoly)
            acc = 0
            for m in row:
                s_part = m & ~old_mask
                o_part = m & old_mask
                img = phi.get(s_part, frozenset())
                for c in img:
                    if (c | o_part) in ell:
                        acc ^= 1
            require(acc == 0, f"Pseudo-completion failed on companion row mu={mu}")
            checked += 1
    return checked


def verify_refusal_cert(
    n_old: int,
    D: int,
    blocks: list[dict],
    ell: set[int],
    cert: list[list[int]],
) -> None:
    old_mask = (1 << n_old) - 1
    sel_mask = 0
    for v in pkg_sel_bits(blocks):
        sel_mask |= (1 << v)
    u_mask = old_mask | sel_mask
    eg = pkg_gens(blocks)

    p: frozenset[int] = frozenset()
    for g_idx, mult in cert:
        require(0 <= g_idx < len(eg), f"Refusal cert gen index out of range: {g_idx}")
        gpoly, gcharge = eg[g_idx]
        require((mult & ~u_mask) == 0, f"Refusal cert mult {mult} outside U")
        require(mult.bit_count() + gcharge <= D, f"Refusal cert row exceeds budget D={D}")
        p = poly_add(p, poly_mul(frozenset([mult]), gpoly))

    by_sel: dict[int, set[int]] = {}
    for m in p:
        s = m & ~old_mask
        o = m & old_mask
        by_sel.setdefault(s, set()).add(o)

    p0 = frozenset(by_sel.get(0, set()))
    require(eval_linfun(ell, p0) == 1, "Refusal cert old-part ell(p_0) != 1")

    old_bits = list(range(n_old))
    sub_cache: dict[int, list[int]] = {}
    for s, o_set in by_sel.items():
        if s == 0:
            continue
        sd = s.bit_count()
        if sd not in sub_cache:
            sub_cache[sd] = submasks_up_to(old_bits, sd)
        for mu in sub_cache[sd]:
            acc = 0
            for c in o_set:
                if (mu | c) in ell:
                    acc ^= 1
            require(acc == 0, f"Refusal cert failed orthogonality at s={s}, mu={mu}")


def run_stage_1_witnesses(plant: int = 0) -> dict:
    wit = json.loads(WITNESSES_PATH.read_text(encoding="utf-8"))

    # 1. SmallData (n_old=6, D=3)
    sm = wit["small_column_survival"]
    sm_base = [(frozenset(g["poly"]), int(g["charge"])) for g in sm["base"]]
    sm_ell = set(sm["ell0"])
    require(len(sm_ell) == 22, f"SmallData |ell0| mismatch: {len(sm_ell)}")
    verify_base_design(6, 3, sm_base, sm_ell)
    verify_pseudo_completion(6, 3, sm["P1"], sm_ell, sm["phi1"])
    verify_pseudo_completion(6, 3, sm["P2"], sm_ell, sm["phi2"])
    # Exact RREF check for SmallData P1 u P2
    sm_old_mask = (1 << 6) - 1
    sm_base_rows = build_admitted_rows(list(range(6)), 3, sm_base)
    _, dim_r3, ref_r3, _, _ = f2_span_dim_and_old_projection(sm_old_mask, sm_base_rows)
    sm_union_blocks = sm["P1"] + sm["P2"]
    sm_u_bits = list(range(6)) + pkg_sel_bits(sm_union_blocks)
    sm_ext_rows = build_admitted_rows(sm_u_bits, 3, sm_base + pkg_gens(sm_union_blocks))
    _, dim_c3, ref_c3, _, _ = f2_span_dim_and_old_projection(sm_old_mask, sm_ext_rows)
    if plant == 3:
        dim_c3 += 1  # NC3: corrupt SmallData dim C_3 claim
    require(dim_r3 == 41 and dim_c3 == 41 and not ref_r3 and not ref_c3,
            f"SmallData RREF mismatch: dim_R={dim_r3}, dim_C={dim_c3}, ref_C={ref_c3}")

    # 2. Height-4 Horn Pyramid H_4 (n_old=15, D=5)
    h4 = wit["horn_pyramid_h4"]
    h4_base = [(frozenset(g["poly"]), int(g["charge"])) for g in h4["base"]]
    h4_ell = set(h4["ell0"])
    if plant == 1:
        h4_ell.discard(0)  # NC1: corrupt H_4 ell0
    require(len(h4_ell) == 1171, f"H_4 |ell0| mismatch: {len(h4_ell)}")
    h4_base_rows_checked = verify_base_design(15, 5, h4_base, h4_ell)
    require(h4_base_rows_checked == 12856, f"H_4 base rows checked mismatch: {h4_base_rows_checked}")
    verify_refusal_cert(15, 5, h4["P2"], h4_ell, h4["cert2"])
    verify_refusal_cert(15, 5, h4["P3"], h4_ell, h4["cert3"])
    verify_refusal_cert(15, 5, h4["P4"], h4_ell, h4["cert4"])
    require(len(h4["cert2"]) == 11 and len(h4["cert3"]) == 10 and len(h4["cert4"]) == 17, "H_4 refusal cert size mismatch")

    h4_old_mask = (1 << 15) - 1
    h4_pkgs = [h4["P1"], h4["P2"], h4["P3"], h4["P4"]]
    h4_total_poly: frozenset[int] = frozenset()
    part_lens: list[int] = []
    for pkg_blocks, part_rows in zip(h4_pkgs, h4["sum_cert"]):
        eg = pkg_gens(pkg_blocks)
        sel_mask = 0
        for v in pkg_sel_bits(pkg_blocks):
            sel_mask |= (1 << v)
        u_mask = h4_old_mask | sel_mask
        part_p: frozenset[int] = frozenset()
        for kind, idx, mult in part_rows:
            gpoly, gcharge = h4_base[idx] if kind == 0 else eg[idx]
            require((mult & ~u_mask) == 0 and mult.bit_count() + gcharge <= 5, "H_4 sum_cert row out of budget")
            part_p = poly_add(part_p, poly_mul(frozenset([mult]), gpoly))
        require(all((m & ~h4_old_mask) == 0 for m in part_p), "H_4 sum_cert part has stray selector")
        h4_total_poly = poly_add(h4_total_poly, part_p)
        part_lens.append(len(part_rows))
    require(part_lens == [129, 69, 194, 110] and sum(part_lens) == 502, f"H_4 sum_cert lens mismatch: {part_lens}")
    require(h4_total_poly == frozenset([0]), "H_4 sum_cert failed to sum to 1")

    h4_d6_rows = build_admitted_rows(list(range(15)), 6, h4_base)
    require(len(h4_d6_rows) == 35424, f"H_4 D=6 row count mismatch: {len(h4_d6_rows)}")
    _, h4_d6_rk, h4_d6_has_one, _, _ = f2_span_dim_and_old_projection(h4_old_mask, h4_d6_rows)
    require(h4_d6_rk == 9907 and h4_d6_has_one, f"H_4 D=6 RREF mismatch: rk={h4_d6_rk}, one={h4_d6_has_one}")

    # 3. Height-5 Horn Pyramid H_5 (n_old=21)
    h5 = wit["horn_pyramid_h5"]
    h5_base = [(frozenset(g["poly"]), int(g["charge"])) for g in h5["base"]]
    h5_old_mask = (1 << 21) - 1
    h5_eg = pkg_gens(h5["p25"])
    h5_sel_mask = 0
    for v in pkg_sel_bits(h5["p25"]):
        h5_sel_mask |= (1 << v)
    h5_u_mask = h5_old_mask | h5_sel_mask

    p_ext7: frozenset[int] = frozenset()
    for kind, idx, mult in h5["ext7"]:
        gpoly, gcharge = h5_base[idx] if kind == 0 else h5_eg[idx]
        require((mult & ~h5_u_mask) == 0 and mult.bit_count() + gcharge <= 7, "H_5 ext7 row out of budget")
        p_ext7 = poly_add(p_ext7, poly_mul(frozenset([mult]), gpoly))
    require(len(h5["ext7"]) == 279 and p_ext7 == frozenset([0]), "H_5 ext7 certificate failed")

    deg_cap = 1 if plant == 2 else 2  # NC2: tighten H_5 sigma degree bound to e=1
    sigma_map: dict[int, frozenset[int]] = {}
    for sv, plist in h5["sigma"]:
        sp = frozenset(plist)
        require(all((m & ~h5_old_mask) == 0 for m in sp), "H_5 sigma image has non-old var")
        require(poly_deg(sp) <= deg_cap, f"H_5 sigma degree {poly_deg(sp)} > cap {deg_cap}")
        sigma_map[int(sv)] = sp
    for gpoly, _ in h5_eg:
        require(poly_subst(gpoly, sigma_map) == frozenset(), "H_5 sigma failed to kill companion")
    d_star = 7 + (2 - 1) * (7 - 1)
    require(d_star == 13, f"Theorem G D* mismatch: {d_star}")

    p_ns8: frozenset[int] = frozenset()
    for kind, idx, mult in h5["ns8"]:
        require(kind == 0, "H_5 ns8 row must be base generator")
        gpoly, gcharge = h5_base[idx]
        require((mult & ~h5_old_mask) == 0 and mult.bit_count() + gcharge <= 8, "H_5 ns8 row out of budget")
        p_ns8 = poly_add(p_ns8, poly_mul(frozenset([mult]), gpoly))
    require(len(h5["ns8"]) == 262 and p_ns8 == frozenset([0]), "H_5 ns8 certificate failed")

    # Exact reversible-pebbling connected component Comp_7(0) base design certifying 1 notin R_7(H_5)
    h5_preds: dict[int, int] = {}
    h5_sink = -1
    for gpoly, gcharge in h5_base:
        terms = sorted(gpoly)
        if gcharge == 1 and len(terms) == 1:
            h5_sink = terms[0].bit_length() - 1
        elif gcharge == 3 and len(terms) == 2:
            c_idx = (terms[1] ^ terms[0]).bit_length() - 1
            h5_preds[c_idx] = terms[0]
    require(h5_sink == 20 and len(h5_preds) == 15, f"H_5 DAG extraction mismatch: sink={h5_sink}, preds={len(h5_preds)}")
    h5_bits = [1 << v for v in range(21)]
    h5_pred_masks = [h5_preds.get(v, 0) for v in range(21)]
    h5_ell7: set[int] = {0}
    q_bfs: deque[int] = deque([0])
    while q_bfs:
        st = q_bfs.popleft()
        cnt = st.bit_count()
        for v in range(21):
            pm = h5_pred_masks[v]
            if (st & pm) != pm:
                continue
            bv = h5_bits[v]
            if st & bv:
                nxt = st ^ bv
            else:
                if cnt >= 7:
                    continue
                nxt = st | bv
            if nxt not in h5_ell7:
                h5_ell7.add(nxt)
                q_bfs.append(nxt)
    require(len(h5_ell7) == 97675 and 0 in h5_ell7, f"H_5 Comp_7(0) size mismatch: {len(h5_ell7)}")
    require(all((st & (1 << h5_sink)) == 0 for st in h5_ell7), "H_5 Comp_7(0) reached sink at space 7")
    h5_d7_cache: dict[int, list[int]] = {}
    h5_d7_rows_checked = 0
    for gpoly, gcharge in h5_base:
        rem = 7 - gcharge
        if rem < 0:
            continue
        if rem not in h5_d7_cache:
            h5_d7_cache[rem] = submasks_up_to(list(range(21)), rem)
        terms = sorted(gpoly)
        if len(terms) == 1:
            c0 = terms[0]
            for mu in h5_d7_cache[rem]:
                require((mu | c0) not in h5_ell7, f"H_5 D=7 base design failed on sink row mu={mu}")
                h5_d7_rows_checked += 1
        else:
            c0, c1 = terms[0], terms[1]
            for mu in h5_d7_cache[rem]:
                require(((mu | c0) in h5_ell7) == ((mu | c1) in h5_ell7), f"H_5 D=7 base design failed on row mu={mu}")
                h5_d7_rows_checked += 1
    require(h5_d7_rows_checked == 688325, f"H_5 D=7 base rows checked mismatch: {h5_d7_rows_checked}")

    return {
        "sm_ell0": len(sm_ell),
        "sm_dim_R3": dim_r3,
        "h4_ell0": len(h4_ell),
        "h4_base_rows": h4_base_rows_checked,
        "h4_sum_rows": sum(part_lens),
        "h4_d6_rk": h4_d6_rk,
        "h5_ext7_rows": len(h5["ext7"]),
        "h5_ns8_rows": len(h5["ns8"]),
        "h5_d_star": d_star,
        "h5_ell7": len(h5_ell7),
        "h5_d7_rows": h5_d7_rows_checked,
    }


# ---------------------------------------------------------------------------
# Stage 2: Exact F_2 Benchmarks (PHP, G6, Two-Point, RREF, TwoBit.Three, TableDesigns, Pvnp)
# ---------------------------------------------------------------------------

def build_php_gens(n: int) -> tuple[int, list[tuple[frozenset[int], int]]]:
    n_vars = (n + 1) * n
    gens: list[tuple[frozenset[int], int]] = []
    for i in range(n + 1):
        terms = [0] + [1 << (i * n + j) for j in range(n)]
        gens.append((frozenset(terms), 1))
    for j in range(n):
        for i in range(n + 1):
            for ip in range(i + 1, n + 1):
                gens.append((frozenset([(1 << (i * n + j)) | (1 << (ip * n + j))]), 2))
    for i in range(n + 1):
        for j in range(n):
            for jp in range(j + 1, n):
                gens.append((frozenset([(1 << (i * n + j)) | (1 << (i * n + jp))]), 2))
    return n_vars, gens


def find_min_completion_degree(n_vars: int, args_masks: list[list[int]]) -> int:
    """Exact minimum degree e such that there exist sigma_j (deg <= e) killing g_i * (1 + sum sigma_j g_j)."""
    pts = list(range(1 << n_vars))
    arg_vals: list[list[int]] = []
    for poly in args_masks:
        vals: list[int] = []
        for x in pts:
            v = 0
            for m in poly:
                if (x & m) == m:
                    v ^= 1
            vals.append(v)
        arg_vals.append(vals)
    target = [1 if any(av[idx] for av in arg_vals) else 0 for idx in range(len(pts))]

    # Solve linear system over F_2 for coefficients of sigma_j on monomials of degree <= e
    for e in range(n_vars + 1):
        monos = [m for m in range(1 << n_vars) if m.bit_count() <= e]
        n_unk = len(args_masks) * len(monos)
        # Equations: for each x in pts, sum_{j, m} c_{j,m} * (x^m * g_j(x)) = target(x)
        eqs: list[int] = []
        for idx, x in enumerate(pts):
            row_mask = 0
            for j, av in enumerate(arg_vals):
                if av[idx] == 0:
                    continue
                for mi, m in enumerate(monos):
                    if (x & m) == m:
                        row_mask |= (1 << (j * len(monos) + mi))
            if target[idx]:
                row_mask |= (1 << n_unk)
            eqs.append(row_mask)
        # Gaussian elimination over columns 0..n_unk-1; check if inconsistent (row == 1 << n_unk)
        piv: dict[int, int] = {}
        ok = True
        for row in eqs:
            v = row
            while v:
                # Find lowest bit among 0..n_unk-1
                low_part = v & ((1 << n_unk) - 1)
                if low_part == 0:
                    if v == (1 << n_unk):
                        ok = False
                    break
                lb = (low_part & -low_part).bit_length() - 1
                if lb in piv:
                    v ^= piv[lb]
                else:
                    piv[lb] = v
                    break
            if not ok:
                break
        if ok:
            return e
    return n_vars + 1


def count_orth_pairs_fp(p: int, n: int, m: int, rank: int) -> int:
    """Exact orthogonal pair count for canonical rank-R matrix diag(I_R, 0) over F_p."""
    # Exact enumeration over F_p^n x F_p^m
    n_u = p ** n
    n_v = p ** m
    total = 0
    for ui in range(n_u):
        u_coords = []
        x = ui
        for _ in range(n):
            u_coords.append(x % p)
            x //= p
        fu = [u_coords[k] if k < rank else 0 for k in range(m)]
        for vi in range(n_v):
            y = vi
            dot = 0
            for k in range(m):
                dot += fu[k] * (y % p)
                y //= p
            if dot % p == 0:
                total += 1
    return total


def run_stage_2_benchmarks(plant: int = 0) -> dict:
    bench = json.loads(BENCH_PATH.read_text(encoding="utf-8"))

    # 1. PHP_2..4 exact NS degrees and RREF dimensions
    php_rows = bench["php_exact_degrees"]
    require(len(php_rows) == 3, f"Expected 3 PHP benchmarks, got {len(php_rows)}")
    for rec in php_rows:
        n = int(rec["n"])
        n_vars, gens = build_php_gens(n)
        require(n_vars == rec["n_vars"], f"PHP_{n} n_vars mismatch")
        old_mask = (1 << n_vars) - 1
        var_bits = list(range(n_vars))
        min_ref_d = None
        for b in rec["budgets"]:
            D = int(b["D"])
            rows = build_admitted_rows(var_bits, D, gens)
            require(len(rows) == b["admitted_rows"], f"PHP_{n} D={D} admitted_rows mismatch")
            rk, old_dim, ref, _, _ = f2_span_dim_and_old_projection(old_mask, rows)
            require(rk == old_dim == b["dim_R_D"], f"PHP_{n} D={D} dim_R_D mismatch: {rk} != {b['dim_R_D']}")
            require(ref == b["refutable"], f"PHP_{n} D={D} refutable mismatch")
            if ref and min_ref_d is None:
                min_ref_d = D
        if plant == 4 and n == 3:
            min_ref_d = 2  # NC4: corrupt PHP_3 exact NS degree
        require(min_ref_d == rec["d_NS"], f"PHP_{n} d_NS mismatch: got {min_ref_d}, expected {rec['d_NS']}")
        require(rec["floor_half_plus_1"] == (n // 2) + 1, f"PHP_{n} floor mismatch")

    # 2. Prop G6 parity obstruction table (12 pairs)
    g6_list = bench["parity_obstruction_g6"]
    require(len(g6_list) == 12, f"Expected 12 Prop G6 entries, got {len(g6_list)}")
    for entry in g6_list:
        n, D = int(entry["n"]), int(entry["D"])
        want = (D == 0) or (D == 1 and n % 2 == 1)
        require(entry["symmetric_design_exists"] is want, f"Prop G6 mismatch at (n={n}, D={D})")

    # 3. Min completion degrees + exhaustive Two-Point Lemma & 3-var affine impossibility
    for mrec in bench["min_completion_degrees"]:
        got_e = find_min_completion_degree(int(mrec["n_vars"]), mrec["args_masks"])
        require(got_e == int(mrec["expected_min_e"]), f"Min completion degree mismatch on {mrec['name']}: {got_e}")

    # Exhaustive 3-var affine impossibility check (4096 triples)
    found_aff3 = False
    for bits in range(1 << 12):
        a0, a1, a2, a3 = (bits >> 0) & 1, (bits >> 1) & 1, (bits >> 2) & 1, (bits >> 3) & 1
        b0, b1, b2, b3 = (bits >> 4) & 1, (bits >> 5) & 1, (bits >> 6) & 1, (bits >> 7) & 1
        c0, c1, c2, c3 = (bits >> 8) & 1, (bits >> 9) & 1, (bits >> 10) & 1, (bits >> 11) & 1
        ok = True
        for x in (0, 1):
            for y in (0, 1):
                for z in (0, 1):
                    s = (((a0 ^ (a1 & x) ^ (a2 & y) ^ (a3 & z)) & x)
                         ^ ((b0 ^ (b1 & x) ^ (b2 & y) ^ (b3 & z)) & y)
                         ^ ((c0 ^ (c1 & x) ^ (c2 & y) ^ (c3 & z)) & z))
                    if (x and not s) or (y and not s) or (z and not s):
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            found_aff3 = True
            break
    require(not found_aff3, "Unexpectedly found affine completion for 3-variable block")

    # 4. RREF preservation checks (7 cases: Thm A D=1..4 & Thm C2 D=1..3)
    pres = bench["rref_preservation_checks"]
    require(len(pres) == 7, f"Expected 7 RREF preservation checks, got {len(pres)}")
    for pcase in pres:
        n_old = int(pcase["n_old"])
        D = int(pcase["D"])
        old_mask = (1 << n_old) - 1
        base = [(frozenset(g["poly"]), int(g["charge"])) for g in pcase["base"]]
        b_rows = build_admitted_rows(list(range(n_old)), D, base)
        _, dim_r, ref_r, _, _ = f2_span_dim_and_old_projection(old_mask, b_rows)
        u_bits = list(range(n_old)) + pkg_sel_bits(pcase["blocks"])
        e_rows = build_admitted_rows(u_bits, D, base + pkg_gens(pcase["blocks"]))
        _, dim_c, ref_c, _, _ = f2_span_dim_and_old_projection(old_mask, e_rows)
        require(dim_r == pcase["expected_dim_R"] and dim_c == pcase["expected_dim_C"] and dim_r == dim_c,
                f"Preservation dim mismatch on {pcase['name']}: R={dim_r}, C={dim_c}")
        require(ref_r == pcase["expected_ref_R"] and ref_c == pcase["expected_ref_C"],
                f"Preservation ref mismatch on {pcase['name']}")

    # 5. TwoBit.Three sharpness (D=4: 5=5, D=5: 11<12, gap=1, 13-row cert)
    tb = bench["sharpness_d5_3var_gap"]
    tb_base = [(frozenset(g["poly"]), int(g["charge"])) for g in tb["base"]]
    tb_old_mask = (1 << 4) - 1
    tb_eg = pkg_gens(tb["blocks"])
    tb_u_bits = list(range(4)) + pkg_sel_bits(tb["blocks"])
    _, d4_r, _, _, _ = f2_span_dim_and_old_projection(tb_old_mask, build_admitted_rows(list(range(4)), 4, tb_base))
    _, d4_c, _, _, _ = f2_span_dim_and_old_projection(tb_old_mask, build_admitted_rows(tb_u_bits, 4, tb_base + tb_eg))
    _, d5_r, _, _, _ = f2_span_dim_and_old_projection(tb_old_mask, build_admitted_rows(list(range(4)), 5, tb_base))
    _, d5_c, _, _, _ = f2_span_dim_and_old_projection(tb_old_mask, build_admitted_rows(tb_u_bits, 5, tb_base + tb_eg))
    gap5 = d5_c - d5_r
    if plant == 5:
        gap5 = 0  # NC5: corrupt TwoBit.Three D=5 gap
    require(d4_r == 5 and d4_c == 5 and d5_r == 11 and d5_c == 12 and gap5 == 1,
            f"TwoBit.Three RREF mismatch: D4=({d4_r},{d4_c}), D5=({d5_r},{d5_c}), gap={gap5}")
    q_sum: frozenset[int] = frozenset()
    tb_u_mask = tb_old_mask | sum(1 << v for v in pkg_sel_bits(tb["blocks"]))
    for kind, idx, mult in tb["cert_13_rows"]:
        gpoly, gcharge = tb_base[idx] if kind == 0 else tb_eg[idx]
        require((mult & ~tb_u_mask) == 0 and mult.bit_count() + gcharge <= 5, "TwoBit.Three cert row out of budget")
        q_sum = poly_add(q_sum, poly_mul(frozenset([mult]), gpoly))
    require(sorted(q_sum) == tb["extra_poly_q"] == [2, 4, 5, 6, 7, 11], f"TwoBit.Three cert sum mismatch: {sorted(q_sum)}")

    # 6. TableDesigns exhaustive Boolean truth-table checks
    for x in (0, 1):
        require((0 if False else x) == x, "tdIdx section failed")
        require(((0 & 1) | (0 & x) | (1 & x)) == x, "tdMaj section failed")
        require(((x & 1) ^ (0 & 0)) == x, "tdIp section failed")
    for s in (0, 1):
        require(((0 if s else 0) == 0) and ((1 if s else 1) == 1), "tdIdx selector stifle failed")
    for a in (0, 1):
        require(((0 if 1 else a) == 0) and ((1 if 1 else a) == 1), "tdIdx left data stifle failed")
        require((((a & 0) | (a & 0) | (0 & 0)) == 0) and (((a & 1) | (a & 1) | (1 & 1)) == 1), "tdMaj stifle failed")
    for b in (0, 1):
        require(((b if 0 else 0) == 0) and ((b if 0 else 1) == 1), "tdIdx right data stifle failed")

    # 7. Pvnp pair-survival exact counts (7 JSON benchmarks + 3 Lean concrete checks)
    ps_list = bench["pair_survival_exact_counts"]
    require(len(ps_list) == 7, f"Expected 7 pair-survival entries, got {len(ps_list)}")
    for p, n, m, rk, want in ((2, 3, 3, 2, 40), (3, 2, 2, 1, 45), (3, 2, 2, 2, 33)):
        got = count_orth_pairs_fp(p, n, m, rk)
        require(got == want, f"Lean concrete pair-survival mismatch ({p},{n},{m},{rk}): {got} != {want}")
        require(got * (p ** (rk + 1)) == (p ** (n + m)) * (p ** rk + p - 1), "Cleared-denominator identity failed")
    for prec in ps_list:
        p, n, m, rk = int(prec["p"]), int(prec["n"]), int(prec["m"]), int(prec["rank"])
        got = count_orth_pairs_fp(p, n, m, rk)
        tot = p ** (n + m)
        require(got == int(prec["zero_pairs"]) and tot == int(prec["total_pairs"]),
                f"Pair-survival count mismatch on {prec}: got {got}/{tot}")
        require(got * (p ** (rk + 1)) == tot * (p ** rk + p - 1), f"Exact fiber identity failed on {prec}")
        bnum, bden = int(prec["bound_num"]), int(prec["bound_den"])
        if plant == 6 and p == 2 and rk == 2:
            bnum, bden = 1, 2  # NC6: falsely tighten F_2 rank-2 ceiling from 5/8 to 1/2
        require(got * bden <= bnum * tot, f"Pair-survival ceiling violated: {got}/{tot} > {bnum}/{bden}")

    return {
        "php_count": len(php_rows),
        "g6_count": len(g6_list),
        "pres_count": len(pres),
        "ps_count": len(ps_list),
    }


# ---------------------------------------------------------------------------
# Stage 3: Manuscript, README, Bridge & Lean Header Axiom Parity
# ---------------------------------------------------------------------------

def check_lean_header_axiom_parity(
    lean_src: str,
    expected_empty_count: int,
    expected_propext_count: int,
    expected_quot_count: int,
    expected_pq_count: int,
) -> None:
    m = re.search(r"/-(.*?)-/", lean_src, re.S)
    require(m is not None, "lean/EnsFoundationsF2Certified.lean missing leading /- ... -/ header comment")
    header = m.group(1)
    require(
        bool(re.search(r"(?:zero|0)\s+`?Classical\.choice`?", header, re.I)),
        "lean/EnsFoundationsF2Certified.lean header missing explicit zero Classical.choice statement",
    )
    if expected_pq_count > 0 or expected_quot_count > 0:
        require(
            not re.search(r"(?:zero|0)\s+`?Quot\.sound`?", header, re.I),
            "lean/EnsFoundationsF2Certified.lean header falsely claims zero Quot.sound while "
            f"{expected_pq_count + expected_quot_count} target theorem(s) depend on Quot.sound",
        )
    require(
        f"{expected_pq_count} targets `[propext, Quot.sound]`" in header
        and f"{expected_empty_count} targets `[]`" in header
        and f"{expected_propext_count} targets `[propext]`" in header
        and f"{expected_quot_count} targets `[Quot.sound]`" in header,
        "lean/EnsFoundationsF2Certified.lean header missing exact axiom breakdown "
        f"({expected_pq_count} [propext, Quot.sound], {expected_empty_count} [], {expected_propext_count} [propext], {expected_quot_count} [Quot.sound])",
    )


def run_stage_3_parity(plant: int = 0) -> dict[str, str]:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    lean_src = (LEAN_DIR / "EnsFoundationsF2Certified.lean").read_text(encoding="utf-8")

    if plant == 8:
        ms = ms.replace("1,171", "1,170", 1)
    elif plant == 9:
        lean_src = lean_src.replace(
            f"Zero `Classical.choice`; {EXPECTED_PQ_COUNT} targets `[propext, Quot.sound]` "
            f"({EXPECTED_EMPTY_COUNT} targets `[]`, {EXPECTED_PROPEXT_COUNT} targets `[propext]`, {EXPECTED_QUOT_COUNT} targets `[Quot.sound]`).",
            "Zero `Classical.choice`, zero `Quot.sound`.",
            1,
        )

    for label, txt in (("MANUSCRIPT.md", ms), ("README.md", rd)):
        for tok in (
            "1,171",
            "502",
            "35,424",
            "9,907",
            "279",
            "262",
            "97,675",
            "688,325",
            "5/8",
            str(EXPECTED_LEAN_CONSTANTS),
            str(len(PINNED_LEAN_HELPER_DEF_SHA256)),
            EXPECTED_WITNESSES_SHA256,
            EXPECTED_BENCH_SHA256,
            "10.5281/zenodo.24592841",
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

    # Specifically verify every H_4 support count occurrence in MANUSCRIPT.md
    h4_ell_matches = re.findall(r"(?:\|ell0\|\s*=\s*|support masks\)\s*|`)(1,17[0-9])", ms)
    require(
        "1,170" not in ms and "1,171" in ms and all(m == "1,171" for m in h4_ell_matches),
        f"MANUSCRIPT.md H_4 support-size drift detected: {h4_ell_matches!r}",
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
    n_quot = sum(1 for v in bridge_axioms.values() if v == "Quot.sound")
    n_pq = sum(1 for v in bridge_axioms.values() if v == "propext, Quot.sound")
    require(
        n_empty == EXPECTED_EMPTY_COUNT and n_propext == EXPECTED_PROPEXT_COUNT
        and n_quot == EXPECTED_QUOT_COUNT and n_pq == EXPECTED_PQ_COUNT,
        f"Bridge axiom breakdown mismatch: []={n_empty}, [propext]={n_propext}, [Quot.sound]={n_quot}, [propext, Quot.sound]={n_pq}",
    )
    check_lean_header_axiom_parity(lean_src, n_empty, n_propext, n_quot, n_pq)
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

    with tempfile.TemporaryDirectory(prefix="gcy_ens_f2_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in (
            "EnsFoundationsF2Certified.lean",
            "EnsFoundationsF2Certified_planted_fail.lean",
            "CheckReplay.lean",
        ):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        env = build_lean_env(lean_bin, tmp)

        comp = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "EnsFoundationsF2Certified.olean"),
                str(tmp / "EnsFoundationsF2Certified.lean"),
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
                "--emit-canonical", "EnsFoundationsF2Certified", *LEAN_TARGETS,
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
        quot_cnt = 0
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
            elif ax_str == "Quot.sound":
                quot_cnt += 1
            else:
                pq_cnt += 1

        require(seen_decls == set(LEAN_TARGETS), f"Target set mismatch: {sorted(seen_decls)}")
        require(
            empty_cnt == EXPECTED_EMPTY_COUNT and propext_cnt == EXPECTED_PROPEXT_COUNT
            and quot_cnt == EXPECTED_QUOT_COUNT and pq_cnt == EXPECTED_PQ_COUNT,
            f"Unexpected axiom breakdown: []={empty_cnt}, [propext]={propext_cnt}, [Quot.sound]={quot_cnt}, [propext, Quot.sound]={pq_cnt}",
        )
        check_lean_header_axiom_parity(
            (LEAN_DIR / "EnsFoundationsF2Certified.lean").read_text(encoding="utf-8"),
            empty_cnt,
            propext_cnt,
            quot_cnt,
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
            f"  [Stage 5 Lean] {rl} (axioms: []={empty_cnt} [propext]={propext_cnt} [Quot.sound]={quot_cnt} [propext, Quot.sound]={pq_cnt}, "
            f"bridge axiom cross-check 12/12 OK, Python SHA-256 cross-check 12+{len(PINNED_LEAN_HELPER_DEF_SHA256)}/"
            f"{12 + len(PINNED_LEAN_HELPER_DEF_SHA256)} OK)"
        )

        plant_proc = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "EnsFoundationsF2Certified_planted_fail.lean")],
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
        description="Standalone zero-assert pure-Python stdlib + Lean 4.34.1 offline verifier for gcy-p72-ens-foundations-f2-v1."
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
            elif p in (1, 2, 3):
                run_stage_1_witnesses(plant=p)
            elif p in (4, 5, 6):
                run_stage_2_benchmarks(plant=p)
            elif p in (8, 9):
                run_stage_3_parity(plant=p)
            else:
                raise VerificationError(f"Unknown planted control id: {p}")
            sys.stderr.write(f"ERROR: Planted control NC{p} unexpectedly succeeded\n")
            return 2

        require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")

        mode = "python -O -I" if not __debug__ else "python -I"
        print(f"Verifying bundle: gcy-p72-ens-foundations-f2-v1 ({mode}, exact-stdlib=True)")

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
            s1 = run_stage_1_witnesses(plant=0)
            dt1 = time.perf_counter() - ts
            print(
                f"  [Stage 1 Witness Certificates] PASS ({dt1:.2f}s): SmallData (|ell0|={s1['sm_ell0']}, dim R_3={s1['sm_dim_R3']}) OK | "
                f"H_4 (|ell0|={s1['h4_ell0']:,}, {s1['h4_base_rows']:,} D=5 rows, {s1['h4_sum_rows']} sum rows, 3 refusals, D=6 rk={s1['h4_d6_rk']:,} 1 in R_6) OK | "
                f"H_5 (ext7={s1['h5_ext7_rows']}, sigma e=2 -> D*={s1['h5_d_star']}, ns8={s1['h5_ns8_rows']}, |ell7|={s1['h5_ell7']:,} killing {s1['h5_d7_rows']:,} D=7 rows) OK"
            )

            ts = time.perf_counter()
            s2 = run_stage_2_benchmarks(plant=0)
            dt2 = time.perf_counter() - ts
            print(
                f"  [Stage 2 Exact F_2 Benchmarks] PASS ({dt2:.2f}s): PHP_2..4 ({s2['php_count']}/3) OK | "
                f"Prop G6 ({s2['g6_count']}/12) OK | RREF preservation ({s2['pres_count']}/7) OK | "
                f"TwoBit.Three (D4:5=5, D5:11<12) OK | TableDesigns & Pvnp pair survival ({s2['ps_count']}/7) OK"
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
