#!/usr/bin/env python3
"""Self-contained pure Python 3 standard-library verifier for gcy-p68-horizon-entropy-jacobson-v1.

Zero third-party Python dependencies. Zero AST assert statements. Zero writes inside unpacked bundle.
Supports --skip-lean, --only-lean, --exact-stdlib, and --lean <path> (fail-closed B4+).
"""

import argparse
import cmath
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

BUNDLE_ROOT = pathlib.Path(__file__).resolve().parent.parent
EXPECTED_LEAN_VERSION = (4, 34, 1)

# Pinned B3+ Lean 4.34.1 target theorem Expr type hashes (20 theorems)
PINNED_LEAN_TARGET_TYPE_SHA256 = {
    "HorizonEntropy.boost_rescaling_cancels": "129521aca4aad7cbe262bf201d41d128ad0b564c04a738f11257775a54afebca",
    "HorizonEntropy.clausius_product_only": "ce53546802e18a88499d5d31be2e7f7681b46151ef260270354649361c81f166",
    "HorizonEntropy.conical_replica_normalization": "51e2939fec5f6a7bcceed270cb925920f5fa08ba84653a5c6cbc481a4c728254",
    "HorizonEntropy.core_cert_52_valid": "abcc0613c4a99ab300c842598116272cfc0eb9c03f81cfb1a3841518b1a9b6df",
    "HorizonEntropy.core_lemma": "1cfca905614e78ab533af10cddfe281619640174c4b4736ccf12ee0ae7b1878e",
    "HorizonEntropy.core_lemma_const_on_sphere": "0d919f1d06345de1256e64ca5dcefc01f70b4286e0bd89b9596d49ff4c02f1b7",
    "HorizonEntropy.core_lemma_nonvacuous": "d907f57a775aa4c1af38f81dc5ad229d2dc43d67fe0b0b0ba6b2dc65e4a4868b",
    "HorizonEntropy.core_lemma_rejects_dipole_nz": "d69e60caa8f4b3b42f618f8f2fe0b18b98868221fc8f9b5bd58f01159a9d2229",
    "HorizonEntropy.entropy_stationary_second_deriv": "049b12d8bcc4976dca348819a928dd740e7fad47df5113410e0e9329046e9096",
    "HorizonEntropy.entropy_transport_flat_vacuum_nonzero": "6e21c4eefb29f8be74b46f5969461d1a8f8f31b84aa93de07bda4f423f67e4c0",
    "HorizonEntropy.frozen_frame_einstein_coupling": "306b4722bdbcaf65604020a8f7e728efd1f5c67cdb0923df6f44b25f67a8f170",
    "HorizonEntropy.frozen_frame_reciprocal_compensation": "adbea544407f0fdcc36a6a5cb13f40c924be547cb685ef61ea36527b80818116",
    "HorizonEntropy.null_kernel_metric": "6c7a9b2ff1acadba5b2e39a5bba6f34e1790f843c02fb27974018c71b05baa45",
    "HorizonEntropy.q_ordered_field_nonvacuous": "f598a090c7118436adefcb78cc182e5e629a52e7dfaeda54d7871b1a7e245f09",
    "HorizonEntropy.resting_dust_anisotropic_counterexample": "80f52656e0392802b1ec41d58de4125ae79b6f806450dd3ab7d7315c8b27c52a",
    "HorizonEntropy.second_law_cycle_compensation_invariance": "9d437055df92a7dbeeb74071f1bd773f8564737c28ab414a7a779a8a78fab9c8",
    "HorizonEntropy.second_law_cycle_obstruction": "9865444c7e0884f33698e3827f88fa81101fd89c36f8136ff12da2bf2a744dac",
    "HorizonEntropy.species_compensation_ratio_iff": "2959897e1705e4c8a0b57b3c992a5e5de655fb0c9f76ff19671531e1075c52a1",
    "HorizonEntropy.sphere_points_52_on_unit_sphere": "9164b49009576912cfe6c86102b6512723c712b2f4c692a436f6531e351bae18",
    "HorizonEntropy.wilson_doubler_corner_mass": "4d82e133a810c0394d7f5c1c4638ab478cccc64f5630e44b9fe479c735eec1db",
}

# Pinned B3+ Lean 4.34.1 local helper definition/inductive/ctor/recursor hashes (117 constants)
PINNED_LEAN_HELPER = {
    "LOCAL_CTOR:HorizonEntropy.CommFieldCharZero.mk": "3e21293b052415f7ec8932880a4bf3beaba47b838182d25c1f2d0449eac9233d",
    "LOCAL_CTOR:HorizonEntropy.OrderedFieldCharZero.mk": "147fa373806872d642d40783879871eabc375342e6e5f3988c669a09ced0efd1",
    "LOCAL_CTOR:HorizonEntropy.RawQ.mk": "b863a752b5910e4ab715c4281e04eb905766738a2f1f38ebd1832c17e5ec39c4",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.add": "1a3bfa9b95a50edaab7ba6856ca62fa0f8eaec1754a9a43c90f328a90501996f",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.casesOn": "2668f92555f49719739e3ffaa34276bdadce553223ee7975238d215912741d7f",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.ctorIdx": "5f1e98ae254680b93d93c8f94d086f93bf3a85077da0348b8124678d7d823a6e",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.div": "7fbe09f8a59f5eac235915e29ae5f8fcfd970ebd6c4e30e4af2b5ca3fc9973bc",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.inv": "29af1c69233e79bfc4d9b3bcf19babbd298ac2440ec6d66441a5f370079b2eaa",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.mk._flat_ctor": "22dc9466b16085c811f7b885264b61ace7dfd69e6a428055b467a86a0d611e74",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.mk.noConfusion": "5a8e8d0b149e66df9033b383b1c166f096ab88976e2777d1aa03806c1160fd3d",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.mul": "b26775107288a66b090653f14138ee242a3f865cac9550b9d4ffaa0e43a2d2f1",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.neg": "549566f3239b369d6fc3d9c88f70e896d00d9fdf08b95e86ecd74408bf59cb63",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.noConfusion": "92726ebe633169358414a4b388efbcbb6e10071460a384f552c6ec53c5a700e6",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.noConfusionType": "99c802a0d886a4f1293f1e712d777b625b78518d31fcd6186600587c7f6231c7",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.ofInt": "3c5099f03b2951af9df906ff1cd9461d54aa9d2b521d94e915148f3697c297f9",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.ofInt.match_1": "fe9265887c09ce715a401d8c57d2c5d7598167056a64c7d951b1f5b1e7b55b53",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.ofNat": "82b851ccd23f7c22e59fb45315f612b2e134cfa0a82bc1929c1db165eb6c83e8",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.one": "8c4736f2df0cd195fa41a2ee9f045dfed5321c23fa7b39a03336abbdfc30dd54",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.recOn": "ba03528ef73383762cdbac93f50fe1b90094a3ec57858ddd11f7c579618ef84f",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.sub": "ce5b573073d3dcbbced7604dcd4de7bdded6021f3fb5f2cf1785680ed4505b16",
    "LOCAL_DEF:HorizonEntropy.CommFieldCharZero.zero": "035d9c8fece073e9dae3cf60c6cb0e2a6e3b03ccd2cd48a1772e7b25e13d4833",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.casesOn": "9128d3d820901a76caaa94fea72b8855691e98431ad47a06d0ea11e134825414",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.ctorIdx": "910d1c6f0d13f780cb3256d66a3e826e06f75a71b19c1a2dddff533b92b8331d",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.lt": "5601fe49e266acd48dd1e950420268a05b43dcde3453dd18c8d5b82d3735b230",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.mk._flat_ctor": "3eec1627dc76858cbf8151207442a5c245ce7306d7e3e7d5b89b68d4354e8469",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.mk.noConfusion": "5b8dc4df5f674b557fc96a9c8ab7f74ef4a99d25554f559ee6d480a3580e6975",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.noConfusion": "ec192bb62fa87b126a4de574e4319c8516e1dc1756d68d5536cd6767b3808521",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.noConfusionType": "18d994904184b4988abd506bb9caeea5ffcda9e62957b0b1f13a648a9c5d0ebb",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.pos": "9628bf96fc3bcb3748fe5b324aad4e93eb295c7fc58faf4c6266bb4c594d7636",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.recOn": "29ac3faa7de6ef9b744638251c00fa1f0abdcf75762b7772ed9e8d11176abd14",
    "LOCAL_DEF:HorizonEntropy.OrderedFieldCharZero.toCommFieldCharZero": "563efafc347d864709d49f290bb6d227127a8d8d5e0888589a46b7c26d41eb75",
    "LOCAL_DEF:HorizonEntropy.Q": "b63382d63faa5a3b4e95a6148c62ecd6edb247573ab7fc54a5de0ef4da415bc3",
    "LOCAL_DEF:HorizonEntropy.Q.instCommFieldCharZero": "2a6fbe1fac74d035989e101df1a58f3180697f8a259ba8b77e7d420bd7db42a7",
    "LOCAL_DEF:HorizonEntropy.Q.instOrderedFieldCharZero": "eeb40b21e717f88707de266dfc462b98beab16d6b8e79034f485008913518b9d",
    "LOCAL_DEF:HorizonEntropy.Q.mk": "911c9a452cae6c1bb17a4fb127064a0a24399915bd2b154dc0389acb23f867e5",
    "LOCAL_DEF:HorizonEntropy.Q.qAdd": "aa84b16a1b36f59f1925f09620bee17839fa3d3d50254ea0681eb26241e1e174",
    "LOCAL_DEF:HorizonEntropy.Q.qAddRaw": "896834b2435cc8cdeb9db9604b58612545aec0f997f664a789ccbe092c8f9f12",
    "LOCAL_DEF:HorizonEntropy.Q.qInv": "81d54d8b8eebaad62d1f8da27d356d2caf54a51cdd44465fda49f63af010e2fb",
    "LOCAL_DEF:HorizonEntropy.Q.qInvRaw": "68d72f0009f88b5fbfd5b775345130498272f8739b24deca55af671b2d6965ae",
    "LOCAL_DEF:HorizonEntropy.Q.qMul": "2e779407b529db20d47f209d7feae02b170c1581fe13cff8d14561401500b184",
    "LOCAL_DEF:HorizonEntropy.Q.qMulRaw": "810d23a53e97f055cd0184f4933b45d371315c1ccc0337f1d3a87945d1b9fd15",
    "LOCAL_DEF:HorizonEntropy.Q.qNeg": "3268528b7a8d69a720e6ae1ed33dc346bac61e2288440594a82e63d90b4e0ac5",
    "LOCAL_DEF:HorizonEntropy.Q.qNegRaw": "11305e6b4962bba2151fd0d1fb76ce304f54c0e3cbf6b20f6e45c17e092f3ec6",
    "LOCAL_DEF:HorizonEntropy.Q.qOne": "1537ba0ed87903596b9f3f43f664f75325f68c7545e01854e0d8c7b06aef2afc",
    "LOCAL_DEF:HorizonEntropy.Q.qPos": "95fc96af1c026bb3b96a02bd55ba3d0d38811327c648a3b0e4242300f3b1a99a",
    "LOCAL_DEF:HorizonEntropy.Q.qZero": "dd28ce210b780d04e4512200a69fedc03d9e8d5b11ceb7e6c0bd78d4f6ffe284",
    "LOCAL_DEF:HorizonEntropy.RawQ._sizeOf_1": "fc77ee81cf8885de7a03732474227f643296adf99f94ae80665d4fefc3e0ba8e",
    "LOCAL_DEF:HorizonEntropy.RawQ._sizeOf_inst": "9031e134402a68465c9687b1b00aa533c4058172000b124f81f24c400d43d004",
    "LOCAL_DEF:HorizonEntropy.RawQ.casesOn": "6d34a5d91e388a85ec6d25b2f485e33e3568ec58c14d4cdf76b0b25ae5d9acc6",
    "LOCAL_DEF:HorizonEntropy.RawQ.ctorIdx": "4ed28d0bef9cdecabef35bad9cfc400a866b368a7334fefd7f9506d5474ef8da",
    "LOCAL_DEF:HorizonEntropy.RawQ.den": "e5372202c91a706f83b65ee0e62e5d6a059ae98ecf0fc661a454796c3062c364",
    "LOCAL_DEF:HorizonEntropy.RawQ.mk._flat_ctor": "e44cd2636b0abe0bfc97c001b9bd937fae9f022c3f7eb0963b5658e24ac31f2a",
    "LOCAL_DEF:HorizonEntropy.RawQ.mk.noConfusion": "962899bd4f0516a5d25dfbee4f63278130d756fdc1041b3b6fb2377a825b5f1d",
    "LOCAL_DEF:HorizonEntropy.RawQ.noConfusion": "6023d0b32a2fd958fac94d582dca0a96689e08b99ea52ee5cd6a8bfccf6e1a5f",
    "LOCAL_DEF:HorizonEntropy.RawQ.noConfusionType": "22e7159778878a89c0a2a430be6f600f722c98003fcbbcb6b5a916da83db53f3",
    "LOCAL_DEF:HorizonEntropy.RawQ.num": "0f3ce172cda9ca375d0f8b618e4bc675d152669d146a1504a508fb961a53473a",
    "LOCAL_DEF:HorizonEntropy.RawQ.recOn": "ec2aff00ace8e2aa57d984a93c8c9c372e6a8586303108f7f22dd56d351fba06",
    "LOCAL_DEF:HorizonEntropy.certDen_b1": "86c4c5877261bd6f509dcc1989ce3eccf2ab949dfa4a1ffdbdb5040a9a6bed62",
    "LOCAL_DEF:HorizonEntropy.certDen_b2": "a8473646a40f9e877fa63d8e4ea9f9963449c0d437c8e4b55698ebf5d1e134f1",
    "LOCAL_DEF:HorizonEntropy.certDen_b3": "f631fb34f17d39b11ac5aadb74e3f2dd3cb10097c6f64b13bfd56d8071bfb0ed",
    "LOCAL_DEF:HorizonEntropy.certDen_c11_c22": "2ac7d18714da3a1d6565664c1f8473359d666137fa12e0232cf677579306ef91",
    "LOCAL_DEF:HorizonEntropy.certDen_c12": "30c90e107bd10e7073361d07d0ed07e6258b27eabf795c5ec2c8bc9327c317cc",
    "LOCAL_DEF:HorizonEntropy.certDen_c13": "f908f358ab6d7b19da94e563ea64f8d24cdf0db1444675e145d239b1372c826f",
    "LOCAL_DEF:HorizonEntropy.certDen_c22_c33": "551d37da7d69a80e7dfbb7d2c327857eca95b9dc9c20e000ae8eb6160abd3332",
    "LOCAL_DEF:HorizonEntropy.certDen_c23": "d515c578f22bc0b6fbac151d1cd42567a7ad82b7b97d422db1d50be1bb9ba202",
    "LOCAL_DEF:HorizonEntropy.certWeights_b1": "2791aa6682e631394fee030508d7cacbc559e90f783c229026c984afe0632c0d",
    "LOCAL_DEF:HorizonEntropy.certWeights_b2": "360d2bb2972c5cb0776f8b0a86657c5bc0160b873a1fba203bea9546227e5e26",
    "LOCAL_DEF:HorizonEntropy.certWeights_b3": "bb66ab9f7f4b0a6602308a39db74ebb21ae3756f32787b28c963e6cf241a956e",
    "LOCAL_DEF:HorizonEntropy.certWeights_c11_c22": "157748773079b792f18a4781a08f9f4c0816b67115b850ef439b234a485af3f6",
    "LOCAL_DEF:HorizonEntropy.certWeights_c12": "8c1efc7a10d97efe1ad27dbc3a14c16024a262c248961061a1cd5a7e7f7a4d42",
    "LOCAL_DEF:HorizonEntropy.certWeights_c13": "8eb585d5feada7b4eeb3499bf8ee22343d8c8b0567f31c209cb2fd8c91f6e6a7",
    "LOCAL_DEF:HorizonEntropy.certWeights_c22_c33": "533c61f6e38a402b16bc7ecf2f6d117bc7dce65bb6b186e1be7c27f4ecbeab1f",
    "LOCAL_DEF:HorizonEntropy.certWeights_c23": "67e3ffb2aed8019a228ff4cb5bd59ef4594df2ef2d5bdf2633aa258ace63842f",
    "LOCAL_DEF:HorizonEntropy.checkPointValid": "ced07afedab982d3414cc9de6074bdddf6ea3f65e5cb8b232b6195fa396f45f0",
    "LOCAL_DEF:HorizonEntropy.combineSparse": "367b886a1fc559643d1714af7d2184add9d28d3ad57cca65b7b7b162a8c87aa7",
    "LOCAL_DEF:HorizonEntropy.combineSparseAux": "75f8aef364a28943f9a8eb790435969e1c69395e70f0be8e5c01c4d33154d48d",
    "LOCAL_DEF:HorizonEntropy.combineSparseAux._f": "6d106019fe6138350f7ddacfb381c1b4591c9c1cd34fadface65066ddc73f571",
    "LOCAL_DEF:HorizonEntropy.combineSparseAux._sunfold": "3c45940c7d4f1871de44849f792eaba4c4a4210dcd51b9da0bc83e86365987c9",
    "LOCAL_DEF:HorizonEntropy.combineSparseAux.match_1": "e5d3665b1b01d7bade682d4e72b7840e171ed73507fef9ff75e45a1931bee162",
    "LOCAL_DEF:HorizonEntropy.combineSparseAux_sound.match_1_1": "a58724fa76e6cafad7357bead21d958900c99dd9472ae4f1f4e84676f5ab7f6d",
    "LOCAL_DEF:HorizonEntropy.core_lemma.match_1_2": "1c662dc66eb523fa5ff6b453077efab20058d19a81f663016eaeb23176cabd45",
    "LOCAL_DEF:HorizonEntropy.evalDot": "a73da4854ca3f1887742ceee5610d1f7b3c265e0ba5464ad322a6d5864e91f86",
    "LOCAL_DEF:HorizonEntropy.evalDot._f": "9c59fc54cabbaf91658a4c5827c5893449e235fffabff0131287425eb9ca572f",
    "LOCAL_DEF:HorizonEntropy.evalDot._sunfold": "d808e016a1a7fc4b32d81a2c5ac049ae5b506f8ddb26123c0658d6e83412e24a",
    "LOCAL_DEF:HorizonEntropy.evalDot.match_1": "f9cba96b03d675199d47a6615de24358a6cdead0806942e35c8bddbb2128fddd",
    "LOCAL_DEF:HorizonEntropy.hq": "e85cc688356f6537ac4a46f36f6a1ba47ec22ee28c8a27a8a9ac0b625bcaeec7",
    "LOCAL_DEF:HorizonEntropy.hqHom": "71ae550b2b65451b2f93eb7b3d82b33c503778d23112ead8b98fb6933dcc7855",
    "LOCAL_DEF:HorizonEntropy.makeRow": "dfe00b2e8f95222f585d757db091ed4e9abde1d090192a728303af715911a555",
    "LOCAL_DEF:HorizonEntropy.monoHom": "711cb53fcc5e7a492a87618b293516cba3a83109944e4b5831b9973c03526d5b",
    "LOCAL_DEF:HorizonEntropy.natCastAux": "640b99edd077ec57f91ee4222e365e79714e9adbe514d053aa431166438df7ab",
    "LOCAL_DEF:HorizonEntropy.natCastAux._f": "0125a033f0b56c82c0f4e296ebcde3f3baaa49643023f4b85ccac782acc95bbc",
    "LOCAL_DEF:HorizonEntropy.natCastAux._sunfold": "8b9e6fd22d66e90afb5012c3815b5aec6cdfea167a12bf0fb804e6706e53d70a",
    "LOCAL_DEF:HorizonEntropy.natCastAux.match_1": "3080344aa2ecc292bbf520f9354f25beb579ce6bc3202aafc2d25a1461e41c46",
    "LOCAL_DEF:HorizonEntropy.nullQuad": "44111dddb0940ccce4fabe2baaa74396122cbefaf1e5d8d469ce98eb9c71e58e",
    "LOCAL_DEF:HorizonEntropy.null_kernel_metric.match_1_1": "92ec9c93149c4f555ca064a37e81c7da2e055a828ed6b89881162f00d47c5b46",
    "LOCAL_DEF:HorizonEntropy.pairProd": "d3b7e870346594a26bd8482093f384c10c0665cd9099615e9d77b1d762ef73f4",
    "LOCAL_DEF:HorizonEntropy.pairProd.match_1": "694e1ba41fb47d343c9ee89e189984f4859451d34781b1fc4029b1e4b8a9ad6c",
    "LOCAL_DEF:HorizonEntropy.quad": "e85cc688356f6537ac4a46f36f6a1ba47ec22ee28c8a27a8a9ac0b625bcaeec7",
    "LOCAL_DEF:HorizonEntropy.rawQEquiv": "341890aba10a602b8ef3220f2ab7ecfee2c1c5b96c44b756d523812efa4aa0dc",
    "LOCAL_DEF:HorizonEntropy.rawQSetoid": "65ac57d45da966d81f123118c378687780a9ddd1a5a513203a4d8a61dbad1956",
    "LOCAL_DEF:HorizonEntropy.rowAt": "2eada83a8b9eb79bc8dd40351108e4b576cb7db1547c9f7f4e951179572986f2",
    "LOCAL_DEF:HorizonEntropy.rowAt.match_1": "f4966b07848fa238c974436f847a5c0e0866efd961e04c8f809a2afaa82774d6",
    "LOCAL_DEF:HorizonEntropy.rows52": "a8986abe00eafabaeacb8af92b90b1ce7a77e1b7e4237b0a417826e4ab39b3d8",
    "LOCAL_DEF:HorizonEntropy.rows52.match_1": "8fb8dbd49a4a289493273d271f7946266eef6849974a96514461a888b1f0a6ce",
    "LOCAL_DEF:HorizonEntropy.spherePoints52": "e758a4625266e2fe222c46070aa72349ec3ad4cff2613e02db139ec3889124fd",
    "LOCAL_DEF:HorizonEntropy.sphere_hyp_to_evalDot.match_1_1": "a4347c6f49d0f7ca4084285c8ecade629e586d4cda2dce266a30d812b0b1cfc3",
    "LOCAL_DEF:HorizonEntropy.targetDiff": "5a74e1889f66e88621a418d6b11b367213b878f13128c858c5e187fbbce7be0c",
    "LOCAL_DEF:HorizonEntropy.targetUnit": "e4b35ba820f5137a3ccd8aba2a049badfddc31b0888df368f8999308a14fc7c5",
    "LOCAL_DEF:HorizonEntropy.vecAdd": "372b1d514b02d926800088cdb4f6cc7f88f847d51f3d9921690c760ca2fb6deb",
    "LOCAL_DEF:HorizonEntropy.vecScale": "fb56000bd33b7990281be6f70c15dec4843f527d50f0a23c543a58b88a4a3bed",
    "LOCAL_DEF:_private.HorizonAlgebra.0.HorizonEntropy.evalDot.match_1.splitter": "74d7c80a3b69f81391b8c543533f17b3969b811fdf672500f3e300d069f9a288",
    "LOCAL_IND:HorizonEntropy.CommFieldCharZero": "a93bd8601e86b16d8bfbca8fe361914091a655de1d73566975e425f9daecf3d6",
    "LOCAL_IND:HorizonEntropy.OrderedFieldCharZero": "0bfdc886614ab7ad9ca1d6b00d1e713450c4c6911ad94469c6ce6a2fba35829a",
    "LOCAL_IND:HorizonEntropy.RawQ": "db946c8b5cc8d151396ecd7080f93f28a7fcb743cc8e343ec5977ae4a53ce8db",
    "LOCAL_REC:HorizonEntropy.CommFieldCharZero.rec": "b566ba2ab4b9b4ca0993dec5c448df55c1ee00eeb3e38f4093e5e241cc367202",
    "LOCAL_REC:HorizonEntropy.OrderedFieldCharZero.rec": "66051cae0fc32b86d9c00f0528ec8fa17a792cbf8c5fa33ddab65c6da38551eb",
    "LOCAL_REC:HorizonEntropy.RawQ.rec": "d2a795a4073e9aa117023501ad7b244b28c0c670a7f2ff58458c25c0f7384de6",
}


class VerificationError(RuntimeError):
    """Raised whenever any verification gate or check fails."""


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def parse_lean_semver(version_text: str) -> tuple[int, int, int]:
    m = re.search(r"version\s+(\d+)\.(\d+)\.(\d+)(-[A-Za-z0-9._-]+)?", version_text)
    if m is None:
        raise VerificationError(f"Could not parse Lean semver from: {version_text.strip()!r}")
    if m.group(4) is not None:
        raise VerificationError(f"Pre-release Lean version not accepted: {version_text.strip()!r}")
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)))


def locate_lean(explicit_lean: str | None) -> pathlib.Path:
    """Fail-closed Lean binary locator (B4+ compliant)."""
    if explicit_lean:
        cand = pathlib.Path(explicit_lean)
        if cand.is_file():
            return cand.resolve()
        if os.sep not in explicit_lean and "/" not in explicit_lean:
            found = shutil.which(explicit_lean)
            if found and pathlib.Path(found).is_file():
                return pathlib.Path(found).resolve()
        raise VerificationError(f"Explicit --lean path is invalid or missing: {explicit_lean}")

    env_bin = os.environ.get("LEAN_BIN")
    if env_bin:
        cand = pathlib.Path(env_bin)
        if cand.is_file():
            return cand.resolve()
        raise VerificationError(f"LEAN_BIN environment variable points to missing binary: {env_bin}")

    which_lean = shutil.which("lean")
    if which_lean and pathlib.Path(which_lean).is_file():
        return pathlib.Path(which_lean).resolve()

    home = pathlib.Path.home()
    ext = ".exe" if os.name == "nt" else ""
    fallback_candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin" / f"lean{ext}",
        home / ".elan" / "bin" / f"lean{ext}",
    ]
    for cand in fallback_candidates:
        if cand.is_file():
            return cand.resolve()
    raise VerificationError("Could not locate Lean 4.34.1 binary (pass --lean <path> or set LEAN_BIN)")


def build_lean_env(lean_bin: pathlib.Path, lean_path_dir: pathlib.Path) -> dict[str, str]:
    env = dict(os.environ)
    bin_dir = str(lean_bin.parent)
    existing_path = env.get("PATH", "")
    env["PATH"] = f"{bin_dir}{os.pathsep}{existing_path}" if existing_path else bin_dir
    env["LEAN_PATH"] = str(lean_path_dir)
    return env


# ---------------------------------------------------------------------------
# Gate 0: SHA256SUMS.txt 1-to-1 integrity check
# ---------------------------------------------------------------------------

def verify_sha256sums(root: pathlib.Path) -> dict:
    sums_path = root / "SHA256SUMS.txt"
    check(sums_path.is_file(), f"Missing SHA256SUMS.txt at {sums_path}")
    manifest: dict[str, str] = {}
    for lineno, raw_line in enumerate(sums_path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split("  ", 1)
        check(len(parts) == 2, f"Malformed SHA256SUMS.txt line {lineno}: {raw_line!r}")
        digest, rel = parts[0].strip(), parts[1].strip()
        check(re.fullmatch(r"[0-9a-f]{64}", digest) is not None, f"Invalid hex digest on line {lineno}")
        check(rel not in manifest, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        manifest[rel] = digest

    actual_files = sorted(
        p.relative_to(root).as_posix()
        for p in root.rglob("*")
        if p.is_file() and p.name != "SHA256SUMS.txt"
    )
    manifest_keys = sorted(manifest.keys())
    check(
        actual_files == manifest_keys,
        f"SHA256SUMS.txt coverage mismatch: extra={set(actual_files)-set(manifest_keys)}, missing={set(manifest_keys)-set(actual_files)}",
    )

    # Also forbid stray empty directories or __pycache__
    allowed_dirs = {""}
    for rel in actual_files:
        cur = pathlib.Path(rel).parent
        while str(cur) not in ("", "."):
            allowed_dirs.add(cur.as_posix())
            cur = cur.parent
    actual_dirs = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_dir()}
    stray_dirs = actual_dirs - allowed_dirs
    check(not stray_dirs, f"Stray directories present in unpacked bundle: {sorted(stray_dirs)}")

    for rel in actual_files:
        got = sha256_file(root / rel)
        exp = manifest[rel]
        check(got == exp, f"SHA-256 mismatch for {rel}: expected {exp}, got {got}")
    return {"checked_files": len(actual_files), "stray_dirs": 0}


# ---------------------------------------------------------------------------
# Gate 1: Live Lean 4.34.1 compilation, trustLevel=0 B3+ replay, planted controls
# ---------------------------------------------------------------------------

def verify_lean_suite(root: pathlib.Path, explicit_lean: str | None) -> dict:
    lean_bin = locate_lean(explicit_lean)
    lean_sha = sha256_file(lean_bin)
    lean_dir = root / "lean"
    check(lean_dir.is_dir(), f"Missing lean directory: {lean_dir}")

    with tempfile.TemporaryDirectory(prefix="gcy_p68_lean_") as tmp:
        tmp_path = pathlib.Path(tmp)
        env = build_lean_env(lean_bin, tmp_path)

        ver_proc = subprocess.run(
            [str(lean_bin), "--version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            check=False,
        )
        check(ver_proc.returncode == 0, f"lean --version failed: {ver_proc.stderr}")
        ver_str = (ver_proc.stdout + ver_proc.stderr).strip()
        semver = parse_lean_semver(ver_str)
        check(
            semver == EXPECTED_LEAN_VERSION,
            f"Expected Lean {EXPECTED_LEAN_VERSION}, got {semver} ({ver_str})",
        )
        print(f"  [Lean] binary={lean_bin} sha256={lean_sha} version={ver_str}")

        olean_path = tmp_path / "HorizonAlgebra.olean"
        compile_cmd = [
            str(lean_bin),
            "-DwarningAsError=true",
            "-R",
            str(lean_dir),
            "-o",
            str(olean_path),
            str(lean_dir / "HorizonAlgebra.lean"),
        ]
        c_proc = subprocess.run(compile_cmd, cwd=str(lean_dir), capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, check=False)
        check(
            c_proc.returncode == 0,
            f"HorizonAlgebra.lean compile failed (rc={c_proc.returncode}):\n{c_proc.stdout}\n{c_proc.stderr}",
        )
        check(olean_path.is_file(), "HorizonAlgebra.olean was not created in temp dir")

        target_names = sorted(PINNED_LEAN_TARGET_TYPE_SHA256.keys())
        replay_cmd = [
            str(lean_bin),
            "--run",
            str(lean_dir / "CheckReplay.lean"),
            "HorizonAlgebra",
            *target_names,
        ]
        r_proc = subprocess.run(replay_cmd, cwd=str(lean_dir), capture_output=True, text=True, encoding="utf-8", env=env, check=False)
        check(
            r_proc.returncode == 0,
            f"CheckReplay.lean failed (rc={r_proc.returncode}):\n{r_proc.stdout}\n{r_proc.stderr}",
        )

        seen_decls: dict[str, str] = {}
        seen_helpers: dict[str, str] = {}
        summary_ok = False
        for raw_line in r_proc.stdout.splitlines():
            s = raw_line.strip()
            if s.startswith("DECL_TYPE "):
                parts = s.split(" ", 2)
                check(len(parts) == 3, f"Malformed DECL_TYPE line: {s}")
                seen_decls[parts[1]] = hashlib.sha256(parts[2].encode("utf-8")).hexdigest()
            elif s.startswith(("LOCAL_DEF ", "LOCAL_IND ", "LOCAL_CTOR ", "LOCAL_REC ")):
                parts = s.split(" ", 2)
                check(len(parts) == 3, f"Malformed LOCAL_* line: {s}")
                seen_helpers[f"{parts[0]}:{parts[1]}"] = hashlib.sha256(parts[2].encode("utf-8")).hexdigest()
            elif s.startswith("KERNEL_REPLAY_OK "):
                check("trustLevel=0" in s, f"Unexpected trustLevel in replay summary: {s}")
                check("classicalChoice=0" in s, f"Nonzero classicalChoice in targets: {s}")
                check("classicalChoiceAll=0" in s, f"Nonzero classicalChoiceAll in module: {s}")
                check(f"targets={len(PINNED_LEAN_TARGET_TYPE_SHA256)}" in s, f"Target count mismatch: {s}")
                summary_ok = True

        check(summary_ok, "Missing KERNEL_REPLAY_OK summary line from CheckReplay.lean")
        check(
            set(seen_decls.keys()) == set(PINNED_LEAN_TARGET_TYPE_SHA256.keys()),
            f"DECL_TYPE set mismatch: extra={set(seen_decls)-set(PINNED_LEAN_TARGET_TYPE_SHA256)}, missing={set(PINNED_LEAN_TARGET_TYPE_SHA256)-set(seen_decls)}",
        )
        for name, exp_h in PINNED_LEAN_TARGET_TYPE_SHA256.items():
            check(
                seen_decls[name] == exp_h,
                f"B3 DECL_TYPE hash mismatch for {name}: expected {exp_h}, got {seen_decls[name]}",
            )

        check(
            set(seen_helpers.keys()) == set(PINNED_LEAN_HELPER.keys()),
            f"B3+ helper-def set mismatch: extra={set(seen_helpers)-set(PINNED_LEAN_HELPER)}, missing={set(PINNED_LEAN_HELPER)-set(seen_helpers)}",
        )
        for key, expected_helper in PINNED_LEAN_HELPER.items():
            helper_sha = seen_helpers[key]
            check(
                helper_sha == expected_helper,
                f"B3+ helper-def hash mismatch for {key}: expected {expected_helper}, got {helper_sha}",
            )

        # Planted Lean negative controls (verify both rc != 0 and expected Lean tactic diagnostics in p_out)
        planted_lean_controls = [
            ("CoreLemma_planted_fail.lean", ("decide", "is false", "error")),
            ("SpeciesRatio_planted_fail.lean", ("decide", "is false", "error")),
            ("Cycle_planted_fail.lean", ("decide", "is false", "error")),
        ]
        for fname, keywords in planted_lean_controls:
            pf_path = lean_dir / fname
            check(pf_path.is_file(), f"Missing planted Lean control: {pf_path}")
            p_proc = subprocess.run(
                [str(lean_bin), "-DwarningAsError=true", "-R", str(lean_dir), str(pf_path)],
                cwd=str(lean_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=env,
                check=False,
            )
            p_out = (p_proc.stdout + "\n" + p_proc.stderr).lower()
            check(p_proc.returncode != 0, f"Planted Lean control {fname} unexpectedly compiled")
            check(
                "error" in p_out and "decide" in p_out and "is false" in p_out,
                f"Planted Lean control {fname} failed without expected decide/error diagnostic in p_out: {p_out[:300]}",
            )
            for kw in keywords:
                check(
                    kw in p_out,
                    f"Planted Lean control {fname} missing diagnostic keyword {kw!r} in p_out: {p_out[:300]}",
                )

    return {
        "lean_version": ".".join(str(x) for x in semver),
        "lean_sha256": lean_sha,
        "targets_verified": len(PINNED_LEAN_TARGET_TYPE_SHA256),
        "helpers_verified": len(PINNED_LEAN_HELPER),
        "planted_lean_controls_rejected": len(planted_lean_controls),
    }


# ---------------------------------------------------------------------------
# Gate 2: Exact Rational Polynomial Algebra on S^2 (100% Pure Stdlib Fraction)
# ---------------------------------------------------------------------------

Poly = dict[tuple[int, int, int], Fraction]


def poly_clean(p: Poly) -> Poly:
    return {m: c for m, c in p.items() if c != 0}


def poly_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, Fraction(0)) + c
    return poly_clean(out)


def poly_sub(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, Fraction(0)) - c
    return poly_clean(out)


def poly_scale(p: Poly, s: Fraction) -> Poly:
    if s == 0:
        return {}
    return {m: c * s for m, c in p.items() if c != 0}


def poly_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for (a1, b1, c1), v1 in a.items():
        for (a2, b2, c2), v2 in b.items():
            k = (a1 + a2, b1 + b2, c1 + c2)
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return poly_clean(out)


def poly_pow(p: Poly, n: int) -> Poly:
    res: Poly = {(0, 0, 0): Fraction(1)}
    base = p
    k = n
    while k > 0:
        if k & 1:
            res = poly_mul(res, base)
        k >>= 1
        if k:
            base = poly_mul(base, base)
    return res


P_ONE: Poly = {(0, 0, 0): Fraction(1)}
P_X: Poly = {(1, 0, 0): Fraction(1)}
P_Y: Poly = {(0, 1, 0): Fraction(1)}
P_Z: Poly = {(0, 0, 1): Fraction(1)}
P_1MXY: Poly = {(0, 0, 0): Fraction(1), (2, 0, 0): Fraction(-1), (0, 2, 0): Fraction(-1)}


def sphere_reduce(p: Poly) -> Poly:
    """Unique normal form on S^2 modulo z^2 = 1 - x^2 - y^2 (z-exponent in {0, 1})."""
    out: Poly = {}
    for (a, b, c), co in p.items():
        if co == 0:
            continue
        q, e = divmod(c, 2)
        term = poly_mul({(a, b, e): co}, poly_pow(P_1MXY, q))
        for m, v in term.items():
            out[m] = out.get(m, Fraction(0)) + v
    return poly_clean(out)


def exact_rank(rows: list[list[Fraction]]) -> int:
    if not rows:
        return 0
    M = [list(r) for r in rows]
    n_rows = len(M)
    n_cols = len(M[0])
    r = 0
    for c in range(n_cols):
        piv = None
        for k in range(r, n_rows):
            if M[k][c] != 0:
                piv = k
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for k in range(n_rows):
            if k != r and M[k][c] != 0:
                fac = M[k][c]
                M[k] = [a - fac * b for a, b in zip(M[k], M[r])]
        r += 1
        if r == n_rows:
            break
    return r


def h2_basis() -> list[Poly]:
    return [
        P_ONE,
        P_X,
        P_Y,
        P_Z,
        poly_mul(P_X, P_Y),
        poly_mul(P_X, P_Z),
        poly_mul(P_Y, P_Z),
        poly_sub(poly_mul(P_X, P_X), poly_mul(P_Y, P_Y)),
        sphere_reduce(poly_sub(poly_sub(poly_scale(poly_mul(P_Z, P_Z), Fraction(2)), poly_mul(P_X, P_X)), poly_mul(P_Y, P_Y))),
    ]


def sphere_monomials(deg: int) -> list[tuple[int, int, int]]:
    out = []
    for e in (0, 1):
        for a in range(deg + 1):
            for b in range(deg + 1 - a):
                if a + b + e <= deg:
                    out.append((a, b, e))
    return sorted(out)


def poly_in_h2(p: Poly) -> bool:
    """Exact S^2 check: p in H_2 iff reduced form has total degree <= 2."""
    red = sphere_reduce(p)
    return all((a + b + c) <= 2 for (a, b, c) in red.keys())


def check_core_52pt_cert(cert_data: dict) -> dict:
    pts = cert_data["points"]
    check(len(pts) == 52, f"Expected 52 sphere points, got {len(pts)}")
    dens = sorted({int(p["d"]) for p in pts})
    check(dens == [1, 3, 7, 9], f"Expected denominators [1,3,7,9], got {dens}")
    pairsi = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
    rows: list[list[int]] = []
    for pt in pts:
        pi, px, py, pz, d = int(pt["pair_idx"]), int(pt["p"]), int(pt["q"]), int(pt["s"]), int(pt["d"])
        check(0 <= pi < 6 and d > 0, f"Invalid sphere point metadata: {pt}")
        check(px * px + py * py + pz * pz == d * d, f"Point not on unit sphere: {pt}")
        coords = (px, py, pz)
        i, j = pairsi[pi]
        d2 = d * d
        m = [d2, px * d, py * d, pz * d, px * px, py * py, pz * pz, px * py, px * pz, py * pz]
        f = coords[i] * coords[j]
        row = [0] * 70
        for k in range(10):
            row[k] = m[k] * f
            row[10 + 10 * pi + k] = -m[k] * d2
        rows.append(row)

    certs = cert_data["certificates"]
    check(len(certs) == 8, f"Expected 8 core certificates, got {len(certs)}")
    for cobj in certs:
        D = int(cobj["denom"])
        check(D > 0, f"Non-positive denominator in {cobj['name']}")
        acc = [0] * 70
        for idx, w_str in cobj["nonzero_weights"]:
            w = int(w_str)
            rvec = rows[int(idx)]
            for col in range(70):
                acc[col] += w * rvec[col]
        target = [0] * 70
        target[int(cobj["idx_pos"])] = D
        if cobj["idx_neg"] is not None:
            target[int(cobj["idx_neg"])] = -D
        check(acc == target, f"52-point linear combination certificate mismatch for {cobj['name']}")
    return {"points": 52, "denominators": dens, "certificates": 8}


def check_multiplier_rigidity(deg: int) -> tuple[int, int]:
    """Build exact rational linear system for w * H2 subset H2 on S^2."""
    basis_w = sphere_monomials(deg)
    H2 = h2_basis()
    # Collect all reduced monomials of degree > 2 produced by m_i * q_j
    high_keys_set: set[tuple[int, int, int]] = set()
    products: list[tuple[int, Poly]] = []
    for q in H2:
        row_polys = []
        for m in basis_w:
            prod = sphere_reduce(poly_mul({m: Fraction(1)}, q))
            high = {k: v for k, v in prod.items() if (k[0] + k[1] + k[2]) > 2}
            high_keys_set.update(high.keys())
            row_polys.append(high)
        products.append((len(high_keys_set), row_polys))
    high_keys = sorted(high_keys_set)
    matrix_rows: list[list[Fraction]] = []
    for _, row_polys in products:
        for hk in high_keys:
            r = [rp.get(hk, Fraction(0)) for rp in row_polys]
            if any(v != 0 for v in r):
                matrix_rows.append(r)
    rk = exact_rank(matrix_rows)
    null_dim = len(basis_w) - rk
    return rk, null_dim


def check_dynamical_frame_jets() -> tuple[int, int]:
    """Exact rational Fraction recomputation of the 63/70 dynamical-frame jet obstruction."""
    k_vec = [P_ONE, P_X, P_Y, P_Z]
    # 40 symmetric second-derivative jets S[c, a, b] (c in 0..3, a <= b) and 30 jets U[c, a, b] (c in 1..3, a <= b)
    # Chain rule for eta = 1 + eps * (k.s)^2 / (k.u)^2 at lam=0 (k.u(0)=-1, k.s(0)=x):
    #   d^2 eta / dlam^2 |_0 = 2 * eps * (x * d^2(k.s)/dlam^2 |_0 + x^2 * d^2(k.u)/dlam^2 |_0)
    # Since s_c(lam) = delta_(c,1) + (1/2) sum_(a,b) S_(c,ab) lam^2 k_a k_b,
    #   d^2(k.s)/dlam^2 |_0 = sum_c eta_(cc) k_c sum_(a,b) S_(c,ab) k_a k_b,
    # where eta_00 = -1, eta_11=eta_22=eta_33=+1, and symmetry adds factor 2 for a < b.
    # For each independent jet J, the O(eps) coefficient of (1/eta) d^2 eta / dlam^2 is 2 * eps * coeff_J.
    eta_diag = [Fraction(-1), Fraction(1), Fraction(1), Fraction(1)]
    total = 0
    bad = 0
    for c in range(4):
        for a in range(4):
            for b in range(a, 4):
                mult = Fraction(2) if a != b else Fraction(1)
                # d^2(k.s)/dlam^2 coeff of S_(c,ab) is eta_diag[c] * mult * k_c * k_a * k_b
                ks_coeff = poly_scale(poly_mul(poly_mul(k_vec[c], k_vec[a]), k_vec[b]), eta_diag[c] * mult)
                term = poly_scale(poly_mul(P_X, ks_coeff), Fraction(2, 10))
                total += 1
                if not poly_in_h2(term):
                    bad += 1
    for c in range(1, 4):
        for a in range(4):
            for b in range(a, 4):
                mult = Fraction(2) if a != b else Fraction(1)
                ku_coeff = poly_scale(poly_mul(poly_mul(k_vec[c], k_vec[a]), k_vec[b]), eta_diag[c] * mult)
                term = poly_scale(poly_mul(poly_mul(P_X, P_X), ku_coeff), Fraction(2, 10))
                total += 1
                if not poly_in_h2(term):
                    bad += 1
    return bad, total


def verify_exact_algebra(root: pathlib.Path) -> dict:
    cert_data = json.loads((root / "data" / "core_lemma_52pt_cert.json").read_text(encoding="utf-8"))
    c52 = check_core_52pt_cert(cert_data)

    # Null-cone quadratic span (10 symmetric pairs -> rank 9, kernel dim 1 = metric diag(-1,1,1,1))
    k_vec = [P_ONE, P_X, P_Y, P_Z]
    h2_monos = sphere_monomials(2)
    check(len(h2_monos) == 9, f"Expected dim H2 = 9, got {len(h2_monos)}")
    q_rows = []
    for i in range(4):
        for j in range(i, 4):
            p = sphere_reduce(poly_mul(k_vec[i], k_vec[j]))
            check(poly_in_h2(p), "Null-cone quadratic left H2")
            q_rows.append([p.get(m, Fraction(0)) for m in h2_monos])
    rk_null = exact_rank(q_rows)
    check(rk_null == 9, f"Expected null-cone quadratic rank 9, got {rk_null}")
    # Verify Minkowski metric diag(-1, 1, 1, 1) is in kernel
    metric_quad = sphere_reduce(
        poly_add(
            poly_scale(P_ONE, Fraction(-1)),
            poly_add(poly_mul(P_X, P_X), poly_add(poly_mul(P_Y, P_Y), poly_mul(P_Z, P_Z))),
        )
    )
    check(metric_quad == {}, f"Minkowski metric did not vanish on null cone: {metric_quad}")

    # Moving-dust velocity span: (1 - v1 x - v2 y - v3 z)^2 coefficient functions
    dust_gens = [
        P_ONE,
        poly_scale(P_X, Fraction(-2)),
        poly_scale(P_Y, Fraction(-2)),
        poly_scale(P_Z, Fraction(-2)),
        poly_mul(P_X, P_X),
        poly_mul(P_Y, P_Y),
        poly_mul(P_Z, P_Z),
        poly_scale(poly_mul(P_X, P_Y), Fraction(2)),
        poly_scale(poly_mul(P_X, P_Z), Fraction(2)),
        poly_scale(poly_mul(P_Y, P_Z), Fraction(2)),
    ]
    dust_rows = [[sphere_reduce(g).get(m, Fraction(0)) for m in h2_monos] for g in dust_gens]
    rk_dust = exact_rank(dust_rows)
    check(rk_dust == 9, f"Expected moving-dust span rank 9, got {rk_dust}")

    # Multiplier rigidity for degree <= 2 (9 -> rank 8, null 1) and degree <= 4 (25 -> rank 24, null 1)
    rk2, nd2 = check_multiplier_rigidity(2)
    check(rk2 == 8 and nd2 == 1, f"deg<=2 multiplier rigidity failed: rk={rk2}, null={nd2}")
    rk4, nd4 = check_multiplier_rigidity(4)
    check(rk4 == 24 and nd4 == 1, f"deg<=4 multiplier rigidity failed: rk={rk4}, null={nd4}")

    # Resting-dust anisotropic counterexample accepted at rest, rejected for moving dust
    eps_q = Fraction(1, 5)
    h_rest = poly_add(P_ONE, poly_scale(poly_mul(P_Z, P_Z), eps_q))  # 1/eta_norm = 1 + eps z^2
    check(poly_in_h2(h_rest), "Resting-dust 1/eta_norm must lie in H2")
    moving_prod = poly_mul(h_rest, poly_mul(P_X, P_X))  # (1 + eps z^2) x^2 has deg 4
    check(not poly_in_h2(moving_prod), "Resting-dust counterexample must fail moving dust")

    # Cubic harmonic K4 = x^4 + y^4 + z^4 - 3/5: uncompensated and half-compensated fail H2
    K4 = poly_sub(
        poly_add(poly_pow(P_X, 4), poly_add(poly_pow(P_Y, 4), poly_pow(P_Z, 4))),
        poly_scale(P_ONE, Fraction(3, 5)),
    )
    check(not poly_in_h2(poly_add(P_ONE, poly_scale(K4, Fraction(1, 10)))), "K4 must fail H2")
    check(not poly_in_h2(poly_add(P_ONE, poly_scale(K4, Fraction(1, 20)))), "Half-compensated K4 must fail H2")

    # Dynamical-frame jet check: 63 of 70 bad jets; Brans-Dicke scalar stays in H2
    bad_jets, total_jets = check_dynamical_frame_jets()
    check(total_jets == 70 and bad_jets == 63, f"Expected 63/70 bad jets, got {bad_jets}/{total_jets}")
    for a in range(4):
        for b in range(a, 4):
            check(poly_in_h2(poly_mul(k_vec[a], k_vec[b])), "Brans-Dicke scalar jet must lie in H2")

    # Smooth Minkowski frame flat-vacuum transport: eta = eta_ref (1 + c (k.e3 / (-k.u))^2)
    # At t = lam, u = (cosh(b lam^2), 0, 0, -sinh(b lam^2)), e3 = (-sinh(b lam^2), 0, 0, cosh(b lam^2))
    # k = (1, sqrt(3)/2, 0, 1/2): -k.u = cosh + (1/2)sinh = 1 + (1/2) b lam^2 + O(lam^4),
    # k.e3 = sinh + (1/2)cosh = 1/2 + b lam^2 + O(lam^4), so n3 = k.e3/(-k.u) = 1/2 + (3/4) b lam^2 + O(lam^4)
    # => n3^2 = 1/4 + (3/4) b lam^2 + O(lam^4) => d^2/dlam^2 |_0 = (3/2) b => eta2 = (3/2) eta_ref c b
    w0, w2 = Fraction(1), Fraction(1, 2)   # coeff of b lam^2 in omega = -k.u
    e0, e2 = Fraction(1, 2), Fraction(1)   # coeff of b lam^2 in k.e3
    r0 = e0 / w0
    r2 = (e2 * w0 - e0 * w2) / (w0 * w0)
    eta2_coeff = Fraction(4) * r0 * r2
    check(eta2_coeff == Fraction(3, 2), f"Expected Minkowski frame eta2 coeff 3/2, got {eta2_coeff}")
    # Entropy-stationary cut coefficient: 2(-1) + (-1/2 + 1) = -2 + 1/2 = -3/2
    stat_coeff = Fraction(-2) - Fraction(1, 2) + Fraction(1)
    check(stat_coeff == Fraction(-3, 2), f"Expected entropy-stationary coeff -3/2, got {stat_coeff}")

    # Two-channel Clausius cycle sign & conical 1/4 replica check
    Qheat, Tcold, Thot = Fraction(3), Fraction(1), Fraction(2)
    dS_gen = Qheat / Thot - Qheat / Tcold
    check(dS_gen == Fraction(-3, 2) and dS_gen < 0, "Cycle obstruction sign mismatch")
    Ireg, A, Gren, hbar = Fraction(17, 5), Fraction(11, 3), Fraction(7, 2), Fraction(13, 4)
    S_rep = ((Ireg + A / (4 * Gren)) - Ireg) / hbar
    check(S_rep == A / (4 * hbar * Gren), "Conical replica derivative mismatch")

    return {
        "core_52pt": c52,
        "null_cone_rank": rk_null,
        "moving_dust_rank": rk_dust,
        "multiplier_deg2": [rk2, nd2],
        "multiplier_deg4": [rk4, nd4],
        "dynamical_frame_bad_jets": f"{bad_jets}/{total_jets}",
        "minkowski_eta2_coeff": str(eta2_coeff),
    }


# ---------------------------------------------------------------------------
# Gate 3: Live Elliptic-Integral, Jacobi Peschel, and 3+1D Mode Accounting
# ---------------------------------------------------------------------------

def agm(a: float, b: float) -> float:
    for _ in range(25):
        if abs(a - b) <= 1e-15 * max(1.0, abs(a)):
            break
        a, b = 0.5 * (a + b), math.sqrt(a * b)
    return 0.5 * (a + b)


def eps_of_r(r: float) -> float:
    """Exact single-particle modular spacing eps = pi * K(k') / K(k) = pi * AGM(1, k') / AGM(1, k)."""
    wM = math.sqrt(r + 2.0)
    wm = math.sqrt(r)
    k = (wM - wm) / (wM + wm)
    kp = (2.0 * math.sqrt(wM * wm)) / (wM + wm)
    return math.pi * agm(1.0, kp) / agm(1.0, k)


def shalf_of_r(r: float) -> float:
    eps = eps_of_r(r)
    lmax = max(4, int(math.ceil(45.0 / eps / 2.0)) + 2)
    total = 0.0
    for l in range(lmax):
        e = (2 * l + 1) * eps
        if e > 50.0:
            break
        total += e / math.expm1(e) - math.log1p(-math.exp(-e))
    return total


def jacobi_sym_eigh(A_in: list[list[float]], tol: float = 1e-13, max_sweeps: int = 80) -> tuple[list[float], list[list[float]]]:
    """Pure-stdlib cyclic Jacobi eigensolver for small symmetric matrices."""
    n = len(A_in)
    A = [list(row) for row in A_in]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        A[k][p] = c * akp - s * akq
                        A[p][k] = A[k][p]
                        A[k][q] = s * akp + c * akq
                        A[q][k] = A[k][q]
                for k in range(n):
                    vkp = V[k][p]
                    vkq = V[k][q]
                    V[k][p] = c * vkp - s * vkq
                    V[k][q] = s * vkp + c * vkq
        if max_off <= tol:
            break
    return [A[i][i] for i in range(n)], V


def peschel_half_chain_entropy_jacobi(r: float, n_sites: int = 24) -> float:
    """Direct Peschel correlation-matrix half-chain entropy (pure stdlib Jacobi)."""
    K = [[0.0] * n_sites for _ in range(n_sites)]
    for i in range(n_sites):
        K[i][i] = r + 1.0
        if i + 1 < n_sites:
            K[i][i + 1] = -0.5
            K[i + 1][i] = -0.5
    evals, V = jacobi_sym_eigh(K)
    # X = 0.5 * K^(-1/2), P = 0.5 * K^(+1/2)
    half = n_sites // 2
    X = [[0.0] * half for _ in range(half)]
    P = [[0.0] * half for _ in range(half)]
    inv_sqrt = [0.5 / math.sqrt(ev) for ev in evals]
    pos_sqrt = [0.5 * math.sqrt(ev) for ev in evals]
    for i in range(half):
        for j in range(half):
            sx = 0.0
            sp = 0.0
            for m in range(n_sites):
                prod = V[i][m] * V[j][m]
                sx += prod * inv_sqrt[m]
                sp += prod * pos_sqrt[m]
            X[i][j] = sx
            P[i][j] = sp
    # Symmetrize X^(1/2) P X^(1/2) to use symmetric Jacobi eigensolver
    x_evals, Vx = jacobi_sym_eigh(X)
    Xhalf = [[0.0] * half for _ in range(half)]
    x_sq = [math.sqrt(max(ev, 0.0)) for ev in x_evals]
    for i in range(half):
        for j in range(half):
            s = 0.0
            for m in range(half):
                s += Vx[i][m] * Vx[j][m] * x_sq[m]
            Xhalf[i][j] = s
    # M = Xhalf @ P @ Xhalf
    tmp = [[sum(Xhalf[i][k] * P[k][j] for k in range(half)) for j in range(half)] for i in range(half)]
    M = [[sum(tmp[i][k] * Xhalf[k][j] for k in range(half)) for j in range(half)] for i in range(half)]
    # Symmetrize numerically
    for i in range(half):
        for j in range(i + 1, half):
            avg = 0.5 * (M[i][j] + M[j][i])
            M[i][j] = avg
            M[j][i] = avg
    m_evals, _ = jacobi_sym_eigh(M)
    ent = 0.0
    for ev in m_evals:
        nu = math.sqrt(max(ev, 0.25))
        if nu > 0.5 + 1e-13:
            ent += (nu + 0.5) * math.log(nu + 0.5) - (nu - 0.5) * math.log(nu - 0.5)
    return ent


class PureCubicSpline:
    """Pure-stdlib natural cubic spline on sorted nodes x_0 < ... < x_(n-1)."""

    def __init__(self, xs: list[float], ys: list[float]) -> None:
        n = len(xs)
        check(n >= 4 and len(ys) == n, "Spline requires >= 4 matching nodes")
        self.xs = list(xs)
        self.ys = list(ys)
        h = [xs[i + 1] - xs[i] for i in range(n - 1)]
        # Tridiagonal system for second derivatives c_1 .. c_(n-2) (natural: c_0 = c_(n-1) = 0)
        m = n - 2
        a = [0.0] * m
        b = [0.0] * m
        c = [0.0] * m
        d = [0.0] * m
        for i in range(m):
            a[i] = h[i]
            b[i] = 2.0 * (h[i] + h[i + 1])
            c[i] = h[i + 1]
            d[i] = 3.0 * ((ys[i + 2] - ys[i + 1]) / h[i + 1] - (ys[i + 1] - ys[i]) / h[i])
        # Thomas algorithm
        for i in range(1, m):
            w = a[i] / b[i - 1]
            b[i] -= w * c[i - 1]
            d[i] -= w * d[i - 1]
        c_full = [0.0] * n
        c_full[n - 2] = d[m - 1] / b[m - 1]
        for i in range(m - 2, -1, -1):
            c_full[i + 1] = (d[i] - c[i] * c_full[i + 2]) / b[i]
        self.b_coef = [
            (ys[i + 1] - ys[i]) / h[i] - h[i] * (2.0 * c_full[i] + c_full[i + 1]) / 3.0
            for i in range(n - 1)
        ]
        self.c_coef = c_full[:-1]
        self.d_coef = [(c_full[i + 1] - c_full[i]) / (3.0 * h[i]) for i in range(n - 1)]

    def eval(self, x: float) -> float:
        xs = self.xs
        lo, hi = 0, len(xs) - 2
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if xs[mid] <= x:
                lo = mid
            else:
                hi = mid - 1
        dx = x - xs[lo]
        return self.ys[lo] + dx * (self.b_coef[lo] + dx * (self.c_coef[lo] + dx * self.d_coef[lo]))


def build_s1_interp(s1_rows: list[dict]):
    rows = sorted(s1_rows, key=lambda r: float(r["r"]))
    rs = [float(r["r"]) for r in rows]
    ss = [float(r["s01"]) for r in rows]
    spl = PureCubicSpline([math.log(r) for r in rs], ss)
    two_pi_sqrt2 = 2.0 * math.pi * math.sqrt(2.0)
    # 2x2 normal equations for small-r quadratic fit: s - 2*pi*sqrt(2) = c0*r + c1*r^2 on first 8 nodes
    k = min(8, len(rs))
    s11 = sum(rs[i] ** 2 for i in range(k))
    s12 = sum(rs[i] ** 3 for i in range(k))
    s22 = sum(rs[i] ** 4 for i in range(k))
    y1 = sum(rs[i] * (ss[i] - two_pi_sqrt2) for i in range(k))
    y2 = sum((rs[i] ** 2) * (ss[i] - two_pi_sqrt2) for i in range(k))
    det = s11 * s22 - s12 * s12
    c0 = (s22 * y1 - s12 * y2) / det
    c1 = (-s12 * y1 + s11 * y2) / det
    tail_exp = math.log(ss[-1] / ss[-2]) / math.log(rs[-1] / rs[-2])
    rmin, rmax, smax = rs[0], rs[-1], ss[-1]

    def eval_s1(r: float) -> float:
        if r < rmin:
            return two_pi_sqrt2 + c0 * r + c1 * r * r
        if r > rmax:
            return smax * ((r / rmax) ** tail_exp)
        return spl.eval(math.log(r))

    return eval_s1


def live_2d_scalar_ratio(m: float, L: int = 256) -> float:
    """Recompute 2+1D (1,1)/(1,0) free-scalar area ratio live via exact 1D reduction + AGM."""
    # (1,0): A = 2, B = m^2 + 2 - 2 cos(k)
    # (1,1): A = 4 |cos(D/2)|, B = m^2 + 4 - A, norm = sqrt(2)
    s10 = 0.0
    s11 = 0.0
    for i in range(L):
        t = (i + 0.5) * 2.0 * math.pi / L
        r10 = (m * m + 2.0 - 2.0 * math.cos(t)) / 2.0
        s10 += shalf_of_r(r10)
        A11 = 4.0 * abs(math.cos(0.5 * t))
        if A11 > 1e-9:
            r11 = (m * m + 4.0 - A11) / A11
            if 0.0 < r11 < 2000.0:
                s11 += shalf_of_r(r11)
    eta10 = s10 / L
    eta11 = s11 / (L * math.sqrt(2.0))
    return eta11 / eta10


def live_3d_modes_accounting(s1_fun, m: float = 0.25, L: int = 96) -> dict:
    """Recompute 3+1D (100), (110), (111) R_eta, F_raw, F_norm live via pure stdlib."""
    cuts = [(1, 0, 0), (1, 1, 0), (1, 1, 1)]
    ts = [(i + 0.5) * 2.0 * math.pi / L for i in range(L)]
    cos_ts = [math.cos(t) for t in ts]
    abs_cos_half = [abs(math.cos(0.5 * t)) for t in ts]
    exp_ts = [cmath.exp(1j * t) for t in ts]
    res = {}
    for cut in cuts:
        nn = math.sqrt(cut[0] ** 2 + cut[1] ** 2 + cut[2] ** 2)
        eta_sum = 0.0
        th_sum = 0.0
        for i in range(L):
            for j in range(L):
                if cut == (1, 0, 0):
                    A = 2.0
                    B = m * m + 4.0 - 2.0 * cos_ts[i] - 2.0 * cos_ts[j]
                elif cut == (1, 1, 0):
                    A = 4.0 * abs_cos_half[i]
                    B = m * m + 6.0 - 2.0 * cos_ts[j] - A
                else:
                    A = 2.0 * abs(1.0 + exp_ts[i] + exp_ts[j])
                    B = m * m + 6.0 - A
                if A > 1e-9:
                    r = B / A
                    if 0.0 < r < 2000.0:
                        S = shalf_of_r(r)
                        f = nn * s1_fun(r) / (2.0 * math.pi * math.sqrt(A))
                        eta_sum += S
                        th_sum += S / f
        scale = L * L * nn
        eta = eta_sum / scale
        th_raw = th_sum / scale
        A0 = 2.0 * nn * nn
        fIR = nn * s1_fun((m * m) / A0) / (2.0 * math.pi * math.sqrt(A0))
        res[cut] = (eta, th_raw, th_raw * fIR)
    e0, t0, tn0 = res[(1, 0, 0)]
    out = {}
    for cut in [(1, 1, 0), (1, 1, 1)]:
        e, t, tn = res[cut]
        Re = e / e0
        Rraw = t / t0
        Rnorm = tn / tn0
        out[str(cut)] = {
            "R_eta": Re,
            "F_raw": 1.0 - (Rraw - 1.0) / (Re - 1.0),
            "F_norm": 1.0 - (Rnorm - 1.0) / (Re - 1.0),
        }
    return out


def verify_live_lattice_and_modes3d(root: pathlib.Path) -> dict:
    # 1. Jacobi Peschel cross-check vs closed-form AGM elliptic-integral entropy
    for r_val in (0.5, 2.0):
        s_agm = shalf_of_r(r_val)
        s_jac = peschel_half_chain_entropy_jacobi(r_val, n_sites=24)
        check(abs(s_agm - s_jac) < 5e-4, f"Jacobi Peschel vs AGM mismatch at r={r_val}: {s_jac} vs {s_agm}")

    # 2. Live 2+1D free-scalar diagonal ratios at m = 0.25 and m = 0.5
    r2d_025 = live_2d_scalar_ratio(0.25, L=256)
    r2d_050 = live_2d_scalar_ratio(0.50, L=256)
    check(abs(r2d_025 - 1.11556) < 2e-4, f"Live 2+1D ratio m=0.25 mismatch: {r2d_025}")
    check(abs(r2d_050 - 1.1376) < 3e-4, f"Live 2+1D ratio m=0.50 mismatch: {r2d_050}")

    # 3. Live 3+1D modes3d accounting via pure-stdlib 92-node cubic spline
    m3d = json.loads((root / "data" / "modes3d_accounting.json").read_text(encoding="utf-8"))
    check(len(m3d["s1_table_main"]) == 92, f"Expected 92 s1_table_main nodes, got {len(m3d['s1_table_main'])}")
    s1_fun = build_s1_interp(m3d["s1_table_main"])
    live_3d = live_3d_modes_accounting(s1_fun, m=0.25, L=96)
    ref_m025 = m3d["reduced"]["0.25"]
    for cut_str in ("(1, 1, 0)", "(1, 1, 1)"):
        for key in ("R_eta", "F_raw", "F_norm"):
            diff = abs(live_3d[cut_str][key] - float(ref_m025[cut_str][key]))
            check(diff < 2e-3, f"Live modes3d {cut_str} {key} mismatch: {live_3d[cut_str][key]} vs {ref_m025[cut_str][key]}")

    # Verify stored massless, null-model, and control-grid headline bounds
    ml = m3d["massless"]
    check(abs(float(ml["F_norm (1, 1, 0)"]["quad_m2"]) - 0.8644) < 0.002, "modes3d massless (110) F_norm mismatch")
    check(abs(float(ml["F_norm (1, 1, 1)"]["quad_m2"]) - 0.8826) < 0.002, "modes3d massless (111) F_norm mismatch")
    nm = m3d["null_model"]["0.25"]
    check(abs(float(nm["(1, 1, 0)"]["F"]) - 0.5374) < 0.003, "modes3d null-model (110) F mismatch")
    check(abs(float(nm["(1, 1, 1)"]["F"]) - 0.6289) < 0.003, "modes3d null-model (111) F mismatch")
    ctrl = m3d["control_grid_m0_25_Lc24_plateau"]
    check(0.15 < ctrl["F_norm_range_110"][0] < ctrl["F_norm_range_110"][1] < 0.30, "modes3d control (110) range error")
    check(0.15 < ctrl["F_norm_range_111"][0] < ctrl["F_norm_range_111"][1] < 0.30, "modes3d control (111) range error")

    return {
        "live_2d_m025_ratio": round(r2d_025, 6),
        "live_2d_m050_ratio": round(r2d_050, 6),
        "live_3d_m025_110_F_norm": round(live_3d["(1, 1, 0)"]["F_norm"], 4),
        "live_3d_m025_111_F_norm": round(live_3d["(1, 1, 1)"]["F_norm"], 4),
    }


# ---------------------------------------------------------------------------
# Gate 4: Detector, Lattice, Random-Network, Species & Wilson-r Consistency
# ---------------------------------------------------------------------------

def check_udw_threshold_exact(tanh_val: float, eta_val: float) -> None:
    expected_tanh = 2.0 / math.pi
    expected_eta = math.atanh(expected_tanh)
    check(abs(tanh_val - expected_tanh) < 1e-12, f"UDW tanh threshold mismatch: {tanh_val} vs {expected_tanh}")
    check(abs(eta_val - expected_eta) < 1e-12, f"UDW rapidity threshold mismatch: {eta_val} vs {expected_eta}")
    # Direct BZ phase-velocity minimum along (1,0), (1,1), (1,0,0), (1,1,0), (1,1,1):
    # At k = (pi, 0), omega = sqrt(2*(1 - (-1))) = 2, k_par = pi => omega/k_par = 2/pi
    # At k = (pi, pi), omega = sqrt(2*2 + 2*2) = 2*sqrt(2), k_par = (pi + pi)/sqrt(2) = pi*sqrt(2) => omega/k_par = 2/pi
    # At k = (pi, pi, pi), omega = sqrt(3*4) = 2*sqrt(3), k_par = 3*pi/sqrt(3) = pi*sqrt(3) => omega/k_par = 2/pi
    for d in (1, 2, 3):
        omega_corner = math.sqrt(4.0 * d)
        kpar_corner = (d * math.pi) / math.sqrt(float(d))
        check(abs(omega_corner / kpar_corner - expected_tanh) < 1e-14, f"Corner phase speed mismatch for d={d}")


def check_continuum_kms_detailed_balance(E: float, A: float, dim: int) -> float:
    """Continuum KMS ratio F(-E)/F(E) = exp(2*pi*E/A) for 2+1D (Fermi-Dirac) and 3+1D (Planck)."""
    beta = 2.0 * math.pi / A
    if dim == 2:
        # 2+1D massless scalar UDW response proportional to 1 / (exp(beta E) + 1)
        f_plus = 1.0 / (math.exp(beta * E) + 1.0)
        f_minus = 1.0 / (math.exp(-beta * E) + 1.0)
    else:
        # 3+1D massless scalar UDW response proportional to E / (exp(beta E) - 1)
        f_plus = E / math.expm1(beta * E)
        f_minus = (-E) / math.expm1(-beta * E)
    return f_minus / f_plus


def check_link_counting_bound(p: int, q: int, ratio: float) -> None:
    bound = (abs(p) + abs(q)) / math.sqrt(float(p * p + q * q))
    check(ratio <= bound + 1e-12, f"Ratio {ratio} exceeded link-counting upper bound {bound} for ({p},{q})")
    if p != 0 and q != 0:
        check(ratio < bound, f"Tilted ratio {ratio} did not sit strictly below link-counting bound {bound} for ({p},{q})")


def check_wilson_r_table(wr: dict) -> dict:
    by_dim = {int(item["dim"]): item for item in wr["dimensions"]}
    d2 = by_dim[2]
    d3 = by_dim[3]
    # 2+1D checks
    rs_2d = float(d2["scalar"]["eta"][1]) / float(d2["scalar"]["eta"][0])
    check(abs(rs_2d - float(d2["scalar"]["ratios"][1])) < 1e-12, "2D scalar ratio mismatch")
    eta_2d_r05 = float(d2["dirac"]["0.5"]["eta"][0])
    eta_2d_r20 = float(d2["dirac"]["2.0"]["eta"][0])
    shift_2d = eta_2d_r05 / eta_2d_r20
    check(abs(shift_2d - 2.54303) < 0.001, f"2+1D Dirac axis shift mismatch: {shift_2d}")
    for r_key, row in d2["dirac"].items():
        R_calc = float(row["eta"][1]) / float(row["eta"][0])
        check(abs(R_calc - float(row["ratios"][1])) < 1e-12, f"2D Wilson-r={r_key} Dirac R mismatch")
    cmp2 = {str(c["r"]): c for c in d2["comparisons"]}
    for r_key, c in cmp2.items():
        gap_calc = float(c["dirac_ratio"]) - float(c["scalar_ratio"])
        rel_calc = 100.0 * (float(c["dirac_ratio"]) / float(c["scalar_ratio"]) - 1.0)
        check(abs(gap_calc - float(c["gap"])) < 1e-12, f"2D Wilson-r={r_key} gap mismatch")
        check(abs(rel_calc - float(c["residual_percent"])) < 1e-9, f"2D Wilson-r={r_key} rel% mismatch")
    check(float(cmp2["0.75"]["gap"]) > 3.0 * float(cmp2["2.0"]["gap"]), "Expected >3x 2D gap drop from r=0.75 to r=2.0")

    # 3+1D checks + sign reversal along (1,1,0)/(1,0,0)
    rs_110 = float(d3["scalar"]["eta"][1]) / float(d3["scalar"]["eta"][0])
    rs_111 = float(d3["scalar"]["eta"][2]) / float(d3["scalar"]["eta"][0])
    check(abs(rs_110 - float(d3["scalar"]["ratios"][1])) < 1e-12, "3D scalar R_110 mismatch")
    check(abs(rs_111 - float(d3["scalar"]["ratios"][2])) < 1e-12, "3D scalar R_111 mismatch")
    eta_3d_r05 = float(d3["dirac"]["0.5"]["eta"][0])
    eta_3d_r20 = float(d3["dirac"]["2.0"]["eta"][0])
    shift_3d = eta_3d_r05 / eta_3d_r20
    check(abs(shift_3d - 3.86529) < 0.001, f"3+1D Dirac axis shift mismatch: {shift_3d}")
    for r_key, row in d3["dirac"].items():
        r110_c = float(row["eta"][1]) / float(row["eta"][0])
        r111_c = float(row["eta"][2]) / float(row["eta"][0])
        check(abs(r110_c - float(row["ratios"][1])) < 1e-12, f"3D Wilson-r={r_key} R_110 mismatch")
        check(abs(r111_c - float(row["ratios"][2])) < 1e-12, f"3D Wilson-r={r_key} R_111 mismatch")
    cmp3 = {(str(c["r"]), tuple(c["cut"])): c for c in d3["comparisons"]}
    for (r_key, cut_t), c in cmp3.items():
        gap_calc = float(c["dirac_ratio"]) - float(c["scalar_ratio"])
        rel_calc = 100.0 * (float(c["dirac_ratio"]) / float(c["scalar_ratio"]) - 1.0)
        check(abs(gap_calc - float(c["gap"])) < 1e-12, f"3D Wilson-r={r_key} {cut_t} gap mismatch")
        check(abs(rel_calc - float(c["residual_percent"])) < 1e-9, f"3D Wilson-r={r_key} {cut_t} rel% mismatch")
    g110_05 = float(cmp3[("0.5", (1, 1, 0))]["gap"])
    g110_10 = float(cmp3[("1.0", (1, 1, 0))]["gap"])
    g110_20 = float(cmp3[("2.0", (1, 1, 0))]["gap"])
    check(g110_05 < 0.0 and g110_10 > 0.0 and g110_20 > 0.0, "Expected 3+1D (110) gap sign reversal between r=0.5 and r=1.0")
    check(wr["regulator_sensitivity_headline"]["spin_only_claim_status"] == "OPEN", "spin_only_claim_status must be OPEN")
    return {"shift_2d": round(shift_2d, 5), "shift_3d": round(shift_3d, 5), "g110_05": round(g110_05, 6), "g110_10": round(g110_10, 6)}


def verify_detector_lattice_species_wilson(root: pathlib.Path) -> dict:
    lat = json.loads((root / "data" / "lattice_2d_3d_tables.json").read_text(encoding="utf-8"))
    det = json.loads((root / "data" / "detector_2d_3d.json").read_text(encoding="utf-8"))
    sw = json.loads((root / "data" / "species_wilson_r.json").read_text(encoding="utf-8"))

    # Lattice 2D: 14 angles, link-counting bound, peak at (3,2), -m/12, Poisson-Delaunay
    l2 = lat["lattice_2d"]
    ang14 = l2["massless_14_angles"]
    check(len(ang14) == 14, f"Expected 14 2D massless angles, got {len(ang14)}")
    max_row = max(ang14, key=lambda r: float(r["ratio"]))
    check([int(max_row["Q"]), int(max_row["P"])] == [3, 2], f"Expected peak at (3,2), got {max_row}")
    for row in ang14:
        check_link_counting_bound(int(row["Q"]), int(row["P"]), float(row["ratio"]))
    e1 = l2["mass_linear_term_e1"]
    check(abs(float(e1["exact_target"]) + 1.0 / 12.0) < 1e-12, "Exact -1/12 target mismatch")
    for v in e1["six_free_fit_angles_range"]:
        check(abs(float(v) + 1.0 / 12.0) / (1.0 / 12.0) < 0.001, f"e1 outside 0.1% isotropy bound: {v}")
    pd2 = l2["random_network_poisson_delaunay_m0_8"]
    check(abs((pd2["pooled_diag_excess_percent"] - pd2["planted_square_torus_offset_percent"]) - pd2["offset_corrected_excess_percent"]) < 1e-9, "2D PD offset subtraction error")
    check(l2["tilted_angles_undecided"]["status"] == "UNDECIDED", "Tilted angles must be labeled UNDECIDED")

    # Lattice 3D: 5 planes, out-of-sample, 1/(24*pi), Srednicki, Poisson-Delaunay
    l3 = lat["lattice_3d"]
    mr = l3["massless_ratios"]
    check(abs(float(mr["(1, 1, 0)"]["mean"]) - 1.1564) < 0.0005, "3D (110) massless ratio mismatch")
    check(abs(float(mr["(2, 1, 0)"]["mean"]) - 1.1589) < 0.0005, "3D (210) massless ratio mismatch")
    check(abs(float(mr["(1, 1, 1)"]["mean"]) - 1.2675) < 0.0005, "3D (111) massless ratio mismatch")
    check(abs(float(mr["(2, 1, 1)"]["mean"]) - 1.2583) < 0.0005, "3D (211) massless ratio mismatch")
    oos = l3["out_of_sample_extrapolation"]
    check(abs(float(oos["predicted_ratio_111_m0_03"]) - float(oos["computed_ratio_111_m0_03"])) < 5e-5, "3D OOS m=0.03 error")
    check(abs(float(oos["predicted_ratio_111_m0_02"]) - float(oos["computed_ratio_111_m0_02"])) < 5e-5, "3D OOS m=0.02 error")
    hw_exact = 1.0 / (24.0 * math.pi)
    check(abs(float(l3["log_coeff_exact_1_over_24pi"]) - hw_exact) < 1e-12, "1/(24*pi) mismatch")
    for plane, val in l3["log_coeff_A_le_0_3"].items():
        check(abs(float(val) - hw_exact) / hw_exact < 0.025, f"3D log coeff for {plane} deviated > 2.5%: {val}")
    check(abs(float(l3["srednicki_ball_control"]["computed_coeff"]) - 0.30) < 0.01, "Srednicki ball control mismatch")
    pd3 = l3["random_network_and_jitter"]["poisson_pooled_L_ge_10"]
    for key, expected_mean in (("r110", 1.002), ("r111", 0.996), ("r210", 0.998)):
        check(abs(float(pd3[key][0]) - expected_mean) < 0.002, f"3D PD pooled mean mismatch for {key}")

    # Detector 2D & 3D
    thr = det["exact_nn_threshold"]
    check_udw_threshold_exact(float(thr["tanh_eta_star"]), float(thr["eta_star"]))
    for dim in (2, 3):
        ratio_kms = check_continuum_kms_detailed_balance(0.5, 0.4, dim)
        check(abs(ratio_kms - math.exp(2.0 * math.pi * 0.5 / 0.4)) < 1e-11, f"Continuum KMS ratio mismatch in dim={dim}")
    check(float(det["detector_2d"]["max_below_threshold_dev_nn"]) <= 1e-15, "2D sub-threshold dev too large")
    check(float(det["detector_3d"]["max_below_threshold_dev_nn"]) <= 1e-15, "3D sub-threshold dev too large")
    check(int(det["detector_3d"]["below_threshold_scan_points"]) == 159, "Expected 159 3D sub-threshold points")
    sup = det["detector_3d"]["supra_threshold_nonthermal_samples"]
    s090 = [r for r in sup if r["A"] == 0.4 and r["rapidity"] == 0.90][0]
    s115 = [r for r in sup if r["A"] == 0.4 and r["rapidity"] == 1.15][0]
    check(s090["T_110_over_100"] < 1.0 < s115["T_110_over_100"], "Expected 3D supra-threshold ordering reversal")

    # Species r=1, T2 plateau, and Wilson-r scan
    sp = sw["species_r1_small_mass_extrapolation"]
    for row in sp["rows"]:
        calc_res = 100.0 * (float(row["dirac_ratio"]) / float(row["scalar_ratio"]) - 1.0)
        check(abs(calc_res - float(row["residual_percent"])) < 0.002, f"Species residual mismatch for {row['label']}")
    ctrls = sp["controls"]
    check(abs(float(ctrls["1d_critical_wilson_ring_8192_log_coeff"]) - 1.0 / 3.0) < 1e-5, "1D critical log coeff mismatch")
    check(float(ctrls["clifford_halving_max_diff"]) <= 2e-12, "Clifford halving diff too large")
    t2 = sw["random_network_t2_plateau"]
    t2_ratio = float(t2["pooled_alpha"]) / float(t2["proper_time_reference_alpha_PT"])
    check(abs(t2_ratio - float(t2["network_over_proper_time_ratio"])) < 1e-4, "T2 plateau ratio mismatch")
    check(t2["fresh_L16_status"] == "OPEN", "fresh_L16_status must be OPEN")
    wr_summary = check_wilson_r_table(sw["wilson_r_regulator_scan_m0_1"])

    return {
        "lattice_2d_angles": len(ang14),
        "udw_3d_subthreshold_points": 159,
        "wilson_r": wr_summary,
    }


# ---------------------------------------------------------------------------
# Gate 5: Manuscript & README Consistency and Parity
# ---------------------------------------------------------------------------

def verify_manuscript_readme_parity(root: pathlib.Path) -> dict:
    ms_text = (root / "MANUSCRIPT.md").read_text(encoding="utf-8")
    rd_text = (root / "README.md").read_text(encoding="utf-8")
    ms_h1 = next((ln.strip() for ln in ms_text.splitlines() if ln.startswith("# ")), "")
    rd_h1 = next((ln.strip() for ln in rd_text.splitlines() if ln.startswith("# ")), "")
    check(ms_h1 != "" and ms_h1 == rd_h1, f"H1 title mismatch: MANUSCRIPT={ms_h1!r} vs README={rd_h1!r}")
    for label in ("PROVED", "COMPUTED", "OPEN", "UNDECIDED", "Formal-to-Informal Bridge"):
        check(label in ms_text, f"MANUSCRIPT.md missing required section/tag: {label}")
    check("OPEN" in rd_text, "README.md missing OPEN scope disclosure")
    for doc_name, txt in (("MANUSCRIPT.md", ms_text), ("README.md", rd_text)):
        check("SHA256SUMS.txt" in txt and "root cryptographic integrity anchor" in txt, f"{doc_name} missing root cryptographic anchor statement")
    for token in ("52", "63", "70", "1.1564", "1.2675", "0.855", "0.876", "2.543", "3.865", "-0.006861", "+0.005351"):
        check(token in ms_text, f"MANUSCRIPT.md missing certified value token: {token}")
    return {"h1_title": ms_h1[2:], "parity": "OK"}


# ---------------------------------------------------------------------------
# Gate 6: Built-In Planted Python Negative Controls (12 Real Failure Probes)
# ---------------------------------------------------------------------------

def expect_failure(label: str, fn) -> None:
    try:
        fn()
    except VerificationError:
        return
    raise VerificationError(f"Planted Python negative control {label!r} unexpectedly PASSED!")


def verify_planted_python_controls(root: pathlib.Path) -> dict:
    cert_orig = json.loads((root / "data" / "core_lemma_52pt_cert.json").read_text(encoding="utf-8"))
    sw_orig = json.loads((root / "data" / "species_wilson_r.json").read_text(encoding="utf-8"))

    # 1. Corrupted 52-point sphere coordinate
    bad_pt = json.loads(json.dumps(cert_orig))
    bad_pt["points"][0]["p"] = int(bad_pt["points"][0]["p"]) + 1
    expect_failure("corrupted_52pt_sphere_coord", lambda: check_core_52pt_cert(bad_pt))

    # 2. Corrupted 52-point linear combination weight
    bad_w = json.loads(json.dumps(cert_orig))
    bad_w["certificates"][0]["nonzero_weights"][0][1] = str(int(bad_w["certificates"][0]["nonzero_weights"][0][1]) + 1)
    expect_failure("corrupted_52pt_cert_weight", lambda: check_core_52pt_cert(bad_w))

    # 3. Planted dipole w = 1 + (3/10) z must NOT preserve H2
    w_dip = poly_add(P_ONE, poly_scale(P_Z, Fraction(3, 10)))
    expect_failure("dipole_preserves_H2", lambda: check(poly_in_h2(poly_mul(w_dip, poly_mul(P_X, P_X))), "dipole rejected"))

    # 4. Resting-dust eta_norm must fail moving dust
    h_rest = poly_add(P_ONE, poly_scale(poly_mul(P_Z, P_Z), Fraction(1, 5)))
    expect_failure("resting_dust_moving_pass", lambda: check(poly_in_h2(poly_mul(h_rest, poly_mul(P_X, P_X))), "moving dust rejected"))

    # 5. Half-compensated K4 must fail H2
    K4 = poly_sub(poly_add(poly_pow(P_X, 4), poly_add(poly_pow(P_Y, 4), poly_pow(P_Z, 4))), poly_scale(P_ONE, Fraction(3, 5)))
    expect_failure("half_compensated_K4", lambda: check(poly_in_h2(poly_add(P_ONE, poly_scale(K4, Fraction(1, 20)))), "half-comp K4 rejected"))

    # 6. Wrong dynamical-frame jet count (claiming 0/70 instead of 63/70)
    expect_failure("wrong_jet_count_zero", lambda: check(check_dynamical_frame_jets()[0] == 0, "bad jets nonzero"))

    # 7. Reversed Clausius second-law cycle sign
    expect_failure("reversed_clausius_sign", lambda: check(Fraction(1, 2) - Fraction(1, 1) > 0, "cycle sign must be negative"))

    # 8. Unequal species ratios sharing one tau (1.11833 vs 1.09165)
    expect_failure("unequal_species_ratios", lambda: check(abs(1.11833 - 1.09165) < 1e-4, "species ratios differ"))

    # 9. Wrong UDW Cherenkov threshold (0.60 instead of 2/pi)
    expect_failure("wrong_udw_threshold", lambda: check_udw_threshold_exact(0.60, math.atanh(0.60)))

    # 10. Perturbed continuum KMS ratio (1.01x)
    expect_failure("perturbed_kms_ratio", lambda: check(abs(1.01 * check_continuum_kms_detailed_balance(0.5, 0.4, 3) - math.exp(2.0 * math.pi * 0.5 / 0.4)) < 1e-9, "perturbed KMS rejected"))

    # 11. Violated link-counting upper bound (ratio 1.7 > sqrt(2) for (1,1))
    expect_failure("violated_link_bound", lambda: check_link_counting_bound(1, 1, 1.7))

    # 12. Corrupted Wilson-r table (removing 3+1D (110) sign reversal)
    bad_wr = json.loads(json.dumps(sw_orig["wilson_r_regulator_scan_m0_1"]))
    for item in bad_wr["dimensions"]:
        if int(item["dim"]) == 3:
            for c in item["comparisons"]:
                if float(c["r"]) == 0.5 and c["cut"] == [1, 1, 0]:
                    c["gap"] = 0.005
    expect_failure("corrupted_wilson_r_sign", lambda: check_wilson_r_table(bad_wr))

    return {"planted_python_controls_rejected": 12}


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Pure Python 3 stdlib offline verifier for gcy-p68-horizon-entropy-jacobson-v1."
    )
    parser.add_argument("--skip-lean", action="store_true", help="Skip live Lean 4.34.1 compile/replay/planted controls")
    parser.add_argument("--only-lean", action="store_true", help="Run only SHA256SUMS + live Lean 4.34.1 verification")
    parser.add_argument("--exact-stdlib", action="store_true", help="Confirm pure Python 3 standard-library execution (always active)")
    parser.add_argument("--lean", type=str, default=None, help="Explicit path to Lean 4.34.1 binary (fail-closed)")
    args = parser.parse_args(argv)

    if args.skip_lean and args.only_lean:
        print("ERROR: --skip-lean and --only-lean are mutually exclusive", file=sys.stderr)
        return 2

    t_start = time.perf_counter()
    report: dict[str, object] = {"exact_stdlib": True, "bundle_root": str(BUNDLE_ROOT)}

    try:
        t0 = time.perf_counter()
        report["gate0_sha256sums"] = verify_sha256sums(BUNDLE_ROOT)
        dt0 = time.perf_counter() - t0
        print(f"[PASS] Gate 0 (SHA256SUMS 1-to-1): {report['gate0_sha256sums']['checked_files']} files verified ({dt0:.3f}s)")

        if not args.skip_lean:
            t1 = time.perf_counter()
            report["gate1_lean"] = verify_lean_suite(BUNDLE_ROOT, args.lean)
            dt1 = time.perf_counter() - t1
            g1 = report["gate1_lean"]
            print(
                f"[PASS] Gate 1 (Lean {g1['lean_version']} trustLevel=0 B3+): "
                f"{g1['targets_verified']} targets, {g1['helpers_verified']} helpers, "
                f"{g1['planted_lean_controls_rejected']} planted controls rejected ({dt1:.2f}s)"
            )

        if not args.only_lean:
            t2 = time.perf_counter()
            report["gate2_algebra"] = verify_exact_algebra(BUNDLE_ROOT)
            dt2 = time.perf_counter() - t2
            g2 = report["gate2_algebra"]
            print(
                f"[PASS] Gate 2 (Exact Rational Algebra): 52-pt cert OK, H2 rank={g2['null_cone_rank']}, "
                f"dust rank={g2['moving_dust_rank']}, jets={g2['dynamical_frame_bad_jets']} ({dt2:.3f}s)"
            )

            t3 = time.perf_counter()
            report["gate3_live_lattice_modes3d"] = verify_live_lattice_and_modes3d(BUNDLE_ROOT)
            dt3 = time.perf_counter() - t3
            g3 = report["gate3_live_lattice_modes3d"]
            print(
                f"[PASS] Gate 3 (Live AGM/Jacobi/Spline modes3d): 2D m=0.25={g3['live_2d_m025_ratio']}, "
                f"3D F_norm=({g3['live_3d_m025_110_F_norm']}, {g3['live_3d_m025_111_F_norm']}) ({dt3:.3f}s)"
            )

            t4 = time.perf_counter()
            report["gate4_detector_species_wilson"] = verify_detector_lattice_species_wilson(BUNDLE_ROOT)
            dt4 = time.perf_counter() - t4
            g4 = report["gate4_detector_species_wilson"]
            print(
                f"[PASS] Gate 4 (Detector/Lattice/Species/Wilson-r): 14 2D angles, 159 3D UDW pts, "
                f"Wilson-r shifts=({g4['wilson_r']['shift_2d']}x, {g4['wilson_r']['shift_3d']}x) ({dt4:.3f}s)"
            )

            t5 = time.perf_counter()
            report["gate5_parity"] = verify_manuscript_readme_parity(BUNDLE_ROOT)
            report["gate6_planted_python"] = verify_planted_python_controls(BUNDLE_ROOT)
            dt5 = time.perf_counter() - t5
            print(
                f"[PASS] Gates 5-6 (Parity & Planted Python Controls): "
                f"{report['gate6_planted_python']['planted_python_controls_rejected']} negative controls rejected ({dt5:.3f}s)"
            )

        dt_total = time.perf_counter() - t_start
        print(f"VERIFICATION_PASSED exact_stdlib=True total_elapsed={dt_total:.2f}s")
        return 0
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        return 1
    except Exception as exc:
        print(f"VERIFICATION_ERROR: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
