#!/usr/bin/env python3
"""Standalone zero-assert, zero-write GCY-2 offline verifier for gcy-p20-quantum-erasure-recovery-v1.

Pure Python 3 standard library only (zero third-party imports); safe under `python -O -I`.
Verifies:
  - Stage 0: Zero AST assert self-check, exact 17-file & 3-directory disk manifest, SHA256SUMS.txt 1-to-1 integrity.
  - Stage 1A: Exact 16x16 integer matrix verification of W^T W = 2I, 4 erasure channels Kraus completeness,
              all 16 Knill-Laflamme compressions, explicit 4-CNOT permutation decoders & two-sided unitarity,
              and exact logical basis recovery across all 4 erasure locations.
  - Stage 1B: Dual-implementation exact verification of all 6 two-erasure channels (Method 1: direct partial-trace
              Pauli channel action on {I, X, Y, Z} yielding span(I, X) vs span(I, Z); Method 2: independent
              Knill-Laflamme non-scalar pairUnit witnesses + wrong-codeword mutation leakage).
  - Stage 1C: Exact rational (fractions.Fraction) correlated-loss acceptance and marginal survival across
              all 7 grid points at eta = 8986318767 / 10^10 with exact decimal rounding.
  - Stage 2: Exact parity across computed tables, MANUSCRIPT.md, README.md, CITATION.cff, Section 2.1 Bridge
             axiom table, root cryptographic anchor, OPEN walls, required citations, and zero-hit hygiene scan.
  - Stage 3: 6/6 isolated `python -O -I` planted Python negative controls rejected (exit=1 with expected error).
  - Stage 4: Live standalone zero-Mathlib Lean 4.34.1 compile (-DwarningAsError=true, 0 warnings),
             fail-closed --lean / LEAN_BIN resolution with PATH prepend and LEAN_SYSROOT detection (B4+),
             CheckReplay.lean --emit-canonical at trustLevel=0 (167 constants, 25/25 pinned canonical Expr
             target types + 78/78 pinned transitive local helper definitions independently re-hashed in Python,
             0 Classical.choice, live Section 2.1 Bridge axiom cross-check), and 3/3 planted Lean controls
             refuted by kernel `decide` with explicit stderr verification.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

BUNDLE = Path(__file__).resolve().parent.parent
LEAN_DIR = BUNDLE / "lean"
EXPECTED_LEAN_VERSION = "4.34.1"

EXPECTED_DIRS = frozenset({
    "lean",
    "lean/mathlib",
    "scripts",
})

EXPECTED_FILES = frozenset({
    "CITATION.cff",
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "lean/CheckReplay.lean",
    "lean/QuantumErasureData.lean",
    "lean/QuantumErasureFieldRecovery.lean",
    "lean/QuantumErasureKL.lean",
    "lean/QuantumErasureRecovery.lean",
    "lean/TwoErasureControl_planted_fail.lean",
    "lean/WithinBlockErasureControl_planted_fail.lean",
    "lean/WrongCodewordControl_planted_fail.lean",
    "lean/mathlib/QuantumErasure.lean",
    "lean/mathlib/QuantumErasureComplex.lean",
    "lean/mathlib/QuantumErasureStates.lean",
    "scripts/verify_bundle.py",
})

COMPILE_ORDER = [
    "QuantumErasureData",
    "QuantumErasureKL",
    "QuantumErasureRecovery",
    "QuantumErasureFieldRecovery",
]

LEAN_TARGETS = [
    "QuantumErasure.scaled_isometry_entries",
    "QuantumErasure.scaled_isometry",
    "QuantumErasure.erasure_complete_entries",
    "QuantumErasure.all_knill_laflamme_entries",
    "QuantumErasure.all_knill_laflamme",
    "QuantumErasure.two_erasure_obstruction",
    "QuantumErasure.two_erasure_obstruction_01",
    "QuantumErasure.two_erasure_obstruction_03",
    "QuantumErasure.two_erasure_obstruction_12",
    "QuantumErasure.two_erasure_obstruction_13",
    "QuantumErasure.two_erasure_obstruction_23",
    "QuantumErasure.all_six_two_erasure_obstructions",
    "QuantumErasure.wrong_codeword_obstruction",
    "QuantumErasure.inverse_injective",
    "QuantumErasure.inverse_surjective",
    "QuantumErasure.unitary_early_entries",
    "QuantumErasure.unitary_late_entries",
    "QuantumErasure.recovery_unitary_entries",
    "QuantumErasure.recovery_basis_entries",
    "QuantumErasure.recovery_basis",
    "QuantumErasure.recovery_all_matrices_field",
    "QuantumErasure.recovery_arbitrary_reference_field",
    "QuantumErasure.exists_exact_recovery_field",
    "QuantumErasure.recovery_complex_pair",
    "QuantumErasure.recovery_complex_pair_reference",
]

PINNED_LEAN_TARGET_AXIOMS: dict[str, str] = {
    "QuantumErasure.scaled_isometry_entries": "",
    "QuantumErasure.scaled_isometry": "Quot.sound",
    "QuantumErasure.erasure_complete_entries": "Quot.sound, propext",
    "QuantumErasure.all_knill_laflamme_entries": "",
    "QuantumErasure.all_knill_laflamme": "Quot.sound",
    "QuantumErasure.two_erasure_obstruction": "propext",
    "QuantumErasure.two_erasure_obstruction_01": "propext",
    "QuantumErasure.two_erasure_obstruction_03": "propext",
    "QuantumErasure.two_erasure_obstruction_12": "propext",
    "QuantumErasure.two_erasure_obstruction_13": "propext",
    "QuantumErasure.two_erasure_obstruction_23": "propext",
    "QuantumErasure.all_six_two_erasure_obstructions": "Quot.sound, propext",
    "QuantumErasure.wrong_codeword_obstruction": "propext",
    "QuantumErasure.inverse_injective": "propext",
    "QuantumErasure.inverse_surjective": "Quot.sound, propext",
    "QuantumErasure.unitary_early_entries": "propext",
    "QuantumErasure.unitary_late_entries": "propext",
    "QuantumErasure.recovery_unitary_entries": "propext",
    "QuantumErasure.recovery_basis_entries": "Quot.sound, propext",
    "QuantumErasure.recovery_basis": "Quot.sound, propext",
    "QuantumErasure.recovery_all_matrices_field": "Quot.sound, propext",
    "QuantumErasure.recovery_arbitrary_reference_field": "Quot.sound, propext",
    "QuantumErasure.exists_exact_recovery_field": "Quot.sound, propext",
    "QuantumErasure.recovery_complex_pair": "Quot.sound, propext",
    "QuantumErasure.recovery_complex_pair_reference": "Quot.sound, propext",
}

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    "QuantumErasure.scaled_isometry_entries": "22e31ee7135fc1c46e663e57693c46368a8bdcbb929945d8d3004a51ef1f7602",
    "QuantumErasure.scaled_isometry": "93bee29ff20a176eb3a7ef68c840d319703960985176c4a8e7b14bc76ec24d03",
    "QuantumErasure.erasure_complete_entries": "f5cba1a694f2a68fd876667cb872c55714d6fa5ec1b07213875f1493904f0f87",
    "QuantumErasure.all_knill_laflamme_entries": "bb7a9a6c72635a2f891c23b4ce52aafefb965cee886327b1a1d323a73fc80ffd",
    "QuantumErasure.all_knill_laflamme": "bb26329b33fc629eebcba8cf524008a21c18dab10cddc99c32f556edfbe89ee6",
    "QuantumErasure.two_erasure_obstruction": "b0c103b838b34e974d7452efbca5fea9357e1094225c3850bb2a9db2546d19ad",
    "QuantumErasure.two_erasure_obstruction_01": "db6b383e41b6a5e37b658b882e2b6bc213cae59fe76f665c7251e7d178424b1f",
    "QuantumErasure.two_erasure_obstruction_03": "0e76c0e3c25d38f380eaa4e3a4c8ef3c27c3fcbfc99c5da8935b627ec5a67027",
    "QuantumErasure.two_erasure_obstruction_12": "b1c6f144dfefb3670e986d0e67aca05429f9c3b94122399133bea9b67f9fd313",
    "QuantumErasure.two_erasure_obstruction_13": "ba1c018e8c612adf9dd2da7a041bb243714bc5dad48e71162e611ccdade19c0a",
    "QuantumErasure.two_erasure_obstruction_23": "9859c97ff0c88075a987541247dfb994e81783b375bfb40650041d1a44018689",
    "QuantumErasure.all_six_two_erasure_obstructions": "a7fcccc263c0a83ffeca4da3a0dba749b8d998a580469a6c0cbf398da87b98f8",
    "QuantumErasure.wrong_codeword_obstruction": "5551f96ef4c5617b14713f5797334923813c2f38148f088f041e50d430ca6410",
    "QuantumErasure.inverse_injective": "6ad04fc30152c48f6bbcece7df08a021d2829706a3d831b8d7e506f44a56bcef",
    "QuantumErasure.inverse_surjective": "862129a0c9b3195d2778e309c2de94bf77c839cc601d2c6f192cb0916d464f9c",
    "QuantumErasure.unitary_early_entries": "ad3dee6ef2437ce306d987bc2c68cda889133c0e33f892c8c8205e7a5f0fcb8a",
    "QuantumErasure.unitary_late_entries": "3d2d6d5452f2cd7e7df3a83500ad2a3ecc41499a70a0e0f87f7c9d52dc783968",
    "QuantumErasure.recovery_unitary_entries": "b58a7adc4cc09326ec293456da47a96c2e65e2fb9afbd1c48bc6484cf1299506",
    "QuantumErasure.recovery_basis_entries": "2c16f90b8f8cf8d2d034e35605aef58fe017d2583b039388d02ba82a7f9acb08",
    "QuantumErasure.recovery_basis": "4585358bef69796f1b1bacc764c52a89e8e6a260739e55c62ddea5fdfdc5e299",
    "QuantumErasure.recovery_all_matrices_field": "96168f920df34374080d5fada8c824695dd6a27d08d183f6bda9ea30814367e0",
    "QuantumErasure.recovery_arbitrary_reference_field": "6ac8c0ac64d35195f0b3afc44efa49452475e7ba95a3c5a7fc713c05fe40e0a1",
    "QuantumErasure.exists_exact_recovery_field": "8c7aad22a19a7e6fb0f32d4377bc3d85acecb9a0cf4ec4e07a0afcf7acc32389",
    "QuantumErasure.recovery_complex_pair": "a2444775af1dc405155f60fb1ea090c026b01d12a6f588428d96258e48fc86d0",
    "QuantumErasure.recovery_complex_pair_reference": "f0a2a78f20bba2ddbf67696fe30c8abe5f4179081d976027e9529b61d83152f2",
}

PINNED_LEAN_HELPER_DEF_SHA256: dict[str, str] = {
    "QuantumErasure.ComplexPair": "84226e871c35c6ee1b9f19c13ebead3e69c9632c194124d3368b293c11f760a5",
    "QuantumErasure.ComplexPair.casesOn": "a59557773b9250809023fad60987fbbd183166d3d92b2a2c48100758b259d4ae",
    "QuantumErasure.ComplexPair.im": "d68d6828eccab78276c6c09aa040f27f168127e3041813c30113bf79cddedcfc",
    "QuantumErasure.ComplexPair.mk": "8dc52bf65192a8440fd897fdf158a254a9fb66c2f4158a6fd526c7c390671a13",
    "QuantumErasure.ComplexPair.re": "4b7c59cb2cabca06f24cd79f06d0f038a79e2ec6bd4fec0474441069f831b6eb",
    "QuantumErasure.ComplexPair.rec": "d9255e3861515a01e9d3c370a70acc89c688a1be2557d2844b10e48c934b258e",
    "QuantumErasure.FieldWithHalf": "e47d1246e5568d163f6897ca545b9fb21c48292d007ef4bb2c5e2b0afe12653c",
    "QuantumErasure.FieldWithHalf.add": "edf90a8e3ef451f40af6bdb1fd0c0ad07d80752c39129220907d0bdc656442b1",
    "QuantumErasure.FieldWithHalf.add_assoc": "0563768f70cc76642ed16ba91c5ebca14632f542448fe6abc37fc5c0db667c73",
    "QuantumErasure.FieldWithHalf.add_zero": "8245dbae709563ce9ff1160cae4d33c3a4f67b9a76cfe240c00ae6b041776ca5",
    "QuantumErasure.FieldWithHalf.half": "fcc4a74115fc067fe95af817ed05ffdc8bc88e8901cfa8fd81d20edb4359d4a9",
    "QuantumErasure.FieldWithHalf.half_add_half": "f1d479fcda34dce9cc9340e081d7f26c59a3c075070eef571130f0b12ac9fd2a",
    "QuantumErasure.FieldWithHalf.mk": "be1412a9f217e27a3e2f6062eb9116c19a0705d8b8bddb6bad478850c57f6239",
    "QuantumErasure.FieldWithHalf.mul": "10700800c1510521d7a198f90175c0dd9bc389a56d60f1fc777c6fb404a64f9d",
    "QuantumErasure.FieldWithHalf.mul_one": "2a1d9665d7e9ff7cd4ec0370b16c1749899bc8735a2ed278d660724fd7cae912",
    "QuantumErasure.FieldWithHalf.mul_zero": "617e4bddeca3f118ff7cdc1fcb2d697313f5ecc9f47c857ace9ff70dcb466797",
    "QuantumErasure.FieldWithHalf.one": "af6117093166adf5349c022e0d6cd5d3515d2ec59cc693c34814a46acdce3edc",
    "QuantumErasure.FieldWithHalf.one_mul": "29a3a9100884206d40011deb3225341426a36d989934d1e5553792f1290ff4f7",
    "QuantumErasure.FieldWithHalf.zero": "f8d50ca6b3ee9470a5fd3fc7df0b1f524cc95211f1a34ec4f349b8871136ad6f",
    "QuantumErasure.FieldWithHalf.zero_add": "b03042be924010a1e72ffbbbb44e46f7232d91aaf8555e8371b2ac61508c7e2d",
    "QuantumErasure.FieldWithHalf.zero_mul": "068c66ef929cb921271de407c0211e52471494cb4fa5820a9672352750a93e5c",
    "QuantumErasure.Logical": "79797e0c8f15d661145ac724773ab1e3eb5194e059ff2cd760fb90c65380922a",
    "QuantumErasure.Mat": "53375d8baaac0ca497280193ce11350e9e9c5024b6ea4a8c1f47e0b2a918ba8a",
    "QuantumErasure.Physical": "1128fc7d3aba6a5b2d3349be850e3f0a941f73db29ce1e8938d0f02179b070a0",
    "QuantumErasure.Survivor": "e34529129d3071ddcf668875ffe1df035c1be1b66c0d0fc0db294db85784fdb4",
    "QuantumErasure.W": "decefc0cd8f326e00dd71bcb14b7b52df53075be747d213499deabcd331903ec",
    "QuantumErasure.attachZero": "7e9036d274ea48ac9ff6475a6c3afe4e3e8f1fd1b5f7de25efd33aba25b32b7d",
    "QuantumErasure.bit": "54beabe94a2343d241e865fb487edc62e729f162e1bfb42143aad46d9247d006",
    "QuantumErasure.complexPairField": "b5bbb7d25b1e22b0d9034855b296bd3302e04bc609e4692f42b02f3704accf26",
    "QuantumErasure.complexPairField._proof_1": "b8e904fee5d24c4721c2820d72992981187e2a49e5db50709d2d606300b63554",
    "QuantumErasure.complexPairField._proof_2": "741cb386e0cda85b2ae84a248c1ab355bf0c12f8feaed290f9151e821acd1af7",
    "QuantumErasure.complexPairField._proof_3": "1ee77ecd4ffcbeac6b4efff89c25f8d0f4abe7187fd9fab2e7ce89e0bc26b246",
    "QuantumErasure.complexPairField._proof_4": "bc2772c1c214b8bd4d266891318737874abbe49d0cfb9b26d25d3db9406ef10a",
    "QuantumErasure.complexPairField._proof_5": "49fe1f6ef81fe6e8d2b57996ce9651a26a66320b371c7188a22b61e41c0a6696",
    "QuantumErasure.complexPairField._proof_6": "216a955b1270d75afc01229b722432f6ceadbf6205abc299342ed56f31cea074",
    "QuantumErasure.complexPairField._proof_7": "6cab4dd0aa0a463592e7d63f65e4331e3d868f652cf9773acaa213aeb6b5c8ae",
    "QuantumErasure.complexPairField._proof_8": "397188cd509fb4bc43bec5e81f622945990c6b6f24756f0316398f15719e028c",
    "QuantumErasure.embedW": "ec3a4b1140f32c86c88b81e751ded5f82c16946118cdcabcb5375daa0239ec9c",
    "QuantumErasure.encodedScaled": "be1abf239ab9fcf267895acccf2b440dc3c67be1c503a2dd3323ccb35ab26612",
    "QuantumErasure.erase": "b63d1e847ac06bf5795caf5dfa27ecfb83aad1b754af6fd575bacb2711ed6762",
    "QuantumErasure.erasureKraus": "9a724001fef1858b26d7cdc7696240f3991818686c928c9ef4a7cd33fd607e6e",
    "QuantumErasure.eye": "5445d310b50196602cfe42d6797136152c9f84bd8ab5ef827f40764b68d38a4a",
    "QuantumErasure.inserted": "8e35e66397c82d179c0b78e74ff0682752cc7bb728453ec1a777bdca396e6e0c",
    "QuantumErasure.inserted._proof_1": "944a9adceb3433e428721a028812add338a0b26a465707b138c145ae9eaaba9e",
    "QuantumErasure.inserted._proof_2": "a7b51bdb85b4549d7dcaee44a41354d3a3e186b76019ddcdf46ae250b4d48b2d",
    "QuantumErasure.inserted._proof_3": "955293afa363159c3bde9cd0977c982efd9a6de4a9268903e20428fbaba095c7",
    "QuantumErasure.inserted._proof_4": "344896f993ae4f0d589280a38bf6eff7a318e7f4bb4e43c6b58cdf1f7fce9857",
    "QuantumErasure.inserted._proof_5": "b6a1b318cd0393b03179cce1848c5b3598118115446895f76afac53aea204ffd",
    "QuantumErasure.inserted._proof_6": "f3bce829c831809221c26a0bd18a6871b1108d9adea3db88418c64c7f08b248c",
    "QuantumErasure.inserted._proof_7": "1bbda0fa507e43d99339099a6bdfece80e00c9adb0a2d89f9a45b40d180c69c5",
    "QuantumErasure.inserted._proof_8": "f6cbceecda24e1ff0f4ed584f67b4d7ca7d26fc278c8a6631fecf137183aa1b2",
    "QuantumErasure.inverseIndex": "a8bedc751e9ff6d7c78b6450db0d262f4af4a1f3928ab0e118985e132c508405",
    "QuantumErasure.inverseIndex._proof_1": "eb68b7caad8af0fd2d0dda6c8119864093cd4079d67d3010ef862415f3cdd127",
    "QuantumErasure.inverseIndex._proof_2": "6f9d4f2c53b86b2962ba7495e78c61f0a14dd5119a3d77c2d112826d88099d48",
    "QuantumErasure.localUnit": "cedcfd01f82a4f3d917cf6c6f2604eeb12aa93f0e64546cee39520f2a6164ae3",
    "QuantumErasure.logicalUnit": "021b87a1d37a09311cce676b6042da39a3328d5827afcff4f497624a6c6f7491",
    "QuantumErasure.lowIndex": "debe10b9f07c131dd25116ba98ce0cf41d9f27118a8f071f7ac9e65a1e7b6026",
    "QuantumErasure.lowIndex._proof_1": "eb64f114fe284bd4ec64720f115ad682c4165dbfc8b437cb94ff2b2a866ac2f0",
    "QuantumErasure.lowIndex._proof_2": "24db8fd0c84a113a3b371aa8cd0a54e129ad65c51b5bbe44a3afa8cc8a258910",
    "QuantumErasure.mul": "a78511d0f012c09a7d3675c36627dd4bc3be797790ecff5d17e3458f98fd43f2",
    "QuantumErasure.outputIndex": "fe34ff31c4e2f8feae29745e33ef04017c3fa05de7970c0e913d9bad4f65cef7",
    "QuantumErasure.outputIndex._proof_1": "8d78e71814603ff350f6ad9a6bb3e794f813c2b512c8a45630c69b81af063bf3",
    "QuantumErasure.outputIndex._proof_2": "5e7728f77889941571d9925ae2e959d16da86260a104564654f782a9a75a8738",
    "QuantumErasure.pairProjector02": "cb279c79e9880cf4d67078425a1c735533babfdbc497ae82264775ee0657c21c",
    "QuantumErasure.pairProjector02._proof_1": "e129e04ac7c08533ae0654a2053b3e448730c1b8ddc7f028a0c1dd7641ad5948",
    "QuantumErasure.pairUnit": "47b9ebe06149202c0c02b645bf66292d458203a14c70dd39eb9ad21f7353ff15",
    "QuantumErasure.recover": "e1280706c0f1951c67967fc2c28c1a0307524167303311445e4ed122c0c3c7e2",
    "QuantumErasure.recoveryUnitary": "995a92359fa879ff348bf459ae51f1c32ee71d9e112cc4b5143894f75e4fd594",
    "QuantumErasure.recoveryWithReferenceF": "7eff31d763bab8a60555a207cb5063c75701c411fb6ffc5223a12acbcac73f25",
    "QuantumErasure.stateAttachZeroF": "aba6cbeb51b920f261038316411dae25aff1ff0d047e0e6805b15dade6540b9b",
    "QuantumErasure.stateEncodeF": "e4b9ccbe8340997da3e57a946ef526e5b65637121e5d2e8921a6065056f1c1e0",
    "QuantumErasure.stateEraseF": "fee9e2beadbc2d87d86a38e192ca52ca7e78f53e549761b92a92ddbbc1f200f2",
    "QuantumErasure.stateRecoverF": "baa006a0600521467057f673f911c6e9aafd757e052496c5f952c1b9f9870935",
    "QuantumErasure.stateSumF": "49656586bbec6349391bf6c158871b63e1b2d09c72ad18f47f91568257710951",
    "QuantumErasure.sumFin": "9e415e03a2857c423be8d2cbb573c25cf8bb31750cdbe9d0292a18634a034dd4",
    "QuantumErasure.transpose": "f01555f9e784fc2512d790759dfd4a50975b86344e25327071b5a64fc65eb90a",
    "QuantumErasure.unitaryConjugation": "b370858deec83ca5d969803094636c884c80b75f7f2ead001b0875e43c28a8de",
    "QuantumErasure.wrongW": "660a7f99921c99b09278926f8251f82a52cbfb13ed14a7f3fd7f50aef3d96f57",
}

PLANTED_LEAN_CONTROLS = [
    ("TwoErasureControl_planted_fail.lean", "pairProjector02"),
    ("WithinBlockErasureControl_planted_fail.lean", "pairUnit 0 1 0 0 1 1"),
    ("WrongCodewordControl_planted_fail.lean", "wrongW"),
]

PLANT_EXPECTED_SUBSTR = {
    1: "CNOT permutation mismatch",
    2: "Knill-Laflamme compression mismatch",
    3: "Two-erasure surviving algebra mismatch",
    4: "Correlated-loss exact rational mismatch",
    5: "Marginal survival exact rational mismatch",
    6: "Manuscript parity mismatch",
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


def format_exact_decimal(frac: Fraction, places: int = 14) -> str:
    """Round an exact non-negative Fraction to `places` decimal digits (round half to even) with zero float error."""
    require(frac >= 0, f"Expected non-negative Fraction, got {frac}")
    scale = 10 ** places
    num = frac.numerator * scale
    den = frac.denominator
    q, r = divmod(num, den)
    twice_r = 2 * r
    if twice_r > den or (twice_r == den and (q % 2 == 1)):
        q += 1
    whole, frac_part = divmod(q, scale)
    return f"{whole}.{frac_part:0{places}d}"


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
            rel_d = (dp / d).relative_to(BUNDLE).as_posix()
            actual_dirs.add(rel_d)
        for fn in filenames:
            rel_f = (dp / fn).relative_to(BUNDLE).as_posix()
            actual_files.add(rel_f)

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
# STAGE 1A: EXACT MATRIX, KNILL-LAFLAMME & 4-CNOT RECOVERY VERIFICATION
# =============================================================================
def _bit(j: int, r: int) -> int:
    return (r >> (3 - j)) & 1


def _inserted(j: int, b: int, r: int) -> int:
    if j == 0:
        return 8 * b + r
    if j == 1:
        return 8 * (r // 4) + 4 * b + (r % 4)
    if j == 2:
        return 4 * (r // 2) + 2 * b + (r % 2)
    return 2 * r + b


def _mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    m, n, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(p)] for i in range(m)]


def _mat_T(A: list[list[int]]) -> list[list[int]]:
    return [[A[r][c] for r in range(len(A))] for c in range(len(A[0]))]


def _code_W(wrong: bool = False) -> list[list[int]]:
    c1 = {5, 12} if wrong else {3, 12}
    return [[1 if r in {0, 15} else 0, 1 if r in c1 else 0] for r in range(16)]


def _apply_cnot(state: int, ctrl: int, tgt: int) -> int:
    cbit = (state >> (3 - ctrl)) & 1
    return state ^ (cbit << (3 - tgt))


def run_stage_1a_kl_and_circuits(plant: int = 0) -> dict:
    W = _code_W(wrong=False)
    WT = _mat_T(W)

    # 1. W^T W = 2 I
    wt_w = _mat_mul(WT, W)
    require(wt_w == [[2, 0], [0, 2]], f"Scaled isometry mismatch: {wt_w}")

    # 2. Kraus completeness across all 4 erasure locations
    eye16 = [[1 if r == c else 0 for c in range(16)] for r in range(16)]
    for j in range(4):
        acc = [[0] * 16 for _ in range(16)]
        for b in range(2):
            E = [[1 if c == _inserted(j, b, r) else 0 for c in range(16)] for r in range(8)]
            prod = _mat_mul(_mat_T(E), E)
            for r in range(16):
                for c in range(16):
                    acc[r][c] += prod[r][c]
        require(acc == eye16, f"Kraus completeness failed at j={j}")

    # 3. All 16 Knill-Laflamme compression identities
    kl_count = 0
    for j in range(4):
        for a in range(2):
            for b in range(2):
                loc = [
                    [
                        1 if (_bit(j, r) == a and _bit(j, s) == b and all(_bit(k, r) == _bit(k, s) for k in range(4) if k != j)) else 0
                        for s in range(16)
                    ]
                    for r in range(16)
                ]
                comp = _mat_mul(_mat_mul(WT, loc), W)
                if plant == 2 and j == 0 and a == 0 and b == 0:
                    comp[0][0] += 1
                expected = [[1, 0], [0, 1]] if a == b else [[0, 0], [0, 0]]
                require(comp == expected, f"Knill-Laflamme compression mismatch at j={j}, a={a}, b={b}: {comp}")
                kl_count += 1

    # 4. Explicit 4-CNOT permutation decoders, two-sided unitarity & basis recovery
    expected_inv_early = [0, 6, 2, 4, 7, 1, 5, 3, 14, 8, 12, 10, 9, 15, 11, 13]
    expected_inv_late = [0, 12, 14, 2, 4, 8, 10, 6, 13, 1, 3, 15, 9, 5, 7, 11]
    circuits = [
        (0, "2->3, 1->2, 2->4, 4->2", [(1, 2), (0, 1), (1, 3), (3, 1)], expected_inv_early),
        (1, "2->3, 0->2, 2->4, 4->2", [(1, 2), (0, 1), (1, 3), (3, 1)], expected_inv_early),
        (2, "0->1, 3->0, 0->4, 4->0", [(0, 1), (2, 0), (0, 3), (3, 0)], expected_inv_late),
        (3, "0->1, 2->0, 0->4, 4->0", [(0, 1), (2, 0), (0, 3), (3, 0)], expected_inv_late),
    ]

    for j, label, gates, exp_inv in circuits:
        eff_gates = list(gates)
        if plant == 1 and j == 0:
            eff_gates = [(1, 2), (0, 1), (1, 3), (2, 1)]
        fwd = {}
        for x in range(16):
            y = x
            for c, t in eff_gates:
                y = _apply_cnot(y, c, t)
            fwd[x] = y
        inv = [-1] * 16
        for x, y in fwd.items():
            inv[y] = x
        require(inv == exp_inv, f"CNOT permutation mismatch at j={j} ({label}): {inv} != {exp_inv}")

        U = [[1 if s == inv[r] else 0 for s in range(16)] for r in range(16)]
        require(_mat_mul(_mat_T(U), U) == eye16 and _mat_mul(U, _mat_T(U)) == eye16, f"Unitarity failed at j={j}")

        # Verify basis recovery recover_j(erase_j(W E_ab W^T)) == 2 E_ab
        for a in range(2):
            for b in range(2):
                Eab = [[1 if (r == a and c == b) else 0 for c in range(2)] for r in range(2)]
                enc = _mat_mul(_mat_mul(W, Eab), WT)
                erased = [[sum(enc[_inserted(j, k, r)][_inserted(j, k, s)] for k in range(2)) for s in range(8)] for r in range(8)]
                att = [[erased[r // 2][s // 2] if (r % 2 == 0 and s % 2 == 0) else 0 for s in range(16)] for r in range(16)]
                conj = [[att[inv[r]][inv[s]] for s in range(16)] for r in range(16)]
                rec = [[sum(conj[2 * s + r0][2 * s + c0] for s in range(8)) for c0 in range(2)] for r0 in range(2)]
                want = [[2 * Eab[r0][c0] for c0 in range(2)] for r0 in range(2)]
                require(rec == want, f"Basis recovery mismatch at j={j}, a={a}, b={b}: {rec}")

    return {"kl_identities": kl_count, "circuits_verified": len(circuits)}


# =============================================================================
# STAGE 1B: DUAL-IMPLEMENTATION 6-PAIR TWO-ERASURE & WRONG-CODEWORD CHECK
# =============================================================================
def run_stage_1b_dual_two_erasure(plant: int = 0) -> dict:
    W = _code_W(wrong=False)
    WT = _mat_T(W)
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

    # Logical Pauli matrices (exact Gaussian integers stored as (re, im) pairs)
    paulis: dict[str, list[list[tuple[int, int]]]] = {
        "I": [[(1, 0), (0, 0)], [(0, 0), (1, 0)]],
        "X": [[(0, 0), (1, 0)], [(1, 0), (0, 0)]],
        "Y": [[(0, 0), (0, -1)], [(0, 1), (0, 0)]],
        "Z": [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]],
    }

    classification: dict[tuple[int, int], str] = {}
    for j, k in pairs:
        surv = [m for m in range(4) if m != j and m != k]
        # Method 1: Direct partial-trace channel action on each logical Pauli P -> Tr_{j,k}(W P W^T)
        # Entry (u, v) in 4x4 surviving basis is sum over erased bits (bj, bk) of (W P W^T)_{r, s}
        nonzero_paulis: list[str] = []
        for pname, P in paulis.items():
            # Encoded 16x16 matrix W P W^T over Z[i]
            enc_re = [[0] * 16 for _ in range(16)]
            enc_im = [[0] * 16 for _ in range(16)]
            for r in range(16):
                for s in range(16):
                    sr = si = 0
                    for a in range(2):
                        if W[r][a] == 0:
                            continue
                        for b in range(2):
                            if W[s][b] == 0:
                                continue
                            sr += P[a][b][0]
                            si += P[a][b][1]
                    enc_re[r][s] = sr
                    enc_im[r][s] = si

            # Partial trace over (j, k) -> 4x4 matrix on survivors (surv[0], surv[1])
            tr_nz = False
            for u in range(4):
                u0, u1 = (u >> 1) & 1, u & 1
                for v in range(4):
                    v0, v1 = (v >> 1) & 1, v & 1
                    acc_re = acc_im = 0
                    for bj in range(2):
                        for bk in range(2):
                            bits_r = [0, 0, 0, 0]
                            bits_s = [0, 0, 0, 0]
                            bits_r[j] = bits_s[j] = bj
                            bits_r[k] = bits_s[k] = bk
                            bits_r[surv[0]], bits_r[surv[1]] = u0, u1
                            bits_s[surv[0]], bits_s[surv[1]] = v0, v1
                            idx_r = (bits_r[0] << 3) | (bits_r[1] << 2) | (bits_r[2] << 1) | bits_r[3]
                            idx_s = (bits_s[0] << 3) | (bits_s[1] << 2) | (bits_s[2] << 1) | bits_s[3]
                            acc_re += enc_re[idx_r][idx_s]
                            acc_im += enc_im[idx_r][idx_s]
                    if acc_re != 0 or acc_im != 0:
                        tr_nz = True
            if tr_nz:
                nonzero_paulis.append(pname)

        if plant == 3 and (j, k) == (0, 1):
            nonzero_paulis = ["I", "Z"]

        expected_span = ["I", "X"] if (j, k) in ((0, 1), (2, 3)) else ["I", "Z"]
        require(
            nonzero_paulis == expected_span,
            f"Two-erasure surviving algebra mismatch on {{{j}, {k}}}: got {nonzero_paulis}, expected {expected_span}",
        )
        classification[(j, k)] = f"span({', '.join(nonzero_paulis)})"

        # Method 2: Independent Knill-Laflamme non-scalar pairUnit witness W^T (pairUnit j k a1 a2 b1 b2) W
        a1, a2, b1, b2 = (0, 0, 1, 1) if (j, k) in ((0, 1), (2, 3)) else (0, 0, 0, 0)
        pu = [
            [
                1 if (
                    _bit(j, r) == a1 and _bit(k, r) == a2
                    and _bit(j, s) == b1 and _bit(k, s) == b2
                    and all(_bit(m, r) == _bit(m, s) for m in range(4) if m != j and m != k)
                ) else 0
                for s in range(16)
            ]
            for r in range(16)
        ]
        M = _mat_mul(_mat_mul(WT, pu), W)
        is_non_scalar = (M[0][0] != M[1][1]) or (M[0][1] != 0) or (M[1][0] != 0)
        require(is_non_scalar, f"Expected non-scalar pairUnit witness on {{{j}, {k}}}, got {M}")
        if (j, k) in ((0, 1), (2, 3)):
            require(M == [[0, 1], [1, 0]], f"Expected Pauli X compression on {{{j}, {k}}}, got {M}")
        else:
            require(M == [[1, 0], [0, 0]], f"Expected diagonal non-scalar [[1,0],[0,0]] on {{{j}, {k}}}, got {M}")

    # Wrong-codeword |0011> -> |0101> obstruction under single erasure j=1
    wrongW = _code_W(wrong=True)
    loc100 = [
        [
            1 if (_bit(1, r) == 0 and _bit(1, s) == 0 and all(_bit(k, r) == _bit(k, s) for k in range(4) if k != 1)) else 0
            for s in range(16)
        ]
        for r in range(16)
    ]
    MW = _mat_mul(_mat_mul(_mat_T(wrongW), loc100), wrongW)
    require(MW[0][0] != MW[1][1], f"Wrong-codeword obstruction failed: {MW}")

    return {"classification": classification, "wrong_codeword_diag": (MW[0][0], MW[1][1])}


# =============================================================================
# STAGE 1C: EXACT RATIONAL 7-POINT CORRELATED-LOSS ACCEPTANCE GRID
# =============================================================================
def run_stage_1c_correlated_loss(plant: int = 0) -> list[tuple[str, str, str]]:
    eta = Fraction(8986318767, 10**10)
    base = eta**4 + 4 * (1 - eta) * (eta**3)
    expected_grid = [
        ("0/1", Fraction(0, 1), "0.94636312629738", "0.89863187670000"),
        ("1/10000", Fraction(1, 10000), "0.94598463782486", "0.89845215931098"),
        ("1/1000", Fraction(1, 1000), "0.94258334818644", "0.89683551157848"),
        ("1/100", Fraction(1, 100), "0.90907264313239", "0.88074910235367"),
        ("1/20", Fraction(1, 20), "0.77081868113875", "0.81101526872175"),
        ("1/10", Fraction(1, 10), "0.62090884716371", "0.72789182012700"),
        ("1/4", Fraction(1, 4), "0.29943520793003", "0.50548043064375"),
    ]
    rows: list[tuple[str, str, str]] = []
    for p_label, p_pair, exp_a, exp_marg in expected_grid:
        a_exact = ((1 - p_pair) ** 4) * base
        marg_exact = eta * ((1 - p_pair) ** 2)
        if plant == 4 and p_label == "1/100":
            a_exact += Fraction(1, 10**12)
        if plant == 5 and p_label == "1/4":
            marg_exact += Fraction(1, 10**12)
        got_a = format_exact_decimal(a_exact, 14)
        got_marg = format_exact_decimal(marg_exact, 14)
        require(got_a == exp_a, f"Correlated-loss exact rational mismatch at {p_label}: {got_a} != {exp_a}")
        require(got_marg == exp_marg, f"Marginal survival exact rational mismatch at {p_label}: {got_marg} != {exp_marg}")
        rows.append((p_label, got_a, got_marg))
    return rows


# =============================================================================
# STAGE 2: MANUSCRIPT / README / CITATION PARITY & HYGIENE AUDIT
# =============================================================================
def _first_h1(text: str) -> str:
    for ln in text.splitlines():
        if ln.startswith("# "):
            return ln[2:].strip()
    return ""


def run_stage_2_parity_and_hygiene(
    two_erasure: dict,
    loss_rows: list[tuple[str, str, str]],
    plant: int = 0,
) -> dict[str, str]:
    ms = (BUNDLE / "MANUSCRIPT.md").read_text(encoding="utf-8")
    rd = (BUNDLE / "README.md").read_text(encoding="utf-8")
    cff = (BUNDLE / "CITATION.cff").read_text(encoding="utf-8")

    # 1. Exact H1 title parity across MANUSCRIPT.md, README.md, CITATION.cff
    ms_h1 = _first_h1(ms)
    rd_h1 = _first_h1(rd)
    require(bool(ms_h1) and ms_h1 == rd_h1, f"Title mismatch: MANUSCRIPT={ms_h1!r} vs README={rd_h1!r}")
    require(f'title: "{ms_h1}"' in cff, "CITATION.cff title does not match MANUSCRIPT.md H1")

    # 2. Parse Section 2.1 Formal-to-Informal Bridge table & verify exact 25 declarations and axioms
    bridge_axioms: dict[str, str] = {}
    row_rx = re.compile(
        r"^\|\s*`([^`]+\.lean)`\s*\|\s*`(QuantumErasure\.[A-Za-z0-9_]+)`\s*\|\s*`\[([^\]]*)\]`\s*\|"
    )
    for ln in ms.splitlines():
        m = row_rx.match(ln.strip())
        if m:
            bridge_axioms[m.group(2)] = m.group(3).strip()

    if plant == 6:
        bridge_axioms["QuantumErasure.scaled_isometry_entries"] = "propext"

    require(
        set(bridge_axioms.keys()) == set(LEAN_TARGETS),
        f"Manuscript parity mismatch: Section 2.1 bridge targets {len(bridge_axioms)} != {len(LEAN_TARGETS)}",
    )
    for tgt, want_ax in PINNED_LEAN_TARGET_AXIOMS.items():
        require(
            bridge_axioms[tgt] == want_ax,
            f"Manuscript parity mismatch on {tgt}: bridge has [{bridge_axioms[tgt]}], expected [{want_ax}]",
        )

    # 3. Verify all 6 two-erasure classification rows and all 7 correlated-loss rows appear verbatim in MANUSCRIPT.md
    for (j, k), span_str in two_erasure["classification"].items():
        pat = f"| `{{{j}, {k}}}` | `{span_str}` |"
        require(pat in ms, f"Manuscript parity mismatch: missing 6-pair row {pat!r}")
    for p_label, a_str, m_str in loss_rows:
        pat = f"| `{p_label}` | `{a_str}` | `1` | `{m_str}` |"
        require(pat in ms, f"Manuscript parity mismatch: missing correlated-loss row {pat!r}")

    # 4. Verify required 2026 citations, root cryptographic anchor, and OPEN boundaries
    for tok in ("2605.16523", "Lean-QEC", "2611.21236", "QECLean", "Grassl", "Knill", "OPEN"):
        require(tok in ms, f"Manuscript parity mismatch: required token {tok!r} missing from MANUSCRIPT.md")
    require("root cryptographic integrity anchor" in rd.lower(), "README.md missing root cryptographic integrity anchor statement")
    require("root cryptographic integrity anchor" in ms.lower(), "MANUSCRIPT.md missing root cryptographic integrity anchor statement")
    require("OPEN" in rd, "README.md missing OPEN boundary statement")

    # 5. Bundle-wide structural hygiene scan (zero local paths, non-public emails, restricted words, exclamation marks in prose)
    local_pat = re.compile(
        r"(?<![A-Za-z0-9_])[CDEFSTcdefst]:(?:\\(?![nrt\"'\\])|/(?!/))|"
        r"(?:^|[\s'\"(`])(?:/" + r"Users/|/" + r"home/|\\" + r"Users\\)"
    )
    email_pat = re.compile(r"\b([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,})\b")
    restricted_pat = re.compile(r"\b(?:solved|first|novel|breakthrough|universal)\b", re.I)

    for rel in sorted(EXPECTED_FILES):
        if rel in ("SHA256SUMS.txt", "scripts/verify_bundle.py"):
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
            if is_prose and not in_fence:
                if not re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", line):
                    rm = restricted_pat.search(line)
                    if rm is not None:
                        raise VerificationError(f"Hygiene violation (RESTRICTED_WORD) at {rel}:{idx}: {rm.group(0)!r}")
                # Check zero exclamation marks in prose outside code spans (allow `!=` inside backticks only)
                no_code = re.sub(r"`[^`]*`", "", line)
                if "!" in no_code:
                    raise VerificationError(f"Hygiene violation (EXCLAMATION_MARK) at {rel}:{idx}")

    return bridge_axioms


# =============================================================================
# STAGE 3: ISOLATED PLANTED PYTHON NEGATIVE CONTROLS (6/6)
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


def verify_lean_4341(explicit_lean: str | None, bridge_axioms: dict[str, str]) -> None:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    print(f"  [Stage 4 Lean] LEAN_VERSION_OK ({ver_str})")

    with tempfile.TemporaryDirectory(prefix="gcy_p20_erasure_lean_") as tmp_str:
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
        print("  [Stage 4 Lean] LEAN_COMPILE_OK (4/4 zero-Mathlib modules, 0 errors, 0 warnings)")

        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "--emit-canonical", *LEAN_TARGETS],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, f"Unexpected Classical.choice in replay output: {rep.stdout}")

        decl_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip().startswith("DECL_OK ")]
        require(len(decl_lines) == len(LEAN_TARGETS), f"Expected {len(LEAN_TARGETS)} DECL_OK lines, got {len(decl_lines)}")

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
            seen_decls.add(decl_name)
        require(seen_decls == set(LEAN_TARGETS), f"Target set mismatch: {sorted(seen_decls)}")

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
            "modules=4" in rl
            and "constants=167" in rl
            and "targets=25" in rl
            and "pinnedTypes=25" in rl
            and "pinnedHelpers=78" in rl
            and "classicalChoice=0" in rl
            and "trustLevel=0" in rl,
            f"Unexpected replay summary: {rl}",
        )
        print(
            f"  [Stage 4 Lean] {rl} (Section 2.1 bridge axiom cross-check 25/25 OK, "
            f"Python SHA-256 cross-check 25+78/103 OK)"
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
        print(f"  [Stage 4 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK ({len(PLANTED_LEAN_CONTROLS)}/{len(PLANTED_LEAN_CONTROLS)} refuted by kernel decide)")


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert, zero-write GCY-2 offline verifier for gcy-p20-quantum-erasure-recovery-v1."
    )
    ap.add_argument("--plant", type=int, default=0, help="Run isolated planted Python negative control 1..6")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compilation and replay stage")
    ap.add_argument("--exact-stdlib", action="store_true", help="Explicitly select pure Python 3 stdlib exact mode (always active)")
    ap.add_argument("--skip-planted", action="store_true", help="Skip spawning planted Python subprocesses")
    ap.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fails closed if invalid)")
    args = ap.parse_args()

    t0 = time.perf_counter()
    try:
        if args.plant != 0:
            p = args.plant
            if p in (1, 2):
                run_stage_1a_kl_and_circuits(plant=p)
            elif p == 3:
                run_stage_1b_dual_two_erasure(plant=3)
            elif p in (4, 5):
                run_stage_1c_correlated_loss(plant=p)
            elif p == 6:
                te = run_stage_1b_dual_two_erasure(plant=0)
                lr = run_stage_1c_correlated_loss(plant=0)
                run_stage_2_parity_and_hygiene(te, lr, plant=6)
            else:
                raise VerificationError(f"Unknown plant id: {p}")
            sys.stderr.write(f"ERROR: Planted control {p} unexpectedly succeeded\n")
            return 2

        mode = "python -O -I" if not __debug__ else "python -I"
        stdlib_note = " exact-stdlib" if args.exact_stdlib else ""
        print(f"Verifying bundle: gcy-p20-quantum-erasure-recovery-v1 ({mode}{stdlib_note})")

        ts = time.perf_counter()
        check_zero_asserts()
        n_sealed = check_manifest_and_sha256()
        dt0 = time.perf_counter() - ts
        print(f"  [Stage 0 Integrity] PASS ({dt0:.2f}s): AST_ASSERTS=0 | exact 17 files & 3 dirs | SHA256_OK ({n_sealed}/{n_sealed} sealed)")

        ts = time.perf_counter()
        s1a = run_stage_1a_kl_and_circuits(plant=0)
        dt1a = time.perf_counter() - ts
        print(
            f"  [Stage 1A KL & 4-CNOT] PASS ({dt1a:.2f}s): W^T W=2I | 4/4 Kraus complete | "
            f"{s1a['kl_identities']}/16 KL identities | {s1a['circuits_verified']}/4 CNOT unitary decoders & basis recovery"
        )

        ts = time.perf_counter()
        s1b = run_stage_1b_dual_two_erasure(plant=0)
        dt1b = time.perf_counter() - ts
        print(
            f"  [Stage 1B Dual 6-Pair] PASS ({dt1b:.2f}s): 6/6 pairs dual-verified (Pauli trace + KL pairUnit) | "
            f"wrong-codeword diag={s1b['wrong_codeword_diag']}"
        )

        ts = time.perf_counter()
        s1c = run_stage_1c_correlated_loss(plant=0)
        dt1c = time.perf_counter() - ts
        print(f"  [Stage 1C Correlated Loss] PASS ({dt1c:.2f}s): {len(s1c)}/7 exact Fraction acceptance & marginal rows verified")

        ts = time.perf_counter()
        bridge_axioms = run_stage_2_parity_and_hygiene(s1b, s1c, plant=0)
        dt2 = time.perf_counter() - ts
        print(
            f"  [Stage 2 Parity & Hygiene] PASS ({dt2:.2f}s): MANUSCRIPT <-> README <-> CITATION <-> tables parity OK "
            f"(25/25 Section 2.1 bridge axioms parsed, hygiene=0 hits)"
        )

        n_planted = 0
        dt3 = 0.0
        if not args.skip_planted:
            ts = time.perf_counter()
            n_planted = run_stage_3_planted_python()
            dt3 = time.perf_counter() - ts
            print(f"  [Stage 3 Planted Python] PASS ({dt3:.2f}s): {n_planted}/{n_planted} isolated `python -O -I` planted controls rejected (exit=1)")

        if args.skip_lean:
            print(
                f"PYTHON_STAGES_PASSED (Lean skipped via --skip-lean; planted_python={n_planted} "
                f"elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
            )
            return 0

        ts = time.perf_counter()
        verify_lean_4341(args.lean, bridge_axioms)
        dt4 = time.perf_counter() - ts
        print(
            f"ALL_BUNDLE_CHECKS_PASSED (planted_python={n_planted} planted_lean={len(PLANTED_LEAN_CONTROLS)} "
            f"lean_sec={dt4:.2f}s elapsed={time.perf_counter() - t0:.2f}s optimize_flag={int(not __debug__)})"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
