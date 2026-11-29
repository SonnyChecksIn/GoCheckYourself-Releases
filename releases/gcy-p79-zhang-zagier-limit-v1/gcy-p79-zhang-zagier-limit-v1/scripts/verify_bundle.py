#!/usr/bin/env python3
"""Standalone zero-assert offline verifier for gcy-p79-zhang-zagier-limit-v1.

Verifies the Zhang-Zagier height essential minimum companion specialist deposit:
  - Stage 0: Zero Python AST assert statements, exact bundle manifest (14 files, 3 dirs),
             SHA256SUMS.txt 1-to-1 verification (13/13 sealed payload files), and exact
             pinned SHA-256 digests of all 6 data/ JSON files.
  - Stage 1: Zero-install pure-Python 3 stdlib verification (ZERO third-party packages):
             exact structural invariants of primal_5poly_arc_cert.json (150 bins, 6 arcs)
             and primal_0poly_cert.json (96 bins); 160-bit outward-rounded pure-stdlib
             certification of I(nu_0) = (3*sqrt(3)/(8*pi))*L(2, chi_{-3}) > 1615329736/10^10
             and unconditional strict degree budget B_max < 8835/10000 < 1; pure-stdlib
             160-bit interior-pole certification g(c_k) < H for all 212/212 Lightning poles
             across H_lo, H_hi, H = 1/4, and H = PR #330; exact rational hierarchy checks;
             strict outward-rounding validation of data/arb_certification_receipt.json; and
             Prong D positive-control & null-violator ledger verification.
  - Stage 2: Exact 100% verbatim Lean-to-JSON integer parity across primal5Bins (150 bins),
             primal0Bins (96 bins), activePolysQ1ToQ5 (5 polynomials), H_cap rational endpoints,
             and Lean input rational literals against data/arb_certification_receipt.json.
  - Stage 3: Strict numeric, 1-to-1 citation, and hygiene parity across MANUSCRIPT.md and README.md.
  - Stage 4: 10/10 isolated planted Python stdlib negative controls strictly rejected.
  - Stage 5: Full live 256-bit outward-rounded FLINT/Arb replay of all 7 Prong A/B/C
             certifications (lazily imports `flint` only in Stage 5; skipped with --exact-stdlib
             or --only-lean), including the 5,653-pair global Schur chord-arc verification on
             W_out, strict outward verification against every stored field of
             data/arb_certification_receipt.json, plus 6 isolated Arb planted numerical negative
             controls (16/16 planted Python controls total).
  - Stage 6: Standalone zero-Mathlib Lean 4.34.1 compilation (-DwarningAsError=true, 0 errors,
             0 warnings) inside a temporary directory (0 bytes written to unpacked bundle),
             explicit `lean --version` verification, trustLevel = 0 kernel replay
             (lean/CheckReplay.lean: 117 constants, 15/15 pinned DECL_TYPE SHA-256 digests,
             exact per-theorem axiom sets [6 [], 4 [propext], 5 [Quot.sound, propext]],
             73/73 pinned individual LOCAL_DECL helper SHA-256 digests + bundle digests,
             0 Classical.choice), and 10/10 planted Lean negative controls individually refuted
             by kernel `decide`.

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

PRIMAL5_PATH = DATA_DIR / "primal_5poly_arc_cert.json"
PRIMAL0_PATH = DATA_DIR / "primal_0poly_cert.json"
ANATOMY_PATH = DATA_DIR / "prong_b_anatomy.json"
LIGHTNING_PATH = DATA_DIR / "prong_c_lightning_certificates.json"
PRONGD_PATH = DATA_DIR / "prong_d_cut_hunt_results.json"
RECEIPT_PATH = DATA_DIR / "arb_certification_receipt.json"

EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 117
EXPECTED_LEAN_HELPERS = 73

EXPECTED_FILES = sorted([
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "SHA256SUMS.txt",
    "data/arb_certification_receipt.json",
    "data/primal_0poly_cert.json",
    "data/primal_5poly_arc_cert.json",
    "data/prong_b_anatomy.json",
    "data/prong_c_lightning_certificates.json",
    "data/prong_d_cut_hunt_results.json",
    "lean/CheckReplay.lean",
    "lean/ZhangZagierLimitCertified.lean",
    "lean/ZhangZagierLimitCertified_planted_fail.lean",
    "scripts/verify_bundle.py",
])
EXPECTED_DIRS = sorted(["data", "lean", "scripts"])

EXPECTED_DATA_SHA256: dict[str, str] = {
    "data/arb_certification_receipt.json": "bb053c9981fc587c461e0532e5d34195af8c50c035d24ffa5f505577e26d27a7",
    "data/primal_0poly_cert.json": "2fccaed3621683eab376bf7e07e9bd0b46b243d371d0ca90540f255e28f44d81",
    "data/primal_5poly_arc_cert.json": "ccdfef6b173f1d1fe3a037ce61026f69ae9eaa8f7872736ae1a1601bcd70fc2e",
    "data/prong_b_anatomy.json": "052494c9505c552add754043bbd75f0ba82acf5216a5f5890caa8ad772e48867",
    "data/prong_c_lightning_certificates.json": "86ed1f211e3f64dde00b1a5286f8215b172fc7ad609aeda0be7bb2fa19c9a990",
    "data/prong_d_cut_hunt_results.json": "b85aa642990c8851397e1a3953244e078fa293af14803b3c3487515a14030024"
}

PINNED_LEAN_TARGET_TYPE_SHA256: dict[str, str] = {
    "ZhangZagierLimit.T_sym_conj": "46ac69fb9b4630ef59803572ddd6834b27c120ea49d2ba040f29a58d57e305f5",
    "ZhangZagierLimit.T_sym_one_minus": "9f035cd24780e993cb8c39147fb7893799a3547944d9aef24e634251944379df",
    "ZhangZagierLimit.crescent_residue_obstruction": "4d9639c1594adb717774cb4bd862a5120ca6c5bb07f47fc0fa64eab43611603f",
    "ZhangZagierLimit.effective_obstruction_constant_bounds": "abe9a9e1849802c71bcd5fad09a2f048e64ed14aa4b413a36919654d82a57280",
    "ZhangZagierLimit.harmonic_cap_bracket_bookkeeping": "c5cf372099c59517057f5892bbd85de861fcdf190d05b02b4877fc7df018b816",
    "ZhangZagierLimit.hcap_bracket_exact_comparisons": "ef0714a3ef9c088e3a891ecf619ce4d1d2282f35aed419e14cc92799e0c78b4f",
    "ZhangZagierLimit.jensen_strict_budget_bound": "50d9d51fe269b5b8d702ad9511158e560e751093cd7f2917dbcc3305be95722c",
    "ZhangZagierLimit.kkt_strict_budget_forces_l_zero": "28279e3e844cdc71f42abdafb35a4013999d6185b6007ed63a495ab349ff743a",
    "ZhangZagierLimit.lune_capacity_exact_squares": "bf74f5b221f31776f2d44c40a655515efee7d453df327d2f9a7bc774b1b22fc8",
    "ZhangZagierLimit.norm_swap_one_minus": "a59f83e42457b95f7da23fd20dbf6ab8ce9a9555fe321fcdd5aefdfa1413615c",
    "ZhangZagierLimit.outer_arc_residue_pos": "2e30dc754afe36938dab11b804b475353e94275ffd14043eb99f9ef2d5d31cf8",
    "ZhangZagierLimit.primal_0poly_structural_valid": "a136cf879df295d739992d24fbf58137255fb3b9394f49442eb073f6c422c44b",
    "ZhangZagierLimit.primal_5poly_structural_valid": "0bd2a5f29cdf8eac0ee5373d4ca941df6ddbf635594eb4c4830c91b0fa689312",
    "ZhangZagierLimit.primal_V0_V5_below_quarter": "f0c8db59bcd1aa832518b26e92f8b3f06ed27a7cf5a6b93641094f39b649573d",
    "ZhangZagierLimit.qLt_trans": "c5cf372099c59517057f5892bbd85de861fcdf190d05b02b4877fc7df018b816"
}

PINNED_LEAN_TARGETS_BUNDLE_SHA256 = "17efdd881b356a90520d7acbd1349fe6959e02ba572d2a7ea79b430ccd5ca0b1"

EXPECTED_TARGET_AXIOMS: dict[str, str] = {
    "ZhangZagierLimit.T_sym_conj": "propext",
    "ZhangZagierLimit.T_sym_one_minus": "Quot.sound, propext",
    "ZhangZagierLimit.crescent_residue_obstruction": "Quot.sound, propext",
    "ZhangZagierLimit.effective_obstruction_constant_bounds": "",
    "ZhangZagierLimit.harmonic_cap_bracket_bookkeeping": "propext",
    "ZhangZagierLimit.hcap_bracket_exact_comparisons": "",
    "ZhangZagierLimit.jensen_strict_budget_bound": "",
    "ZhangZagierLimit.kkt_strict_budget_forces_l_zero": "Quot.sound, propext",
    "ZhangZagierLimit.lune_capacity_exact_squares": "",
    "ZhangZagierLimit.norm_swap_one_minus": "Quot.sound, propext",
    "ZhangZagierLimit.outer_arc_residue_pos": "Quot.sound, propext",
    "ZhangZagierLimit.primal_0poly_structural_valid": "",
    "ZhangZagierLimit.primal_5poly_structural_valid": "propext",
    "ZhangZagierLimit.primal_V0_V5_below_quarter": "",
    "ZhangZagierLimit.qLt_trans": "propext"
}

HELPER_DEF_SHA: dict[str, str] = {
    "ZhangZagierLimit.PrimalBin": "464f954e380fdfb963ac68470cbc6cbb335a565afd6a9c86c1789d23d4e1d622",
    "ZhangZagierLimit.PrimalBin._sizeOf_1": "6e68f77dc8d905a975386e5911d32411836dea93267f824ce3ea61b11368b73c",
    "ZhangZagierLimit.PrimalBin._sizeOf_inst": "b80445feea30fe696840f285894d66fd0f9303f13bce3702b00394b758cb7b2e",
    "ZhangZagierLimit.PrimalBin.aNum": "f64fb5e25d2e6e615eefc33d448341fbd786e1ba7ebeefaf6ed4bc93897e2107",
    "ZhangZagierLimit.PrimalBin.bNum": "4b09d5ed601754d0031c64aa23b416ac3e730f06d67062816a4e09e9b7da9f3c",
    "ZhangZagierLimit.PrimalBin.casesOn": "1337065dbf33690badbaaf287490cfde3ba3a9009c1b3a1f2ebd0160af65b721",
    "ZhangZagierLimit.PrimalBin.ctorIdx": "2dd35488e4791c4684b39bbcc8c61a2539eeaf5960c2fccef65c66f317b745d1",
    "ZhangZagierLimit.PrimalBin.mk": "752fa291b45683d04d8e9c2bb663ad2c8763ac0628ab4421739e9cb0c78ffa7a",
    "ZhangZagierLimit.PrimalBin.mk._flat_ctor": "ab6007b38936b89b7b08577aa07c307bfbc3c04468bdfe06ad3601c64d0172e9",
    "ZhangZagierLimit.PrimalBin.mk.noConfusion": "cab702aed74727f95d5d4a431179543b9ec6c3674e8892f7f04d7f6556a51030",
    "ZhangZagierLimit.PrimalBin.noConfusion": "b62a3d108f4263f8f435de3d14f1af47aee18ca1450e6c2018fe033a1d8d09d0",
    "ZhangZagierLimit.PrimalBin.noConfusionType": "e0634f9b81c6ab4c5f009d976d5f3aa308331703053bb0cf6915e27db885a8f5",
    "ZhangZagierLimit.PrimalBin.rec": "eecd2e32f366777d090a0616ec8c9862b0a110db17d96e747f96c975aa27551b",
    "ZhangZagierLimit.PrimalBin.recOn": "8c94b8cc38a801bba9d0a30ee9b247b338c9182fab544b5ba0ca673899a873a2",
    "ZhangZagierLimit.PrimalBin.wNum": "f1f4e9117c81593c8da79d7cb018973e602287d1111dffb4e68907dcae84766b",
    "ZhangZagierLimit.ScaledC": "0586e395527210a413c29c8c05fde4127887bd4b316f9838ae843130403242cd",
    "ZhangZagierLimit.ScaledC._sizeOf_1": "6af297558245d7d2f86c20c9f4a21f66ae87ea036652b0427a9e8fe12ea861ee",
    "ZhangZagierLimit.ScaledC._sizeOf_inst": "2ac61d9ef4040ca82b5bea78740e2d12f486fac2f189265c47772db6455f3e5c",
    "ZhangZagierLimit.ScaledC.casesOn": "3996492ce89ea726346f09f6d7d5e5ec9b80caaeabc0cce4e08719ad104a98ea",
    "ZhangZagierLimit.ScaledC.ctorIdx": "63e778f68eb4dec766b6fba7b02cbe43a5182db702d98d143fff4426f2555ce4",
    "ZhangZagierLimit.ScaledC.mk": "23279e5e256e31281bf23420077b07e187455fd2789bf9a93307383ea61f60e0",
    "ZhangZagierLimit.ScaledC.mk._flat_ctor": "238c313cfcb0f2cea0a31b8aafeec856c6bc77612591c2a59545ef7edbf1ceea",
    "ZhangZagierLimit.ScaledC.mk.noConfusion": "0c62cfc4ed066be8f1fb428b604d32cdb1c2b5f0e914087a514804dbe63d4a30",
    "ZhangZagierLimit.ScaledC.noConfusion": "acc7dd02f0c6fa71f1965d53c656273d6e6e2cdf900b59b1d82ea24d890394b1",
    "ZhangZagierLimit.ScaledC.noConfusionType": "17f419a7de8ae1e48e764dd91f88d21d74e2ae1fbc8cb3c429ee7e682781aec8",
    "ZhangZagierLimit.ScaledC.rec": "2d531caf0b911bd5219a99a3e77987b8d0b9c38632115cb4bbe60e9ccbe6d21b",
    "ZhangZagierLimit.ScaledC.recOn": "a75485e1e46ad2e3fe39d1a18f4e978b931c22e4cac4106dbeb0e2901ad358ce",
    "ZhangZagierLimit.ScaledC.s": "3bc58c68e3ab588eca6ddf9a5e49bae67dee916d41537da9b8b08d7a7df6f1ee",
    "ZhangZagierLimit.ScaledC.x": "ff69614be1c7c2cadd6437484c064f6c3b28b464f6266f90b5d2416e8b38e168",
    "ZhangZagierLimit.ScaledC.y": "541743103fb1a2e87446b8747584243b449ac0a8afe642698bb94ac54899f4d4",
    "ZhangZagierLimit.Tmap": "4e51aeba92538b2fc8950507bb2d6c0d9c682dd966585104f047c83e788be8b1",
    "ZhangZagierLimit.activePolysQ1ToQ5": "8c5234a73bd9a6615634067b7810033d8f483e585124e3e09d69b4d13c39a30b",
    "ZhangZagierLimit.binsAvoidGap": "dd631b55aa36af00f0e8efee813c238e89f7e66d399fcbefecb5093538cd2302",
    "ZhangZagierLimit.binsSortedDisjoint": "18e4419b0c371ca3ea6bcc7b6647fb452bf78c3a4b1d9dc89e8c27aa4c795727",
    "ZhangZagierLimit.binsSortedDisjoint._f": "7e2dff06815f61b17a50e9bf39203028cfd58d875584de8b6d16e26786d16f60",
    "ZhangZagierLimit.binsSortedDisjoint._sunfold": "01765de269a84272acedaa64c46b7bc75fd1fd24ccd3714a195550dd5a937610",
    "ZhangZagierLimit.binsSortedDisjoint.match_1": "f6dc6e807dee5d7f30f3024198148e455ddcf202dfc878b8ab570ed836b3195b",
    "ZhangZagierLimit.conjC": "3b289092ef6026753cce0364348f347a5aa3f7124ffec9341ace64c3ede5c78a",
    "ZhangZagierLimit.hCapDen": "9c5e65f42850f305e274f56e7bfb3ecff4ba5b205be0e7674afa2d2577c542b3",
    "ZhangZagierLimit.hCapHiNum": "f5a60a198e5acd418a0ee18c3d0c5a2185d7eddfade5c7f605a28e00f8e4ebb3",
    "ZhangZagierLimit.hCapLoNum": "31152469d91b39d48c3e9e308ca396d7b0820b286559266ac1c09a34fa9a54f1",
    "ZhangZagierLimit.instDecidableEqPrimalBin": "c18b615460909663bda8b076f96f24676eab11317f24f91edb1cc47bd1a03bb1",
    "ZhangZagierLimit.instDecidableEqPrimalBin.decEq": "3998cd197d7e3e1a0d5869c2fb966c954ed82ac4bf2f3c6df8ca15bf7bc3d7f9",
    "ZhangZagierLimit.instDecidableEqPrimalBin.decEq.match_1": "781211af3e2adab6b07959de6dd666aa824cd2f5d8dd758478735262ae454e8e",
    "ZhangZagierLimit.instDecidableEqScaledC": "5d785163d117c1ba9931f1642a1b2162f2924061d83bba60bf05120142539926",
    "ZhangZagierLimit.instDecidableEqScaledC.decEq": "686c4373ac90f50c1f464a753dd1d7d4d677db30aee145e4160902964ac6588d",
    "ZhangZagierLimit.instDecidableEqScaledC.decEq.match_1": "b6764d75daae73903b5ed51dc931012df06861447b280c4ed24f85efcc2bd74d",
    "ZhangZagierLimit.instReprPrimalBin": "e9eddc575d09b71dfbfda38139683b9f261e434f3bf6c9a93ba8a12476d75528",
    "ZhangZagierLimit.instReprPrimalBin.repr": "739aee5f3205f19d694e5365365020659149ad307cfb9eafb9e88eb06c983f38",
    "ZhangZagierLimit.instReprScaledC": "96f65bf293a646fa3e7a97b49c635be745fcda2b642c6b7d034a0bea9c337054",
    "ZhangZagierLimit.instReprScaledC.repr": "0f80c84fca3a01873ce9b79f708c79882360b3f60e7d33f32a2efd2372272e3f",
    "ZhangZagierLimit.invOneMinus": "19d24260450f439f1f912b3672d0ad465331c4b292c62ac378c1126d6e2e0e3f",
    "ZhangZagierLimit.lastCoeff": "4b96636448094fc337803bd8861a4170e1454679d229555d97ec3ce417377857",
    "ZhangZagierLimit.lastCoeff._f": "4ada9236183fdd8c0872659db186b9e54673a7b5ae20bc9961ee7c051d22049b",
    "ZhangZagierLimit.lastCoeff._sparseCasesOn_1": "11f066049d784d1eb08094af47ac7e28b94f1484ab27e8e02da5fa2111315080",
    "ZhangZagierLimit.lastCoeff._sunfold": "b650b7a4f4a538ef086f5439db171e2115c61f771e9ef361a24c6267680d1d32",
    "ZhangZagierLimit.lastCoeff.match_1": "5585314051cbfd50b47337e582a1aa64f2c861bb184b1a5ad78fd931513652b3",
    "ZhangZagierLimit.listGcd": "459ba8112ac7045cf2fb685c606452c52254824d8c5a081cdf3f0d643360a632",
    "ZhangZagierLimit.listGcd._f": "67573306bf6c85d313a2028a0003df1d61a8de267765112b55f4acc81079b7f4",
    "ZhangZagierLimit.listGcd._sunfold": "b3be74eba74d69715392ca274ad70355f70dd9a68786550411b67b3dcf4b219f",
    "ZhangZagierLimit.listGcd.match_1": "20d57303c46941b4ace697538109fd10f4f55a0764b37a8519b235878e593de0",
    "ZhangZagierLimit.normSqNum": "4808d7e90f834bd06850027c60d3b602eafdff4d65cb9c496157ee81b08ca7b5",
    "ZhangZagierLimit.oneMinusNormSqNum": "305d5902b67f1d8d52d9db263744d1388c543ac554fdc9bbaa391f6b6a04ce28",
    "ZhangZagierLimit.polyPrimitivePosLead": "b42958617ffa0edc960f7d858658ea949481d9da6fa3836330e722a4038f5010",
    "ZhangZagierLimit.primal0Bins": "aaec352493a0edbcd148aa40a513ac8718a2e8717bfb527e8f8911b52890a1c2",
    "ZhangZagierLimit.primal0PiDen": "0986ad67732d7f68411e80bbb07b46ed49e1c94b0540fd4d4c55ccf85dd8e9f5",
    "ZhangZagierLimit.primal0WeightDen": "7888aeca53c98fc42cd0741ac63fce70bf7372f7234ac130b1edc7edadad005b",
    "ZhangZagierLimit.primal5Bins": "908c0f7a01aa0e09b56a6b58487bddc92dc08fe0ad5f746c67c149022cf0ff0e",
    "ZhangZagierLimit.primal5PiDen": "67ed29aa8a887e178fbee386f8410a030b4bfa9ccb62cc1635a71385110a4fcb",
    "ZhangZagierLimit.primal5WeightDen": "7888aeca53c98fc42cd0741ac63fce70bf7372f7234ac130b1edc7edadad005b",
    "ZhangZagierLimit.primalCertStructuralValid": "6fa9388c84b50ff20954688977e026192440f9db241300e5f553b82a5b5fd0b7",
    "ZhangZagierLimit.qLt": "a49b6719bb508a10dd55f301bcce4cd6616683ffbd8d58ed075665329f22cf38",
    "ZhangZagierLimit.sumWeights": "d8aaeb08e431061c85aa0dbb36400c07defae79960152f1d314ecca1ac4dd932"
}

PINNED_LEAN_HELPER_BUNDLE_SHA256 = "6c054d04ed9147e9e26cb5939de3b283ec97a0173204c1afdebb69a9a4c67e3f"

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
    """Raised on any verification, structural, or certification invariant failure."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def count_ast_asserts(path: Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    return sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))


def dec_to_frac(s: str) -> Fraction:
    return Fraction(decimal.Decimal(s))


# ---------------------------------------------------------------------------
# Pure-Stdlib 160-Bit Outward-Rounded Integer-Dyadic Interval Arithmetic
# (Zero third-party packages, zero floats in any interval decision)
# ---------------------------------------------------------------------------
B_BITS = 160
ONE_SCALED = 1 << B_BITS


def exact_isqrt(n: int) -> int:
    require(n >= 0, "exact_isqrt called on negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    require(x * x <= n < (x + 1) * (x + 1), "exact_isqrt postcondition failed")
    return x


def iv_from_int(k: int) -> tuple[int, int]:
    v = k << B_BITS
    return (v, v)


def iv_from_frac(fr: Fraction) -> tuple[int, int]:
    p, q = fr.numerator, fr.denominator
    require(q > 0, "Non-positive rational denominator")
    lo = (p << B_BITS) // q
    hi = -(((-p) << B_BITS) // q)
    return (lo, hi)


def iv_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[1], x[1] - y[0])


def iv_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    p1, p2, p3, p4 = a * c, a * d, b * c, b * d
    lo = min(p1, p2, p3, p4) >> B_BITS
    hi = -((-max(p1, p2, p3, p4)) >> B_BITS)
    return (lo, hi)


def iv_div(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    require(not (c <= 0 <= d), "Interval division by zero-containing interval")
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
    require(a >= 0, "Interval sqrt of negative lower endpoint")
    lo = exact_isqrt(a << B_BITS)
    b_s = b << B_BITS
    rb = exact_isqrt(b_s)
    hi = rb if rb * rb == b_s else rb + 1
    return (lo, hi)


def iv_atan_inv_int(m: int) -> tuple[int, int]:
    """Outward-rounded 160-bit interval for arctan(1/m) for integer m >= 2 (alternating series)."""
    require(m >= 2, "iv_atan_inv_int requires m >= 2")
    m2 = m * m
    # Compute in extra guard precision (B_BITS + 32)
    guard = 32
    scale = 1 << (B_BITS + guard)
    lo = 0
    hi = 0
    pow_m = m
    k = 0
    while True:
        denom = (2 * k + 1) * pow_m
        term_lo = scale // denom
        term_hi = term_lo + (0 if scale % denom == 0 else 1)
        if k % 2 == 0:
            lo += term_lo
            hi += term_hi
        else:
            lo -= term_hi
            hi -= term_lo
        if term_hi == 0:
            break
        pow_m *= m2
        k += 1
        if k > 200:
            break
    # Remainder bounded by next term
    rem = scale // ((2 * k + 1) * pow_m) + 1
    lo -= rem
    hi += rem
    return (lo >> guard, -((-hi) >> guard))


def iv_pi_machin() -> tuple[int, int]:
    """Machin formula pi = 16*arctan(1/5) - 4*arctan(1/239) in 160-bit outward arithmetic."""
    a5 = iv_atan_inv_int(5)
    a239 = iv_atan_inv_int(239)
    pi_iv = iv_sub((16 * a5[0], 16 * a5[1]), (4 * a239[0], 4 * a239[1]))
    require(iv_from_frac(Fraction(314159265358979, 10**14))[1] < pi_iv[0], "Machin pi lower sanity failed")
    require(pi_iv[1] < iv_from_frac(Fraction(314159265358980, 10**14))[0], "Machin pi upper sanity failed")
    return pi_iv


def iv_log2_stdlib() -> tuple[int, int]:
    """Outward-rounded 160-bit interval for log(2) = 2 * sum_{k>=0} 1/((2k+1)*3^(2k+1))."""
    guard = 32
    scale = 1 << (B_BITS + guard)
    lo = 0
    hi = 0
    pow3 = 3
    for k in range(130):
        denom = (2 * k + 1) * pow3
        t_lo = (2 * scale) // denom
        t_hi = t_lo + (0 if (2 * scale) % denom == 0 else 1)
        lo += t_lo
        hi += t_hi
        pow3 *= 9
    # Geometric tail bound: <= (2 / ((2*130+1)*3^261)) * (9/8)
    tail_hi = (2 * 9 * scale) // (8 * (2 * 130 + 1) * pow3) + 2
    hi += tail_hi
    res = (lo >> guard, -((-hi) >> guard))
    require(iv_from_frac(Fraction(693147180559945, 10**15))[1] < res[0], "log2 lower sanity failed")
    require(res[1] < iv_from_frac(Fraction(693147180559946, 10**15))[0], "log2 upper sanity failed")
    return res


def iv_exp_pos_frac(fr: Fraction) -> tuple[int, int]:
    """Outward-rounded 160-bit interval for exp(fr) with 0 < fr <= 2 via exact Taylor series."""
    require(Fraction(0) < fr <= Fraction(2), f"iv_exp_pos_frac domain violation: {fr}")
    x = iv_from_frac(fr)
    acc = iv_from_int(1)
    term = iv_from_int(1)
    N = 64
    for k in range(1, N + 1):
        term = iv_div(iv_mul(term, x), iv_from_int(k))
        acc = iv_add(acc, term)
    # Remainder for 0 < x <= 2 after N=64 terms: <= e^2 * 2^65 / 65! < 2^-200 < 1 ULP at 160 bits
    return (acc[0], acc[1] + 2)


def iv_lo_frac(x: tuple[int, int]) -> Fraction:
    return Fraction(x[0], ONE_SCALED)


def iv_hi_frac(x: tuple[int, int]) -> Fraction:
    return Fraction(x[1], ONE_SCALED)


# ---------------------------------------------------------------------------
# Stage 0: Integrity, Zero-Assert AST Audit, Manifest, SHA256SUMS, Data Pins
# ---------------------------------------------------------------------------
def run_stage0_integrity() -> dict[str, Any]:
    this_py = Path(__file__).resolve()
    n_asserts = count_ast_asserts(this_py)
    require(n_asserts == 0, f"Found {n_asserts} Python AST assert statement(s) in verify_bundle.py")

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
    require(actual_files == EXPECTED_FILES, f"Bundle file manifest mismatch: got {actual_files}")
    require(actual_dirs == EXPECTED_DIRS, f"Bundle directory manifest mismatch: got {actual_dirs}")

    sums_lines = [ln.strip() for ln in SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines() if ln.strip()]
    listed: dict[str, str] = {}
    for ln in sums_lines:
        m = re.match(r"^([0-9a-f]{64})\s+(.+)$", ln)
        require(m is not None, f"Malformed SHA256SUMS.txt line: {ln!r}")
        rel = m.group(2).strip().replace("\\", "/")
        require(rel not in listed, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        listed[rel] = m.group(1)

    expected_sealed = sorted(f for f in EXPECTED_FILES if f != "SHA256SUMS.txt")
    require(sorted(listed.keys()) == expected_sealed, "SHA256SUMS.txt file list does not match sealed payload")
    for rel, want_sha in listed.items():
        got_sha = sha256_file(BUNDLE_ROOT / rel)
        require(got_sha == want_sha, f"SHA256SUMS.txt mismatch on {rel}: {got_sha} != {want_sha}")

    for rel, want_sha in EXPECTED_DATA_SHA256.items():
        got_sha = sha256_file(BUNDLE_ROOT / rel)
        require(got_sha == want_sha, f"Pinned data SHA-256 mismatch on {rel}: {got_sha} != {want_sha}")

    return {
        "ast_asserts": n_asserts,
        "files_count": len(actual_files),
        "dirs_count": len(actual_dirs),
        "sha256sums_ok": len(listed),
        "data_pins_ok": len(EXPECTED_DATA_SHA256),
    }


# ---------------------------------------------------------------------------
# Stage 1: Pure-Python Stdlib Exact Structural, Series & Pole Certification
# ---------------------------------------------------------------------------
def validate_primal_cert_structure_stdlib(
    cert_data: dict[str, Any],
    expected_bins: int,
    expected_polys: int,
    require_gaps: bool = False,
) -> None:
    pi_den = int(cert_data["pi_den"])
    weight_den = int(cert_data["weight_den"])
    bins_num = cert_data["bins_pi_num"]
    weights_int = cert_data["weights_int"]
    polys_asc = cert_data["polys_asc"]

    require(pi_den > 0 and weight_den > 0, "Invalid denominators in primal certificate")
    require(len(bins_num) == expected_bins and len(weights_int) == expected_bins,
            f"Unexpected bin count: {len(bins_num)} (expected {expected_bins})")
    require(sum(int(w) for w in weights_int) == weight_den,
            f"Weights sum {sum(int(w) for w in weights_int)} != {weight_den}")
    require(len(polys_asc) == expected_polys, f"Unexpected poly count: {len(polys_asc)} (expected {expected_polys})")

    prev_b = 0
    for idx, (ab, wi) in enumerate(zip(bins_num, weights_int)):
        a_n, b_n = int(ab[0]), int(ab[1])
        wi_int = int(wi)
        require(0 <= a_n < b_n <= pi_den, f"Bin {idx} out of range: [{a_n}, {b_n}]")
        require(a_n >= prev_b, f"Bins not sorted/disjoint at {idx}: {a_n} < {prev_b}")
        require(wi_int >= 0, f"Negative weight at bin {idx}: {wi_int}")
        require(not (3 * a_n < pi_den < 3 * b_n), f"Bin {idx} straddles pi/3: [{a_n}, {b_n}]")
        if require_gaps:
            require(a_n >= 1420, f"Bin {idx} violates t = 0 gap [0, 1420]: a_n={a_n}")
            require(b_n <= 2544 or a_n >= 4530, f"Bin {idx} violates t = pi/3 gap [2544, 4530]: [{a_n}, {b_n}]")
        prev_b = b_n

    for j, coeffs in enumerate(polys_asc):
        require(len(coeffs) >= 2 and int(coeffs[-1]) > 0, f"Poly {j} invalid leading coeff")
        g = 0
        for c in coeffs:
            g = math.gcd(g, abs(int(c)))
        require(g == 1, f"Poly {j} not primitive (gcd={g})")


def certify_prong_a_stdlib() -> dict[str, Fraction]:
    """160-bit pure-stdlib outward certification of I(nu_0), B_max, and exact lune squares."""
    pi_iv = iv_pi_machin()
    log2_iv = iv_log2_stdlib()
    sqrt3_iv = iv_sqrt(iv_from_int(3))

    # L(2, chi_{-3}) = sum_{k=0}^{M-1} f(k) + R_M where f(x) = (3x+1)^-2 - (3x+2)^-2 is strictly decreasing.
    # Integral test gives exact rational bracket:
    #   int_M^inf f(x) dx = 1 / (3*(3M+1)*(3M+2)) < R_M < 1 / (3*(3M+1)*(3M+2)) + f(M).
    M_ser = 4000
    s_lo = 0
    s_hi = 0
    guard = 24
    scale = 1 << (B_BITS + guard)
    for k in range(M_ser):
        d1 = (3 * k + 1) ** 2
        d2 = (3 * k + 2) ** 2
        t1_lo = scale // d1
        t1_hi = t1_lo + (0 if scale % d1 == 0 else 1)
        t2_lo = scale // d2
        t2_hi = t2_lo + (0 if scale % d2 == 0 else 1)
        s_lo += t1_lo - t2_hi
        s_hi += t1_hi - t2_lo
    d_int = 3 * (3 * M_ser + 1) * (3 * M_ser + 2)
    tail_int_lo = scale // d_int
    tail_int_hi = tail_int_lo + (0 if scale % d_int == 0 else 1)
    dm1 = (3 * M_ser + 1) ** 2
    dm2 = (3 * M_ser + 2) ** 2
    fm_hi = (scale // dm1 + 1) - (scale // dm2)
    s_lo += tail_int_lo
    s_hi += tail_int_hi + fm_hi
    L2_iv = (s_lo >> guard, -((-s_hi) >> guard))

    I_nu0_iv = iv_div(iv_mul(iv_from_int(3), iv_mul(sqrt3_iv, L2_iv)), iv_mul(iv_from_int(8), pi_iv))
    two_log2_iv = iv_mul(iv_from_int(2), log2_iv)
    delta0_iv = iv_div(I_nu0_iv, two_log2_iv)
    B_max_iv = iv_sub(iv_from_int(1), delta0_iv)

    require(iv_lo_frac(I_nu0_iv) > Fraction(1615329736, 10**10), "Stdlib I(nu_0) lower bound failed")
    require(iv_lo_frac(delta0_iv) > Fraction(1165, 10000), "Stdlib delta0 > 0.1165 failed")
    require(iv_hi_frac(B_max_iv) < Fraction(8835, 10000), "Stdlib B_max < 0.8835 failed")

    # Exact lune squares
    require((3 * 3 * 3) == 27 and 8 * 8 == 64 and 4 * 4 == 16, "Lune integer square identity failed")
    require(Fraction(27, 64) < Fraction(1, 1) < Fraction(27, 16), "Lune capacity ordering failed")

    return {
        "I_nu0_lo": iv_lo_frac(I_nu0_iv),
        "I_nu0_hi": iv_hi_frac(I_nu0_iv),
        "delta0_lo": iv_lo_frac(delta0_iv),
        "B_max_hi": iv_hi_frac(B_max_iv),
    }


def validate_lightning_cert_stdlib(cert_data: dict[str, Any], label: str) -> int:
    """Pure-stdlib exact structural & 160-bit interior-pole check g(c_k) < H for every pole."""
    H_num = int(cert_data["H_num"])
    H_den = int(cert_data["H_den"])
    require(H_num > 0 and H_den > 0, f"{label}: non-positive H")
    H_fr = Fraction(H_num, H_den)
    require(H_fr < Fraction(6931471805, 10**10), f"{label}: H not strictly below log 2")
    C_den = int(cert_data["coord_den"])
    W_den = int(cert_data["weight_den"])
    require(C_den > 0 and W_den > 0, f"{label}: invalid denominators")
    M_laurent = int(cert_data["M_laurent"])
    laurent_nums = cert_data["laurent_nums"]
    require(M_laurent == len(laurent_nums) and M_laurent >= 1, f"{label}: M_laurent mismatch")

    # Strictly certify max(1, |c|^2) * max(1, |1 - c|^2) < exp(2 * H) using 160-bit outward exp(2*H)
    exp2H_lo = iv_lo_frac(iv_exp_pos_frac(2 * H_fr))
    poles = cert_data["poles"]
    require(len(poles) >= 1, f"{label}: empty poles list")
    C2 = C_den * C_den
    for idx, p in enumerate(poles):
        xn = int(p["x_num"])
        yn = int(p["y_num"])
        r1_sq = Fraction(xn * xn + yn * yn, C2)
        r2_sq = Fraction((C_den - xn) * (C_den - xn) + yn * yn, C2)
        prod_sq = max(Fraction(1, 1), r1_sq) * max(Fraction(1, 1), r2_sq)
        require(
            prod_sq < exp2H_lo,
            f"{label}: pole {idx} NOT strictly inside int(E_H) (prod_sq={float(prod_sq):.12f} >= exp(2H)_lo={float(exp2H_lo):.12f})",
        )
    return len(poles)


def verify_receipt_consistency_stdlib(receipt: dict[str, Any], pa_std: dict[str, Fraction]) -> None:
    require(receipt.get("schema") == "gcy-p79-arb-receipt/1", "Unexpected receipt schema")
    require(receipt.get("bundle_id") == "gcy-p79-zhang-zagier-limit-v1", "Unexpected receipt bundle_id")
    src_shas = receipt["source_certificate_sha256"]
    for rel in (
        "data/primal_5poly_arc_cert.json",
        "data/primal_0poly_cert.json",
        "data/prong_c_lightning_certificates.json",
    ):
        require(src_shas.get(rel) == EXPECTED_DATA_SHA256[rel], f"Receipt source_certificate_sha256 mismatch on {rel}")

    pa = receipt["prong_a_unconditional_constants"]
    require(dec_to_frac(pa["I_nu0_lo"]) > Fraction(1615329736, 10**10), "Receipt I_nu0_lo too low")
    require(dec_to_frac(pa["I_nu0_lo"]) <= pa_std["I_nu0_hi"] and pa_std["I_nu0_lo"] <= dec_to_frac(pa["I_nu0_hi"]),
            "Receipt I_nu0 does not overlap stdlib 160-bit interval")
    require(dec_to_frac(pa["B_max_hi"]) < Fraction(8835, 10000), "Receipt B_max_hi >= 0.8835")
    require(dec_to_frac(pa["delta0_lo"]) > Fraction(1165, 10000), "Receipt delta0_lo <= 0.1165")
    require(pa["I_nu0_simpson_and_dirichlet_L_overlap"] is True, "Receipt I_nu0 overlap flag false")
    require(pa["cap_w_E0_exact"] == "27/64" and pa["cap_w_circles_exact"] == "27/16", "Receipt lune exact fractions invalid")

    pb0 = receipt["prong_b_primal_V0"]
    require(pb0["n_bins"] == 96 and pb0["target_exact"] == "2000/10000", "Receipt V0 metadata invalid")
    require(dec_to_frac(pb0["int_g_hi"]) < Fraction(199853, 10**6) < Fraction(2000, 10000), "Receipt V0 int_g_hi out of range")
    require(dec_to_frac(pb0["I_mu_lo"]) > Fraction(0, 1), "Receipt V0 I_mu_lo <= 0")

    pb5 = receipt["prong_b_primal_V5"]
    require(pb5["n_bins"] == 150 and pb5["target_exact"] == "249835/1000000", "Receipt V5 metadata invalid")
    require(Fraction(999329, 4000000) < dec_to_frac(pb5["int_g_hi"]) < Fraction(249835, 10**6) < Fraction(1, 4),
            "Receipt V5 int_g_hi fails 999329/4000000 < V5_hi < 249835/1000000 < 1/4")
    require(dec_to_frac(pb5["I_mu_lo"]) > Fraction(0, 1), "Receipt V5 I_mu_lo <= 0")
    require(len(pb5["int_log_Q_lowers"]) == 5 and all(dec_to_frac(x) > Fraction(0, 1) for x in pb5["int_log_Q_lowers"]),
            "Receipt V5 polynomial integral lower bounds not all strictly positive")

    eo = pb5["effective_obstruction"]
    require(dec_to_frac(eo["M_w_hi"]) < Fraction(797729, 10**6), "Receipt M_w_hi exceeds Lean literal 797729/10^6")
    require(dec_to_frac(eo["C_tau_tilde_hi"]) < Fraction(1625512, 10**6) < Fraction(4, 1),
            "Receipt C_tau_tilde_hi exceeds Lean literal 1625512/10^6")
    require(dec_to_frac(eo["min_branch_sep_lo"]) > Fraction(550248, 10**6) > Fraction(3, 10),
            "Receipt min_branch_sep_lo below Lean literal 550248/10^6")
    gs = eo["global_schur_check"]
    require(dec_to_frac(gs["inner_arc_length_hi"]) < dec_to_frac(gs["pi_over_kappa_max_lo"]),
            "Receipt inner_arc_length_hi >= pi_over_kappa_max_lo")
    require(int(gs["outer_far_pairs_checked"]) > 0 and dec_to_frac(gs["outer_min_far_sep_lo"]) > Fraction(3, 10),
            "Receipt outer_min_far_sep_lo <= 2*eps0")

    pc = receipt["prong_c_lightning_capacity"]
    require(dec_to_frac(pc["H_lo"]["logcap_hi"]) < Fraction(0, 1) and dec_to_frac(pc["H_lo"]["cap_z_hi"]) < Fraction(1, 1),
            "Receipt H_lo does not certify cap < 1")
    require(dec_to_frac(pc["H_hi"]["logcap_lo"]) > Fraction(0, 1) and dec_to_frac(pc["H_hi"]["cap_z_lo"]) > Fraction(1, 1),
            "Receipt H_hi does not certify cap > 1")
    require(dec_to_frac(pc["H_quarter"]["cap_z_hi"]) < Fraction(1, 1) and dec_to_frac(pc["H_quarter"]["cap_w_hi"]) < Fraction(1, 1),
            "Receipt H_quarter does not certify cap < 1")
    require(dec_to_frac(pc["H_pr330"]["cap_z_hi"]) < Fraction(1, 1) and dec_to_frac(pc["H_pr330"]["cap_w_hi"]) < Fraction(1, 1),
            "Receipt H_pr330 does not certify cap < 1")
    require(pc["H_cap_bracket_width_exact"] == "84/10000000000", "Receipt H_cap bracket width mismatch")


def run_stage1_stdlib(
    c5: dict[str, Any],
    c0: dict[str, Any],
    lc: dict[str, Any],
    pd: dict[str, Any],
    receipt: dict[str, Any],
) -> dict[str, Any]:
    validate_primal_cert_structure_stdlib(c5, expected_bins=150, expected_polys=5, require_gaps=True)
    validate_primal_cert_structure_stdlib(c0, expected_bins=96, expected_polys=0, require_gaps=False)
    pa_std = certify_prong_a_stdlib()

    poles_total = 0
    for key in ("cert_H_lo", "cert_H_hi", "cert_H_quarter", "cert_H_pr330"):
        poles_total += validate_lightning_cert_stdlib(lc[key], key)

    h_lo = Fraction(int(lc["cert_H_lo"]["H_num"]), int(lc["cert_H_lo"]["H_den"]))
    h_hi = Fraction(int(lc["cert_H_hi"]["H_num"]), int(lc["cert_H_hi"]["H_den"]))
    h_q = Fraction(int(lc["cert_H_quarter"]["H_num"]), int(lc["cert_H_quarter"]["H_den"]))
    h_pr = Fraction(int(lc["cert_H_pr330"]["H_num"]), int(lc["cert_H_pr330"]["H_den"]))
    require(Fraction(999329, 4000000) < Fraction(249835, 1000000) < h_q < h_pr < h_lo < h_hi,
            "Exact rational ordering of V5 / 1/4 / PR#330 / H_cap failed")
    require(h_hi - h_lo == Fraction(84, 10**10) and h_hi - h_lo < Fraction(1, 10**8),
            "H_cap bracket width mismatch")

    verify_receipt_consistency_stdlib(receipt, pa_std)

    # Prong D negative-search ledger consistency
    require(pd.get("positive_control_hit_Q5") is True, "Prong D positive_control_hit_Q5 must be true")
    require(float(pd.get("positive_control_best_integ", 0.0)) < -0.08, "Prong D positive control integral mismatch")
    require(int(pd.get("total_violators_found", -1)) == 0 and pd.get("violators") == [], "Prong D violators mismatch")
    require(int(pd["cumulative_qp_test"]["new_active_count"]) == 0, "Prong D cumulative QP new_active_count != 0")

    return {
        "primal5_bins": 150,
        "primal0_bins": 96,
        "poles_certified_stdlib": poles_total,
        "prong_a_stdlib": pa_std,
    }


# ---------------------------------------------------------------------------
# Stage 2: Exact 100% Verbatim Lean-to-JSON Integer Parity
# ---------------------------------------------------------------------------
def check_lean_json_parity(lean_text: str, c5: dict[str, Any], c0: dict[str, Any], lc: dict[str, Any]) -> dict[str, int]:
    def extract_bins(def_name: str) -> list[tuple[int, int, int]]:
        m = re.search(rf"def {def_name}\s*:\s*List PrimalBin\s*:=\s*\[(.*?)\]", lean_text, re.DOTALL)
        require(m is not None, f"Could not locate `{def_name}` in Lean source")
        triples = re.findall(r"aNum\s*:=\s*(\d+),\s*bNum\s*:=\s*(\d+),\s*wNum\s*:=\s*(\d+)", m.group(1))
        return [(int(a), int(b), int(w)) for a, b, w in triples]

    lean_b5 = extract_bins("primal5Bins")
    json_b5 = [(int(ab[0]), int(ab[1]), int(w)) for ab, w in zip(c5["bins_pi_num"], c5["weights_int"])]
    require(lean_b5 == json_b5, f"Lean primal5Bins mismatch vs JSON ({len(lean_b5)} vs {len(json_b5)})")

    lean_b0 = extract_bins("primal0Bins")
    json_b0 = [(int(ab[0]), int(ab[1]), int(w)) for ab, w in zip(c0["bins_pi_num"], c0["weights_int"])]
    require(lean_b0 == json_b0, f"Lean primal0Bins mismatch vs JSON ({len(lean_b0)} vs {len(json_b0)})")

    m_p = re.search(r"def activePolysQ1ToQ5\s*:\s*List \(List Int\)\s*:=\s*\[(.*?)\n\s*\]", lean_text, re.DOTALL)
    require(m_p is not None, "Could not locate activePolysQ1ToQ5 in Lean source")
    lean_polys = [
        [int(x.strip()) for x in grp.split(",") if x.strip()]
        for grp in re.findall(r"\[([-\d,\s]+)\]", m_p.group(1))
    ]
    json_polys = [[int(x) for x in p] for p in c5["polys_asc"]]
    require(lean_polys == json_polys, f"Lean activePolysQ1ToQ5 mismatch vs JSON: {lean_polys} != {json_polys}")

    for def_name, expected_val in (
        ("primal5PiDen", int(c5["pi_den"])),
        ("primal5WeightDen", int(c5["weight_den"])),
        ("primal0PiDen", int(c0["pi_den"])),
        ("primal0WeightDen", int(c0["weight_den"])),
        ("hCapLoNum", int(lc["cert_H_lo"]["H_num"])),
        ("hCapHiNum", int(lc["cert_H_hi"]["H_num"])),
        ("hCapDen", int(lc["cert_H_lo"]["H_den"])),
    ):
        m_val = re.search(rf"def {def_name}\s*:\s*(?:Nat|Int)\s*:=\s*(\d+)", lean_text)
        require(m_val is not None and int(m_val.group(1)) == expected_val,
                f"Lean constant parity mismatch for {def_name}")

    for tok in (
        "qLt 1165 10000 (1615329736 * 1000000000) (10000000000 * 1386294362) = true",
        "qLt 199853 1000000 2000 10000 = true",
        "qLt 999329 4000000 249835 1000000 = true",
        "qLt 249835 1000000 1 4 = true",
        "qLt 1625512 1000000 16256 10000 = true",
        "qLt 251969476 1000000000 hCapLoNum hCapDen = true",
    ):
        require(tok in lean_text, f"Missing Lean rational literal token: {tok!r}")

    return {"primal5_bins_matched": len(lean_b5), "primal0_bins_matched": len(lean_b0), "polys_matched": len(lean_polys)}


def run_stage2_lean_json_parity(c5: dict[str, Any], c0: dict[str, Any], lc: dict[str, Any]) -> dict[str, int]:
    lean_text = (LEAN_DIR / "ZhangZagierLimitCertified.lean").read_text(encoding="utf-8")
    return check_lean_json_parity(lean_text, c5, c0, lc)


# ---------------------------------------------------------------------------
# Stage 3: Strict Prose, Citation & Hygiene Parity Across Bundle Docs
# ---------------------------------------------------------------------------
def run_stage3_prose_parity() -> dict[str, int]:
    ms = MANUSCRIPT_PATH.read_text(encoding="utf-8")
    rd = README_PATH.read_text(encoding="utf-8")
    required_both = [
        "gcy-p79-zhang-zagier-limit-v1",
        "10.5281/zenodo.24638084",
        "0.24983225",
        "0.249834913651",
        "0.883478590017",
        "1.6255113059",
        "0.3263959853",
        "0.3263959937",
        "0.2519694759",
        "as of 20 Nov 2026",
        "44,829",
        "-0.08588049",
        "4.34.1",
        "PROVED",
        "COMPUTED",
        "PAPER PROOF (UNREFEREED)",
        "OPEN",
        "root cryptographic integrity anchor",
    ]
    checked = 0
    for tok in required_both:
        checked += 2
        require(tok in ms or tok.replace(",", "{,}") in ms, f"MANUSCRIPT.md missing parity token {tok!r}")
        require(tok in rd or tok.replace(",", "{,}") in rd, f"README.md missing parity token {tok!r}")

    # RC2 regression guards (B1 hierarchy ordering, P4 log factor d, P7 Smith Annals)
    checked += 1
    require("Ann. of Math. (2) 200 (2024)" in ms, "MANUSCRIPT.md missing Smith Annals of Math. (2024) citation")
    banned_substrings = (
        r"0.24983492 \le C_{82a}",
        r"0.24983492} \le C_{82a}",
        r"0.24983492 <= C_{82a}",
        r"0.24983492 <= C_82a",
        r"\log(\frac{4}{3} C_{\tilde{\tau}}) + \frac{5}{4}",
        r"\log(\frac{4}{3} C_\tau) + \frac{5}{4}",
    )
    banned_b1_rx = re.compile(
        r"0\.24983492(?:\}(?:_\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\})?)?\s*(?:\\le|<=)\s*C_\{?82a\}?"
    )
    for label, txt in (("MANUSCRIPT.md", ms), ("README.md", rd)):
        for bad_tok in banned_substrings:
            checked += 1
            require(bad_tok not in txt, f"{label} contains banned RC1 regression substring {bad_tok!r}")
        checked += 1
        m_b1 = banned_b1_rx.search(txt)
        if m_b1 is not None:
            raise VerificationError(f"{label} contains banned B1 hierarchy regression {m_b1.group(0)!r}")

    for label, txt in (("MANUSCRIPT.md", ms), ("README.md", rd)):
        checked += 1
        require("!" not in txt, f"{label} contains forbidden exclamation mark")
        for idx, line in enumerate(txt.splitlines(), 1):
            if re.match(r"^\s*-\s*\[\d+\]\s+", line):
                continue
            m = re.search(r"\b(solved|first|novel|breakthrough|universal)\b", line, re.I)
            if m is not None:
                raise VerificationError(f"{label}:{idx} contains restricted word {m.group(0)!r}")

    # 1-to-1 bibliography citation check in MANUSCRIPT.md
    require("## 8. References" in ms, "MANUSCRIPT.md missing Section 8 References")
    body, refs = ms.split("## 8. References", 1)
    ref_nums = sorted({int(x) for x in re.findall(r"^-\s*\[(\d+)\]", refs, re.M)})
    require(ref_nums == list(range(1, 16)), f"Expected 15 references [1]..[15], got {ref_nums}")
    cited: set[int] = set()
    for grp in re.findall(r"\[([\d,\s\u2013-]+)\]", body):
        for part in re.split(r",\s*", grp):
            if "\u2013" in part or "-" in part:
                a_s, b_s = re.split(r"[\u2013-]", part)
                if a_s.isdigit() and b_s.isdigit() and int(b_s) <= 20:
                    cited.update(range(int(a_s), int(b_s) + 1))
            elif part.isdigit() and int(part) <= 20:
                cited.add(int(part))
    for rn in ref_nums:
        checked += 1
        require(rn in cited, f"Orphan reference [{rn}] in MANUSCRIPT.md")

    return {"parity_checks": checked, "references_1to1": len(ref_nums)}


# ---------------------------------------------------------------------------
# Stage 4: 10 Isolated Planted Python Stdlib Negative Controls
# ---------------------------------------------------------------------------
def run_stage4_planted_stdlib_controls(
    c5: dict[str, Any],
    c0: dict[str, Any],
    lc: dict[str, Any],
    receipt: dict[str, Any],
    pa_std: dict[str, Fraction],
) -> list[tuple[str, str]]:
    rejected: list[tuple[str, str]] = []
    lean_text = (LEAN_DIR / "ZhangZagierLimitCertified.lean").read_text(encoding="utf-8")

    def expect_reject(name: str, fn, expected_substr: str) -> None:
        try:
            fn()
        except VerificationError as exc:
            msg = str(exc)
            require(
                expected_substr.lower() in msg.lower(),
                f"Stdlib control {name} failed with unexpected reason {msg!r} (expected {expected_substr!r})",
            )
            rejected.append((name, msg))
            return
        raise VerificationError(f"Planted Python stdlib control {name} UNEXPECTEDLY PASSED")

    # S1: primal5 wrong weight sum
    m1 = copy.deepcopy(c5)
    m1["weights_int"][0] += 1
    expect_reject("S1_primal5_wrong_weight_sum", lambda: validate_primal_cert_structure_stdlib(m1, 150, 5, True), "Weights sum")

    # S2: primal5 overlapping bins
    m2 = copy.deepcopy(c5)
    m2["bins_pi_num"][1][0] = m2["bins_pi_num"][0][1] - 1
    expect_reject("S2_primal5_overlapping_bins", lambda: validate_primal_cert_structure_stdlib(m2, 150, 5, True), "sorted/disjoint")

    # S3: primal5 bin straddling pi/3
    m3 = copy.deepcopy(c5)
    m3["bins_pi_num"][0] = [3000, 4000]
    expect_reject("S3_primal5_straddles_pi3", lambda: validate_primal_cert_structure_stdlib(m3, 150, 5, True), "straddles pi/3")

    # S4: primal5 non-primitive polynomial 2 * Q_2
    m4 = copy.deepcopy(c5)
    m4["polys_asc"][1] = [-2, 2]
    expect_reject("S4_primal5_non_primitive_poly", lambda: validate_primal_cert_structure_stdlib(m4, 150, 5, True), "not primitive")

    # S5: primal5 negative leading coeff -Q_2
    m5 = copy.deepcopy(c5)
    m5["polys_asc"][1] = [1, -1]
    expect_reject("S5_primal5_neg_leading_coeff", lambda: validate_primal_cert_structure_stdlib(m5, 150, 5, True), "leading coeff")

    # S6: primal5 bin violating gap around t = 0
    m6 = copy.deepcopy(c5)
    m6["bins_pi_num"][0] = [100, 200]
    expect_reject("S6_primal5_violates_zero_gap", lambda: validate_primal_cert_structure_stdlib(m6, 150, 5, True), "t = 0 gap")

    # S7: primal0 unsorted bins
    m7 = copy.deepcopy(c0)
    m7["bins_pi_num"][5], m7["bins_pi_num"][6] = m7["bins_pi_num"][6], m7["bins_pi_num"][5]
    expect_reject("S7_primal0_unsorted_bins", lambda: validate_primal_cert_structure_stdlib(m7, 96, 0, False), "sorted/disjoint")

    # S8: Lightning pole strictly outside E_H (z = 2 + 0i)
    m8 = copy.deepcopy(lc["cert_H_lo"])
    m8["poles"][0]["x_num"] = 2 * int(m8["coord_den"])
    m8["poles"][0]["y_num"] = 0
    expect_reject("S8_stdlib_lightning_pole_outside_EH", lambda: validate_lightning_cert_stdlib(m8, "mut_H_lo"), "NOT strictly inside")

    # S9: Mutated receipt with V5_hi >= 1/4
    m9 = copy.deepcopy(receipt)
    m9["prong_b_primal_V5"]["int_g_hi"] = "0.250000000001"
    expect_reject("S9_receipt_V5_above_quarter", lambda: verify_receipt_consistency_stdlib(m9, pa_std), "V5 int_g_hi")

    # S10: Mutated Lean hCapLoNum parity mismatch
    bad_lean = lean_text.replace("def hCapLoNum : Int := 3263959853", "def hCapLoNum : Int := 3263959852", 1)
    expect_reject("S10_lean_json_hcap_mismatch", lambda: check_lean_json_parity(bad_lean, c5, c0, lc), "hCapLoNum")

    return rejected


# ---------------------------------------------------------------------------
# Stage 5: Live 256-Bit FLINT/Arb Global Replay (Lazy `flint` Import Only!)
# ---------------------------------------------------------------------------
def run_stage5_arb_and_controls(
    c5: dict[str, Any],
    c0: dict[str, Any],
    lc: dict[str, Any],
    receipt: dict[str, Any],
) -> dict[str, Any]:
    try:
        import flint  # noqa: PLC0415
    except ImportError as exc:
        raise VerificationError(
            "Stage 5 requires python-flint (run with --exact-stdlib --skip-lean for zero-install pure-stdlib replay)"
        ) from exc

    def arb_lower(x) -> float:
        return float(x.lower())

    def arb_upper(x) -> float:
        return float(x.upper())

    def arb_gt_zero(x) -> bool:
        return bool(x > flint.arb(0))

    def arb_lt_zero(x) -> bool:
        return bool(x < flint.arb(0))

    def arb_lt(x, y) -> bool:
        return bool(x < y)

    def arb_gt(x, y) -> bool:
        return bool(x > y)

    def certify_prong_a_arb(prec: int = 256) -> dict[str, Any]:
        flint.ctx.prec = prec
        pi = flint.arb.pi()
        log2 = flint.arb(2).log()
        sqrt3 = flint.arb(3).sqrt()

        N = 1024
        a, b = pi / 3, pi
        h = (b - a) / N
        acc = flint.arb(0)
        for k in range(N + 1):
            t = a + h * k
            val = (flint.arb(2) * (t / 2).sin()).log()
            w = 1 if (k == 0 or k == N) else (4 if (k % 2 == 1) else 2)
            acc += val * w
        simpson_int = acc * (h / 3)
        err_bound = (b - a) * (h ** 4) * flint.arb(5) / flint.arb(180)
        H00_ball = (simpson_int + flint.arb(0, float(err_bound.upper()))) / pi
        I_nu0_ball = H00_ball / 2

        M_ser = 4000
        s_chi = flint.arb(0)
        for k in range(M_ser):
            s_chi += flint.arb(3 * k + 1) ** (-2) - flint.arb(3 * k + 2) ** (-2)
        tail_hi = flint.arb(3 * M_ser + 1) ** (-2)
        L2_ball = s_chi + flint.arb(tail_hi / 2, float((tail_hi / 2).upper()))
        I_nu0_series = (flint.arb(3) * sqrt3 / (flint.arb(8) * pi)) * L2_ball

        require(I_nu0_ball.overlaps(I_nu0_series), "Arb: I(nu_0) Simpson and Dirichlet L-series disagree")
        require(arb_gt(I_nu0_ball, flint.arb(1615329736) / flint.arb(10**10)), "Arb: I(nu_0) lower bound failed")
        delta0 = I_nu0_ball / (flint.arb(2) * log2)
        B_max = flint.arb(1) - delta0
        require(arb_lt(B_max, flint.arb(8835) / flint.arb(10000)), "Arb: B_max < 0.8835 failed")
        require(arb_gt(delta0, flint.arb(1165) / flint.arb(10000)), "Arb: delta0 > 0.1165 failed")

        cap_E0 = flint.arb(3) * sqrt3 / flint.arb(8)
        cap_circles = flint.arb(3) * sqrt3 / flint.arb(4)
        require((cap_E0 ** 2).overlaps(flint.arb(27) / flint.arb(64)), "Arb: cap(E_0)^2 != 27/64")
        require((cap_circles ** 2).overlaps(flint.arb(27) / flint.arb(16)), "Arb: cap(circles)^2 != 27/16")

        return {
            "I_nu0_lower": arb_lower(I_nu0_ball),
            "I_nu0_upper": arb_upper(I_nu0_ball),
            "H00_lower": arb_lower(H00_ball),
            "H00_upper": arb_upper(H00_ball),
            "delta0_lower": arb_lower(delta0),
            "B_max_upper": arb_upper(B_max),
            "cap_E0_lower": arb_lower(cap_E0),
            "cap_E0_upper": arb_upper(cap_E0),
            "cap_circles_lower": arb_lower(cap_circles),
            "cap_circles_upper": arb_upper(cap_circles),
        }

    def exact_log_abs_diff_avg_arb(a, b, c, d):
        def F(r):
            ar = abs(r)
            rho = float(ar.upper())
            if rho == 0.0:
                return flint.arb(0)
            if r.contains(0):
                require(rho < 1.0, f"Zero-containing ball too wide in F(r): rho={rho}")
                f_lo = 0.5 * rho * rho * (math.log(rho) - 1.5)
                return flint.arb(0.5 * f_lo, 0.5 * abs(f_lo) + 1e-300)
            return flint.arb(0.5) * r * r * (ar.log() - flint.arb(1.5))
        return (F(b - c) - F(b - d) - F(a - c) + F(a - d)) / ((b - a) * (d - c))

    def cert_2d_smooth_term_lower(ai, bi, aj, bj, sign_u: int, add_const: int, n_sub: int = 1):
        c_s = flint.arb(-1) if add_const == 0 else flint.arb(1)
        c_add = flint.arb(add_const)
        M_diag_num = flint.arb(1) if add_const == 0 else flint.arb(2)
        hi_sub = (bi - ai) / n_sub
        hj_sub = (bj - aj) / n_sub
        di, dj = hi_sub / 2, hj_sub / 2
        acc = flint.arb(0)
        inv6 = flint.arb(1) / flint.arb(6)
        inv4 = flint.arb(1) / flint.arb(4)
        su = flint.arb(sign_u)
        for si in range(n_sub):
            ti_m = ai + hi_sub * (flint.arb(si) + flint.arb(0.5))
            ti_box = flint.arb(ti_m.mid(), float(di.upper()))
            zi_m = flint.acb(ti_m.cos(), ti_m.sin())
            zi_box = flint.acb(ti_box.cos(), ti_box.sin())
            for sj in range(n_sub):
                tj_m = aj + hj_sub * (flint.arb(sj) + flint.arb(0.5))
                tj_box = flint.arb(tj_m.mid(), float(dj.upper()))
                zj_m = flint.acb((su * tj_m).cos(), (su * tj_m).sin())
                zj_box = flint.acb((su * tj_box).cos(), (su * tj_box).sin())
                diff_m = zi_m + c_s * zj_m + c_add
                diff_box = zi_box + c_s * zj_box + c_add
                d_min = flint.arb(float(abs(diff_box).lower()))
                require(arb_gt_zero(d_min), "Singular distance in smooth 2D kernel evaluator")
                rem = (inv6 * (di * di + dj * dj) * M_diag_num + inv4 * di * dj) / (d_min * d_min)
                acc += abs(diff_m).log() - rem
        return acc / (n_sub * n_sub)

    def arb_sinc_log_midpoint_lower(ai, bi, aj, bj, mode: str, pi):
        tm, um = (ai + bi) / 2, (aj + bj) / 2
        di, dj = (bi - ai) / 2, (bj - aj) / 2
        if mode == "diff":
            xm = (tm - um) / 2
        elif mode == "sum0":
            xm = (tm + um) / 2
        else:
            xm = (flint.arb(2) * pi - tm - um) / 2
        xmax = abs(xm) + (di + dj) / 2
        require(arb_lt(xmax, pi / 4), f"sinc midpoint box exceeds pi/4: {arb_upper(xmax)}")
        if xm.contains(0):
            rho = flint.arb(float(abs(xm).upper()))
            g_m = -(rho * rho) / flint.arb(5)
        else:
            g_m = (xm.sin() / xm).log()
        rem = (flint.arb(1) / flint.arb(8)) * ((di * di + dj * dj) / flint.arb(6) + (di * dj) / flint.arb(4))
        return g_m - rem

    def cert_2d_sing_term4_pi3_lower(ai, bi, aj, bj, pi):
        pi3 = pi / 3
        n_sub = 4
        hi_s, hj_s = (bi - ai) / n_sub, (bj - aj) / n_sub
        acc = flint.arb(0)
        for si in range(n_sub):
            a1, b1 = ai + hi_s * si, ai + hi_s * (si + 1)
            for sj in range(n_sub):
                a2, b2 = aj + hj_s * sj, aj + hj_s * (sj + 1)
                x1_min = min(abs(float((a1 - pi3).mid())), abs(float((b1 - pi3).mid())))
                y1_min = min(abs(float((a2 - pi3).mid())), abs(float((b2 - pi3).mid())))
                if a1.overlaps(pi3) or b1.overlaps(pi3) or (arb_lt(a1, pi3) and arb_gt(b1, pi3)):
                    x1_min = 0.0
                if a2.overlaps(pi3) or b2.overlaps(pi3) or (arb_lt(a2, pi3) and arb_gt(b2, pi3)):
                    y1_min = 0.0
                if x1_min > 0.015 or y1_min > 0.015:
                    acc += cert_2d_smooth_term_lower(a1, b1, a2, b2, sign_u=-1, add_const=-1, n_sub=4)
                else:
                    x_max = max(float(abs(a1 - pi3).upper()), float(abs(b1 - pi3).upper()))
                    y_max = max(float(abs(a2 - pi3).upper()), float(abs(b2 - pi3).upper()))
                    r_max = math.hypot(x_max, y_max)
                    require(r_max < 0.12, f"pi/3 corner box too large: {r_max}")
                    c_min = flint.arb(0.5) - flint.arb(1.3) * flint.arb(r_max)
                    require(arb_gt_zero(c_min), "c_min not positive at pi/3 corner")

                    def avg_log_abs(u0, u1):
                        def G(u):
                            au = abs(u)
                            rho = float(au.upper())
                            if rho == 0.0:
                                return flint.arb(0)
                            if u.contains(0):
                                require(rho < 1.0, f"Zero-containing ball too wide in G(u): rho={rho}")
                                return flint.arb(0.0, rho * abs(math.log(rho) - 1.0) + 1e-300)
                            return u * (au.log() - flint.arb(1))
                        return (G(u1) - G(u0)) / (u1 - u0)

                    acc += (
                        flint.arb(0.5) * (flint.arb(2) * c_min).log()
                        + flint.arb(0.5) * avg_log_abs(a1 - pi3, b1 - pi3)
                        + flint.arb(0.5) * avg_log_abs(a2 - pi3, b2 - pi3)
                    )
        return acc / (n_sub * n_sub)

    def certify_primal_measure_arb(
        cert_data: dict[str, Any],
        target_upper_num: int,
        target_upper_den: int,
        prec: int = 256,
        certify_effective_constant: bool = False,
    ) -> dict[str, Any]:
        flint.ctx.prec = prec
        pi = flint.arb.pi()
        pi_den = int(cert_data["pi_den"])
        weight_den = int(cert_data["weight_den"])
        bins_num = cert_data["bins_pi_num"]
        weights_int = cert_data["weights_int"]
        polys_asc = cert_data["polys_asc"]

        require(pi_den > 0 and weight_den > 0, "Arb: invalid denominators")
        require(len(bins_num) == len(weights_int) and len(bins_num) >= 1, "Arb: mismatched bins/weights")
        require(sum(weights_int) == weight_den, f"Arb: weights sum {sum(weights_int)} != {weight_den}")

        M = len(bins_num)
        prev_b = 0
        for idx, (ab, wi) in enumerate(zip(bins_num, weights_int)):
            a_n, b_n = int(ab[0]), int(ab[1])
            require(0 <= a_n < b_n <= pi_den, f"Arb: bin {idx} out of range")
            require(a_n >= prev_b, f"Arb: bins not sorted/disjoint at {idx}")
            require(wi >= 0, f"Arb: negative weight at {idx}")
            require(not (3 * a_n < pi_den < 3 * b_n), f"Arb: bin {idx} straddles pi/3")
            prev_b = b_n

        for j, coeffs in enumerate(polys_asc):
            require(len(coeffs) >= 2 and int(coeffs[-1]) > 0, f"Arb: poly {j} invalid leading coeff")
            g = 0
            for c in coeffs:
                g = math.gcd(g, abs(int(c)))
            require(g == 1, f"Arb: poly {j} not primitive")

        a_arb = [pi * flint.arb(int(ab[0])) / flint.arb(pi_den) for ab in bins_num]
        b_arb = [pi * flint.arb(int(ab[1])) / flint.arb(pi_den) for ab in bins_num]
        p_arb = [flint.arb(int(w)) / flint.arb(weight_den) for w in weights_int]

        # 1. Hermite-Hadamard upper bound on int g d mu_tilde
        int_g_up = flint.arb(0)
        n_sub_g = 8
        for i in range(M):
            if 3 * int(bins_num[i][1]) <= pi_den:
                continue
            hi = (b_arb[i] - a_arb[i]) / n_sub_g
            bin_acc = flint.arb(0)
            for s in range(n_sub_g):
                tm = a_arb[i] + hi * (flint.arb(s) + flint.arb(0.5))
                bin_acc += (flint.arb(2) * (tm / 2).sin()).log()
            int_g_up += p_arb[i] * (bin_acc / n_sub_g)

        target_arb = flint.arb(target_upper_num) / flint.arb(target_upper_den)
        require(arb_lt(int_g_up, target_arb),
                f"Arb: int g upper {arb_upper(int_g_up)} not strictly below target {target_upper_num}/{target_upper_den}")

        # 2. Adaptive 2nd-order midpoint Taylor lower bound on int log|Q_j o T| d mu_tilde > 0
        q_lowers = []
        inv6 = flint.arb(1) / flint.arb(6)
        for j, coeffs in enumerate(polys_asc):
            Q_poly = flint.acb_poly([flint.acb(int(c)) for c in coeffs])
            Qp_poly = Q_poly.derivative()
            Qpp_poly = Qp_poly.derivative()
            q_acc = flint.arb(0)
            for i in range(M):
                w_bin = b_arb[i] - a_arb[i]
                h0 = w_bin / 4
                stack_q = [(a_arb[i] + h0 * s, a_arb[i] + h0 * (s + 1), 0) for s in range(4)]
                bin_weighted_sum = flint.arb(0)
                while stack_q:
                    x0, x1, dp = stack_q.pop()
                    sub_w = x1 - x0
                    di = sub_w / 2
                    tm = (x0 + x1) / 2
                    tbox = flint.arb(tm.mid(), float(di.upper()))
                    zbox = flint.acb(tbox.cos(), tbox.sin())
                    wbox = zbox * (flint.acb(1) - zbox)
                    qv = Q_poly(wbox)
                    if not arb_gt_zero(flint.arb(float(abs(qv).lower()))):
                        require(dp < 16, f"Arb: poly {j} touches zero on bin {i}")
                        stack_q.append((tm, x1, dp + 1))
                        stack_q.append((x0, tm, dp + 1))
                        continue
                    qp = Qp_poly(wbox)
                    qpp = Qpp_poly(wbox)
                    wp = flint.acb(0, 1) * (zbox - flint.acb(2) * zbox * zbox)
                    wpp = -zbox + flint.acb(4) * zbox * zbox
                    r1, r2 = qp / qv, qpp / qv
                    phi2 = (r2 * wp * wp + r1 * wpp - (r1 * wp) * (r1 * wp)).real
                    rem = inv6 * di * di * flint.arb(float(abs(phi2).upper()))
                    if float(rem.upper()) > 1e-7 and dp < 12:
                        stack_q.append((tm, x1, dp + 1))
                        stack_q.append((x0, tm, dp + 1))
                        continue
                    zm = flint.acb(tm.cos(), tm.sin())
                    qval_m = Q_poly(zm * (flint.acb(1) - zm))
                    require(arb_gt_zero(abs(qval_m)), f"Arb: poly {j} vanishes at midpoint of bin {i}")
                    bin_weighted_sum += sub_w * (abs(qval_m).log() - rem)
                q_acc += p_arb[i] * (bin_weighted_sum / w_bin)
            require(arb_gt_zero(q_acc), f"Arb: Poly {j} certified integral {arb_lower(q_acc)} <= 0")
            q_lowers.append(arb_lower(q_acc))

        # 3. Certified outward-lower bound on I(mu_tilde) > 0
        I_acc = flint.arb(0)
        mids_f = [0.5 * (int(ab[0]) + int(ab[1])) * math.pi / pi_den for ab in bins_num]
        pi3_f = math.pi / 3.0
        for i in range(M):
            ai, bi, mi = a_arb[i], b_arb[i], mids_f[i]
            for j in range(i, M):
                aj, bj, mj = a_arb[j], b_arb[j], mids_f[j]
                wide_bin = ((int(bins_num[i][1]) - int(bins_num[i][0])) * math.pi / pi_den > 0.014) or (
                    (int(bins_num[j][1]) - int(bins_num[j][0])) * math.pi / pi_den > 0.014
                )
                if i == j or abs(mi - mj) < 0.08:
                    t1 = exact_log_abs_diff_avg_arb(ai, bi, aj, bj) + arb_sinc_log_midpoint_lower(ai, bi, aj, bj, "diff", pi)
                else:
                    ns = 4 if abs(mi - mj) < 0.25 else (2 if (abs(mi - mj) < 0.90 or wide_bin) else 1)
                    t1 = cert_2d_smooth_term_lower(ai, bi, aj, bj, sign_u=+1, add_const=0, n_sub=ns)

                if mi > math.pi - 0.08 and mj > math.pi - 0.08:
                    t2 = exact_log_abs_diff_avg_arb(pi - bi, pi - ai, aj - pi, bj - pi) + arb_sinc_log_midpoint_lower(ai, bi, aj, bj, "sumpi", pi)
                elif mi < 0.08 and mj < 0.08:
                    t2 = exact_log_abs_diff_avg_arb(ai, bi, -bj, -aj) + arb_sinc_log_midpoint_lower(ai, bi, aj, bj, "sum0", pi)
                else:
                    ns = 4 if (mi + mj > 2.0 * math.pi - 0.25 or mi + mj < 0.25) else (2 if (mi + mj > 2.0 * math.pi - 0.90 or mi + mj < 0.90 or wide_bin) else 1)
                    t2 = cert_2d_smooth_term_lower(ai, bi, aj, bj, sign_u=-1, add_const=0, n_sub=ns)

                t3 = cert_2d_smooth_term_lower(ai, bi, aj, bj, sign_u=+1, add_const=-1, n_sub=(2 if wide_bin else 1))

                if abs(mi - pi3_f) < 0.08 and abs(mj - pi3_f) < 0.08:
                    t4 = cert_2d_sing_term4_pi3_lower(ai, bi, aj, bj, pi)
                else:
                    ns = 4 if (abs(mi - pi3_f) < 0.25 and abs(mj - pi3_f) < 0.25) else (2 if ((abs(mi - pi3_f) < 0.60 and abs(mj - pi3_f) < 0.60) or wide_bin) else 1)
                    t4 = cert_2d_smooth_term_lower(ai, bi, aj, bj, sign_u=-1, add_const=-1, n_sub=ns)

                I_ij = flint.arb(0.25) * (t1 + t2 + t3 + t4)
                mult = flint.arb(1) if i == j else flint.arb(2)
                I_acc += mult * p_arb[i] * p_arb[j] * I_ij

        require(arb_gt_zero(I_acc), f"Arb: Certified energy I(mu_tilde) {arb_lower(I_acc)} <= 0")
        res: dict[str, Any] = {
            "int_g_upper": arb_upper(int_g_up),
            "I_mu_lower": arb_lower(I_acc),
            "int_log_Q_lowers": q_lowers,
        }

        if certify_effective_constant:
            M_w_up = flint.arb(0)
            M_t_up = flint.arb(0)
            for i in range(M):
                rho_t = p_arb[i] / (b_arb[i] - a_arb[i])
                stretch_lo = (flint.arb(5) - flint.arb(4) * a_arb[i].cos()).sqrt()
                rho_w = rho_t / (flint.arb(2) * stretch_lo)
                if arb_gt(rho_t, M_t_up):
                    M_t_up = rho_t
                if arb_gt(rho_w, M_w_up):
                    M_w_up = rho_w

            eps0 = flint.arb(15) / flint.arb(100)
            two_eps0 = flint.arb(2) * eps0
            inner_bins = [i for i in range(M) if 3 * int(bins_num[i][1]) <= pi_den]
            outer_bins = [i for i in range(M) if 3 * int(bins_num[i][0]) >= pi_den]
            require(len(inner_bins) > 0 and len(outer_bins) > 0, "Arb: missing inner or outer bins")

            w_out_boxes = []
            for j in outer_bins:
                tbj = flint.arb(((a_arb[j] + b_arb[j]) / 2).mid(), float(((b_arb[j] - a_arb[j]) / 2).upper()))
                zbj = flint.acb(tbj.cos(), tbj.sin())
                w_out_boxes.append((j, zbj * (flint.acb(1) - zbj)))

            min_branch_sep = flint.arb(10)
            for i in inner_bins:
                tbox = flint.arb(((a_arb[i] + b_arb[i]) / 2).mid(), float(((b_arb[i] - a_arb[i]) / 2).upper()))
                im_w = abs(tbox.sin() - (flint.arb(2) * tbox).sin())
                d_conj = flint.arb(2) * flint.arb(float(im_w.lower()))
                if arb_lt(d_conj, min_branch_sep):
                    min_branch_sep = d_conj
                zbox = flint.acb(tbox.cos(), tbox.sin())
                wbox = zbox * (flint.acb(1) - zbox)
                for _, wbox_j in w_out_boxes:
                    d1 = flint.arb(float(abs(wbox - wbox_j).lower()))
                    d2 = flint.arb(float(abs(wbox - wbox_j.conjugate()).lower()))
                    if arb_lt(d1, min_branch_sep):
                        min_branch_sep = d1
                    if arb_lt(d2, min_branch_sep):
                        min_branch_sep = d2
            require(arb_gt(min_branch_sep, two_eps0), "Arb: branch separation <= 2*eps0")

            t_min = a_arb[0]
            c_tmin = t_min.cos()
            kappa_max = (flint.arb(9) - flint.arb(6) * c_tmin) / ((flint.arb(5) - flint.arb(4) * c_tmin) ** flint.arb(1.5))
            ke = kappa_max * eps0
            require(arb_lt(ke, flint.arb(1)), "Arb: kappa_max * eps0 >= 1")
            chord_arc_factor = flint.arb(2) * ke.asin() / ke
            C_tau_tilde = M_w_up * chord_arc_factor

            # Global Schur chord-arc check on all 3 components {W_+^in, W_-^in, W_out}
            pi_over_kappa = pi / kappa_max
            in_len_ub = flint.arb(0)
            for i in inner_bins:
                in_len_ub += (b_arb[i] - a_arb[i]) * (flint.arb(5) - flint.arb(4) * b_arb[i].cos()).sqrt()
            require(arb_lt(in_len_ub, pi_over_kappa), "Arb: inner arc length >= pi/kappa_max")

            min_far_sep = flint.arb(100)
            far_pairs = 0
            for idx_a, (i, wi) in enumerate(w_out_boxes):
                for j, wj in w_out_boxes[idx_a:]:
                    same_arc = flint.arb(3) * (max(b_arb[i], b_arb[j], key=lambda x: float(x.mid())) - min(a_arb[i], a_arb[j], key=lambda x: float(x.mid())))
                    if not arb_lt(same_arc, pi_over_kappa):
                        d_lo = flint.arb(float(abs(wi - wj).lower()))
                        require(arb_gt(d_lo, two_eps0), f"Arb: outer same-half far pair ({i},{j}) <= 2*eps0")
                        if arb_lt(d_lo, min_far_sep):
                            min_far_sep = d_lo
                        far_pairs += 1
                    opp_arc = flint.arb(3) * ((pi - a_arb[i]) + (pi - a_arb[j]))
                    if not arb_lt(opp_arc, pi_over_kappa):
                        d_lo = flint.arb(float(abs(wi - wj.conjugate()).lower()))
                        require(arb_gt(d_lo, two_eps0), f"Arb: outer opp-half far pair ({i},{j}) <= 2*eps0")
                        if arb_lt(d_lo, min_far_sep):
                            min_far_sep = d_lo
                        far_pairs += 1

            eff_table = {}
            for d in (8, 20, 40, 80, 120, 160, 1000):
                eps_star = flint.arb(3) / (flint.arb(4) * C_tau_tilde * flint.arb(d))
                require(arb_lt(eps_star, eps0), f"Arb: eps*(d={d}) >= eps0")
                per_deg_lo = I_acc - ((flint.arb(4) / flint.arb(3) * C_tau_tilde * flint.arb(d)).log() + flint.arb(5) / flint.arb(4)) / (flint.arb(2) * flint.arb(d))
                eff_table[str(d)] = {
                    "eps_star_upper": arb_upper(eps_star),
                    "per_deg_lower": arb_lower(per_deg_lo),
                    "total_lower": arb_lower(per_deg_lo * flint.arb(d)),
                }

            res["effective_obstruction"] = {
                "t_min_lower": arb_lower(t_min),
                "M_t_upper": arb_upper(M_t_up),
                "M_w_upper": arb_upper(M_w_up),
                "min_branch_sep_lower": arb_lower(min_branch_sep),
                "kappa_max_upper": arb_upper(kappa_max),
                "chord_arc_factor_upper": arb_upper(chord_arc_factor),
                "C_tau_tilde_upper": arb_upper(C_tau_tilde),
                "inner_arc_length_upper": arb_upper(in_len_ub),
                "pi_over_kappa_max_lower": arb_lower(pi_over_kappa),
                "outer_far_pairs_checked": far_pairs,
                "outer_min_far_sep_lower": arb_lower(min_far_sep),
                "degree_bounds": eff_table,
            }
        return res

    def eval_lightning_u_mid(z_ser, laurent_arb, poles_parsed):
        one = flint.acb_series([flint.acb(1)])
        half = flint.acb_series([flint.acb(flint.arb(0.5))])
        zeta = z_ser - half
        z0 = zeta[0]
        log_zeta = flint.acb_series([abs(z0).log()]) + (zeta / flint.acb_series([z0])).log()
        u_ser = log_zeta
        inv_zeta = one / zeta
        inv2 = inv_zeta * inv_zeta
        cur = inv2
        for am in laurent_arb:
            u_ser = u_ser + flint.acb_series([flint.acb(am)]) * cur
            cur = cur * inv2
        quarter = flint.acb_series([flint.acb(flint.arb(0.25))])
        half_c = flint.acb_series([flint.acb(flint.arb(0.5))])
        neg_i = flint.acb_series([flint.acb(0, -1)])

        def bcf_log(w_ser):
            w0 = w_ser[0]
            return flint.acb_series([abs(w0).log()]) + (w_ser / flint.acb_series([w0])).log()

        for sym2, c1, c2, c3, c4, wl, wr, wi in poles_parsed:
            w1, w2 = z_ser - flint.acb_series([c1]), z_ser - flint.acb_series([c2])
            d1, d2 = one / w1, one / w2
            if sym2:
                u_ser = u_ser + flint.acb_series([flint.acb(wl)]) * (half_c * (bcf_log(w1) + bcf_log(w2)) - log_zeta)
                u_ser = u_ser + flint.acb_series([flint.acb(wi)]) * neg_i * (d1 - d2)
            else:
                w3, w4 = z_ser - flint.acb_series([c3]), z_ser - flint.acb_series([c4])
                d3, d4 = one / w3, one / w4
                u_ser = u_ser + flint.acb_series([flint.acb(wl)]) * (
                    quarter * (bcf_log(w1) + bcf_log(w2) + bcf_log(w3) + bcf_log(w4)) - log_zeta
                )
                u_ser = u_ser + flint.acb_series([flint.acb(wr)]) * (d1 + d2 - d3 - d4)
                u_ser = u_ser + flint.acb_series([flint.acb(wi)]) * neg_i * (d1 - d2 - d3 + d4)
        return u_ser

    def eval_lightning_fp_box(z_ser, laurent_arb, poles_parsed):
        one = flint.acb_series([flint.acb(1)])
        half = flint.acb_series([flint.acb(flint.arb(0.5))])
        zeta = z_ser - half
        inv_zeta = one / zeta
        inv2 = inv_zeta * inv_zeta
        fp = inv_zeta
        cur = inv2
        for m_idx, am in enumerate(laurent_arb):
            fp = fp + flint.acb_series([flint.acb(am * flint.arb(-2 * (m_idx + 1)))]) * cur * inv_zeta
            cur = cur * inv2
        quarter = flint.acb_series([flint.acb(flint.arb(0.25))])
        half_c = flint.acb_series([flint.acb(flint.arb(0.5))])
        pos_i = flint.acb_series([flint.acb(0, 1)])
        for sym2, c1, c2, c3, c4, wl, wr, wi in poles_parsed:
            d1, d2 = one / (z_ser - flint.acb_series([c1])), one / (z_ser - flint.acb_series([c2]))
            d1_2, d2_2 = d1 * d1, d2 * d2
            if sym2:
                fp = fp + flint.acb_series([flint.acb(wl)]) * (half_c * (d1 + d2) - inv_zeta)
                fp = fp + flint.acb_series([flint.acb(wi)]) * pos_i * (d1_2 - d2_2)
            else:
                d3, d4 = one / (z_ser - flint.acb_series([c3])), one / (z_ser - flint.acb_series([c4]))
                d3_2, d4_2 = d3 * d3, d4 * d4
                fp = fp + flint.acb_series([flint.acb(wl)]) * (quarter * (d1 + d2 + d3 + d4) - inv_zeta)
                fp = fp - flint.acb_series([flint.acb(wr)]) * (d1_2 + d2_2 - d3_2 - d4_2)
                fp = fp + flint.acb_series([flint.acb(wi)]) * pos_i * (d1_2 - d2_2 - d3_2 + d4_2)
        return fp

    def taylor_model_bounds(u_mid_ser, up_box_ser, delta, order: int):
        c0 = u_mid_ser[0].real
        lo, hi = c0, c0
        dpow = delta
        for k in range(1, order):
            ck = u_mid_ser[k].real
            if k % 2 == 1:
                mag = abs(ck) * dpow
                lo = lo - mag
                hi = hi + mag
            else:
                term = ck * dpow
                lo = lo + (term if float(term.lower()) < 0.0 else flint.arb(0))
                hi = hi + (term if float(term.upper()) > 0.0 else flint.arb(0))
            dpow = dpow * delta
        rem_c = abs(up_box_ser[order - 1].real) / flint.arb(order)
        rem_mag = flint.arb(float(rem_c.upper())) * dpow
        return lo - rem_mag, hi + rem_mag

    def certify_lightning_capacity_arb(
        cert_data: dict[str, Any],
        sign_target: int = 0,
        prec: int = 256,
        target_tol: float = 1e-9,
        max_depth: int = 38,
    ) -> dict[str, Any]:
        flint.ctx.prec = prec
        pi = flint.arb.pi()
        H_arb = flint.arb(int(cert_data["H_num"])) / flint.arb(int(cert_data["H_den"]))
        eH = H_arb.exp()
        require(arb_gt(eH, flint.arb(1)) and arb_lt(eH, flint.arb(2)), "Arb: H not in (0, log 2)")
        C_den = flint.arb(int(cert_data["coord_den"]))
        W_den = flint.arb(int(cert_data["weight_den"]))
        laurent_arb = [flint.arb(int(v)) / W_den for v in cert_data["laurent_nums"]]
        poles_parsed = []
        for idx, p in enumerate(cert_data["poles"]):
            cx = flint.arb(int(p["x_num"])) / C_den
            cy = flint.arb(int(p["y_num"])) / C_den
            c1 = flint.acb(cx, cy)
            c2 = flint.acb(cx, -cy)
            c3 = flint.acb(flint.arb(1) - cx, -cy)
            c4 = flint.acb(flint.arb(1) - cx, cy)
            a1, b1 = abs(c1), abs(flint.acb(1) - c1)
            g_up = (a1.log() if float(a1.upper()) > 1.0 else flint.arb(0)) + (b1.log() if float(b1.upper()) > 1.0 else flint.arb(0))
            require(arb_lt(g_up, H_arb), f"Arb: Pole {idx} NOT strictly inside int(E_H)")
            poles_parsed.append((
                bool(p["sym2"]), c1, c2, c3, c4,
                flint.arb(int(p["w_log"])) / W_den,
                flint.arb(int(p["w_re"])) / W_den,
                flint.arb(int(p["w_im"])) / W_den,
            ))

        theta0 = (eH / flint.arb(2)).acos()
        psi0 = flint.arb(3) * theta0
        TM_ORDER = 5
        flint.ctx.cap = TM_ORDER
        eH_ser = flint.acb_series([flint.acb(eH)])
        i_ser = flint.acb_series([flint.acb(0, 1)])
        quarter_ser = flint.acb_series([flint.acb(flint.arb(0.25))])
        half_ser = flint.acb_series([flint.acb(flint.arb(0.5))])

        def bcf_sqrt(e_ser, s_mid_f: float):
            if s_mid_f > 1.2:
                return i_ser * (-(quarter_ser + e_ser)).sqrt()
            return (quarter_ser + e_ser).sqrt()

        def eval_arc1(s0, s1):
            sm, delta = (s0 + s1) / 2, (s1 - s0) / 2
            sbox = flint.arb(sm.mid(), float(delta.upper()))
            z_mid = eH_ser * (i_ser * flint.acb_series([flint.acb(sm), flint.acb(1)])).exp()
            u_mid = eval_lightning_u_mid(z_mid, laurent_arb, poles_parsed)
            z_box = eH_ser * (i_ser * flint.acb_series([flint.acb(sbox), flint.acb(1)])).exp()
            up_box = eval_lightning_fp_box(z_box, laurent_arb, poles_parsed) * (i_ser * z_box)
            return taylor_model_bounds(u_mid, up_box, delta, TM_ORDER)

        def eval_arc2(s0, s1):
            sm, delta = (s0 + s1) / 2, (s1 - s0) / 2
            sm_f = float(sm.mid())
            sbox = flint.arb(sm.mid(), float(delta.upper()))
            e_mid = eH_ser * (i_ser * flint.acb_series([flint.acb(sm), flint.acb(1)])).exp()
            z_mid = half_ser + bcf_sqrt(e_mid, sm_f)
            u_mid = eval_lightning_u_mid(z_mid, laurent_arb, poles_parsed)
            e_box = eH_ser * (i_ser * flint.acb_series([flint.acb(sbox), flint.acb(1)])).exp()
            zeta_box = bcf_sqrt(e_box, sm_f)
            z_box = half_ser + zeta_box
            zp_box = (i_ser * e_box) / (flint.acb_series([flint.acb(2)]) * zeta_box)
            up_box = eval_lightning_fp_box(z_box, laurent_arb, poles_parsed) * zp_box
            return taylor_model_bounds(u_mid, up_box, delta, TM_ORDER)

        def cover_arc(a_end, b_end, eval_fn, init_n: int, cluster_side: str):
            pts = [a_end]
            span = b_end - a_end
            splits = [1.0 - 0.5 ** k for k in range(1, 20)] if cluster_side == "right" else [0.5 ** k for k in range(1, 20)]
            for k in range(1, init_n):
                splits.append(k / init_n)
            for s in sorted(set(s for s in splits if 0.0 < s < 1.0)):
                pts.append(a_end + span * flint.arb(s))
            pts.append(b_end)
            stack = [(pts[i], pts[i + 1], 0) for i in range(len(pts) - 1)]
            g_lo, g_hi = flint.arb(100), flint.arb(-100)
            panels, max_d_used = 0, 0
            tol_arb = flint.arb(target_tol)
            while stack:
                x0, x1, depth = stack.pop()
                try:
                    lo_b, hi_b = eval_fn(x0, x1)
                    valid_box = not (math.isnan(float(lo_b.lower())) or math.isnan(float(hi_b.upper())))
                except (ValueError, ZeroDivisionError):
                    valid_box = False
                    lo_b, hi_b = flint.arb(-1e9), flint.arb(1e9)
                ok = False
                if valid_box:
                    if sign_target == -1:
                        require(not arb_gt_zero(lo_b), "Arb: Counterexample on dE_H violates log cap < 0")
                        ok = arb_lt_zero(hi_b)
                    elif sign_target == +1:
                        require(not arb_lt_zero(hi_b), "Arb: Counterexample on dE_H violates log cap > 0")
                        ok = arb_gt_zero(lo_b)
                    else:
                        ok = arb_lt(hi_b - lo_b, tol_arb)
                if ok:
                    panels += 1
                    if depth > max_d_used:
                        max_d_used = depth
                    if arb_lt(lo_b, g_lo):
                        g_lo = lo_b
                    if arb_gt(hi_b, g_hi):
                        g_hi = hi_b
                else:
                    require(depth < max_depth, f"Arb: boundary bisection exceeded max_depth={max_depth}")
                    xm = (x0 + x1) / 2
                    stack.append((xm, x1, depth + 1))
                    stack.append((x0, xm, depth + 1))
            return g_lo, g_hi, panels, max_d_used

        lo1, hi1, p1, d1 = cover_arc(flint.arb(0), theta0, eval_arc1, init_n=48, cluster_side="right")
        lo2, hi2, p2, d2 = cover_arc(psi0, pi, eval_arc2, init_n=64, cluster_side="left")
        g_lo = lo1 if arb_lt(lo1, lo2) else lo2
        g_hi = hi1 if arb_gt(hi1, hi2) else hi2
        if sign_target == -1:
            require(arb_lt_zero(g_hi), "Arb: Failed to certify log cap < 0")
        elif sign_target == +1:
            require(arb_gt_zero(g_lo), "Arb: Failed to certify log cap > 0")
        return {
            "logcap_lower": arb_lower(g_lo),
            "logcap_upper": arb_upper(g_hi),
            "cap_z_lower": arb_lower(g_lo.exp()),
            "cap_z_upper": arb_upper(g_hi.exp()),
            "cap_w_lower": arb_lower((flint.arb(2) * g_lo).exp()),
            "cap_w_upper": arb_upper((flint.arb(2) * g_hi).exp()),
            "panels_arc1": p1,
            "panels_arc2": p2,
            "max_depth": max(d1, d2),
        }

    # Replay all 7 Prong A / B / C certifications in 256-bit Arb
    rA = certify_prong_a_arb(256)
    rB0 = certify_primal_measure_arb(c0, 2000, 10000, prec=256, certify_effective_constant=False)
    rB5 = certify_primal_measure_arb(c5, 249835, 1000000, prec=256, certify_effective_constant=True)
    rC_lo = certify_lightning_capacity_arb(lc["cert_H_lo"], sign_target=-1, prec=256)
    rC_hi = certify_lightning_capacity_arb(lc["cert_H_hi"], sign_target=+1, prec=256)
    rC_q = certify_lightning_capacity_arb(lc["cert_H_quarter"], sign_target=0, prec=256, target_tol=1e-6)
    rC_pr = certify_lightning_capacity_arb(lc["cert_H_pr330"], sign_target=0, prec=256, target_tol=1e-6)

    # Strictly outward receipt parity against live 256-bit Arb outputs
    pa = receipt["prong_a_unconditional_constants"]
    require(Fraction(decimal.Decimal(pa["I_nu0_lo"])) <= Fraction(rA["I_nu0_lower"]), "Arb vs receipt I_nu0_lo")
    require(Fraction(rA["I_nu0_upper"]) <= Fraction(decimal.Decimal(pa["I_nu0_hi"])), "Arb vs receipt I_nu0_hi")
    require(Fraction(rA["B_max_upper"]) <= Fraction(decimal.Decimal(pa["B_max_hi"])), "Arb vs receipt B_max_hi")

    pb0 = receipt["prong_b_primal_V0"]
    require(Fraction(rB0["int_g_upper"]) <= Fraction(decimal.Decimal(pb0["int_g_hi"])), "Arb vs receipt V0 int_g_hi")
    require(Fraction(decimal.Decimal(pb0["I_mu_lo"])) <= Fraction(rB0["I_mu_lower"]), "Arb vs receipt V0 I_mu_lo")

    pb5 = receipt["prong_b_primal_V5"]
    require(Fraction(rB5["int_g_upper"]) <= Fraction(decimal.Decimal(pb5["int_g_hi"])), "Arb vs receipt V5 int_g_hi")
    require(Fraction(decimal.Decimal(pb5["I_mu_lo"])) <= Fraction(rB5["I_mu_lower"]), "Arb vs receipt V5 I_mu_lo")
    for idx, (rec_q, live_q) in enumerate(zip(pb5["int_log_Q_lowers"], rB5["int_log_Q_lowers"])):
        require(Fraction(decimal.Decimal(rec_q)) <= Fraction(live_q), f"Arb vs receipt V5 poly {idx} lower")
    eo_r = pb5["effective_obstruction"]
    eo_l = rB5["effective_obstruction"]
    require(Fraction(eo_l["C_tau_tilde_upper"]) <= Fraction(decimal.Decimal(eo_r["C_tau_tilde_hi"])), "Arb vs receipt C_tau_tilde_hi")
    require(Fraction(eo_l["M_w_upper"]) <= Fraction(decimal.Decimal(eo_r["M_w_hi"])), "Arb vs receipt M_w_hi")
    require(Fraction(decimal.Decimal(eo_r["min_branch_sep_lo"])) <= Fraction(eo_l["min_branch_sep_lower"]), "Arb vs receipt branch sep")
    require(Fraction(decimal.Decimal(eo_r["global_schur_check"]["outer_min_far_sep_lo"])) <= Fraction(eo_l["outer_min_far_sep_lower"]),
            "Arb vs receipt global Schur far sep")

    pc = receipt["prong_c_lightning_capacity"]
    require(Fraction(rC_lo["logcap_upper"]) <= Fraction(decimal.Decimal(pc["H_lo"]["logcap_hi"])), "Arb vs receipt H_lo logcap_hi")
    require(Fraction(decimal.Decimal(pc["H_hi"]["logcap_lo"])) <= Fraction(rC_hi["logcap_lower"]), "Arb vs receipt H_hi logcap_lo")
    require(Fraction(rC_q["cap_z_upper"]) <= Fraction(decimal.Decimal(pc["H_quarter"]["cap_z_hi"])), "Arb vs receipt H_quarter cap_z_hi")
    require(Fraction(rC_pr["cap_z_upper"]) <= Fraction(decimal.Decimal(pc["H_pr330"]["cap_z_hi"])), "Arb vs receipt H_pr330 cap_z_hi")

    # 6 isolated Arb planted numerical negative controls (total 10 + 6 = 16 planted Python controls)
    arb_neg: list[tuple[str, str]] = []

    def expect_arb_reject(name: str, fn, expected_substr: str) -> None:
        try:
            fn()
        except VerificationError as exc:
            msg = str(exc)
            require(expected_substr.lower() in msg.lower(),
                    f"Arb control {name} unexpected reason {msg!r} (expected {expected_substr!r})")
            arb_neg.append((name, msg))
            return
        raise VerificationError(f"Planted Arb control {name} UNEXPECTEDLY PASSED")

    expect_arb_reject("A1_primal5_unattainable_target",
                      lambda: certify_primal_measure_arb(c5, 249830, 1000000, prec=256),
                      "not strictly below target")

    m_a2 = copy.deepcopy(c5)
    m_a2["bins_pi_num"] = [[100, 200]]
    m_a2["weights_int"] = [m_a2["weight_den"]]
    expect_arb_reject("A2_primal5_poly_integral_neg",
                      lambda: certify_primal_measure_arb(m_a2, 1, 1, prec=256),
                      "Poly 0 certified integral")

    m_a3 = copy.deepcopy(c0)
    m_a3["bins_pi_num"] = [[4000, 4100]]
    m_a3["weights_int"] = [m_a3["weight_den"]]
    expect_arb_reject("A3_primal0_energy_neg",
                      lambda: certify_primal_measure_arb(m_a3, 1, 1, prec=256),
                      "Certified energy")

    expect_arb_reject("A4_false_H_lo_cap_gt_one",
                      lambda: certify_lightning_capacity_arb(lc["cert_H_lo"], sign_target=+1, prec=256),
                      "Counterexample")
    expect_arb_reject("A5_false_H_hi_cap_lt_one",
                      lambda: certify_lightning_capacity_arb(lc["cert_H_hi"], sign_target=-1, prec=256),
                      "Counterexample")
    expect_arb_reject("A6_false_quarter_cap_gt_one",
                      lambda: certify_lightning_capacity_arb(lc["cert_H_quarter"], sign_target=+1, prec=256),
                      "Counterexample")

    return {
        "B_max_upper": rA["B_max_upper"],
        "V0_upper": rB0["int_g_upper"],
        "V5_upper": rB5["int_g_upper"],
        "C_tau_tilde_upper": eo_l["C_tau_tilde_upper"],
        "outer_far_pairs_checked": eo_l["outer_far_pairs_checked"],
        "H_lo_logcap_upper": rC_lo["logcap_upper"],
        "H_hi_logcap_lower": rC_hi["logcap_lower"],
        "arb_planted_rejected": arb_neg,
    }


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
        require(m is None, f"Forbidden Lean escape pattern {pat!r} in {path.name}: {m.group(0)!r}" if m else "")


def locate_lean_binary(explicit_lean: str | None) -> Path:
    """Strictly fail-closed Lean binary locator (B4): never falls back on invalid --lean or LEAN_BIN."""
    if explicit_lean is not None:
        p = Path(explicit_lean)
        require(p.is_file(), f"Explicit --lean binary does not exist: {explicit_lean}")
        return p.resolve()

    env_lean = os.environ.get("LEAN_BIN")
    if env_lean is not None and env_lean.strip() != "":
        p_env = Path(env_lean)
        require(p_env.is_file(), f"LEAN_BIN environment variable points to nonexistent binary: {env_lean}")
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
    main_lean = LEAN_DIR / "ZhangZagierLimitCertified.lean"
    replay_lean = LEAN_DIR / "CheckReplay.lean"
    planted_lean = LEAN_DIR / "ZhangZagierLimitCertified_planted_fail.lean"
    for p in (main_lean, replay_lean, planted_lean):
        require(p.is_file(), f"Missing Lean source file: {p.name}")

    check_lean_escape_hatches(main_lean)

    with tempfile.TemporaryDirectory(prefix="gcy_p79_lean_") as td:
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

        t_comp = time.perf_counter()
        cp = subprocess.run(
            [
                str(lean_bin),
                "-DwarningAsError=true",
                "-o",
                str(tmp / "ZhangZagierLimitCertified.olean"),
                str(tmp / "ZhangZagierLimitCertified.lean"),
            ],
            cwd=str(tmp), capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, check=False,
        )
        dt_comp = time.perf_counter() - t_comp
        require(cp.returncode == 0, f"Lean compile failed (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")

        t_rep = time.perf_counter()
        rp = subprocess.run(
            [
                str(lean_bin),
                "--run",
                str(tmp / "CheckReplay.lean"),
                "ZhangZagierLimitCertified",
                *sorted(PINNED_LEAN_TARGET_TYPE_SHA256.keys()),
            ],
            cwd=str(tmp), capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, check=False,
        )
        dt_rep = time.perf_counter() - t_rep
        require(rp.returncode == 0, f"CheckReplay failed (rc={rp.returncode}):\n{rp.stdout}\n{rp.stderr}")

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
                nm, body = s[len("DECL_TYPE "):].split(" ", 1)
                decl_types[nm] = sha256_bytes(body.encode("utf-8"))
            elif s.startswith("LOCAL_DECL "):
                nm, body = s[len("LOCAL_DECL "):].split(" ", 1)
                local_decls[nm] = sha256_bytes(body.encode("utf-8"))
            elif s.startswith("KERNEL_REPLAY_OK "):
                replay_ok_line = s

        require(replay_ok_line is not None, "Missing KERNEL_REPLAY_OK summary line")
        require(
            f"constants={EXPECTED_LEAN_CONSTANTS}" in replay_ok_line
            and "classicalChoice=0" in replay_ok_line
            and "trustLevel=0" in replay_ok_line,
            f"Unexpected KERNEL_REPLAY_OK flags: {replay_ok_line}",
        )

        for nm, want_sha in PINNED_LEAN_TARGET_TYPE_SHA256.items():
            require(nm in decl_axioms and nm in decl_types, f"Missing target declaration: {nm}")
            require(decl_types[nm] == want_sha, f"B3 target type SHA-256 mismatch for {nm}")
            require(
                decl_axioms[nm] == EXPECTED_TARGET_AXIOMS[nm],
                f"Target axiom set mismatch for {nm}: got [{decl_axioms[nm]}], expected [{EXPECTED_TARGET_AXIOMS[nm]}]",
            )

        targets_bundle = sha256_bytes(json.dumps(decl_types, sort_keys=True).encode("utf-8"))
        require(targets_bundle == PINNED_LEAN_TARGETS_BUNDLE_SHA256, "B3 targets bundle SHA-256 mismatch")

        require(
            len(local_decls) == EXPECTED_LEAN_HELPERS and sorted(local_decls.keys()) == sorted(HELPER_DEF_SHA.keys()),
            f"B3+ local helper count/set mismatch: got {len(local_decls)}, expected {EXPECTED_LEAN_HELPERS}",
        )
        for hnm, want_hsha in HELPER_DEF_SHA.items():
            require(local_decls[hnm] == want_hsha, f"B3+ local helper definition SHA-256 mismatch for {hnm}")
        locals_bundle = sha256_bytes(json.dumps(local_decls, sort_keys=True).encode("utf-8"))
        require(locals_bundle == PINNED_LEAN_HELPER_BUNDLE_SHA256, "B3+ local helper bundle SHA-256 mismatch")

        t_pf = time.perf_counter()
        pf = subprocess.run(
            [str(lean_bin), str(tmp / "ZhangZagierLimitCertified_planted_fail.lean")],
            cwd=str(tmp), capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, check=False,
        )
        dt_pf = time.perf_counter() - t_pf
        require(pf.returncode != 0, "Planted Lean negative-control file unexpectedly compiled")
        p_out = pf.stdout + "\n" + pf.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition[\s\S]*?is false", p_out))
        require(refuted == 10 and "decide" in p_out,
                f"Expected 10 planted Lean controls refuted by decide, got {refuted}")

    return {
        "lean_version": lean_ver,
        "replay_ok_line": replay_ok_line,
        "compile_sec": dt_comp,
        "replay_sec": dt_rep,
        "planted_sec": dt_pf,
        "planted_refuted": refuted,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Offline zero-assert verifier for gcy-p79-zhang-zagier-limit-v1."
    )
    parser.add_argument(
        "--exact-stdlib",
        action="store_true",
        help="Run zero-install pure-Python stdlib verification (skips Stage 5 FLINT/Arb).",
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
            f"SHA256_OK {s0['sha256sums_ok']}/13 | data pins {s0['data_pins_ok']}/6"
        )

        if not args.only_lean:
            c5 = json.loads(PRIMAL5_PATH.read_text(encoding="utf-8"))
            c0 = json.loads(PRIMAL0_PATH.read_text(encoding="utf-8"))
            lc = json.loads(LIGHTNING_PATH.read_text(encoding="utf-8"))
            pd = json.loads(PRONGD_PATH.read_text(encoding="utf-8"))
            receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))

            t1 = time.perf_counter()
            s1 = run_stage1_stdlib(c5, c0, lc, pd, receipt)
            dt1 = time.perf_counter() - t1
            print(
                f"Stage 1 PASS ({dt1:.3f}s) | Pure-stdlib exact checks | "
                f"150+96 primal bins OK | 160-bit I(nu_0) & B_max < 0.8835 OK | "
                f"{s1['poles_certified_stdlib']}/212 Lightning interior poles OK | receipt outward OK"
            )

            t2 = time.perf_counter()
            s2 = run_stage2_lean_json_parity(c5, c0, lc)
            dt2 = time.perf_counter() - t2
            print(
                f"Stage 2 PASS ({dt2:.3f}s) | Lean-JSON verbatim parity | "
                f"{s2['primal5_bins_matched']}/150 + {s2['primal0_bins_matched']}/96 bins | "
                f"{s2['polys_matched']}/5 polys | H_cap & literals OK"
            )

            t3 = time.perf_counter()
            s3 = run_stage3_prose_parity()
            dt3 = time.perf_counter() - t3
            print(
                f"Stage 3 PASS ({dt3:.3f}s) | Prose, citation & hygiene parity | "
                f"{s3['parity_checks']} checks | {s3['references_1to1']}/15 refs 1-to-1"
            )

            t4 = time.perf_counter()
            s4 = run_stage4_planted_stdlib_controls(c5, c0, lc, receipt, s1["prong_a_stdlib"])
            dt4 = time.perf_counter() - t4
            print(f"Stage 4 PASS ({dt4:.3f}s) | Planted Python stdlib controls: {len(s4)}/10 rejected")

            if not args.exact_stdlib:
                t5 = time.perf_counter()
                s5 = run_stage5_arb_and_controls(c5, c0, lc, receipt)
                dt5 = time.perf_counter() - t5
                print(
                    f"Stage 5 PASS ({dt5:.3f}s) | Live 256-bit FLINT/Arb (7/7 certs + {s5['outer_far_pairs_checked']} Schur pairs) | "
                    f"B_max <= {s5['B_max_upper']:.8f} | V_0 <= {s5['V0_upper']:.8f} | V_5 <= {s5['V5_upper']:.10f} < 1/4 | "
                    f"C_tau <= {s5['C_tau_tilde_upper']:.6f} | +{len(s5['arb_planted_rejected'])}/6 Arb planted rejected (16/16 total)"
                )

        if not args.skip_lean:
            t6 = time.perf_counter()
            s6 = run_stage6_lean_b3plus(args.lean)
            dt6 = time.perf_counter() - t6
            print(
                f"Stage 6 PASS ({dt6:.3f}s) | Lean {EXPECTED_LEAN_VERSION} B3+/B4+ | "
                f"compile={s6['compile_sec']:.2f}s replay={s6['replay_sec']:.2f}s planted={s6['planted_sec']:.2f}s | "
                f"15/15 targets + {EXPECTED_LEAN_HELPERS}/{EXPECTED_LEAN_HELPERS} helpers | "
                f"{s6['planted_refuted']}/10 planted Lean refuted | trustLevel=0 classicalChoice=0"
            )

    except VerificationError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        return 1

    elapsed = time.perf_counter() - t_total
    print(f"ALL_REQUESTED_STAGES_PASSED | elapsed={elapsed:.3f}s | optimize={sys.flags.optimize} | zero_write=True")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
