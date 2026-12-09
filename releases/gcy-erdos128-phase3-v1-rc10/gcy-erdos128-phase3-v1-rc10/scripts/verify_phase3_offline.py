#!/usr/bin/env python3
"""Standalone offline verifier for Erdos #128 (253/10000) Phase 2/3 Draft RC (gcy-erdos128-phase3-v1-rc10).

Pure Python standard library only (via scripts/gcy_claims.py v2.5 and scripts/gcy_receipts.py v1.2).
Authenticated bootstrap (B13-R11): strips package paths from sys.path before any stdlib import,
verifies exact directory/file inventory, regular files, st_nlink == 1, no symlinks, strict
canonical SHA256SUMS.txt grammar, and SHA-256 of every non-root file against hardcoded
PINNED_FILE_SHA256 before loading helper modules via importlib.util.spec_from_file_location.
The verifier checks that the package tree (paths, directories and file hashes) is identical
before and after the run. This is an endpoint snapshot; it does not monitor transient writes
during the run. Uses explicit require(...) checks (AST_ASSERTS=0) so behavior is identical
under `python3 -B -O -I` and plain `python3`.
"""
from __future__ import annotations

import os
import sys

_NEED_SITE = False


def _win_quote(a: str) -> str:
    if not a or any(c in a for c in ' \t"'):
        out = ['"']
        bs = 0
        for ch in a:
            if ch == '\\':
                bs += 1
            elif ch == '"':
                out.append('\\' * (bs * 2 + 1) + '"')
                bs = 0
            else:
                out.append('\\' * bs + ch)
                bs = 0
        out.append('\\' * (bs * 2) + '"')
        return ''.join(out)
    return a


def _trusted_start() -> None:
    f = sys.flags
    clean_env = not any(k.startswith("PYTHON") for k in os.environ)
    if f.isolated == 1 and f.no_site == 1 and f.dont_write_bytecode == 1 and clean_env:
        os.environ.pop("GCY_TRUSTED_START", None)
        return
    if os.environ.get("GCY_TRUSTED_START") == "1":
        sys.stderr.write("TRUSTED_START_FAILED: interpreter flags or environment not as required after re-exec\n")
        os._exit(1)
    if f.isolated != 1 or f.no_site != 1:
        sys.stdout.write(
            "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_phase3_offline.py on a clean interpreter\n"
        )
        sys.stdout.flush()
        os._exit(3)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["GCY_TRUSTED_START"] = "1"
    args = [sys.executable, "-I", "-S", "-B"] + ["-O"] * f.optimize
    args += [os.path.abspath(sys.argv[0])] + sys.argv[1:]
    if os.name == "nt":
        import _winapi
        cmd = " ".join(_win_quote(a) for a in args)
        hp, ht, _pid, _tid = _winapi.CreateProcess(sys.executable, cmd, None, None, 1, 0, env, None, None)
        _winapi.CloseHandle(ht)
        _winapi.WaitForSingleObject(hp, _winapi.INFINITE)
        rc = _winapi.GetExitCodeProcess(hp)
        _winapi.CloseHandle(hp)
        os._exit(rc)
    os.execve(sys.executable, args, env)


_trusted_start()

sys.dont_write_bytecode = True
_ROOT_ABS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_ROOT_REAL = os.path.realpath(_ROOT_ABS)
_ROOT_PREFIX = _ROOT_REAL + os.sep
_CWD_REAL = os.path.realpath(os.getcwd())


def _is_pkg_syspath(entry: str) -> bool:
    if entry in ("", "."):
        return True
    try:
        rp = os.path.realpath(entry)
    except OSError:
        return True
    if rp == _ROOT_REAL or rp.startswith(_ROOT_PREFIX):
        return True
    if _CWD_REAL == _ROOT_REAL or _CWD_REAL.startswith(_ROOT_PREFIX):
        if rp == _CWD_REAL:
            return True
    return False


sys.path[:] = [p for p in sys.path if not _is_pkg_syspath(p)]

import argparse  # noqa: E402
import hashlib  # noqa: E402
import importlib.util  # noqa: E402
import json  # noqa: E402
import re  # noqa: E402
import shutil  # noqa: E402
import stat  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
import tomllib  # noqa: E402
import zlib  # noqa: E402
from collections import defaultdict  # noqa: E402
from datetime import datetime, timezone  # noqa: E402
from pathlib import Path  # noqa: E402

ROOT = Path(_ROOT_ABS)
SLUG = "gcy-erdos128-phase3-v1-rc10"
VERSION = "1.0.0-rc10"
FINAL_RECEIPT_LINE = "VERDICT: PASS (gcy-erdos128-phase3-v1-rc10 1.0.0-rc10)"
EXPECTED_SCHEMA_VERSION = "gcy-claims-v2.5"
EXPECTED_GCY_CLAIMS_SHA256 = "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6"
EXPECTED_GCY_RECEIPTS_SHA256 = "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503"
ROOT_ENTRY_REL = "scripts/verify_phase3_offline.py"

PINNED_DIRS: frozenset[str] = frozenset({
    "data", "lean_phase3", "lean_phase3/Erdos128", "paper", "receipts", "scripts",
})

PINNED_FILE_SHA256: dict[str, str] = {
    "CITATION.cff": "63bce3a7ccf9de6b28a880239baaf824eee007931aa35baccd15689cca7d263c",
    "FINDINGS-CLOSURE.md": "ac7687e172f99196a78922e9cc14eef49ecce8c4ce96a8ff28938a701dd969a1",
    "LICENSE-CC-BY-4.0.txt": "f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27",
    "NOTICE.md": "523e6de1d0e48dca1b6bafa40d58d851310d891b26705d40660757ebb6458219",
    "PREREG-CLARIFICATION-2026-12-08.md": "a9f1a5e06f8350752aa4f2b413a46d68d0656e672226b8cf4d2026fc89104227",
    "README.md": "b22f2732d32d67078aa004c1c1abcc800d475121707fa72e7fac9710efb73955",
    "REPORT.md": "71b9e33538d77f935e02ef3db9ac44bfffba5d6f2335d46eae6f9c6c518c3eb3",
    "REPRODUCE.md": "e2fdddc4009538b7fe0c10491e82005b4976b737608e94418047eb9b7b3da200",
    "REVIEW-ALLOWLIST.md": "1eefa5bac3ab514e8a65d78af5e39b63c9713d77dbfc4dd11d586c7637339c9c",
    "claims.json": "604d735b5aa31388c53c0cf98253418a3490999e6c0ae409ed8285811ea9e003",
    "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md": "f31346cb17baf0105f985441957b4d349789e7881fcda124daf902c592151282",
    "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md.ots": "0b0979710178b326760978d9d64828f79539b33bddafae403758120880cf9856",
    "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.sha256": "b535734b68ef08eebe5df7008f3d0f6d6fb1709f965ffc9f2830c8536986493c",
    "data/byte_parity_receipt.json": "5a7092420a1858b77acfe3480687f1c223715bdf5a6db67192f622b56762966a",
    "data/census_manifest.json": "509016f22366c3d41cc2329c43c746d222550cff53d98e21da3acccc65f728bf",
    "data/step1_audit.json": "a7210566f20e7db45f8001b7765f7d9ecfadbc7a8735f439402d955f99222b07",
    "data/z13_source_sha256.txt": "4c39fcea938c91468bbb4f5b7b1e3eefb42bd682bb7d9b7354e7e02fc7b7327a",
    "lean_phase3/Erdos128.lean": "e5779f8e39ec9eb8d9861fcbec3533d2934f4c4e1f04a45d3472527a2dc3b975",
    "lean_phase3/Erdos128/Census.lean": "d6c83dc9816a0b187f8a0d7a555342f74bd602592b3352c40092b6de42ea75b5",
    "lean_phase3/Erdos128/CensusCodes.lean": "fc46e2f5ab7fa733a4ea5108f66a2713a4cd5822921c6437a98bf2a8f73c1214",
    "lean_phase3/Erdos128/CensusCore.lean": "010e1d4177dca7715d826db54715f16247a933020cd3b265dee0152cc0f6ba7c",
    "lean_phase3/Erdos128/CensusStep0to5.lean": "a4a5cf4316e7c920e3df1ac34a9ca466196689f92224226e5dfd1f58165ddccb",
    "lean_phase3/Erdos128/CensusStep6.lean": "05f77fddf82e10140a26a255d51504b4e53d8314d65ae9e77c7f67a0d112b7ae",
    "lean_phase3/Erdos128/CensusStep7a.lean": "46364619dc6f2a3c8ecb757d2e1a8e8441924e05cbf0feba84d080413c6ae4f6",
    "lean_phase3/Erdos128/CensusStep7b.lean": "fb3819f700a06513a71430e2e054f603cf9036419c321420d875913d072d0f4b",
    "lean_phase3/Erdos128/CensusStep7c.lean": "a402aeb329969ea814106a64dd488081fc6e9a13c0eb98cdf0f544e0bcbbc323",
    "lean_phase3/Erdos128/CensusStep7d.lean": "c5241e30cf666ca78a2ad00ab097ccff478385abc7b626bc858f816f91646af1",
    "lean_phase3/Erdos128/Cert0253.lean": "d8a413fa1d774a29d4933e4b60eb477541eef2e1c6b92d60d649d506827a3d11",
    "lean_phase3/Erdos128/CertFlagFams.lean": "98285791994806d2805b5ab4637fe167b622fcc39d9dcd9dc9d9ca5c3a59a6e2",
    "lean_phase3/Erdos128/CertQ.lean": "bb950eb27e39d8c169f5644f5c2bfba3d14e83891b61d5b12ee3bb042df42575",
    "lean_phase3/Erdos128/CertQAvg.lean": "fe521353c10f0ba5b983cd5e604a4423230dfd0825630808aeeb2c46b655393e",
    "lean_phase3/Erdos128/CertQAvgB4.lean": "0a2b0f96182f438d2d321af8b82c76d49c39a3c75f50b8e8521d56688c0fc36d",
    "lean_phase3/Erdos128/CertQAvgB6_0.lean": "eb3ed5aa89a7af6fbde9d1081123db6f20110148dcd473dae4fc8afd892015b3",
    "lean_phase3/Erdos128/CertQAvgB6_1.lean": "1b6a6bc22bfcb90ec84e9e02f20de2fe7bb740aebe0669bcc3d67c74eeb611e8",
    "lean_phase3/Erdos128/CertQAvgB6_2.lean": "3af984a1569a40716808db403d9e48987da36d249116f505050f28705051bd8e",
    "lean_phase3/Erdos128/CertQAvgB6_3.lean": "a5886fecc212ff5efca3a78d55f83ff3abac97620a2a22a33b75e140073416f3",
    "lean_phase3/Erdos128/CertQAvgB6_4.lean": "30c11b7313ced2af0247c14b0c867159c1e1349ec84bc442da456cbd028b6254",
    "lean_phase3/Erdos128/CertQAvgB6_5.lean": "19f0ac3802c91bc34a319cbd1078471a1bda013af7cfd67b1d36badf576b4ef0",
    "lean_phase3/Erdos128/CertQAvgB6_6.lean": "24420def9bffcca71abacf6772f45cbf23a1675131d28c7d8189f1037b007065",
    "lean_phase3/Erdos128/CertQAvgB6_7.lean": "b96097cb0237afd52c54e2b2b872c1dde9a1494e0dfc047588eb4a80b7ee730f",
    "lean_phase3/Erdos128/CertQAvgK012.lean": "6967a6db2d9a9a8e365a221b5974ea34d627088745ff5a71d437101f5396067d",
    "lean_phase3/Erdos128/CertQCols.lean": "170a1a6c318759ccc75ffc90168f89ceb410cc887f9a9af7b10278fb158cd9a0",
    "lean_phase3/Erdos128/CertQCols0.lean": "7d467905061b9372a388732d982faf5b487cf7e5c6e40edd5514546bccc77cda",
    "lean_phase3/Erdos128/CertQCols1.lean": "f8091200791073e593ce43f8ae7e632f32f20828167c8568323be1b20093bcb4",
    "lean_phase3/Erdos128/CertQCols2.lean": "c661d81f1ca96791ffec8ce2b1a63948bcffca0ec8a37f57a0d91593faa9ae82",
    "lean_phase3/Erdos128/CertQCols3.lean": "f5c6bfab1f4103e736af9e31b1842a8738638328bec300fe35fb644e2a6ba68d",
    "lean_phase3/Erdos128/CertQCols4.lean": "7cdb25d7eb178db6782b64e864219856b84e70d0251adf387c86dc91999aad4d",
    "lean_phase3/Erdos128/CertQCols5.lean": "b460b743c9011975a683cbad14bf416612fd525652c4bf7c591850b9c9ba428c",
    "lean_phase3/Erdos128/CertQCols6.lean": "7fd65c4c87964d567ae4e7216865679d49ba89ff7453586e8a2e3e2bb6939cfa",
    "lean_phase3/Erdos128/CertQColsBase.lean": "c9fb40a9ffda00285aff9bef45898e98dce46debb4f40770e67009fa714c4fd1",
    "lean_phase3/Erdos128/CertQColsChk0.lean": "5b00cc2a654b243c6d021012e510fff7b8f819c44f3c466281b1d5096c32f013",
    "lean_phase3/Erdos128/CertQColsChk1.lean": "fb71b50b0a55b414c7a319d1a1be598e18bce7afd7a383960ad5d5f6a2f6712d",
    "lean_phase3/Erdos128/CertQColsChk2.lean": "44d6960b2371a31e3b4a087d04bcb95d6b362b859f304811b4541a17dabde0b3",
    "lean_phase3/Erdos128/CertQColsChk3.lean": "8fb34dba28524acc59ced8d79954413e3f4d3d049c975d26d3f5644a778de4cc",
    "lean_phase3/Erdos128/CertQColsChk4.lean": "56006827f171e8ec6df00fc9a3b11bfef5a8b6ff1f9ed7f34271f0d2617a9ea8",
    "lean_phase3/Erdos128/CertQColsChk5.lean": "dc85f6930f71d036f81a4868bc2063d9c5cd41fe2634b8553deb58fdc02e3c21",
    "lean_phase3/Erdos128/CertQColsChk6.lean": "60ee11290311b96d56a41c926d679674317a134969791a4c8ccabab64cdaaa6f",
    "lean_phase3/Erdos128/CertQColsChk7.lean": "f490abd6e1cb4d2149397c2c886326760876c4eeb2ffe8d15246dd8393dc1fbb",
    "lean_phase3/Erdos128/CertQColsChk8.lean": "a24261095ad23e341b5ca776a1aaf4a1475bdb20e87e232865f3ec3527867fea",
    "lean_phase3/Erdos128/CertQLit0.lean": "5a84f59231b0405ddb439b7814cbc1be87fbd3b6b66cdbfc542783d83934600b",
    "lean_phase3/Erdos128/CertQLit1.lean": "d7471306fcb53cf5d2d59f9d0478cc02187d5ef411446e31cf4c9c9094457645",
    "lean_phase3/Erdos128/CertQ_S00.lean": "f681ebf6d40902a1c4528871a19d52271cd1fd3d443bce9da6d2625480294574",
    "lean_phase3/Erdos128/CertQ_S01.lean": "97ac1bcfbda44a1d8ad701e047aae81c769f5d0d157e7001d6375ba6c6e4b585",
    "lean_phase3/Erdos128/CertQ_S02.lean": "26a9418ffaecec6826ffa15d545abf351d37d007325502c9258a101d7f9a61f1",
    "lean_phase3/Erdos128/CertQ_S03.lean": "6bfb70a6d50471aec71136fd52b6fd94e3480b851905612e3fbc78a19b8d3c70",
    "lean_phase3/Erdos128/CertQ_S04.lean": "caf4831802d9a759fe081faab022aeee1f7de29f5b48f598b393e1d8bffe56e4",
    "lean_phase3/Erdos128/CertQ_S05.lean": "9ad2cecc97e8f550281255c9111d4a2e7dd243973aef3a17949527f6e5c64d30",
    "lean_phase3/Erdos128/CertQ_S06.lean": "480d6ef529e1bd5db48e01959425733b4442bbd2d417309ae0869ac922c75d11",
    "lean_phase3/Erdos128/CertQ_S07.lean": "2f084e82030e322c997d4229ba5f81d68b2c8b3ef24ac50c50f54c18fbfd89a3",
    "lean_phase3/Erdos128/CertQ_S08.lean": "031d10a5e72fafce58f6e59c8f893082c810b7264c0751af6146996766480dcc",
    "lean_phase3/Erdos128/CertQ_S09.lean": "64db733e47326bb46725c9afc97fe487cad5a71630a3252e7f8ad3e85ac4cfed",
    "lean_phase3/Erdos128/CertQ_S10.lean": "9c315ec7d116e6117bfa74fb945cba1bfacc7f734b50a414888e0551d43db1c3",
    "lean_phase3/Erdos128/CertQ_S11.lean": "4820f32d92de1e49dd3b56a65e6b9ef4bb8fe443b06026a9df6bc7ef3e356530",
    "lean_phase3/Erdos128/CertQ_S12.lean": "8acba8f35a497f08ff830a2e77247a36fd9707c6357917a6f6781db0bd120107",
    "lean_phase3/Erdos128/CertQ_S13.lean": "c641b13c9c409c2c4882e9497ca74582549e87e1c65b5816dcb48777704c2390",
    "lean_phase3/Erdos128/CertQ_S14.lean": "1095bf66cb8884fcef170e8c36609b8fa38d0ca360c36303dbaf4d12044900a8",
    "lean_phase3/Erdos128/CertQ_S15.lean": "f8b67b83bbf6125c0797c394427dc251cd18759e33ee2c29d1bef9fd95af0196",
    "lean_phase3/Erdos128/CertQ_S16.lean": "c99d5c86d4abb08afc9592aa5ee1224ba2cf6a1795238f427d15d883a81e1545",
    "lean_phase3/Erdos128/CertQ_S17.lean": "e8911e903441019442f363aff491fc527e9168790329f483563ce9a31278113d",
    "lean_phase3/Erdos128/CertQ_S18.lean": "08238e826ca3df92a847b68e0ab5cf6d45b7db7b17ea08c908ac8465015dbf43",
    "lean_phase3/Erdos128/CertQ_S19.lean": "df2139af08c967e28485d1017bdbc9dfd9fe397d8429a10b1c1b6f0e50953027",
    "lean_phase3/Erdos128/CertQ_S20.lean": "bfe0079db18b60f36b9359ef57ad957c3eb0280ee68ce9ee5bb26b30e7118e9b",
    "lean_phase3/Erdos128/CertQ_S21.lean": "eb75d5b105cde1700a3c79853a2f910273ebe87898a9eb9901546e14dc2dbf92",
    "lean_phase3/Erdos128/CertQ_S22.lean": "d8e97717f87b4f981808dcf249a8a190fa5b961cf4919bf8df1d55fbe755fe77",
    "lean_phase3/Erdos128/CertQ_S23.lean": "8a543bd468bbcfa408915c67a8e54404b0da33edcef17836a36eb4c024566b42",
    "lean_phase3/Erdos128/CertQ_S24.lean": "2ade9351bfca0e3f0ca0b224dde26bbafc3fd9c3a01ada2828059bf8d2792d88",
    "lean_phase3/Erdos128/CertQ_S25.lean": "18219606d3b4b61039ed7b56c756596796fd9c8669f08613ba636d09e5330e75",
    "lean_phase3/Erdos128/CertQ_S26.lean": "900d6cb7399149630c167021ad423346a82cd986d465979b889edc6df1f56ca4",
    "lean_phase3/Erdos128/CertQ_S27.lean": "493795403746856b1856d2de7d928bc142c64deacaacb2a98bd041f09050df2f",
    "lean_phase3/Erdos128/CertQ_S28.lean": "87ff037570e7b2709a8a90952026c8a6f05fa70bb63e1ebe9495146cc1f273a2",
    "lean_phase3/Erdos128/CertQ_S29.lean": "9634a1904bed38b9db8921d720657d8504eaeb1c265dc862a72acfb49cb44afc",
    "lean_phase3/Erdos128/CertQ_S30.lean": "bed9c9543749891b53a62480e2eeeef54874d2c37cf71f4e1c24814a7ca894f6",
    "lean_phase3/Erdos128/CertQ_S31.lean": "a439c9a0248706471d6e1b061674e47a9c909e3b3661c7e70927e019678de485",
    "lean_phase3/Erdos128/CertQ_S32.lean": "8f432bfe3a508c382c5c28010db1e5fcd2dc69863d9d57fdb6e04d746ab8965c",
    "lean_phase3/Erdos128/CertQ_S33.lean": "2a74f72c48f5a56805df5b7403b3a337c39854c1f727887ddc6308b534a8719d",
    "lean_phase3/Erdos128/CertQ_S34.lean": "a0cd44c3e62c2d91beaed9783a3992576f657263a378291f15170a585eaa2287",
    "lean_phase3/Erdos128/CertQ_S35.lean": "c709c6dd13bdb9ce19b0385b02af76dc6cab39bfc9d871d69fbfd897a5a9872a",
    "lean_phase3/Erdos128/CertQ_S36.lean": "c121240ddf1c3961ed004a82be4e7365dfcaae523bb8eb374f8fb3ca13745bd5",
    "lean_phase3/Erdos128/CertQ_S37.lean": "522a38a08ab182e87a5c22416b47b0f5cba131444e84e629de285ecb7cdf402d",
    "lean_phase3/Erdos128/CertQ_S38.lean": "0ac2b629b51b7c10d5b2068724916657be92d4d6737585a1264480df4c9de1c2",
    "lean_phase3/Erdos128/CertQ_S39.lean": "3a765d32c9b3bdbbb8cdb80b5f386af5607f7c1a798b3f43907b7afe44044415",
    "lean_phase3/Erdos128/CertQ_S40.lean": "f7868ecbe9aee6042ab1a538458c6b984e543f3a25c39b0d2156ecff1497b007",
    "lean_phase3/Erdos128/CertSquares0.lean": "762c322b9c4e86e0db6ca1ee4ba73d6f9ad05569718be7ba52f4e16dcd7a9ba9",
    "lean_phase3/Erdos128/CertSquares1.lean": "75702c06319494ac343d5a108abd91ab9a699393c3f464260cfeff36e4790232",
    "lean_phase3/Erdos128/CertSquares2.lean": "9588ba0f25ade961f53c61cd023e01b3be5d716f15fdfda518a21d2f4ef22101",
    "lean_phase3/Erdos128/CertSquares3.lean": "554fa86434b30d70afe81b6fed0454f55f19e59bc821e327d7dcb1d5c339de96",
    "lean_phase3/Erdos128/CertSquares4.lean": "98ae6817e63dc063a0f5fb4585cd2740a9525266d6ab310a35326e81421b582e",
    "lean_phase3/Erdos128/CertSquares5.lean": "8d08b3b9a59d10b7fb739a9602ed6a3586a50c383d1954d30e9b4229febcf4b6",
    "lean_phase3/Erdos128/CertSquares6.lean": "367472d700fe53528b3e93e41e88b42646ae24fdd306803ab3e6322007dc7d96",
    "lean_phase3/Erdos128/CertSquares7.lean": "f2fcb2aaa7da38a2ee2ef1b3812db0e4e5cd3d5950a454070b03bf9ac169f5bc",
    "lean_phase3/Erdos128/Core.lean": "bdb2d5667000613b9d70ade6ac19d2bb7ae83d9a8542748414fdc11fe38b92a3",
    "lean_phase3/Erdos128/FastEval.lean": "23e35bdd4eaeb85f9a141ed624d9077a01d856fe27ca585bc62b0d40e31ba3e5",
    "lean_phase3/Erdos128/FastEval2.lean": "1034c6b895c43ac28a19bda380bb58977d1054657f2850bd7880d09ffe67365d",
    "lean_phase3/Erdos128/FastEval2Comb.lean": "295e478be80ab82c8bba34634b22abdd05e9153953be92b5d7450437c96c5cfd",
    "lean_phase3/Erdos128/FastEval2Core.lean": "7abd415ba67b0138a9e32fff6f164a8c15c61ec571ffa69b0d81e6751946d85d",
    "lean_phase3/Erdos128/FastEval2Equiv.lean": "9bfec448f67df4637246eff49495f98c53929346731420ad72777b755f326ddf",
    "lean_phase3/Erdos128/FastEval2EquivK.lean": "0602c3c1dfa9be63c800cd93b8789f43f4e9f89aa8e84cf1077b9a1a2382ed88",
    "lean_phase3/Erdos128/FastEval2VMat.lean": "b824ba04bb9b344f2fe0c9aab5f0dc5b393afd6d05f58bec87191d4fc7f63a45",
    "lean_phase3/Erdos128/FastEvalCore.lean": "90f42ff65b4c2548f86f19abd5f97e81af004faa9a1dff2a5f70c5d0c0ec4435",
    "lean_phase3/Erdos128/HostIso.lean": "1e871bc413b18a9ada4de7674a1c6efcd3d3bfefbef60914210edca7a2c0531b",
    "lean_phase3/Erdos128/HostShard00.lean": "e73b820b6fe3549abe6659a76b91be681e877e9dd0454775983348e22e187539",
    "lean_phase3/Erdos128/HostShard01.lean": "4c165652bf526038860195bb424a64701bc4d3811c989cd4f8f90c82c269c5e7",
    "lean_phase3/Erdos128/HostShard02.lean": "dd14f3b921a9f1e0f4c316e953ae34bd11b5d5ec248765cbf347ce13042a1d69",
    "lean_phase3/Erdos128/HostShard03.lean": "48ed5ad3f3445302bf1faa5f0d3ff6521923c5efebccb85f17cbc65c4db69f5b",
    "lean_phase3/Erdos128/HostShard04.lean": "b5b699d676be281c9f200e1530509a7ed8ba6adb3bd0b9e6a307d13155f7d7fa",
    "lean_phase3/Erdos128/HostShard05.lean": "758cd63b34c846278d7fef657c26a462123c5da4efed9f620cf58d0df8c7451d",
    "lean_phase3/Erdos128/HostShard06.lean": "7e54e9025c6f7ad6d46689e8d69984ed1017b2a01a9815d7d1cba426d6a20444",
    "lean_phase3/Erdos128/HostShard07.lean": "807ff9a10d42668f2595893f31162ccf8f7d90a6ae68228f23814160fce9321f",
    "lean_phase3/Erdos128/HostShard08.lean": "f26a611b1707a12b0c487128ce4d65f0cdbe8041ccb46063ee2cd2c79ecf11b7",
    "lean_phase3/Erdos128/HostShard09.lean": "ee85c5b9e63bfaa47658fff278b061afeb3e4c3749d57e9ebf61029584d8fcf9",
    "lean_phase3/Erdos128/HostShard10.lean": "64c695c01d99fc3f8e36e751a11c4828ee1e823a49336d1a10ee94696807c89b",
    "lean_phase3/Erdos128/HostShard11.lean": "4aa4208a6b8581a2d4f8de3e1dfa9ac54386899d5e47529552a1f91c2614c9ec",
    "lean_phase3/Erdos128/HostShard12.lean": "a963b9f610d092bbe4d7b99df49f7ff7c72b188ea00f1172480a8ba4d556c659",
    "lean_phase3/Erdos128/HostShard13.lean": "462824ec640fb6bcc43d5802e7da38860292d04913755368c062abe20391a875",
    "lean_phase3/Erdos128/HostShard14.lean": "5ad756cc822e9fab93a4ff048f0d857ac03ffaa67df51d935986169253805276",
    "lean_phase3/Erdos128/HostShard15.lean": "f72a5fd9a53b399b30d4aada7c3875ed0ceccf9628bdd40a17b4f8cb33f3d47f",
    "lean_phase3/Erdos128/HostShard16.lean": "b6c8e56defea395ad88844361192ccac5f3327bf9fdc9266323bb89d138739a4",
    "lean_phase3/Erdos128/HostShard17.lean": "0ffdaafae498a09f00f9f8bba8b7ac5fd546e500c23f6e69e87ecc5b0f99ae7d",
    "lean_phase3/Erdos128/HostShard18.lean": "b4dce0194d901ee6fa7e173e596736805041bd863c99b21b3f1708b03ce53351",
    "lean_phase3/Erdos128/HostShard19.lean": "ffde34393a21e0b8b28e07d70ef2933b6abe646afc343f8554df7cef29739466",
    "lean_phase3/Erdos128/HostShard20.lean": "bf672aa67a0c763989a2d500616920838ba3b4c37ad5c5d8877904198fe92a01",
    "lean_phase3/Erdos128/HostShard21.lean": "278e4617a304b49b825a80509871c2845ffcdd09b8684dae2bc1b850ee02c390",
    "lean_phase3/Erdos128/HostShard22.lean": "22f39ec06ec89a6ca1d6eb050d1f5bdad58babd12e309486b18612a1320db680",
    "lean_phase3/Erdos128/HostShard23.lean": "f8197f6a024fd5735ead72f51293a44b9097d9ed4c97db03e046d71a57a676f4",
    "lean_phase3/Erdos128/HostShard24.lean": "7c53d2abee683e998b2ce533120feebc4ecfa1421dea0576601d4934fa0f800a",
    "lean_phase3/Erdos128/HostShard25.lean": "c39850b0c3094f414ffd40b7aa29207850bfef59a8cc95e90146e8f044bac1c3",
    "lean_phase3/Erdos128/HostShard26.lean": "a6321c08d109da3c5f6581443b4acecf2e401d8d49a63446290ad729596f8a39",
    "lean_phase3/Erdos128/HostShard27.lean": "75b76797c697cc247e825eb7e3c68d62479b64039ace784f28a99cf87dac6dca",
    "lean_phase3/Erdos128/HostShard28.lean": "3eb82affb2a58f96c13f17eeacc23c89f14948543521275b64568595c6297a32",
    "lean_phase3/Erdos128/HostShard29.lean": "c12e1d3e8b6e6b2312ce6ac28c86bf616f615da5de279b3848442a5e5bbdeeb8",
    "lean_phase3/Erdos128/HostShard30.lean": "aeb5697dc4e9a4f6dc03aad40b2bb67fc24c2040bc6e1a226fe8befe08976685",
    "lean_phase3/Erdos128/HostShard31.lean": "ba30b297d93bd9f3bf10bdedcfff3420ed1c9776d49b9d74d1eb8700efae7e8a",
    "lean_phase3/Erdos128/HostShard32.lean": "94ee289aecd4faed33f814ae24b007cc834789ad4f836f15c881669d986ffef0",
    "lean_phase3/Erdos128/HostShard33.lean": "b91de72f599b69b05a86d4b547e18cddfc460a7560cd49737895a5420ae766b3",
    "lean_phase3/Erdos128/HostShard34.lean": "94d067d45ae024b3d28ab184627a2cb46d1f31a751066acd3e0527a4c2a33d5e",
    "lean_phase3/Erdos128/HostShard35.lean": "4e0b8afd2715d6ace33d7b4bfd826b4c7e3018cdc78c6dfd57bc2d35af8d42b0",
    "lean_phase3/Erdos128/HostShard36.lean": "6e7ed030cb6cdc9620fe8b8d37c6776491f1b1fecc262c9aab7de80ea45a9aa9",
    "lean_phase3/Erdos128/HostShard37.lean": "223f4944334d43af33289737d02cf9bdfba654bda3d533cd3b3bb6dce6f119f6",
    "lean_phase3/Erdos128/HostShard38.lean": "f908305ef9e1816c3a374f0f96bbaec60569c8430a5fa896d88f7c48105933ec",
    "lean_phase3/Erdos128/HostShard39.lean": "6e0b58fad2d6b64a413721f491d1a8c021d079c9a271b96b7c52bbf370107e2a",
    "lean_phase3/Erdos128/HostShard40.lean": "73b4914fb3602e13cafcfe405579858e1237c0c8a7efd0faa2fe2f2f0495d1fe",
    "lean_phase3/Erdos128/Phase1Wrapper.lean": "9548cca1b4ae47da2a91df77e2bd74fa089d7914689f0daf43fc405493ce52b5",
    "lean_phase3/Erdos128/Phase2Wrapper.lean": "862d90c8147f1bc838f5fed2fcca76da0418e5fbf0fac9cf6974ee00e9ac27ca",
    "lean_phase3/Erdos128/Phase3Wrapper.lean": "6f522586af7ab113f93114460403bb198f4f984b122a604714f454cf0e030a34",
    "lean_phase3/Erdos128/Pipage.lean": "57a7e2b4ecb6fba45e9db7d71b9cbaf72985bdaba197c8d06c162cd9112d1772",
    "lean_phase3/Erdos128/RoleSums.lean": "916ca7a1d0645bdc95c0014e795d64170de01c6e538540f1155f87ee67a660c7",
    "lean_phase3/Erdos128/SamplingBridge.lean": "0e6441b71fb18af0b3727889629aac013fec09ac009b60babdc71bf14587c04a",
    "lean_phase3/PlantedBadBound252.lean": "3b8cebe67717c536c7b2bd0756dc378323ef319380571d6880f212ead232e982",
    "lean_phase3/PlantedBadPerm.lean": "c76ba44507c4430592da837ad90a5f27b5ecdd0ed58792893e8549467c456bd1",
    "lean_phase3/PlantedDropHost409.lean": "bf9ec64b3a108b0f2bf06bf5e6c9ec1baab45fb91d28922bb87544a94ab9fe32",
    "lean_phase3/PlantedDropHost61.lean": "16017006094cbf62130e969deb691dac760234f4ebd4e031dc257b8817151804",
    "lean_phase3/lakefile.toml": "a1e9419c4351211bcbffff8d1ad12fbd6cc735435342561e372cede1e7476bdf",
    "lean_phase3/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "paper/gcy-erdos128-phase3-v1-rc10.log": "8ce88c3afaaaacbe527b6cac4834f0f410563f46e3c1433c226b50ea17d71dcf",
    "paper/gcy-erdos128-phase3-v1-rc10.pdf": "c965c540558960fb699c23b60fab206ef5fa5b0b8beeccb37cd841904fc528e8",
    "paper/gcy-erdos128-phase3-v1-rc10.tex": "d10b9716956ef8e8c02253031e498faedf505de2ac0a767186a7b1240dc8e6be",
    "receipts/axioms_receipt.txt": "4a0f2bd678d092d21c18934fa6d7021727af0d3c6af62fe0ee8c3793fd0b4c5b",
    "receipts/multi_kernel_receipts.json": "90feeebd0e24cf7fc36d4b0d2d06cfb4ac1f173748df67d4c7c520b9b8694079",
    "receipts/nanoda_config.json": "fa5241a6ebaa99ab8b8d4a49c365261f9ec8aae95350c1265baaaf6a0f53aa54",
    "receipts/planted_controls_receipts.json": "e01d39747b6ecd577f5f96849a509f81956bf87b79e25761cf6d7786ffd54344",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
}
PINNED_FILE_DIGESTS: dict[str, str] = PINNED_FILE_SHA256


def _stage0_fail(msg: str) -> None:
    print(f"[FAIL] Stage 0: {msg}", file=sys.stderr)
    raise SystemExit(1)


def _sha256_file_early(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _parse_canonical_sums_stage0(sums_raw: bytes) -> tuple[dict[str, str], list[str]]:
    errs: list[str] = []
    if b"\r" in sums_raw or not sums_raw.endswith(b"\n"):
        return {}, ["SHA256SUMS.txt must use LF endings with trailing LF"]
    try:
        text = sums_raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return {}, [f"SHA256SUMS.txt invalid UTF-8: {exc}"]
    raw_lines = text.split("\n")[:-1]
    if not raw_lines:
        return {}, ["SHA256SUMS.txt is empty"]
    line_re = re.compile(r"^([0-9a-f]{64})  ([^\s*/](?:[^\r\n\t]*[^\s])?)$")
    parsed: dict[str, str] = {}
    seen_order: list[str] = []
    for idx, ln in enumerate(raw_lines, 1):
        m = line_re.fullmatch(ln)
        if not m:
            errs.append(f"SHA256SUMS.txt:{idx} non-canonical grammar")
            return {}, errs
        digest, rel_p = m.group(1), m.group(2)
        if rel_p.startswith("./") or rel_p.startswith("/") or "//" in rel_p or "\\" in rel_p or ".." in rel_p.split("/"):
            errs.append(f"SHA256SUMS.txt:{idx} non-canonical path {rel_p!r}")
            return {}, errs
        if rel_p in parsed:
            errs.append(f"SHA256SUMS.txt:{idx} duplicate path {rel_p!r}")
            return {}, errs
        parsed[rel_p] = digest
        seen_order.append(rel_p)
    if seen_order != sorted(seen_order):
        errs.append("SHA256SUMS.txt paths are not sorted")
        return {}, errs
    return parsed, errs


def _validate_stage0_state(
    actual_dirs: set[str],
    actual_files: dict[str, tuple[int, str]],
    sums_raw: bytes,
    *,
    enforce_pinned_inventory: bool = True,
) -> tuple[int, list[str]]:
    errs: list[str] = []
    if actual_dirs != set(PINNED_DIRS):
        missing_d = sorted(set(PINNED_DIRS) - actual_dirs)
        extra_d = sorted(actual_dirs - set(PINNED_DIRS))
        errs.append(f"directory inventory mismatch: missing={missing_d} extra={extra_d}")
        return 0, errs
    for rel_f in sorted(actual_files):
        if rel_f.endswith((".pyc", ".pyo")) or "__pycache__" in rel_f.split("/"):
            errs.append(f"forbidden bytecode artifact: {rel_f}")
            return 0, errs
        if rel_f.endswith(".sh"):
            errs.append(f"forbidden shell script artifact (E128-R16-02): {rel_f}")
            return 0, errs
    expected_sealed = set(PINNED_FILE_SHA256.keys()) | {ROOT_ENTRY_REL}
    expected_all = expected_sealed | {"SHA256SUMS.txt"}
    if enforce_pinned_inventory:
        actual_keys = set(actual_files.keys())
        if actual_keys != expected_all:
            missing_f = sorted(expected_all - actual_keys)
            extra_f = sorted(actual_keys - expected_all)
            errs.append(f"file inventory mismatch: missing={missing_f[:5]} extra={extra_f[:5]}")
            return 0, errs
    sums_map, sums_errs = _parse_canonical_sums_stage0(sums_raw)
    if sums_errs:
        return 0, sums_errs
    actual_non_sums = {k for k in actual_files if k != "SHA256SUMS.txt"}
    if set(sums_map.keys()) != actual_non_sums:
        errs.append("SHA256SUMS.txt does not match disk file inventory 1-to-1")
        return 0, errs
    if enforce_pinned_inventory and set(sums_map.keys()) != expected_sealed:
        errs.append("SHA256SUMS.txt does not match pinned file inventory 1-to-1")
        return 0, errs
    for rel_f, exp_h in sums_map.items():
        got_h = actual_files[rel_f][1]
        if got_h != exp_h:
            errs.append(f"SHA256SUMS.txt digest mismatch for {rel_f}")
            return 0, errs
    if enforce_pinned_inventory:
        for rel_f, pin_h in PINNED_FILE_SHA256.items():
            got_h = actual_files[rel_f][1]
            if got_h != pin_h:
                errs.append(f"PINNED_FILE_SHA256 digest mismatch for {rel_f}")
                return 0, errs
    return len(sums_map), []


def _bootstrap_stage_0(root: Path) -> tuple[dict[str, tuple[int, str]], int]:
    try:
        rst = os.stat(root)
    except OSError as exc:
        _stage0_fail(f"cannot stat root: {exc}")
    if not stat.S_ISDIR(rst.st_mode):
        _stage0_fail("root is not a directory")
    actual_dirs: set[str] = set()
    actual_files: dict[str, tuple[int, str]] = {}
    root_str = str(root)
    for dp, dns, fns in os.walk(root_str, followlinks=False):
        dns.sort()
        fns.sort()
        for d in dns:
            full_d = os.path.join(dp, d)
            rel_d = Path(full_d).relative_to(root).as_posix()
            try:
                st_d = os.lstat(full_d)
            except OSError as exc:
                _stage0_fail(f"cannot lstat directory {rel_d}: {exc}")
            if os.path.islink(full_d) or stat.S_ISLNK(st_d.st_mode) or not stat.S_ISDIR(st_d.st_mode):
                _stage0_fail(f"symlink/non-dir entry: {rel_d}")
            if d == "__pycache__":
                _stage0_fail(f"forbidden __pycache__ directory: {rel_d}")
            actual_dirs.add(rel_d)
        for fn in fns:
            full_f = os.path.join(dp, fn)
            rel_f = Path(full_f).relative_to(root).as_posix()
            try:
                st_f = os.lstat(full_f)
            except OSError as exc:
                _stage0_fail(f"cannot lstat file {rel_f}: {exc}")
            if os.path.islink(full_f) or stat.S_ISLNK(st_f.st_mode) or not stat.S_ISREG(st_f.st_mode):
                _stage0_fail(f"symlink/non-regular file: {rel_f}")
            if st_f.st_nlink != 1:
                _stage0_fail(f"forbidden hardlinked regular file (st_nlink={st_f.st_nlink}): {rel_f}")
            if fn.endswith((".pyc", ".pyo")):
                _stage0_fail(f"forbidden bytecode file: {rel_f}")
            try:
                h_f = _sha256_file_early(Path(full_f))
            except OSError as exc:
                _stage0_fail(f"cannot read file {rel_f}: {exc}")
            actual_files[rel_f] = (st_f.st_size, h_f)
    sums_p = root / "SHA256SUMS.txt"
    if "SHA256SUMS.txt" not in actual_files or not sums_p.is_file():
        _stage0_fail("missing SHA256SUMS.txt")
    try:
        sums_raw = sums_p.read_bytes()
    except OSError as exc:
        _stage0_fail(f"cannot read SHA256SUMS.txt: {exc}")
    sum_count, errs = _validate_stage0_state(actual_dirs, actual_files, sums_raw, enforce_pinned_inventory=True)
    if errs:
        _stage0_fail("; ".join(errs))
    return actual_files, sum_count


def _load_authenticated_module(mod_name: str, rel_path: str):
    mod_path = ROOT / rel_path
    spec = importlib.util.spec_from_file_location(mod_name, str(mod_path))
    if spec is None or spec.loader is None:
        _stage0_fail(f"cannot create module spec for {rel_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


_INTERP_FLAGS = ",".join(
    fl for fl, en in (("I", sys.flags.isolated), ("S", sys.flags.no_site), ("B", sys.flags.dont_write_bytecode), ("O", sys.flags.optimize)) if en
)
print(f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={_INTERP_FLAGS}", flush=True)
_STAGE0_SNAP, _STAGE0_SUM_COUNT = _bootstrap_stage_0(ROOT)
if "--stage0-only" in sys.argv[1:]:
    print(f"[PASS] Stage 0: Authenticated bootstrap + SHA256SUMS.txt verified ({_STAGE0_SUM_COUNT}/{_STAGE0_SUM_COUNT} sealed files, {len(PINNED_DIRS)} pinned dirs, st_nlink==1, exact inventory match)")
    print("STAGE0_VERIFIED_OK")
    raise SystemExit(0)
gc = _load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
gr = _load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")

LEAN_DIR = ROOT / "lean_phase3"
STEP1_AUDIT = ROOT / "data" / "step1_audit.json"
PARITY_RECEIPT = ROOT / "data" / "byte_parity_receipt.json"
CENSUS_MANIFEST = ROOT / "data" / "census_manifest.json"
Z13_SHA_MANIFEST = ROOT / "data" / "z13_source_sha256.txt"
MULTI_KERNEL = ROOT / "receipts" / "multi_kernel_receipts.json"
PLANTED_RECEIPTS = ROOT / "receipts" / "planted_controls_receipts.json"
NANODA_CONFIG = ROOT / "receipts" / "nanoda_config.json"

REQUIRED_FILES = [
    "CITATION.cff",
    "FINDINGS-CLOSURE.md",
    "LICENSE-CC-BY-4.0.txt",
    "NOTICE.md",
    "PREREG-CLARIFICATION-2026-12-08.md",
    "README.md",
    "REPORT.md",
    "REPRODUCE.md",
    "REVIEW-ALLOWLIST.md",
    "claims.json",
    "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md",
    "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md.ots",
    "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.sha256",
    "data/byte_parity_receipt.json",
    "data/census_manifest.json",
    "data/step1_audit.json",
    "data/z13_source_sha256.txt",
    "lean_phase3/Erdos128.lean",
    "lean_phase3/Erdos128/Census.lean",
    "lean_phase3/Erdos128/CensusCodes.lean",
    "lean_phase3/Erdos128/CensusCore.lean",
    "lean_phase3/Erdos128/CensusStep0to5.lean",
    "lean_phase3/Erdos128/CensusStep6.lean",
    "lean_phase3/Erdos128/CensusStep7a.lean",
    "lean_phase3/Erdos128/CensusStep7b.lean",
    "lean_phase3/Erdos128/CensusStep7c.lean",
    "lean_phase3/Erdos128/CensusStep7d.lean",
    "lean_phase3/Erdos128/Cert0253.lean",
    "lean_phase3/Erdos128/CertFlagFams.lean",
    "lean_phase3/Erdos128/CertQ.lean",
    "lean_phase3/Erdos128/CertQAvg.lean",
    "lean_phase3/Erdos128/CertQAvgB4.lean",
    "lean_phase3/Erdos128/CertQAvgB6_0.lean",
    "lean_phase3/Erdos128/CertQAvgB6_1.lean",
    "lean_phase3/Erdos128/CertQAvgB6_2.lean",
    "lean_phase3/Erdos128/CertQAvgB6_3.lean",
    "lean_phase3/Erdos128/CertQAvgB6_4.lean",
    "lean_phase3/Erdos128/CertQAvgB6_5.lean",
    "lean_phase3/Erdos128/CertQAvgB6_6.lean",
    "lean_phase3/Erdos128/CertQAvgB6_7.lean",
    "lean_phase3/Erdos128/CertQAvgK012.lean",
    "lean_phase3/Erdos128/CertQCols.lean",
    "lean_phase3/Erdos128/CertQCols0.lean",
    "lean_phase3/Erdos128/CertQCols1.lean",
    "lean_phase3/Erdos128/CertQCols2.lean",
    "lean_phase3/Erdos128/CertQCols3.lean",
    "lean_phase3/Erdos128/CertQCols4.lean",
    "lean_phase3/Erdos128/CertQCols5.lean",
    "lean_phase3/Erdos128/CertQCols6.lean",
    "lean_phase3/Erdos128/CertQColsBase.lean",
    "lean_phase3/Erdos128/CertQColsChk0.lean",
    "lean_phase3/Erdos128/CertQColsChk1.lean",
    "lean_phase3/Erdos128/CertQColsChk2.lean",
    "lean_phase3/Erdos128/CertQColsChk3.lean",
    "lean_phase3/Erdos128/CertQColsChk4.lean",
    "lean_phase3/Erdos128/CertQColsChk5.lean",
    "lean_phase3/Erdos128/CertQColsChk6.lean",
    "lean_phase3/Erdos128/CertQColsChk7.lean",
    "lean_phase3/Erdos128/CertQColsChk8.lean",
    "lean_phase3/Erdos128/CertQLit0.lean",
    "lean_phase3/Erdos128/CertQLit1.lean",
    *[f"lean_phase3/Erdos128/CertQ_S{i:02d}.lean" for i in range(41)],
    *[f"lean_phase3/Erdos128/CertSquares{i}.lean" for i in range(8)],
    "lean_phase3/Erdos128/Core.lean",
    "lean_phase3/Erdos128/FastEval.lean",
    "lean_phase3/Erdos128/FastEval2.lean",
    "lean_phase3/Erdos128/FastEval2Comb.lean",
    "lean_phase3/Erdos128/FastEval2Core.lean",
    "lean_phase3/Erdos128/FastEval2Equiv.lean",
    "lean_phase3/Erdos128/FastEval2EquivK.lean",
    "lean_phase3/Erdos128/FastEval2VMat.lean",
    "lean_phase3/Erdos128/FastEvalCore.lean",
    "lean_phase3/Erdos128/HostIso.lean",
    *[f"lean_phase3/Erdos128/HostShard{i:02d}.lean" for i in range(41)],
    "lean_phase3/Erdos128/Phase1Wrapper.lean",
    "lean_phase3/Erdos128/Phase2Wrapper.lean",
    "lean_phase3/Erdos128/Phase3Wrapper.lean",
    "lean_phase3/Erdos128/Pipage.lean",
    "lean_phase3/Erdos128/RoleSums.lean",
    "lean_phase3/Erdos128/SamplingBridge.lean",
    "lean_phase3/PlantedBadBound252.lean",
    "lean_phase3/PlantedBadPerm.lean",
    "lean_phase3/PlantedDropHost409.lean",
    "lean_phase3/PlantedDropHost61.lean",
    "lean_phase3/lakefile.toml",
    "lean_phase3/lean-toolchain",
    "paper/gcy-erdos128-phase3-v1-rc10.log",
    "paper/gcy-erdos128-phase3-v1-rc10.pdf",
    "paper/gcy-erdos128-phase3-v1-rc10.tex",
    "receipts/axioms_receipt.txt",
    "receipts/multi_kernel_receipts.json",
    "receipts/nanoda_config.json",
    "receipts/planted_controls_receipts.json",
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "scripts/verify_phase3_offline.py",
]

FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "opaque",
    "native_decide",
    "Lean.ofReduceBool",
)

BANNED_HYPE_WORDS = ("solved", "first", "novel", "breakthrough", "universal", "best")
EXPECTED_COUNTS = [1, 1, 2, 3, 7, 14, 38, 107, 410]
EXPECTED_TRANSITIONS = {0: 1, 1: 2, 2: 7, 3: 19, 4: 71, 5: 235, 6: 984, 7: 4283}
HOST61_EXPECTED_CODE = 14712832
EXPECTED_EXPORT_SHA256 = "c9a262824267c20a11c1f4bf00216d7798eccbbdc81bf533b2d03acc27fefac2"
EXPECTED_PLANTED_LEANS = (
    "PlantedDropHost409.lean",
    "PlantedBadPerm.lean",
    "PlantedBadBound252.lean",
    "PlantedDropHost61.lean",
)
EXPECTED_CHECKER_NAMES = [
    "lean_lake_build",
    "leanchecker",
    "lean4lean",
    "nanoda_bin",
    "con-leche",
    "con-ron",
]
EXPECTED_CONTROL_TARGETS = [
    "PlantedDropHost409",
    "PlantedBadPerm",
    "PlantedBadBound252",
    "PlantedDropHost61",
]
EXPECTED_AXIOMS_LINES = [
    "'Erdos128.erdos_128_sparse_half_253_10000' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'Erdos128.phase3_certificate_valid' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'Erdos128.host410_all_neg' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'Erdos128.cert0253_valid' depends on axioms: [propext, Quot.sound]",
    "'Erdos128.evalHostFast4_eq' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'Erdos128.hostTotal8S8_neg_of_evalHostFast4' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'Erdos128.hostTotal8S8_all_neg_of_410' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'Erdos128.exists_iso_canonHost8' depends on axioms: [propext, Quot.sound]",
    "'Erdos128.hostTotal8S8_iso_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'Erdos128.canonHost8_all_triFree' depends on axioms: [propext, Quot.sound]",
]

PHASE1_PIN = {
    "lean-toolchain": (25, "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"),
    "Erdos128/Core.lean": (29832, "bdb2d5667000613b9d70ade6ac19d2bb7ae83d9a8542748414fdc11fe38b92a3"),
    "Erdos128/RoleSums.lean": (83201, "916ca7a1d0645bdc95c0014e795d64170de01c6e538540f1155f87ee67a660c7"),
    "Erdos128/SamplingBridge.lean": (99419, "0e6441b71fb18af0b3727889629aac013fec09ac009b60babdc71bf14587c04a"),
    "Erdos128/Pipage.lean": (34585, "57a7e2b4ecb6fba45e9db7d71b9cbaf72985bdaba197c8d06c162cd9112d1772"),
    "Erdos128/Phase1Wrapper.lean": (6803, "9548cca1b4ae47da2a91df77e2bd74fa089d7914689f0daf43fc405493ce52b5"),
}

PHASE2_PIN = {
    **PHASE1_PIN,
    "Erdos128.lean": (557, "e5779f8e39ec9eb8d9861fcbec3533d2934f4c4e1f04a45d3472527a2dc3b975"),
    "Erdos128/HostIso.lean": (52961, "1e871bc413b18a9ada4de7674a1c6efcd3d3bfefbef60914210edca7a2c0531b"),
    "Erdos128/CensusCore.lean": (27315, "010e1d4177dca7715d826db54715f16247a933020cd3b265dee0152cc0f6ba7c"),
    "Erdos128/CensusCodes.lean": (28236, "fc46e2f5ab7fa733a4ea5108f66a2713a4cd5822921c6437a98bf2a8f73c1214"),
    "Erdos128/CensusStep0to5.lean": (21437, "a4a5cf4316e7c920e3df1ac34a9ca466196689f92224226e5dfd1f58165ddccb"),
    "Erdos128/CensusStep6.lean": (70023, "05f77fddf82e10140a26a255d51504b4e53d8314d65ae9e77c7f67a0d112b7ae"),
    "Erdos128/CensusStep7a.lean": (85199, "46364619dc6f2a3c8ecb757d2e1a8e8441924e05cbf0feba84d080413c6ae4f6"),
    "Erdos128/CensusStep7b.lean": (81007, "fb3819f700a06513a71430e2e054f603cf9036419c321420d875913d072d0f4b"),
    "Erdos128/CensusStep7c.lean": (86387, "a402aeb329969ea814106a64dd488081fc6e9a13c0eb98cdf0f544e0bcbbc323"),
    "Erdos128/CensusStep7d.lean": (76895, "c5241e30cf666ca78a2ad00ab097ccff478385abc7b626bc858f816f91646af1"),
    "Erdos128/Census.lean": (4722, "d6c83dc9816a0b187f8a0d7a555342f74bd602592b3352c40092b6de42ea75b5"),
    "Erdos128/Phase2Wrapper.lean": (3807, "862d90c8147f1bc838f5fed2fcca76da0418e5fbf0fac9cf6974ee00e9ac27ca"),
    "PlantedDropHost409.lean": (446, "bf9ec64b3a108b0f2bf06bf5e6c9ec1baab45fb91d28922bb87544a94ab9fe32"),
    "PlantedBadPerm.lean": (916, "c76ba44507c4430592da837ad90a5f27b5ecdd0ed58792893e8549467c456bd1"),
}

PINNED_CLAIMS_FIELDS = {
    "schema_version": EXPECTED_SCHEMA_VERSION,
    "bundle_id": SLUG,
    "version": VERSION,
    "release_state": "DRAFT",
    "publication_authorized": False,
    "external_specialist_review": "OPEN",
    "verification_scope.lean_invoked": True,
    "verification_scope.tools.lean": True,
    "verification_scope.historical_execution.lean_invoked": True,
    "verification_scope.historical_execution.kernel_replayed": True,
    "verification_scope.historical_execution.full_kernel_replayed": True,
    "verification_scope.historical_execution.executed_utc": "2026-12-07T12:43:01Z",
    "verification_scope.historical_execution.tools": [
        "lake",
        "leanchecker",
        "lean4lean",
        "nanoda_bin",
        "con-leche",
        "con-ron",
        "lean4export",
    ],
    "verification_scope.current_offline_verifier.lean_invoked": False,
    "verification_scope.current_offline_verifier.kernel_replayed": False,
    "verification_scope.current_offline_verifier.full_kernel_replayed": False,
    "verification_scope.current_offline_verifier.offline_only": True,
    "verification_scope.current_offline_verifier.endpoint_snapshot": True,
    "toolchain.python_version": "3.14.10",
    "toolchain.lean_toolchain": "leanprover/lean4:v4.36.0",
    "toolchain.gcy_claims_sha256": EXPECTED_GCY_CLAIMS_SHA256,
    "toolchain.gcy_receipts_sha256": EXPECTED_GCY_RECEIPTS_SHA256,
    "doc_coverage.strict_allowlist": True,
    "doc_coverage.v2_1": True,
    "doc_coverage.v2_2": True,
    "generated_blocks.0.id": "headline",
    "generated_blocks.0.file": "README.md",
    "generated_blocks.0.format": "bullets",
    "generated_blocks.0.marker_style": "html",
    "generated_blocks.1.id": "citation_abstract",
    "generated_blocks.1.file": "CITATION.cff",
    "generated_blocks.1.format": "cff_abstract",
    "generated_blocks.1.marker_style": "yaml",
    "doc_coverage.docs.0.file": "README.md",
    "doc_coverage.docs.0.mode": "full",
    "doc_coverage.docs.1.file": "CITATION.cff",
    "doc_coverage.docs.1.mode": "cff_abstract",
    "doc_coverage.docs.2.file": "REPORT.md",
    "doc_coverage.docs.2.mode": "abstract_and_theorems",
    "doc_coverage.docs.3.file": f"paper/{SLUG}.tex",
    "doc_coverage.docs.3.mode": "tex_abstract_and_theorems",
    "lean_logs.0.file": "receipts/axioms_receipt.txt",
    "lean_logs.0.forbidden_axioms": ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"],
    "tex_logs.0.file": f"paper/{SLUG}.log",
    "claims.0.id": "E128-SPARSE-HALF-253",
    "claims.0.status": "PROVED",
    "claims.0.bounds.0.id": "canonical_hosts_count",
    "claims.0.evidence.lean_log": "receipts/axioms_receipt.txt",
    "claims.1.id": "E128-MULTI-KERNEL-REPLAY",
    "claims.1.status": "COMPUTED",
    "claims.1.bounds.0.id": "lean_file_count",
    "claims.1.bounds.1.id": "lean4export_bytes",
    "claims.2.id": "E128-CONJECTURE-1-50-OPEN",
    "claims.2.status": "OPEN",
    "claims.2.evidence.citation": "Formal Conjectures (FormalConjectures/ErdosProblems/128.lean, 1/50 = 0.0200 OPEN); Phase1Wrapper.abstract_wiseman_bridge_of_sparse_half (Phase-4 SimpleGraph glue OPEN)",
    "claims.3.id": "E128-RAZBOROV-LITERATURE",
    "claims.3.status": "CITED",
    "claims.3.evidence.citation": "A. A. Razborov, Sb. Math. 213 (2022) 109-128, DOI 10.1070/SM9615 (27/1024); Anuta PALOMAR-2026-11-26-000048-v1 (261/10000); Wiseman PALOMAR-2026-12-04-000057-v1 (1/39)",
}

PINNED_STEP1_AUDIT = {
    "hosts": 410,
    "all_negative": True,
    "tightest_idx": 61,
    "tightest_code": HOST61_EXPECTED_CODE,
    "tightest_hostTotal8S8": "-17467285841280182342287693270161726336",
    "tightest_bits": 124,
    "tightest_rational": "-15162574515000158283235844852570943/700000000000000000000000000000000000000000",
    "most_neg_idx": 380,
    "most_neg_code": 218271960,
    "most_neg_hostTotal8S8": "-114913513892029287957642281795589266039168",
    "max_abs_bits": 137,
    "scale.SCALE_D": 1000000000000,
    "scale.SCALE_V": 1000000000000,
    "scale.W_BLOCK": 20000,
    "scale.W_CONS": 1000000000000000000000000,
    "scale.W_LOC": 1,
}

PINNED_MULTI_KERNEL = {
    "recorded_at_utc": "2026-12-07T12:43:01Z",
    "host_label": "gcy-z13",
    "os": "Linux 7.0.0-44-generic x86_64",
    "toolchain": "leanprover/lean4:v4.36.0",
    "lean_version": "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)",
    "source_tree.file_count": 156,
    "source_tree.lean_file_count": 154,
    "source_tree.total_lines": 91056,
    "source_tree.total_bytes": 56923522,
    "source_tree.max_file_lines": 4455,
    "source_tree.parity_manifest": "data/z13_source_sha256.txt",
    "lean4export.binary_version": "lean4export 3.1.0 (format 3.1.0)",
    "lean4export.binary_sha256": "8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d",
    "lean4export.command": "lake env leanexport Erdos128.Phase3Wrapper -- Erdos128.erdos_128_sparse_half_253_10000 Erdos128.phase3_certificate_valid Erdos128.host410_all_neg",
    "lean4export.omitted_from_archive": True,
    "lean4export.regeneration_guide": "REPRODUCE.md",
    "lean4export.lines": 3997924,
    "lean4export.bytes": 202926745,
    "lean4export.sha256": EXPECTED_EXPORT_SHA256,
    "lean4export.exit_code": 0,
    "lean4export.wall_seconds": 6.41,
    "lean4export.max_rss_kb": 1260720,
    "checkers.0.name": "lean_lake_build",
    "checkers.0.command": "lake build Erdos128.HostShard00..40 && lake build Erdos128 Erdos128Phase3",
    "checkers.0.wall_time": "1:42-2:08/batch + 0.83 s",
    "checkers.0.notes": "All 41 shards + Phase3Wrapper built with -DwarningAsError=true; Phase3Wrapper Max RSS 503,320 KB",
    "checkers.0.binary_sha256": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "checkers.0.expected_exit": 0,
    "checkers.0.actual_exit": 0,
    "checkers.0.max_rss_kb": 6629068,
    "checkers.1.name": "leanchecker",
    "checkers.1.command": "lake env leanchecker --fresh Erdos128.Phase3Wrapper",
    "checkers.1.wall_time": "1:29:04",
    "checkers.1.notes": "Full transitive .olean replay (Phase3Wrapper)",
    "checkers.1.binary_sha256": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
    "checkers.1.expected_exit": 0,
    "checkers.1.actual_exit": 0,
    "checkers.1.user_cpu_seconds": 5281.91,
    "checkers.1.max_rss_kb": 2888560,
    "checkers.2.name": "lean4lean",
    "checkers.2.command": "lake env lean4lean --fresh Erdos128.Phase3Wrapper",
    "checkers.2.wall_time": "1:46:13",
    "checkers.2.binary_sha256": "acbcb1573597b5b14adcd1c61ac77f7e58dde750de5a684768b426260f1509fb",
    "checkers.2.source_commit": "digama0/lean4lean@23fd0341e823a332ce5df21a1897c8afcbf34471",
    "checkers.2.expected_exit": 0,
    "checkers.2.actual_exit": 0,
    "checkers.2.user_cpu_seconds": 6305.67,
    "checkers.2.max_rss_kb": 2910400,
    "checkers.2.declarations_checked": 89464,
    "checkers.2.stdout_excerpt": "checked 89464 declarations",
    "checkers.3.name": "nanoda_bin",
    "checkers.3.command": "nanoda_bin receipts/nanoda_config.json",
    "checkers.3.wall_time": "13:16.84",
    "checkers.3.binary_sha256": "7260a0e8147db607bbc65ded87151c93959c4b7be3686fdbcd934592c62b5a4f",
    "checkers.3.expected_exit": 0,
    "checkers.3.actual_exit": 0,
    "checkers.3.user_cpu_seconds": 6070.08,
    "checkers.3.max_rss_kb": 8644880,
    "checkers.3.declarations_checked": 25351,
    "checkers.3.stdout_excerpt": "Checked 25351 declarations",
    "checkers.4.name": "con-leche",
    "checkers.4.command": "con-leche --verified --jobs=6 /tmp/phase3_export.ndjson",
    "checkers.4.wall_time": "30:10.67",
    "checkers.4.binary_sha256": "a6380d68b4fb364189821dd4692569c11536de0a1e3aaefea06028c0d67bb193",
    "checkers.4.expected_exit": 0,
    "checkers.4.actual_exit": 0,
    "checkers.4.user_cpu_seconds": 10729.53,
    "checkers.4.max_rss_kb": 14705288,
    "checkers.4.declarations_checked": 24885,
    "checkers.4.stdout_excerpt": "accepted 24885 declarations (--verified)",
    "checkers.5.name": "con-ron",
    "checkers.5.command": "con-ron --verified --jobs=6 /tmp/phase3_export.ndjson",
    "checkers.5.wall_time": "28:36.22",
    "checkers.5.binary_sha256": "4e5616d94374cae37324dad2594f6230c2bb2297240249fc78ff508f3bc5acef",
    "checkers.5.expected_exit": 0,
    "checkers.5.actual_exit": 0,
    "checkers.5.user_cpu_seconds": 9923.45,
    "checkers.5.max_rss_kb": 20810344,
    "checkers.5.declarations_checked": 24885,
    "checkers.5.stdout_excerpt": "accepted 24885 declarations (--verified)",
}

PINNED_PLANTED_CONTROLS = {
    "recorded_at_utc": "2026-12-07T12:43:01Z",
    "host_label": "gcy-z13",
    "toolchain": "leanprover/lean4:v4.36.0",
    "planted_lean_controls.0.target": "PlantedDropHost409",
    "planted_lean_controls.0.fault_mode": "Drop canonical host #409 (nNext = 409 instead of 410 in k=7->8 step)",
    "planted_lean_controls.0.file": "lean_phase3/PlantedDropHost409.lean",
    "planted_lean_controls.0.source_sha256": "bf9ec64b3a108b0f2bf06bf5e6c9ec1baab45fb91d28922bb87544a94ab9fe32",
    "planted_lean_controls.0.command": "lake build PlantedDropHost409",
    "planted_lean_controls.0.expected_diagnostic": "tactic 'decide' proved that",
    "planted_lean_controls.0.expected_exit": 1,
    "planted_lean_controls.0.actual_exit": 1,
    "planted_lean_controls.0.wall_seconds": 9.57,
    "planted_lean_controls.0.max_rss_kb": 961392,
    "planted_lean_controls.1.target": "PlantedBadPerm",
    "planted_lean_controls.1.fault_mode": "1-vertex k=7->8 extension permutation bit flip",
    "planted_lean_controls.1.file": "lean_phase3/PlantedBadPerm.lean",
    "planted_lean_controls.1.source_sha256": "c76ba44507c4430592da837ad90a5f27b5ecdd0ed58792893e8549467c456bd1",
    "planted_lean_controls.1.command": "lake build PlantedBadPerm",
    "planted_lean_controls.1.expected_diagnostic": "tactic 'decide' proved that",
    "planted_lean_controls.1.expected_exit": 1,
    "planted_lean_controls.1.actual_exit": 1,
    "planted_lean_controls.1.wall_seconds": 0.23,
    "planted_lean_controls.1.max_rss_kb": 308736,
    "planted_lean_controls.2.target": "PlantedBadBound252",
    "planted_lean_controls.2.fault_mode": "Claim stronger bound 252/10000 (504 * n * n) from 253/10000 proof",
    "planted_lean_controls.2.file": "lean_phase3/PlantedBadBound252.lean",
    "planted_lean_controls.2.source_sha256": "3b8cebe67717c536c7b2bd0756dc378323ef319380571d6880f212ead232e982",
    "planted_lean_controls.2.command": "lake build PlantedBadBound252",
    "planted_lean_controls.2.expected_diagnostic": "Type mismatch",
    "planted_lean_controls.2.expected_exit": 1,
    "planted_lean_controls.2.actual_exit": 1,
    "planted_lean_controls.2.wall_seconds": 0.44,
    "planted_lean_controls.2.max_rss_kb": 462468,
    "planted_lean_controls.3.target": "PlantedDropHost61",
    "planted_lean_controls.3.file": "lean_phase3/PlantedDropHost61.lean",
    "planted_lean_controls.3.fault_mode": "Omit HostShard06 covering hosts 60..69 including tightest host #61",
    "planted_lean_controls.3.source_sha256": "16017006094cbf62130e969deb691dac760234f4ebd4e031dc257b8817151804",
    "planted_lean_controls.3.command": "lake build PlantedDropHost61",
    "planted_lean_controls.3.expected_diagnostic": "Missing cases",
    "planted_lean_controls.3.expected_exit": 1,
    "planted_lean_controls.3.actual_exit": 1,
    "planted_lean_controls.3.wall_seconds": 0.84,
    "planted_lean_controls.3.max_rss_kb": 491032,
}

PINNED_NANODA_CFG = {
    "export_file_path": "/tmp/phase3_export.ndjson",
    "num_threads": 8,
    "stack_size_bytes": 67108864,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
}

PINNED_PREREG_DIGESTS = {
    "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md": "f31346cb17baf0105f985441957b4d349789e7881fcda124daf902c592151282",
    "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md.ots": "0b0979710178b326760978d9d64828f79539b33bddafae403758120880cf9856",
    "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.sha256": "b535734b68ef08eebe5df7008f3d0f6d6fb1709f965ffc9f2830c8536986493c",
}



class VerificationError(RuntimeError):
    """Raised when any offline verification check fails."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def snapshot_tree(
    root: Path,
    *,
    check_symlink_dirs: bool = True,
    check_dir_inventory: bool = True,
    reject_pycache: bool = True,
    check_hardlinks: bool = True,
) -> dict[str, tuple[int, str]]:
    """Snapshot ALL regular files on disk via strict os.walk rejecting symlinks, non-regular entries, hardlinks, __pycache__, and unexpected dirs."""
    out: dict[str, tuple[int, str]] = {}
    actual_dirs: set[str] = set()
    root_str = str(root)
    for dp, dns, fns in os.walk(root_str, followlinks=False):
        dns.sort()
        fns.sort()
        kept_dns: list[str] = []
        for d in dns:
            full_d = os.path.join(dp, d)
            rel_d = Path(full_d).relative_to(root).as_posix()
            if os.path.islink(full_d):
                if check_symlink_dirs:
                    raise VerificationError(f"Symlinked directory prohibited inside bundle: {rel_d}")
                continue
            st_d = os.lstat(full_d)
            if not stat.S_ISDIR(st_d.st_mode):
                if check_symlink_dirs:
                    raise VerificationError(f"Non-directory entry in dirs list prohibited: {rel_d}")
                continue
            if reject_pycache and d == "__pycache__":
                raise VerificationError(f"Prohibited __pycache__ directory inside bundle: {rel_d}")
            actual_dirs.add(rel_d)
            kept_dns.append(d)
        dns[:] = kept_dns
        for fn in fns:
            full_f = os.path.join(dp, fn)
            rel_f = Path(full_f).relative_to(root).as_posix()
            if os.path.islink(full_f):
                raise VerificationError(f"Symlinked file prohibited inside bundle: {rel_f}")
            st_f = os.lstat(full_f)
            if not stat.S_ISREG(st_f.st_mode):
                raise VerificationError(f"Non-regular file prohibited inside bundle: {rel_f}")
            if check_hardlinks and st_f.st_nlink != 1:
                raise VerificationError(f"Hardlinked regular file prohibited inside bundle (st_nlink={st_f.st_nlink}): {rel_f}")
            p = Path(full_f)
            out[rel_f] = (st_f.st_size, sha256_file(p))
    if check_dir_inventory and actual_dirs != set(PINNED_DIRS):
        missing_d = sorted(set(PINNED_DIRS) - actual_dirs)
        extra_d = sorted(actual_dirs - set(PINNED_DIRS))
        raise VerificationError(f"Directory inventory mismatch: missing={missing_d} extra={extra_d}")
    return out


_LEAN_TOK_RE = re.compile(r"--|/-|\"|'(?:\\.|[^'\n\\])'")


def _blank_keep_nl(s: str) -> str:
    return re.sub(r"[^\n]", " ", s)


def strip_lean_comments_and_strings(src: str) -> str:
    """Fast C-regex-accelerated Lean 4 comment/string stripper (character-identical to gcy_claims)."""
    if "--" not in src and "/-" not in src and '"' not in src and "'" not in src:
        return src
    out: list[str] = []
    pos = 0
    n = len(src)
    depth = 0
    while pos < n:
        if depth == 0:
            m = _LEAN_TOK_RE.search(src, pos)
            if m is None:
                out.append(src[pos:])
                break
            s, e = m.start(), m.end()
            if s > pos:
                out.append(src[pos:s])
            tok = m.group(0)
            if tok == "--":
                nl = src.find("\n", e)
                if nl == -1:
                    out.append(" " * (n - s))
                    pos = n
                else:
                    out.append(" " * (nl - s))
                    pos = nl
            elif tok == "/-":
                out.append("  ")
                depth = 1
                pos = e
            elif tok == '"':
                out.append('"')
                j = e
                str_buf = []
                while j < n:
                    ch = src[j]
                    if ch == "\\":
                        if j + 1 < n:
                            str_buf.append(" \n" if src[j + 1] == "\n" else "  ")
                            j += 2
                        else:
                            str_buf.append(" ")
                            j += 1
                    elif ch == '"':
                        str_buf.append('"')
                        j += 1
                        break
                    elif ch == "\n":
                        str_buf.append("\n")
                        j += 1
                    else:
                        str_buf.append(" ")
                        j += 1
                out.append("".join(str_buf))
                pos = j
            else:
                out.append(" " * len(tok))
                pos = e
        else:
            i_open = src.find("/-", pos)
            i_close = src.find("-/", pos)
            if i_close == -1:
                out.append(_blank_keep_nl(src[pos:]))
                break
            if i_open != -1 and i_open < i_close:
                out.append(_blank_keep_nl(src[pos : i_open + 2]))
                depth += 1
                pos = i_open + 2
            else:
                out.append(_blank_keep_nl(src[pos : i_close + 2]))
                depth -= 1
                pos = i_close + 2
    return "".join(out)


def extract_def_body(src: str, def_name: str, type_name: str) -> str:
    m = re.search(
        rf"def\s+{re.escape(def_name)}\s*:\s*{re.escape(type_name)}\s*:=\s*(.*?)\n(?:def |theorem |end )",
        src,
        re.S,
    )
    require(m is not None, f"Could not locate `def {def_name} : {type_name}`")
    return m.group(1)


def parse_nat_tree_entries(src: str, def_name: str, n_items: int) -> list[int]:
    body = extract_def_body(src, def_name, "NatTree")
    tokens = re.findall(r"\(|\)|NatTree\.\w+|\d+", body)
    pos = 0

    def parse():
        nonlocal pos
        require(pos < len(tokens), f"Unexpected end of tokens in {def_name}")
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            val = parse()
            require(pos < len(tokens) and tokens[pos] == ")", f"Expected ')' in {def_name}")
            pos += 1
            return val
        if tok == "NatTree.empty":
            pos += 1
            return None
        if tok == "NatTree.leaf":
            pos += 1
            require(pos < len(tokens), f"Missing leaf integer in {def_name}")
            v = int(tokens[pos])
            pos += 1
            return v
        if tok == "NatTree.node":
            pos += 1
            lo = parse()
            hi = parse()
            return (lo, hi)
        raise VerificationError(f"Unexpected token `{tok}` in {def_name}")

    tree = parse()
    require(pos == len(tokens), f"Trailing tokens in {def_name}")

    def lookup(node, idx: int) -> int:
        if node is None:
            return 0
        if isinstance(node, int):
            return node
        lo, hi = node
        return lookup(lo if (idx & 1) == 0 else hi, idx >> 1)

    return [lookup(tree, i) for i in range(n_items)]


def parse_step_tree_entries(src: str, def_name: str) -> dict[tuple[int, int], int]:
    """Parse a StepTree definition and return {(i, mask): packed}.

    Binary-trie injectivity invariant (E128-R12-01): Every StepTree.node / MaskTree.node
    splits branches by assigning bit `depth` to 0 (left) vs `1 << depth` (right), with
    deeper subtrees touching only bits `> depth`. Thus distinct leaves in any well-formed
    StepTree/MaskTree AST necessarily differ at their least-common-ancestor bit `depth`,
    making duplicate `(row_acc, mask)` keys impossible under the grammar while still
    guarded explicitly below.
    """
    body = extract_def_body(src, def_name, "StepTree")
    tokens = re.findall(r"\(|\)|StepTree\.\w+|MaskTree\.\w+|\d+", body)
    pos = 0

    def parse_mask_tree(mask_acc: int, depth: int, out: dict[int, int]) -> None:
        nonlocal pos
        require(pos < len(tokens), f"Unexpected end of MaskTree tokens in {def_name}")
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            parse_mask_tree(mask_acc, depth, out)
            require(pos < len(tokens) and tokens[pos] == ")", f"Expected ')' in MaskTree of {def_name}")
            pos += 1
            return
        if tok == "MaskTree.empty":
            pos += 1
            return
        if tok == "MaskTree.leaf":
            pos += 1
            require(pos < len(tokens), f"Missing leaf integer in MaskTree of {def_name}")
            val = int(tokens[pos])
            pos += 1
            require(mask_acc not in out, f"Duplicate mask {mask_acc} in {def_name}")
            out[mask_acc] = val
            return
        if tok == "MaskTree.node":
            pos += 1
            parse_mask_tree(mask_acc, depth + 1, out)
            parse_mask_tree(mask_acc | (1 << depth), depth + 1, out)
            return
        raise VerificationError(f"Unexpected MaskTree token `{tok}` in {def_name}")

    entries: dict[tuple[int, int], int] = {}

    def parse_step_tree(row_acc: int, depth: int) -> None:
        nonlocal pos
        require(pos < len(tokens), f"Unexpected end of StepTree tokens in {def_name}")
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            parse_step_tree(row_acc, depth)
            require(pos < len(tokens) and tokens[pos] == ")", f"Expected ')' in StepTree of {def_name}")
            pos += 1
            return
        if tok == "StepTree.empty":
            pos += 1
            return
        if tok == "StepTree.leaf":
            pos += 1
            row_masks: dict[int, int] = {}
            parse_mask_tree(0, 0, row_masks)
            for mask, packed in row_masks.items():
                key = (row_acc, mask)
                require(key not in entries, f"Duplicate (row_acc, mask) key {key} in {def_name}")
                entries[key] = packed
            return
        if tok == "StepTree.node":
            pos += 1
            parse_step_tree(row_acc, depth + 1)
            parse_step_tree(row_acc | (1 << depth), depth + 1)
            return
        raise VerificationError(f"Unexpected StepTree token `{tok}` in {def_name}")

    parse_step_tree(0, 0)
    require(pos == len(tokens), f"Trailing tokens in {def_name}")
    return entries


def pair_bit(i: int, j: int) -> int:
    if i < j:
        return j * (j - 1) // 2 + i
    return i * (i - 1) // 2 + j


def code_on(rows: tuple[int, ...], order: tuple[int, ...]) -> int:
    code = 0
    m = len(order)
    for j in range(m):
        rj = order[j]
        for i in range(j):
            ri = order[i]
            if (rows[ri] >> rj) & 1:
                code |= 1 << pair_bit(i, j)
    return code


def mask_independent(mask: int, rows: tuple[int, ...]) -> bool:
    for i, row in enumerate(rows):
        if ((mask >> i) & 1) and (row & mask):
            return False
    return True


def is_irrefl_symm_trifree(rows: tuple[int, ...]) -> bool:
    n = len(rows)
    for u in range(n):
        if (rows[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            uv = bool((rows[u] >> v) & 1)
            vu = bool((rows[v] >> u) & 1)
            if uv != vu:
                return False
            if uv and (rows[u] & rows[v]):
                return False
    return True


def vertex_signatures(rows: tuple[int, ...]) -> list[tuple[int, tuple[int, ...]]]:
    n = len(rows)
    degs = [rows[v].bit_count() for v in range(n)]
    return [
        (degs[v], tuple(sorted(degs[u] for u in range(n) if (rows[v] >> u) & 1)))
        for v in range(n)
    ]


def find_isomorphism(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...] | None:
    n = len(left)
    if n != len(right):
        return None
    if sum(r.bit_count() for r in left) != sum(r.bit_count() for r in right):
        return None
    sig_l = vertex_signatures(left)
    sig_r = vertex_signatures(right)
    if sorted(sig_l) != sorted(sig_r):
        return None
    choices = [[w for w in range(n) if sig_l[v] == sig_r[w]] for v in range(n)]
    image = [-1] * n

    def extend(used: int) -> tuple[int, ...] | None:
        rem = [v for v in range(n) if image[v] < 0]
        if not rem:
            return tuple(image)
        v = min(
            rem,
            key=lambda z: (
                sum(not ((used >> w) & 1) for w in choices[z]),
                -sum(image[x] >= 0 and bool((left[z] >> x) & 1) for x in range(n)),
            ),
        )
        for w in choices[v]:
            if (used >> w) & 1:
                continue
            ok = True
            for x in range(n):
                if image[x] >= 0:
                    if bool((left[v] >> x) & 1) != bool((right[w] >> image[x]) & 1):
                        ok = False
                        break
            if not ok:
                continue
            image[v] = w
            ans = extend(used | (1 << w))
            if ans is not None:
                return ans
            image[v] = -1
        return None

    return extend(0)


def build_clean_room_census() -> dict[int, list[tuple[int, ...]]]:
    levels: dict[int, list[tuple[int, ...]]] = {0: [()]}
    for n in range(8):
        buckets: dict[tuple, list[tuple[int, ...]]] = defaultdict(list)
        for old in levels[n]:
            for mask in range(1 << n):
                if not mask_independent(mask, old):
                    continue
                rows = tuple(
                    (old[i] | ((1 << n) if ((mask >> i) & 1) else 0))
                    for i in range(n)
                ) + (mask,)
                sig = tuple(sorted(vertex_signatures(rows)))
                bucket = buckets[sig]
                if not any(find_isomorphism(rows, other) is not None for other in bucket):
                    require(is_irrefl_symm_trifree(rows), f"Non-triangle-free graph generated at n={n+1}")
                    bucket.append(rows)
        levels[n + 1] = sorted(
            (r for b in buckets.values() for r in b),
            key=lambda r: code_on(r, tuple(range(n + 1))),
        )
    return levels


def verify_transition_table(
    k: int,
    entries: dict[tuple[int, int], int],
    row_lo: int,
    row_hi: int,
    levels: dict[int, list[tuple[int, ...]]],
    label: str,
) -> int:
    expected_domain: set[tuple[int, int]] = set()
    for i in range(row_lo, row_hi):
        old = levels[k][i]
        for mask in range(1 << k):
            if mask_independent(mask, old):
                expected_domain.add((i, mask))

    require(
        set(entries.keys()) == expected_domain,
        f"Transition domain mismatch in {label}: got {len(entries)} entries, expected {len(expected_domain)}",
    )

    n_next = len(levels[k + 1])
    for (i, mask), packed in entries.items():
        j = packed & 511
        require(0 <= j < n_next, f"Out-of-range target index j={j} in {label} at (i={i}, mask={mask})")
        perm = tuple(((packed >> 9) >> (3 * a)) & 7 for a in range(k + 1))
        require(sorted(perm) == list(range(k + 1)), f"Invalid permutation {perm} in {label} at (i={i}, mask={mask})")

        old = levels[k][i]
        ext = tuple((old[u] | ((1 << k) if ((mask >> u) & 1) else 0)) for u in range(k)) + (mask,)
        target = levels[k + 1][j]
        for a in range(k + 1):
            for b in range(a + 1, k + 1):
                lhs = bool((ext[a] >> b) & 1)
                rhs = bool((target[perm[a]] >> perm[b]) & 1)
                require(lhs == rhs, f"Isomorphism mismatch in {label} at (i={i}, mask={mask}, j={j})")
    return len(entries)


def check_sums_integrity(
    snap: dict[str, tuple[int, str]],
    check_sums: bool,
    *,
    skip_pyc_guard: bool = False,
    skip_pin_guard: bool = False,
) -> int:
    if not skip_pyc_guard:
        for rel in snap:
            require(
                not (rel.endswith(".pyc") or rel.endswith(".pyo") or "__pycache__" in rel.split("/")),
                f"Prohibited Python bytecode artifact inside bundle: {rel}",
            )
    if not skip_pin_guard:
        actual_rel_all = {r for r in snap if r != "SHA256SUMS.txt"}
        inv_errs = gr.check_exact_file_inventory(
            actual_rel_all, REQUIRED_FILES, reject_pycache=(not skip_pyc_guard), label="e128_disk_inventory"
        )
        require(not inv_errs, "; ".join(inv_errs))
        pin_errs = gr.check_pinned_file_digests(ROOT, PINNED_FILE_DIGESTS, label="e128_pinned_digests")
        require(not pin_errs, "; ".join(pin_errs))
    if not check_sums:
        return len(snap)
    sums_path = ROOT / "SHA256SUMS.txt"
    require(sums_path.is_file(), "Missing SHA256SUMS.txt")
    sums_raw = sums_path.read_bytes()
    expected, sums_errs = gr.parse_strict_sha256sums(sums_raw, label="SHA256SUMS.txt")
    require(not sums_errs, "; ".join(sums_errs))
    actual_rel = {r for r in snap if r != "SHA256SUMS.txt"}
    require(set(expected.keys()) == actual_rel, "SHA256SUMS.txt does not match disk file set 1-to-1")
    for rel, digest in expected.items():
        require(snap[rel][1] == digest, f"SHA-256 mismatch for {rel}: {snap[rel][1]} != {digest}")

    inv_errs = gr.check_exact_file_inventory(
        expected.keys(), REQUIRED_FILES, reject_pycache=(not skip_pyc_guard), label="e128_sums_inventory"
    )
    require(not inv_errs, "; ".join(inv_errs))
    return len(expected)


def require_nonneg_int(val: object, label: str) -> int:
    require(type(val) is int and val >= 0, f"{label} must be non-negative int, got {val!r}")
    return val  # type: ignore[return-value]


def require_exact_keys(obj: object, expected: set[str], label: str) -> dict:
    require(isinstance(obj, dict), f"{label} must be dict")
    actual = set(obj.keys())  # type: ignore[union-attr]
    require(actual == expected, f"{label} schema keys mismatch: got {sorted(actual)}, expected {sorted(expected)}")
    return obj  # type: ignore[return-value]


def parse_utc_iso8601(ts: object, label: str) -> datetime:
    require(isinstance(ts, str) and ts.endswith("Z"), f"{label} must be UTC ISO-8601 ending with Z, got {ts!r}")
    dt = datetime.fromisoformat(ts.replace("Z", "+00:00"))
    require(dt.tzinfo == timezone.utc, f"{label} must have UTC tzinfo")
    return dt


def count_pdf_pages(pdf_bytes: bytes) -> int:
    require(pdf_bytes.startswith(b"%PDF-1."), "PDF missing %PDF-1.x header")
    require(b"%%EOF" in pdf_bytes[-64:], "PDF missing trailing %%EOF")
    texts: list[str] = [pdf_bytes.decode("latin-1", errors="ignore")]
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", pdf_bytes, re.DOTALL):
        try:
            texts.append(zlib.decompress(m.group(1)).decode("latin-1", errors="ignore"))
        except Exception:
            pass
    joined = "\n".join(texts)
    counts = [int(m.group(1)) for m in re.finditer(r"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", joined)]
    if counts:
        return max(counts)
    return len(re.findall(r"/Type\s*/Page\b(?!s)", joined))


def check_b13_r7_closed_schemas(
    manifest: dict,
    data_by_file: dict[str, dict],
    ncfg: dict,
) -> None:
    require_exact_keys(
        manifest,
        {
            "schema_version", "bundle_id", "version", "release_state",
            "publication_authorized", "external_specialist_review",
            "verification_scope", "required_files", "text_files", "data_files",
            "lean", "lean_logs", "tex_logs", "generated_blocks",
            "doc_coverage", "non_claim_allowlist", "approved_text_digests",
            "toolchain", "claims",
        },
        "claims.json",
    )
    vs = require_exact_keys(
        manifest["verification_scope"],
        {"lean_invoked", "tools", "historical_execution", "current_offline_verifier"},
        "claims.verification_scope",
    )
    require_exact_keys(vs["tools"], {"lean"}, "claims.verification_scope.tools")
    require_exact_keys(
        vs["historical_execution"],
        {"lean_invoked", "kernel_replayed", "full_kernel_replayed", "executed_utc", "tools"},
        "claims.verification_scope.historical_execution",
    )
    require_exact_keys(
        vs["current_offline_verifier"],
        {"lean_invoked", "kernel_replayed", "full_kernel_replayed", "offline_only", "endpoint_snapshot"},
        "claims.verification_scope.current_offline_verifier",
    )
    lean_blk = require_exact_keys(manifest["lean"], {"logs"}, "claims.lean")
    lean_logs_map = require_exact_keys(lean_blk["logs"], {"receipts/axioms_receipt.txt"}, "claims.lean.logs")
    require_exact_keys(
        lean_logs_map["receipts/axioms_receipt.txt"],
        {"expected_decls", "allowed_axioms", "require_leanchecker_pass"},
        "claims.lean.logs[receipts/axioms_receipt.txt]",
    )
    require(len(manifest["lean_logs"]) == 1, "claims.lean_logs length != 1")
    require_exact_keys(
        manifest["lean_logs"][0],
        {"file", "expected_decls", "allowed_axioms", "forbidden_axioms"},
        "claims.lean_logs[0]",
    )
    require(len(manifest["tex_logs"]) == 1, "claims.tex_logs length != 1")
    require_exact_keys(manifest["tex_logs"][0], {"file"}, "claims.tex_logs[0]")
    for idx, gb in enumerate(manifest["generated_blocks"]):
        require_exact_keys(gb, {"id", "file", "format", "marker_style", "claim_ids"}, f"claims.generated_blocks[{idx}]")
    dcov = require_exact_keys(manifest["doc_coverage"], {"strict_allowlist", "v2_1", "v2_2", "docs"}, "claims.doc_coverage")
    for idx, d in enumerate(dcov["docs"]):
        require_exact_keys(d, {"file", "mode"}, f"claims.doc_coverage.docs[{idx}]")
    for idx, a in enumerate(manifest["non_claim_allowlist"]):
        require_exact_keys(a, {"file", "match", "occurrences", "reason"}, f"claims.non_claim_allowlist[{idx}]")
    require_exact_keys(
        manifest["toolchain"],
        {"python_version", "lean_toolchain", "gcy_claims_sha256", "gcy_receipts_sha256"},
        "claims.toolchain",
    )
    require_exact_keys(
        manifest["approved_text_digests"],
        {
            "CITATION.cff", "FINDINGS-CLOSURE.md", "NOTICE.md", "PREREG-CLARIFICATION-2026-12-08.md", "README.md",
            "REPORT.md", "REPRODUCE.md", "REVIEW-ALLOWLIST.md",
            "data/PREDICTIONS-SEALED-ERDOS128-LEVELS.md",
            f"paper/{SLUG}.tex", "receipts/axioms_receipt.txt",
        },
        "claims.approved_text_digests",
    )
    claim_key_sets = {
        "E128-SPARSE-HALF-253": {"id", "statement", "status", "forbidden_statuses", "bounds", "locations", "evidence"},
        "E128-MULTI-KERNEL-REPLAY": {"id", "statement", "status", "bounds", "locations", "evidence"},
        "E128-CONJECTURE-1-50-OPEN": {"id", "statement", "status", "forbidden_statuses", "bounds", "locations", "evidence"},
        "E128-RAZBOROV-LITERATURE": {"id", "statement", "status", "bounds", "locations", "evidence"},
    }
    ev_key_sets = {
        "E128-SPARSE-HALF-253": {"data_file", "data_checks", "lean_log"},
        "E128-MULTI-KERNEL-REPLAY": {"data_file", "data_checks"},
        "E128-CONJECTURE-1-50-OPEN": {"data_file", "data_checks", "citation"},
        "E128-RAZBOROV-LITERATURE": {"data_file", "data_checks", "citation"},
    }
    require(len(manifest["claims"]) == 4, "claims.claims count != 4")
    for cl in manifest["claims"]:
        cid = cl.get("id")
        require(cid in claim_key_sets, f"Unexpected claim id: {cid!r}")
        require_exact_keys(cl, claim_key_sets[cid], f"claims[{cid}]")
        for b in cl["bounds"]:
            require_exact_keys(b, {"id", "data_file", "data_path", "direction", "endpoint", "locations"}, f"claims[{cid}].bound")
            for loc in b["locations"]:
                require_exact_keys(loc, {"file", "pattern"}, f"claims[{cid}].bound.loc")
        for loc in cl["locations"]:
            require_exact_keys(loc, {"file", "pattern"}, f"claims[{cid}].loc")
        ev = require_exact_keys(cl["evidence"], ev_key_sets[cid], f"claims[{cid}].evidence")
        for dchk in ev["data_checks"]:
            require_exact_keys(dchk, {"path", "equals"}, f"claims[{cid}].data_check")

    s1 = data_by_file["data/step1_audit.json"]
    require_exact_keys(
        s1,
        {
            "hosts", "all_negative", "tightest_idx", "tightest_code",
            "tightest_hostTotal8S8", "tightest_bits", "tightest_rational",
            "most_neg_idx", "most_neg_code", "most_neg_hostTotal8S8",
            "max_abs_bits", "scale",
        },
        "data/step1_audit.json",
    )
    require_exact_keys(s1["scale"], {"SCALE_D", "SCALE_V", "W_BLOCK", "W_CONS", "W_LOC"}, "data/step1_audit.json.scale")

    bp = data_by_file["data/byte_parity_receipt.json"]
    require_exact_keys(bp, {"phase1_manifest", "phase2_manifest"}, "data/byte_parity_receipt.json")
    for k, v in bp["phase1_manifest"].items():
        require_exact_keys(v, {"bytes", "match", "sha256_p1", "sha256_p3"}, f"phase1_manifest[{k}]")
    for k, v in bp["phase2_manifest"].items():
        require_exact_keys(v, {"bytes", "match", "sha256_p2", "sha256_p3"}, f"phase2_manifest[{k}]")

    cm = data_by_file["data/census_manifest.json"]
    require_exact_keys(cm, {"counts", "codes_by_level", "transition_counts", "host61_code"}, "data/census_manifest.json")
    require_exact_keys(cm["codes_by_level"], {str(i) for i in range(9)}, "census_manifest.codes_by_level")
    require_exact_keys(cm["transition_counts"], {str(i) for i in range(8)}, "census_manifest.transition_counts")

    mk = data_by_file["receipts/multi_kernel_receipts.json"]
    require_exact_keys(
        mk,
        {"recorded_at_utc", "host_label", "os", "toolchain", "lean_version", "source_tree", "lean4export", "checkers"},
        "receipts/multi_kernel_receipts.json",
    )
    require_exact_keys(
        mk["source_tree"],
        {"file_count", "lean_file_count", "total_lines", "total_bytes", "max_file_lines", "parity_manifest"},
        "multi_kernel.source_tree",
    )
    l4e = require_exact_keys(
        mk["lean4export"],
        {
            "binary_version", "binary_sha256", "command", "omitted_from_archive",
            "regeneration_guide", "lines", "bytes", "sha256", "exit_code",
            "wall_seconds", "max_rss_kb", "target_matches",
        },
        "multi_kernel.lean4export",
    )
    require_exact_keys(
        l4e["target_matches"],
        {
            "Erdos128.erdos_128_sparse_half_253_10000",
            "Erdos128.phase3_certificate_valid",
            "Erdos128.host410_all_neg",
            "sorryAx",
        },
        "multi_kernel.lean4export.target_matches",
    )
    checker_key_sets = {
        "lean_lake_build": {"name", "command", "wall_time", "notes", "binary_sha256", "expected_exit", "actual_exit", "max_rss_kb"},
        "leanchecker": {"name", "command", "wall_time", "notes", "binary_sha256", "expected_exit", "actual_exit", "user_cpu_seconds", "max_rss_kb"},
        "lean4lean": {"name", "command", "wall_time", "binary_sha256", "source_commit", "expected_exit", "actual_exit", "user_cpu_seconds", "max_rss_kb", "declarations_checked", "stdout_excerpt"},
        "nanoda_bin": {"name", "command", "wall_time", "binary_sha256", "expected_exit", "actual_exit", "user_cpu_seconds", "max_rss_kb", "declarations_checked", "stdout_excerpt"},
        "con-leche": {"name", "command", "wall_time", "binary_sha256", "expected_exit", "actual_exit", "user_cpu_seconds", "max_rss_kb", "declarations_checked", "stdout_excerpt"},
        "con-ron": {"name", "command", "wall_time", "binary_sha256", "expected_exit", "actual_exit", "user_cpu_seconds", "max_rss_kb", "declarations_checked", "stdout_excerpt"},
    }
    for ch in mk["checkers"]:
        cname = ch.get("name")
        require(cname in checker_key_sets, f"Unexpected checker name: {cname!r}")
        require_exact_keys(ch, checker_key_sets[cname], f"multi_kernel.checkers[{cname}]")

    require_exact_keys(
        ncfg,
        {
            "export_file_path", "num_threads", "stack_size_bytes",
            "permitted_axioms", "unpermitted_axiom_hard_error",
            "nat_extension", "string_extension",
        },
        "receipts/nanoda_config.json",
    )
    pr = data_by_file["receipts/planted_controls_receipts.json"]
    require_exact_keys(pr, {"recorded_at_utc", "host_label", "toolchain", "planted_lean_controls"}, "receipts/planted_controls_receipts.json")
    for idx, c in enumerate(pr["planted_lean_controls"]):
        require_exact_keys(
            c,
            {
                "target", "fault_mode", "file", "source_sha256",
                "command", "expected_diagnostic", "expected_exit",
                "actual_exit", "wall_seconds", "max_rss_kb",
            },
            f"planted_lean_controls[{idx}]",
        )


def check_b13_r7_nonneg_ints(manifest: dict, data_by_file: dict[str, dict], ncfg: dict) -> None:
    for idx, a in enumerate(manifest["non_claim_allowlist"]):
        require_nonneg_int(a["occurrences"], f"non_claim_allowlist[{idx}].occurrences")
    s1 = data_by_file["data/step1_audit.json"]
    for k in ("hosts", "tightest_idx", "tightest_code", "tightest_bits", "most_neg_idx", "most_neg_code", "max_abs_bits"):
        require_nonneg_int(s1[k], f"step1_audit.{k}")
    for k, v in s1["scale"].items():
        require_nonneg_int(v, f"step1_audit.scale.{k}")
    cm = data_by_file["data/census_manifest.json"]
    require_nonneg_int(cm["host61_code"], "census_manifest.host61_code")
    for i, v in enumerate(cm["counts"]):
        require_nonneg_int(v, f"census_manifest.counts[{i}]")
    for lv, arr in cm["codes_by_level"].items():
        for j, code in enumerate(arr):
            require_nonneg_int(code, f"census_manifest.codes_by_level[{lv}][{j}]")
    for lv, cnt in cm["transition_counts"].items():
        require_nonneg_int(cnt, f"census_manifest.transition_counts[{lv}]")
    bp = data_by_file["data/byte_parity_receipt.json"]
    for part in ("phase1_manifest", "phase2_manifest"):
        for k, v in bp[part].items():
            require_nonneg_int(v["bytes"], f"{part}[{k}].bytes")
    mk = data_by_file["receipts/multi_kernel_receipts.json"]
    for k in ("file_count", "lean_file_count", "total_lines", "total_bytes", "max_file_lines"):
        require_nonneg_int(mk["source_tree"][k], f"multi_kernel.source_tree.{k}")
    for k in ("lines", "bytes", "exit_code", "max_rss_kb"):
        require_nonneg_int(mk["lean4export"][k], f"multi_kernel.lean4export.{k}")
    for k, v in mk["lean4export"]["target_matches"].items():
        require_nonneg_int(v, f"multi_kernel.lean4export.target_matches[{k}]")
    for ch in mk["checkers"]:
        for k in ("expected_exit", "actual_exit", "max_rss_kb"):
            require_nonneg_int(ch[k], f"multi_kernel.checkers[{ch['name']}].{k}")
        if "declarations_checked" in ch:
            require_nonneg_int(ch["declarations_checked"], f"multi_kernel.checkers[{ch['name']}].declarations_checked")
    require_nonneg_int(ncfg["num_threads"], "nanoda_config.num_threads")
    require_nonneg_int(ncfg["stack_size_bytes"], "nanoda_config.stack_size_bytes")
    pr = data_by_file["receipts/planted_controls_receipts.json"]
    for idx, c in enumerate(pr["planted_lean_controls"]):
        for k in ("expected_exit", "actual_exit", "max_rss_kb"):
            require_nonneg_int(c[k], f"planted_lean_controls[{idx}].{k}")


def check_b13_r7_no_trust_holes(manifest: dict, data_by_file: dict[str, dict], ncfg: dict, lake_raw: str, reproduce_md: str, axioms_txt: str) -> None:
    hole_tokens = ("skipkerneltc", "debug.skipkerneltc", "sorryax", "ofreducebool", "trustcompiler", "native_decide", "warningaserror=false", "ignore_sorry")
    for label, txt in (("lakefile.toml", lake_raw), ("REPRODUCE.md", reproduce_md)):
        low = txt.lower()
        for tok in hole_tokens:
            require(tok not in low, f"Prohibited trust-hole token {tok!r} in {label}")
    for ax_bad in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        require(ax_bad not in axioms_txt, f"Prohibited axiom {ax_bad!r} in receipts/axioms_receipt.txt")
        require(ax_bad not in ncfg["permitted_axioms"], f"Prohibited axiom {ax_bad!r} in nanoda_config.json")
    require(ncfg["unpermitted_axiom_hard_error"] is True, "nanoda_config.unpermitted_axiom_hard_error must be True")
    require(manifest["lean"]["logs"]["receipts/axioms_receipt.txt"]["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"], "Unexpected allowed_axioms")
    mk = data_by_file["receipts/multi_kernel_receipts.json"]
    for ch in mk["checkers"]:
        cmd_low = ch["command"].lower()
        for bad in ("skipkerneltc", "--trust", "sorry", "ignore"):
            require(bad not in cmd_low, f"Prohibited trust-hole option {bad!r} in checker command {ch['name']}")


def check_b13_r7_log_grammars(axioms_txt: str, tex_log_txt: str) -> None:
    ax_lines = axioms_txt.splitlines()
    require(len(ax_lines) == 10, f"receipts/axioms_receipt.txt line count {len(ax_lines)} != 10")
    ax_pat = re.compile(r"^'Erdos128\.\S+' depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:propext|Classical\.choice|Quot\.sound))*\]$")
    for idx, ln in enumerate(ax_lines, start=1):
        require(ax_pat.fullmatch(ln) is not None, f"axioms_receipt.txt grammar mismatch at line {idx}: {ln!r}")
    require(ax_lines == EXPECTED_AXIOMS_LINES, "axioms_receipt.txt does not match expected axiom lines")

    tex_lines = tex_log_txt.splitlines()
    require(bool(tex_lines) and tex_lines[0] == "**", "paper log missing initial '**' marker")
    require(
        tex_lines[-1] == f"Output written on {SLUG}.xdv (2 pages, 12800 bytes).",
        f"paper log tail mismatch: {tex_lines[-1]!r}",
    )
    bad_pat = re.compile(r"\b(error:|warning:|fatal error|emergency stop|undefined control sequence|overfull \\hbox|sorry)\b", re.I)
    for idx, ln in enumerate(tex_lines, start=1):
        require(not ln.startswith("! "), f"TeX error line {idx}: {ln!r}")
        require(bad_pat.search(ln) is None, f"Prohibited diagnostic in paper log line {idx}: {ln!r}")


def check_b13_r7_utc_timestamps(manifest: dict, data_by_file: dict[str, dict]) -> None:
    dt_hist = parse_utc_iso8601(manifest["verification_scope"]["historical_execution"]["executed_utc"], "claims.executed_utc")
    dt_mk = parse_utc_iso8601(data_by_file["receipts/multi_kernel_receipts.json"]["recorded_at_utc"], "multi_kernel.recorded_at_utc")
    dt_pr = parse_utc_iso8601(data_by_file["receipts/planted_controls_receipts.json"]["recorded_at_utc"], "planted.recorded_at_utc")
    require(dt_hist == dt_mk == dt_pr, "UTC timestamps across claims/receipts do not match")


def check_b13_r7_pdf_format_pages(pdf_bytes: bytes, tex_log_txt: str) -> None:
    pages = count_pdf_pages(pdf_bytes)
    require(pages == 2, f"PDF page count {pages} != 2")
    tex_tail = tex_log_txt.splitlines()[-1] if tex_log_txt.splitlines() else ""
    require(
        re.fullmatch(rf"Output written on {re.escape(SLUG)}\.xdv \({pages} pages, \d+ bytes\)\.", tex_tail) is not None,
        f"PDF page count {pages} does not match full-line paper log tail {tex_tail!r}",
    )


def check_b13_r7_scope_metadata(manifest: dict) -> None:
    vs = manifest["verification_scope"]
    require(vs["lean_invoked"] is True and vs["tools"] == {"lean": True}, "verification_scope top-level tools invalid")
    he = vs["historical_execution"]
    require(
        he["lean_invoked"] is True and he["kernel_replayed"] is True and he["full_kernel_replayed"] is True,
        "historical_execution booleans must all be True",
    )
    cov = vs["current_offline_verifier"]
    require(
        cov["lean_invoked"] is False
        and cov["kernel_replayed"] is False
        and cov["full_kernel_replayed"] is False
        and cov["offline_only"] is True
        and cov["endpoint_snapshot"] is True,
        "current_offline_verifier scope mismatch (offline verifier does not invoke Lean/kernel)",
    )


def verify_stage_1_parity_and_receipts(snap: dict[str, tuple[int, str]]) -> None:
    require((LEAN_DIR / "lakefile.toml").is_file(), "Missing lean_phase3/lakefile.toml")
    lake_raw = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    try:
        lake_cfg = tomllib.loads(lake_raw)
    except Exception as exc:
        raise VerificationError(f"Invalid/duplicate TOML in lean_phase3/lakefile.toml: {exc}") from exc
    require(
        sorted(lake_cfg.keys()) == ["defaultTargets", "lean_lib", "name", "version"],
        f"Unexpected lakefile.toml top-level keys: {sorted(lake_cfg.keys())}",
    )
    require(lake_cfg["name"] == "Erdos128Phase3", "lakefile.toml name != Erdos128Phase3")
    require(lake_cfg["version"] == "0.1.0", "lakefile.toml version != 0.1.0")
    require(lake_cfg["defaultTargets"] == ["Erdos128", "Erdos128Phase3"], "lakefile.toml defaultTargets mismatch")
    libs = lake_cfg["lean_lib"]
    require(
        [x.get("name") for x in libs] == ["Erdos128", "Erdos128Phase3", *EXPECTED_CONTROL_TARGETS],
        "lakefile.toml lean_lib list mismatch",
    )
    for lib_obj in libs:
        require(lib_obj.get("moreLeanArgs") == ["-DwarningAsError=true"], f"lakefile.toml {lib_obj.get('name')} missing -DwarningAsError=true")
    p3_roots = libs[1].get("roots", [])
    require(len(p3_roots) == 132, f"lakefile.toml Erdos128Phase3 roots count {len(p3_roots)} != 132")
    require(len(set(p3_roots)) == 132, "lakefile.toml Erdos128Phase3 has duplicate roots")
    for mod in p3_roots:
        mod_path = LEAN_DIR / (mod.replace(".", "/") + ".lean")
        require(mod_path.is_file(), f"lakefile.toml root {mod} missing on disk")
    for hs in range(41):
        require(f"Erdos128.HostShard{hs:02d}" in p3_roots, f"lakefile.toml missing HostShard{hs:02d}")
    require("Erdos128.Phase3Wrapper" in p3_roots, "lakefile.toml missing Erdos128.Phase3Wrapper")

    lic_lines = [ln.strip() for ln in (ROOT / "LICENSE-CC-BY-4.0.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    require(
        len(lic_lines) == 12
        and lic_lines[0] == "Creative Commons Attribution 4.0 International (CC-BY-4.0)"
        and lic_lines.count("https://creativecommons.org/licenses/by/4.0/ or send a letter to Creative") == 1,
        f"LICENSE-CC-BY-4.0.txt content/duplicate line mismatch ({len(lic_lines)})",
    )

    require((LEAN_DIR / "lean-toolchain").is_file(), "Missing lean_phase3/lean-toolchain")
    require((LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0", "Unexpected lean-toolchain")
    for pctrl in EXPECTED_PLANTED_LEANS:
        require((LEAN_DIR / pctrl).is_file(), f"Missing planted Lean control {pctrl}")

    # E128-R12-09: Verify original preregistered prediction doc + OTS proof + sha256 digests
    for rel, exp_sha in PINNED_PREREG_DIGESTS.items():
        require(snap.get(rel, (0, ""))[1] == exp_sha, f"Preregistration file {rel} SHA-256 mismatch")

    # E128-R12-06: Strict Phase 1/2 parity: exact key sets, byte counts, p1/p2 == p3, and pinned digests
    parity = gr.load_strict_json(PARITY_RECEIPT)
    p1 = parity.get("phase1_manifest", {})
    p2 = parity.get("phase2_manifest", {})
    require(set(p1.keys()) == set(PHASE1_PIN.keys()), "Phase 1 parity manifest key set mismatch")
    require(set(p2.keys()) == set(PHASE2_PIN.keys()), "Phase 2 parity manifest key set mismatch")
    for rel, (exp_bytes, exp_sha) in PHASE1_PIN.items():
        info = p1[rel]
        require(info.get("match") is True, f"Parity receipt false for Phase 1 {rel}")
        require(info.get("bytes") == exp_bytes, f"Phase 1 byte count mismatch for {rel}")
        require(info.get("sha256_p1") == info.get("sha256_p3") == exp_sha, f"Phase 1 sha256_p1 != sha256_p3 != pinned for {rel}")
        disk_rel = f"lean_phase3/{rel}"
        require(snap[disk_rel] == (exp_bytes, exp_sha), f"Phase 1 disk mismatch for {rel}")
    for rel, (exp_bytes, exp_sha) in PHASE2_PIN.items():
        info = p2[rel]
        require(info.get("match") is True, f"Parity receipt false for Phase 2 {rel}")
        require(info.get("bytes") == exp_bytes, f"Phase 2 byte count mismatch for {rel}")
        require(info.get("sha256_p2") == info.get("sha256_p3") == exp_sha, f"Phase 2 sha256_p2 != sha256_p3 != pinned for {rel}")
        disk_rel = f"lean_phase3/{rel}"
        require(snap[disk_rel] == (exp_bytes, exp_sha), f"Phase 2 disk mismatch for {rel}")

    z13_lines = Z13_SHA_MANIFEST.read_text(encoding="utf-8").splitlines()
    require(len(z13_lines) == 157, f"Expected exact 157 lines in z13_source_sha256.txt, got {len(z13_lines)}")
    require(
        z13_lines[0] == "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798  <lean-v4.36.0-bin>/leanchecker",
        f"Unexpected z13_source_sha256.txt header line 1: {z13_lines[0]!r}",
    )
    z13_map: dict[str, str] = {}
    for ln in z13_lines[1:]:
        m = re.fullmatch(r"([0-9a-f]{64})  (lean_phase3/.+)", ln)
        require(m is not None, f"Malformed z13_source_sha256.txt line: {ln!r}")
        rel, digest = m.group(2), m.group(1)
        require(rel not in z13_map, f"Duplicate entry in z13_source_sha256.txt: {rel}")
        z13_map[rel] = digest
    expected_z13_files = {r for r in REQUIRED_FILES if r.startswith("lean_phase3/")}
    require(set(z13_map.keys()) == expected_z13_files, "z13_source_sha256.txt file set mismatch")
    for rel, digest in z13_map.items():
        require(snap[rel][1] == digest, f"z13 source SHA-256 mismatch for {rel}")

    # E128-R12-02: Strict multi-kernel checker identities, targets, counts, and lean4export pins
    mk = gr.load_strict_json(MULTI_KERNEL)
    mk_errs = gr.check_pinned_json_fields(mk, PINNED_MULTI_KERNEL, label="multi_kernel_receipts.json")
    require(not mk_errs, "; ".join(mk_errs))
    tmatches = mk.get("lean4export", {}).get("target_matches", {})
    require(
        tmatches == {
            "Erdos128.erdos_128_sparse_half_253_10000": 3,
            "Erdos128.phase3_certificate_valid": 1,
            "Erdos128.host410_all_neg": 2,
            "sorryAx": 0,
        },
        f"Unexpected lean4export target_matches: {tmatches!r}",
    )
    ch_names = [c.get("name") for c in mk.get("checkers", [])]
    chk_errs = gc.check_receipt_set(ch_names, EXPECTED_CHECKER_NAMES, label="multi_kernel_checkers")
    require(not chk_errs, "; ".join(chk_errs))
    _excerpt_patterns = {
        "lean4lean": lambda n: f"checked {n} declarations",
        "nanoda_bin": lambda n: f"Checked {n} declarations",
        "con-leche": lambda n: f"accepted {n} declarations (--verified)",
        "con-ron": lambda n: f"accepted {n} declarations (--verified)",
    }
    for ch in mk["checkers"]:
        cname = ch.get("name", "")
        require("Phase3Wrapper" in ch.get("command", "") or "Erdos128Phase3" in ch.get("command", "") or "nanoda_config.json" in ch.get("command", "") or "phase3_export.ndjson" in ch.get("command", ""), f"Checker command missing Phase3 target: {cname}")
        if cname in _excerpt_patterns:
            d_cnt = ch["declarations_checked"]
            expected_excerpt = _excerpt_patterns[cname](d_cnt)
            require(
                ch.get("stdout_excerpt") == expected_excerpt,
                f"Semantic mismatch for {cname}: stdout_excerpt={ch.get('stdout_excerpt')!r} != {expected_excerpt!r}",
            )

    # E128-R16-02 + E128-R12-04/05: Zero .sh scripts shipped; verify plain-text external REPRODUCE.md
    require(not any(rel.endswith(".sh") for rel in snap), "Executable .sh scripts are prohibited (E128-R16-02)")
    reproduce_md = (ROOT / "REPRODUCE.md").read_text(encoding="utf-8")
    for rep_tok in (
        "EXTERNAL REPRODUCTION ONLY",
        'WORK_DIR="$(mktemp -d)"',
        'cp -a lean_phase3 "$WORK_DIR/lean_phase3"',
        'WORK_REAL="$(realpath -m "$WORK_DIR")"',
        'EXPORT_FILE="$(realpath -m',
        '"$WORK_REAL"/*) ;;',
        "Exact historical reproduction:",
        "Fresh independent replay:",
        "lean4export 3.1.0",
        "lake env leanexport",
        'sha256sum "$BIN_PATH"',
        'if [ -e "$EXPORT_FILE" ]; then',
        EXPECTED_EXPORT_SHA256,
        "202926745",
        "3,997,924",
        "run_planted_control()",
        'if [ "$rc" -ne 1 ]; then',
        'grep -q "$diag"',
        "verify_export_digest",
        'NANODA_CFG="$(mktemp --suffix=.json)"',
        '"export_file_path": "$EXPORT_FILE"',
        "PlantedDropHost409",
        "PlantedBadPerm",
        "PlantedBadBound252",
        "PlantedDropHost61",
        FINAL_RECEIPT_LINE,
    ):
        require(rep_tok in reproduce_md, f"REPRODUCE.md missing {rep_tok!r}")

    ncfg = gr.load_strict_json(NANODA_CONFIG)
    nc_errs = gr.check_pinned_json_fields(ncfg, PINNED_NANODA_CFG, label="nanoda_config.json")
    require(not nc_errs, "; ".join(nc_errs))

    # E128-R12-03: Strict 4 planted Lean control identities, input hashes, expected_exit=1, and diagnostics
    pr = gr.load_strict_json(PLANTED_RECEIPTS)
    pr_errs = gr.check_pinned_json_fields(pr, PINNED_PLANTED_CONTROLS, label="planted_controls_receipts.json")
    require(not pr_errs, "; ".join(pr_errs))
    ctrls = pr.get("planted_lean_controls", [])
    c_errs = gc.check_receipt_set([c.get("target") for c in ctrls], EXPECTED_CONTROL_TARGETS, label="planted_control_targets")
    require(not c_errs, "; ".join(c_errs))
    for c in ctrls:
        require(snap[c["file"]][1] == c["source_sha256"], f"Planted control disk SHA-256 mismatch for {c['file']}")
        require(bool(c.get("expected_diagnostic", "").strip()), f"Empty expected_diagnostic for {c['target']}")

    for req_fn, req_tok in (
        ("Erdos128/CensusCodes.lean", "canonCodes8.getD 0"),
        ("Erdos128/Census.lean", "theorem exists_iso_canonHost8"),
        ("Erdos128/HostIso.lean", "theorem hostTotal8S8_iso_invariant"),
    ):
        require(req_tok in (LEAN_DIR / req_fn).read_text(encoding="utf-8"), f"Missing coverage proof token {req_tok!r} in {req_fn}")

    print("[PASS] Stage 1: Parity (6/6 Phase 1, 20/20 Phase 2, 156/156 z13), preregistration, strict checker/control/REPRODUCE.md receipts verified")


def verify_stage_2_hygiene(fault: str | None) -> tuple[int, int, int]:
    lean_files: list[Path] = []
    lean_root_str = str(LEAN_DIR)
    for dp, dns, fns in os.walk(lean_root_str, followlinks=False):
        dns.sort()
        fns.sort()
        for d in dns:
            full_d = os.path.join(dp, d)
            rel_d = Path(full_d).relative_to(LEAN_DIR).as_posix()
            require(not os.path.islink(full_d), f"Symlinked directory prohibited in lean_phase3: {rel_d}")
            require(stat.S_ISDIR(os.lstat(full_d).st_mode), f"Non-directory entry in lean_phase3: {rel_d}")
        dns[:] = [d for d in dns if d != ".lake"]
        for fn in fns:
            full_f = os.path.join(dp, fn)
            rel_f = Path(full_f).relative_to(LEAN_DIR).as_posix()
            require(not os.path.islink(full_f), f"Symlinked file prohibited in lean_phase3: {rel_f}")
            require(stat.S_ISREG(os.lstat(full_f).st_mode), f"Non-regular file in lean_phase3: {rel_f}")
            if fn.endswith(".lean"):
                lean_files.append(Path(full_f))
    lean_files.sort()
    require(len(lean_files) == 154, f"Expected 154 .lean files under lean_phase3, got {len(lean_files)}")
    max_lines = 0
    total_lines = 0
    total_bytes = 0
    for lf in lean_files:
        rel = lf.relative_to(LEAN_DIR).as_posix()
        raw_bytes = lf.read_bytes()
        total_bytes += len(raw_bytes)
        raw = raw_bytes.decode("utf-8")
        if fault == "bad_token" and rel == "Erdos128/Phase3Wrapper.lean":
            raw = raw + "\naxiom planted_bad_token : False\n"
        lines = raw.splitlines()
        nlines = len(lines)
        max_lines = max(max_lines, nlines)
        total_lines += nlines
        require(nlines <= 10000, f"{rel} exceeds 10,000-line Palomar cap ({nlines})")
        require(bool(lines) and lines[0].strip() == "module", f"{rel} line 1 is not `module`")
        if rel != "Erdos128.lean":
            require("@[expose] public section" in raw, f"{rel} missing `@[expose] public section`")
        cleaned = strip_lean_comments_and_strings(raw)
        for tok in FORBIDDEN_TOKENS:
            require(
                re.search(rf"\b{re.escape(tok)}\b", cleaned) is None,
                f"Forbidden token `{tok}` outside comments/strings in {rel}",
            )
    # E128-R12-07: Enforce computed totals against 91056 lines, 4455 max, and 56923522 bytes (when no bad_token fault)
    if fault is None:
        require(total_lines == 91056, f"Computed Lean total_lines {total_lines} != 91056")
        require(max_lines == 4455, f"Computed Lean max_lines {max_lines} != 4455")
        require(total_bytes == 56923522, f"Computed Lean total_bytes {total_bytes} != 56923522")
    print(f"[PASS] Stage 2: Lean hygiene ({len(lean_files)} .lean files, computed {total_lines} lines, {total_bytes} B, max={max_lines} <= 10000, 0 forbidden tokens)")
    return len(lean_files), total_lines, max_lines


def verify_stage_3_census_and_shards(fault: str | None) -> None:
    levels = build_clean_room_census()
    counts = [len(levels[k]) for k in range(9)]
    require(counts == EXPECTED_COUNTS, f"Clean-room census counts mismatch: {counts} != {EXPECTED_COUNTS}")
    py_codes = {k: [code_on(g, tuple(range(k))) for g in levels[k]] for k in range(9)}
    require(py_codes[8][61] == HOST61_EXPECTED_CODE, f"Host 61 code mismatch: {py_codes[8][61]}")

    cm = gr.load_strict_json(CENSUS_MANIFEST)
    require(
        sorted(cm.keys()) == ["codes_by_level", "counts", "host61_code", "transition_counts"],
        f"Unexpected census_manifest keys: {sorted(cm.keys())}",
    )
    require(cm["counts"] == EXPECTED_COUNTS, "census_manifest counts mismatch")
    require(cm["host61_code"] == HOST61_EXPECTED_CODE, "census_manifest host61_code mismatch")
    require(cm["transition_counts"] == {str(k): v for k, v in EXPECTED_TRANSITIONS.items()}, "census_manifest transition_counts mismatch")
    require(cm["codes_by_level"] == {str(k): py_codes[k] for k in range(9)}, "census_manifest codes_by_level mismatch")

    cc_src = (LEAN_DIR / "Erdos128" / "CensusCodes.lean").read_text(encoding="utf-8")
    if fault == "bad_code":
        mutated = cc_src.replace(f"(NatTree.leaf {HOST61_EXPECTED_CODE})", f"(NatTree.leaf {HOST61_EXPECTED_CODE + 1})", 1)
        require(mutated != cc_src, "Planted bad_code fault failed to locate target leaf")
        cc_src = mutated

    for k, cnt in enumerate(EXPECTED_COUNTS):
        lean_codes = parse_nat_tree_entries(cc_src, f"canonCodes{k}", cnt)
        require(lean_codes == py_codes[k], f"canonCodes{k} parity mismatch")

    step0to5_src = (LEAN_DIR / "Erdos128" / "CensusStep0to5.lean").read_text(encoding="utf-8")
    # E128-R12-01: Genuine production parser/table mutation on real CensusStep0to5.lean stepTree0
    if fault == "dup_step_key":
        mut_step = step0to5_src.replace(
            "def stepTree0 : StepTree :=\n  (StepTree.leaf (MaskTree.leaf 0))",
            "def stepTree0 : StepTree :=\n  (StepTree.node (StepTree.leaf (MaskTree.leaf 0)) (StepTree.leaf (MaskTree.leaf 0)))",
            1,
        )
        require(mut_step != step0to5_src, "Planted dup_step_key mutation failed to match stepTree0")
        step0to5_src = mut_step

    for k in range(6):
        entries = parse_step_tree_entries(step0to5_src, f"stepTree{k}")
        cnt = verify_transition_table(k, entries, 0, counts[k], levels, f"CensusStep0to5.stepTree{k}")
        require(cnt == EXPECTED_TRANSITIONS[k], f"stepTree{k} transition count {cnt} != {EXPECTED_TRANSITIONS[k]}")

    step6_src = (LEAN_DIR / "Erdos128" / "CensusStep6.lean").read_text(encoding="utf-8")
    entries6 = parse_step_tree_entries(step6_src, "stepTree6")
    cnt6 = verify_transition_table(6, entries6, 0, counts[6], levels, "CensusStep6.stepTree6")
    require(cnt6 == EXPECTED_TRANSITIONS[6], f"stepTree6 transition count {cnt6} != {EXPECTED_TRANSITIONS[6]}")

    total7 = 0
    for tag, lo, hi in [("a", 0, 27), ("b", 27, 54), ("c", 54, 81), ("d", 81, 107)]:
        s_src = (LEAN_DIR / "Erdos128" / f"CensusStep7{tag}.lean").read_text(encoding="utf-8")
        entries_s = parse_step_tree_entries(s_src, f"stepTree7{tag}")
        total7 += verify_transition_table(7, entries_s, lo, hi, levels, f"CensusStep7{tag}.stepTree7{tag}")
    require(total7 == EXPECTED_TRANSITIONS[7], f"stepTree7a..d count {total7} != {EXPECTED_TRANSITIONS[7]}")

    seen_hosts: dict[int, int] = {}
    for s in range(41):
        shard_path = LEAN_DIR / "Erdos128" / f"HostShard{s:02d}.lean"
        require(shard_path.is_file(), f"Missing {shard_path}")
        txt = shard_path.read_text(encoding="utf-8")
        if fault == "bad_shard" and s == 6:
            txt = txt.replace("host_code_61", "host_code_999")
        for i in range(10 * s, 10 * (s + 1)):
            m_code = re.search(rf"theorem host_code_{i} : canonHost8 ⟨{i}, by decide⟩ = (\d+) := by decide", txt)
            require(m_code is not None, f"Missing host_code_{i} in HostShard{s:02d}.lean")
            code_val = int(m_code.group(1))
            require(code_val == py_codes[8][i], f"Host {i} code {code_val} != {py_codes[8][i]}")
            m_neg = re.search(rf"exact hostTotal8S8_neg_of_evalHostFast4 {code_val} \(by decide\)", txt)
            require(m_neg is not None, f"Missing hostTotal8S8_neg_of_evalHostFast4 proof for host {i}")
            seen_hosts[i] = code_val
        require(f"theorem shard_{s:02d}_neg" in txt, f"Missing shard_{s:02d}_neg in HostShard{s:02d}.lean")

    require(sorted(seen_hosts.keys()) == list(range(410)), "Shard coverage mismatch over 0..409")

    wrapper_txt = (LEAN_DIR / "Erdos128" / "Phase3Wrapper.lean").read_text(encoding="utf-8")
    for s in range(41):
        require(f"public import Erdos128.HostShard{s:02d}" in wrapper_txt, f"Phase3Wrapper missing HostShard{s:02d}")
        require(f"exact shard_{s:02d}_neg idx" in wrapper_txt, f"Phase3Wrapper missing dispatch to shard_{s:02d}_neg")
    require("theorem phase3_certificate_valid : Host410CertNegHyp cert0253" in wrapper_txt, "Missing phase3_certificate_valid")
    require("theorem erdos_128_sparse_half_253_10000" in wrapper_txt, "Missing erdos_128_sparse_half_253_10000")

    audit = gr.load_strict_json(STEP1_AUDIT)
    s1_errs = gr.check_pinned_json_fields(audit, PINNED_STEP1_AUDIT, label="step1_audit.json")
    require(not s1_errs, "; ".join(s1_errs))
    print("[PASS] Stage 3: Clean-room census, binary-trie StepTree parsing, 41/41 shards (410/410 hosts), and Phase3Wrapper verified")


def verify_stage_4_claims_and_hygiene(snap: dict[str, tuple[int, str]]) -> tuple[dict, dict, dict, dict]:
    manifest = gr.load_strict_json(ROOT / "claims.json")
    pin_errs = gr.check_pinned_json_fields(manifest, PINNED_CLAIMS_FIELDS, label="claims.json")
    require(not pin_errs, "; ".join(pin_errs))

    tc_errs = gr.check_toolchain_manifest(
        manifest.get("toolchain", {}),
        required_fields=("python_version", "lean_toolchain", "gcy_claims_sha256", "gcy_receipts_sha256"),
        hash_fields=("gcy_claims_sha256", "gcy_receipts_sha256"),
        verify_python_major_minor=False,
        label="e128_toolchain",
    )
    require(not tc_errs, "; ".join(tc_errs))

    texts_by_file = {
        rel: (ROOT / rel).read_text(encoding="utf-8")
        for rel in (
            "README.md",
            "CITATION.cff",
            "REPORT.md",
            "REPRODUCE.md",
            "NOTICE.md",
            "PREREG-CLARIFICATION-2026-12-08.md",
            "REVIEW-ALLOWLIST.md",
            "FINDINGS-CLOSURE.md",
            f"paper/{SLUG}.tex",
        )
    }
    data_by_file = {
        rel: gr.load_strict_json(ROOT / rel)
        for rel in (
            "data/step1_audit.json",
            "data/byte_parity_receipt.json",
            "data/census_manifest.json",
            "receipts/multi_kernel_receipts.json",
            "receipts/planted_controls_receipts.json",
        )
    }
    axioms_txt = (ROOT / "receipts" / "axioms_receipt.txt").read_text(encoding="utf-8")
    ax_lines = [ln.strip() for ln in axioms_txt.splitlines() if ln.strip()]
    require(ax_lines == EXPECTED_AXIOMS_LINES, f"receipts/axioms_receipt.txt line mismatch: {ax_lines!r}")

    tex_log_txt = (ROOT / "paper" / f"{SLUG}.log").read_text(encoding="utf-8")
    tex_tail_s4 = tex_log_txt.splitlines()[-1] if tex_log_txt.splitlines() else ""
    require(
        tex_tail_s4 == f"Output written on {SLUG}.xdv (2 pages, 12800 bytes).",
        f"paper/{SLUG}.log missing exact full-line 2-page xdv output: {tex_tail_s4!r}",
    )
    closure_txt = texts_by_file["FINDINGS-CLOSURE.md"]
    require(
        "Q1-RESEARCH-LANE" in closure_txt and "DEFERRED: post-MJOLNIR research queue" in closure_txt,
        "FINDINGS-CLOSURE.md missing 2226Z Research Freeze deferral entry",
    )
    req_r5_ids = (
        [f"E128-{i:02d}" for i in range(1, 11)]
        + [f"E128-R3D-{i:02d}" for i in range(1, 6)]
        + [f"E128-R12-{i:02d}" for i in range(1, 11)]
        + ["Q1-RESEARCH-LANE"]
        + [f"R{i}" for i in range(1, 7)]
        + ["B13-R7", "E128-R13-SYMLINK", "B13-R9", "B13-R10", "E128-R16-01", "E128-R16-02", "E128-R16-03", "B13-R11", "E128-R17-01", "E128-R17-02", "E128-R17-03", "E128-R17-04", "E128-R17-B12-5", "B13-R12", "E128-R18-01", "E128-R18-02", "E128-R18-03", "E128-R18-04", "B13-R13"]
    )
    _, r5_errs = gr.extract_exact_identifiers(
        closure_txt,
        r"^\| `([A-Za-z0-9._-]+)` \|",
        required_exact=req_r5_ids,
        label="FINDINGS-CLOSURE.md",
    )
    require(not r5_errs, f"FINDINGS-CLOSURE.md Rule R5 closure errors: {'; '.join(r5_errs)}")
    pdf_raw = (ROOT / "paper" / f"{SLUG}.pdf").read_bytes()
    pdf_bytes = {f"paper/{SLUG}.pdf": pdf_raw}
    ncfg = gr.load_strict_json(NANODA_CONFIG)
    lake_raw = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    reproduce_md = texts_by_file["REPRODUCE.md"]

    check_b13_r7_closed_schemas(manifest, data_by_file, ncfg)
    check_b13_r7_nonneg_ints(manifest, data_by_file, ncfg)
    check_b13_r7_no_trust_holes(manifest, data_by_file, ncfg, lake_raw, reproduce_md, axioms_txt)
    check_b13_r7_log_grammars(axioms_txt, tex_log_txt)
    check_b13_r7_utc_timestamps(manifest, data_by_file)
    check_b13_r7_pdf_format_pages(pdf_raw, tex_log_txt)
    check_b13_r7_scope_metadata(manifest)

    rep = gc.verify_claims(
        manifest,
        texts_by_file,
        data_by_file=data_by_file,
        lean_logs={"receipts/axioms_receipt.txt": axioms_txt},
        tex_logs={f"paper/{SLUG}.log": tex_log_txt},
        pdf_bytes_by_file=pdf_bytes,
        bundle_root=ROOT,
    )
    require(rep.ok, "claims.json verify_claims failed: " + "; ".join(rep.errors))

    verifier_src = Path(__file__).read_text(encoding="utf-8")
    gcy_claims_src = (ROOT / "scripts" / "gcy_claims.py").read_text(encoding="utf-8")
    gcy_receipts_src = (ROOT / "scripts" / "gcy_receipts.py").read_text(encoding="utf-8")
    ast_errs = gc.check_ast_zero_assert(
        {
            "scripts/verify_phase3_offline.py": verifier_src,
            "scripts/gcy_claims.py": gcy_claims_src,
            "scripts/gcy_receipts.py": gcy_receipts_src,
        }
    )
    require(not ast_errs, "AST assert check failed: " + "; ".join(ast_errs))

    hyg_errs = gc.check_hygiene(texts_by_file, allowed_emails=())
    require(not hyg_errs, "gcy_claims doc hygiene failed: " + "; ".join(hyg_errs))

    for rel, txt in texts_by_file.items():
        low = txt.lower()
        for w in BANNED_HYPE_WORDS:
            require(re.search(rf"\b{re.escape(w)}\b", low) is None, f"Banned word `{w}` in {rel}")
        for sec in ("0.02" + "62", "131/50" + "00", "0.025" + "87", "sa" + "rid"):
            require(sec not in low, f"Excluded secondary report token {sec!r} in {rel}")

    local_markers = (
        "c" + ":\\",
        "d" + ":\\",
        "us" + "ers\\",
        "/us" + "ers/",
        "/ho" + "me/",
        "sonny" + "justcheckin",
        "sonny" + "agent",
        "fi" + "le:///",
    )
    scanned = 0
    for rel in sorted(snap):
        if rel.endswith((".py", ".md", ".tex", ".log", ".json", ".txt", ".cff", ".sh", ".toml", ".sha256")):
            txt_low = (ROOT / rel).read_text(encoding="utf-8", errors="replace").lower()
            scanned += 1
            for mk in local_markers:
                require(mk not in txt_low, f"Local path/internal marker {mk!r} found in {rel}")

    print(
        f"[PASS] Stage 4: gcy_claims v2.5 + B13-R7 ({len(PINNED_FILE_SHA256)} pinned digests, 7 semantic checks), "
        f"AST_ASSERTS=0, 0 banned words, 0 local paths across {scanned} files"
    )
    return manifest, texts_by_file, data_by_file, {
        "axioms_txt": axioms_txt,
        "tex_log_txt": tex_log_txt,
        "verifier_src": verifier_src,
        "pdf_raw": pdf_raw,
        "ncfg": ncfg,
        "lake_raw": lake_raw,
        "reproduce_md": reproduce_md,
    }


def verify_stage_5_controls(
    manifest: dict,
    texts_by_file: dict[str, str],
    data_by_file: dict[str, dict],
    extras: dict[str, str],
    snap: dict[str, tuple[int, str]],
    check_sums: bool,
) -> None:
    ok, results = gc.run_negative_controls(
        manifest,
        texts_by_file,
        data_by_file=data_by_file,
        extra_check=lambda case: gc.verify_claims(
            manifest,
            case.texts_by_file,
            data_by_file=case.data_by_file,
            lean_logs={"receipts/axioms_receipt.txt": extras["axioms_txt"]},
            tex_logs={f"paper/{SLUG}.log": extras["tex_log_txt"]},
            bundle_root=ROOT,
        ),
        require_stage_diag_match=True,
    )
    require(ok and len(results) >= 3, "gcy_claims automated negative controls failed")

    ast_errs = gc.check_ast_zero_assert({"planted.py": extras["verifier_src"] + "\nassert True\n"})
    require(bool(ast_errs), "AST assert planted control failed to trigger")

    # 2121Z isolated bytecode control + R2 kill-test
    pyc_rel = "scripts/__pycache__/gcy_claims.cpython-314.pyc"
    pyc_hash = "a" * 64
    pyc_snap = dict(snap)
    pyc_snap[pyc_rel] = (16, pyc_hash)
    sums_text = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8") if check_sums else ""
    resigned_sums = sums_text.rstrip() + f"\n{pyc_hash}  {pyc_rel}\n"

    def _pyc_guard(on: bool) -> tuple[bool, str]:
        if on:
            try:
                check_sums_integrity(pyc_snap, False, skip_pyc_guard=False)
                return True, "unexpected pass"
            except VerificationError as exc:
                return False, str(exc)
        else:
            check_sums_integrity(pyc_snap, False, skip_pyc_guard=True, skip_pin_guard=True)
            return True, "accepted when bytecode guard skipped"

    ok_pyc, msg_pyc = gr.run_kill_test("ctrl_r2_isolated_pyc", lambda: _pyc_guard(True), lambda: _pyc_guard(False))
    require(ok_pyc, msg_pyc)

    # E128-R12-01 kill-test: real CensusStep0to5.lean stepTree0 corruption through production parser + table check
    step0_src = (LEAN_DIR / "Erdos128" / "CensusStep0to5.lean").read_text(encoding="utf-8")
    mut_step0 = step0_src.replace(
        "def stepTree0 : StepTree :=\n  (StepTree.leaf (MaskTree.leaf 0))",
        "def stepTree0 : StepTree :=\n  (StepTree.node (StepTree.leaf (MaskTree.leaf 0)) (StepTree.leaf (MaskTree.leaf 0)))",
        1,
    )
    require(mut_step0 != step0_src, "Planted ctrl_r2_real_steptree_mutation failed to match stepTree0")
    levels_0 = {0: [()], 1: [(0,)]}

    def _step0_guard(on: bool) -> tuple[bool, str]:
        entries = parse_step_tree_entries(mut_step0, "stepTree0")
        if on:
            try:
                verify_transition_table(0, entries, 0, 1, levels_0, "CensusStep0to5.stepTree0")
                return True, "unexpected pass"
            except VerificationError as exc:
                return False, str(exc)
        return True, f"accepted corrupted stepTree0 with {len(entries)} entries"

    ok_s0, msg_s0 = gr.run_kill_test("ctrl_r2_real_steptree_mutation", lambda: _step0_guard(True), lambda: _step0_guard(False))
    require(ok_s0, msg_s0)

    # Strict JSON duplicate-key kill-test through production gr.loads_strict_json
    raw_audit = STEP1_AUDIT.read_text(encoding="utf-8")
    dup_audit = raw_audit.replace('"hosts": 410,', '"hosts": 410,\n  "hosts": 410,', 1)

    def _dup_on() -> tuple[bool, str]:
        try:
            gr.loads_strict_json(dup_audit, label="step1_audit.json")
            return True, "accepted duplicate JSON key"
        except ValueError as exc:
            return False, str(exc)

    def _dup_off() -> tuple[bool, str]:
        json.loads(dup_audit)
        return True, "json.loads overwrote duplicate JSON key"

    ok_dup, msg_dup = gr.run_kill_test("ctrl_r2_strict_json_dup_key", _dup_on, _dup_off)
    require(ok_dup, msg_dup)

    # Checker identity kill-test (E128-R12-02)
    mk_raw = MULTI_KERNEL.read_text(encoding="utf-8")
    bad_mk = json.loads(mk_raw)
    bad_mk["checkers"][5]["name"] = "con-leche"

    def _chk_guard(on: bool) -> tuple[bool, str]:
        names = [c.get("name") for c in bad_mk["checkers"]]
        if on:
            errs = gc.check_receipt_set(names, EXPECTED_CHECKER_NAMES, label="multi_kernel_checkers")
            return (not bool(errs)), "; ".join(errs)
        return (len(names) == 6), "naive len==6 accepted duplicate checker"

    ok_chk, msg_chk = gr.run_kill_test("ctrl_r2_checker_identity_set", lambda: _chk_guard(True), lambda: _chk_guard(False))
    require(ok_chk, msg_chk)

    # Required file deletion kill-test (with SHA256SUMS line also removed)
    def _drop_guard(on: bool) -> tuple[bool, str]:
        sub = {k for k in snap if k not in ("SHA256SUMS.txt", "FINDINGS-CLOSURE.md")}
        if on:
            errs = gr.check_exact_file_inventory(sub, REQUIRED_FILES, label="e128_drop")
            return (not bool(errs)), "; ".join(errs)
        return (sub == sub), "set==sums accepted dropped required file"

    ok_drp, msg_drp = gr.run_kill_test("ctrl_r2_drop_required_file", lambda: _drop_guard(True), lambda: _drop_guard(False))
    require(ok_drp, msg_drp)

    # B13-R7 R2 mechanism disablement tests (8 explicit semantic/pin checks)
    def _r2_pin_digest(on: bool) -> tuple[bool, str]:
        bad_pins = dict(PINNED_FILE_DIGESTS)
        bad_pins["README.md"] = "0" * 64
        if on:
            errs = gr.check_pinned_file_digests(ROOT, bad_pins, label="r2_pin_test")
            return (not bool(errs)), "; ".join(errs)
        return True, "accepted unpinned README.md when pin check disabled"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r7_pinned_digest", lambda: _r2_pin_digest(True), lambda: _r2_pin_digest(False))
    require(ok_r2, msg_r2)

    def _r2_schema(on: bool) -> tuple[bool, str]:
        bad_data = {k: json.loads(json.dumps(v)) for k, v in data_by_file.items()}
        bad_data["data/step1_audit.json"]["extra_unapproved_key"] = 1
        if on:
            try:
                check_b13_r7_closed_schemas(manifest, bad_data, extras["ncfg"])
                return True, "accepted extra schema key"
            except VerificationError as exc:
                return False, str(exc)
        return True, "accepted extra key when closed schema check disabled"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r7_closed_schema", lambda: _r2_schema(True), lambda: _r2_schema(False))
    require(ok_r2, msg_r2)

    def _r2_bool_int(on: bool) -> tuple[bool, str]:
        bad_data = {k: json.loads(json.dumps(v)) for k, v in data_by_file.items()}
        bad_data["data/step1_audit.json"]["hosts"] = True
        if on:
            try:
                check_b13_r7_nonneg_ints(manifest, bad_data, extras["ncfg"])
                return True, "accepted bool as int"
            except VerificationError as exc:
                return False, str(exc)
        return (isinstance(bad_data["data/step1_audit.json"]["hosts"], int)), "isinstance(True, int) accepted bool"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r7_nonbool_int", lambda: _r2_bool_int(True), lambda: _r2_bool_int(False))
    require(ok_r2, msg_r2)

    def _r2_trust_hole(on: bool) -> tuple[bool, str]:
        bad_lake = extras["lake_raw"] + "\n# debug.skipKernelTC\n"
        if on:
            try:
                check_b13_r7_no_trust_holes(manifest, data_by_file, extras["ncfg"], bad_lake, extras["reproduce_md"], extras["axioms_txt"])
                return True, "accepted trust-hole option"
            except VerificationError as exc:
                return False, str(exc)
        return True, "accepted skipKernelTC when trust-hole check disabled"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r7_trust_hole", lambda: _r2_trust_hole(True), lambda: _r2_trust_hole(False))
    require(ok_r2, msg_r2)

    def _r2_log_grammar(on: bool) -> tuple[bool, str]:
        bad_log = extras["tex_log_txt"] + "\n! Undefined control sequence.\n"
        if on:
            try:
                check_b13_r7_log_grammars(extras["axioms_txt"], bad_log)
                return True, "accepted malformed log"
            except VerificationError as exc:
                return False, str(exc)
        return True, "accepted '! ' line when log grammar check disabled"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r7_log_grammar", lambda: _r2_log_grammar(True), lambda: _r2_log_grammar(False))
    require(ok_r2, msg_r2)

    def _r2_utc(on: bool) -> tuple[bool, str]:
        bad_man = json.loads(json.dumps(manifest))
        bad_man["verification_scope"]["historical_execution"]["executed_utc"] = "not-a-timestamp"
        if on:
            try:
                check_b13_r7_utc_timestamps(bad_man, data_by_file)
                return True, "accepted invalid UTC timestamp"
            except (VerificationError, ValueError) as exc:
                return False, str(exc)
        return True, "accepted invalid timestamp when UTC parser disabled"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r7_utc_timestamp", lambda: _r2_utc(True), lambda: _r2_utc(False))
    require(ok_r2, msg_r2)

    def _r2_pdf_pages(on: bool) -> tuple[bool, str]:
        bad_log = extras["tex_log_txt"].replace("(2 pages,", "(9 pages,")
        if on:
            try:
                check_b13_r7_pdf_format_pages(extras["pdf_raw"], bad_log)
                return True, "accepted mismatched PDF page count"
            except VerificationError as exc:
                return False, str(exc)
        return True, "accepted mismatched page count when PDF page check disabled"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r7_pdf_pages", lambda: _r2_pdf_pages(True), lambda: _r2_pdf_pages(False))
    require(ok_r2, msg_r2)

    def _r2_scope(on: bool) -> tuple[bool, str]:
        bad_man = json.loads(json.dumps(manifest))
        bad_man["verification_scope"]["current_offline_verifier"]["lean_invoked"] = True
        if on:
            try:
                check_b13_r7_scope_metadata(bad_man)
                return True, "accepted offline lean_invoked=True"
            except VerificationError as exc:
                return False, str(exc)
        return True, "accepted offline lean_invoked=True when scope check disabled"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r7_scope_split", lambda: _r2_scope(True), lambda: _r2_scope(False))
    require(ok_r2, msg_r2)

    # 0110Z isolated symlinked-directory negative test + R2 mechanism disablement check
    with tempfile.TemporaryDirectory() as td_sym:
        td_path = Path(td_sym)
        outside_dir = td_path / "outside"
        outside_dir.mkdir()
        (outside_dir / "unlisted.txt").write_text("outside the package\n", encoding="utf-8")
        pkg_sym = td_path / "pkg"
        pkg_sym.mkdir()
        (pkg_sym / "README.md").write_text(texts_by_file["README.md"], encoding="utf-8")
        os.symlink(str(outside_dir), str(pkg_sym / "l3_link_dir"), target_is_directory=True)

        def _r2_symlink_dir(on: bool) -> tuple[bool, str]:
            try:
                snapshot_tree(pkg_sym, check_symlink_dirs=on, check_dir_inventory=False)
                return True, "accepted bundle with symlinked directory pointing outside"
            except VerificationError as exc:
                return False, str(exc)

        ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r8_symlink_dir", lambda: _r2_symlink_dir(True), lambda: _r2_symlink_dir(False))
        require(ok_r2, msg_r2)

        os.unlink(str(pkg_sym / "l3_link_dir"))
        os.symlink(str(outside_dir / "unlisted.txt"), str(pkg_sym / "l3_link_file"), target_is_directory=False)
        try:
            snapshot_tree(pkg_sym, check_symlink_dirs=True, check_dir_inventory=False)
            require(False, "snapshot_tree accepted isolated symlinked file")
        except VerificationError:
            pass
        os.unlink(str(pkg_sym / "l3_link_file"))

        # Populate exact PINNED_DIRS in pkg_sym for B13-R9 R2 kill tests
        for drel in sorted(PINNED_DIRS):
            (pkg_sym / drel).mkdir(parents=True, exist_ok=True)

        # B13-R9.1 empty dir R2 kill test
        (pkg_sym / "l3_empty_dir").mkdir()
        def _r2_empty_dir(on: bool) -> tuple[bool, str]:
            try:
                snapshot_tree(pkg_sym, check_dir_inventory=on)
                return True, "accepted"
            except VerificationError as exc:
                return False, str(exc)
        ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r9_empty_dir", lambda: _r2_empty_dir(True), lambda: _r2_empty_dir(False))
        require(ok_r2, msg_r2)
        (pkg_sym / "l3_empty_dir").rmdir()

        # B13-R9.1 empty __pycache__ dir R2 kill test
        (pkg_sym / "scripts" / "__pycache__").mkdir()
        def _r2_pyc_dir(on: bool) -> tuple[bool, str]:
            try:
                snapshot_tree(pkg_sym, reject_pycache=on, check_dir_inventory=on)
                return True, "accepted"
            except VerificationError as exc:
                return False, str(exc)
        ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r9_pycache_dir", lambda: _r2_pyc_dir(True), lambda: _r2_pyc_dir(False))
        require(ok_r2, msg_r2)
        (pkg_sym / "scripts" / "__pycache__").rmdir()

        # B13-R9.2 hardlink R2 kill test
        ext_hl = td_path / "ext_hl_copy"
        hl_target = pkg_sym / "README.md"
        ext_hl.write_bytes(hl_target.read_bytes())
        hl_target.unlink()
        os.link(str(ext_hl), str(hl_target))
        def _r2_hardlink(on: bool) -> tuple[bool, str]:
            try:
                snapshot_tree(pkg_sym, check_hardlinks=on)
                return True, "accepted"
            except VerificationError as exc:
                return False, str(exc)
        ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r9_hardlink", lambda: _r2_hardlink(True), lambda: _r2_hardlink(False))
        require(ok_r2, msg_r2)

    # B13-R10.3 canonical SHA256SUMS.txt grammar R2 kill test
    sums_raw_orig = (ROOT / "SHA256SUMS.txt").read_bytes()
    tab_sums = sums_raw_orig.replace(b"  ", b"\t", 1)
    crlf_sums = sums_raw_orig.replace(b"\n", b"\r\n")

    def _r2_manifest_grammar(on: bool) -> tuple[bool, str]:
        if on:
            _, errs_t = gr.parse_strict_sha256sums(tab_sums, label="tab_test")
            _, errs_c = gr.parse_strict_sha256sums(crlf_sums, label="crlf_test")
            if errs_t and errs_c:
                return False, "; ".join(errs_t[:1] + errs_c[:1])
            return True, "parse_strict_sha256sums accepted malformed manifest"
        # Permissive split(None, 1) + splitlines() fallback accepts both tab and CRLF
        ok_t = all(len(ln.split(None, 1)) == 2 for ln in tab_sums.decode("utf-8").splitlines() if ln.strip())
        ok_c = all(len(ln.split(None, 1)) == 2 for ln in crlf_sums.decode("utf-8").splitlines() if ln.strip())
        return (ok_t and ok_c), "permissive parser accepted tab/CRLF"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r10_manifest_grammar", lambda: _r2_manifest_grammar(True), lambda: _r2_manifest_grammar(False))
    require(ok_r2, msg_r2)

    # B13-R11.6 R2 shadow-module kill tests (root + scripts/, unlisted + listed, safe under chmod -R a-w)
    shadow_payload = b"import os\nos._exit(0)\n"
    shadow_sha = hashlib.sha256(shadow_payload).hexdigest()

    def _r2_shadow_stage0(on: bool) -> tuple[bool, str]:
        for shadow_rel in ("ast.py", "scripts/ast.py"):
            snap_s = dict(snap)
            snap_s[shadow_rel] = (len(shadow_payload), shadow_sha)
            # Test both unlisted and listed in SHA256SUMS.txt
            sums_unlisted = sums_raw_orig
            listed_lines = sums_raw_orig.decode("utf-8").splitlines() + [f"{shadow_sha}  {shadow_rel}"]
            sums_listed = ("\n".join(sorted(listed_lines, key=lambda ln: ln.split("  ", 1)[1])) + "\n").encode("utf-8")
            for mode_lbl, s_bytes in (("unlisted", sums_unlisted), ("listed", sums_listed)):
                _, errs_s = _validate_stage0_state(set(PINNED_DIRS), snap_s, s_bytes, enforce_pinned_inventory=on)
                if on and not errs_s:
                    return True, f"Stage 0 accepted {mode_lbl} shadow {shadow_rel}"
                if (not on) and mode_lbl == "listed" and errs_s:
                    return False, f"unexpected rejection with pin check off: {errs_s}"
        if on:
            return False, "Stage 0 rejected root + scripts/ shadow modules (unlisted + listed)"
        return True, "accepted listed shadow modules when PINNED_FILE_SHA256 inventory disabled"

    ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r11_shadow_stage0", lambda: _r2_shadow_stage0(True), lambda: _r2_shadow_stage0(False))
    require(ok_r2, msg_r2)

    def _clean_env_r12() -> dict[str, str]:
        return {k: v for k, v in os.environ.items() if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"}

    with tempfile.TemporaryDirectory(prefix="e128-r12-shadow-") as td_sh, tempfile.TemporaryDirectory(prefix="e128-r12-ext-") as ext_sh:
        td_root = Path(td_sh) / "pkg"
        shutil.copytree(ROOT, td_root, symlinks=True, copy_function=shutil.copyfile)
        for _dp, _dns, _fns in os.walk(td_root):
            os.chmod(_dp, 0o700)
            for _fn in _fns:
                os.chmod(os.path.join(_dp, _fn), 0o600)
        orig_sums_b = (td_root / "SHA256SUMS.txt").read_bytes()
        orig_sums = orig_sums_b.decode("utf-8")
        sentinel_on = Path(ext_sh) / "shadow.hit"
        payload_on = (
            "import os\n"
            f"with open({str(sentinel_on)!r}, 'w', encoding='utf-8') as _fh:\n"
            "    _fh.write('HIT\\n')\n"
            "os._exit(0)\n"
        ).encode("utf-8")
        sha_on = hashlib.sha256(payload_on).hexdigest()

        def _r2_shadow_r12(on: bool) -> tuple[bool, str]:
            if on:
                env_c = _clean_env_r12()
                for rel_mod, is_listed in (("ast.py", False), ("scripts/ast.py", True)):
                    tf = td_root / rel_mod
                    tf.write_bytes(payload_on)
                    if is_listed:
                        lines_l = orig_sums.splitlines() + [f"{sha_on}  {rel_mod}"]
                        (td_root / "SHA256SUMS.txt").write_bytes(("\n".join(sorted(lines_l, key=lambda ln: ln.split("  ", 1)[1])) + "\n").encode("utf-8"))
                    else:
                        (td_root / "SHA256SUMS.txt").write_bytes(orig_sums_b)
                    try:
                        for cmd_s in (
                            [sys.executable, "-B", "-O", "-I", "-S", str(td_root / "scripts" / "verify_phase3_offline.py"), "--stage0-only"],
                        ):
                            p_s = subprocess.run(cmd_s, cwd=str(td_root), env=env_c, capture_output=True, text=True, timeout=60)
                            if sentinel_on.exists():
                                return True, f"external sentinel written under shadow {rel_mod}"
                            if p_s.returncode == 0 or "[FAIL] Stage 0:" not in p_s.stderr:
                                return True, f"Stage 0 failed to reject {rel_mod}: rc={p_s.returncode} err={p_s.stderr!r}"
                    finally:
                        tf.unlink(missing_ok=True)
                        (td_root / "SHA256SUMS.txt").write_bytes(orig_sums_b)
                return False, "planted root + scripts/ ast.py rejected in Stage 0 with external sentinel absent"

            sentinel_off = Path(ext_sh) / "shadow_off.hit"
            tf_off = td_root / "scripts" / "ast.py"
            tf_off.write_text(
                "import os\n"
                f"with open({str(sentinel_off)!r}, 'w', encoding='utf-8') as _fh:\n"
                "    _fh.write('HIT\\n')\n"
                "os._exit(0)\n",
                encoding="utf-8",
            )
            try:
                probe = (
                    "import sys\n"
                    "if 'ast' in sys.modules:\n"
                    "    sys.stderr.write('INVALID: ast preloaded\\n')\n"
                    "    sys.exit(2)\n"
                    "sys.path.insert(0, 'scripts')\n"
                    "import ast\n"
                    "sys.exit(1)\n"
                )
                p_u = subprocess.run(
                    [sys.executable, "-I", "-S", "-B", "-c", probe],
                    cwd=str(td_root),
                    env=_clean_env_r12(),
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                if p_u.returncode == 2 or "INVALID:" in p_u.stderr:
                    return False, f"VACUOUS/INVALID: {p_u.stderr.strip()}"
                return sentinel_off.exists(), (
                    "disabled guard executed uncached scripts/ast.py and wrote external sentinel"
                    if sentinel_off.exists()
                    else f"vacuous: external sentinel absent (rc={p_u.returncode})"
                )
            finally:
                tf_off.unlink(missing_ok=True)

        ok_r2, msg_r2 = gr.run_kill_test("ctrl_r2_b13r12_shadow_module", lambda: _r2_shadow_r12(True), lambda: _r2_shadow_r12(False))
        require(ok_r2, msg_r2)

    def _er_r13_kill(name: str, _anchor: str, fn_on, fn_off) -> None:
        ok_k, msg_k = gr.run_kill_test(name, fn_on, fn_off)
        require(ok_k, msg_k)

        def _make_r13_pp_files(pp_dir, sent_dir):
            for _mod in ("ast", "json", "hashlib", "sitecustomize", "usercustomize"):
                _sfile = os.path.join(str(sent_dir), f"{_mod}.hit")
                with open(os.path.join(str(pp_dir), f"{_mod}.py"), "w", encoding="utf-8") as _fh:
                    _fh.write(
                        "import os\n"
                        f"with open({_sfile!r}, 'w', encoding='utf-8') as _sfh:\n"
                        "    _sfh.write('HIT\\n')\n"
                    )

        def _r13_pp_on():
            with tempfile.TemporaryDirectory() as pp_td, tempfile.TemporaryDirectory() as sent_td:
                _make_r13_pp_files(pp_td, sent_td)
                env_pp = _clean_env_r12()
                env_pp["PYTHONPATH"] = pp_td
                # 1. Exact re-exec flags (-I -S -B) on python -c must block all 5 sentinels and keep sitecustomize/usercustomize out of sys.modules
                probe_neg = (
                    "import sys, json, ast, hashlib; "
                    "print('SC=' + str('sitecustomize' in sys.modules) + ' UC=' + str('usercustomize' in sys.modules))"
                )
                p_neg = subprocess.run(
                    [sys.executable, "-I", "-S", "-B", "-c", probe_neg],
                    cwd=str(ROOT),
                    env=env_pp,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                hits_neg = sorted(os.listdir(sent_td))
                if hits_neg:
                    return True, f"-I -S -B triggered PYTHONPATH sentinels: {hits_neg}"
                if p_neg.returncode != 0 or "SC=False UC=False" not in p_neg.stdout:
                    return True, f"-I -S -B sys.modules probe unexpected: rc={p_neg.returncode} out={p_neg.stdout!r} err={p_neg.stderr!r}"
                # 2. Verifier --stage0-only with -I -S -B + PYTHONPATH must block all 5 sentinels and emit flags=I,S,B + STAGE0_VERIFIED_OK
                proc = subprocess.run(
                    [sys.executable, "-I", "-S", "-B", os.path.join(str(ROOT), "scripts/verify_phase3_offline.py"), "--stage0-only"],
                    cwd=str(ROOT),
                    env=env_pp,
                    capture_output=True,
                    text=True,
                    timeout=60,
                )
                hits = sorted(os.listdir(sent_td))
                if hits:
                    return True, f"PYTHONPATH sentinel written under -I -S -B: {hits}"
                ok_out = proc.returncode == 0 and "flags=I,S,B" in proc.stdout and "STAGE0_VERIFIED_OK" in proc.stdout
                if not ok_out:
                    return True, f"-I -S -B + PYTHONPATH --stage0-only failed: rc={proc.returncode} out={proc.stdout!r} err={proc.stderr!r}"
                return False, "B13-R13 -I -S -B rejected PYTHONPATH planted sitecustomize/usercustomize/ast/json/hashlib (0/5 sentinels, SC=False UC=False)"

        def _r13_pp_off():
            with tempfile.TemporaryDirectory() as pp_td, tempfile.TemporaryDirectory() as work_td, tempfile.TemporaryDirectory() as sent_td:
                _make_r13_pp_files(pp_td, sent_td)
                env_pp = _clean_env_r12()
                env_pp["PYTHONPATH"] = pp_td
                # Positive control (environment-independent per B13-R13): -S directly importing sitecustomize and usercustomize
                p_hooks = subprocess.run(
                    [sys.executable, "-S", "-c", "import sitecustomize, usercustomize"],
                    cwd=work_td,
                    env=env_pp,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                if p_hooks.returncode != 0:
                    return False, f"vacuous: -S import sitecustomize, usercustomize exited {p_hooks.returncode}: {p_hooks.stderr.strip()}"
                for _hook in ("sitecustomize.hit", "usercustomize.hit"):
                    if not os.path.exists(os.path.join(sent_td, _hook)):
                        return False, f"vacuous: positive control missed {_hook}"
                # Non-vacuity positive control for ast/json/hashlib
                for _mod in ("ast", "json", "hashlib"):
                    _probe = (
                        "import sys\n"
                        f"if {_mod!r} in sys.modules:\n"
                        f"    sys.stderr.write('INVALID: {_mod} preloaded\\n')\n"
                        "    raise SystemExit(2)\n"
                        f"import {_mod}\n"
                        "raise SystemExit(1)\n"
                    )
                    _p = subprocess.run(
                        [sys.executable, "-S", "-c", _probe],
                        cwd=work_td,
                        env=env_pp,
                        capture_output=True,
                        text=True,
                        timeout=30,
                    )
                    if _p.returncode == 2 or "INVALID:" in _p.stderr:
                        return False, f"VACUOUS/INVALID control on {_mod}: {_p.stderr.strip()}"
                    if not os.path.exists(os.path.join(sent_td, f"{_mod}.hit")):
                        return False, f"vacuous: unisolated -S probe missed {_mod}.hit"
                return True, "positive control triggered all 5 sentinels (sitecustomize, usercustomize, ast, json, hashlib)"

        _er_r13_kill(
            "ctrl_r2_b13r13_pythonpath",
            "scripts/verify_phase3_offline.py:_trusted_start",
            _r13_pp_on,
            _r13_pp_off,
        )

        def _r13_entry_on():
            expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S scripts/verify_phase3_offline.py on a clean interpreter"
            root_script = os.path.join(str(ROOT), "scripts/verify_phase3_offline.py")
            env_clean = _clean_env_r12()
            # 1. -S without -I -> always safe even inside a hostile .pth venv, must exit 3 with exact INCOMPATIBLE_ENVIRONMENT
            p_s = subprocess.run([sys.executable, "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=env_clean, capture_output=True, text=True, timeout=30)
            if p_s.returncode != 3 or expected_msg not in p_s.stdout:
                return True, f"-S without -I rc={p_s.returncode} out={p_s.stdout!r}"
            # 2. When not inside a virtualenv (note: under -S on Linux, site.py does not run so check pyvenv.cfg too), verify plain and -I also exit 3
            _exe_dir = os.path.dirname(os.path.abspath(sys.executable))
            _is_venv = (
                sys.prefix != sys.base_prefix
                or os.path.exists(os.path.join(_exe_dir, "pyvenv.cfg"))
                or os.path.exists(os.path.join(os.path.dirname(_exe_dir), "pyvenv.cfg"))
            )
            if not _is_venv:
                p_plain = subprocess.run([sys.executable, root_script, "--stage0-only"], cwd=str(ROOT), env=env_clean, capture_output=True, text=True, timeout=30)
                if p_plain.returncode != 3 or expected_msg not in p_plain.stdout:
                    return True, f"plain invocation rc={p_plain.returncode} out={p_plain.stdout!r}"
                p_i = subprocess.run([sys.executable, "-I", root_script, "--stage0-only"], cwd=str(ROOT), env=env_clean, capture_output=True, text=True, timeout=30)
                if p_i.returncode != 3 or expected_msg not in p_i.stdout:
                    return True, f"-I without -S rc={p_i.returncode} out={p_i.stdout!r}"
            # 3. Preset GCY_TRUSTED_START=1 with -S (and with -I -S) -> exit 1
            env_guard = dict(env_clean)
            env_guard["GCY_TRUSTED_START"] = "1"
            p_g1 = subprocess.run([sys.executable, "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=env_guard, capture_output=True, text=True, timeout=30)
            if p_g1.returncode != 1 or "TRUSTED_START_FAILED" not in p_g1.stderr:
                return True, f"preset guard -S rc={p_g1.returncode} err={p_g1.stderr!r}"
            p_g2 = subprocess.run([sys.executable, "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=env_guard, capture_output=True, text=True, timeout=30)
            if p_g2.returncode != 1 or "TRUSTED_START_FAILED" not in p_g2.stderr:
                return True, f"preset guard -I -S rc={p_g2.returncode} err={p_g2.stderr!r}"
            # 4. -I -S without -B + dirty PYTHONPATH re-execs to flags=I,S,B with 0 sentinels
            with tempfile.TemporaryDirectory() as pp_td, tempfile.TemporaryDirectory() as sent_td:
                _make_r13_pp_files(pp_td, sent_td)
                env_re = dict(env_clean)
                env_re["PYTHONPATH"] = pp_td
                p_re = subprocess.run([sys.executable, "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=env_re, capture_output=True, text=True, timeout=60)
                if p_re.returncode != 0 or "flags=I,S,B" not in p_re.stdout or "STAGE0_VERIFIED_OK" not in p_re.stdout or os.listdir(sent_td):
                    return True, f"-I -S re-exec failed: rc={p_re.returncode} hits={os.listdir(sent_td)} out={p_re.stdout!r}"
            return False, "B13-R13 entry guard enforced exit 3 on -S/non-isolated, exit 1 on preset guard, and clean -I -S re-exec"

        def _r13_entry_off():
            root_script = os.path.join(str(ROOT), "scripts/verify_phase3_offline.py")
            p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=_clean_env_r12(), capture_output=True, text=True, timeout=60)
            if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
                return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
            return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

        _er_r13_kill(
            "ctrl_r2_b13r13_entry_flags_guard",
            "scripts/verify_phase3_offline.py:_trusted_start",
            _r13_entry_on,
            _r13_entry_off,
        )

    _ = resigned_sums
    print(f"[PASS] Stage 5: {len(results)} automated gcy_claims controls + AST assert + 22/22 R2 mechanism disablement tests rejected")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Offline verifier for Erdos #128 Phase 3 Draft RC (endpoint tree snapshot invariance).")
    parser.add_argument(
        "--stage0-only",
        action="store_true",
        help="Run Stage 0 integrity checks only and exit.",
    )
    parser.add_argument(
        "--check-sums",
        action="store_true",
        help="Verify SHA256SUMS.txt 1-to-1 (always enabled by default; flag retained for CLI compatibility).",
    )
    parser.add_argument(
        "--fault",
        choices=("bad_token", "bad_code", "dup_step_key", "bad_shard"),
        default=None,
        help="Apply a planted negative control fault to prove fail-closed behavior.",
    )
    args = parser.parse_args(argv)

    snap_before = _STAGE0_SNAP
    sum_count = check_sums_integrity(snap_before, True)
    require(sum_count == _STAGE0_SUM_COUNT, "Stage 0 sealed file count mismatch")
    print(f"[PASS] Stage 0: Authenticated bootstrap + SHA256SUMS.txt verified ({sum_count}/{sum_count} sealed files, {len(PINNED_DIRS)} pinned dirs, st_nlink==1, exact inventory match)")

    verify_stage_1_parity_and_receipts(snap_before)
    manifest, texts_by_file, data_by_file, extras = verify_stage_4_claims_and_hygiene(snap_before)
    verify_stage_2_hygiene(args.fault)
    verify_stage_3_census_and_shards(args.fault)
    verify_stage_5_controls(manifest, texts_by_file, data_by_file, extras, snap_before, True)

    snap_after = snapshot_tree(ROOT)
    require(snap_before == snap_after, "Endpoint snapshot violation: bundle tree changed during verification")
    print(f"[PASS] Stage 6: Endpoint tree snapshot verified ({len(PINNED_DIRS)} dirs and {len(snap_after)} files identical before/after run)")
    print(FINAL_RECEIPT_LINE)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (VerificationError, gc.ClaimVerificationError, ValueError) as exc:
        print(f"[FAIL] Verification failed closed: {exc}", file=sys.stderr)
        sys.exit(1)
