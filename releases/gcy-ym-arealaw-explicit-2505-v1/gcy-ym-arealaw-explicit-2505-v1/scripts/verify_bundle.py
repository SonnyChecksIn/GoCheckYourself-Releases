#!/usr/bin/env python3
"""Offline GCY Standard (gcy-standard/2026) verifier for gcy-ym-arealaw-explicit-2505-v1.

Safe under `python -B -O -I`. Contains zero Python AST `assert` statements and writes zero
bytes inside the unpacked bundle root.

Stages:
  Stage 0: SHA256SUMS.txt 1-to-1 integrity check and zero-write tree snapshot.
  Stage 1: AST zero-assert check, wording/privacy hygiene scan, and cross-file parity.
  Stage 2: Pure Python stdlib Fraction + rational Taylor enclosure of all 8 configs + outward rounding.
  Stage 3: Outward 256-bit flint.arb interval cross-check (skipped under --exact-stdlib).
  Stage 4: Isolated temp-dir Lean 4.34.1 lake build + leanchecker + CheckReplay B3+/B4+ + PlantedFault.lean
           (skipped under --skip-lean).
  Stage 5: Isolated planted negative controls (9 Python controls + B4 invalid --lean control).
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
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

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
BUNDLE_ROOT = HERE.parent
DATA_PATH = BUNDLE_ROOT / "data" / "verified_constants.json"
LEAN_DIR = BUNDLE_ROOT / "lean"
SLUG = "gcy-ym-arealaw-explicit-2505-v1"
EXPECTED_LEAN_VERSION = "4.34.1"

EXPECTED_PAYLOAD_FILES = frozenset({
    "CITATION.cff",
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "data/verified_constants.json",
    "lean/AreaLawChecker.lean",
    "lean/CheckReplay.lean",
    "lean/PlantedFault.lean",
    "lean/VerifyAll.lean",
    "lean/lake-manifest.json",
    "lean/lakefile.toml",
    "lean/lean-toolchain",
    "scripts/verify_bundle.py",
})

PINNED_LEAN_TARGET_TYPE_SHA256 = {
    "cert_d2_perim_ok": "184387970dba04f30ffadbaa13841deed0fd4a59a279d37d7e08252101f77e77",
    "cert_d3_perim_ok": "63099aa1d1b0486da120221226605797876b9bab743e9168877ae2e185e8af1b",
    "cert_d4_perim_ok": "c0a59ddf6323464d04a9e817551b3bb6765f1c450592946eda1a6ab214455919",
    "cert_d5_perim_ok": "8cd07018ed33e4315fcd767fb7ac3d747a2a0d1acd25e8c6d4a3000305122275",
    "cert_d2_allrect_ok": "212c6b7dfaeda464beaa6bfa32a47eb0432682d505e59c6360f3a0f6ccd9bbd3",
    "cert_d3_allrect_ok": "5adb6f7009c5eb685a16eed677d55913c008d74e9bfddbef9aa61c22665a11df",
    "cert_d4_allrect_ok": "200368c86e8028bfba4215bde4fb5c700c44d42eaad5c5298efee3ab29131295",
    "cert_d5_allrect_ok": "1e6b2f25f563934c58f437e37b5f1d0dac93dac2ee600c5936560fd929ece4c3",
    "all_ym_arealaw_certs_ok": "f30fedf7b778bff500a79c6ee077c4661affb97e99ec42c5edbad433aa41ace6",
    "cert_d2_perim_trunc_b3_ok": "78bc6c4f9795e80fe431e9abeeb83bb34c6f32b1998751565dedb4461ebf2cc1",
    "cert_d3_perim_trunc_b3_ok": "213b931c895d960716593ef33aa06612846e19585cb845f5c24547f985278c24",
    "cert_d4_perim_trunc_b3_ok": "2a5be9d3f3420ba9435b0b84889cd79e634f49112ab6649b55ec0ba3530be1ff",
    "cert_d5_perim_trunc_b3_ok": "c16b9fb44f6c331358b09a60e896418e0fd1238037c7759fabef7409e8f22c23",
    "cert_d2_allrect_trunc_b3_ok": "7c77c24afac907de8be0dc7c44ff8e1fbc39f829a5b990cd862bfed4e28a22cd",
    "cert_d3_allrect_trunc_b3_ok": "7e198ab8efadb68c5048f0fb3208297db46b76e11967a784709b28faab4a57f1",
    "cert_d4_allrect_trunc_b3_ok": "8db50cad0951d6df0adce786c1a1416d3a95cc04b04bd520eefe76329695cb32",
    "cert_d5_allrect_trunc_b3_ok": "7d06b7922b08f517b2db7f9725e0a22ee3e60bd537bc192808ed2bbb46775ce7",
    "all_ym_trunc_b3_certs_ok": "86e0830b1f0949187847bcd901f59c3a508bbbb8fb9c22c774c56f6dec6d9479",
    "geom_invariants_verified": "d1f8f64dc18ff09ae9f48b15e26f4ecfc8c3e9f79d9c79d309a9713f1233414c",
    "YmAreaLawLean.geom_invariants_exact": "d73395f84919afe1ca8036ed20230a33124c8531f9c8e5f2b26a493bff734a30",
}

PINNED_LEAN_HELPER_DEF_SHA256 = {
    "YmAreaLawLean.DimCert": "748f8afe9720ff8f8a95a17e42240b4317d007d0dda8dadf1e625e85988bc46f",
    "YmAreaLawLean.DimCert.allRect": "92df15f282bb77f73a41bb6c568282fe800d92e610e9a184eb2e3cbc28d7889c",
    "YmAreaLawLean.DimCert.bMin": "c1a91f4add4b319f517092f3166c4742e40db1bf82b65da1610c37f7025cc326",
    "YmAreaLawLean.DimCert.bTrunc": "0f63e80a7ceff791dce6a3b3478dd36a3cf4bbc50fa547c315fd3e529d5fcb29",
    "YmAreaLawLean.DimCert.beta0": "db92b7f3a8efcf241bd59554cf98e8afbd3cfc7a0609a2de611ba30bddf92cd3",
    "YmAreaLawLean.DimCert.cQ": "eeba58275ee453dad0021f6266c0f65f2070ee1df769720da8a592168065d1ef",
    "YmAreaLawLean.DimCert.d": "26eda41735ac8a51a3120fa90fba0fec7c1d45e814842e134d87c894f1e7cf7c",
    "YmAreaLawLean.DimCert.expRLo": "16965a79c685b9d84dcb0ead840d896afb73e65e9d385f0faefe4b3378dc46f6",
    "YmAreaLawLean.DimCert.lEta": "f2214c1f3ee47542daa6c3b9dbaf7023f821beacc5cb362765c1b4ff2f5a94b9",
    "YmAreaLawLean.DimCert.mk": "606411ef17580034bfb06dac5615bc6e9393aa99065e0ee7a9dc134d12bb2a5e",
    "YmAreaLawLean.DimCert.n0": "6e9be1af13d370e2f82bbdcdb42c5b83a7391b5af2c5dd595e2001a7b41856b8",
    "YmAreaLawLean.DimCert.n0Trunc": "83fa38b947de407ddd0e2704d004a0f7dd1a049ffaaa966b5f9d99f666957f5b",
    "YmAreaLawLean.DimCert.rNetWitness": "46a1896a2989b295d9150653f596c0405d0c58cb22ab8af28b5bdcfb7dee8421",
    "YmAreaLawLean.DimCert.rho": "2ecffb19909026fa2428dbd0d0541cdcb52329653f36860f58c4f9c3c95955bc",
    "YmAreaLawLean.DimCert.theta12": "8966273fe704298edee97d11551b59400396c08faf60b561706c6a02744e44aa",
    "YmAreaLawLean.DimCert.theta3": "91fac7ce41b2f1c0fd51a2d14abab2051fe80114309f2050c80ca6f086b20818",
    "YmAreaLawLean.DimCert.theta4": "2453889f94ceb7a46dd3efad6ce6e589df7269c730bc8bd99e38a5c6c208f5c9",
    "YmAreaLawLean.DimCert.uBad": "1c4f5e4bd961d8b3b92d28b45be9537b396193a951a17adbb66239c925e0fac2",
    "YmAreaLawLean.QPos": "a8dfcdce9b086f3a0378324eb808908b29fe1d1b15d8ad8ca772377ecc06dc1b",
    "YmAreaLawLean.QPos.add": "d20e8aebeeab79d64336b4d8df027578fa398f20675d945bb6766f6b4780b3c9",
    "YmAreaLawLean.QPos.den": "d6aeefa4d9b22e23b4f23f7fe091c6fcbaf979c5bc872eaedcc0fbe4722e4ffa",
    "YmAreaLawLean.QPos.div": "5336bf6910fbcb0ff1626b47aff32b0480b954c9695e56ce8a53e62ed3b127da",
    "YmAreaLawLean.QPos.inv": "243461e0ede4335806f844bc560a67eeb44e13002d3d95c709264101947d209e",
    "YmAreaLawLean.QPos.le": "ffbd349faccd2eaa9ffc1e0019d43317c69e45221cb4796a3aed5f5711509d20",
    "YmAreaLawLean.QPos.lt": "b76780668fae454e8bcb674c12b95ac2f38c81aefbcd791014e29fa9c046f64e",
    "YmAreaLawLean.QPos.mk": "f82349b3b7212c76268473c90f4cb46724e5bdb556992e978e00da4920962c2a",
    "YmAreaLawLean.QPos.mkNorm": "1ef8e14ba1a49fe9f2ddb1300de78f64df33e26d65554a06a19a6217014165b9",
    "YmAreaLawLean.QPos.mul": "6b33c45d72daeb7b3967280582672aa7e82206fd30b0902bf89a3fe49f39ba1d",
    "YmAreaLawLean.QPos.norm": "b8904608d228cc19aabc8309cc895b52acc38659d10ada1d1d754b702b89bbfe",
    "YmAreaLawLean.QPos.num": "b7779b1aa65bb2156514094155fd39ab25e86494efdae9586a11cee976517403",
    "YmAreaLawLean.QPos.ofNat": "fd583a5829522b502545320fa2a046f8068222403c356f33e618f0dea1d54d04",
    "YmAreaLawLean.QPos.pow": "62328862ff6062e9ea11050878fa6406dadd757dde490c8f9b0d54b685d8cc3c",
    "YmAreaLawLean.QPos.powAux": "b74ffb1ae19a4b245108033bd3987d0c6aa616a7de23643ffa94d1eebe665448",
    "YmAreaLawLean.QPos.powAux._f": "701c1d8a6d0edee58f33aca66ac7d67d92f0a3c2c6e74cf39400c9086e32f3d2",
    "YmAreaLawLean.QPos.powAux.match_1": "7e85b64f2e0b20009a417c7b0bd77d9162faad2c4ee61954e001006e4c2b2710",
    "YmAreaLawLean.QPos.sub?": "52b00ea29e49001183a3126181b283d03bdd3b91bf7a9cb77b83172a74aa7ede",
    "YmAreaLawLean.expTaylorBounds": "929ead2d07d85da6fb8c508c1781fce5626117445da3087024ae289321b36bd7",
    "YmAreaLawLean.expTaylorBounds.go": "de690b9a608efc290a137d309f80cc86d7c3e72b3e4ddb46e0b9d75b3605b35f",
    "YmAreaLawLean.expTaylorBounds.go._f": "2263498cb760dc38daa58a6c044a1707c79226a7d41ef38ee57c72796afaaab2",
    "YmAreaLawLean.expTaylorBounds.match_1": "d8242bb910e2245454dcab5dbac1d42f2aba8dca36ea079e30b133ac772b9446",
    "YmAreaLawLean.expTaylorBounds.match_3": "5db78279e05d22c60146213be39594e240daa143e5ccf8333b8d03e808a3164c",
    "YmAreaLawLean.verifyDimCert": "205db164cbcccc5103ff6b42e9195751e6814cd505f9816ce01a5a6b39e1a119",
    "YmAreaLawLean.verifyDimCert.match_1": "1c18067897bb95a4f2f9bcda7bfd1d124df9b413ff0cb69a1941118da9c8bb02",
    "YmAreaLawLean.verifyLemmaB3At": "7b221283024983b0d4b3050f4abe98bc93c377df0f3df0f3fd8421bb94e191fd",
    "YmAreaLawLean.verifyLemmaB3At._sparseCasesOn_1": "fc3d4a77d19525126e107d7802f7dbaa0961deba465f9135359e62ac302a867d",
    "YmAreaLawLean.verifyLemmaB3At.match_1": "2b077d310f3979b9d75addfd8e12d8b789dc4f6b12e2e153c339c44c097f64d5",
    "YmAreaLawLean.verifyLemmaB3At.match_4": "3f1b718d522c78be3cd1222f6cb0c9fbda831436bdf7a29010e827f37e66a888",
    "YmAreaLawLean.verifyLemmaB3At.match_6": "05b6390451cb97055cad0a5eefd151e7d1d00833334ed86ad9e3f21f2be4ac16",
    "YmAreaLawLean.verifyTruncB3Cert": "4dc73e9cc3f9d59559eebaf252918a25bbe44aea2dc4a3c0bf3799d5e2ef9cfe",
    "allCertsList": "fa8d1c059998c0e62493bd94b03cbaf0996b7d74696877c5744c58d34b47828b",
    "certD2AllRect": "eea31263aae65f974456c57107887c4e2a98687188a4c8320b138f480a0e5229",
    "certD2Perim": "ba2cd47e643c51821b51a9ea4f90d90fc4fb98e486ee5c1f603723a79431de39",
    "certD3AllRect": "3ab6f4ea0a5e256126d6deda19c7f037a2af8900e708f22fba592c3b51721f02",
    "certD3Perim": "9c5915a77d7ede1afb596396d0957e722edad87e92ac3ab2e69a43be4263a071",
    "certD4AllRect": "182afac2b981e7317f356469616de3534509ca7063afbdef3e82dad2a68c3d49",
    "certD4Perim": "70e866356051ecd5a853e590787f7894f85f9d3c5dc62a903e75867689044053",
    "certD5AllRect": "a129b3cd64880401c1b0ec6646c672d88dca10c764cd0249e83f1a93833b7715",
    "certD5Perim": "583ad34ab284f2529febe43148269de6320e32303206fca00e674f9e185bc57c",
}


class VerificationError(RuntimeError):
    pass


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def snapshot_tree(root: Path) -> dict[str, tuple[int, str] | None]:
    snap: dict[str, tuple[int, str] | None] = {}
    for dp, dns, fs in os.walk(root):
        dns.sort()
        fs.sort()
        rel_d = Path(dp).relative_to(root).as_posix()
        snap["dir:" + rel_d] = None
        for fn in fs:
            fp = Path(dp) / fn
            raw = fp.read_bytes()
            snap[fp.relative_to(root).as_posix()] = (len(raw), sha256_bytes(raw))
    return snap


# ---------------------------------------------------------------------------
# Stage 0: Integrity
# ---------------------------------------------------------------------------

def stage0_integrity(override: dict[str, bytes] | None = None) -> int:
    sums_path = BUNDLE_ROOT / "SHA256SUMS.txt"
    _req(sums_path.is_file(), "FAULT:SHA256SUMS_MISSING: SHA256SUMS.txt missing")
    entries: dict[str, str] = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        parts = line.split(None, 1)
        _req(len(parts) == 2, f"FAULT:SHA256SUMS_MALFORMED: {line!r}")
        digest, rel = parts[0].strip(), parts[1].strip()
        _req(bool(re.fullmatch(r"[0-9a-f]{64}", digest)), f"FAULT:SHA256SUMS_MALFORMED_HASH: {digest!r}")
        _req(rel not in entries, f"FAULT:SHA256SUMS_DUPLICATE: {rel}")
        entries[rel] = digest

    _req(
        set(entries.keys()) == EXPECTED_PAYLOAD_FILES,
        f"FAULT:MANIFEST_COVERAGE_MISMATCH: diff={sorted(set(entries.keys()) ^ EXPECTED_PAYLOAD_FILES)}",
    )

    for rel, expected in sorted(entries.items()):
        fp = BUNDLE_ROOT / rel
        if override is not None and rel in override:
            raw = override[rel]
        else:
            _req(fp.is_file(), f"FAULT:MISSING_FILE: {rel}")
            raw = fp.read_bytes()
        actual = sha256_bytes(raw)
        _req(actual == expected, f"FAULT:SHA256_MISMATCH: {rel} got={actual} expected={expected}")

    on_disk: set[str] = set()
    for dp, _dns, fs in os.walk(BUNDLE_ROOT):
        for fn in fs:
            rel = (Path(dp) / fn).relative_to(BUNDLE_ROOT).as_posix()
            if rel != "SHA256SUMS.txt":
                on_disk.add(rel)
    _req(on_disk == EXPECTED_PAYLOAD_FILES, f"FAULT:UNLISTED_OR_MISSING_FILES: {sorted(on_disk ^ EXPECTED_PAYLOAD_FILES)}")
    return len(entries)


# ---------------------------------------------------------------------------
# Stage 1: AST Zero-Assert, Hygiene & Parity
# ---------------------------------------------------------------------------

BANNED_WORDS_RX = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.IGNORECASE)
ASSIST_RX = re.compile(r"\b(AI|LLM|GPT|ChatGPT|Claude|Gemini|language model|AI-assisted)\b", re.IGNORECASE)
LEAK_RX = re.compile(r"([A-Za-z]:\\|SonnyJustCheckin|SonnyAgent|/Users/)")
CLAY_NONGOAL = "Nothing in this deposit establishes or refutes the Clay Yang\u2013Mills Existence and Mass Gap Millennium Problem."


def check_ast_zero_asserts(py_source: str, label: str = "scripts/verify_bundle.py") -> int:
    tree = ast.parse(py_source, filename=label)
    asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    _req(len(asserts) == 0, f"FAULT:HYGIENE_OR_AST_VIOLATION: {len(asserts)} ast.Assert node(s) in {label}")
    return len(asserts)


def check_public_hygiene(texts: dict[str, str]) -> None:
    for fname, content in texts.items():
        _req("!" not in content, f"FAULT:HYGIENE_OR_AST_VIOLATION: exclamation mark found in {fname}")
        m_ban = BANNED_WORDS_RX.search(content)
        if m_ban is not None:
            raise VerificationError(f"FAULT:HYGIENE_OR_AST_VIOLATION: banned word {m_ban.group(0)!r} in {fname}")
        m_ai = ASSIST_RX.search(content)
        if m_ai is not None:
            raise VerificationError(f"FAULT:HYGIENE_OR_AST_VIOLATION: AI/model token {m_ai.group(0)!r} in {fname}")
        m_leak = LEAK_RX.search(content)
        if m_leak is not None:
            raise VerificationError(f"FAULT:HYGIENE_OR_AST_VIOLATION: path/username leak {m_leak.group(0)!r} in {fname}")
    for md_name in ("MANUSCRIPT.md", "README.md"):
        _req(CLAY_NONGOAL in texts[md_name], f"FAULT:HYGIENE_OR_AST_VIOLATION: missing Clay non-goal line in {md_name}")
    _req("Sonny" in texts["CITATION.cff"], "FAULT:HYGIENE_OR_AST_VIOLATION: Sonny missing in CITATION.cff")
    _req("CC-BY-4.0" in texts["CITATION.cff"], "FAULT:HYGIENE_OR_AST_VIOLATION: CC-BY-4.0 missing in CITATION.cff")


def parse_lean_verify_all(lean_text: str) -> dict[str, dict[str, str]]:
    pat = re.compile(
        r"def (certD\d(?:Perim|AllRect)) : DimCert :=\s*"
        r"\{\s*d := (\d+), allRect := (true|false)\s*"
        r"theta12 := QPos\.mkNorm (\d+) (\d+), theta3 := QPos\.mkNorm (\d+) (\d+), theta4 := QPos\.mkNorm (\d+) (\d+)\s*"
        r"rho := QPos\.mkNorm (\d+) (\d+), cQ := QPos\.mkNorm (\d+) (\d+), beta0 := QPos\.mkNorm (\d+) (\d+)\s*"
        r"bMin := (\d+), n0 := (\d+), bTrunc := (\d+), n0Trunc := (\d+), lEta := QPos\.mkNorm (\d+) (\d+)\s*"
        r"rNetWitness := QPos\.mkNorm (\d+) (\d+), expRLo := QPos\.mkNorm (\d+) (\d+), uBad := QPos\.mkNorm (\d+) (\d+)\s*\}",
        re.MULTILINE,
    )
    out: dict[str, dict[str, str]] = {}
    for m in pat.finditer(lean_text):
        def qstr(a: str, b: str) -> str:
            return str(Fraction(int(a), int(b)))
        out[m.group(1)] = {
            "d": int(m.group(2)),
            "form": "all_rect" if m.group(3) == "true" else "perim_sep",
            "theta_12_frac": qstr(m.group(4), m.group(5)),
            "theta_3_frac": qstr(m.group(6), m.group(7)),
            "theta_4_frac": qstr(m.group(8), m.group(9)),
            "rho_frac": qstr(m.group(10), m.group(11)),
            "c_Q_frac": qstr(m.group(12), m.group(13)),
            "beta_0_frac": qstr(m.group(14), m.group(15)),
            "B_min": int(m.group(16)),
            "N_0": int(m.group(17)),
            "B_trunc": int(m.group(18)),
            "N_0_trunc": int(m.group(19)),
            "L_eta_frac": qstr(m.group(20), m.group(21)),
            "r_net_witness_frac": qstr(m.group(22), m.group(23)),
            "exp_r_lo_frac": qstr(m.group(24), m.group(25)),
            "u_bad_frac": qstr(m.group(26), m.group(27)),
        }
    return out


def stage1_ast_hygiene_and_parity(
    override_texts: dict[str, str] | None = None,
    override_py: str | None = None,
) -> dict:
    py_src = override_py if override_py is not None else Path(__file__).read_text(encoding="utf-8")
    check_ast_zero_asserts(py_src)

    public_files = ("MANUSCRIPT.md", "README.md", "CITATION.cff", "LICENSE-CC-BY-4.0.txt")
    texts = {
        fn: (override_texts[fn] if override_texts and fn in override_texts else (BUNDLE_ROOT / fn).read_text(encoding="utf-8"))
        for fn in public_files
    }
    data_raw = (
        override_texts["data/verified_constants.json"]
        if override_texts and "data/verified_constants.json" in override_texts
        else DATA_PATH.read_text(encoding="utf-8")
    )
    _req(not LEAK_RX.search(data_raw), "FAULT:HYGIENE_OR_AST_VIOLATION: path/username leak in verified_constants.json")
    check_public_hygiene(texts)

    data = json.loads(data_raw)
    _req(data.get("bundle_id") == SLUG, f"FAULT:PARITY_MISMATCH: bundle_id={data.get('bundle_id')!r}")
    _req(data.get("spec_id") == "gcy-standard/2026", f"FAULT:PARITY_MISMATCH: spec_id={data.get('spec_id')!r}")
    _req(data.get("arb_prec_bits") == 256, f"FAULT:PARITY_MISMATCH: arb_prec_bits={data.get('arb_prec_bits')!r}")
    configs = data.get("configs", [])
    _req(len(configs) == 8, f"FAULT:PARITY_MISMATCH: expected 8 configs, got {len(configs)}")

    lean_verify = (LEAN_DIR / "VerifyAll.lean").read_text(encoding="utf-8")
    lean_certs = parse_lean_verify_all(lean_verify)
    _req(len(lean_certs) == 8, f"FAULT:PARITY_MISMATCH: expected 8 DimCert defs in VerifyAll.lean, got {len(lean_certs)}")

    for cfg in configs:
        name = f"certD{cfg['d']}{'AllRect' if cfg['form'] == 'all_rect' else 'Perim'}"
        _req(name in lean_certs, f"FAULT:PARITY_MISMATCH: missing {name} in VerifyAll.lean")
        lc = lean_certs[name]
        for k, v in lc.items():
            _req(cfg[k] == v, f"FAULT:PARITY_MISMATCH: {name}.{k} json={cfg[k]!r} != lean={v!r}")

        for txt_name in ("MANUSCRIPT.md", "README.md"):
            txt = texts[txt_name]
            for token in (
                cfg["beta_0_frac"],
                str(cfg["N_0"]),
                str(cfg["N_0_trunc"]),
                str(cfg["B_trunc"]),
                cfg["K_eff_upper"],
                cfg["C_perim_upper"],
                cfg["alpha_good_upper"],
                cfg["alpha_bad_at_N0_upper"],
                cfg["r_bad_N_lower"],
            ):
                _req(token in txt, f"FAULT:PARITY_MISMATCH: {token!r} missing from {txt_name}")

        _req(
            cfg["trunc_slope_upper"] in texts["MANUSCRIPT.md"],
            f"FAULT:PARITY_MISMATCH: {cfg['trunc_slope_upper']!r} missing from MANUSCRIPT.md",
        )

    return {"configs": configs}


# ---------------------------------------------------------------------------
# Stage 2: Exact Stdlib Fraction + Rational Taylor Enclosure
# ---------------------------------------------------------------------------

def taylor_exp_bounds(x: Fraction, deg: int) -> tuple[Fraction, Fraction]:
    _req(x >= 0, f"FAULT:TAYLOR_NEGATIVE_ARG: x={x}")
    _req(x < deg + 2, f"FAULT:TAYLOR_DEGREE_TOO_SMALL: x={x}, deg={deg}")
    s = Fraction(0)
    term = Fraction(1)
    for k in range(deg + 1):
        s += term
        term = term * x / (k + 1)
    rem = term / (Fraction(1) - x / (deg + 2))
    return s, s + rem


def ceil_frac(q: Fraction) -> int:
    _req(q.denominator > 0, "FAULT:INVALID_FRACTION_DENOM")
    return (q.numerator + q.denominator - 1) // q.denominator


def floor_frac(q: Fraction) -> int:
    _req(q.denominator > 0, "FAULT:INVALID_FRACTION_DENOM")
    return q.numerator // q.denominator


def ceil_decimal_str(q: Fraction, decimals: int) -> str:
    scale = 10 ** decimals
    n = (q.numerator * scale + q.denominator - 1) // q.denominator
    whole, frac = divmod(n, scale)
    return f"{whole}.{frac:0{decimals}d}"


def floor_decimal_str(q: Fraction, decimals: int) -> str:
    scale = 10 ** decimals
    n = (q.numerator * scale) // q.denominator
    whole, frac = divmod(n, scale)
    return f"{whole}.{frac:0{decimals}d}"


def check_lemma_b3_at(
    b_floor: int,
    rho: Fraction,
    eta_0: Fraction,
    e_hi: Fraction,
    tail_base_hi: Fraction,
    exp_2eta_hi: Fraction,
) -> Fraction:
    _req(b_floor >= 1, f"FAULT:TRUNC_B_OR_N0_INVALID: B_floor={b_floor} < 1")
    delta_tau_hi = (e_hi * eta_0 / (Fraction(1) - eta_0)) * (tail_base_hi ** b_floor)
    _req(delta_tau_hi < Fraction(1, 100), "FAULT:DELTA_TAU_TOO_LARGE")

    subA_sq = rho * (exp_2eta_hi ** 2)
    _req(subA_sq < Fraction(1), "FAULT:SUBCASE_A_BASE_GE_ONE")
    _req((subA_sq ** b_floor) <= ((Fraction(1) - delta_tau_hi) ** 2) / rho, "FAULT:SUBCASE_A_BOUND_FAILED")

    subB_base_hi = 2 * e_hi * exp_2eta_hi * eta_0
    _req(subB_base_hi < Fraction(1), "FAULT:SUBCASE_B_BASE_GE_ONE")
    subB_bound_hi = Fraction(1) + (subB_base_hi ** ((b_floor + 3) // 2)) / (
        (Fraction(1) - delta_tau_hi) * (Fraction(1) - 2 * eta_0)
    )
    _req(subB_bound_hi <= Fraction(1) / rho, "FAULT:SUBCASE_B_BOUND_FAILED")
    return delta_tau_hi


@dataclass(frozen=True)
class ExactReplayResult:
    d: int
    form: str
    m_d: int
    Delta_d: int
    c_M: int
    theta_B_min: Fraction
    theta_B_max: Fraction
    eta_0: Fraction
    K_comb: Fraction
    C_perim: Fraction
    K_eff: Fraction
    gamma_0: Fraction
    alpha_good: Fraction
    good_slope: Fraction
    trunc_slope: Fraction
    delta_tau_hi: Fraction
    pref_hi: Fraction
    N_0_trunc: int
    B_trunc: int
    B_min: int


def verify_single_exact(rec: dict, fault: str | None = None) -> ExactReplayResult:
    d = int(rec["d"])
    all_rect = rec["form"] == "all_rect"
    theta_12 = Fraction(rec["theta_12_frac"])
    theta_3 = Fraction(rec["theta_3_frac"])
    theta_4 = Fraction(rec["theta_4_frac"])
    rho = Fraction(rec["rho_frac"])
    c_Q = Fraction(rec["c_Q_frac"])
    beta_0 = Fraction(rec["beta_0_frac"])
    B_min = int(rec["B_min"])
    N_0 = int(rec["N_0"])
    N_0_trunc_rec = int(rec["N_0_trunc"])
    B_trunc_rec = int(rec["B_trunc"])
    L_eta = Fraction(rec["L_eta_frac"])
    r_net_witness = Fraction(rec["r_net_witness_frac"])
    exp_r_lo = Fraction(rec["exp_r_lo_frac"])
    u_bad = Fraction(rec["u_bad_frac"])
    c_M_override = None

    if fault == "contraction_budget":
        theta_3 = Fraction(3, 10)
    elif fault == "beta_too_large":
        beta_0 = beta_0 * 3
    elif fault == "N0_too_small_for_odd_B":
        N_0 = 100
    elif fault == "cluster_cM_too_small":
        c_M_override = 10
    elif fault == "revival_cQ_too_small":
        c_Q = Fraction(1, 100)
    elif fault == "B_trunc_or_N0_trunc_invalid":
        N_0_trunc_rec = 400
        B_trunc_rec = 15

    _req(d >= 2, f"FAULT:INVALID_DIM: d={d}")
    m_d = 2 * (d - 1)
    Delta_d = 4 * (m_d - 1)
    _req(Delta_d == 8 * d - 12, "FAULT:GEOM_INVARIANT_MISMATCH")
    c_M = 2 * Delta_d + 1
    if c_M_override is not None:
        _req(c_M_override >= 2 * Delta_d + 1, f"FAULT:CLUSTER_CM_UNDERCOUNT: {c_M_override} < {2 * Delta_d + 1}")
        c_M = c_M_override

    theta_sum = theta_12 + theta_3 + theta_4
    _req(theta_sum <= Fraction(1, 2), f"FAULT:CONTRACTION_BUDGET_EXCEEDED: sum={theta_sum} > 1/2")

    theta_B_max = theta_12 / m_d
    theta_B_min = theta_B_max * Fraction(9, 10)
    _req(B_min % 2 == 1 and B_min >= 1, f"FAULT:B_MIN_NOT_ODD: B_min={B_min}")
    _req(
        (theta_B_max - theta_B_min) * N_0 >= Fraction(2),
        f"FAULT:ODD_B_INTERVAL_TOO_NARROW: width={(theta_B_max - theta_B_min) * N_0} < 2",
    )
    _req(Fraction(B_min) <= theta_B_min * N_0, f"FAULT:N0_BELOW_B_MIN_THRESHOLD: {B_min} > {theta_B_min * N_0}")

    K_comb = Fraction(2 * (Delta_d ** Delta_d), (Delta_d - 1) ** (Delta_d - 1))
    C_perim = Fraction(Delta_d, Delta_d - 1) ** m_d
    K_eff = K_comb * (C_perim ** 4) if all_rect else K_comb

    gamma_0 = (2 * m_d * beta_0) / (theta_3 * rho)
    _req(gamma_0 <= Fraction(1), "FAULT:GAMMA_GT_ONE")
    alpha_good = K_eff * gamma_0
    _req(alpha_good <= Fraction(1, 2), "FAULT:ALPHA_GOOD_EXCEEDS_HALF")

    _, e_hi_taylor = taylor_exp_bounds(Fraction(1), 12)
    e_hi = Fraction(2718282, 1000000)
    _req(e_hi_taylor <= e_hi, "FAULT:E_HI_INVALID")

    eta_0 = (2 * beta_0) / theta_B_min
    _req(eta_0 < Fraction(1, 2), "FAULT:ETA0_TOO_LARGE")
    _, exp_L_hi = taylor_exp_bounds(L_eta, 25)
    _req(exp_L_hi <= Fraction(1) / eta_0, "FAULT:L_ETA_WITNESS_INVALID")

    _, exp_eta_hi = taylor_exp_bounds(eta_0, 6)
    tail_base_hi = e_hi * exp_eta_hi * eta_0
    _req(tail_base_hi < Fraction(1), "FAULT:TAIL_BASE_GE_ONE")
    _, exp_2eta_hi = taylor_exp_bounds(2 * eta_0, 6)
    delta_tau_hi = check_lemma_b3_at(B_min, rho, eta_0, e_hi, tail_base_hi, exp_2eta_hi)

    rev_arg = (c_Q - Delta_d * eta_0) * B_min
    _req(rev_arg > 0, "FAULT:REVIVAL_CONTRACTION_FAILED: rev_arg <= 0")
    rev_exp_lo, _ = taylor_exp_bounds(rev_arg, max(16, ceil_frac(rev_arg) + 10))
    _req(rev_exp_lo >= Fraction(1) / theta_4, "FAULT:REVIVAL_CONTRACTION_FAILED: expLower < 1/theta_4")

    r_net_exact_lo = L_eta - Fraction(1) - eta_0 - c_Q - 2 * Delta_d * eta_0
    _req(r_net_witness <= r_net_exact_lo, "FAULT:R_NET_WITNESS_TOO_HIGH")
    exp_r_lo_val, _ = taylor_exp_bounds(r_net_witness, 22)
    _req(exp_r_lo <= exp_r_lo_val, "FAULT:EXP_R_LO_INVALID")

    pref_hi = (e_hi * eta_0 / ((Fraction(1) - eta_0) * (Fraction(1) - delta_tau_hi))) / (
        (Fraction(1) - delta_tau_hi) ** Delta_d
    )
    _req(pref_hi < Fraction(1), "FAULT:PREF_HI_GE_ONE")
    _req(K_eff * u_bad <= Fraction(1, 2), "FAULT:U_BAD_NOT_HALF")
    _req(pref_hi <= (u_bad ** c_M) * (exp_r_lo ** B_min), "FAULT:BAD_DECAY_WITNESS_FAILED")

    trunc_budget = theta_12 + Fraction(1, 4)
    _req(trunc_budget <= Fraction(1, 2), "FAULT:TRUNC_BUDGET_EXCEEDED")
    gamma_trunc_inv_slope = (2 * m_d) / (Fraction(1, 4) * rho)
    _req(gamma_trunc_inv_slope * beta_0 <= Fraction(1, 2), "FAULT:TRUNC_GAMMA_GT_HALF")

    N_0_trunc = max(ceil_frac(Fraction(1) / theta_B_min), ceil_frac(Fraction(2) / (theta_B_max - theta_B_min)))
    B_trunc = floor_frac(theta_B_min * N_0_trunc)
    _req(
        (theta_B_max - theta_B_min) * N_0_trunc_rec >= Fraction(2),
        f"FAULT:TRUNC_B_OR_N0_INVALID: width={(theta_B_max - theta_B_min) * N_0_trunc_rec} < 2",
    )
    _req(
        B_trunc_rec >= 1
        and Fraction(B_trunc_rec) <= theta_B_min * N_0_trunc_rec
        and theta_B_min * N_0_trunc_rec < Fraction(B_trunc_rec + 1),
        f"FAULT:TRUNC_B_OR_N0_INVALID: B_trunc={B_trunc_rec} != floor({theta_B_min * N_0_trunc_rec})",
    )
    check_lemma_b3_at(B_trunc_rec, rho, eta_0, e_hi, tail_base_hi, exp_2eta_hi)
    good_slope = K_eff * (2 * m_d) / (theta_3 * rho)

    return ExactReplayResult(
        d=d, form=rec["form"], m_d=m_d, Delta_d=Delta_d, c_M=c_M,
        theta_B_min=theta_B_min, theta_B_max=theta_B_max, eta_0=eta_0,
        K_comb=K_comb, C_perim=C_perim, K_eff=K_eff, gamma_0=gamma_0,
        alpha_good=alpha_good, good_slope=good_slope, trunc_slope=gamma_trunc_inv_slope,
        delta_tau_hi=delta_tau_hi, pref_hi=pref_hi, N_0_trunc=N_0_trunc, B_trunc=B_trunc, B_min=B_min,
    )


def stage2_exact_stdlib(configs: list[dict]) -> list[ExactReplayResult]:
    out: list[ExactReplayResult] = []
    for rec in configs:
        res = verify_single_exact(rec)
        _req(rec["m_d"] == res.m_d and rec["Delta_d"] == res.Delta_d and rec["c_M"] == res.c_M, "FAULT:STORED_GEOM_MISMATCH")
        _req(rec["N_0_trunc"] == res.N_0_trunc, "FAULT:STORED_N0_TRUNC_MISMATCH")
        _req(rec["B_trunc"] == res.B_trunc, "FAULT:STORED_B_TRUNC_MISMATCH")
        _req(Fraction(rec["K_comb_frac"]) == res.K_comb, "FAULT:STORED_K_COMB_MISMATCH")
        _req(Fraction(rec["C_perim_frac"]) == res.C_perim, "FAULT:STORED_C_PERIM_MISMATCH")
        _req(Fraction(rec["K_eff_frac"]) == res.K_eff, "FAULT:STORED_K_EFF_MISMATCH")
        _req(Fraction(rec["gamma_0_frac"]) == res.gamma_0, "FAULT:STORED_GAMMA0_MISMATCH")
        _req(Fraction(rec["alpha_good_frac"]) == res.alpha_good, "FAULT:STORED_ALPHA_GOOD_MISMATCH")
        _req(Fraction(rec["good_slope_frac"]) == res.good_slope, "FAULT:STORED_GOOD_SLOPE_MISMATCH")
        _req(Fraction(rec["trunc_slope_frac"]) == res.trunc_slope, "FAULT:STORED_TRUNC_SLOPE_MISMATCH")
        _req(rec["K_comb_upper"] == ceil_decimal_str(res.K_comb, 12), "FAULT:OUTWARD_ROUNDING_MISMATCH")
        _req(rec["C_perim_upper"] == ceil_decimal_str(res.C_perim, 12), "FAULT:OUTWARD_ROUNDING_MISMATCH")
        _req(rec["K_eff_upper"] == ceil_decimal_str(res.K_eff, 12), "FAULT:OUTWARD_ROUNDING_MISMATCH")
        _req(rec["alpha_good_upper"] == ceil_decimal_str(res.alpha_good, 12), "FAULT:OUTWARD_ROUNDING_MISMATCH")
        _req(rec["good_slope_upper"] == ceil_decimal_str(res.good_slope, 12), "FAULT:OUTWARD_ROUNDING_MISMATCH")
        _req(rec["trunc_slope_upper"] == ceil_decimal_str(res.trunc_slope, 12), "FAULT:OUTWARD_ROUNDING_MISMATCH")
        _req(Fraction(rec["delta_tau_hi_upper"]) >= res.delta_tau_hi, "FAULT:OUTWARD_ROUNDING_MISMATCH")
        _req(Fraction(rec["pref_hi_upper"]) >= res.pref_hi, "FAULT:OUTWARD_ROUNDING_MISMATCH")
        pub_N0 = (10 ** 10) * (res.d ** 10)
        pub_beta0 = Fraction(1, (10 ** (10 * res.d)) * res.d)
        _req(rec["pub_N0"] == pub_N0, "FAULT:PUB_N0_MISMATCH")
        _req(Fraction(rec["pub_beta0_frac"]) == pub_beta0, "FAULT:PUB_BETA0_MISMATCH")
        _req(Fraction(rec["beta0_gain_factor"]) == Fraction(rec["beta_0_frac"]) / pub_beta0, "FAULT:GAIN_MISMATCH")
        _req(Fraction(rec["N0_reduction_factor_frac"]) == Fraction(pub_N0, int(rec["N_0"])), "FAULT:REDUCTION_MISMATCH")
        _req(
            Fraction(rec["N0_reduction_factor_lower"]) <= Fraction(pub_N0, int(rec["N_0"])),
            "FAULT:OUTWARD_ROUNDING_MISMATCH",
        )
        out.append(res)
    return out


# ---------------------------------------------------------------------------
# Stage 3: Outward 256-bit flint.arb Check
# ---------------------------------------------------------------------------

def stage3_arb_256(configs: list[dict], exact_results: list[ExactReplayResult]) -> None:
    import flint

    flint.ctx.prec = 256

    def arb_from_frac(q: Fraction) -> flint.arb:
        return flint.arb(q.numerator) / flint.arb(q.denominator)

    def fmpz_pow2_to_frac(m: int, e: int) -> Fraction:
        return Fraction(m * (1 << e), 1) if e >= 0 else Fraction(m, 1 << (-e))

    def arb_upper_frac(x: flint.arb) -> Fraction:
        m_num, m_exp = x.mid().man_exp()
        r_num, r_exp = x.rad().man_exp()
        return fmpz_pow2_to_frac(int(m_num), int(m_exp)) + fmpz_pow2_to_frac(int(r_num), int(r_exp))

    def arb_lower_frac(x: flint.arb) -> Fraction:
        m_num, m_exp = x.mid().man_exp()
        r_num, r_exp = x.rad().man_exp()
        return fmpz_pow2_to_frac(int(m_num), int(m_exp)) - fmpz_pow2_to_frac(int(r_num), int(r_exp))

    e_arb = flint.arb(1).exp()
    e_hi_frac = Fraction(2718282, 1000000)
    _req(bool(e_arb < arb_from_frac(e_hi_frac)), "FAULT:ARB_E_HI_MISMATCH")

    for rec, res in zip(configs, exact_results):
        eta_arb = arb_from_frac(res.eta_0)
        cQ_arb = arb_from_frac(Fraction(rec["c_Q_frac"]))
        K_arb = arb_from_frac(res.K_eff)

        r_tail_arb = -(eta_arb.log() + flint.arb(1) + eta_arb)
        tail_base_arb = (flint.arb(1) + eta_arb).exp() * eta_arb
        delta_tau_arb = (e_arb * eta_arb / (flint.arb(1) - eta_arb)) * (tail_base_arb ** res.B_min)
        _req(bool(delta_tau_arb < arb_from_frac(res.delta_tau_hi)), "FAULT:ARB_DELTA_TAU_MISMATCH")

        r_net_arb = r_tail_arb - cQ_arb - flint.arb(2 * res.Delta_d) * eta_arb
        pref_arb = (e_arb * eta_arb / ((flint.arb(1) - eta_arb) * (flint.arb(1) - delta_tau_arb))) / (
            (flint.arb(1) - delta_tau_arb) ** res.Delta_d
        )
        alpha_bad_arb = K_arb * (
            (pref_arb * (-r_net_arb * flint.arb(res.B_min)).exp()) ** (flint.arb(1) / flint.arb(res.c_M))
        )
        _req(bool(alpha_bad_arb < flint.arb(1) / flint.arb(2)), "FAULT:ARB_ALPHA_BAD_EXCEEDS_HALF")
        r_bad_N_arb = r_net_arb * arb_from_frac(res.theta_B_min) / flint.arb(res.c_M)

        _req(str(alpha_bad_arb) == rec["alpha_bad_at_N0_arb"], "FAULT:ARB_STRING_MISMATCH")
        _req(str(r_bad_N_arb) == rec["r_bad_N_arb"], "FAULT:ARB_STRING_MISMATCH")
        _req(
            arb_upper_frac(alpha_bad_arb) <= Fraction(rec["alpha_bad_at_N0_upper"]),
            "FAULT:ARB_OUTWARD_UPPER_MISMATCH",
        )
        _req(
            arb_lower_frac(r_bad_N_arb) >= Fraction(rec["r_bad_N_lower"]),
            "FAULT:ARB_OUTWARD_LOWER_MISMATCH",
        )


# ---------------------------------------------------------------------------
# Stage 4: Isolated Lean 4.34.1 Kernel Replay (B3+ & B4+)
# ---------------------------------------------------------------------------

def _verify_lean_binary(cand: Path, source_label: str) -> tuple[str, str]:
    _req(cand.is_file(), f"FAULT:INVALID_LEAN_BINARY: {source_label} Lean binary does not exist: {cand}")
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
        raise VerificationError(f"FAULT:INVALID_LEAN_BINARY: {source_label} failed to execute ({cstr}): {exc}") from exc
    out = (proc.stdout + proc.stderr).strip()
    ver = out.splitlines()[0] if out else ""
    _req(
        proc.returncode == 0 and EXPECTED_LEAN_VERSION in ver,
        f"FAULT:INVALID_LEAN_BINARY: {source_label} at {cstr} failed version check "
        f"(expected {EXPECTED_LEAN_VERSION}, rc={proc.returncode}, output={ver!r})",
    )
    return cstr, ver


def locate_lean_4341(explicit: str | None) -> tuple[str, str]:
    if explicit is not None:
        _req(bool(explicit.strip()), "FAULT:INVALID_LEAN_BINARY: explicit --lean path is empty")
        return _verify_lean_binary(Path(explicit), "Explicit --lean")

    env_bin = os.environ.get("LEAN_BIN")
    if env_bin is not None:
        _req(bool(env_bin.strip()), "FAULT:INVALID_LEAN_BINARY: LEAN_BIN is empty")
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
    raise VerificationError(f"FAULT:INVALID_LEAN_BINARY: Pinned Lean {EXPECTED_LEAN_VERSION} not found")


def stage4_lean_4341(explicit_lean: str | None) -> dict:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_dir = Path(lean_bin).resolve().parent
    lake_cand = lean_dir / ("lake.exe" if lean_bin.lower().endswith(".exe") else "lake")
    checker_cand = lean_dir / ("leanchecker.exe" if lean_bin.lower().endswith(".exe") else "leanchecker")
    _req(lake_cand.is_file(), f"FAULT:INVALID_LEAN_BINARY: lake binary not found beside {lean_bin}")
    _req(checker_cand.is_file(), f"FAULT:INVALID_LEAN_BINARY: leanchecker binary not found beside {lean_bin}")

    with tempfile.TemporaryDirectory(prefix="gcy_ym_arealaw_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for fn in (
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "AreaLawChecker.lean",
            "VerifyAll.lean",
            "CheckReplay.lean",
            "PlantedFault.lean",
        ):
            shutil.copyfile(LEAN_DIR / fn, tmp / fn)

        env = os.environ.copy()
        env["PATH"] = f"{lean_dir}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else str(lean_dir)
        pref = subprocess.run([lean_bin, "--print-prefix"], env=env, capture_output=True, text=True, check=False, timeout=30)
        if pref.returncode == 0 and pref.stdout.strip():
            env["LEAN_SYSROOT"] = pref.stdout.strip()

        build_proc = subprocess.run(
            [str(lake_cand), "build"],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        _req(
            build_proc.returncode == 0,
            f"FAULT:LEAN_BUILD_FAILED: rc={build_proc.returncode}\n{build_proc.stdout}\n{build_proc.stderr}",
        )

        olean_lib = tmp / ".lake" / "build" / "lib" / "lean"
        env["LEAN_PATH"] = str(olean_lib)

        chk_proc = subprocess.run(
            [str(checker_cand), "VerifyAll"],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        _req(
            chk_proc.returncode == 0,
            f"FAULT:LEANCHECKER_FAILED: rc={chk_proc.returncode}\n{chk_proc.stdout}\n{chk_proc.stderr}",
        )

        rep_proc = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "--emit-canonical"],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        _req(
            rep_proc.returncode == 0,
            f"FAULT:CHECKREPLAY_FAILED: rc={rep_proc.returncode}\n{rep_proc.stdout}\n{rep_proc.stderr}",
        )
        _req("Classical.choice" not in rep_proc.stdout, "FAULT:DISALLOWED_AXIOM: Classical.choice found")
        _req("sorryAx" not in rep_proc.stdout, "FAULT:DISALLOWED_AXIOM: sorryAx found")
        _req("Lean.ofReduceBool" not in rep_proc.stdout, "FAULT:DISALLOWED_AXIOM: Lean.ofReduceBool found")

        seen_targets: set[str] = set()
        seen_canon_targets: set[str] = set()
        seen_canon_helpers: set[str] = set()
        for raw_ln in rep_proc.stdout.splitlines():
            ln = raw_ln.strip()
            if ln.startswith("DECL_OK "):
                m = re.fullmatch(r"DECL_OK (\S+) axioms=\[(.*?)\] type_sha256=([0-9a-f]{64})", ln)
                _req(m is not None, f"FAULT:MALFORMED_DECL_OK: {ln}")
                dname, ax_str, thash = m.group(1), m.group(2), m.group(3)
                _req(dname in PINNED_LEAN_TARGET_TYPE_SHA256, f"FAULT:UNEXPECTED_TARGET: {dname}")
                _req(thash == PINNED_LEAN_TARGET_TYPE_SHA256[dname], f"FAULT:TYPE_PIN_MISMATCH: {dname}")
                _req(ax_str == "propext", f"FAULT:AXIOM_MISMATCH: {dname} has [{ax_str}] != [propext]")
                seen_targets.add(dname)
            elif ln.startswith("CANONICAL_TARGET "):
                _, nm, sig = ln.split(" ", 2)
                _req(nm in PINNED_LEAN_TARGET_TYPE_SHA256, f"FAULT:UNEXPECTED_CANON_TARGET: {nm}")
                _req(
                    sha256_bytes(sig.encode("utf-8")) == PINNED_LEAN_TARGET_TYPE_SHA256[nm],
                    f"FAULT:PYTHON_CANON_TARGET_MISMATCH: {nm}",
                )
                seen_canon_targets.add(nm)
            elif ln.startswith("CANONICAL_HELPER "):
                _, nm, sig = ln.split(" ", 2)
                _req(nm in PINNED_LEAN_HELPER_DEF_SHA256, f"FAULT:UNEXPECTED_CANON_HELPER: {nm}")
                _req(
                    sha256_bytes(sig.encode("utf-8")) == PINNED_LEAN_HELPER_DEF_SHA256[nm],
                    f"FAULT:PYTHON_CANON_HELPER_MISMATCH: {nm}",
                )
                seen_canon_helpers.add(nm)

        _req(seen_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256), "FAULT:MISSING_PINNED_TARGETS")
        _req(seen_canon_targets == set(PINNED_LEAN_TARGET_TYPE_SHA256), "FAULT:MISSING_CANON_TARGETS")
        _req(seen_canon_helpers == set(PINNED_LEAN_HELPER_DEF_SHA256), "FAULT:MISSING_CANON_HELPERS")
        _req(
            "KERNEL_REPLAY_OK modules=[AreaLawChecker, VerifyAll] constants=138 targets=20 helpers=58 types=PINNED allowedAxioms=[propext] trustLevel=0"
            in rep_proc.stdout,
            "FAULT:KERNEL_REPLAY_SUMMARY_MISMATCH",
        )

        plant_proc = subprocess.run(
            [str(lake_cand), "env", "lean", str(tmp / "PlantedFault.lean")],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        _req(plant_proc.returncode != 0, "FAULT:PLANTED_LEAN_UNEXPECTEDLY_PASSED")
        p_out = plant_proc.stdout + "\n" + plant_proc.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        _req(refuted == 3, f"FAULT:PLANTED_LEAN_PATTERN_MISMATCH: expected 3 refutations, got {refuted}\n{p_out}")

    return {
        "lean_version": ver_str,
        "targets": len(seen_targets),
        "helpers": len(seen_canon_helpers),
        "planted_lean": refuted,
    }


# ---------------------------------------------------------------------------
# Stage 5: Planted Negative Controls
# ---------------------------------------------------------------------------

PYTHON_PLANTED_CONTROLS = [
    (1, "contraction_budget", "FAULT:CONTRACTION_BUDGET_EXCEEDED"),
    (2, "beta_too_large", "FAULT:ALPHA_GOOD_EXCEEDS_HALF"),
    (3, "N0_too_small_for_odd_B", "FAULT:ODD_B_INTERVAL_TOO_NARROW"),
    (4, "cluster_cM_too_small", "FAULT:CLUSTER_CM_UNDERCOUNT"),
    (5, "revival_cQ_too_small", "FAULT:REVIVAL_CONTRACTION_FAILED"),
    (6, "tampered_sha256_manifest", "FAULT:SHA256_MISMATCH"),
    (7, "tampered_parity_number", "FAULT:PARITY_MISMATCH"),
    (8, "hygiene_violation_or_assert", "FAULT:HYGIENE_OR_AST_VIOLATION"),
    (9, "B_trunc_or_N0_trunc_invalid", "FAULT:TRUNC_B_OR_N0_INVALID"),
]


def run_planted_control(pid: int) -> int:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    d4_cfg = [c for c in data["configs"] if c["d"] == 4 and c["form"] == "perim_sep"][0]
    if pid == 1:
        verify_single_exact(d4_cfg, fault="contraction_budget")
    elif pid == 2:
        verify_single_exact(d4_cfg, fault="beta_too_large")
    elif pid == 3:
        verify_single_exact(d4_cfg, fault="N0_too_small_for_odd_B")
    elif pid == 4:
        verify_single_exact(d4_cfg, fault="cluster_cM_too_small")
    elif pid == 5:
        verify_single_exact(d4_cfg, fault="revival_cQ_too_small")
    elif pid == 6:
        raw = bytearray(DATA_PATH.read_bytes())
        raw[0] = ord("[")
        stage0_integrity(override={"data/verified_constants.json": bytes(raw)})
    elif pid == 7:
        man = (BUNDLE_ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8").replace("1/16000", "1/15999")
        stage1_ast_hygiene_and_parity(override_texts={"MANUSCRIPT.md": man})
    elif pid == 8:
        check_ast_zero_asserts("assert 1 == 2\n", label="planted_assert.py")
    elif pid == 9:
        verify_single_exact(d4_cfg, fault="B_trunc_or_N0_trunc_invalid")
    else:
        raise VerificationError(f"FAULT:UNKNOWN_PLANT_ID: {pid}")
    return 0


def stage5_planted_controls(skip_lean: bool) -> int:
    count = 0
    for pid, label, expected_tag in PYTHON_PLANTED_CONTROLS:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-I", str(Path(__file__).resolve()), "--plant", str(pid)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        _req(proc.returncode != 0, f"FAULT:PLANTED_CONTROL_PASSED: NC{pid} ({label}) exited 0")
        combined = proc.stdout + "\n" + proc.stderr
        _req(
            expected_tag in combined,
            f"FAULT:PLANTED_TAG_MISSING: NC{pid} ({label}) missing {expected_tag!r} in:\n{combined}",
        )
        count += 1

    if not skip_lean:
        bogus = BUNDLE_ROOT / "__nonexistent_lean_binary_probe__"
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-I", str(Path(__file__).resolve()), "--lean", str(bogus)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        _req(proc.returncode == 1, f"FAULT:B4_INVALID_LEAN_NOT_REJECTED: rc={proc.returncode}")
        combined = proc.stdout + "\n" + proc.stderr
        _req("FAULT:INVALID_LEAN_BINARY" in combined, f"FAULT:B4_TAG_MISSING:\n{combined}")
        count += 1

    return count


# ---------------------------------------------------------------------------
# Main Entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    parser = argparse.ArgumentParser(description="GCY Standard offline verifier for gcy-ym-arealaw-explicit-2505-v1.")
    parser.add_argument("--exact-stdlib", action="store_true", help="Pure Python stdlib only (skips flint.arb Stage 3).")
    parser.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 Stage 4 kernel replay.")
    parser.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (fail-closed B4/B4+).")
    parser.add_argument("--plant", type=int, default=0, help="Run isolated planted negative control id.")
    args = parser.parse_args()

    if args.plant != 0:
        try:
            run_planted_control(args.plant)
        except VerificationError as exc:
            print(str(exc), file=sys.stderr)
            return 2
        print(f"ERROR: planted control {args.plant} did not fail", file=sys.stderr)
        return 0

    t_start = time.perf_counter()
    snap_before = snapshot_tree(BUNDLE_ROOT)

    print(f"Verifying {SLUG} (exact_stdlib={int(args.exact_stdlib)}, skip_lean={int(args.skip_lean)}, optimize={int(not __debug__)})")

    t0 = time.perf_counter()
    n_sealed = stage0_integrity()
    dt0 = time.perf_counter() - t0
    print(f"[STAGE 0 PASS] ({dt0:.3f}s) SHA256SUMS 1-to-1 verified ({n_sealed}/{n_sealed} files)")

    t1 = time.perf_counter()
    s1 = stage1_ast_hygiene_and_parity()
    dt1 = time.perf_counter() - t1
    print(f"[STAGE 1 PASS] ({dt1:.3f}s) AST_ASSERTS=0 | hygiene clean | 8/8 Lean-JSON-Doc parity OK")

    t2 = time.perf_counter()
    exact_results = stage2_exact_stdlib(s1["configs"])
    dt2 = time.perf_counter() - t2
    print(f"[STAGE 2 PASS] ({dt2:.3f}s) Pure-stdlib Fraction + rational Taylor enclosure OK (8/8 configs, outward rounding OK)")

    if args.exact_stdlib:
        print("[STAGE 3 SKIPPED] --exact-stdlib active (flint.arb skipped)")
        dt3 = 0.0
    else:
        t3 = time.perf_counter()
        stage3_arb_256(s1["configs"], exact_results)
        dt3 = time.perf_counter() - t3
        print(f"[STAGE 3 PASS] ({dt3:.3f}s) Outward 256-bit flint.arb enclosure OK (8/8 configs)")

    if args.skip_lean:
        print("[STAGE 4 SKIPPED] --skip-lean active (Lean 4.34.1 kernel replay skipped)")
        dt4 = 0.0
    else:
        t4 = time.perf_counter()
        s4 = stage4_lean_4341(args.lean)
        dt4 = time.perf_counter() - t4
        print(
            f"[STAGE 4 PASS] ({dt4:.3f}s) {s4['lean_version']} | lake build + leanchecker + CheckReplay "
            f"(trustLevel=0, axioms=[propext], {s4['targets']}/20 pinned targets, {s4['helpers']}/58 helpers, "
            f"{s4['planted_lean']}/3 planted Lean rejected)"
        )

    t5 = time.perf_counter()
    n_planted = stage5_planted_controls(args.skip_lean)
    dt5 = time.perf_counter() - t5
    print(f"[STAGE 5 PASS] ({dt5:.3f}s) {n_planted}/{n_planted} isolated planted controls REJECTED with exact tags")

    snap_after = snapshot_tree(BUNDLE_ROOT)
    _req(snap_before == snap_after, "FAULT:ZERO_WRITE_VIOLATION: bundle directory mutated during verification")

    total_dt = time.perf_counter() - t_start
    print(
        f"ALL_STAGES_PASSED (exact_stdlib={int(args.exact_stdlib)} skip_lean={int(args.skip_lean)} "
        f"zero_write=1 planted={n_planted} total_sec={total_dt:.3f}s)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
