#!/usr/bin/env python3
"""
Offline zero-write, zero-assert verification suite for:
  gcy-p87-erdos36-upper-record-v1 (The GCY Standard, gcy-standard/2026, Gates G1-G11).

Modes:
  - Default (`python -B -O -I scripts/verify_bundle.py`):
      Pure Python 3 standard library Stages 0-3 + Lean 4.34.1 B3+/B4+ Stage 4.
  - `--exact-stdlib`: Enforces pure Python 3 stdlib only (forbids third-party packages).
  - `--skip-lean`: Runs archive & exact zero-float Python verification Stages 0-3 without Lean.
  - `--only-lean`: Runs Stage 0 integrity & Stage 4 Lean B3+/B4+ verification only.
  - `--lean <path>`: Explicit path to Lean 4.34.1 binary (strictly fail-closed, PATH-prepended).

Zero Python AST `assert` statements. Writes 0 bytes inside the unpacked bundle directory.
Author: Sonny (https://gocheckyourself.org)
"""

from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

BUNDLE_ROOT = Path(__file__).resolve().parent.parent
BUNDLE_ID = "gcy-p87-erdos36-upper-record-v1"
EXPECTED_TITLE = (
    "Exact Zero-Float Upper Record (C_1b <= 0.38085563542521737674) for Erd\u0151s Problem #36 "
    "via Staggered Sub-Cell Relaxation and Integer Cubic Bernstein Certification"
)

KNOWN_THIRD_PARTY = {
    "flint", "numpy", "scipy", "sympy", "mpmath", "gmpy2", "cvxpy",
    "torch", "jax", "z3", "networkx", "pandas", "matplotlib", "ortools",
    "pulp", "highspy", "scs", "clarabel", "cvxopt",
}

EXPECTED_THEOREMS = [
    "Erdos36UpperRecordCertified.theorem1_step_complement_and_reflection_symmetry",
    "Erdos36UpperRecordCertified.theorem2_even_shift_subcell_seesaw_identity",
    "Erdos36UpperRecordCertified.theorem3_staggered_block_mass_preservation",
    "Erdos36UpperRecordCertified.theorem4_step_affine_endpoint_reduction",
    "Erdos36UpperRecordCertified.theorem5_dg1_lr_to_as_admissibility",
    "Erdos36UpperRecordCertified.theorem6_dg1_cubic_exact_endpoint_continuity",
    "Erdos36UpperRecordCertified.bern3_nonneg",
    "Erdos36UpperRecordCertified.theorem7_cubic_bernstein_nonneg_soundness",
    "Erdos36UpperRecordCertified.theorem8_de_casteljau_split_identity",
    "Erdos36UpperRecordCertified.theorem8b_de_casteljau_cover_soundness",
    "Erdos36UpperRecordCertified.theorem9_concrete_upper_record_chain",
]

EXPECTED_AXIOMS = {
    t: ([] if t == "Erdos36UpperRecordCertified.theorem9_concrete_upper_record_chain" else ["propext", "Quot.sound"])
    for t in EXPECTED_THEOREMS
}

PINNED_LEAN_TARGET_TYPE: dict[str, str] = {
    "Erdos36UpperRecordCertified.theorem1_step_complement_and_reflection_symmetry": "01bd1982406e56d3b73fd4cb5f274aedccf94b2f4fb15c58b395c84aaaf6bc77",
    "Erdos36UpperRecordCertified.theorem2_even_shift_subcell_seesaw_identity": "9fd2030d861162e01f505fc9590b85c056f1db5a55644eba0ec60e542c98c245",
    "Erdos36UpperRecordCertified.theorem3_staggered_block_mass_preservation": "e7828d502054818a182ef11e2300fe463454ebb9b9bdcc093291f9b9fbc0fde1",
    "Erdos36UpperRecordCertified.theorem4_step_affine_endpoint_reduction": "1c311047a0d274432153bb10ee45ad5b50998589e3dc18150cc3e1af910accea",
    "Erdos36UpperRecordCertified.theorem5_dg1_lr_to_as_admissibility": "fc2c26910209acb5af158299df5e923e808affe4b58fa82c741a206ab79b6838",
    "Erdos36UpperRecordCertified.theorem6_dg1_cubic_exact_endpoint_continuity": "e594fcec9c213fe669cef3fe5ea18c901e95e190355af0723750ba037bbe2679",
    "Erdos36UpperRecordCertified.bern3_nonneg": "589cb7267891e573e8002b1fe38344cb662a2c11be66d3e2109384a60217b545",
    "Erdos36UpperRecordCertified.theorem7_cubic_bernstein_nonneg_soundness": "dd80bffa458e4b8efb88a5795d218ed6e6220d921d689b25fb8f39d35d0ff00b",
    "Erdos36UpperRecordCertified.theorem8_de_casteljau_split_identity": "754fb63bd558f50082799c7a1d43c36bf695c2ec336834ac864c695a7c9426f9",
    "Erdos36UpperRecordCertified.theorem8b_de_casteljau_cover_soundness": "45b8314b8fc1e7eb3dd89e7fd658aceea578d46a28ccb16c5cbfb1cbce1f8a8b",
    "Erdos36UpperRecordCertified.theorem9_concrete_upper_record_chain": "1798eab4ced4d790198fffa00bff1c754ca89aa4774eddf3cbadf3fb5bba5957",
}

PINNED_LEAN_HELPER: dict[str, str] = {
    "Erdos36UpperRecordCertified.bern3": "cd0f3ae145e9783e7641e134988620c0b2d0a88a1fd9b79a60a08c9e9df5b7dc",
    "Erdos36UpperRecordCertified.exactUb18816Den": "c2350a60edb3e597fe7ea7305163d98875acbe9e18923b0d53810ee1de7b8f6d",
    "Erdos36UpperRecordCertified.exactUb18816Num": "81fbed4f53c9cc69bbc621cc6b660df590414bffa6a145e73435d67c56641e0d",
    "Erdos36UpperRecordCertified.gcy84Dg118816Den": "8a68a2d08ea01023f47e0cc1cf952f5354fb36f0fdf5cdd7d3229d2009e01a1c",
    "Erdos36UpperRecordCertified.gcy84Dg118816Num": "577d4882adff5de46754b4777d19f77a966325a53c1221d3da06192ac55e681f",
    "Erdos36UpperRecordCertified.gcy84Step18816Den": "7ce67cdf8d69779e31f11a50661378bebda3ee2cefcb1d7765fe7babbea2167a",
    "Erdos36UpperRecordCertified.gcy84Step18816Num": "ad0ce9e9dbdbfca6153be3d19d70a3b93cadd5dce53937a8b56d649edb6d85d9",
    "Erdos36UpperRecordCertified.gcy84Step37632Den": "f077c04e9eca96c3a47f22802b316b61ca5b0b3fd8b996ece12201fba2b721d0",
    "Erdos36UpperRecordCertified.gcy84Step37632Num": "68548e57f1584bfb04ea4476a0c2b1004d8fc71ab8450f7d765117d62f4a70ec",
    "Erdos36UpperRecordCertified.gcy84Step75264Den": "7952c55c7a389f2258ea9f6764c9f4b5584260063d29dedd425a18cafc8362ba",
    "Erdos36UpperRecordCertified.gcy84Step75264Num": "88ea64edbbde4d1e9f7d2d5867a1532204f61b61666fad618e4c83de9b7298ac",
    "Erdos36UpperRecordCertified.immDeepEven16": "77357278822e1dbf9d3011725969aaada3c08636f7827388787709cd8a087ec3",
    "Erdos36UpperRecordCertified.immUb37632Den": "b107108bdf5b1da79dd183a384ea344795cef677b3d2c3ad13702afcc9c089da",
    "Erdos36UpperRecordCertified.immUb37632Num": "3f14425d37814e3c5c059b81ff865b54fe637f620fbb729d116c3aa1447e5725",
    "Erdos36UpperRecordCertified.pr419N18816Ub20": "1404b080835f8a705cbb44857dfc30463837ad3f458292515196fa83364d7af3",
    "Erdos36UpperRecordCertified.pr429N37632Lb20": "616da3179ddf412f8e66f62945efe5467f97dfc6498ed3c5148855594f77a38d",
    "Erdos36UpperRecordCertified.pr467N75264Ub16": "91c9c258ab64344c07e2a4b186b820e8a953a9390658407894a2515afe0c5ecb",
    "Erdos36UpperRecordCertified.sandwichLb20": "b071dd60f1ddfc280406b418b17b97635a31b09dab99250efeb5e14d0d3ee668",
    "Erdos36UpperRecordCertified.strikeDg118816Den": "453e00bae8509530b291cc83efe5d7981fab5c53611d1db1b28e9c7c209aa13b",
    "Erdos36UpperRecordCertified.strikeDg118816Num": "4e2b11ff6976f3c78d2600f65f37638611791a140632d5ad499700a76768fbc1",
    "Erdos36UpperRecordCertified.strikeStep37632Den": "793fc317a2f32c90ea6877623b8a210c69b3b88e38171f7c23a074a9fc05e27f",
    "Erdos36UpperRecordCertified.strikeStep37632Num": "4dcccac09ff81ef2c6e916c4c8da93091424ca2a427f06ce289206b9c9e0a9f6",
    "Erdos36UpperRecordCertified.strikeStep75264Den": "ce0f37363f5502aed7354406703e51384fc8ef623d4c83839ef7b4dc0a73fa18",
    "Erdos36UpperRecordCertified.strikeStep75264Num": "23df0b032583ac6e299789dcb81968b1205bad5c7cf3ac27729e387b15f971d9",
    "Erdos36UpperRecordCertified.sumRange": "573e9621f34b4051aa2023f9dec14211a010e4a551318c85f4e157064a0137d0",
    "Erdos36UpperRecordCertified.sumRange._f": "1a159d586e2076e550b4e5de03a1dc826e5e4902a04ddf77b0a79e5141e1f445",
    "Erdos36UpperRecordCertified.sumRange.match_1": "da1f8df1afd3fbe845d8d701ace2910fec9df995d73bf61f863055acf0d00152",
}

BIBLIOGRAPHY_ANCHORS = {
    1: ("Erd", "1955"),
    2: ("Motzkin", "1956"),
    3: ("1958", "1958"),
    4: ("Moser", "1959"),
    5: ("Swinnerton-Dyer", "1959"),
    6: ("Haugland", "1996"),
    7: ("Haugland", "2016"),
    8: ("White", "2022"),
    9: ("Georgiev", "2025"),
    10: ("Yuksekgonul", "2026"),
    11: ("Ye", "2026"),
    12: ("Together", "2026"),
    13: ("Atris", "2026"),
    14: ("Kirschenman", "2026"),
    15: ("Samar", "2026"),
    16: ("Tao", "2026"),
    17: ("24592093", "2026"),
    18: ("24658044", "2026"),
    19: ("Bernstein", "1912"),
    20: ("Casteljau", "1959"),
    21: ("Moura", "2026"),
}

# Exact baseline rationals
L_CERT_SANDWICH_FR = Fraction("0.38063177492070689062")
IMM_DEEP_EVEN_FR = Fraction(3806434808813632, 10 ** 16)
PR467_N75264_FR = Fraction(3808556354299993, 10 ** 16)
PR429_N37632_FR = Fraction(38085563543000926425, 10 ** 20)
PR419_N18816_FR = Fraction(38085563543005381796, 10 ** 20)

GCY84_STEP75_FR = Fraction(
    238872654541700319568272254296687458487450949911,
    627200000000000000000000000000000000000000000000,
)
GCY84_DG1_18_FR = Fraction(
    143323592725020197845358744477676411170808257,
    376320000000000000000000000000000000000000000,
)
GCY84_STEP37_FR = Fraction(
    238872654541700320565387630323054642469900835633,
    627200000000000000000000000000000000000000000000,
)
GCY84_STEP18_FR = Fraction(
    358308981812550499863170931022763825996397756509,
    940800000000000000000000000000000000000000000000,
)
IMM_UB37_FR = Fraction(
    143323592725020210623456116486537663483,
    376320000000000000000000000000000000000,
)
EXACT_UB18_FR = Fraction(
    119436327270850231798021568928727433157539447473,
    313600000000000000000000000000000000000000000000,
)


class VerificationError(RuntimeError):
    """Explicit fail-closed runtime failure (immune to python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest().lower()


def require_strict_int(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise VerificationError(f"{name} is not a strict int: {type(val).__name__}")
    return int(val)


def parse_int_strict(val: object, name: str) -> int:
    if isinstance(val, bool) or val is None:
        raise VerificationError(f"{name} invalid integer: {val!r}")
    if isinstance(val, int):
        return int(val)
    if isinstance(val, str) and re.fullmatch(r"-?[0-9]+", val.strip()):
        return int(val.strip())
    raise VerificationError(f"{name} is not an integer or integer string: {val!r}")


def frac_floor_str(fr: Fraction, decimals: int = 30) -> str:
    scale = 10 ** decimals
    k = (fr.numerator * scale) // fr.denominator
    require(Fraction(k, scale) <= fr, "Internal floor invariant failure")
    sign = "-" if k < 0 else ""
    ip, fp = divmod(abs(k), scale)
    return f"{sign}{ip}.{fp:0{decimals}d}"


def frac_ceil_str(fr: Fraction, decimals: int = 30) -> str:
    scale = 10 ** decimals
    k = -((-fr.numerator * scale) // fr.denominator)
    require(Fraction(k, scale) >= fr, "Internal ceil invariant failure")
    sign = "-" if k < 0 else ""
    ip, fp = divmod(abs(k), scale)
    return f"{sign}{ip}.{fp:0{decimals}d}"


def snapshot_tree(root: Path) -> dict[str, tuple[int, int]]:
    snap: dict[str, tuple[int, int]] = {}
    for p in sorted(root.rglob("*")):
        if "__pycache__" in p.parts:
            continue
        try:
            st = p.stat()
            snap[p.relative_to(root).as_posix()] = (st.st_size, st.st_mtime_ns)
        except OSError as exc:
            raise VerificationError(f"Unable to stat {p}: {exc}") from exc
    return snap


# ==============================================================================
# Stage 0: Archive Digest Integrity & Zero-Write Audit
# ==============================================================================

def stage0_integrity_and_zero_write(bundle_root: Path | None = None) -> dict[str, Any]:
    t0 = time.perf_counter()
    root = bundle_root or BUNDLE_ROOT
    sums_p = root / "SHA256SUMS.txt"
    man_p = root / "MANIFEST.json"
    require(sums_p.is_file() and man_p.is_file(), "Missing SHA256SUMS.txt or MANIFEST.json")

    raw_sums = sums_p.read_bytes()
    require(not raw_sums.startswith(b"\xef\xbb\xbf") and b"\r" not in raw_sums, "SHA256SUMS.txt not LF-only UTF-8")
    listed: dict[str, str] = {}
    for line in raw_sums.decode("utf-8").splitlines():
        s = line.strip()
        if not s:
            continue
        m = re.match(r"^([0-9a-f]{64})\s+\*?(.+)$", s)
        require(m is not None, f"Malformed SHA256SUMS.txt line: {s}")
        rel = m.group(2).strip().replace("\\", "/")
        require(rel not in listed and rel != "SHA256SUMS.txt", f"Invalid or duplicate SHA256SUMS entry: {rel}")
        listed[rel] = m.group(1)

    actual_files = {
        p.relative_to(root).as_posix(): p
        for p in sorted(root.rglob("*"))
        if p.is_file() and "__pycache__" not in p.parts
    }
    expected_sealed = {k for k in actual_files if k != "SHA256SUMS.txt"}
    require(set(listed.keys()) == expected_sealed, f"SHA256SUMS coverage mismatch: diff={sorted(set(listed) ^ expected_sealed)}")
    for rel, digest in sorted(listed.items()):
        got = sha256_bytes(actual_files[rel].read_bytes())
        require(got == digest, f"SHA256SUMS mismatch on {rel}: {got} != {digest}")

    man = json.loads(man_p.read_text(encoding="utf-8"))
    require(man.get("schema") == "gcy-standard-manifest/1", "Unexpected MANIFEST.json schema")
    require(man.get("standard") == "gcy-standard/2026", "Unexpected MANIFEST.json standard")
    require(man.get("bundle_id") == BUNDLE_ID, "Unexpected MANIFEST.json bundle_id")
    require(man.get("title") == EXPECTED_TITLE, "MANIFEST.json title mismatch")
    man_files = {ent["path"]: ent for ent in man.get("files", [])}
    expected_payload = {k for k in actual_files if k not in ("MANIFEST.json", "SHA256SUMS.txt")}
    require(set(man_files.keys()) == expected_payload, "MANIFEST.json file set mismatch")
    require(man.get("file_count_excluding_manifest_and_checksums") == len(expected_payload), "MANIFEST payload count mismatch")
    require(man.get("total_archive_member_count") == len(actual_files), "MANIFEST total count mismatch")
    for rel, ent in man_files.items():
        raw = actual_files[rel].read_bytes()
        require(ent["bytes"] == len(raw) and ent["sha256"] == sha256_bytes(raw), f"MANIFEST mismatch on {rel}")

    el = time.perf_counter() - t0
    return {"pass": True, "sealed_files": len(listed), "manifest_files": len(man_files), "elapsed_sec": round(el, 3)}


# ==============================================================================
# Stage 1: AST Zero-Check, Hygiene, Lineage & Prose Parity
# ==============================================================================

def _cert_fraction_from_witness(cert: dict[str, Any], is_dg1: bool) -> Fraction:
    n_val = require_strict_int(cert.get("N"), "N")
    d_val = parse_int_strict(cert.get("denominator"), "denominator")
    if is_dg1:
        u_int = parse_int_strict(cert.get("certified_U_int"), "certified_U_int")
        fr = Fraction(u_int, 6 * n_val * d_val * d_val)
    else:
        max_c = parse_int_strict(cert.get("max_corr_int"), "max_corr_int")
        fr = Fraction(2 * max_c, n_val * d_val * d_val)
    ub_obj = cert.get("exact_upper_bound") or {}
    c_num = parse_int_strict(ub_obj.get("numerator"), "exact_upper_bound.numerator")
    c_den = parse_int_strict(ub_obj.get("denominator"), "exact_upper_bound.denominator")
    require(c_den > 0 and fr == Fraction(c_num, c_den), "Headline fraction vs exact_upper_bound mismatch")
    return fr


def verify_markdown_parity(bundle_root: Path) -> int:
    """Verify title/DOI/bib parity plus live cert-derived headline strings across all bundle docs."""
    rd = (bundle_root / "README.md").read_text(encoding="utf-8")
    ms = (bundle_root / "MANUSCRIPT.md").read_text(encoding="utf-8")
    ee = (bundle_root / "EXPLAINER_EVERYONE.md").read_text(encoding="utf-8")
    ek = (bundle_root / "EXPLAINER_KIDS.md").read_text(encoding="utf-8")
    pr = (bundle_root / "PROVENANCE.md").read_text(encoding="utf-8")
    cff = (bundle_root / "CITATION.cff").read_text(encoding="utf-8")

    require(f"# {EXPECTED_TITLE}" in rd and f"# {EXPECTED_TITLE}" in ms, "H1 title mismatch in README/MANUSCRIPT")
    require(f'title: "{EXPECTED_TITLE}"' in cff, "Title mismatch in CITATION.cff")
    require('"additive combinatorics"' in cff, "CITATION.cff missing 'additive combinatorics' keyword")
    require("root cryptographic integrity anchor" in rd.lower() and "root cryptographic integrity anchor" in ms.lower(),
            "Missing root cryptographic integrity anchor notice")
    for tag in ("PROVED", "PAPER PROOF", "COMPUTED", "CITED", "OPEN"):
        require(tag in ms and tag in rd, f"Missing claim taxonomy tag {tag}")
    for thm in EXPECTED_THEOREMS:
        short_nm = thm.split(".", 1)[1]
        require(short_nm in ms, f"Lean theorem {short_nm} missing from MANUSCRIPT.md Formal-to-Informal Bridge")

    for doi_tok in ("24658044", "24658043", "24592093", "24565494"):
        require(doi_tok in ms and doi_tok in rd and doi_tok in pr, f"Missing Version/Concept DOI {doi_tok}")

    ms_refs: dict[int, str] = {}
    for line in ms.splitlines():
        m = re.match(r"^\[(\d+)\]\s+(.+)$", line.strip())
        if m:
            ms_refs[int(m.group(1))] = m.group(2)
    require(set(ms_refs.keys()) == set(BIBLIOGRAPHY_ANCHORS.keys()), f"Bibliography numbering mismatch: {sorted(ms_refs)}")
    for idx_r, (tok, yr) in BIBLIOGRAPHY_ANCHORS.items():
        line_txt = ms_refs[idx_r]
        require(tok in line_txt and yr in line_txt, f"Reference [{idx_r}] missing ({tok}, {yr})")
    require("[21]" in pr and "[1]" in pr, "PROVENANCE.md bibliography attribution incomplete")

    pred = json.loads((bundle_root / "data/study_predictions_archive.json").read_text(encoding="utf-8"))
    require(pred.get("external_timestamp_authority") is False, "study_predictions_archive must set external_timestamp_authority=false")
    pred_txt = json.dumps(pred).lower()
    require("original_local_sha256_crlf" not in pred_txt, "Forbidden archival key")

    data_dir = bundle_root / "data"
    c_s75 = json.loads((data_dir / "cert_upper_step_75264_D1e22.json").read_text(encoding="utf-8"))
    c_s37 = json.loads((data_dir / "cert_upper_step_37632_D1e22.json").read_text(encoding="utf-8"))
    c_d18 = json.loads((data_dir / "cert_upper_dg1_18816_D1e20.json").read_text(encoding="utf-8"))

    s75_fr = _cert_fraction_from_witness(c_s75, False)
    s37_fr = _cert_fraction_from_witness(c_s37, False)
    d18_fr = _cert_fraction_from_witness(c_d18, True)

    s75_c30, s75_f30, s75_c20, s75_c16 = frac_ceil_str(s75_fr, 30), frac_floor_str(s75_fr, 30), frac_ceil_str(s75_fr, 20), frac_ceil_str(s75_fr, 16)
    s37_c30, s37_f30, s37_c16 = frac_ceil_str(s37_fr, 30), frac_floor_str(s37_fr, 30), frac_ceil_str(s37_fr, 16)
    d18_c30, d18_f30, d18_c16 = frac_ceil_str(d18_fr, 30), frac_floor_str(d18_fr, 30), frac_ceil_str(d18_fr, 16)
    s75_num, s75_den = str(s75_fr.numerator), str(s75_fr.denominator)
    s37_num, s37_den = str(s37_fr.numerator), str(s37_fr.denominator)
    d18_num, d18_den = str(d18_fr.numerator), str(d18_fr.denominator)
    l_cert_str = "0.38063177492070689062"
    width_c20 = frac_ceil_str(s75_fr - L_CERT_SANDWICH_FR, 20)
    pr467_str = "0.3808556354299993"

    required_by_doc: dict[str, tuple[str, tuple[str, ...]]] = {
        "README.md": (rd, (s75_num, s75_den, s75_c30, s75_c20, s37_c30, d18_c30, l_cert_str, width_c20, pr467_str)),
        "MANUSCRIPT.md": (ms, (f"{s75_num} / {s75_den}", f"{s37_num} / {s37_den}", f"{d18_num} / {d18_den}", s75_c30, s75_c20, s75_c16, s37_c30, d18_c30, l_cert_str, width_c20, pr467_str)),
        "EXPLAINER_EVERYONE.md": (ee, (s75_c30, s37_c30, d18_c30, l_cert_str, width_c20, pr467_str)),
        "EXPLAINER_KIDS.md": (ek, (s75_c16, s37_c16, d18_c16, pr467_str)),
        "PROVENANCE.md": (pr, (s75_num, s75_den, s75_c30, s37_num, s37_den, s37_c30, d18_num, d18_den, d18_c30, l_cert_str, pr467_str)),
    }
    for doc_name, (doc_txt, reqs) in required_by_doc.items():
        for needle in reqs:
            require(needle in doc_txt, f"Headline bound/rational parity missing {needle!r} in {doc_name}")

    allowed_ub_decimals = {
        s75_c30, s75_f30, s75_c20, s75_c16,
        s37_c30, s37_f30, s37_c16,
        d18_c30, d18_f30, d18_c16,
        pr467_str,
        "0.380855635430006887066760609530",
        "0.38085563543000688707",
        "0.3808556354300069",
        "0.380855635430006888656549",
        "0.380855635430006903288049",
        "0.38085563543000690329",
        "0.38085563543000926425",
        "0.38085563543005381796",
    }
    allowed_big_ints = {
        s75_num, s75_den, str(c_s75.get("max_corr_int", "")), str(c_s75.get("exact_mass_int", "")),
        s37_num, s37_den, str(c_s37.get("max_corr_int", "")), str(c_s37.get("exact_mass_int", "")),
        d18_num, d18_den, str(c_d18.get("certified_U_int", "")), str(c_d18.get("cubic_common_den", "")),
        str(c_d18.get("exact_lr_sum_int", "")),
        "429970778173704105648362568784029445200823534",
        "178931066213152918311837525",
    }
    for doc_name, (doc_txt, _reqs) in required_by_doc.items():
        for tok in re.findall(r"0\.3808556354[0-9]+", doc_txt):
            require(tok in allowed_ub_decimals, f"Unverified/tampered headline bound {tok!r} in {doc_name}")
        for tok in re.findall(r"0\.38063177[0-9]+", doc_txt):
            require(tok == l_cert_str, f"Tampered lower bound {tok!r} in {doc_name}")
        for tok in re.findall(r"0\.00022386[0-9]+", doc_txt):
            require(tok == width_c20, f"Tampered sandwich width {tok!r} in {doc_name}")
        for tok in re.findall(r"(?<![.\d])[0-9]{25,}(?![.\d])", doc_txt):
            require(tok in allowed_big_ints, f"Unverified/tampered exact integer {tok!r} in {doc_name}")

    return len(ms_refs)


def stage1_ast_hygiene_and_parity(exact_stdlib: bool) -> dict[str, Any]:
    t0 = time.perf_counter()
    v_path = Path(__file__).resolve()
    v_src = v_path.read_text(encoding="utf-8")
    tree = ast.parse(v_src, filename="scripts/verify_bundle.py")
    assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(len(assert_lines) == 0, f"Forbidden AST assert nodes found at lines: {assert_lines}")

    top_third_party: list[str] = []
    if isinstance(tree, ast.Module):
        for stmt in tree.body:
            if isinstance(stmt, ast.Import):
                for al in stmt.names:
                    root = al.name.split(".")[0]
                    if root in KNOWN_THIRD_PARTY:
                        top_third_party.append(root)
            elif isinstance(stmt, ast.ImportFrom) and stmt.level == 0:
                root = (stmt.module or "").split(".")[0]
                if root in KNOWN_THIRD_PARTY:
                    top_third_party.append(root)
    require(len(top_third_party) == 0, f"Third-party top-level import forbidden: {top_third_party}")

    if exact_stdlib:
        loaded_third = sorted(m for m in sys.modules if m.split(".")[0] in KNOWN_THIRD_PARTY)
        require(len(loaded_third) == 0, f"--exact-stdlib loaded third-party modules: {loaded_third}")

    text_exts = {".md", ".txt", ".py", ".lean", ".json", ".cff", ".toml"}
    forbidden_token_prefixes = {
        "10f6eb1e43c6",
        "1816c5aea07b",
        "2f442bbb7173",
        "4e773c5857d5",
        "5d72436256ad",
        "60965168ce76",
        "76c6fa1f38a8",
        "7813670ff886",
        "7d3194f79e64",
        "ac0a3dfd6ddd",
        "c70eca6b0f88",
        "c857d09db23e",
        "dab7c44d9ff5",
        "fc52fabe94c0",
    }
    bad_hype = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.I)
    local_path_rx = re.compile(
        r"(?<![A-Za-z0-9_])[CDEFSTcdefst]:(?:\\(?![nrt\"'\\])|/(?!/))|"
        r"(?:^|[\s'\"(`])(?:/Users/|/home/|\\Users\\|Workbench\\|research" + r"-outputs\\|release-bundles\\)"
    )

    checked_text = 0
    for p in sorted(BUNDLE_ROOT.rglob("*")):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        rel = p.relative_to(BUNDLE_ROOT).as_posix()
        if p.suffix.lower() in text_exts or p.name == "lean-toolchain":
            raw = p.read_bytes()
            require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {rel}")
            require(b"\r" not in raw, f"CR/CRLF found in {rel}")
            txt = raw.decode("utf-8")
            checked_text += 1
            for tok in re.findall(r"[A-Za-z0-9_-]{3,}", txt):
                h_tok = hashlib.sha256(tok.lower().encode("utf-8")).hexdigest()[:12]
                require(h_tok not in forbidden_token_prefixes, f"Forbidden token hash {h_tok} in {rel}")
            require(local_path_rx.search(txt) is None, f"Drive or workspace path leak in {rel}")
            if rel.endswith(".md"):
                in_fence = False
                for idx_l, line in enumerate(txt.splitlines(), 1):
                    if line.strip().startswith("```"):
                        in_fence = not in_fence
                        continue
                    if in_fence or re.match(r"^\s*(?:-\s*)?\[\d+\]\s+", line):
                        continue
                    for rm in bad_hype.finditer(line):
                        w = rm.group(1).lower()
                        tail = line[rm.end():rm.end() + 18].lower()
                        if w == "first" and tail.startswith(("-order", " order", "-principles", " principles")):
                            continue
                        if w == "universal" and tail.startswith((" quantifier", " covering", " property", " enveloping")):
                            continue
                        raise VerificationError(f"Restricted word {rm.group(1)!r} at {rel}:{idx_l}")

    bib_count = verify_markdown_parity(BUNDLE_ROOT)
    el = time.perf_counter() - t0
    return {"pass": True, "ast_asserts": 0, "text_files_scanned": checked_text, "bib_count": bib_count, "elapsed_sec": round(el, 3)}


# ==============================================================================
# Zero-Float Multi-Prime NTT + CRT + Integer Cubic Bernstein Primitives
# ==============================================================================

def is_prime_det_64(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                comp = False
                break
        if comp:
            return False
    return True


def find_prim_pow2_root(p: int, L: int) -> int:
    require((p - 1) % L == 0, f"L={L} does not divide p-1 for p={p}")
    exp = (p - 1) // L
    half_L = L // 2
    for base in range(2, 1000):
        g = pow(base, exp, p)
        if pow(g, half_L, p) == p - 1:
            require(pow(g, L, p) == 1, "Internal root invariant failure")
            return g
    raise VerificationError(f"Failed to find primitive {L}-th root mod {p}")


def ntt_inplace_pow2(a: list[int], mod: int, root_L: int, invert: bool) -> None:
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    w_base = pow(root_L, mod - 2, mod) if invert else root_L
    length = 2
    while length <= n:
        wlen = pow(w_base, n // length, mod)
        half = length >> 1
        ws = [1] * half
        cur_w = 1
        for k in range(1, half):
            cur_w = (cur_w * wlen) % mod
            ws[k] = cur_w
        for i in range(0, n, length):
            for k in range(half):
                u = a[i + k]
                v = (a[i + k + half] * ws[k]) % mod
                t1 = u + v
                a[i + k] = t1 - mod if t1 >= mod else t1
                t2 = u - v
                a[i + k + half] = t2 + mod if t2 < 0 else t2
        length <<= 1
    if invert:
        inv_n = pow(n, mod - 2, mod)
        for i in range(n):
            a[i] = (a[i] * inv_n) % mod


def validate_ntt_primes(primes_raw: object, L: int, min_prod: int) -> tuple[list[int], list[int], int]:
    require(isinstance(primes_raw, list) and len(primes_raw) >= 3, "Missing or short ntt_primes_used list")
    primes: list[int] = []
    roots: list[int] = []
    p_tot = 1
    for idx, pr in enumerate(primes_raw):
        p = require_strict_int(pr, f"ntt_primes_used[{idx}]")
        require(p > 2 and is_prime_det_64(p), f"NTT modulus {p} failed deterministic primality check")
        require((p - 1) % L == 0, f"NTT prime {p} does not support transform size L={L}")
        require(p not in primes, f"Duplicate NTT prime {p}")
        primes.append(p)
        roots.append(find_prim_pow2_root(p, L))
        p_tot *= p
    require(p_tot > min_prod, f"CRT product {p_tot} <= required bound {min_prod}")
    return primes, roots, p_tot


def exact_xcorr_ntt_crt(
    x: list[int],
    y: list[int],
    primes: list[int],
    roots: list[int],
    p_tot: int,
    L: int,
    signed: bool = True,
) -> list[int]:
    """Returns C[k + N] = sum_{j=0}^{N-1} x[j] * y[j + k] for k = -N..+N (length 2N+1)."""
    n_len = len(x)
    x_rev = x[::-1]
    residues: list[list[int]] = []
    pad = [0] * (L - n_len)
    for p, root_L in zip(primes, roots):
        fa = [v % p for v in x_rev] + pad
        fb = [v % p for v in y] + pad
        ntt_inplace_pow2(fa, p, root_L, invert=False)
        ntt_inplace_pow2(fb, p, root_L, invert=False)
        for i in range(L):
            fa[i] = (fa[i] * fb[i]) % p
        ntt_inplace_pow2(fa, p, root_L, invert=True)
        residues.append(fa[: 2 * n_len - 1])

    m_prods = [p_tot // p for p in primes]
    coeffs = [m_prods[i] * pow(m_prods[i] % primes[i], primes[i] - 2, primes[i]) for i in range(len(primes))]
    half_p = p_tot // 2
    n_p = len(primes)

    out = [0] * (2 * n_len + 1)
    for m in range(2 * n_len - 1):
        acc = 0
        for pi in range(n_p):
            acc += residues[pi][m] * coeffs[pi]
        acc %= p_tot
        if signed and acc > half_p:
            acc -= p_tot
        out[m + 1] = acc
    return out


def bernstein_certify_cubic_nonneg(d0: int, d1: int, d2: int, d3: int, max_depth: int = 36) -> tuple[bool, int, int]:
    """Exact ZERO-FLOAT integer cubic Bernstein + de Casteljau bisection for Q(tau) >= 0 on [0, 1]."""
    b0 = 3 * d0
    b1 = 3 * d0 + d1
    b2 = 3 * d0 + 2 * d1 + d2
    b3 = 3 * (d0 + d1 + d2 + d3)
    if b0 < 0 or b3 < 0:
        return False, 1, 0
    if b1 >= 0 and b2 >= 0:
        return True, 1, 0

    stack = [(b0, b1, b2, b3, 0)]
    nodes = 0
    worst_depth = 0
    while stack:
        c0, c1, c2, c3, dep = stack.pop()
        nodes += 1
        if dep > worst_depth:
            worst_depth = dep
        if c0 < 0 or c3 < 0:
            return False, nodes, worst_depth
        if c1 >= 0 and c2 >= 0:
            continue
        if dep >= max_depth:
            return False, nodes, worst_depth
        mid = c0 + 3 * c1 + 3 * c2 + c3
        if mid < 0:
            return False, nodes, worst_depth
        stack.append((mid, 2 * (c1 + 2 * c2 + c3), 4 * (c2 + c3), 8 * c3, dep + 1))
        stack.append((8 * c0, 4 * (c0 + c1), 2 * (c0 + 2 * c1 + c2), mid, dep + 1))
    return True, nodes, worst_depth


def verify_step_upper_cert(
    cert: dict[str, Any],
    expected_n: int | None = None,
    require_beat_pr467: bool = True,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    require(isinstance(cert, dict), "Step upper cert must be a JSON object")
    require(cert.get("schema") == "e36_step_exact_ntt_v1", f"Bad step schema: {cert.get('schema')!r}")

    n_val = require_strict_int(cert.get("N"), "N")
    require(n_val >= 2 and n_val % 2 == 0, f"Invalid even N={n_val}")
    if expected_n is not None:
        require(n_val == expected_n, f"Expected N={expected_n}, got {n_val}")

    d_val = parse_int_strict(cert.get("denominator"), "denominator")
    require(d_val > 0, f"Invalid D={d_val}")

    vals_raw = cert.get("values")
    require(isinstance(vals_raw, list) and len(vals_raw) == n_val, f"values length mismatch (expected {n_val})")
    vals = [parse_int_strict(v, f"values[{i}]") for i, v in enumerate(vals_raw)]
    for i, vi in enumerate(vals):
        require(0 <= vi <= d_val, f"values[{i}] = {vi} outside [0, {d_val}]")
    target_mass = (n_val * d_val) // 2
    actual_mass = sum(vals)
    require(actual_mass == target_mass, f"Step mass {actual_mass} != N*D/2 ({target_mass})")
    claimed_mass = parse_int_strict(cert.get("exact_mass_int"), "exact_mass_int")
    require(claimed_mass == target_mass, "exact_mass_int mismatch")

    l_fft = 1
    while l_fft < 2 * n_val + 2:
        l_fft <<= 1
    primes, roots, p_tot = validate_ntt_primes(cert.get("ntt_primes_used"), l_fft, 2 * n_val * d_val * d_val + 10)

    b_vals = [d_val - v for v in vals]
    corr = exact_xcorr_ntt_crt(vals, b_vals, primes, roots, p_tot, l_fft, signed=False)
    max_c = max(corr)
    argmax_idx = corr.index(max_c)
    argmax_k = argmax_idx - n_val

    top15 = sorted(range(1, 2 * n_val), key=lambda idx: -corr[idx])[:15]
    for idx in top15:
        k = idx - n_val
        j0 = 0 if k >= 0 else -k
        j1 = n_val - k if k >= 0 else n_val
        direct = sum(vals[j] * b_vals[j + k] for j in range(j0, j1))
        require(direct == corr[idx], f"Direct vs NTT mismatch at k={k}: {direct} != {corr[idx]}")

    claimed_max = parse_int_strict(cert.get("max_corr_int"), "max_corr_int")
    claimed_k = require_strict_int(cert.get("argmax_k"), "argmax_k")
    require(max_c == claimed_max, f"max_corr_int mismatch: {max_c} != {claimed_max}")
    require(argmax_k == claimed_k, f"argmax_k mismatch: {argmax_k} != {claimed_k}")

    ub_fr = Fraction(2 * max_c, n_val * d_val * d_val)
    ub_obj = cert.get("exact_upper_bound")
    require(isinstance(ub_obj, dict), "Missing exact_upper_bound dict")
    c_num = parse_int_strict(ub_obj.get("numerator"), "exact_upper_bound.numerator")
    c_den = parse_int_strict(ub_obj.get("denominator"), "exact_upper_bound.denominator")
    require(c_den > 0 and ub_fr == Fraction(c_num, c_den), "exact_upper_bound fraction mismatch")

    ceil30 = frac_ceil_str(ub_fr, 30)
    floor30 = frac_floor_str(ub_fr, 30)
    require(ub_obj.get("decimal_30d_ceil") == ceil30, f"decimal_30d_ceil mismatch: {ub_obj.get('decimal_30d_ceil')} != {ceil30}")
    require(ub_obj.get("decimal_30d_floor") == floor30, f"decimal_30d_floor mismatch: {ub_obj.get('decimal_30d_floor')} != {floor30}")

    if require_beat_pr467:
        require(ub_fr < PR467_N75264_FR, f"Step cert {ceil30} does NOT strictly beat PR #467 ({PR467_N75264_FR})")
        require(ub_fr < GCY84_STEP75_FR, "Step cert does NOT strictly beat gcy-p84 Step(75,264)")

    return {
        "kind": "Step",
        "label": str(cert.get("label", "")),
        "N": n_val,
        "D": str(d_val),
        "argmax_k": argmax_k,
        "exact_num": str(ub_fr.numerator),
        "exact_den": str(ub_fr.denominator),
        "ceil30": ceil30,
        "floor30": floor30,
        "margin_vs_pr467": float(PR467_N75264_FR - ub_fr),
        "margin_vs_gcy84": float(GCY84_STEP75_FR - ub_fr),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def verify_dg1_upper_cert(
    cert: dict[str, Any],
    expected_n: int | None = None,
    require_beat_pr467: bool = True,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    require(isinstance(cert, dict), "DG-1 upper cert must be a JSON object")
    require(cert.get("schema") == "e36_dg1_exact_bernstein_ntt_v1", f"Bad DG-1 schema: {cert.get('schema')!r}")

    n_val = require_strict_int(cert.get("N"), "N")
    require(n_val >= 2 and n_val % 2 == 0, f"Invalid even N={n_val}")
    if expected_n is not None:
        require(n_val == expected_n, f"Expected N={expected_n}, got {n_val}")

    d_val = parse_int_strict(cert.get("denominator"), "denominator")
    require(d_val > 0, f"Invalid D={d_val}")

    l_raw = cert.get("L_int")
    r_raw = cert.get("R_int")
    require(isinstance(l_raw, list) and len(l_raw) == n_val, "L_int length mismatch")
    require(isinstance(r_raw, list) and len(r_raw) == n_val, "R_int length mismatch")
    l_int = [parse_int_strict(v, f"L_int[{i}]") for i, v in enumerate(l_raw)]
    r_int = [parse_int_strict(v, f"R_int[{i}]") for i, v in enumerate(r_raw)]

    for i in range(n_val):
        require(0 <= l_int[i] <= d_val, f"L_int[{i}] = {l_int[i]} outside [0, {d_val}]")
        require(0 <= r_int[i] <= d_val, f"R_int[{i}] = {r_int[i]} outside [0, {d_val}]")

    a_vec = [l_int[j] + r_int[j] for j in range(n_val)]
    b_vec = [2 * d_val - a_vec[j] for j in range(n_val)]
    s_vec = [r_int[j] - l_int[j] for j in range(n_val)]

    # Explicit (A_i/2 +- S_i/2) box and parity checks
    for i in range(n_val):
        require((a_vec[i] - s_vec[i]) % 2 == 0 and (a_vec[i] + s_vec[i]) % 2 == 0, f"Parity mismatch at cell {i}")
        left_from_as = (a_vec[i] - s_vec[i]) // 2
        right_from_as = (a_vec[i] + s_vec[i]) // 2
        require(0 <= left_from_as <= d_val and 0 <= right_from_as <= d_val, f"DG-1 A/2 +- S/2 out of [0, D] at cell {i}")

    target_lr = n_val * d_val
    actual_lr = sum(a_vec)
    require(actual_lr == target_lr, f"DG-1 mass sum(A)={actual_lr} != N*D ({target_lr})")
    require(parse_int_strict(cert.get("exact_lr_sum_int"), "exact_lr_sum_int") == target_lr, "exact_lr_sum_int mismatch")

    cont_joins = sum(1 for i in range(n_val - 1) if r_int[i] == l_int[i + 1])

    l_fft = 1
    while l_fft < 2 * n_val + 2:
        l_fft <<= 1
    primes, roots, p_tot = validate_ntt_primes(cert.get("ntt_primes_used"), l_fft, 8 * n_val * d_val * d_val + 200)

    ab = exact_xcorr_ntt_crt(a_vec, b_vec, primes, roots, p_tot, l_fft, signed=True)
    as_c = exact_xcorr_ntt_crt(a_vec, s_vec, primes, roots, p_tot, l_fft, signed=True)
    sb_c = exact_xcorr_ntt_crt(s_vec, b_vec, primes, roots, p_tot, l_fft, signed=True)
    ss = exact_xcorr_ntt_crt(s_vec, s_vec, primes, roots, p_tot, l_fft, signed=True)
    asb = [as_c[i] + sb_c[i] for i in range(2 * n_val + 1)]

    u_int = parse_int_strict(cert.get("certified_U_int"), "certified_U_int")
    common_den = parse_int_strict(cert.get("cubic_common_den"), "cubic_common_den")
    require(common_den == 6 * n_val * d_val * d_val, f"cubic_common_den {common_den} != 6*N*D^2 ({6 * n_val * d_val * d_val})")

    n2 = 2 * n_val
    c0_arr = [0] * n2
    c1_arr = [0] * n2
    c2_arr = [0] * n2
    c3_arr = [0] * n2
    tot_nodes = 0
    n_split = 0
    max_dep = 0
    for k in range(n2):
        ab0, ab1 = ab[k], ab[k + 1]
        asb0, asb1 = asb[k], asb[k + 1]
        ss0, ss1 = ss[k], ss[k + 1]
        c0 = 3 * ab0 - ss0
        c1 = 3 * (ab1 - ab0 + asb1 - asb0 + ss0 + ss1)
        c2 = 3 * (asb0 - asb1) - 6 * ss1
        c3 = 2 * (ss1 - ss0)
        require(c0 + c1 + c2 + c3 == 3 * ab1 - ss1, f"Cubic endpoint continuity failed at interval k={k - n_val}")
        c0_arr[k], c1_arr[k], c2_arr[k], c3_arr[k] = c0, c1, c2, c3
        ok, nodes, dep = bernstein_certify_cubic_nonneg(u_int - c0, -c1, -c2, -c3, max_depth=36)
        require(ok, f"EXACT INTEGER BERNSTEIN CERTIFICATION FAILED at shift interval k={k - n_val} (certified_U_int too small)")
        tot_nodes += nodes
        if nodes > 1:
            n_split += 1
        if dep > max_dep:
            max_dep = dep

    bs = cert.get("bernstein_stats")
    require(isinstance(bs, dict), "Missing bernstein_stats object")
    require(bs.get("intervals_total") == n2, "bernstein_stats.intervals_total mismatch")
    require(bs.get("intervals_split") == n_split, f"bernstein_stats.intervals_split mismatch: {bs.get('intervals_split')} != {n_split}")
    require(bs.get("total_nodes") == tot_nodes, f"bernstein_stats.total_nodes mismatch: {bs.get('total_nodes')} != {tot_nodes}")
    require(bs.get("max_depth") == max_dep, f"bernstein_stats.max_depth mismatch: {bs.get('max_depth')} != {max_dep}")

    top12 = sorted(range(n2), key=lambda idx: -(max(c0_arr[idx], c0_arr[idx] + c1_arr[idx] + c2_arr[idx] + c3_arr[idx])))[:12]
    for idx in top12:
        for sh_off in (0, 1):
            k = (idx + sh_off) - n_val
            j0 = 0 if k >= 0 else -k
            j1 = n_val - k if k >= 0 else n_val
            ab_d = sum(a_vec[j] * b_vec[j + k] for j in range(j0, j1))
            asb_d = sum(a_vec[j] * s_vec[j + k] + s_vec[j] * b_vec[j + k] for j in range(j0, j1))
            ss_d = sum(s_vec[j] * s_vec[j + k] for j in range(j0, j1))
            require(
                ab_d == ab[idx + sh_off] and asb_d == asb[idx + sh_off] and ss_d == ss[idx + sh_off],
                f"Direct vs NTT DG-1 mismatch at shift k={k}",
            )

    ub_fr = Fraction(u_int, common_den)
    ub_obj = cert.get("exact_upper_bound")
    require(isinstance(ub_obj, dict), "Missing exact_upper_bound dict")
    c_num = parse_int_strict(ub_obj.get("numerator"), "exact_upper_bound.numerator")
    c_den = parse_int_strict(ub_obj.get("denominator"), "exact_upper_bound.denominator")
    require(c_den > 0 and ub_fr == Fraction(c_num, c_den), "DG-1 exact_upper_bound fraction mismatch")

    ceil30 = frac_ceil_str(ub_fr, 30)
    floor30 = frac_floor_str(ub_fr, 30)
    require(ub_obj.get("decimal_30d_ceil") == ceil30, f"decimal_30d_ceil mismatch: {ub_obj.get('decimal_30d_ceil')} != {ceil30}")
    require(ub_obj.get("decimal_30d_floor") == floor30, f"decimal_30d_floor mismatch: {ub_obj.get('decimal_30d_floor')} != {floor30}")

    if require_beat_pr467:
        require(ub_fr < PR467_N75264_FR, f"DG-1 cert {ceil30} does NOT strictly beat PR #467 ({PR467_N75264_FR})")
        require(ub_fr < GCY84_STEP75_FR, "DG-1 cert does NOT strictly beat gcy-p84 Step(75,264)")

    return {
        "kind": "DG-1",
        "label": str(cert.get("label", "")),
        "N": n_val,
        "D": str(d_val),
        "exact_num": str(ub_fr.numerator),
        "exact_den": str(ub_fr.denominator),
        "ceil30": ceil30,
        "floor30": floor30,
        "continuous_joins": cont_joins,
        "bernstein_splits": n_split,
        "bernstein_nodes": tot_nodes,
        "bernstein_max_depth": max_dep,
        "margin_vs_pr467": float(PR467_N75264_FR - ub_fr),
        "margin_vs_gcy84": float(GCY84_STEP75_FR - ub_fr),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


# ==============================================================================
# Stage 2: Pure-Stdlib Exact Replay of All 3 Shipped Witnesses + Lean Parity
# ==============================================================================

def stage2_exact_upper_certificates() -> dict[str, Any]:
    t0 = time.perf_counter()
    data_dir = BUNDLE_ROOT / "data"
    c_s75 = json.loads((data_dir / "cert_upper_step_75264_D1e22.json").read_text(encoding="utf-8"))
    c_s37 = json.loads((data_dir / "cert_upper_step_37632_D1e22.json").read_text(encoding="utf-8"))
    c_d18 = json.loads((data_dir / "cert_upper_dg1_18816_D1e20.json").read_text(encoding="utf-8"))

    r_s75 = verify_step_upper_cert(c_s75, expected_n=75264, require_beat_pr467=True)
    r_s37 = verify_step_upper_cert(c_s37, expected_n=37632, require_beat_pr467=True)
    r_d18 = verify_dg1_upper_cert(c_d18, expected_n=18816, require_beat_pr467=True)

    require(r_d18["continuous_joins"] == 32, f"Expected 32 continuous joins in DG-1(18,816), got {r_d18['continuous_joins']}")

    s75_fr = Fraction(int(r_s75["exact_num"]), int(r_s75["exact_den"]))
    s37_fr = Fraction(int(r_s37["exact_num"]), int(r_s37["exact_den"]))
    d18_fr = Fraction(int(r_d18["exact_num"]), int(r_d18["exact_den"]))

    require(
        L_CERT_SANDWICH_FR < IMM_DEEP_EVEN_FR < s75_fr < s37_fr < d18_fr
        < PR467_N75264_FR < GCY84_STEP75_FR < GCY84_STEP37_FR < GCY84_DG1_18_FR
        < GCY84_STEP18_FR < IMM_UB37_FR < EXACT_UB18_FR < PR429_N37632_FR < PR419_N18816_FR,
        "Global exact dominance chain verification failed!",
    )

    # Exact ratio check (> 630x improvement over PR #467 vs gcy-p84's gap)
    margin_s75 = PR467_N75264_FR - s75_fr
    gap_gcy84 = GCY84_STEP75_FR - PR467_N75264_FR
    require(margin_s75 > 630 * gap_gcy84 and margin_s75 < 631 * gap_gcy84, "630x improvement ratio check failed")

    # Cross-check embedded Lean integers against verified certificate values
    lean_txt = (BUNDLE_ROOT / "lean" / "Erdos36UpperRecordCertified.lean").read_text(encoding="utf-8")
    lean_defs: dict[str, int] = {}
    for nm, val_s in re.findall(r"def\s+([A-Za-z0-9_]+)\s*:\s*Int\s*:=\s*([0-9]+)", lean_txt):
        lean_defs[nm] = int(val_s)
    require(
        Fraction(lean_defs.get("strikeStep75264Num", 0), lean_defs.get("strikeStep75264Den", 1)) == s75_fr,
        "Lean strikeStep75264 constant mismatch vs verified Step(75,264) certificate",
    )
    require(
        Fraction(lean_defs.get("strikeStep37632Num", 0), lean_defs.get("strikeStep37632Den", 1)) == s37_fr,
        "Lean strikeStep37632 constant mismatch vs verified Step(37,632) certificate",
    )
    require(
        Fraction(lean_defs.get("strikeDg118816Num", 0), lean_defs.get("strikeDg118816Den", 1)) == d18_fr,
        "Lean strikeDg118816 constant mismatch vs verified DG-1(18,816) certificate",
    )

    el = time.perf_counter() - t0
    return {
        "pass": True,
        "step75": r_s75,
        "step37": r_s37,
        "dg1_18": r_d18,
        "ratio_vs_gcy84_gap": float(margin_s75 / gap_gcy84),
        "sandwich_width_float": float(s75_fr - L_CERT_SANDWICH_FR),
        "elapsed_sec": round(el, 3),
    }


# ==============================================================================
# Stage 3: 16 Isolated Planted Python Negative Controls
# ==============================================================================

def _build_synthetic_step16_cert() -> dict[str, Any]:
    n_s, d_s = 16, 100
    # Asymmetric non-even profile whose peak sits cleanly at an odd shift
    vals = [100, 100, 100, 90, 80, 30, 10, 0, 0, 10, 20, 40, 50, 55, 60, 55]
    b_vals = [d_s - v for v in vals]
    best_c = -1
    best_k = 0
    for k in range(-(n_s - 1), n_s):
        j0 = 0 if k >= 0 else -k
        j1 = n_s - k if k >= 0 else n_s
        c = sum(vals[j] * b_vals[j + k] for j in range(j0, j1))
        if c > best_c:
            best_c = c
            best_k = k
    ub_fr = Fraction(2 * best_c, n_s * d_s * d_s)
    return {
        "schema": "e36_step_exact_ntt_v1",
        "label": "Synthetic Step(16)",
        "N": n_s,
        "denominator": str(d_s),
        "values": vals,
        "exact_mass_int": str((n_s * d_s) // 2),
        "max_corr_int": str(best_c),
        "argmax_k": best_k,
        "exact_upper_bound": {
            "numerator": str(ub_fr.numerator),
            "denominator": str(ub_fr.denominator),
            "decimal_30d_floor": frac_floor_str(ub_fr, 30),
            "decimal_30d_ceil": frac_ceil_str(ub_fr, 30),
        },
        "ntt_primes_used": [998244353, 1004535809, 469762049],
    }


def _reseal_temp_bundle(td_b: Path) -> None:
    man = json.loads((td_b / "MANIFEST.json").read_text(encoding="utf-8"))
    for ent in man["files"]:
        fp = td_b / ent["path"]
        raw = fp.read_bytes()
        ent["bytes"] = len(raw)
        ent["sha256"] = sha256_bytes(raw)
    (td_b / "MANIFEST.json").write_bytes((json.dumps(man, indent=2) + "\n").encode("utf-8"))
    sum_lines = []
    for p in sorted(td_b.rglob("*")):
        if p.is_file() and p.name != "SHA256SUMS.txt" and "__pycache__" not in p.parts:
            rel = p.relative_to(td_b).as_posix()
            sum_lines.append(f"{sha256_bytes(p.read_bytes())}  {rel}")
    (td_b / "SHA256SUMS.txt").write_bytes(("\n".join(sum_lines) + "\n").encode("utf-8"))


def stage3_planted_python_controls() -> dict[str, Any]:
    t0 = time.perf_counter()
    data_dir = BUNDLE_ROOT / "data"
    c_s37 = json.loads((data_dir / "cert_upper_step_37632_D1e22.json").read_text(encoding="utf-8"))
    c_d18 = json.loads((data_dir / "cert_upper_dg1_18816_D1e20.json").read_text(encoding="utf-8"))
    c_syn = _build_synthetic_step16_cert()
    # Sanity verify synthetic cert passes with require_beat_pr467=False
    verify_step_upper_cert(c_syn, expected_n=16, require_beat_pr467=False)

    controls: list[dict[str, Any]] = []

    def expect_reject_step(cid: str, desc: str, base: dict[str, Any], mutator, exp_n: int, require_beat: bool) -> None:
        tampered = copy.deepcopy(base)
        mutator(tampered)
        rejected = False
        reason = ""
        try:
            verify_step_upper_cert(tampered, expected_n=exp_n, require_beat_pr467=require_beat)
        except VerificationError as exc:
            rejected = True
            reason = str(exc)
        require(rejected, f"Planted Step negative control {cid} ({desc}) FAILED TO REJECT!")
        controls.append({"id": cid, "rejected": True, "reason": reason[:110]})

    def expect_reject_dg1(cid: str, desc: str, mutator) -> None:
        tampered = copy.deepcopy(c_d18)
        mutator(tampered)
        rejected = False
        reason = ""
        try:
            verify_dg1_upper_cert(tampered, expected_n=18816, require_beat_pr467=True)
        except VerificationError as exc:
            rejected = True
            reason = str(exc)
        require(rejected, f"Planted DG-1 negative control {cid} ({desc}) FAILED TO REJECT!")
        controls.append({"id": cid, "rejected": True, "reason": reason[:110]})

    # Real Step(37,632) fast negative controls (box bounds, mass sum, NTT primality/CRT)
    expect_reject_step("NC01_step37_neg_bin", "negative bin (-1)", c_s37, lambda c: c["values"].__setitem__(0, -1), 37632, True)
    expect_reject_step("NC02_step37_over_D", "bin > D", c_s37, lambda c: c["values"].__setitem__(0, int(c["denominator"]) + 1), 37632, True)
    expect_reject_step("NC03_step37_mass_off1", "mass +1 at bin 5000", c_s37, lambda c: c["values"].__setitem__(5000, int(c["values"][5000]) + 1), 37632, True)
    expect_reject_step("NC04_step37_composite_ntt", "composite NTT mod 998244354", c_s37, lambda c: c["ntt_primes_used"].__setitem__(0, 998244354), 37632, True)
    expect_reject_step("NC05_step37_dup_ntt", "duplicate NTT prime", c_s37, lambda c: c["ntt_primes_used"].__setitem__(1, c["ntt_primes_used"][0]), 37632, True)
    expect_reject_step("NC06_step37_small_crt", "insufficient CRT prime product", c_s37, lambda c: c.__setitem__("ntt_primes_used", c["ntt_primes_used"][:3]), 37632, True)

    # Post-NTT Step negative controls (max_corr_int, fraction numerator, odd-shift spike spoof)
    expect_reject_step("NC07_step16_tampered_max_corr", "tampered max_corr_int (-1)", c_syn, lambda c: c.__setitem__("max_corr_int", str(int(c["max_corr_int"]) - 1)), 16, False)
    expect_reject_step("NC08_step16_tampered_ub_num", "tampered exact_upper_bound numerator (-1)", c_syn, lambda c: c["exact_upper_bound"].__setitem__("numerator", str(int(c["exact_upper_bound"]["numerator"]) - 1)), 16, False)

    def spoof_odd_shift_only_even(c: dict[str, Any]) -> None:
        # Force even-shift-only spoof ignoring the true odd-shift peak at k = +1/-1
        n_s = 16
        d_s = 100
        vals_odd = [100 if j % 2 == 0 else 0 for j in range(n_s)]
        # Alternating [100, 0, 100, 0, ...] has 0 overlap on odd k except k=+-1 where overlap = 7*100*100 = 70000, and even k overlap = 0!
        # Claim even-only max (0) while true odd-shift k=1 peak is 70000
        c["values"] = vals_odd
        c["max_corr_int"] = "0"
        c["argmax_k"] = 0
        c["exact_upper_bound"] = {
            "numerator": "0",
            "denominator": "1",
            "decimal_30d_floor": "0." + "0" * 30,
            "decimal_30d_ceil": "0." + "0" * 30,
        }

    expect_reject_step("NC09_odd_shift_spike_spoof", "odd-shift spike hidden by claiming even-shift max", c_syn, spoof_odd_shift_only_even, 16, False)

    # Real DG-1(18,816) box, mass, denominator, AND real Bernstein interior-cubic spoof
    expect_reject_dg1("NC10_dg1_R_over_D", "DG-1 R_int > D", lambda c: c["R_int"].__setitem__(0, int(c["denominator"]) + 1))
    expect_reject_dg1("NC11_dg1_L_neg", "DG-1 L_int < 0", lambda c: c["L_int"].__setitem__(0, -1))
    expect_reject_dg1("NC12_dg1_mass_off1", "DG-1 sum(L+R) off by +1", lambda c: c["L_int"].__setitem__(1000, int(c["L_int"][1000]) + 1))
    expect_reject_dg1("NC13_dg1_bad_cubic_den", "DG-1 corrupted cubic_common_den", lambda c: c.__setitem__("cubic_common_den", str(int(c["cubic_common_den"]) + 1)))

    # NC14: Real DG-1(18,816) set certified_U_int = exact grid endpoint maximum (429970778173704105648362568784029445200823534)
    # Fools any endpoint-only checker; refuted by exact integer cubic Bernstein + de Casteljau bisection!
    def spoof_dg1_endpoint_only(c: dict[str, Any]) -> None:
        ep_max = 429970778173704105648362568784029445200823534
        den = int(c["cubic_common_den"])
        fr = Fraction(ep_max, den)
        c["certified_U_int"] = str(ep_max)
        c["exact_upper_bound"] = {
            "numerator": str(fr.numerator),
            "denominator": str(fr.denominator),
            "decimal_30d_floor": frac_floor_str(fr, 30),
            "decimal_30d_ceil": frac_ceil_str(fr, 30),
        }

    expect_reject_dg1("NC14_dg1_endpoint_vs_interior_cubic_spoof", "DG-1(18,816) real endpoint-max spoof refuted by integer cubic Bernstein", spoof_dg1_endpoint_only)

    # NC15: Valid flat half-density Step witness (= 0.5) rejected by PR #467 threshold gate
    def make_flat_fail(c: dict[str, Any]) -> None:
        n_cur = 16
        d_cur = 100
        half_d = 50
        c["values"] = [half_d] * n_cur
        mc = n_cur * half_d * (d_cur - half_d)
        fr = Fraction(2 * mc, n_cur * d_cur * d_cur)
        c["max_corr_int"] = str(mc)
        c["argmax_k"] = 0
        c["exact_upper_bound"] = {
            "numerator": str(fr.numerator),
            "denominator": str(fr.denominator),
            "decimal_30d_floor": frac_floor_str(fr, 30),
            "decimal_30d_ceil": frac_ceil_str(fr, 30),
        }

    expect_reject_step("NC15_flat_half_density_fails_pr467", "flat 0.5 profile fails PR #467 threshold", c_syn, make_flat_fail, 16, True)

    # NC16: Full resealed-SHA tamper probe in temp copy (mutates Step(37,632) mass +1 and reseals MANIFEST + SHA256SUMS cleanly!)
    with tempfile.TemporaryDirectory(prefix="gcy_p87_nc16_") as td_str:
        td_b = Path(td_str) / BUNDLE_ID
        shutil.copytree(BUNDLE_ROOT, td_b)
        p_tamp = td_b / "data" / "cert_upper_step_37632_D1e22.json"
        obj_t = json.loads(p_tamp.read_text(encoding="utf-8"))
        obj_t["values"][123] = str(int(obj_t["values"][123]) + 1)
        p_tamp.write_bytes((json.dumps(obj_t, separators=(",", ":")) + "\n").encode("utf-8"))
        _reseal_temp_bundle(td_b)

        # Stage 0 passes on resealed copy, yet exact verifier STILL rejects!
        stage0_integrity_and_zero_write(td_b)
        nc16_rej = False
        nc16_msg = ""
        try:
            verify_step_upper_cert(json.loads(p_tamp.read_text(encoding="utf-8")), expected_n=37632, require_beat_pr467=True)
        except VerificationError as exc:
            nc16_rej = True
            nc16_msg = str(exc)
        require(nc16_rej, "Planted control NC16 (resealed-SHA mass tamper) FAILED TO REJECT!")
        controls.append({"id": "NC16_resealed_sha_tamper", "rejected": True, "reason": nc16_msg[:110]})

    # NC17: Full resealed-SHA headline digit spoof in README.md (...882933 -> ...882934)
    with tempfile.TemporaryDirectory(prefix="gcy_p87_nc17_") as td_str:
        td_b = Path(td_str) / BUNDLE_ID
        shutil.copytree(BUNDLE_ROOT, td_b)
        rd_p = td_b / "README.md"
        rd_txt = rd_p.read_text(encoding="utf-8")
        old_s = "0.380855635425217376737542882933"
        new_s = "0.380855635425217376737542882934"
        require(old_s in rd_txt, "NC17 target headline string missing in README.md")
        rd_p.write_bytes(rd_txt.replace(old_s, new_s, 1).encode("utf-8"))
        _reseal_temp_bundle(td_b)

        stage0_integrity_and_zero_write(td_b)
        nc17_rej = False
        nc17_msg = ""
        try:
            verify_markdown_parity(td_b)
        except VerificationError as exc:
            nc17_rej = True
            nc17_msg = str(exc)
        require(nc17_rej, "Planted control NC17 (resealed README headline digit spoof) FAILED TO REJECT!")
        controls.append({"id": "NC17_resealed_readme_headline_digit_spoof", "rejected": True, "reason": nc17_msg[:110]})

    el = time.perf_counter() - t0
    return {"pass": True, "rejected_count": len(controls), "controls": controls, "elapsed_sec": round(el, 3)}


# ==============================================================================
# Stage 4: Fail-Closed Lean 4.34.1 B3+/B4+ Replay & 12 Planted Lean Controls
# ==============================================================================

def locate_lean_binary(explicit_lean: str | None) -> Path:
    if explicit_lean:
        cand = Path(explicit_lean)
        if not cand.is_file() and "/" not in explicit_lean and "\\" not in explicit_lean:
            found = shutil.which(explicit_lean)
            require(found is not None, f"Explicit --lean binary not found: {explicit_lean}")
            cand = Path(found)
        require(cand.is_file(), f"Explicit --lean path does not exist or is not a file: {explicit_lean}")
        return cand.resolve()

    env_bin = os.environ.get("LEAN_BIN", "").strip()
    if env_bin:
        p_env = Path(env_bin)
        require(p_env.is_file(), f"LEAN_BIN does not point to an existing file: {env_bin}")
        return p_env.resolve()

    which_lean = shutil.which("lean")
    if which_lean and Path(which_lean).is_file():
        return Path(which_lean).resolve()

    elan_cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    require(elan_cand.is_file(), "Could not locate Lean 4.34.1 binary via --lean, LEAN_BIN, PATH, or .elan")
    return elan_cand.resolve()


def stage4_lean_b3_b4(explicit_lean: str | None) -> dict[str, Any]:
    t0 = time.perf_counter()
    lean_bin = locate_lean_binary(explicit_lean)
    lean_dir = lean_bin.resolve().parent
    env = os.environ.copy()
    old_path = env.get("PATH", "")
    env["PATH"] = f"{lean_dir}{os.pathsep}{old_path}" if old_path else str(lean_dir)

    ver_proc = subprocess.run(
        [str(lean_bin), "--version"], env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False
    )
    require(ver_proc.returncode == 0, f"lean --version failed: {ver_proc.stderr}")
    require(bool(re.search(r"\b4\.34\.1\b", ver_proc.stdout)), f"Expected Lean 4.34.1, got: {ver_proc.stdout.strip()}")

    src_lean_dir = BUNDLE_ROOT / "lean"
    mod_name = "Erdos36UpperRecordCertified"
    mod_file = src_lean_dir / f"{mod_name}.lean"
    checker_src = src_lean_dir / "CheckReplay.lean"
    pins_file = src_lean_dir / "b3_expr_pins.json"
    pf_file = src_lean_dir / f"{mod_name}_planted_fail.lean"
    for reqp in (mod_file, checker_src, pins_file, pf_file):
        require(reqp.is_file(), f"Missing Lean file: {reqp}")

    lean_raw = mod_file.read_text(encoding="utf-8")
    lean_code = re.sub(r"/-.*?-/", "", lean_raw, flags=re.DOTALL)
    lean_code = re.sub(r"--[^\n]*", "", lean_code)
    for esc in ("sorry", "admit", "native_decide", "axiom ", "Classical.choice", "unsafe ", "implemented_by", "@[extern", "set_option"):
        require(esc not in lean_code, f"Forbidden Lean token {esc!r} in {mod_name}.lean")

    with tempfile.TemporaryDirectory(prefix="gcy_p87_lean_") as td_str:
        td = Path(td_str)
        env["LEAN_PATH"] = str(td)
        (td / "CheckReplay.lean").write_bytes(checker_src.read_bytes())
        (td / f"{mod_name}.lean").write_bytes(mod_file.read_bytes())
        (td / pins_file.name).write_bytes(pins_file.read_bytes())

        cmp_proc = subprocess.run(
            [str(lean_bin), "-j", "2", "-DwarningAsError=true", "-o", f"{mod_name}.olean", f"{mod_name}.lean"],
            cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(cmp_proc.returncode == 0, f"Lean compile failed on {mod_name}:\n{cmp_proc.stderr}\n{cmp_proc.stdout}")

        rep_proc = subprocess.run(
            [str(lean_bin), "--run", "CheckReplay.lean", "--verify-pins", pins_file.name, mod_name] + EXPECTED_THEOREMS,
            cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(rep_proc.returncode == 0, f"CheckReplay --verify-pins failed:\n{rep_proc.stderr}\n{rep_proc.stdout}")
        require("trustLevel=0" in rep_proc.stdout and "classicalChoice=0" in rep_proc.stdout, f"Replay check missing trustLevel=0: {rep_proc.stdout}")
        require("constants=126" in rep_proc.stdout, f"Constant count mismatch: {rep_proc.stdout}")

        seen_axioms: dict[str, list[str]] = {}
        for line in rep_proc.stdout.splitlines():
            m_ok = re.match(r"^\s*DECL_OK\s+(\S+)\s+axioms=\[(.*?)\]\s+type_sha256=([0-9a-f]{64})\s*$", line)
            if m_ok:
                dname, ax_str, thash = m_ok.group(1), m_ok.group(2).strip(), m_ok.group(3)
                seen_axioms[dname] = [a.strip() for a in ax_str.split(",") if a.strip()] if ax_str else []
                require(PINNED_LEAN_TARGET_TYPE.get(dname) == thash, f"DECL_TYPE pin mismatch on {dname}")
        require(seen_axioms == EXPECTED_AXIOMS, f"Axiom mismatch: {seen_axioms} != {EXPECTED_AXIOMS}")

        # B3+: Re-emit live canonical Expr hashes from compiled kernel and verify in Python
        emitted_p = td / "emitted_pins.json"
        emit_proc = subprocess.run(
            [str(lean_bin), "--run", "CheckReplay.lean", "--emit-pins", emitted_p.name, mod_name] + EXPECTED_THEOREMS,
            cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(emit_proc.returncode == 0 and emitted_p.is_file(), "CheckReplay --emit-pins failed")
        em_obj = json.loads(emitted_p.read_text(encoding="utf-8"))
        file_pins = json.loads(pins_file.read_text(encoding="utf-8"))
        require(em_obj["target_type_pins"] == PINNED_LEAN_TARGET_TYPE == file_pins["target_type_pins"],
                "Target type pins mismatch against emitted kernel")
        require(em_obj["helper_def_pins"] == PINNED_LEAN_HELPER == file_pins["helper_def_pins"],
                "Helper def pins mismatch against emitted kernel")

        # Tampered B3 pin self-test
        tamp_p = td / "tampered_pins.json"
        tamp_data = json.loads(pins_file.read_text(encoding="utf-8"))
        k0 = next(iter(tamp_data["target_type_pins"]))
        tamp_data["target_type_pins"][k0] = "0" * 64
        tamp_p.write_text(json.dumps(tamp_data, indent=2), encoding="utf-8")
        tamp_proc = subprocess.run(
            [str(lean_bin), "--run", "CheckReplay.lean", "--verify-pins", tamp_p.name, mod_name] + EXPECTED_THEOREMS,
            cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(tamp_proc.returncode != 0, "Tampered B3 pins accepted!")

        # Individual planted Lean negative controls (G10 stderr diagnostics check)
        pf_txt = pf_file.read_text(encoding="utf-8")
        blocks = re.split(r"(?=-- PLANTED_CONTROL_\d+:)", pf_txt)
        ctrls = [b for b in blocks if b.startswith("-- PLANTED_CONTROL_")]
        require(len(ctrls) >= 10, f"Expected >= 10 planted Lean controls, found {len(ctrls)}")
        for idx, blk in enumerate(ctrls, 1):
            snippet = f"import {mod_name}\nopen {mod_name}\n\n{blk.strip()}\n"
            fp = td / f"pf_{idx:02d}.lean"
            fp.write_text(snippet, encoding="utf-8")
            pf_proc = subprocess.run(
                [str(lean_bin), "-DwarningAsError=true", fp.name],
                cwd=str(td), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
            )
            p_out = pf_proc.stdout + "\n" + pf_proc.stderr
            require(pf_proc.returncode != 0, f"Planted false Lean control #{idx} unexpectedly compiled!")
            require(
                "error:" in p_out and any(tok in p_out for tok in ("decide", "omega", "rfl", "failed to synthesize", "Type mismatch", "unsolved")),
                f"Planted Lean control #{idx} lacked expected kernel diagnostic in p_out: {p_out[:200]}",
            )

    el = time.perf_counter() - t0
    return {
        "pass": True,
        "lean_bin": str(lean_bin),
        "lean_version": "4.34.1",
        "constants": 126,
        "targets_verified": len(PINNED_LEAN_TARGET_TYPE),
        "pinnedHelpers": len(PINNED_LEAN_HELPER),
        "planted_lean_rejected": len(ctrls),
        "elapsed_sec": round(el, 3),
    }


def main(argv: list[str] | None = None) -> int:
    t_all = time.perf_counter()
    parser = argparse.ArgumentParser(description=f"Offline verifier for {BUNDLE_ID} (The GCY Standard)")
    parser.add_argument("--skip-lean", action="store_true", help="Run archive & Python exact verification only (skip Lean 4.34.1)")
    parser.add_argument("--only-lean", action="store_true", help="Run Stage 0 integrity & Stage 4 Lean B3+/B4+ only")
    parser.add_argument("--exact-stdlib", action="store_true", help="Enforce pure Python 3 stdlib only (no third-party imports)")
    parser.add_argument("--lean", default=None, help="Explicit path to Lean 4.34.1 binary (strictly fail-closed)")
    args = parser.parse_args(argv)

    require(not (args.skip_lean and args.only_lean), "Cannot combine --skip-lean and --only-lean")

    snap_before = snapshot_tree(BUNDLE_ROOT)

    s0 = stage0_integrity_and_zero_write()
    print(f"[STAGE 0 PASS] {s0['sealed_files']} SHA256SUMS, {s0['manifest_files']} MANIFEST files ({s0['elapsed_sec']:.3f}s)", flush=True)

    if not args.only_lean:
        s1 = stage1_ast_hygiene_and_parity(args.exact_stdlib)
        print(
            f"[STAGE 1 PASS] AST asserts={s1['ast_asserts']}, {s1['text_files_scanned']} text files clean, "
            f"{s1['bib_count']} [1..21] refs ({s1['elapsed_sec']:.3f}s)",
            flush=True,
        )

        s2 = stage2_exact_upper_certificates()
        print(
            f"[STAGE 2 PASS] Step(75,264)<={s2['step75']['ceil30']} (+{s2['step75']['margin_vs_pr467']:.6e}, {s2['ratio_vs_gcy84_gap']:.2f}x), "
            f"Step(37,632)<={s2['step37']['ceil30']}, DG-1(18,816)<={s2['dg1_18']['ceil30']} "
            f"(splits={s2['dg1_18']['bernstein_splits']}, joins={s2['dg1_18']['continuous_joins']}/18815) ({s2['elapsed_sec']:.3f}s)",
            flush=True,
        )

        s3 = stage3_planted_python_controls()
        print(f"[STAGE 3 PASS] {s3['rejected_count']}/17 isolated planted Python negative controls REJECTED ({s3['elapsed_sec']:.3f}s)", flush=True)

    if not args.skip_lean:
        s4 = stage4_lean_b3_b4(args.lean)
        print(
            f"[STAGE 4 PASS] Lean {s4['lean_version']} trustLevel=0, classicalChoice=0 | "
            f"{s4['constants']} consts, {s4['targets_verified']}/11 pinned targets, "
            f"{s4['pinnedHelpers']}/27 helpers, {s4['planted_lean_rejected']}/12 planted Lean REJECTED ({s4['elapsed_sec']:.3f}s)",
            flush=True,
        )

    snap_after = snapshot_tree(BUNDLE_ROOT)
    require(snap_before == snap_after, "Filesystem mutation detected inside bundle root (violates zero_write=True)")
    total_el = time.perf_counter() - t_all
    print(f"\nALL SELECTED VERIFICATION STAGES PASSED in {total_el:.3f}s (zero_write=True).", flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
