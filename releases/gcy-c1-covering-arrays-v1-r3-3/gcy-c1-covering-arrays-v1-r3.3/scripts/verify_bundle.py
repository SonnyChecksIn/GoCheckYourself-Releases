#!/usr/bin/env python3
"""Offline verifier for gcy-c1-covering-arrays-v1-r3.3 (v1.2.3).

Pure Python 3 stdlib, zero AST assert statements across all .py files. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
Uses gcy_claims v2.5 (with C1-R18-02 RELEASE state support) and canonical gcy_receipts v1.2 loaded by explicit path (B13-R11; never adding scripts/ to sys.path)
for strict JSON parsing, exact file inventory enforcement, pinned JSON/receipt field verification, 194-hyperedge
obstruction verification, isolated negative controls with R2 non-vacuity kill tests (including B13-R11/B13-R12/B13-R13
cache-independent external-sentinel shadow-module controls, environment-independent -I -S -B vs -S PYTHONPATH
sitecustomize/usercustomize/ast/json/hashlib control, and entry-flag exit-3 control), deterministic
summary blocks, all-prose fail-closed discovery, quantifier-word allowlist sign-off (REVIEW-ALLOWLIST.md), and
approved_text_digests across all prose files.
"""

from __future__ import annotations

if __name__ == "__main__":
    import sys as _sys
    _sys.stderr.write("ERROR: scripts/verify_bundle.py is a library module only; run 'python3 -B -O -I -S verify.py' from the package root instead.\n")
    raise SystemExit(2)

import copy
import datetime
import hashlib
import importlib.util
import itertools
import math
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import zlib
from collections import Counter
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(os.path.dirname(os.path.abspath(__file__)))
ROOT = HERE.parent
DATA = ROOT / "data"
PAPER = ROOT / "paper"
SLUG = "gcy-c1-covering-arrays-v1-r3.3"
VERSION = "1.2.3"


def _load_local_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load authenticated module {name} from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


gc = _load_local_module("gcy_claims", HERE / "gcy_claims.py")
gr = _load_local_module("gcy_receipts", HERE / "gcy_receipts.py")
verify_ca = _load_local_module("verify_ca", HERE / "verify_ca.py")

EXPECTED_GCY_CLAIMS_SHA256 = "6d048f4ecf193d105eda793d1de6fede7154e9012098c725f74f5b85c898aa5b"
EXPECTED_GCY_RECEIPTS_SHA256 = "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503"

PINNED_TABLE_URL = "https://raw.githubusercontent.com/chrispbsmolen/ca-tools/main/table/ca_table.csv.gz"
PINNED_TABLE_SHA256 = "434ec30d367944eced4adea5b0b8d915b36899f68a2180d60c47eb04cd11e88a"
RECHECK_TABLE_SHA256 = "52cbbb740c221677313d7300ff441cb8ef9ad092846252fe16e2083ac7581bbf"
PROJ13_SHA256 = "1e0dc9f35b17fa7a70833d562663a92cbcc034b7b8d89882154c11b4a345f5da"
EXPECTED_TEX_LOG_END = 'Output written on gcy-c1-covering-arrays-v1-r3.3.xdv (2 pages, 14104 bytes).'

EXPECTED_DIRS: frozenset[str] = frozenset({"data", "paper", "scripts"})

EXPECTED_FILES: frozenset[str] = frozenset({
    "CITATION.cff",
    "FINDINGS-CLOSURE.md",
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "REVIEW-ALLOWLIST.md",
    "claims.json",
    "verify.py",
    "data/CA_195_4_14_3.MANIFEST.json",
    "data/CA_195_4_14_3.OBSTRUCTION.json",
    "data/CA_195_4_14_3.txt",
    "data/CA_214_4_15_3.MANIFEST.json",
    "data/CA_214_4_15_3.txt",
    "data/CA_324_3_34_5.MANIFEST.json",
    "data/CA_324_3_34_5.txt",
    "data/CA_477_5_12_3.MANIFEST.json",
    "data/CA_477_5_12_3.txt",
    "data/CA_94_5_17_2.MANIFEST.json",
    "data/CA_94_5_17_2.txt",
    "data/INCUMBENT-LEDGER.json",
    f"paper/{SLUG}.log",
    f"paper/{SLUG}.pdf",
    f"paper/{SLUG}.tex",
    "scripts/gcy_claims.py",
    "scripts/gcy_receipts.py",
    "scripts/verify_bundle.py",
    "scripts/verify_ca.py",
})

ARRAYS = [
    ("CA_195_4_14_3", 195, 4, 14, 3, 200, 231, 1001, 81081, "e30b30f5a3eaff8ddae87d57c4166412b05508c3cd3d7ebef38ac9e1b7d0a210"),
    ("CA_214_4_15_3", 214, 4, 15, 3, 219, 231, 1365, 110565, "2c9c4d75935413119fe48cb0f7821e04d65c34ca06203e49734e07fb73ed8438"),
    ("CA_477_5_12_3", 477, 5, 12, 3, 483, 483, 792, 192456, "e6daed281223a4fa0ab588bde0573e82f754335d4681c854b3a0f023fac48e8e"),
    ("CA_94_5_17_2", 94, 5, 17, 2, 98, 98, 6188, 198016, "c2e4768a5d5aa067d96093c8f60349a8bde4ae8ef278e7f3305db66b1b4dd143"),
    ("CA_324_3_34_5", 324, 3, 34, 5, 325, 325, 5984, 748000, "8ac28e678a0f941bd1dde3d663cca09305f58f20161b67b28f2c3a39fac42677"),
]

PINNED_LEDGER_TOP: dict[str, Any] = {
    "schema_version": "gcy-c1-incumbent-ledger-v1",
    "status": "CITED",
    "pinned_table_url": PINNED_TABLE_URL,
    "pinned_table_sha256": PINNED_TABLE_SHA256,
    "pinned_table_retrieved_utc": "2026-12-06T06:01:33Z",
    "cited_pr_cutoff": "PR #176 (2026-12-06T06:57:32Z); open PRs #157..#161, #177..#179 checked 2026-12-06T07:38:00Z",
    "timestamped_recheck_utc": "2026-12-07T12:27:36Z",
    "timestamped_recheck_ca_table_sha256": RECHECK_TABLE_SHA256,
    "timestamped_recheck_note": (
        "Re-checked chrispbsmolen/ca-tools main (ca_table.csv.gz 17,147 rows, MANIFEST.csv 1,934 rows, "
        "EXTERNAL.csv 354 rows, derived.csv 1,194 rows, ca_frame.csv 9,895 rows, closed PRs through #212, "
        "and open PRs #203, #206, #208, #213) at 2026-12-07T12:27:36Z..12:27:55Z; all five cited incumbents "
        "(200, 219, 483, 98, 325) and the inherited k=11 bound (483) remain unchanged."
    ),
    "ca_195_4_13_3_entry_projection.upstream_author": "Craig Vander Galien",
    "ca_195_4_13_3_entry_projection.upstream_pr": "PR #167",
    "ca_195_4_13_3_entry_projection.preservation_claim": "entry-for-entry (parsed 195 x 13 symbol matrix)",
    "ca_195_4_13_3_entry_projection.canonical_projection_sha256": PROJ13_SHA256,
    "ca_195_4_13_3_entry_projection.upstream_raw_file_redistributed": False,
    "can_5_11_3_projection.status": "COMPUTED",
    "can_5_11_3_projection.derived_from": "CA_477_5_12_3",
    "can_5_11_3_projection.method": "11-column projection (dropping column 11 of CA_477_5_12_3.txt)",
    "can_5_11_3_projection.N": 477,
    "can_5_11_3_projection.t": 5,
    "can_5_11_3_projection.k": 11,
    "can_5_11_3_projection.v": 3,
    "can_5_11_3_projection.column_combinations_checked": 462,
    "can_5_11_3_projection.required_interactions": 112266,
    "can_5_11_3_projection.N_curr_cited": 483,
    "can_5_11_3_projection.margin_vs_curr": -6,
}

PINNED_LEDGER_ARRAYS: dict[str, dict[str, Any]] = {
    "CA_195_4_14_3": {
        "incumbent_inherited_from_k": 14,
        "incumbent_source_cited": "PR #176 (CA_200_4_14_3.txt)",
        "upstream_files_redistributed": False,
    },
    "CA_214_4_15_3": {
        "incumbent_inherited_from_k": 16,
        "incumbent_source_cited": "PR #176 (CA_219_4_16_3.txt projected from k=16 to k=15)",
        "upstream_files_redistributed": False,
    },
    "CA_477_5_12_3": {
        "incumbent_inherited_from_k": 12,
        "incumbent_source_cited": "PR #169 (CA_483_5_12_3.txt) / S1 TJ-IM",
        "upstream_files_redistributed": False,
    },
    "CA_94_5_17_2": {
        "incumbent_inherited_from_k": 17,
        "incumbent_source_cited": "S7 Christopher P. B. Smolen (CA_98_5_17_2.txt)",
        "upstream_files_redistributed": False,
    },
    "CA_324_3_34_5": {
        "incumbent_inherited_from_k": 36,
        "incumbent_source_cited": "S7 Mickael Bergeron (CA_325_3_36_5.txt projected from k=36 to k=34)",
        "upstream_files_redistributed": False,
    },
}

PINNED_MANIFEST_FIELDS: dict[str, dict[str, Any]] = {
    "CA_195_4_14_3": {
        "verified_utc": "2026-12-06T06:22:30Z",
        "verification.status": "COMPUTED",
        "verification.command": "python verify_ca.py CA_195_4_14_3.txt 4 3 --n 195 --k 14 --planted-faults",
        "verification.output": (
            "VERIFIED CA(195; 4, 14, 3) sha256=e30b30f5a3eaff8ddae87d57c4166412b05508c3cd3d7ebef38ac9e1b7d0a210 "
            "tuples=1001 missing=0 | planted-faults rejected as expected: flip(15,0->1) missed 20; drop_row(15) missed 68"
        ),
        "verification.exit_code": 0,
        "prior_best_known.status": "CITED",
        "prior_best_known.inherited_from_k": 15,
        "prior_best_known.tier": "CITED",
        "prior_best_known.source_id": "S1",
        "prior_best_known.source_detail": "2-Restricted SCPHF RE (CL)",
        "prior_best_known.construction": "2-Restricted SCPHF RE (CL)",
        "prior_best_known.pinned_table_url": PINNED_TABLE_URL,
        "prior_best_known.pinned_table_sha256": PINNED_TABLE_SHA256,
        "attribution.author": "Sonny",
        "attribution.seed_credit": (
            "Base 195 x 13 array CA_195_4_13_3.txt created by Craig Vander Galien (ca-tools PR #167, "
            "merged 2026-12-05T21:13:52Z, CC BY 4.0) and preserved entry-for-entry in columns 0..12; "
            "non-equivariant 14th column extension by Sonny. Exhaustive check shows 0/243 orbit-constant, "
            "0/729 global-Z_3-equivariant, and 54 sub-orbit extensions (9 up to S_3 relabeling) exist on CA_195_4_13_3.txt."
        ),
        "current_best_known.status": "CITED",
        "current_best_known.source": (
            "Craig Vander Galien, ca-tools PR #176 (CA_200_4_14_3.txt, merged 2026-12-06T06:57:32Z; "
            "prior pinned ca_table.csv.gz had CITED N_old=231 from k=15 S1 2-Restricted SCPHF RE (CL))."
        ),
        "current_best_known.checked_utc": "2026-12-07T12:27:36Z",
    },
    "CA_214_4_15_3": {
        "verified_utc": "2026-12-06T06:41:52Z",
        "verification.status": "COMPUTED",
        "verification.command": "python verify_ca.py CA_214_4_15_3.txt 4 3 --n 214 --k 15 --planted-faults",
        "verification.output": (
            "VERIFIED CA(214; 4, 15, 3) sha256=2c9c4d75935413119fe48cb0f7821e04d65c34ca06203e49734e07fb73ed8438 "
            "tuples=1365 missing=0 | planted-faults rejected as expected: flip(15,0->1) missed 22; drop_row(15) missed 73"
        ),
        "verification.exit_code": 0,
        "prior_best_known.status": "CITED",
        "prior_best_known.inherited_from_k": 15,
        "prior_best_known.tier": "CITED",
        "prior_best_known.source_id": "S1",
        "prior_best_known.source_detail": "2-Restricted SCPHF RE (CL)",
        "prior_best_known.construction": "2-Restricted SCPHF RE (CL)",
        "prior_best_known.pinned_table_url": PINNED_TABLE_URL,
        "prior_best_known.pinned_table_sha256": PINNED_TABLE_SHA256,
        "attribution.author": "Sonny",
        "attribution.seed_credit": (
            "Derived by Sonny via 1-column extension and row-deletion tabu repair from CA(195; 4, 14, 3), "
            "whose leading 13 columns are Craig Vander Galien's CA_195_4_13_3.txt (ca-tools PR #167, CC BY 4.0)."
        ),
        "current_best_known.status": "CITED",
        "current_best_known.source": (
            "Craig Vander Galien, ca-tools PR #176 (CA_219_4_16_3.txt, merged 2026-12-06T06:57:32Z, "
            "spanning k=15..16; prior pinned ca_table.csv.gz had CITED N_old=231 from k=15 S1 2-Restricted SCPHF RE (CL))."
        ),
        "current_best_known.checked_utc": "2026-12-07T12:27:36Z",
    },
    "CA_477_5_12_3": {
        "verified_utc": "2026-12-06T06:22:31Z",
        "verification.status": "COMPUTED",
        "verification.command": "python verify_ca.py CA_477_5_12_3.txt 5 3 --n 477 --k 12 --planted-faults",
        "verification.output": (
            "VERIFIED CA(477; 5, 12, 3) sha256=e6daed281223a4fa0ab588bde0573e82f754335d4681c854b3a0f023fac48e8e "
            "tuples=792 missing=0 | planted-faults rejected as expected: flip(180,0->1) missed 63; drop_row(180) missed 144"
        ),
        "verification.exit_code": 0,
        "prior_best_known.status": "CITED",
        "prior_best_known.inherited_from_k": 12,
        "prior_best_known.tier": "CITED",
        "prior_best_known.source_id": "S1",
        "prior_best_known.source_detail": "SCPHF Sim Annealing (TJ-IM)",
        "prior_best_known.construction": "SCPHF Sim Annealing (TJ-IM)",
        "prior_best_known.pinned_table_url": PINNED_TABLE_URL,
        "prior_best_known.pinned_table_sha256": PINNED_TABLE_SHA256,
        "attribution.author": "Sonny",
        "attribution.seed_credit": (
            "Derived by Sonny via row-deletion tabu post-optimization from Scott Swingle's "
            "CA_483_5_12_3.txt (ca-tools PR #169, CC BY 4.0). Also improves k=11 from 483 to 477."
        ),
        "current_best_known.status": "CITED",
        "current_best_known.source": (
            "Torres-Jimenez & Izquierdo-Marquez (CITED S1, SCPHF Sim Annealing) and Scott Swingle "
            "(VERIFIED S7, ca-tools PR #169 CA_483_5_12_3.txt, merged 2026-12-05T23:36:29Z)."
        ),
        "current_best_known.checked_utc": "2026-12-07T12:27:36Z",
        "projection_consequence.status": "COMPUTED",
        "projection_consequence.t": 5,
        "projection_consequence.k": 11,
        "projection_consequence.v": 3,
        "projection_consequence.N": 477,
        "projection_consequence.column_combinations_checked": 462,
        "projection_consequence.required_interactions": 112266,
        "projection_consequence.cited_incumbent_N": 483,
        "projection_consequence.margin": 6,
    },
    "CA_94_5_17_2": {
        "verified_utc": "2026-12-06T06:22:30Z",
        "verification.status": "COMPUTED",
        "verification.command": "python verify_ca.py CA_94_5_17_2.txt 5 2 --n 94 --k 17 --planted-faults",
        "verification.output": (
            "VERIFIED CA(94; 5, 17, 2) sha256=c2e4768a5d5aa067d96093c8f60349a8bde4ae8ef278e7f3305db66b1b4dd143 "
            "tuples=6188 missing=0 | planted-faults rejected as expected: flip(84,0->1) missed 94; drop_row(84) missed 277"
        ),
        "verification.exit_code": 0,
        "prior_best_known.status": "CITED",
        "prior_best_known.inherited_from_k": 17,
        "prior_best_known.tier": "VERIFIED",
        "prior_best_known.source_id": "S7",
        "prior_best_known.source_detail": (
            "Built in ca-tools 2026-11-10 (debate 16): columns 0 to 15 are indexed by the vectors of GF(2)^4 "
            "and the group Z_2^4 acts on them by XOR on the index; column 16 is fixed by the group. The array "
            "is the 16 images of each of 6 generator words of 17 bits plus the all-zero and all-one rows "
            "(98 rows), found by annealing on one representative of each group orbit of 5-sets (programs/grpm.c "
            "with the spec of programs/mkact.py; commands python3 mkact.py Z2^4 1,G 6x1,G,G -o u17_98.spec and "
            "grpm 5 u17_98.spec 1 150 5.5 u17_98_s1 -r 40, random start, 0 holes after 112,400 moves, about 1 s; "
            "generators in programs/CA_98_5_17_2_gen.txt). Exact check with ca_verify, all 5-sets"
        ),
        "prior_best_known.construction": (
            "Group-orbit array: the Z_2^4 (XOR) images of 6 generator words on 16 columns plus one fixed column, "
            "with both constant rows, found by orbit-class annealing"
        ),
        "prior_best_known.pinned_table_url": PINNED_TABLE_URL,
        "prior_best_known.pinned_table_sha256": PINNED_TABLE_SHA256,
        "attribution.author": "Sonny",
        "attribution.seed_credit": (
            "Derived by Sonny via column extension and row-deletion tabu repair from Christopher P. B. Smolen's "
            "CA_84_5_16_2.txt (ca-tools smolen-2026-12-t5-signed-orbit, CC BY 4.0)."
        ),
        "current_best_known.status": "CITED",
        "current_best_known.source": (
            "Christopher P. B. Smolen (VERIFIED S7, smolen-2026-11-d16-products, CA_98_5_17_2.txt, entered 2026-11-10)."
        ),
        "current_best_known.checked_utc": "2026-12-07T12:27:36Z",
    },
    "CA_324_3_34_5": {
        "verified_utc": "2026-12-06T06:37:21Z",
        "verification.status": "COMPUTED",
        "verification.command": "python verify_ca.py CA_324_3_34_5.txt 3 5 --n 324 --k 34 --planted-faults",
        "verification.output": (
            "VERIFIED CA(324; 3, 34, 5) sha256=8ac28e678a0f941bd1dde3d663cca09305f58f20161b67b28f2c3a39fac42677 "
            "tuples=5984 missing=0 | planted-faults rejected as expected: flip(3,0->1) missed 33; drop_row(3) missed 339"
        ),
        "verification.exit_code": 0,
        "prior_best_known.status": "CITED",
        "prior_best_known.inherited_from_k": 36,
        "prior_best_known.tier": "VERIFIED",
        "prior_best_known.source_id": "S7",
        "prior_best_known.source_detail": (
            "https://github.com/MichelBacon/covering-arrays-rms-extension commit 2c4edea, arrays/CA_325_3_36_5.txt"
        ),
        "prior_best_known.construction": (
            "Raaphorst-Moura-Stevens extension (Bergeron 2026): m columns added to the RMS "
            "CA(2q^3 - 1; 3, q^2 + q + 1, q), q a prime power, using L = max(q - 2, ceil(m (q - 2) / q)) "
            "layers of q^2 rows; N = 2q^3 - 1 + q^2 L for m = 1 and N = 2q^3 + q^2 L for m >= 2"
        ),
        "prior_best_known.pinned_table_url": PINNED_TABLE_URL,
        "prior_best_known.pinned_table_sha256": PINNED_TABLE_SHA256,
        "attribution.author": "Sonny",
        "attribution.seed_credit": (
            "Derived by Sonny via projection to 34 columns and row-deletion tabu repair from Mickael Bergeron's "
            "CA_325_3_36_5.txt (ca-tools, CC BY 4.0)."
        ),
        "current_best_known.status": "CITED",
        "current_best_known.source": (
            "Mickael Bergeron (VERIFIED S7, bergeron-rms-2026-10, CA_325_3_36_5.txt, entered 2026-10-18)."
        ),
        "current_best_known.checked_utc": "2026-12-07T12:27:36Z",
    },
}

PINNED_OBSTRUCTION_FIELDS: dict[str, Any] = {
    "schema_version": "gcy-c1-obstruction-v1",
    "source_array": "data/CA_195_4_14_3.txt",
    "base_cols_0_12_canonical_sha256": PROJ13_SHA256,
    "row_mult_3_count": 39,
    "row_mult_6_total_count": 1989,
    "row_mult_6_orbit_mult_3_count": 78,
    "orbit_constant_space_size": 243,
    "orbit_constant_valid_count": 0,
    "global_equivariant_space_size": 729,
    "global_equivariant_valid_count": 0,
    "sub_orbit_space_size": 14348907,
    "sub_orbit_valid_count": 54,
    "sub_orbit_s3_class_count": 9,
}

PINNED_CLAIMS_TOP: dict[str, Any] = {
    "schema_version": "gcy-claims-v2.5",
    "bundle_id": SLUG,
    "version": VERSION,
    "release_state": "RELEASE",
    "publication_authorized": True,
    "external_specialist_review": "N/A",
    "verification_scope.lean_invoked": False,
    "doc_coverage.strict_allowlist": True,
    "doc_coverage.v2_1": True,
    "doc_coverage.v2_2": True,
}

EXPECTED_CLAIM_SPECS: list[tuple[str, str, list[str]]] = [
    ("C1-RELEASE-STATUS", "COMPUTED", []),
    ("C1-CA195", "COMPUTED", ["ca195_n"]),
    ("C1-CA214", "COMPUTED", ["ca214_n"]),
    ("C1-CA477", "COMPUTED", ["ca477_n"]),
    ("C1-CAN5113-PROJECTION", "COMPUTED", ["can5113_ub"]),
    ("C1-CA94", "COMPUTED", ["ca94_n"]),
    ("C1-CA324", "COMPUTED", ["ca324_n"]),
    ("C1-INCUMBENT-COMPARISON", "CITED", ["ca195_curr", "ca214_curr", "ca477_curr", "ca94_curr", "ca324_curr"]),
    ("C1-195-OBSTRUCTION", "COMPUTED", ["row_mult_3_count", "sub_orbit_valid_count", "sub_orbit_s3_class_count"]),
    ("C1-195-HYPERGRAPH-CERT", "COMPUTED", ["obstruction_hyperedges"]),
    ("C1-OPEN-OPTIMALITY", "OPEN", []),
]

EXPECTED_NON_CLAIM_ALLOWLIST: list[tuple[str, str, str, int]] = [
    ('README.md', '**Five Verified Covering Array Upper-Bound Improvements**', 'Document subtitle with array count', 1),
    ('README.md', 'GCY Standard (`version 1.2.3`)', 'Package semantic version metadata', 1),
    ('README.md', '**Version Note:** `v1.2.3`: verification hardening.', 'Package patch version note metadata', 1),
    ('README.md', '**License:** CC-BY-4.0', 'Creative Commons license version', 1),
    ('README.md', 'on all 5 arrays + 11-column projection', 'Count of covering arrays and projection dimension in Stage 1 summary', 1),
    ('README.md', 'declared fault set', 'Declared planted fault universe scope in Stage 1', 1),
    ('README.md', 'conditional on authenticating the archive digest beforehand', 'External archive digest authentication precondition in README', 1),
    ('README.md', 'distinct from an OS-enforced read-only filesystem or mount such as `mount -o ro`; discretionary permissions set via `chmod -R a-w` are reversible by the file owner or root and are not equivalent to an OS-enforced read-only mount.', 'Stage 5 snapshot equality vs OS read-only mount and chmod distinction in README', 1),
    ('README.md', '`14/14` isolated domain planted bundle-level negative controls', 'Count of isolated domain negative controls verified in Stage 4', 1),
    ('README.md', '`20/20` R2 non-vacuity kill tests via `gcy_receipts.run_kill_test` (`5` domain + `15` `B13-R7`/`B13-R9`/`B13-R10`/`B13-R11`/`B13-R12`/`B13-R13` guards', 'Stage 4 R2 kill-test count and guard scope summary', 1),
    ('README.md', 'clean Python 3 interpreter (`Python >= 3.10`', 'B13-R13 clean interpreter version range in README', 1),
    ('README.md', 'archive SHA-256 obtained from a trusted channel (Zenodo record or sidecar for `gcy-c1-covering-arrays-v1-r3.3.zip` on Zenodo or `gocheckyourself.org`)', 'B13-R13 external trusted-channel archive SHA-256 trust-root statement in README', 1),
    ('README.md', 'Startup hooks (such as `.pth` files, `sitecustomize.py`, and `usercustomize.py`) are only excluded when `-S` is given (with `-I`).', 'B13-R13 startup hook exclusion boundary statement in README', 1),
    ('README.md', 'Startup hooks (`.pth`, `sitecustomize.py`, `usercustomize.py`) are only excluded when `-S` is given (with `-I`); exit `3` means wrong interpreter or flags and names the clean retry command.', 'B13-R13 startup hook and exit-3 boundary statement in README', 1),
    ('README.md', 'At entry, missing `-I` or `-S` prints `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter` and exits `3` (wrong interpreter or flags, naming the clean retry).', 'B13-R13 entry flag exit-3 refusal statement in README', 1),
    ('README.md', 'refusing preset `GCY_TRUSTED_START=1` with exit `1`', 'Defense-in-depth preset-guard exit code reference in README', 1),
    ('README.md', '`PINNED_FILE_SHA256` and `PINNED_DIRS` tables inside `verify.py`', 'Trust-root byte-pin and directory-pin tables reference in README', 1),
    ('README.md', 'refuse direct execution pre-import (exit 2)', 'Subordinate inner script exit code reference in README', 1),
    ('README.md', 'checks `sys.flags.isolated == 1 and sys.flags.no_site == 1` before any import beyond `sys`/`os` — exiting `3` with `INCOMPATIBLE_ENVIRONMENT` otherwise — retains `_trusted_start()` as defense in depth to re-exec under `-I -S -B` with a `PYTHON*`-free environment and preset-guard exit `1`', 'Entry check and trusted-start summary in README', 1),
    ('README.md', 'single-link regular-file enforcement `st_nlink == 1`', 'Regular-file link-count enforcement reference in README', 1),
    ('README.md', 'This is an endpoint snapshot; it does not monitor transient writes during the run.', 'B13-R9.5 endpoint snapshot qualification in README', 2),
    ('README.md', '`PINNED_FILE_SHA256` byte pins', 'Trust-root check summary reference in README', 1),
    ('README.md', '`MANIFEST.json` / `INCUMBENT-LEDGER.json` parity', 'Stage 1 manifest and ledger parity reference', 1),
    ('README.md', 'authenticated by that external archive SHA-256, not by in-package pins', 'External archive SHA-256 authentication of verify.py and SHA256SUMS.txt in README', 1),
    ('README.md', 'entry-flag exit-3 control', 'Stage 4 entry-flag exit-3 control label in README', 1),
    ('README.md', 'structured release metadata `release_state: "RELEASE"` (`publication_authorized: true`, release date `2026-12-08`)', 'Stage 3 release date metadata reference in README', 1),
    ('MANUSCRIPT.md', '# Five Verified Covering Array Upper-Bound Improvements with Full Upstream Credit and Equivariant Extension Obstruction', 'Manuscript title with array count', 1),
    ('MANUSCRIPT.md', 'GCY Standard, version `1.2.3`', 'Package semantic version metadata', 1),
    ('MANUSCRIPT.md', '**Version Note:** `v1.2.3`: verification hardening.', 'Package patch version note metadata', 1),
    ('MANUSCRIPT.md', '**License:** CC-BY-4.0', 'Creative Commons license version', 1),
    ('MANUSCRIPT.md', 'Summary of Verified Improvements (`COMPUTED` vs `CITED`)', 'Section 1 heading evidence tags', 1),
    ('MANUSCRIPT.md', 'Verified Upper Bound `N` (`COMPUTED`) | Timestamped Cited Incumbent `N_curr` (`CITED`) | Margin | Pinned Table `N_old` (`CITED`) | Column Combinations Checked | Required Interactions | Array SHA-256 |', 'Table column headers and SHA-256 label', 1),
    ('MANUSCRIPT.md', 'Upstream Attribution & Credit (`CITED`)', 'Section 2 heading evidence tag', 1),
    ('MANUSCRIPT.md', 'Table Maintainers (`CITED`)', 'Subsection heading evidence tag', 1),
    ('MANUSCRIPT.md', '`ca-tools`, CC BY 4.0', 'Upstream CC BY 4.0 license version', 1),
    ('MANUSCRIPT.md', 'Certificate on `CA_195_4_13_3.txt` (`COMPUTED`)', 'Section 3 heading evidence tag', 1),
    ('MANUSCRIPT.md', '`G_col = <x -> x+1, x -> 3x mod 13>`', 'Cyclic group action generator notation mod 13', 1),
    ('MANUSCRIPT.md', 'symbol shift `s -> s + 1 (mod 3)`', 'Symbol shift generator notation mod 3', 1),
    ('MANUSCRIPT.md', 'Explicit Scope and `OPEN` Wall', 'Section 4 heading status tag', 1),
    ('MANUSCRIPT.md', 'Offline Verification (`COMPUTED`)', 'Section 5 heading evidence tag', 1),
    ('MANUSCRIPT.md', 'declared planted negative controls rejected (`automated + 14/14 isolated domain controls + 20/20 R2 non-vacuity kill tests` across `B13-R7`/`B13-R9`/`B13-R10`/`B13-R11`/`B13-R12`/`B13-R13`)', 'Declared planted fault suite rejection scope note in Section 5', 1),
    ('MANUSCRIPT.md', 'hardlink (`st_nlink == 1`) and symlink/non-regular object rejection in `verify.py` (sole authenticated entrypoint; subordinate scripts refuse direct execution pre-import with exit 2)', 'Section 5 B13-R9/R10 hardlink and single-entrypoint note', 1),
    ('MANUSCRIPT.md', 'This is an endpoint snapshot; it does not monitor transient writes during the run.', 'B13-R9.5 endpoint snapshot qualification in Section 5', 1),
    ('MANUSCRIPT.md', 'archive SHA-256 obtained from a trusted channel (Zenodo record or sidecar; authenticate `gcy-c1-covering-arrays-v1-r3.3.zip` against that trusted archive SHA-256', 'External trusted-channel archive SHA-256 authentication guidance in Section 5', 1),
    ('MANUSCRIPT.md', 'clean Python 3 interpreter (`Python >= 3.10`', 'B13-R13 clean interpreter version range in Section 5', 1),
    ('MANUSCRIPT.md', 'Startup hooks (such as `.pth` files, `sitecustomize.py`, and `usercustomize.py`) are only excluded when `-S` is given (with `-I`).', 'B13-R13 startup hook exclusion boundary statement in Section 5', 1),
    ('MANUSCRIPT.md', 'At entry, missing `-I` or `-S` prints `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter` and exits `3` (wrong interpreter or flags, naming the clean retry).', 'B13-R13 entry flag exit-3 refusal statement in Section 5', 1),
    ('MANUSCRIPT.md', 'refusing preset `GCY_TRUSTED_START=1` with exit `1`', 'Defense-in-depth preset-guard exit code reference in Section 5', 1),
    ('MANUSCRIPT.md', 'entry flag check (exit `3` on missing `-I`/`-S`)', 'Entry flag exit-3 check reference in Section 5', 1),
    ('MANUSCRIPT.md', 'cannot authenticate themselves and are not authenticated by in-package pins', 'External archive SHA-256 authentication of verify.py and SHA256SUMS.txt in Section 5', 1),
    ('MANUSCRIPT.md', 'distinct from an OS-enforced read-only filesystem or mount such as `mount -o ro`; discretionary permissions set via `chmod -R a-w` are reversible by the file owner or root and are not equivalent to an OS-enforced read-only mount.', 'Section 5 snapshot equality vs OS read-only mount and chmod distinction', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', '\\hbadness=10000', 'LaTeX preamble underfull hbox threshold parameter', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', 'pdftitle={Five Verified Covering Array Upper-Bound Improvements with Full Upstream Credit and Equivariant Extension Obstruction}', 'PDF metadata title with array count', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', '\\title[Five verified covering-array bounds]{Five Verified Covering Array Upper-Bound Improvements with Full Upstream Credit and Equivariant Extension Obstruction}', 'LaTeX document title with array count', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', '\\thanks{Version 1.2.3 (verification hardening). Archive: \\texttt{gcy-c1-covering-arrays-v1-r3.3.zip}.}', 'LaTeX version note metadata', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', '\\section{Verified Array Bounds and Upstream Credit (\\texttt{COMPUTED} / \\texttt{CITED})}', 'LaTeX Section 1 heading evidence tags', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', '\\caption{Verified covering-array upper bounds (\\texttt{COMPUTED}) versus timestamped cited incumbents (\\texttt{CITED}, re-checked \\texttt{2026-12-07T12:27:36Z}; not independently confirmed as current world records).}', 'LaTeX table caption evidence tags and re-check date', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', '{@{}l r r r r r >{\\raggedright\\arraybackslash}p{2.05in}@{}}', 'LaTeX tabular column alignment specification', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', 'Upstream Base / Incumbent Credit (\\texttt{CITED})', 'LaTeX table column header evidence tag', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', 'Table maintenance by Christopher P.~B.~Smolen (\\texttt{ca-tools}, CC~BY~4.0), building on Charles J.~Colbourn\'s tables and Ulrike Gr\\"omping\'s \\texttt{CAs} package (\\texttt{CITED}). External upstream files are \\texttt{CITED} in \\texttt{data/INCUMBENT-LEDGER.json} and not redistributed; zero generator code is bundled.', 'Upstream table maintainer credit and CC BY 4.0 license', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', '\\section{Non-Equivariant 14th-Column Extension Proof and Inclusion-Minimal 8-Hyperedge Obstruction (\\texttt{COMPUTED})}', 'LaTeX Section 2 heading evidence tag', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', 'Table~\\ref{tab:ca5} summarizes the verified upper bounds (\\texttt{COMPUTED}) and cited upstream incumbents (\\texttt{CITED}).', 'LaTeX Section 1 table pointer evidence tags', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', '$N$ (\\texttt{COMPUTED}) & $N_{\\mathrm{curr}}$ (\\texttt{CITED})', 'LaTeX table column header evidence tags', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', 'obtain the archive SHA-256 from a trusted channel (Zenodo record or sidecar), because \\texttt{verify.py} cannot authenticate itself; startup hooks (\\texttt{.pth}, \\texttt{sitecustomize.py}, \\texttt{usercustomize.py}) are excluded solely when \\texttt{-S} is given with \\texttt{-I}; missing \\texttt{-I} or \\texttt{-S} exits~\\texttt{3} (\\texttt{INCOMPATIBLE\\_ENVIRONMENT}) naming the clean retry.', 'B13-R13 trust-root, startup-hook, and exit-3 boundary statement in LaTeX', 1),
    ('paper/gcy-c1-covering-arrays-v1-r3.3.tex', 'distinct from an OS-enforced read-only mount', 'LaTeX endpoint snapshot vs OS read-only mount distinction', 1),
]


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def walk_regular_tree(
    root: Path,
    *,
    reject_symlinks: bool = True,
    reject_nonregular: bool = True,
    reject_hardlinks: bool = True,
    reject_pycache_dirs: bool = True,
) -> tuple[bool, list[str], list[str], str]:
    """Walk root via os.walk(followlinks=False) + os.lstat downward (B13-R9: exact dirs, symlinks, non-regular, st_nlink==1)."""
    root_str = str(root)
    try:
        st_root = os.stat(root_str)
    except OSError as exc:
        return False, [], [], f"GCY-CTRL-NONREGULAR: cannot stat bundle root: {exc}"
    if not stat.S_ISDIR(st_root.st_mode):
        return False, [], [], "GCY-CTRL-NONREGULAR: bundle root is not a directory"

    rel_dirs: list[str] = []
    rel_files: list[str] = []
    for dirpath, dns, fns in os.walk(root_str, followlinks=False):
        dns.sort()
        fns.sort()
        keep_dirs: list[str] = []
        for dname in dns:
            dp = os.path.join(dirpath, dname)
            rel = os.path.relpath(dp, root_str).replace(os.sep, "/")
            st = os.lstat(dp)
            if stat.S_ISLNK(st.st_mode):
                if reject_symlinks:
                    return False, [], [], f"GCY-CTRL-SYMLINK: symlinked directory rejected: {rel}"
                continue
            if not stat.S_ISDIR(st.st_mode):
                if reject_nonregular:
                    return False, [], [], f"GCY-CTRL-NONREGULAR: non-directory object in dir list rejected: {rel}"
                continue
            if reject_pycache_dirs and dname == "__pycache__":
                return False, [], [], f"GCY-CTRL-FSSHAPE: forbidden __pycache__ directory rejected: {rel}"
            rel_dirs.append(rel)
            keep_dirs.append(dname)
        dns[:] = keep_dirs

        for fname in fns:
            fp = os.path.join(dirpath, fname)
            rel = os.path.relpath(fp, root_str).replace(os.sep, "/")
            st = os.lstat(fp)
            if stat.S_ISLNK(st.st_mode):
                if reject_symlinks:
                    return False, [], [], f"GCY-CTRL-SYMLINK: symlinked file rejected: {rel}"
                continue
            if not stat.S_ISREG(st.st_mode):
                if reject_nonregular:
                    return False, [], [], f"GCY-CTRL-NONREGULAR: non-regular file (FIFO/device/socket) rejected: {rel}"
                continue
            if reject_hardlinks and st.st_nlink != 1:
                return False, [], [], f"GCY-CTRL-HARDLINK: multiply-linked regular file (st_nlink={st.st_nlink}) rejected: {rel}"
            rel_files.append(rel)

    return True, sorted(rel_dirs), sorted(rel_files), "ok"


def snapshot(root: Path) -> tuple[tuple[str, ...], dict[str, tuple[int, str]]]:
    """Capture endpoint tree snapshot: sorted directory paths plus regular file lengths and SHA-256 digests."""
    ok_w, rel_dirs, rel_files, err_w = walk_regular_tree(
        root, reject_symlinks=True, reject_nonregular=True, reject_hardlinks=True, reject_pycache_dirs=True,
    )
    _req(ok_w, f"Snapshot tree walk failed: {err_w}")
    snap: dict[str, tuple[int, str]] = {}
    for rel in rel_files:
        raw = (root / rel).read_bytes()
        snap[rel] = (len(raw), hashlib.sha256(raw).hexdigest())
    return (tuple(rel_dirs), snap)


def check_integrity(
    root: Path,
    override: dict[str, bytes] | None = None,
    override_actual: set[str] | None = None,
    *,
    check_bytecode: bool = True,
    reject_symlinks: bool = True,
    reject_nonregular: bool = True,
    reject_hardlinks: bool = True,
    check_dirs: bool = True,
    strict_manifest: bool = True,
    expected_dirs: frozenset[str] | set[str] = EXPECTED_DIRS,
    expected_files: frozenset[str] | set[str] = EXPECTED_FILES,
) -> tuple[bool, str]:
    sums_path = root / "SHA256SUMS.txt"
    if not sums_path.is_file() and (not override or "SHA256SUMS.txt" not in override):
        return False, "SHA256SUMS.txt missing"
    sums_bytes = (
        override["SHA256SUMS.txt"]
        if (override and "SHA256SUMS.txt" in override)
        else sums_path.read_bytes()
    )
    expected: dict[str, str] = {}
    if strict_manifest:
        if b"\r" in sums_bytes:
            return False, "GCY-CTRL-MANIFEST: CR/CRLF line endings rejected in SHA256SUMS.txt"
        try:
            sums_txt = sums_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            return False, f"GCY-CTRL-MANIFEST: non-UTF-8 SHA256SUMS.txt: {exc}"
        if not sums_txt or not sums_txt.endswith("\n"):
            return False, "GCY-CTRL-MANIFEST: SHA256SUMS.txt must be non-empty and LF-terminated"
        ordered_rels: list[str] = []
        manifest_line_re = re.compile(r"^([0-9a-f]{64})  ([^\s*][^\t\r\n]*)$")
        for lineno, line in enumerate(sums_txt[:-1].split("\n"), 1):
            if not line:
                return False, f"GCY-CTRL-MANIFEST: empty line {lineno} in SHA256SUMS.txt"
            m = manifest_line_re.fullmatch(line)
            if not m:
                return False, f"GCY-CTRL-MANIFEST: malformed SHA256SUMS line {lineno}: {line!r}"
            digest, rel = m.group(1), m.group(2)
            if (
                rel != rel.rstrip(" ")
                or rel.startswith("./")
                or rel.startswith("/")
                or "\\" in rel
                or "//" in rel
                or ".." in rel.split("/")
            ):
                return False, f"GCY-CTRL-MANIFEST: non-canonical path on line {lineno}: {rel!r}"
            if rel == "SHA256SUMS.txt":
                return False, "SHA256SUMS.txt must not list itself"
            if rel in expected:
                return False, f"Duplicate entry in SHA256SUMS.txt: {rel}"
            expected[rel] = digest
            ordered_rels.append(rel)
        if ordered_rels != sorted(ordered_rels):
            return False, "GCY-CTRL-MANIFEST: SHA256SUMS.txt entries are not strictly sorted by path"
    else:
        sums_txt = sums_bytes.decode("utf-8")
        for line in sums_txt.splitlines():
            if not line.strip():
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                return False, f"Malformed SHA256SUMS line: {line}"
            digest = parts[0].lower()
            rel = parts[1].strip()
            if rel.startswith("./"):
                rel = rel[2:]
            if rel == "SHA256SUMS.txt":
                return False, "SHA256SUMS.txt must not list itself"
            if rel in expected:
                return False, f"Duplicate entry in SHA256SUMS.txt: {rel}"
            if not gr.HEX64_RE.fullmatch(digest):
                return False, f"Invalid SHA-256 hex for {rel}: {digest}"
            expected[rel] = digest

    if override_actual is not None:
        actual_files = set(override_actual)
    else:
        ok_w, rel_dirs, rel_list, err_w = walk_regular_tree(
            root,
            reject_symlinks=reject_symlinks,
            reject_nonregular=reject_nonregular,
            reject_hardlinks=reject_hardlinks,
            reject_pycache_dirs=check_bytecode and check_dirs,
        )
        if not ok_w:
            return False, err_w
        if check_dirs:
            actual_dirs = set(rel_dirs)
            exp_dirs_set = set(expected_dirs)
            if actual_dirs != exp_dirs_set:
                return False, (
                    f"GCY-CTRL-FSSHAPE: directory inventory mismatch "
                    f"missing={sorted(exp_dirs_set - actual_dirs)} extra={sorted(actual_dirs - exp_dirs_set)}"
                )
        actual_files = {rel for rel in rel_list if rel != "SHA256SUMS.txt"}

    if check_bytecode:
        bytecode_files = sorted(
            rel for rel in actual_files
            if rel.endswith((".pyc", ".pyo")) or "__pycache__" in Path(rel).parts
        )
        if bytecode_files:
            return False, f"GCY-CTRL-BYTECODE: Unexpected bytecode/cache files present: {bytecode_files}"

    inv_errs = gr.check_exact_file_inventory(
        actual_files,
        expected_files,
        excluded=("SHA256SUMS.txt",),
        reject_pycache=check_bytecode,
        label="inventory",
    )
    if inv_errs:
        return False, "; ".join(inv_errs)

    if set(expected.keys()) != actual_files:
        return False, (
            f"File set mismatch: missing={sorted(set(expected) - actual_files)} "
            f"extra={sorted(actual_files - set(expected))}"
        )
    for rel, exp_h in expected.items():
        raw = override[rel] if (override and rel in override) else (root / rel).read_bytes()
        got_h = hashlib.sha256(raw).hexdigest()
        if got_h != exp_h:
            return False, f"SHA-256 mismatch on {rel}"
    return True, f"{len(expected)}/{len(expected)} sealed files, exact inventory, zero unlisted, zero bytecode"


def check_citation_cff(cff_text: str) -> list[str]:
    """Strict singleton YAML header verification for CITATION.cff (kills duplicate/mutated keys)."""
    errs: list[str] = []
    seen_top: dict[str, str] = {}
    in_abstract = False
    in_authors = False
    in_keywords = False
    keywords: list[str] = []
    author_fields: dict[str, str] = {}
    for lineno, raw in enumerate(cff_text.splitlines(), 1):
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        if raw[0] not in (" ", "\t"):
            in_abstract = False
            in_authors = False
            in_keywords = False
            if ":" not in raw:
                errs.append(f"CITATION.cff:{lineno}: malformed top-level line {s!r}")
                continue
            key, val = raw.split(":", 1)
            key = key.strip()
            val = val.strip()
            if key in seen_top:
                errs.append(f"CITATION.cff:{lineno}: duplicate top-level key {key!r}")
                continue
            seen_top[key] = val
            if key == "abstract":
                in_abstract = True
            elif key == "authors":
                in_authors = True
            elif key == "keywords":
                in_keywords = True
        elif in_abstract:
            continue
        elif in_authors:
            item = s[1:].strip() if s.startswith("-") else s
            if ":" not in item:
                errs.append(f"CITATION.cff:{lineno}: malformed author entry {s!r}")
                continue
            ak, av = item.split(":", 1)
            ak = ak.strip()
            av = av.strip().strip('"')
            if ak in author_fields:
                errs.append(f"CITATION.cff:{lineno}: duplicate author key {ak!r}")
            author_fields[ak] = av
        elif in_keywords:
            if not s.startswith("-"):
                errs.append(f"CITATION.cff:{lineno}: malformed keyword entry {s!r}")
                continue
            keywords.append(s[1:].strip().strip('"'))
        else:
            errs.append(f"CITATION.cff:{lineno}: unexpected indented line {s!r}")

    expected_top = {
        "cff-version": "1.2.0",
        "message": '"If you use this work, please cite it and credit all upstream base/table authors."',
        "title": '"Five Verified Covering Array Upper-Bound Improvements with Full Upstream Credit and Equivariant Extension Obstruction"',
        "abstract": "|",
        "authors": "",
        "type": "dataset",
        "version": f'"{VERSION}"',
        "date-released": '"2026-12-08"',
        "license": "CC-BY-4.0",
        "url": '"https://gocheckyourself.org/"',
        "keywords": "",
    }
    if set(seen_top.keys()) != set(expected_top.keys()):
        errs.append(f"CITATION.cff: top-level key mismatch got={sorted(seen_top)} expected={sorted(expected_top)}")
    for k, exp_v in expected_top.items():
        if seen_top.get(k) != exp_v:
            errs.append(f"CITATION.cff: {k}={seen_top.get(k)!r} != expected {exp_v!r}")
    if author_fields != {"name": "Sonny", "website": "https://gocheckyourself.org"}:
        errs.append(f"CITATION.cff: unexpected authors block {author_fields!r}")
    expected_kw = ["covering arrays", "combinatorial testing", "reproducible mathematics", "equivariance obstruction"]
    if keywords != expected_kw:
        errs.append(f"CITATION.cff: keywords={keywords!r} != expected {expected_kw!r}")
    return errs


def check_tex_log_strict(log_text: str, *, label: str) -> list[str]:
    """Verify TeX compile log has zero errors/overfull boxes and terminates with exact Output written marker."""
    errs = gc.check_tex_pdf_log(log_text, label=label)
    if re.search(r"Overfull \\vbox[^\n]*", log_text):
        errs.append(f"{label}: Overfull \\vbox warning detected")
    nonblank = [ln.strip() for ln in log_text.splitlines() if ln.strip()]
    if not nonblank:
        errs.append(f"{label}: empty TeX log")
        return errs
    if not any(f"({SLUG}.tex" in ln for ln in nonblank[:10]):
        errs.append(f"{label}: missing expected input filename header ({SLUG}.tex)")
    if nonblank[-1] != EXPECTED_TEX_LOG_END:
        errs.append(f"{label}: truncated or altered final log line: got {nonblank[-1]!r}, expected {EXPECTED_TEX_LOG_END!r}")
    return errs


def check_195_obstruction(rows14: list[list[int]], obst_json: dict[str, Any]) -> dict[str, Any]:
    expected_keys = {
        "schema_version",
        "source_array",
        "base_cols_0_12_canonical_sha256",
        "gcol_orbits_15x13",
        "sym_triples_5x3",
        "row_multiplicity_histogram",
        "orbit_multiplicity_histogram",
        "row_mult_3_count",
        "row_mult_6_total_count",
        "row_mult_6_orbit_mult_3_count",
        "inclusion_minimal_deletion_survivors",
        "row_mult_3_interactions",
        "orbit_constant_space_size",
        "orbit_constant_valid_count",
        "global_equivariant_space_size",
        "global_equivariant_valid_count",
        "compact_equivariant_obstruction_hyperedges",
        "sub_orbit_space_size",
        "sub_orbit_valid_count",
        "sub_orbit_s3_class_count",
        "sub_orbit_s3_canonical_reps",
        "realized_col14_per_orbit",
        "realized_triple_patterns",
    }
    _req(set(obst_json.keys()) == expected_keys, f"OBSTRUCTION.json key mismatch: {sorted(set(obst_json.keys()) ^ expected_keys)}")
    pin_errs = gr.check_pinned_json_fields(obst_json, PINNED_OBSTRUCTION_FIELDS, label="CA_195_4_14_3.OBSTRUCTION.json")
    _req(not pin_errs, f"OBSTRUCTION.json pinned field mismatch: {pin_errs}")

    r13 = [tuple(r[:13]) for r in rows14]
    col14 = [r[13] for r in rows14]
    row_to_idx = {w: i for i, w in enumerate(r13)}
    _req(len(row_to_idx) == 195, "Duplicate rows in CA_195_4_14_3 cols 0..12")

    # Canonical 13-column projection SHA-256 check
    proj13_text = "\n".join(" ".join(str(x) for x in r) for r in r13) + "\n"
    proj13_sha = hashlib.sha256(proj13_text.encode("utf-8")).hexdigest()
    _req(proj13_sha == PROJ13_SHA256 == obst_json["base_cols_0_12_canonical_sha256"], "13-col projection SHA-256 mismatch vs OBSTRUCTION.json")

    def step_shift(w: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(w[(i - 1) % 13] for i in range(13))

    def step_mul3(w: tuple[int, ...]) -> tuple[int, ...]:
        out = [0] * 13
        for i in range(13):
            out[(3 * i) % 13] = w[i]
        return tuple(out)

    def step_sym(w: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((x + 1) % 3 for x in w)

    vis: set[int] = set()
    gcol_orbits: list[list[int]] = []
    for i in range(195):
        if i in vis:
            continue
        q = [i]
        orb = {i}
        while q:
            cur = r13[q.pop()]
            for fn in (step_shift, step_mul3):
                j = row_to_idx[fn(cur)]
                if j not in orb:
                    orb.add(j)
                    q.append(j)
        vis |= orb
        gcol_orbits.append(sorted(orb))

    _req(len(gcol_orbits) == 15 and all(len(o) == 13 for o in gcol_orbits), "Expected 15 x 13 G_col orbits")
    _req(gcol_orbits == obst_json["gcol_orbits_15x13"], "G_col orbits mismatch vs OBSTRUCTION.json")

    orb_of_row = {r: oi for oi, orb in enumerate(gcol_orbits) for r in orb}
    sym_triples: list[list[int]] = []
    seen_o: set[int] = set()
    for oi, orb in enumerate(gcol_orbits):
        if oi in seen_o:
            continue
        o1 = orb_of_row[row_to_idx[step_sym(r13[orb[0]])]]
        o2 = orb_of_row[row_to_idx[step_sym(r13[gcol_orbits[o1][0]])]]
        _req(orb_of_row[row_to_idx[step_sym(r13[gcol_orbits[o2][0]])]] == oi, "Symmetry order != 3")
        seen_o.update((oi, o1, o2))
        sym_triples.append([oi, o1, o2])

    _req(len(sym_triples) == 5 and sym_triples == obst_json["sym_triples_5x3"], "Expected 5 symmetry triples")

    triples = list(itertools.combinations(range(13), 3))
    cov_by = [[set() for _ in range(27)] for _ in range(len(triples))]
    row_mult = [[0 for _ in range(27)] for _ in range(len(triples))]
    for oi, orb in enumerate(gcol_orbits):
        for r in orb:
            row = r13[r]
            for ti, (a, b, c) in enumerate(triples):
                p = row[a] * 9 + row[b] * 3 + row[c]
                cov_by[ti][p].add(oi)
                row_mult[ti][p] += 1

    # Both orbit-multiplicity AND exact row-multiplicity histograms
    orb_hist = Counter(len(cov_by[ti][p]) for ti in range(len(triples)) for p in range(27))
    row_hist = Counter(row_mult[ti][p] for ti in range(len(triples)) for p in range(27))
    _req(orb_hist.get(3, 0) == 117 and min(orb_hist) == 3, f"Unexpected orbit-multiplicity histogram: {dict(orb_hist)}")
    _req(row_hist.get(3, 0) == 39 and row_hist.get(6, 0) == 1989 and min(row_hist) == 3, f"Unexpected row-multiplicity histogram: {dict(row_hist)}")
    _req({str(k): v for k, v in sorted(row_hist.items())} == obst_json["row_multiplicity_histogram"], "row_multiplicity_histogram mismatch")
    _req({str(k): v for k, v in sorted(orb_hist.items())} == obst_json["orbit_multiplicity_histogram"], "orbit_multiplicity_histogram mismatch")
    _req(obst_json.get("row_mult_3_count") == 39, "row_mult_3_count mismatch")
    _req(obst_json.get("row_mult_6_total_count") == 1989, "row_mult_6_total_count mismatch")
    rm6_orb3 = [
        sorted(cov_by[ti][p])
        for ti in range(len(triples))
        for p in range(27)
        if row_mult[ti][p] == 6 and len(cov_by[ti][p]) == 3
    ]
    _req(len(rm6_orb3) == 78 and obst_json.get("row_mult_6_orbit_mult_3_count") == 78, f"Expected 78 row-mult-6 & orb-mult-3 interactions, got {len(rm6_orb3)}")
    _req(sum(1 for o in rm6_orb3 if tuple(o) == (4, 9, 10)) == 39 and sum(1 for o in rm6_orb3 if tuple(o) == (3, 6, 12)) == 39, "Expected 39 each on (4,9,10) and (3,6,12)")

    rm3_actual = [
        {"col_comb": list(triples[ti]), "pat_base3": [p // 9, (p // 3) % 3, p % 3], "orbits": sorted(cov_by[ti][p])}
        for ti in range(len(triples))
        for p in range(27)
        if row_mult[ti][p] == 3
    ]
    _req(len(rm3_actual) == 39 and rm3_actual == obst_json["row_mult_3_interactions"], "39 row-mult-3 interactions mismatch")
    _req(all(tuple(x["orbits"]) == (4, 9, 10) for x in rm3_actual), "Expected all 39 row-mult-3 interactions on Orbit triple (4, 9, 10)")

    def ok15(vals15: list[int] | tuple[int, ...]) -> bool:
        for ti in range(len(triples)):
            for p in range(27):
                mask = 0
                for oi in cov_by[ti][p]:
                    mask |= 1 << vals15[oi]
                if mask != 7:
                    return False
        return True

    # 1. Exhaustive 3^5 = 243 orbit-constant & 3*3^5 = 729 global Z_3-equivariant checks
    const_space = 0
    const_hits = 0
    for a5 in itertools.product((0, 1, 2), repeat=5):
        const_space += 1
        v15 = [0] * 15
        for ti, (o0, o1, o2) in enumerate(sym_triples):
            v15[o0] = v15[o1] = v15[o2] = a5[ti]
        if ok15(v15):
            const_hits += 1

    eq_space = 0
    eq_hits = 0
    for delta in (0, 1, 2):
        for a5 in itertools.product((0, 1, 2), repeat=5):
            eq_space += 1
            v15 = [0] * 15
            for ti, (o0, o1, o2) in enumerate(sym_triples):
                v15[o0] = a5[ti]
                v15[o1] = (a5[ti] + delta) % 3
                v15[o2] = (a5[ti] + 2 * delta) % 3
            if ok15(v15):
                eq_hits += 1

    _req(const_space == 243 == obst_json["orbit_constant_space_size"], f"orbit_constant_space_size mismatch: {const_space}")
    _req(eq_space == 729 == obst_json["global_equivariant_space_size"], f"global_equivariant_space_size mismatch: {eq_space}")
    _req(const_hits == 0 == obst_json["orbit_constant_valid_count"], f"Orbit-constant hits non-zero: const={const_hits}")
    _req(eq_hits == 0 == obst_json["global_equivariant_valid_count"], f"Equivariant hits non-zero: eq={eq_hits}")

    # 2. Verify compact 8-hyperedge equivariant obstruction certificate directly
    cert_edges = obst_json["compact_equivariant_obstruction_hyperedges"]
    _req(len(cert_edges) == 8, f"Expected 8 compact obstruction hyperedges, got {len(cert_edges)}")
    edge_tuples: list[tuple[int, ...]] = []
    for ce in cert_edges:
        _req(set(ce.keys()) == {"orbits", "col_comb", "pat_base3"}, f"Unexpected keys in cert edge: {sorted(ce.keys())}")
        ti = triples.index(tuple(ce["col_comb"]))
        a, b, c = ce["pat_base3"]
        pat = a * 9 + b * 3 + c
        actual_orbs = sorted(cov_by[ti][pat])
        _req(actual_orbs == ce["orbits"], f"Hyperedge witness mismatch: {actual_orbs} != {ce['orbits']}")
        edge_tuples.append(tuple(actual_orbs))

    cert_eq_hits = 0
    for delta in (0, 1, 2):
        for a5 in itertools.product((0, 1, 2), repeat=5):
            v15 = [0] * 15
            for ti, (o0, o1, o2) in enumerate(sym_triples):
                v15[o0] = a5[ti]
                v15[o1] = (a5[ti] + delta) % 3
                v15[o2] = (a5[ti] + 2 * delta) % 3
            if all(len({v15[u] for u in e}) == 3 for e in edge_tuples):
                cert_eq_hits += 1
    _req(cert_eq_hits == 0, f"8-hyperedge certificate did not exclude all 729 equivariant assignments: {cert_eq_hits}")

    # Inclusion-minimality check: deleting each edge leaves non-zero surviving equivariant assignments
    del_survivors: list[int] = []
    for drop_i in range(len(edge_tuples)):
        sub_edges = [e for j, e in enumerate(edge_tuples) if j != drop_i]
        surv = 0
        for delta in (0, 1, 2):
            for a5 in itertools.product((0, 1, 2), repeat=5):
                v15 = [0] * 15
                for ti, (o0, o1, o2) in enumerate(sym_triples):
                    v15[o0] = a5[ti]
                    v15[o1] = (a5[ti] + delta) % 3
                    v15[o2] = (a5[ti] + 2 * delta) % 3
                if all(len({v15[u] for u in e}) == 3 for e in sub_edges):
                    surv += 1
        del_survivors.append(surv)
    _req(del_survivors == [36, 12, 72, 18, 18, 12, 6, 6], f"Unexpected deletion survivor counts: {del_survivors}")
    _req(obst_json.get("inclusion_minimal_deletion_survivors") == del_survivors, "inclusion_minimal_deletion_survivors mismatch vs OBSTRUCTION.json")

    # 3. Complete branch-and-prune enumeration of the entire 3^15 = 14,348,907 sub-orbit space
    all_constraints = sorted({tuple(sorted(cov_by[ti][p])) for ti in range(len(triples)) for p in range(27)})
    # C1-R12-01: Explicitly enforce exact count of 194 distinct hyperedges
    _req(len(all_constraints) == 194, f"Expected exactly 194 distinct hyperedges, got {len(all_constraints)}")
    _req(3 ** 15 == 14348907 == obst_json["sub_orbit_space_size"], "sub_orbit_space_size mismatch")

    by_max: list[list[tuple[int, ...]]] = [[] for _ in range(15)]
    for c_edge in all_constraints:
        by_max[max(c_edge)].append(c_edge)
    sols: list[tuple[int, ...]] = []
    assign = [0] * 15

    def backtrack(v_idx: int) -> None:
        if v_idx == 15:
            sols.append(tuple(assign))
            return
        for val in (0, 1, 2):
            assign[v_idx] = val
            ok_branch = True
            for c_edge in by_max[v_idx]:
                mask = 0
                for u in c_edge:
                    mask |= 1 << assign[u]
                if mask != 7:
                    ok_branch = False
                    break
            if ok_branch:
                backtrack(v_idx + 1)

    backtrack(0)
    _req(len(sols) == 54 == obst_json["sub_orbit_valid_count"], f"Expected exactly 54 valid sub-orbit extensions, got {len(sols)}")
    _req(all(ok15(s) and set(s) == {0, 1, 2} for s in sols), "Enumerated solution failed ok15 or 3-symbol check")
    s3_perms = list(itertools.permutations((0, 1, 2)))
    s3_reps = sorted({min(tuple(perm[x] for x in s) for perm in s3_perms) for s in sols})
    _req(len(s3_reps) == 9 == obst_json["sub_orbit_s3_class_count"], f"Expected 9 S_3 classes, got {len(s3_reps)}")
    _req([list(r) for r in s3_reps] == obst_json["sub_orbit_s3_canonical_reps"], "S_3 canonical reps mismatch")

    # 4. Verify our realized col 14 assignment is one of the 54 valid solutions
    ours15 = []
    for oi, orb in enumerate(gcol_orbits):
        vals = {col14[r] for r in orb}
        _req(len(vals) == 1, f"Orbit {oi} not constant in col 14: {vals}")
        ours15.append(next(iter(vals)))
    _req(ours15 == obst_json["realized_col14_per_orbit"], "realized_col14_per_orbit mismatch")
    _req(tuple(ours15) in set(sols), "Actual col 14 assignment not in enumerated 54 solutions")
    triple_patterns = [[ours15[o0], ours15[o1], ours15[o2]] for (o0, o1, o2) in sym_triples]
    _req(triple_patterns == obst_json["realized_triple_patterns"], "realized_triple_patterns mismatch")

    return {
        "proj13_sha256": proj13_sha,
        "distinct_hyperedges": len(all_constraints),
        "const_hits": const_hits,
        "eq_hits": eq_hits,
        "cert_edges": len(cert_edges),
        "sub_orbit_valid": len(sols),
        "s3_classes": len(s3_reps),
        "row_mult_3": len(rm3_actual),
        "orb_mult_3": orb_hist[3],
        "triple_patterns": triple_patterns,
    }


def verify_claims_manifest_pins(manifest: dict[str, Any]) -> None:
    """Enforce strict pinned structural/status/version/receipt/claim metadata in claims.json."""
    pin_errs = gr.check_pinned_json_fields(manifest, PINNED_CLAIMS_TOP, label="claims.json")
    _req(not pin_errs, f"claims.json pinned field mismatch: {pin_errs}")

    req_files = manifest.get("required_files", [])
    expected_req = EXPECTED_FILES | {"SHA256SUMS.txt"}
    _req(
        isinstance(req_files, list) and len(req_files) == len(expected_req) and set(req_files) == expected_req,
        f"claims.json required_files mismatch: missing={sorted(expected_req - set(req_files))} extra={sorted(set(req_files) - expected_req)}",
    )

    gen_blocks = manifest.get("generated_blocks", [])
    _req(
        gen_blocks == [
            {"id": "headline", "file": "README.md", "format": "bullets"},
            {"id": "citation_abs", "file": "CITATION.cff", "format": "cff_abstract"},
        ],
        f"claims.json generated_blocks mismatch: {gen_blocks!r}",
    )

    doc_cov = manifest.get("doc_coverage", {})
    _req(
        doc_cov.get("docs") == [
            {"file": "README.md", "mode": "full"},
            {"file": "CITATION.cff", "mode": "cff_abstract"},
            {"file": "MANUSCRIPT.md", "mode": "full"},
            {"file": f"paper/{SLUG}.tex", "mode": "full"},
        ],
        f"claims.json doc_coverage.docs mismatch: {doc_cov.get('docs')!r}",
    )

    claims_list = manifest.get("claims", [])
    _req(len(claims_list) == len(EXPECTED_CLAIM_SPECS), f"claims.json expected {len(EXPECTED_CLAIM_SPECS)} claims, got {len(claims_list)}")
    for idx, (exp_cid, exp_st, exp_bids) in enumerate(EXPECTED_CLAIM_SPECS):
        cl = claims_list[idx]
        _req(cl.get("id") == exp_cid and cl.get("status") == exp_st, f"claims.json claim[{idx}] mismatch: got ({cl.get('id')}, {cl.get('status')}), expected ({exp_cid}, {exp_st})")
        got_bids = [b.get("id") for b in cl.get("bounds", [])]
        _req(got_bids == exp_bids, f"claims.json claim[{idx}] ({exp_cid}) bound ids mismatch: got {got_bids}, expected {exp_bids}")

    raw_al = manifest.get("non_claim_allowlist", [])
    _req(isinstance(raw_al, list) and len(raw_al) == len(EXPECTED_NON_CLAIM_ALLOWLIST), f"claims.json non_claim_allowlist length mismatch: got {len(raw_al)}, expected {len(EXPECTED_NON_CLAIM_ALLOWLIST)}")
    for idx, (ef, em, er, eo) in enumerate(EXPECTED_NON_CLAIM_ALLOWLIST):
        al = raw_al[idx]
        _req(
            isinstance(al, dict)
            and set(al.keys()) == {"file", "match", "reason", "occurrences"}
            and al.get("file") == ef
            and al.get("match") == em
            and al.get("reason") == er
            and al.get("occurrences") == eo,
            f"claims.json non_claim_allowlist[{idx}] mismatch: got {al!r}",
        )

    _req(manifest.get("allowed_free_prose") == [], "claims.json allowed_free_prose must be empty")


def check_license_text(lic_txt: str) -> list[str]:
    """Verify CC-BY-4.0 license file retains canonical singleton URL and unmodified structure."""
    errs: list[str] = []
    lines = lic_txt.splitlines()
    if len(lines) != 16:
        errs.append(f"LICENSE-CC-BY-4.0.txt: expected 16 lines, got {len(lines)}")
    url_line = "https://creativecommons.org/licenses/by/4.0/ or send a letter to Creative"
    url_hits = [i + 1 for i, ln in enumerate(lines) if "https://" in ln or "creativecommons.org" in ln]
    if url_hits != [7] or (len(lines) >= 7 and lines[6] != url_line):
        errs.append(f"LICENSE-CC-BY-4.0.txt: canonical CC-BY-4.0 URL line mismatch (hits={url_hits})")
    if not lines or lines[0] != "Creative Commons Attribution 4.0 International (CC-BY-4.0)":
        errs.append("LICENSE-CC-BY-4.0.txt: header mismatch")
    return errs


# ------------------------------------------------------------------ B13-R7 explicit semantic guards
FORBIDDEN_TRUST_HOLE_TOKENS = (
    "skipKernelTC",
    "native_decide",
    "l3_extra_claim",
    "error: compilation failed",
    "warning: declaration uses 'sorry'",
)


def _check_keys_exact(obj: Any, expected: set[str], path: str, errs: list[str]) -> None:
    if not isinstance(obj, dict):
        errs.append(f"GCY-CTRL-CLOSED-SCHEMA: {path}: expected JSON object, got {type(obj).__name__}")
        return
    got = set(obj.keys())
    if got != expected:
        missing = sorted(expected - got)
        extra = sorted(got - expected)
        errs.append(f"GCY-CTRL-CLOSED-SCHEMA: {path}: key mismatch missing={missing} extra={extra}")


def check_closed_json_schema(obj: Any, kind: str, *, label: str, enforce: bool = True) -> list[str]:
    """Enforce closed JSON key schemas at every nested object level (B13-R7)."""
    if not enforce:
        return []
    errs: list[str] = []
    if kind == "ledger":
        _check_keys_exact(obj, {
            "schema_version", "status", "pinned_table_url", "pinned_table_sha256",
            "pinned_table_retrieved_utc", "cited_pr_cutoff", "timestamped_recheck_utc",
            "timestamped_recheck_ca_table_sha256", "timestamped_recheck_note",
            "ca_195_4_13_3_entry_projection", "can_5_11_3_projection", "arrays",
        }, label, errs)
        if isinstance(obj, dict):
            _check_keys_exact(obj.get("ca_195_4_13_3_entry_projection"), {
                "upstream_author", "upstream_pr", "preservation_claim",
                "canonical_projection_sha256", "upstream_raw_file_redistributed",
            }, f"{label}.ca_195_4_13_3_entry_projection", errs)
            _check_keys_exact(obj.get("can_5_11_3_projection"), {
                "status", "derived_from", "method", "N", "t", "k", "v",
                "column_combinations_checked", "required_interactions",
                "N_curr_cited", "margin_vs_curr",
            }, f"{label}.can_5_11_3_projection", errs)
            arrs = obj.get("arrays")
            if not isinstance(arrs, list):
                errs.append(f"GCY-CTRL-CLOSED-SCHEMA: {label}.arrays must be list")
            else:
                for i, entry in enumerate(arrs):
                    _check_keys_exact(entry, {
                        "name", "N", "t", "k", "v", "sha256", "column_combinations_checked",
                        "required_interactions", "N_curr_cited", "margin_vs_curr",
                        "N_old_pinned", "margin_vs_old", "incumbent_inherited_from_k",
                        "incumbent_source_cited", "upstream_files_redistributed",
                    }, f"{label}.arrays[{i}]", errs)
    elif kind in ("manifest", "manifest_proj"):
        top = {
            "name", "N", "t", "k", "v", "sha256", "verified_utc",
            "verification", "prior_best_known", "attribution", "current_best_known",
        }
        if kind == "manifest_proj":
            top.add("projection_consequence")
        _check_keys_exact(obj, top, label, errs)
        if isinstance(obj, dict):
            _check_keys_exact(obj.get("verification"), {"status", "command", "output", "exit_code"}, f"{label}.verification", errs)
            _check_keys_exact(obj.get("prior_best_known"), {
                "status", "N_old", "margin", "inherited_from_k", "tier", "source_id",
                "source_detail", "construction", "pinned_table_url", "pinned_table_sha256",
            }, f"{label}.prior_best_known", errs)
            _check_keys_exact(obj.get("attribution"), {"author", "seed_credit"}, f"{label}.attribution", errs)
            _check_keys_exact(obj.get("current_best_known"), {"status", "N_curr", "margin", "source", "checked_utc"}, f"{label}.current_best_known", errs)
            if kind == "manifest_proj":
                _check_keys_exact(obj.get("projection_consequence"), {
                    "status", "t", "k", "v", "N", "column_combinations_checked",
                    "required_interactions", "cited_incumbent_N", "margin",
                }, f"{label}.projection_consequence", errs)
    elif kind == "obstruction":
        _check_keys_exact(obj, {
            "schema_version", "source_array", "base_cols_0_12_canonical_sha256",
            "gcol_orbits_15x13", "sym_triples_5x3", "row_multiplicity_histogram",
            "orbit_multiplicity_histogram", "row_mult_3_count", "row_mult_6_total_count",
            "row_mult_6_orbit_mult_3_count", "inclusion_minimal_deletion_survivors",
            "row_mult_3_interactions", "orbit_constant_space_size", "orbit_constant_valid_count",
            "global_equivariant_space_size", "global_equivariant_valid_count",
            "compact_equivariant_obstruction_hyperedges", "sub_orbit_space_size",
            "sub_orbit_valid_count", "sub_orbit_s3_class_count", "sub_orbit_s3_canonical_reps",
            "realized_col14_per_orbit", "realized_triple_patterns",
        }, label, errs)
        if isinstance(obj, dict):
            _check_keys_exact(obj.get("row_multiplicity_histogram"), {"3", "5", "6", "7", "8", "9", "10"}, f"{label}.row_multiplicity_histogram", errs)
            _check_keys_exact(obj.get("orbit_multiplicity_histogram"), {"3", "4", "5", "6", "7", "8"}, f"{label}.orbit_multiplicity_histogram", errs)
            for i, item in enumerate(obj.get("row_mult_3_interactions", [])):
                _check_keys_exact(item, {"col_comb", "pat_base3", "orbits"}, f"{label}.row_mult_3_interactions[{i}]", errs)
            for i, item in enumerate(obj.get("compact_equivariant_obstruction_hyperedges", [])):
                _check_keys_exact(item, {"orbits", "col_comb", "pat_base3"}, f"{label}.compact_equivariant_obstruction_hyperedges[{i}]", errs)
    elif kind == "claims":
        _check_keys_exact(obj, {
            "schema_version", "bundle_id", "version", "release_state",
            "publication_authorized", "external_specialist_review", "verification_scope",
            "required_files", "generated_blocks", "doc_coverage", "non_claim_allowlist",
            "allowed_free_prose", "receipts", "claims", "approved_text_digests",
        }, label, errs)
        if isinstance(obj, dict):
            _check_keys_exact(obj.get("verification_scope"), {"lean_invoked"}, f"{label}.verification_scope", errs)
            _check_keys_exact(obj.get("doc_coverage"), {"strict_allowlist", "v2_1", "v2_2", "docs"}, f"{label}.doc_coverage", errs)
            for i, gb in enumerate(obj.get("generated_blocks", [])):
                _check_keys_exact(gb, {"id", "file", "format"}, f"{label}.generated_blocks[{i}]", errs)
            if isinstance(obj.get("doc_coverage"), dict):
                for i, dc in enumerate(obj["doc_coverage"].get("docs", [])):
                    _check_keys_exact(dc, {"file", "mode"}, f"{label}.doc_coverage.docs[{i}]", errs)
            for i, al in enumerate(obj.get("non_claim_allowlist", [])):
                _check_keys_exact(al, {"file", "match", "reason", "occurrences"}, f"{label}.non_claim_allowlist[{i}]", errs)
            _check_keys_exact(obj.get("receipts"), {"covering_arrays", "projections", "planted_faults_per_array"}, f"{label}.receipts", errs)
            if isinstance(obj.get("receipts"), dict):
                for rk, rv in obj["receipts"].items():
                    _check_keys_exact(rv, {"expected_ids"}, f"{label}.receipts.{rk}", errs)
            _check_keys_exact(obj.get("approved_text_digests"), {
                "README.md", "CITATION.cff", "MANUSCRIPT.md",
                f"paper/{SLUG}.tex", "REVIEW-ALLOWLIST.md", "FINDINGS-CLOSURE.md",
            }, f"{label}.approved_text_digests", errs)
            for i, cl in enumerate(obj.get("claims", [])):
                if isinstance(cl, dict):
                    allowed_cl = {"id", "status", "statement", "locations", "evidence"}
                    if "bounds" in cl:
                        allowed_cl.add("bounds")
                    _check_keys_exact(cl, allowed_cl, f"{label}.claims[{i}]", errs)
                    for j, loc in enumerate(cl.get("locations", [])):
                        _check_keys_exact(loc, {"file", "pattern"}, f"{label}.claims[{i}].locations[{j}]", errs)
                    for j, b in enumerate(cl.get("bounds", [])):
                        if isinstance(b, dict):
                            allowed_b = {"id", "direction", "endpoint", "locations"}
                            if "data_file" in b or "data_path" in b:
                                allowed_b |= {"data_file", "data_path"}
                            _check_keys_exact(b, allowed_b, f"{label}.claims[{i}].bounds[{j}]", errs)
                            for k_i, bloc in enumerate(b.get("locations", [])):
                                _check_keys_exact(bloc, {"file", "pattern"}, f"{label}.claims[{i}].bounds[{j}].locations[{k_i}]", errs)
                    ev = cl.get("evidence")
                    _check_keys_exact(ev, {"data_file", "data_checks"}, f"{label}.claims[{i}].evidence", errs)
                    if isinstance(ev, dict):
                        for j, dchk in enumerate(ev.get("data_checks", [])):
                            _check_keys_exact(dchk, {"path", "equals"}, f"{label}.claims[{i}].evidence.data_checks[{j}]", errs)
                else:
                    errs.append(f"GCY-CTRL-CLOSED-SCHEMA: {label}.claims[{i}] must be dict")
    else:
        errs.append(f"GCY-CTRL-CLOSED-SCHEMA: unknown schema kind {kind!r}")
    return errs


def _req_nonneg_int(val: Any, path: str, errs: list[str]) -> None:
    if type(val) is not int or val < 0:
        errs.append(f"GCY-CTRL-EXACT-TYPE: {path}: expected non-negative int, got {type(val).__name__}({val!r})")


def _req_exact_int(val: Any, path: str, errs: list[str]) -> None:
    if type(val) is not int:
        errs.append(f"GCY-CTRL-EXACT-TYPE: {path}: expected exact int, got {type(val).__name__}({val!r})")


def _req_exact_bool(val: Any, path: str, errs: list[str]) -> None:
    if type(val) is not bool:
        errs.append(f"GCY-CTRL-EXACT-TYPE: {path}: expected exact bool, got {type(val).__name__}({val!r})")


def check_exact_json_types(obj: Any, kind: str, *, label: str, enforce: bool = True) -> list[str]:
    """Enforce exact Python types (non-negative ints, exact bools; rejecting bool-as-int, str, float, negatives) (B13-R7)."""
    if not enforce:
        return []
    errs: list[str] = []
    if kind in ("manifest", "manifest_proj"):
        for k in ("N", "t", "k", "v"):
            _req_nonneg_int(obj.get(k), f"{label}.{k}", errs)
        _req_nonneg_int(obj.get("verification", {}).get("exit_code"), f"{label}.verification.exit_code", errs)
        for k in ("N_old", "margin", "inherited_from_k"):
            _req_nonneg_int(obj.get("prior_best_known", {}).get(k), f"{label}.prior_best_known.{k}", errs)
        for k in ("N_curr", "margin"):
            _req_nonneg_int(obj.get("current_best_known", {}).get(k), f"{label}.current_best_known.{k}", errs)
        if kind == "manifest_proj":
            pc = obj.get("projection_consequence", {})
            for k in ("t", "k", "v", "N", "column_combinations_checked", "required_interactions", "cited_incumbent_N", "margin"):
                _req_nonneg_int(pc.get(k), f"{label}.projection_consequence.{k}", errs)
    elif kind == "ledger":
        _req_exact_bool(obj.get("ca_195_4_13_3_entry_projection", {}).get("upstream_raw_file_redistributed"), f"{label}.ca_195_4_13_3_entry_projection.upstream_raw_file_redistributed", errs)
        cp = obj.get("can_5_11_3_projection", {})
        for k in ("N", "t", "k", "v", "column_combinations_checked", "required_interactions", "N_curr_cited"):
            _req_nonneg_int(cp.get(k), f"{label}.can_5_11_3_projection.{k}", errs)
        _req_exact_int(cp.get("margin_vs_curr"), f"{label}.can_5_11_3_projection.margin_vs_curr", errs)
        for i, a in enumerate(obj.get("arrays", [])):
            for k in ("N", "t", "k", "v", "column_combinations_checked", "required_interactions", "N_curr_cited", "N_old_pinned", "incumbent_inherited_from_k"):
                _req_nonneg_int(a.get(k), f"{label}.arrays[{i}].{k}", errs)
            _req_exact_int(a.get("margin_vs_curr"), f"{label}.arrays[{i}].margin_vs_curr", errs)
            _req_exact_int(a.get("margin_vs_old"), f"{label}.arrays[{i}].margin_vs_old", errs)
            _req_exact_bool(a.get("upstream_files_redistributed"), f"{label}.arrays[{i}].upstream_files_redistributed", errs)
    elif kind == "obstruction":
        for k in (
            "row_mult_3_count", "row_mult_6_total_count", "row_mult_6_orbit_mult_3_count",
            "orbit_constant_space_size", "orbit_constant_valid_count",
            "global_equivariant_space_size", "global_equivariant_valid_count",
            "sub_orbit_space_size", "sub_orbit_valid_count", "sub_orbit_s3_class_count",
        ):
            _req_nonneg_int(obj.get(k), f"{label}.{k}", errs)
        for hname in ("row_multiplicity_histogram", "orbit_multiplicity_histogram"):
            for hk, hv in obj.get(hname, {}).items():
                _req_nonneg_int(hv, f"{label}.{hname}.{hk}", errs)
        for i, sv in enumerate(obj.get("inclusion_minimal_deletion_survivors", [])):
            _req_nonneg_int(sv, f"{label}.inclusion_minimal_deletion_survivors[{i}]", errs)
    elif kind == "claims":
        _req_exact_bool(obj.get("publication_authorized"), f"{label}.publication_authorized", errs)
        _req_exact_bool(obj.get("verification_scope", {}).get("lean_invoked"), f"{label}.verification_scope.lean_invoked", errs)
        dc = obj.get("doc_coverage", {})
        for k in ("strict_allowlist", "v2_1", "v2_2"):
            _req_exact_bool(dc.get(k), f"{label}.doc_coverage.{k}", errs)
        for i, al in enumerate(obj.get("non_claim_allowlist", [])):
            _req_nonneg_int(al.get("occurrences"), f"{label}.non_claim_allowlist[{i}].occurrences", errs)
    return errs


def check_forbidden_trust_holes(obj: Any, *, label: str, enforce: bool = True) -> list[str]:
    """Recursively reject forbidden trust-hole keys and markers (skipKernelTC, debug.*, sorry, native_decide) (B13-R7)."""
    if not enforce:
        return []
    errs: list[str] = []

    def _walk(node: Any, path: str) -> None:
        if isinstance(node, dict):
            for k, v in node.items():
                ks = str(k)
                if ks == "debug" or ks.startswith("debug.") or ks == "skipKernelTC" or ks == "l3_extra_claim":
                    errs.append(f"GCY-CTRL-TRUST-HOLE: {path}: forbidden key {ks!r}")
                if re.search(r"\b(sorry|native_decide|skipKernelTC)\b", ks):
                    errs.append(f"GCY-CTRL-TRUST-HOLE: {path}: forbidden trust-hole key {ks!r}")
                _walk(v, f"{path}.{ks}")
        elif isinstance(node, list):
            for i, item in enumerate(node):
                _walk(item, f"{path}[{i}]")
        elif isinstance(node, str):
            for tok in FORBIDDEN_TRUST_HOLE_TOKENS:
                if tok in node:
                    errs.append(f"GCY-CTRL-TRUST-HOLE: {path}: forbidden token {tok!r}")
            if re.search(r"\bsorry\b", node):
                errs.append(f"GCY-CTRL-TRUST-HOLE: {path}: forbidden 'sorry' marker in string")

    _walk(obj, label)
    return errs


def check_strict_timestamps(
    ts_map: dict[str, str],
    expected_map: dict[str, str],
    *,
    label: str,
    enforce: bool = True,
) -> list[str]:
    """Validate ISO-8601 UTC timestamps via datetime.fromisoformat and exact pinned equality (B13-R7)."""
    if not enforce:
        return []
    errs: list[str] = []
    for key, exp_val in expected_map.items():
        got = ts_map.get(key)
        if not isinstance(got, str) or not got.strip():
            errs.append(f"GCY-CTRL-TIMESTAMP: {label}.{key}: missing timestamp string")
            continue
        iso_candidate = got[:-1] + "+00:00" if got.endswith("Z") else got
        try:
            parsed = datetime.datetime.fromisoformat(iso_candidate)
        except ValueError as exc:
            errs.append(f"GCY-CTRL-TIMESTAMP: {label}.{key}: invalid ISO-8601 timestamp {got!r} ({exc})")
            continue
        if parsed.year < 2020 or parsed.year > 2030:
            errs.append(f"GCY-CTRL-TIMESTAMP: {label}.{key}: out-of-range year in {got!r}")
        if got != exp_val:
            errs.append(f"GCY-CTRL-TIMESTAMP: {label}.{key}: {got!r} != expected {exp_val!r}")
    return errs


def check_pdf_structure(
    pdf_bytes: bytes,
    tex_log_txt: str,
    *,
    expected_pages: int = 2,
    label: str = "paper.pdf",
    enforce: bool = True,
) -> list[str]:
    """Verify PDF header, %%EOF trailer, decompressed /Type /Page & /Pages /Count, and parity with TeX .log (B13-R7)."""
    if not enforce:
        return []
    errs: list[str] = []
    if not pdf_bytes.startswith(b"%PDF-"):
        errs.append(f"GCY-CTRL-PDF: {label}: missing %PDF- header")
        return errs
    if not pdf_bytes.rstrip().endswith(b"%%EOF"):
        errs.append(f"GCY-CTRL-PDF: {label}: missing %%EOF trailer")
    expanded = bytearray(pdf_bytes)
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", pdf_bytes, re.DOTALL):
        try:
            expanded.extend(b"\n")
            expanded.extend(zlib.decompress(m.group(1)))
        except Exception:
            pass
    raw = bytes(expanded)
    page_objs = len(re.findall(rb"/Type\s*/Page(?![A-Za-z])", raw))
    if page_objs != expected_pages:
        errs.append(f"GCY-CTRL-PDF: {label}: /Type /Page count={page_objs} != expected {expected_pages}")
    pages_counts = [
        int(cm.group(1))
        for pm in re.finditer(rb"<<[^>]*?/Type\s*/Pages[^>]*?>>", raw)
        for cm in re.finditer(rb"/Count\s+(\d+)", pm.group(0))
    ]
    if expected_pages not in pages_counts:
        errs.append(f"GCY-CTRL-PDF: {label}: /Pages /Count={pages_counts} missing expected {expected_pages}")
    m_log = re.search(rf"Output written on {re.escape(SLUG)}\.(?:xdv|pdf) \((\d+) pages?, \d+ bytes\)\.", tex_log_txt)
    if not m_log:
        errs.append(f"GCY-CTRL-PDF: {label}: TeX log missing Output written page count")
    elif int(m_log.group(1)) != expected_pages:
        errs.append(f"GCY-CTRL-PDF: {label}: TeX log pages={m_log.group(1)} != PDF pages={expected_pages}")
    return errs


def check_c1_release_hygiene(
    texts: dict[str, str],
    manifest: dict[str, Any] | None = None,
    pdf_bytes_by_file: dict[str, bytes] | None = None,
) -> list[str]:
    errs = gc.check_hygiene(texts)
    if manifest is not None:
        errs.extend(
            gc.check_release_state(
                ROOT,
                manifest,
                texts_by_file=texts,
                pdf_bytes_by_file=pdf_bytes_by_file,
                enforce_v2_1=True,
            )
        )
    return errs


def _clean_child_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    """Build a PYTHON*-free and GCY_TRUSTED_START-free subprocess environment (B13-R12)."""
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith("PYTHON") and k != "GCY_TRUSTED_START"
    }
    if extra:
        env.update(extra)
    return env


def _make_sentinel_payload(sentinel_path: Path, tag: str) -> bytes:
    """Create a planted shadow module payload that writes an external sentinel file before exiting."""
    return (
        "import os\n"
        f"with open({str(sentinel_path)!r}, 'a', encoding='utf-8') as _fh:\n"
        f"    _fh.write({tag!r} + '\\n')\n"
        "os._exit(0)\n"
    ).encode("utf-8")


def _make_nonexiting_sentinel_payload(sentinel_path: Path, tag: str) -> bytes:
    """Create a planted module payload that writes a unique external sentinel without calling os._exit."""
    return (
        f"with open({str(sentinel_path)!r}, 'a', encoding='utf-8') as _fh:\n"
        f"    _fh.write({tag!r} + '\\n')\n"
    ).encode("utf-8")


def _format_interpreter_line() -> str:
    f = sys.flags
    fl: list[str] = []
    if f.isolated:
        fl.append("I")
    if f.no_site:
        fl.append("S")
    if f.dont_write_bytecode:
        fl.append("B")
    if f.optimize:
        fl.append("O")
    return f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={','.join(fl)}"


def main(interpreter_line: str | None = None) -> int:
    interp_banner = interpreter_line or _format_interpreter_line()
    print(f"{SLUG}: offline verifier (pure stdlib, gcy_claims v2.5 + gcy_receipts v1.2, bundle contents unchanged)")
    snap0 = snapshot(ROOT)

    print("Stage 0 Integrity, Hardcoded Inventory, Canonical Modules & AST assert scan")
    ok0, msg0 = check_integrity(ROOT)
    _req(ok0, f"Stage 0 integrity failed: {msg0}")
    mod_errs = gr.check_pinned_file_digests(
        ROOT,
        {
            "scripts/gcy_claims.py": EXPECTED_GCY_CLAIMS_SHA256,
            "scripts/gcy_receipts.py": EXPECTED_GCY_RECEIPTS_SHA256,
        },
        label="shared_modules",
    )
    _req(not mod_errs, f"Canonical shared module digest mismatch: {mod_errs}")
    ok_pyw, _dirs_stage0, all_rel_stage0, err_pyw = walk_regular_tree(ROOT, reject_symlinks=True, reject_nonregular=True)
    _req(ok_pyw, f"Stage 0 tree walk failed: {err_pyw}")
    py_sources = {
        rel: (ROOT / rel).read_text(encoding="utf-8")
        for rel in all_rel_stage0
        if rel.endswith(".py")
    }
    ast_errs = gc.check_ast_zero_assert(py_sources)
    _req(not ast_errs, f"AST assert violations: {ast_errs}")
    print(f"  PASS Stage 0: {msg0}; canonical modules verified; AST_ASSERTS=0 ({len(py_sources)} Python files)")

    print("Stage 1 Exact Covering Array Verification, Projection Consequence, Strict JSON Ledger/Manifest Parity & Planted Faults")
    ledger = gr.load_strict_json(DATA / "INCUMBENT-LEDGER.json", label="data/INCUMBENT-LEDGER.json")
    obst_json = gr.load_strict_json(DATA / "CA_195_4_14_3.OBSTRUCTION.json", label="data/CA_195_4_14_3.OBSTRUCTION.json")

    ledger_schema_errs = check_closed_json_schema(ledger, "ledger", label="data/INCUMBENT-LEDGER.json")
    _req(not ledger_schema_errs, f"INCUMBENT-LEDGER.json closed-schema error: {ledger_schema_errs}")
    ledger_type_errs = check_exact_json_types(ledger, "ledger", label="data/INCUMBENT-LEDGER.json")
    _req(not ledger_type_errs, f"INCUMBENT-LEDGER.json exact-type error: {ledger_type_errs}")
    ledger_hole_errs = check_forbidden_trust_holes(ledger, label="data/INCUMBENT-LEDGER.json")
    _req(not ledger_hole_errs, f"INCUMBENT-LEDGER.json trust-hole error: {ledger_hole_errs}")
    ledger_ts_errs = check_strict_timestamps(
        {
            "pinned_table_retrieved_utc": ledger.get("pinned_table_retrieved_utc", ""),
            "timestamped_recheck_utc": ledger.get("timestamped_recheck_utc", ""),
        },
        {
            "pinned_table_retrieved_utc": "2026-12-06T06:01:33Z",
            "timestamped_recheck_utc": "2026-12-07T12:27:36Z",
        },
        label="data/INCUMBENT-LEDGER.json",
    )
    _req(not ledger_ts_errs, f"INCUMBENT-LEDGER.json timestamp error: {ledger_ts_errs}")

    obst_schema_errs = check_closed_json_schema(obst_json, "obstruction", label="data/CA_195_4_14_3.OBSTRUCTION.json")
    _req(not obst_schema_errs, f"OBSTRUCTION.json closed-schema error: {obst_schema_errs}")
    obst_type_errs = check_exact_json_types(obst_json, "obstruction", label="data/CA_195_4_14_3.OBSTRUCTION.json")
    _req(not obst_type_errs, f"OBSTRUCTION.json exact-type error: {obst_type_errs}")
    obst_hole_errs = check_forbidden_trust_holes(obst_json, label="data/CA_195_4_14_3.OBSTRUCTION.json")
    _req(not obst_hole_errs, f"OBSTRUCTION.json trust-hole error: {obst_hole_errs}")

    expected_ledger_keys = {
        "schema_version", "status", "pinned_table_url", "pinned_table_sha256",
        "pinned_table_retrieved_utc", "cited_pr_cutoff", "timestamped_recheck_utc",
        "timestamped_recheck_ca_table_sha256", "timestamped_recheck_note",
        "ca_195_4_13_3_entry_projection", "can_5_11_3_projection", "arrays",
    }
    _req(set(ledger.keys()) == expected_ledger_keys, f"INCUMBENT-LEDGER.json key mismatch: {sorted(set(ledger.keys()) ^ expected_ledger_keys)}")
    ledger_pin_errs = gr.check_pinned_json_fields(ledger, PINNED_LEDGER_TOP, label="data/INCUMBENT-LEDGER.json")
    _req(not ledger_pin_errs, f"INCUMBENT-LEDGER.json pinned field mismatch: {ledger_pin_errs}")
    _req(len(ledger.get("arrays", [])) == 5, "INCUMBENT-LEDGER.json must list 5 arrays")
    ledger_by_name = {e["name"]: e for e in ledger["arrays"]}
    _req(len(ledger_by_name) == 5, "Duplicate array names in INCUMBENT-LEDGER.json")

    data_by_file: dict[str, Any] = {
        "data/INCUMBENT-LEDGER.json": ledger,
        "data/CA_195_4_14_3.OBSTRUCTION.json": obst_json,
    }
    rows14_cache = None
    verified_arrays: list[str] = []
    verified_projections: list[str] = []
    verified_faults: list[str] = []

    expected_ledger_arr_keys = {
        "name", "N", "t", "k", "v", "sha256", "column_combinations_checked",
        "required_interactions", "N_curr_cited", "margin_vs_curr",
        "N_old_pinned", "margin_vs_old", "incumbent_inherited_from_k",
        "incumbent_source_cited", "upstream_files_redistributed",
    }

    for name, n_exp, t_exp, k_exp, v_exp, n_curr, n_old, comb_exp, inter_exp, sha_exp in ARRAYS:
        arr_path = DATA / f"{name}.txt"
        man_path = DATA / f"{name}.MANIFEST.json"
        man = gr.load_strict_json(man_path, label=f"data/{name}.MANIFEST.json")
        data_by_file[f"data/{name}.MANIFEST.json"] = man
        mkind = "manifest_proj" if name == "CA_477_5_12_3" else "manifest"
        m_schema_errs = check_closed_json_schema(man, mkind, label=f"data/{name}.MANIFEST.json")
        _req(not m_schema_errs, f"{name}.MANIFEST.json closed-schema error: {m_schema_errs}")
        m_type_errs = check_exact_json_types(man, mkind, label=f"data/{name}.MANIFEST.json")
        _req(not m_type_errs, f"{name}.MANIFEST.json exact-type error: {m_type_errs}")
        m_hole_errs = check_forbidden_trust_holes(man, label=f"data/{name}.MANIFEST.json")
        _req(not m_hole_errs, f"{name}.MANIFEST.json trust-hole error: {m_hole_errs}")
        m_ts_errs = check_strict_timestamps(
            {
                "verified_utc": man.get("verified_utc", ""),
                "checked_utc": man.get("current_best_known", {}).get("checked_utc", ""),
            },
            {
                "verified_utc": PINNED_MANIFEST_FIELDS[name]["verified_utc"],
                "checked_utc": PINNED_MANIFEST_FIELDS[name]["current_best_known.checked_utc"],
            },
            label=f"data/{name}.MANIFEST.json",
        )
        _req(not m_ts_errs, f"{name}.MANIFEST.json timestamp error: {m_ts_errs}")

        exp_man_keys = {"name", "N", "t", "k", "v", "sha256", "verified_utc", "verification", "prior_best_known", "attribution", "current_best_known"}
        if name == "CA_477_5_12_3":
            exp_man_keys.add("projection_consequence")
        _req(set(man.keys()) == exp_man_keys, f"{name}.MANIFEST.json top-level key mismatch")

        arr_sha = hashlib.sha256(arr_path.read_bytes()).hexdigest()
        _req(arr_sha == sha_exp == man["sha256"], f"{name}: sha256 mismatch vs MANIFEST.json / pinned")
        _req(
            man["name"] == name and man["N"] == n_exp and man["t"] == t_exp and man["k"] == k_exp and man["v"] == v_exp,
            f"{name}: MANIFEST param mismatch",
        )
        _req(man["current_best_known"]["N_curr"] == n_curr, f"{name}: MANIFEST N_curr mismatch")
        _req(man["current_best_known"]["margin"] == n_curr - n_exp, f"{name}: MANIFEST current margin mismatch")
        _req(man["prior_best_known"]["N_old"] == n_old, f"{name}: MANIFEST N_old mismatch")
        _req(man["prior_best_known"]["margin"] == n_old - n_exp, f"{name}: MANIFEST prior margin mismatch")

        man_pin_errs = gr.check_pinned_json_fields(man, PINNED_MANIFEST_FIELDS[name], label=f"data/{name}.MANIFEST.json")
        _req(not man_pin_errs, f"{name}.MANIFEST.json pinned field mismatch: {man_pin_errs}")

        # C1-R12-05: Direct ledger t, k, v, fingerprint, counts, margins, and provenance parity
        le = ledger_by_name[name]
        _req(set(le.keys()) == expected_ledger_arr_keys, f"{name}: INCUMBENT-LEDGER entry key mismatch")
        _req(
            le["sha256"] == arr_sha
            and le["N"] == n_exp
            and le["t"] == t_exp
            and le["k"] == k_exp
            and le["v"] == v_exp
            and le["N_curr_cited"] == n_curr
            and le["margin_vs_curr"] == n_exp - n_curr
            and le["N_old_pinned"] == n_old
            and le["margin_vs_old"] == n_exp - n_old
            and le["column_combinations_checked"] == comb_exp
            and le["required_interactions"] == inter_exp,
            f"{name}: INCUMBENT-LEDGER direct parameter/count mismatch",
        )
        le_pin_errs = gr.check_pinned_json_fields(le, PINNED_LEDGER_ARRAYS[name], label=f"INCUMBENT-LEDGER[{name}]")
        _req(not le_pin_errs, f"{name}: INCUMBENT-LEDGER provenance mismatch: {le_pin_errs}")
        _req(
            man["prior_best_known"]["pinned_table_sha256"] == ledger["pinned_table_sha256"]
            and man["prior_best_known"]["pinned_table_url"] == ledger["pinned_table_url"]
            and man["current_best_known"]["checked_utc"] == ledger["timestamped_recheck_utc"],
            f"{name}: cross-file provenance mismatch between MANIFEST.json and INCUMBENT-LEDGER.json",
        )

        rows = verify_ca.parse_array(arr_path, t_exp, v_exp, n_exp, k_exp)
        ok, tot, miss, _ = verify_ca.check_coverage(rows, t_exp, v_exp)
        _req(ok and tot == comb_exp and math.comb(k_exp, t_exp) * (v_exp ** t_exp) == inter_exp and miss == 0, f"{name}: coverage failed ok={ok} tot={tot} miss={miss}")
        pf_ok, pf_msg = verify_ca.run_planted_faults(rows, t_exp, v_exp, require_both=True)
        _req(pf_ok, f"{name}: planted fault failed: {pf_msg}")
        verified_arrays.append(name)
        verified_faults.append(f"{name}|flip+row_drop")
        if name == "CA_195_4_14_3":
            rows14_cache = rows
        if name == "CA_477_5_12_3":
            proj_rows = [r[:11] for r in rows]
            p_ok, p_tot, p_miss, _ = verify_ca.check_coverage(proj_rows, 5, 3)
            _req(p_ok and p_tot == 462 and p_miss == 0, f"CA_477_5_11_3_proj failed: ok={p_ok} tot={p_tot} miss={p_miss}")
            proj_meta = man.get("projection_consequence", {})
            _req(
                proj_meta.get("N") == 477
                and proj_meta.get("t") == 5
                and proj_meta.get("k") == 11
                and proj_meta.get("v") == 3
                and proj_meta.get("column_combinations_checked") == 462
                and proj_meta.get("required_interactions") == 112266
                and proj_meta.get("cited_incumbent_N") == 483
                and proj_meta.get("margin") == 6,
                "CA_477 projection_consequence metadata mismatch",
            )
            verified_projections.append("CA_477_5_11_3_proj")
        print(f"  PASS {name}: CA({n_exp}; {t_exp}, {k_exp}, {v_exp}) col_combs={tot} interactions={inter_exp} cited_incumbent={n_curr} | {pf_msg}")
    print("  PASS CA_477_5_11_3_proj: CAN(5, 11, 3) <= 477 (col_combs=462 interactions=112266 missing=0, -6 vs cited 483)")

    print("Stage 2 Exhaustive Non-Equivariant 14th-Column Obstruction, 194 Distinct Hyperedges & 3^15 Count on CA_195_4_13_3")
    _req(rows14_cache is not None, "CA_195_4_14_3 missing")
    obs = check_195_obstruction(rows14_cache, obst_json)
    _req(obs["proj13_sha256"] == ledger["ca_195_4_13_3_entry_projection"]["canonical_projection_sha256"], "13-col proj sha mismatch vs ledger")
    print(
        f"  PASS Stage 2: {obs['distinct_hyperedges']} distinct hyperedges, 0/243 orbit-constant, "
        f"0/729 global-Z_3-equivariant (8-hyperedge cert), {obs['sub_orbit_valid']}/14348907 ({obs['s3_classes']} S_3 classes), "
        f"{obs['row_mult_3']} row-mult-3, {obs['orb_mult_3']} orb-mult-3, col14={obs['triple_patterns']}"
    )

    print("Stage 3 Claims Parity, Strict claims.json / CITATION.cff / TeX Log & Release-State Hygiene")
    manifest = gr.load_strict_json(ROOT / "claims.json", label="claims.json")
    cl_schema_errs = check_closed_json_schema(manifest, "claims", label="claims.json")
    _req(not cl_schema_errs, f"claims.json closed-schema error: {cl_schema_errs}")
    cl_type_errs = check_exact_json_types(manifest, "claims", label="claims.json")
    _req(not cl_type_errs, f"claims.json exact-type error: {cl_type_errs}")
    cl_hole_errs = check_forbidden_trust_holes(manifest, label="claims.json")
    _req(not cl_hole_errs, f"claims.json trust-hole error: {cl_hole_errs}")
    verify_claims_manifest_pins(manifest)

    tex_rel = f"paper/{SLUG}.tex"
    pdf_rel = f"paper/{SLUG}.pdf"
    log_rel = f"paper/{SLUG}.log"
    texts = {
        "MANUSCRIPT.md": (ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8"),
        "README.md": (ROOT / "README.md").read_text(encoding="utf-8"),
        "CITATION.cff": (ROOT / "CITATION.cff").read_text(encoding="utf-8"),
        "REVIEW-ALLOWLIST.md": (ROOT / "REVIEW-ALLOWLIST.md").read_text(encoding="utf-8"),
        "FINDINGS-CLOSURE.md": (ROOT / "FINDINGS-CLOSURE.md").read_text(encoding="utf-8"),
        tex_rel: (ROOT / tex_rel).read_text(encoding="utf-8"),
    }
    cff_errs = check_citation_cff(texts["CITATION.cff"])
    _req(not cff_errs, f"CITATION.cff strict check failed: {cff_errs}")
    lic_errs = check_license_text((ROOT / "LICENSE-CC-BY-4.0.txt").read_text(encoding="utf-8"))
    _req(not lic_errs, f"LICENSE-CC-BY-4.0.txt strict check failed: {lic_errs}")

    pdf_bytes = (ROOT / pdf_rel).read_bytes()
    tex_log_txt = (ROOT / log_rel).read_text(encoding="utf-8", errors="replace")
    tex_log_errs = check_tex_log_strict(tex_log_txt, label=log_rel)
    _req(not tex_log_errs, f"TeX log strict check failed: {tex_log_errs}")
    tex_hole_errs = check_forbidden_trust_holes({"tex_log": tex_log_txt}, label=log_rel)
    _req(not tex_hole_errs, f"TeX log trust-hole check failed: {tex_hole_errs}")
    pdf_struct_errs = check_pdf_structure(pdf_bytes, tex_log_txt, expected_pages=2, label=pdf_rel)
    _req(not pdf_struct_errs, f"PDF structure/page-count check failed: {pdf_struct_errs}")
    pdf_map = {pdf_rel: pdf_bytes}

    hyg = check_c1_release_hygiene(texts, manifest, pdf_map)
    _req(not hyg, f"Hygiene/release_state violations: {hyg}")
    actual_receipts = {
        "covering_arrays": verified_arrays,
        "projections": verified_projections,
        "planted_faults_per_array": verified_faults,
    }
    rep = gc.verify_claims(
        manifest,
        texts,
        data_by_file=data_by_file,
        actual_receipts=actual_receipts,
        tex_logs={log_rel: tex_log_txt},
        pdf_bytes_by_file=pdf_map,
        bundle_root=ROOT,
    )
    _req(rep.ok, "Claims/parity verification failed:\n  - " + "\n  - ".join(rep.errors))
    _req("Craig Vander Galien" in texts["MANUSCRIPT.md"] and "Christopher P. B. Smolen" in texts["MANUSCRIPT.md"], "Missing upstream credit")
    print(f"  PASS Stage 3: {rep.checked_claims} claims, {rep.checked_bounds} bounds, {rep.checked_receipts} receipts, PDF/log clean, CITATION.cff strict, hygiene clean (0 hits)")

    print("Stage 4 Automated & Isolated Domain Planted Bundle-Level Controls (with R2 Kill Tests)")
    all_nc_ok, nc_outcomes = gc.run_negative_controls(
        manifest,
        texts,
        data_by_file=data_by_file,
        actual_receipts=actual_receipts,
        extra_check=lambda case: gc.verify_claims(
            manifest,
            case.texts_by_file,
            data_by_file=case.data_by_file,
            actual_receipts=case.actual_receipts,
            pdf_bytes_by_file=pdf_map,
            bundle_root=ROOT,
        ),
        require_stage_diag_match=True,
    )
    _req(all_nc_ok, f"Automated negative control failed: {nc_outcomes}")

    # Control 1: tampered array byte
    raw_ca = bytearray((DATA / "CA_195_4_14_3.txt").read_bytes())
    raw_ca[0] = ord("1") if raw_ca[0] == ord("0") else ord("0")
    ok_bad0, msg_bad0 = check_integrity(ROOT, {"data/CA_195_4_14_3.txt": bytes(raw_ca)})
    _req((not ok_bad0) and ("SHA-256 mismatch" in msg_bad0), f"Control 1 tampered array byte failed: {msg_bad0}")

    # Control 2: duplicate SHA256SUMS entry
    sums_orig = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8")
    first_line = sums_orig.splitlines()[0]
    ok_dup, msg_dup = check_integrity(ROOT, {"SHA256SUMS.txt": (sums_orig.rstrip("\n") + "\n" + first_line + "\n").encode("utf-8")})
    _req((not ok_dup) and ("Duplicate entry" in msg_dup), f"Control 2 duplicate SHA256SUMS entry failed: {msg_dup}")

    # Control 3: nested unlisted subdir/SHA256SUMS.txt
    ok_bw, _dirs_bw, rel_base_list, err_bw = walk_regular_tree(ROOT, reject_symlinks=True, reject_nonregular=True)
    _req(ok_bw, f"Stage 4 base tree walk failed: {err_bw}")
    actual_base = {rel for rel in rel_base_list if rel != "SHA256SUMS.txt"}
    ok_nested, msg_nested = check_integrity(ROOT, override_actual=actual_base | {"data/SHA256SUMS.txt"})
    _req((not ok_nested) and ("unexpected extra file" in msg_nested), f"Control 3 nested SHA256SUMS.txt failed: {msg_nested}")

    # Control 4 (C1-R12-02 + R2 kill test): valid matching-manifest .pyc fixture isolates ONLY bytecode guard
    pyc_rel = "scripts/__pycache__/verify_ca.cpython-314.pyc"
    pyc_bytes = b"\x00\x00\x00\x00planted_pyc_artifact"
    pyc_sha = hashlib.sha256(pyc_bytes).hexdigest()
    sums_lines_c4 = [ln for ln in sums_orig.splitlines() if ln]
    sums_lines_c4.append(f"{pyc_sha}  {pyc_rel}")
    sums_lines_c4.sort(key=lambda ln: ln.split("  ", 1)[1])
    sums_with_pyc = ("\n".join(sums_lines_c4) + "\n").encode("utf-8")
    exp_with_pyc = EXPECTED_FILES | {pyc_rel}
    ovr_with_pyc = {"SHA256SUMS.txt": sums_with_pyc, pyc_rel: pyc_bytes}
    act_with_pyc = actual_base | {pyc_rel}

    def _c4_on() -> tuple[bool, str]:
        ok_p, msg_p = check_integrity(
            ROOT, override=ovr_with_pyc, override_actual=act_with_pyc,
            check_bytecode=True, expected_files=exp_with_pyc,
        )
        if not ok_p and "GCY-CTRL-BYTECODE" in msg_p:
            return False, msg_p
        return True, f"unexpected result under bytecode guard ON: ok={ok_p} msg={msg_p}"

    def _c4_off() -> tuple[bool, str]:
        return check_integrity(
            ROOT, override=ovr_with_pyc, override_actual=act_with_pyc,
            check_bytecode=False, expected_files=exp_with_pyc,
        )

    kt4_ok, kt4_msg = gr.run_kill_test("Control4_bytecode_guard", _c4_on, _c4_off)
    _req(kt4_ok, kt4_msg)

    # Control 5: disallowed scope wording
    bad_texts5 = dict(texts)
    bad_texts5["README.md"] = texts["README.md"] + "\n" + "We " + "do not claim optimality.\n"
    hyg_c5 = check_c1_release_hygiene(bad_texts5, manifest, pdf_map)
    _req(any("disallowed scope phrasing" in e for e in hyg_c5), f"Control 5 scope wording violation failed: {hyg_c5}")

    # Control 6: TeX / PDF pre-release stamp under RELEASE
    bad_texts6 = dict(texts)
    bad_texts6[tex_rel] = texts[tex_rel].replace("\\date{8 December 2026}", "\\date{" + "DR" + "AFT - DO NOT PUB" + "LISH}")
    hyg_c6 = check_c1_release_hygiene(bad_texts6, manifest, pdf_map)
    ok_c6, msg_c6 = gc.verify_control_diagnostic(hyg_c6, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-DRAFT-STAMP")
    _req(ok_c6, f"Control 6 TeX pre-release stamp failed: {msg_c6}")

    # Control 7 (C1-R12-03 + R2 kill test): generated block tamper ONLY inside GCY-SUMMARY:headline (approved_text_digests passes!)
    bad_texts7 = dict(texts)
    needle_c7 = "- [CLAIM:C1-CA214] (COMPUTED): CA(214; 4, 15, 3) construction verified in data/CA_214_4_15_3.txt"
    repl_c7 = "- [CLAIM:C1-CA214] (COMPUTED): CA(214; 4, 15, 3) table verified in data/CA_214_4_15_3.txt"
    _req(needle_c7 in texts["README.md"], "Control 7 target line missing in README.md")
    bad_texts7["README.md"] = texts["README.md"].replace(needle_c7, repl_c7, 1)

    def _c7_on() -> tuple[bool, str]:
        rep_c7 = gc.verify_claims(
            manifest, bad_texts7, data_by_file=data_by_file, actual_receipts=actual_receipts,
            pdf_bytes_by_file=pdf_map, bundle_root=ROOT, check_generated=True, check_coverage=False,
        )
        ok_d, msg_d = gc.verify_control_diagnostic(
            rep_c7.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-GENERATED-BLOCK-MISMATCH",
        )
        has_atd = any(gc.classify_error(e)[1] == "GCY-CONF-APPROVED-TEXT-DRIFT" for e in rep_c7.errors)
        if (not rep_c7.ok) and ok_d and (not has_atd):
            return False, f"isolated GCY-CONF-GENERATED-BLOCK-MISMATCH ({len(rep_c7.errors)} err)"
        return True, f"confounded or missed Control 7: ok={rep_c7.ok} diag={msg_d} errs={rep_c7.errors}"

    def _c7_off() -> tuple[bool, str]:
        rep_c7_off = gc.verify_claims(
            manifest, bad_texts7, data_by_file=data_by_file, actual_receipts=actual_receipts,
            pdf_bytes_by_file=pdf_map, bundle_root=ROOT, check_generated=False, check_coverage=False,
        )
        return rep_c7_off.ok, "; ".join(rep_c7_off.errors)

    kt7_ok, kt7_msg = gr.run_kill_test("Control7_generated_block_isolation", _c7_on, _c7_off)
    _req(kt7_ok, kt7_msg)

    # Control 8 (C1-R12-03 + R2 kill test): CITATION.cff parameter mutation isolated to cff_abstract doc_coverage (independent of approved_text_digests & check_generated)
    bad_texts8 = dict(texts)
    _req("CA(214; 4, 15, 3)" in texts["CITATION.cff"], "Control 8 target missing in CITATION.cff")
    bad_texts8["CITATION.cff"] = texts["CITATION.cff"].replace("CA(214; 4, 15, 3)", "CA(210; 4, 15, 3)", 1)

    def _c8_on() -> tuple[bool, str]:
        rep_c8 = gc.verify_claims(
            manifest, bad_texts8, data_by_file=data_by_file, actual_receipts=actual_receipts,
            pdf_bytes_by_file=pdf_map, bundle_root=ROOT, check_generated=False, check_coverage=True,
        )
        ok_d, msg_d = gc.verify_control_diagnostic(
            rep_c8.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-UNBOUND-PROSE",
        )
        has_atd = any(gc.classify_error(e)[1] == "GCY-CONF-APPROVED-TEXT-DRIFT" for e in rep_c8.errors)
        if (not rep_c8.ok) and ok_d and (not has_atd):
            return False, f"isolated GCY-CONF-UNBOUND-PROSE on CITATION.cff ({len(rep_c8.errors)} err)"
        return True, f"confounded or missed Control 8: ok={rep_c8.ok} diag={msg_d} errs={rep_c8.errors}"

    def _c8_off() -> tuple[bool, str]:
        rep_c8_off = gc.verify_claims(
            manifest, bad_texts8, data_by_file=data_by_file, actual_receipts=actual_receipts,
            pdf_bytes_by_file=pdf_map, bundle_root=ROOT, check_generated=False, check_coverage=False,
        )
        return rep_c8_off.ok, "; ".join(rep_c8_off.errors)

    kt8_ok, kt8_msg = gr.run_kill_test("Control8_cff_abstract_coverage_isolation", _c8_on, _c8_off)
    _req(kt8_ok, kt8_msg)

    # Control 9 (C1-R12-03 + R2 kill test): regex allowlist bypass isolated from approved_text_digests
    bad_m_rx = copy.deepcopy(manifest)
    bad_texts9 = dict(texts)
    bad_texts9["README.md"] = texts["README.md"] + "\nSupplementary note: 2026 summary.\n"
    bad_m_rx["approved_text_digests"]["README.md"] = gc.compute_approved_text_digest(bad_texts9["README.md"])
    bad_m_rx["non_claim_allowlist"].append({
        "file": "README.md",
        "match": "^Supplementary note: [\\s\\S]+",
        "reason": "Reviewed supplementary context",
        "is_regex": True,
        "occurrences": 1,
    })

    def _c9_on() -> tuple[bool, str]:
        rep_c9 = gc.verify_claims(
            bad_m_rx, bad_texts9, data_by_file=data_by_file, actual_receipts=actual_receipts,
            pdf_bytes_by_file=pdf_map, bundle_root=ROOT,
        )
        ok_d, msg_d = gc.verify_control_diagnostic(
            rep_c9.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-SUSPICIOUS-ALLOWLIST",
        )
        has_atd = any(gc.classify_error(e)[1] == "GCY-CONF-APPROVED-TEXT-DRIFT" for e in rep_c9.errors)
        if (not rep_c9.ok) and ok_d and (not has_atd):
            return False, "isolated GCY-CONF-SUSPICIOUS-ALLOWLIST (is_regex=true)"
        return True, f"confounded or missed Control 9: ok={rep_c9.ok} diag={msg_d} errs={rep_c9.errors}"

    def _c9_off() -> tuple[bool, str]:
        m_v2 = copy.deepcopy(bad_m_rx)
        m_v2["schema_version"] = "gcy-claims-v2"
        m_v2["doc_coverage"]["strict_allowlist"] = False
        m_v2["doc_coverage"]["v2_1"] = False
        m_v2["doc_coverage"]["v2_2"] = False
        rep_c9_off = gc.verify_claims(
            m_v2, bad_texts9, data_by_file=data_by_file, actual_receipts=actual_receipts,
            pdf_bytes_by_file=pdf_map, bundle_root=ROOT,
            strict_allowlist=False, check_v2_1=False, check_v2_2=False,
        )
        return rep_c9_off.ok, "; ".join(rep_c9_off.errors)

    kt9_ok, kt9_msg = gr.run_kill_test("Control9_regex_allowlist_isolation", _c9_on, _c9_off)
    _req(kt9_ok, kt9_msg)

    # Control 10 (C1-R12-03 + R2 kill test): benign appended prose caught ONLY by approved_text_digests
    bad_texts10 = dict(texts)
    bad_texts10["README.md"] = texts["README.md"] + "\nArchival verification addendum.\n"

    def _c10_on() -> tuple[bool, str]:
        rep_c10 = gc.verify_claims(
            manifest, bad_texts10, data_by_file=data_by_file, actual_receipts=actual_receipts,
            pdf_bytes_by_file=pdf_map, bundle_root=ROOT,
        )
        ok_d, msg_d = gc.verify_control_diagnostic(
            rep_c10.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-APPROVED-TEXT-DRIFT",
        )
        if (not rep_c10.ok) and ok_d and len(rep_c10.errors) == 1:
            return False, "isolated GCY-CONF-APPROVED-TEXT-DRIFT (1 err)"
        return True, f"confounded or missed Control 10: ok={rep_c10.ok} diag={msg_d} errs={rep_c10.errors}"

    def _c10_off() -> tuple[bool, str]:
        m_re_atd = copy.deepcopy(manifest)
        m_re_atd["approved_text_digests"]["README.md"] = gc.compute_approved_text_digest(bad_texts10["README.md"])
        rep_c10_off = gc.verify_claims(
            m_re_atd, bad_texts10, data_by_file=data_by_file, actual_receipts=actual_receipts,
            pdf_bytes_by_file=pdf_map, bundle_root=ROOT,
        )
        return rep_c10_off.ok, "; ".join(rep_c10_off.errors)

    kt10_ok, kt10_msg = gr.run_kill_test("Control10_approved_text_digest_isolation", _c10_on, _c10_off)
    _req(kt10_ok, kt10_msg)

    # Control 11: unlisted docs/ prose file fails closed
    bad_texts11 = dict(texts)
    bad_texts11["docs/STATEMENT-READ.md"] = "Status: all OPEN boundaries are now closed.\n"
    rep_bad11 = gc.verify_claims(manifest, bad_texts11, data_by_file=data_by_file, actual_receipts=actual_receipts, pdf_bytes_by_file=pdf_map, bundle_root=ROOT)
    ok_c11, msg_c11 = gc.verify_control_diagnostic(rep_bad11.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-UNLISTED-PROSE")
    _req((not rep_bad11.ok) and ok_c11, f"Control 11 unlisted docs/ prose failed: {msg_c11}")

    # Control 11b: tampered REVIEW-ALLOWLIST.md fails approved_text_digests
    bad_texts11b = dict(texts)
    bad_texts11b["REVIEW-ALLOWLIST.md"] = texts["REVIEW-ALLOWLIST.md"] + "\nUnauthorized edit.\n"
    rep_bad11b = gc.verify_claims(manifest, bad_texts11b, data_by_file=data_by_file, actual_receipts=actual_receipts, pdf_bytes_by_file=pdf_map, bundle_root=ROOT)
    ok_c11b, msg_c11b = gc.verify_control_diagnostic(rep_bad11b.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-APPROVED-TEXT-DRIFT")
    _req((not rep_bad11b.ok) and ok_c11b, f"Control 11b tampered REVIEW-ALLOWLIST.md failed: {msg_c11b}")

    # Control 12: quantifier allowlist bypass without REVIEW-ALLOWLIST.md sign-off
    bad_texts12 = dict(texts)
    bad_texts12["REVIEW-ALLOWLIST.md"] = ""
    rep_bad12 = gc.verify_claims(manifest, bad_texts12, data_by_file=data_by_file, actual_receipts=actual_receipts, pdf_bytes_by_file=pdf_map, bundle_root=ROOT)
    ok_c12, msg_c12 = gc.verify_control_diagnostic(rep_bad12.errors, expected_stage="S2-COVERAGE", expected_diag_id="GCY-CONF-SUSPICIOUS-ALLOWLIST")
    _req((not rep_bad12.ok) and ok_c12, f"Control 12 quantifier allowlist without sign-off failed: {msg_c12}")

    # Control 13: extra error: line in negative-control log via verify_negative_control_log
    neg_ctrl_errs = gc.verify_negative_control_log(
        "NEG_CONTROL_RC=1\nerror: planted coverage missing\nerror: unexpected elaboration failure\n",
        expected_diagnostics=["planted coverage missing"],
        expected_rc=1,
        label="planted_neg_control.log",
    )
    ok_c13, msg_c13 = gc.verify_control_diagnostic(neg_ctrl_errs, expected_stage="S3-CONTROLS", expected_diag_id="GCY-CONF-CONFOUNDED-CONTROL")
    _req(bool(neg_ctrl_errs) and ok_c13, f"Control 13 extra error line in negative-control log failed: {msg_c13}")

    # B13-R7 R2 non-vacuity kill tests (byte-pin, closed-schema, exact-type, PDF structure, trust-hole & timestamp)
    spec_v = importlib.util.spec_from_file_location("gcy_root_verify", ROOT / "verify.py")
    _req(spec_v is not None and spec_v.loader is not None, "Cannot load root verify.py for B13-R7 kill test")
    mod_v = importlib.util.module_from_spec(spec_v)
    spec_v.loader.exec_module(mod_v)

    def _r7_pin_on() -> tuple[bool, str]:
        ok_p, msg_p = mod_v.check_pinned_bytes(ROOT, override={"README.md": b"tampered\n"}, enforce=True)
        if (not ok_p) and ("GCY-CTRL-BYTE-PIN" in msg_p):
            return False, msg_p
        return True, f"byte-pin guard missed tamper: ok={ok_p} msg={msg_p}"

    def _r7_pin_off() -> tuple[bool, str]:
        return mod_v.check_pinned_bytes(ROOT, override={"README.md": b"tampered\n"}, enforce=False)

    kt_r7_pin_ok, kt_r7_pin_msg = gr.run_kill_test("B13_R7_byte_pin_guard", _r7_pin_on, _r7_pin_off)
    _req(kt_r7_pin_ok, kt_r7_pin_msg)

    bad_man_schema = copy.deepcopy(data_by_file["data/CA_195_4_14_3.MANIFEST.json"])
    bad_man_schema["verification"]["l3_extra_claim"] = True

    def _r7_schema_on() -> tuple[bool, str]:
        es = check_closed_json_schema(bad_man_schema, "manifest", label="CA_195_4_14_3.MANIFEST.json", enforce=True)
        if any("GCY-CTRL-CLOSED-SCHEMA" in e for e in es):
            return False, es[0]
        return True, f"closed-schema guard missed extra key: {es}"

    def _r7_schema_off() -> tuple[bool, str]:
        es = check_closed_json_schema(bad_man_schema, "manifest", label="CA_195_4_14_3.MANIFEST.json", enforce=False)
        return (not es), "; ".join(es)

    kt_r7_sch_ok, kt_r7_sch_msg = gr.run_kill_test("B13_R7_closed_schema_guard", _r7_schema_on, _r7_schema_off)
    _req(kt_r7_sch_ok, kt_r7_sch_msg)

    bad_man_type = copy.deepcopy(data_by_file["data/CA_195_4_14_3.MANIFEST.json"])
    bad_man_type["N"] = "195"
    bad_man_type["verification"]["exit_code"] = False

    def _r7_type_on() -> tuple[bool, str]:
        es = check_exact_json_types(bad_man_type, "manifest", label="CA_195_4_14_3.MANIFEST.json", enforce=True)
        if len(es) >= 2 and all("GCY-CTRL-EXACT-TYPE" in e for e in es):
            return False, es[0]
        return True, f"exact-type guard missed str/bool substitution: {es}"

    def _r7_type_off() -> tuple[bool, str]:
        es = check_exact_json_types(bad_man_type, "manifest", label="CA_195_4_14_3.MANIFEST.json", enforce=False)
        return (not es), "; ".join(es)

    kt_r7_typ_ok, kt_r7_typ_msg = gr.run_kill_test("B13_R7_exact_type_guard", _r7_type_on, _r7_type_off)
    _req(kt_r7_typ_ok, kt_r7_typ_msg)

    bad_pdf = b"%PDF-1.5\n% truncated without pages or EOF\n"

    def _r7_pdf_on() -> tuple[bool, str]:
        es = check_pdf_structure(bad_pdf, tex_log_txt, expected_pages=2, label=pdf_rel, enforce=True)
        if any("GCY-CTRL-PDF" in e for e in es):
            return False, es[0]
        return True, f"PDF structure guard missed invalid PDF: {es}"

    def _r7_pdf_off() -> tuple[bool, str]:
        es = check_pdf_structure(bad_pdf, tex_log_txt, expected_pages=2, label=pdf_rel, enforce=False)
        return (not es), "; ".join(es)

    kt_r7_pdf_ok, kt_r7_pdf_msg = gr.run_kill_test("B13_R7_pdf_structure_guard", _r7_pdf_on, _r7_pdf_off)
    _req(kt_r7_pdf_ok, kt_r7_pdf_msg)

    bad_hole = {"debug.skip": True, "flag": "skipKernelTC"}

    def _r7_hole_on() -> tuple[bool, str]:
        es_h = check_forbidden_trust_holes(bad_hole, label="planted_hole", enforce=True)
        es_t = check_strict_timestamps({"ts": "2026-99-99T99:99:99Z"}, {"ts": "2026-12-07T12:27:36Z"}, label="planted_ts", enforce=True)
        if any("GCY-CTRL-TRUST-HOLE" in e for e in es_h) and any("GCY-CTRL-TIMESTAMP" in e for e in es_t):
            return False, f"{es_h[0]} | {es_t[0]}"
        return True, f"trust-hole/timestamp guard missed: {es_h} {es_t}"

    def _r7_hole_off() -> tuple[bool, str]:
        es_h = check_forbidden_trust_holes(bad_hole, label="planted_hole", enforce=False)
        es_t = check_strict_timestamps({"ts": "2026-99-99T99:99:99Z"}, {"ts": "2026-12-07T12:27:36Z"}, label="planted_ts", enforce=False)
        return (not es_h and not es_t), "; ".join(es_h + es_t)

    kt_r7_ht_ok, kt_r7_ht_msg = gr.run_kill_test("B13_R7_trust_hole_and_timestamp_guard", _r7_hole_on, _r7_hole_off)
    _req(kt_r7_ht_ok, kt_r7_ht_msg)

    # C1-R13-03 + R2 kill tests: symlinked directory & non-regular FIFO object inside a valid temporary copy (ROOT untouched)
    def _ensure_tree_writable(top: Path) -> None:
        for dp, dns, fns in os.walk(str(top), followlinks=False):
            os.chmod(dp, 0o755)
            for fn in fns:
                fp = os.path.join(dp, fn)
                if not os.path.islink(fp):
                    st_f = os.lstat(fp)
                    if stat.S_ISREG(st_f.st_mode):
                        os.chmod(fp, 0o644)

    with tempfile.TemporaryDirectory(prefix="gcy-c1-r13-sym-") as td:
        td_path = Path(td)
        outside_dir = td_path / "outside"
        outside_dir.mkdir()
        (outside_dir / "unlisted.txt").write_text("outside the package\n", encoding="utf-8")
        copy_sym = td_path / "pkg_sym"
        shutil.copytree(ROOT, copy_sym, symlinks=True)
        _ensure_tree_writable(copy_sym)
        os.symlink(outside_dir, copy_sym / "data" / "l3_link_dir")

        def _r13_sym_on() -> tuple[bool, str]:
            ok_v, msg_v = mod_v.check_pinned_bytes(copy_sym, reject_symlinks=True, reject_nonregular=True)
            ok_b, msg_b = check_integrity(copy_sym, reject_symlinks=True, reject_nonregular=True)
            if (not ok_v) and ("GCY-CTRL-SYMLINK" in msg_v) and (not ok_b) and ("GCY-CTRL-SYMLINK" in msg_b):
                return False, f"verify={msg_v} | bundle={msg_b}"
            return True, f"symlinked-dir guard missed: verify=({ok_v},{msg_v}) bundle=({ok_b},{msg_b})"

        def _r13_sym_off() -> tuple[bool, str]:
            ok_v, msg_v = mod_v.check_pinned_bytes(copy_sym, reject_symlinks=False, reject_nonregular=True)
            ok_b, msg_b = check_integrity(copy_sym, reject_symlinks=False, reject_nonregular=True)
            return (ok_v and ok_b), f"verify={msg_v} | bundle={msg_b}"

        kt_r13_sym_ok, kt_r13_sym_msg = gr.run_kill_test("C1_R13_03_symlink_dir_guard", _r13_sym_on, _r13_sym_off)
        _req(kt_r13_sym_ok, kt_r13_sym_msg)

        if hasattr(os, "mkfifo"):
            copy_fifo = td_path / "pkg_fifo"
            shutil.copytree(ROOT, copy_fifo, symlinks=True)
            _ensure_tree_writable(copy_fifo)
            os.mkfifo(copy_fifo / "data" / "l3_fifo")

            def _r13_fifo_on() -> tuple[bool, str]:
                ok_v, msg_v = mod_v.check_pinned_bytes(copy_fifo, reject_symlinks=True, reject_nonregular=True)
                ok_b, msg_b = check_integrity(copy_fifo, reject_symlinks=True, reject_nonregular=True)
                if (not ok_v) and ("GCY-CTRL-NONREGULAR" in msg_v) and (not ok_b) and ("GCY-CTRL-NONREGULAR" in msg_b):
                    return False, f"verify={msg_v} | bundle={msg_b}"
                return True, f"nonregular-fifo guard missed: verify=({ok_v},{msg_v}) bundle=({ok_b},{msg_b})"

            def _r13_fifo_off() -> tuple[bool, str]:
                ok_v, msg_v = mod_v.check_pinned_bytes(copy_fifo, reject_symlinks=True, reject_nonregular=False)
                ok_b, msg_b = check_integrity(copy_fifo, reject_symlinks=True, reject_nonregular=False)
                return (ok_v and ok_b), f"verify={msg_v} | bundle={msg_b}"

            kt_r13_fifo_ok, kt_r13_fifo_msg = gr.run_kill_test("C1_R13_03_nonregular_fifo_guard", _r13_fifo_on, _r13_fifo_off)
            _req(kt_r13_fifo_ok, kt_r13_fifo_msg)

        # B13-R9 R2 kill tests: empty ordinary directory, empty __pycache__ directory, and hardlinked file
        copy_edir = td_path / "pkg_edir"
        shutil.copytree(ROOT, copy_edir, symlinks=True)
        _ensure_tree_writable(copy_edir)
        (copy_edir / "l3_empty_dir").mkdir()

        def _r9_edir_on() -> tuple[bool, str]:
            ok_v, msg_v = mod_v.check_pinned_bytes(copy_edir, check_dirs=True)
            ok_b, msg_b = check_integrity(copy_edir, check_dirs=True)
            if (not ok_v) and ("GCY-CTRL-FSSHAPE" in msg_v) and (not ok_b) and ("GCY-CTRL-FSSHAPE" in msg_b):
                return False, f"verify={msg_v} | bundle={msg_b}"
            return True, f"empty-dir guard missed: verify=({ok_v},{msg_v}) bundle=({ok_b},{msg_b})"

        def _r9_edir_off() -> tuple[bool, str]:
            ok_v, msg_v = mod_v.check_pinned_bytes(copy_edir, check_dirs=False)
            ok_b, msg_b = check_integrity(copy_edir, check_dirs=False)
            return (ok_v and ok_b), f"verify={msg_v} | bundle={msg_b}"

        kt_r9_ed_ok, kt_r9_ed_msg = gr.run_kill_test("B13_R9_empty_dir_guard", _r9_edir_on, _r9_edir_off)
        _req(kt_r9_ed_ok, kt_r9_ed_msg)

        copy_pyc = td_path / "pkg_pycache"
        shutil.copytree(ROOT, copy_pyc, symlinks=True)
        _ensure_tree_writable(copy_pyc)
        (copy_pyc / "__pycache__").mkdir()

        def _r9_pyc_on() -> tuple[bool, str]:
            ok_v, msg_v = mod_v.check_pinned_bytes(copy_pyc, check_dirs=True)
            ok_b, msg_b = check_integrity(copy_pyc, check_dirs=True)
            if (not ok_v) and ("GCY-CTRL-FSSHAPE" in msg_v) and (not ok_b) and ("GCY-CTRL-FSSHAPE" in msg_b):
                return False, f"verify={msg_v} | bundle={msg_b}"
            return True, f"pycache-dir guard missed: verify=({ok_v},{msg_v}) bundle=({ok_b},{msg_b})"

        def _r9_pyc_off() -> tuple[bool, str]:
            ok_v, msg_v = mod_v.check_pinned_bytes(copy_pyc, check_dirs=False)
            ok_b, msg_b = check_integrity(copy_pyc, check_dirs=False)
            return (ok_v and ok_b), f"verify={msg_v} | bundle={msg_b}"

        kt_r9_pyc_ok, kt_r9_pyc_msg = gr.run_kill_test("B13_R9_pycache_dir_guard", _r9_pyc_on, _r9_pyc_off)
        _req(kt_r9_pyc_ok, kt_r9_pyc_msg)

        copy_hl = td_path / "pkg_hardlink"
        shutil.copytree(ROOT, copy_hl, symlinks=True)
        _ensure_tree_writable(copy_hl)
        hl_target = td_path / "outside_hardlink_peer.txt"
        os.link(copy_hl / "CITATION.cff", hl_target)

        def _r9_hl_on() -> tuple[bool, str]:
            ok_v, msg_v = mod_v.check_pinned_bytes(copy_hl, reject_hardlinks=True)
            ok_b, msg_b = check_integrity(copy_hl, reject_hardlinks=True)
            if (not ok_v) and ("GCY-CTRL-HARDLINK" in msg_v) and (not ok_b) and ("GCY-CTRL-HARDLINK" in msg_b):
                return False, f"verify={msg_v} | bundle={msg_b}"
            return True, f"hardlink guard missed: verify=({ok_v},{msg_v}) bundle=({ok_b},{msg_b})"

        def _r9_hl_off() -> tuple[bool, str]:
            ok_v, msg_v = mod_v.check_pinned_bytes(copy_hl, reject_hardlinks=False)
            ok_b, msg_b = check_integrity(copy_hl, reject_hardlinks=False)
            return (ok_v and ok_b), f"verify={msg_v} | bundle={msg_b}"

        kt_r9_hl_ok, kt_r9_hl_msg = gr.run_kill_test("B13_R9_hardlink_guard", _r9_hl_on, _r9_hl_off)
        _req(kt_r9_hl_ok, kt_r9_hl_msg)

    # B13-R10.3 R2 kill test: strict canonical SHA256SUMS.txt manifest grammar (tab separator rejected only when strict_manifest=True)
    sums_tab_bytes = sums_orig.replace("  ", "\t", 1).encode("utf-8")

    def _r10_man_on() -> tuple[bool, str]:
        ok_m, msg_m = check_integrity(ROOT, override={"SHA256SUMS.txt": sums_tab_bytes}, strict_manifest=True)
        if (not ok_m) and ("GCY-CTRL-MANIFEST" in msg_m):
            return False, msg_m
        return True, f"manifest-grammar guard missed: ok={ok_m} msg={msg_m}"

    def _r10_man_off() -> tuple[bool, str]:
        return check_integrity(ROOT, override={"SHA256SUMS.txt": sums_tab_bytes}, strict_manifest=False)

    kt_r10_man_ok, kt_r10_man_msg = gr.run_kill_test("B13_R10_manifest_grammar_guard", _r10_man_on, _r10_man_off)
    _req(kt_r10_man_ok, kt_r10_man_msg)

    # B13-R11 & B13-R12-5 R2 kill tests: sys.path bootstrap sanitization, cache-independent external-sentinel shadow controls (R12-3),
    # and -I + PYTHONPATH planted ast.py, json.py, hashlib.py, sitecustomize.py control (R12-4 / B13-R12-5).
    root_real_str = os.path.realpath(str(ROOT))
    raw_sys_entries = ["", ".", root_real_str, os.path.join(root_real_str, "scripts"), "/usr/lib/python3"]

    def _r11_sp_on() -> tuple[bool, str]:
        cleaned = mod_v.sanitize_sys_path_entries(raw_sys_entries, root_real_str, root_real_str, enabled=True)
        if cleaned == ["/usr/lib/python3"]:
            return False, "GCY-CTRL-SYSPATH: stripped '', '.', ROOT, and scripts/ before stdlib imports"
        return True, f"sys.path sanitization missed entry: {cleaned!r}"

    def _r11_sp_off() -> tuple[bool, str]:
        cleaned = mod_v.sanitize_sys_path_entries(raw_sys_entries, root_real_str, root_real_str, enabled=False)
        return (len(cleaned) == len(raw_sys_entries)), f"disabled sanitization returned {cleaned!r}"

    kt_r11_sp_ok, kt_r11_sp_msg = gr.run_kill_test("B13_R11_sys_path_sanitization_guard", _r11_sp_on, _r11_sp_off)
    _req(kt_r11_sp_ok, kt_r11_sp_msg)

    r12_control_records: list[str] = []
    with tempfile.TemporaryDirectory(prefix="gcy-c1-r12-shadow-") as td_s:
        td_s_path = Path(td_s)
        copy_sh = td_s_path / "pkg_shadow"
        sentinel_dir = td_s_path / "sentinels"
        sentinel_dir.mkdir()
        shutil.copytree(ROOT, copy_sh, symlinks=True)
        _ensure_tree_writable(copy_sh)
        sums_base_lines = [ln for ln in (copy_sh / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines() if ln]

        for rel_sh, mod_name in (("hashlib.py", "hashlib"), ("scripts/ast.py", "ast")):
            sh_file = copy_sh / rel_sh
            plant_dir_str = str(sh_file.parent)
            sentinel_file = sentinel_dir / f"shadow_{mod_name}.sentinel"
            payload = _make_sentinel_payload(sentinel_file, f"{rel_sh}:{mod_name}")
            payload_sha = hashlib.sha256(payload).hexdigest()

            # R12-3 positive/cache-independence check in -I -S -B child with clean env
            sh_file.write_bytes(payload)
            if sentinel_file.exists():
                sentinel_file.unlink()
            probe_code = (
                "import sys\n"
                f"if {mod_name!r} in sys.modules:\n"
                f"    sys.stderr.write('INVALID: ' + {mod_name!r} + ' already in sys.modules\\n')\n"
                "    raise SystemExit(99)\n"
                f"sys.path.insert(0, {plant_dir_str!r})\n"
                f"__import__({mod_name!r})\n"
            )
            p_pos = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "-c", probe_code],
                cwd=str(copy_sh),
                env=_clean_child_env(),
                capture_output=True,
                text=True,
                timeout=60,
            )
            _req(
                p_pos.returncode != 99,
                f"INVALID R12-3 shadow control ({rel_sh}): {mod_name} preloaded in sys.modules (rc=99, stderr={p_pos.stderr.strip()!r})",
            )
            _req(
                sentinel_file.exists(),
                f"VACUOUS R12-3 shadow control ({rel_sh}): mechanism-disabled probe did not write external sentinel (rc={p_pos.returncode}, stderr={p_pos.stderr.strip()!r})",
            )
            sentinel_file.unlink()
            r12_control_records.append(f"shadow_disabled[{rel_sh}]:rc={p_pos.returncode}:sentinel_written")

            # R12-3 enabled checks (both unlisted & listed in SHA256SUMS.txt; both -I -S -B and -I re-exec)
            for listed in (False, True):
                sh_file.write_bytes(payload)
                if listed:
                    lns = sorted(sums_base_lines + [f"{payload_sha}  {rel_sh}"], key=lambda ln: ln.split("  ", 1)[1])
                    (copy_sh / "SHA256SUMS.txt").write_text("\n".join(lns) + "\n", encoding="utf-8")
                else:
                    (copy_sh / "SHA256SUMS.txt").write_text("\n".join(sums_base_lines) + "\n", encoding="utf-8")
                for mode_tag, cmd_args in (
                    ("isolated", [sys.executable, "-I", "-S", "-B", str(copy_sh / "verify.py"), "--stage0-only"]),
                    ("reexec-I-S", [sys.executable, "-I", "-S", str(copy_sh / "verify.py"), "--stage0-only"]),
                ):
                    if sentinel_file.exists():
                        sentinel_file.unlink()
                    proc = subprocess.run(
                        cmd_args,
                        cwd=str(copy_sh),
                        env=_clean_child_env(),
                        capture_output=True,
                        text=True,
                        timeout=60,
                    )
                    sentinel_present = sentinel_file.exists()
                    if sentinel_present:
                        sentinel_file.unlink()
                    reason = (proc.stderr.strip().splitlines()[-1] if proc.stderr.strip() else proc.stdout.strip().splitlines()[-1] if proc.stdout.strip() else "no-output")
                    _req(
                        (not sentinel_present)
                        and proc.returncode != 0
                        and "STAGE0_ONLY_PASSED" not in proc.stdout
                        and "ALL_STAGES_PASSED" not in proc.stdout
                        and "FAIL Trust-Root" in proc.stderr,
                        f"B13-R12/R11 shadow control failed ({rel_sh}, listed={listed}, mode={mode_tag}): "
                        f"sentinel={sentinel_present} rc={proc.returncode} reason={reason!r}",
                    )
                    r12_control_records.append(f"shadow_enabled[{rel_sh},listed={listed},{mode_tag}]:rc={proc.returncode}:{reason}")
            sh_file.unlink()
            (copy_sh / "SHA256SUMS.txt").write_text("\n".join(sums_base_lines) + "\n", encoding="utf-8")

        # R12-3 R2 kill test on listed scripts/ast.py using cache-independent -I -S -B child + external sentinel
        sentinel_kt = sentinel_dir / "kt_scripts_ast.sentinel"
        kt_payload = _make_sentinel_payload(sentinel_kt, "kt:scripts/ast.py")
        kt_sha = hashlib.sha256(kt_payload).hexdigest()
        (copy_sh / "scripts" / "ast.py").write_bytes(kt_payload)
        lns_ast = sorted(sums_base_lines + [f"{kt_sha}  scripts/ast.py"], key=lambda ln: ln.split("  ", 1)[1])
        (copy_sh / "SHA256SUMS.txt").write_text("\n".join(lns_ast) + "\n", encoding="utf-8")

        def _r11_sh_on() -> tuple[bool, str]:
            if sentinel_kt.exists():
                sentinel_kt.unlink()
            p_on = subprocess.run(
                [sys.executable, "-I", "-S", "-B", str(copy_sh / "verify.py"), "--stage0-only"],
                cwd=str(copy_sh),
                env=_clean_child_env(),
                capture_output=True,
                text=True,
                timeout=60,
            )
            sent_on = sentinel_kt.exists()
            if sent_on:
                sentinel_kt.unlink()
            reason_on = p_on.stderr.strip().splitlines()[-1] if p_on.stderr.strip() else "no-stderr"
            if (
                (not sent_on)
                and p_on.returncode != 0
                and "GCY-CTRL-BYTE-PIN" in p_on.stderr
                and "STAGE0_ONLY_PASSED" not in p_on.stdout
                and "ALL_STAGES_PASSED" not in p_on.stdout
            ):
                return False, f"rc={p_on.returncode} sentinel=absent reason={reason_on}"
            return True, f"shadow guard failed: rc={p_on.returncode} sentinel={sent_on} reason={reason_on}"

        def _r11_sh_off() -> tuple[bool, str]:
            if sentinel_kt.exists():
                sentinel_kt.unlink()
            probe_kt = (
                "import sys\n"
                "if 'ast' in sys.modules:\n"
                "    sys.stderr.write('INVALID: ast already in sys.modules\\n')\n"
                "    raise SystemExit(99)\n"
                f"sys.path.insert(0, {str(copy_sh / 'scripts')!r})\n"
                "import ast\n"
            )
            p_off = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "-c", probe_kt],
                cwd=str(copy_sh),
                env=_clean_child_env(),
                capture_output=True,
                text=True,
                timeout=60,
            )
            if p_off.returncode == 99:
                return False, f"INVALID: ast preloaded in sys.modules (rc=99, stderr={p_off.stderr.strip()})"
            sent_off = sentinel_kt.exists()
            if sent_off:
                sentinel_kt.unlink()
                return True, f"rc={p_off.returncode} sentinel=written"
            return False, f"VACUOUS: sentinel absent when mechanism disabled (rc={p_off.returncode}, stderr={p_off.stderr.strip()})"

        kt_r11_sh_ok, kt_r11_sh_msg = gr.run_kill_test("B13_R11_shadow_module_guard", _r11_sh_on, _r11_sh_off)
        _req(kt_r11_sh_ok, kt_r11_sh_msg)
        r12_control_records.append(kt_r11_sh_msg)

    # R12-4 / B13-R13: environment-independent PYTHONPATH control planting sitecustomize, usercustomize, ast, json, hashlib
    with tempfile.TemporaryDirectory(prefix="gcy-c1-r13-pypath-") as td_p:
        td_p_path = Path(td_p)
        plant_pypath = td_p_path / "pypath_plant"
        plant_pypath.mkdir()
        pypath_mods = ("sitecustomize", "usercustomize", "ast", "json", "hashlib")
        sentinels_pypath = {m_name: td_p_path / f"pypath_{m_name}.sentinel" for m_name in pypath_mods}
        for m_name, sp_file in sentinels_pypath.items():
            (plant_pypath / f"{m_name}.py").write_bytes(_make_nonexiting_sentinel_payload(sp_file, f"PYTHONPATH:{m_name}"))

        def _r12_pypath_on() -> tuple[bool, str]:
            for sp_file in sentinels_pypath.values():
                if sp_file.exists():
                    sp_file.unlink()
            # Negative control A: -I -S -B import probe with same PYTHONPATH -> CUSTOMIZE_LOADED=False, 0/5 sentinels
            probe_neg = (
                "import json, ast, hashlib, sys; "
                "print('CUSTOMIZE_LOADED=' + str(('sitecustomize' in sys.modules) or ('usercustomize' in sys.modules)))"
            )
            p_imp = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "-c", probe_neg],
                cwd=str(ROOT),
                env=_clean_child_env({"PYTHONPATH": str(plant_pypath)}),
                capture_output=True,
                text=True,
                timeout=60,
            )
            fired_imp = [m_name for m_name, sp_file in sentinels_pypath.items() if sp_file.exists()]
            for sp_file in sentinels_pypath.values():
                if sp_file.exists():
                    sp_file.unlink()
            imp_ok = (
                p_imp.returncode == 0
                and "CUSTOMIZE_LOADED=False" in p_imp.stdout
                and (not fired_imp)
            )
            if not imp_ok:
                return True, (
                    f"R13 negative import probe failed: rc={p_imp.returncode} fired={fired_imp} "
                    f"stdout={p_imp.stdout[-200:]!r} stderr={p_imp.stderr[-200:]!r}"
                )
            # Negative control B: -I -S -B verify.py --stage0-only with same PYTHONPATH -> STAGE0_ONLY_PASSED, 0/5 sentinels
            p_env = subprocess.run(
                [sys.executable, "-I", "-S", "-B", str(ROOT / "verify.py"), "--stage0-only"],
                cwd=str(ROOT),
                env=_clean_child_env({"PYTHONPATH": str(plant_pypath)}),
                capture_output=True,
                text=True,
                timeout=60,
            )
            fired_v = [m_name for m_name, sp_file in sentinels_pypath.items() if sp_file.exists()]
            for sp_file in sentinels_pypath.values():
                if sp_file.exists():
                    sp_file.unlink()
            clean_isolated = (
                p_env.returncode == 0
                and "STAGE0_ONLY_PASSED" in p_env.stdout
                and "ALL_STAGES_PASSED" not in p_env.stdout
                and "INTERPRETER:" in p_env.stdout
                and "flags=I,S,B" in p_env.stdout
            )
            if (not fired_v) and clean_isolated:
                return False, f"rc_imp={p_imp.returncode} rc_v={p_env.returncode} sentinels=0/5 CUSTOMIZE_LOADED=False"
            return True, (
                f"R13 (-I -S -B + PYTHONPATH) stage0 control failed: fired={fired_v} rc={p_env.returncode} "
                f"stdout={p_env.stdout[-200:]!r} stderr={p_env.stderr[-200:]!r}"
            )

        def _r12_pypath_off() -> tuple[bool, str]:
            for sp_file in sentinels_pypath.values():
                if sp_file.exists():
                    sp_file.unlink()
            # Positive control (environment-independent, keeps -S so hostile .pth cannot run while PYTHONPATH is active):
            # BOTH sitecustomize and usercustomize sentinels MUST be written; fail closed if either is missing.
            p_pos = subprocess.run(
                [sys.executable, "-S", "-B", "-c", "import sitecustomize, usercustomize"],
                cwd=str(ROOT),
                env=_clean_child_env({"PYTHONPATH": str(plant_pypath)}),
                capture_output=True,
                text=True,
                timeout=60,
            )
            site_hit = sentinels_pypath["sitecustomize"].exists()
            user_hit = sentinels_pypath["usercustomize"].exists()
            for sp_file in sentinels_pypath.values():
                if sp_file.exists():
                    sp_file.unlink()
            if site_hit and user_hit:
                return True, f"rc={p_pos.returncode} sentinels=2/2(sitecustomize,usercustomize)"
            return False, (
                f"VACUOUS: -S positive control missing required sentinel(s) "
                f"(sitecustomize={site_hit}, usercustomize={user_hit}, rc={p_pos.returncode}, stderr={p_pos.stderr.strip()!r})"
            )

        kt_r12_pypath_ok, kt_r12_pypath_msg = gr.run_kill_test(
            "B13_R12_trusted_start_pythonpath_guard",
            _r12_pypath_on,
            _r12_pypath_off,
        )
        _req(kt_r12_pypath_ok, kt_r12_pypath_msg)
        r12_control_records.append(kt_r12_pypath_msg)

    # B13-R13 entry-flag exit-3 control: keep -S (safe inside hostile .pth venvs) while omitting -I -> must exit 3
    expected_incompat = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"

    def _r13_entry_flags_on() -> tuple[bool, str]:
        p_bad = subprocess.run(
            [sys.executable, "-S", "-B", str(ROOT / "verify.py"), "--stage0-only"],
            cwd=str(ROOT),
            env=_clean_child_env(),
            capture_output=True,
            text=True,
            timeout=60,
        )
        if (
            p_bad.returncode == 3
            and expected_incompat in p_bad.stdout
            and "STAGE0_ONLY_PASSED" not in p_bad.stdout
            and "ALL_STAGES_PASSED" not in p_bad.stdout
        ):
            return False, f"rc={p_bad.returncode} refused=INCOMPATIBLE_ENVIRONMENT"
        return True, (
            f"B13-R13 entry-flag guard failed: rc={p_bad.returncode} "
            f"stdout={p_bad.stdout[-200:]!r} stderr={p_bad.stderr[-200:]!r}"
        )

    def _r13_entry_flags_off() -> tuple[bool, str]:
        p_ok = subprocess.run(
            [sys.executable, "-I", "-S", "-B", str(ROOT / "verify.py"), "--stage0-only"],
            cwd=str(ROOT),
            env=_clean_child_env(),
            capture_output=True,
            text=True,
            timeout=60,
        )
        if (
            p_ok.returncode == 0
            and "STAGE0_ONLY_PASSED" in p_ok.stdout
            and "INCOMPATIBLE_ENVIRONMENT" not in p_ok.stdout
        ):
            return True, f"rc={p_ok.returncode} accepted=STAGE0_ONLY_PASSED"
        return False, (
            f"B13-R13 clean -I -S -B stage0 check failed: rc={p_ok.returncode} "
            f"stdout={p_ok.stdout[-200:]!r} stderr={p_ok.stderr[-200:]!r}"
        )

    kt_r13_ef_ok, kt_r13_ef_msg = gr.run_kill_test(
        "B13_R13_entry_flags_guard",
        _r13_entry_flags_on,
        _r13_entry_flags_off,
    )
    _req(kt_r13_ef_ok, kt_r13_ef_msg)
    r12_control_records.append(kt_r13_ef_msg)

    orig_r2_names = ["C4", "C7", "C8", "C9", "C10"]
    extra_r2_names = [
        "R7-Pin",
        "R7-Schema",
        "R7-Type",
        "R7-PDF",
        "R7-HoleTS",
        "R13-SymlinkDir",
    ]
    if hasattr(os, "mkfifo"):
        extra_r2_names.append("R13-NonRegFIFO")
    extra_r2_names.extend([
        "R9-EmptyDir",
        "R9-PycacheDir",
        "R9-Hardlink",
        "R10-Manifest",
        "R11-SysPath",
        "R11-Shadow",
        "R12-TrustedStartPYTHONPATH",
        "R13-EntryFlags",
    ])
    all_r2_names = orig_r2_names + extra_r2_names
    print(f"  PASS Stage 4 (B13-R12/R13 shadow/PYTHONPATH/entry-flag diagnostics): {len(r12_control_records)} controls verified ({'; '.join(r12_control_records[-3:])})")
    print(
        f"  PASS Stage 4: {len(nc_outcomes)}/{len(nc_outcomes)} automated + 14/14 isolated domain controls + "
        f"{len(all_r2_names)}/{len(all_r2_names)} R2 kill tests "
        f"({len(orig_r2_names)} domain + {len(extra_r2_names)} B13-R7/R9/R10/R11/R12/R13) rejected "
        f"(R2 kill tests PASS: {', '.join(all_r2_names)})"
    )

    print("Stage 5 Endpoint Tree Snapshot Invariance Check")
    snap1 = snapshot(ROOT)
    _req(snap0 == snap1, "Bundle directory tree or file hashes changed between start and end snapshots")
    print(
        f"  PASS Stage 5: ENDPOINT_SNAPSHOT_UNCHANGED=1 ({len(snap1[0])} dirs, {len(snap1[1])} files identical before and after run; endpoint snapshot only)"
    )
    print(interp_banner)
    print("ALL_STAGES_PASSED")
    return 0
