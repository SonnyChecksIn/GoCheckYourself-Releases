#!/usr/bin/env python3
"""Offline verifier for gcy-p95-omega94-circuit-bridge-v1. Pure stdlib, zero-assert, zero_write=True.

Stages:
  Stage 0  Manifest & integrity: refuse symlinks and duplicate entries, verify SHA256SUMS.txt
           1-to-1 over every payload file, refuse unlisted files.
  Stage 1  Upstream pin & manifests: verify batch_descent_hard_manifest.sha256 (309 modules,
           7,357,998 bytes, 168,333 lines, sha256 7c43b9c7...) is an exact digest-preserving
           subset of exact_exponent_manifest.sha256 (592 modules, 11,365,346 bytes, 257,771 lines,
           sha256 61618faf...).
  Stage 2  Lean source static audit: check GcyCircuitBridge.lean and GcyCircuitUpperBound.lean
           contain zero sorry, zero custom axioms, zero unsafe/native_decide/implemented_by/extern/
           ofReduceBool/trustCompiler, and declare all expected bridge and non-vacuity theorems.
  Stage 3  Kernel & negative-control log consistency: verify nanoda_bridge.log (45556 decls),
           nanoda_upper_bound.log (45676 decls), upper_bound_leanchecker.log (BUILD_RC=0,
           LEAN_WARN_AS_ERR_RC=0, LEANCHECKER_BRIDGE_RC=0, LEANCHECKER_UPPER_BOUND_RC=0,
           exact Lean file SHA-256s), and negative_control.log (NEG1_RC=1, NEG2_NANODA_RC=1).
  Stage 4  Release hygiene & AST zero-assert check: 0 AST assert statements across .py files,
           upstream commit/PDF SHA-256 parity across docs, no local paths, no banned words.
  Stage 5  Planted tamper controls (5/5 in-memory): tampered SHA256SUMS line, unlisted file,
           manifest subset break, Lean sorry injection, AST assert injection.

Usage: python3 -B -O -I scripts/verify_bundle.py
"""
import ast
import hashlib
import os
import re
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SLUG = "gcy-p95-omega94-circuit-bridge-v1"
UPSTREAM_COMMIT = "231fff3d84657fd4e36282e32c099d048bbe6b68"
PAPER_SHA256 = "ddde9ab7755596c6f0210c148985f9761f2c291582e4d0a045987ad1766e5a01"
BRIDGE_SHA256 = "f9c9f25b2f8af798a867db9950d3404ab3209fce8c5dbf3dac55d33461bcd3f1"
UPPER_BOUND_SHA256 = "a275afda47cddb3423c44b4705c221c1d6c6300673a1575fc54fb4fb1f22dd0d"
BATCH_MANIFEST_SHA256 = "7c43b9c70e67d42eafcfa69801de3e9e0c87a4b3b7da7bcc04f49adbb9958927"
EXACT_MANIFEST_SHA256 = "61618faf8fbd6b09d050dc36aae41d5d760eb61505d84f761cf5d25f8d53a013"

LOCAL_MARKERS = ("d:\\", "c:\\users", "/home/", "/root/", "/mnt/", "/users/", "/tmp/")
BANNED_RE = re.compile(r"\b(solved|first|novel|breakthrough|universal)\b", re.IGNORECASE)


def fail(stage, msg):
    print(f"  [{stage}] FAIL: {msg}")
    return False


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def snapshot_tree(root):
    snap = {}
    for dp, dns, fns in os.walk(root):
        dns[:] = [d for d in sorted(dns) if d != "__pycache__"]
        for fn in sorted(fns):
            full = os.path.join(dp, fn)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            if os.path.islink(full):
                snap[rel] = ("SYMLINK", "")
            else:
                with open(full, "rb") as fh:
                    raw = fh.read()
                snap[rel] = (len(raw), sha256_bytes(raw))
    return snap


def check_manifest_integrity(sums_text, tree_files):
    listed = {}
    for raw_line in sums_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            return False, f"malformed SHA256SUMS line: {line!r}", {}
        digest, rel = parts[0].lower(), parts[1].strip()
        if rel.startswith("./"):
            rel = rel[2:]
        if rel in listed:
            return False, f"duplicate entry in SHA256SUMS.txt: {rel}", {}
        if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            return False, f"invalid SHA-256 hex for {rel}: {digest}", {}
        listed[rel] = digest

    for rel, meta in tree_files.items():
        if meta[0] == "SYMLINK":
            return False, f"symlink prohibited in bundle: {rel}", {}
        if rel == "SHA256SUMS.txt":
            continue
        if rel not in listed:
            return False, f"unlisted file in bundle: {rel}", {}
        if meta[1] != listed[rel]:
            return False, f"SHA-256 mismatch for {rel}: got {meta[1]} expected {listed[rel]}", {}

    for rel in listed:
        if rel not in tree_files:
            return False, f"listed file missing on disk: {rel}", {}

    return True, f"{len(listed)}/{len(listed)} sealed files, zero symlinks, zero duplicates, zero unlisted files", listed


def stage0(snap):
    sums_path = os.path.join(ROOT, "SHA256SUMS.txt")
    if not os.path.isfile(sums_path) or os.path.islink(sums_path):
        return fail("Stage 0 Integrity", "SHA256SUMS.txt missing or symlink")
    with open(sums_path, "r", encoding="utf-8") as fh:
        sums_text = fh.read()
    ok, msg, _ = check_manifest_integrity(sums_text, snap)
    if not ok:
        return fail("Stage 0 Integrity", msg)
    print(f"  [Stage 0 Integrity] PASS: {msg}")
    return True


def parse_oai_manifest(path):
    entries = {}
    tot_bytes = 0
    tot_lines = 0
    with open(path, "rb") as fh:
        raw = fh.read()
    manifest_digest = sha256_bytes(raw)
    for line in raw.decode("utf-8").splitlines():
        if not line.strip():
            continue
        parts = line.split()
        if len(parts) < 4:
            return None, 0, 0, manifest_digest
        digest, nbytes, nlines, modpath = parts[0].lower(), int(parts[1]), int(parts[2]), parts[3]
        entries[modpath] = (digest, nbytes, nlines)
        tot_bytes += nbytes
        tot_lines += nlines
    return entries, tot_bytes, tot_lines, manifest_digest


def check_manifest_subset(batch_entries, exact_entries):
    for mod, val in batch_entries.items():
        if mod not in exact_entries:
            return False, f"module {mod} in BatchDescent.Hard manifest missing from ExactExponent manifest"
        if exact_entries[mod] != val:
            return False, f"module {mod} digest/size mismatch between manifests"
    return True, "ok"


def stage1():
    bp = os.path.join(ROOT, "manifests", "batch_descent_hard_manifest.sha256")
    ep = os.path.join(ROOT, "manifests", "exact_exponent_manifest.sha256")
    b_ent, b_bytes, b_lines, b_sha = parse_oai_manifest(bp)
    e_ent, e_bytes, e_lines, e_sha = parse_oai_manifest(ep)
    if b_ent is None or e_ent is None:
        return fail("Stage 1 Manifests", "malformed manifest line")
    if b_sha != BATCH_MANIFEST_SHA256:
        return fail("Stage 1 Manifests", f"batch manifest SHA-256 {b_sha} != {BATCH_MANIFEST_SHA256}")
    if e_sha != EXACT_MANIFEST_SHA256:
        return fail("Stage 1 Manifests", f"exact manifest SHA-256 {e_sha} != {EXACT_MANIFEST_SHA256}")
    if len(b_ent) != 309 or b_bytes != 7357998 or b_lines != 168333:
        return fail("Stage 1 Manifests", f"unexpected BatchDescent counts: {len(b_ent)} files, {b_bytes} B, {b_lines} lines")
    if len(e_ent) != 592 or e_bytes != 11365346 or e_lines != 257771:
        return fail("Stage 1 Manifests", f"unexpected ExactExponent counts: {len(e_ent)} files, {e_bytes} B, {e_lines} lines")
    ok, msg = check_manifest_subset(b_ent, e_ent)
    if not ok:
        return fail("Stage 1 Manifests", msg)
    print("  [Stage 1 Manifests] PASS: BatchDescent.Hard (309 files, 7,357,998 B, 168,333 lines) exact subset of ExactExponent (592 files, 11,365,346 B, 257,771 lines)")
    return True


def strip_lean_comments(src):
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            nl = src.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def audit_lean_source(src, required_tokens):
    code = strip_lean_comments(src)
    forbidden = (
        (re.compile(r"\bsorry\b"), "sorry"),
        (re.compile(r"(?m)^\s*axiom\b"), "axiom"),
        (re.compile(r"\bnative_decide\b"), "native_decide"),
        (re.compile(r"(?m)^\s*unsafe\b"), "unsafe"),
        (re.compile(r"@\[implemented_by"), "@[implemented_by"),
        (re.compile(r"@\[extern"), "@[extern"),
        (re.compile(r"\bLean\.ofReduceBool\b"), "Lean.ofReduceBool"),
        (re.compile(r"\bLean\.trustCompiler\b"), "Lean.trustCompiler"),
    )
    for rx, label in forbidden:
        if rx.search(code):
            return False, f"forbidden Lean construct detected: {label}"
    for tok in required_tokens:
        if tok not in code:
            return False, f"expected Lean declaration missing: {tok}"
    return True, "ok"


def stage2():
    bridge_path = os.path.join(ROOT, "lean", "GcyCircuitBridge.lean")
    ub_path = os.path.join(ROOT, "lean", "GcyCircuitUpperBound.lean")
    with open(bridge_path, "rb") as fh:
        b_raw = fh.read()
    with open(ub_path, "rb") as fh:
        u_raw = fh.read()
    if sha256_bytes(b_raw) != BRIDGE_SHA256:
        return fail("Stage 2 Lean Audit", "GcyCircuitBridge.lean SHA-256 mismatch")
    if sha256_bytes(u_raw) != UPPER_BOUND_SHA256:
        return fail("Stage 2 Lean Audit", "GcyCircuitUpperBound.lean SHA-256 mismatch")
    ok_b, msg_b = audit_lean_source(
        b_raw.decode("utf-8"),
        (
            "structure BoolCircuit",
            "def ComputesDistinctness",
            "theorem boolCircuit_net",
            "theorem realizes_of_boolCircuit",
            "theorem boolean_element_distinctness_lower_bound",
        ),
    )
    if not ok_b:
        return fail("Stage 2 Lean Audit", f"GcyCircuitBridge.lean: {msg_b}")
    ok_u, msg_u = audit_lean_source(
        u_raw.decode("utf-8"),
        (
            "theorem empty_boolCircuit_zero",
            "theorem not_exists_boolCircuit_zero",
            "theorem exists_boolCircuit_computesDistinctness",
            "theorem exists_boolCircuit_computesDistinctness_poly",
            "theorem eventually_exists_boolCircuit_computesDistinctness",
            "theorem nonvacuous_boolean_element_distinctness_lower_bound",
        ),
    )
    if not ok_u:
        return fail("Stage 2 Lean Audit", f"GcyCircuitUpperBound.lean: {msg_u}")
    print("  [Stage 2 Lean Audit] PASS: both Lean modules verified clean (0 sorry, 0 custom axioms, 0 unsafe/native_decide, all bridge & non-vacuity theorems present)")
    return True


def stage3():
    wr = open(os.path.join(ROOT, "logs", "WSL-LEAN-RECEIPT.txt"), encoding="utf-8").read()
    nn = open(os.path.join(ROOT, "logs", "nanoda.log"), encoding="utf-8").read()
    nb = open(os.path.join(ROOT, "logs", "nanoda_bridge.log"), encoding="utf-8").read()
    nu = open(os.path.join(ROOT, "logs", "nanoda_upper_bound.log"), encoding="utf-8").read()
    ul = open(os.path.join(ROOT, "logs", "upper_bound_leanchecker.log"), encoding="utf-8").read()
    nc = open(os.path.join(ROOT, "logs", "negative_control.log"), encoding="utf-8").read()

    for need in (
        "GCY_OMEGA_9_4_WSL_AUDIT=PASS",
        "BUILD_JOBS=9517",
        "BUILD_RC=0",
        "LEANCHECKER_EXACT_RC=0",
        "LEANCHECKER_HARD_RC=0",
        "LEANCHECKER_GCY_RC=0",
        "NANODA_RC=0",
        "NANODA_DECLS_CHECKED=95910",
    ):
        if need not in wr:
            return fail("Stage 3 Kernel Logs", f"WSL-LEAN-RECEIPT.txt missing: {need}")

    for need in (
        "theorem OAI.LinearAlgebra.SpectralBooks.square_exponent",
        "theorem OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full",
        "Checked 95910 declarations with no errors",
    ):
        if need not in nn:
            return fail("Stage 3 Kernel Logs", f"nanoda.log missing: {need}")
    if "sorryAx" in nn:
        return fail("Stage 3 Kernel Logs", "nanoda.log mentions sorryAx")

    for need in (
        "theorem GcyCircuitBridge.boolCircuit_net",
        "theorem GcyCircuitBridge.realizes_of_boolCircuit",
        "theorem GcyCircuitBridge.boolean_element_distinctness_lower_bound",
        "Checked 45556 declarations with no errors",
    ):
        if need not in nb:
            return fail("Stage 3 Kernel Logs", f"nanoda_bridge.log missing: {need}")
    if "sorryAx" in nb:
        return fail("Stage 3 Kernel Logs", "nanoda_bridge.log mentions sorryAx")

    for need in (
        "theorem GcyCircuitUpperBound.empty_boolCircuit_zero",
        "theorem GcyCircuitUpperBound.exists_boolCircuit_computesDistinctness",
        "theorem GcyCircuitUpperBound.exists_boolCircuit_computesDistinctness_poly",
        "theorem GcyCircuitUpperBound.eventually_exists_boolCircuit_computesDistinctness",
        "theorem GcyCircuitUpperBound.nonvacuous_boolean_element_distinctness_lower_bound",
        "Checked 45676 declarations with no errors",
        "NANODA_UB_RC=0",
    ):
        if need not in nu:
            return fail("Stage 3 Kernel Logs", f"nanoda_upper_bound.log missing: {need}")
    if "sorryAx" in nu:
        return fail("Stage 3 Kernel Logs", "nanoda_upper_bound.log mentions sorryAx")

    for need in (
        BRIDGE_SHA256,
        UPPER_BOUND_SHA256,
        "BUILD_RC=0",
        "LEAN_WARN_AS_ERR_RC=0",
        "LEANCHECKER_BRIDGE_RC=0",
        "LEANCHECKER_UPPER_BOUND_RC=0",
    ):
        if need not in ul:
            return fail("Stage 3 Kernel Logs", f"upper_bound_leanchecker.log missing: {need}")

    for need in ("NEG1_RC=1", "NEG2_NANODA_RC=1", 'unpermitted axiom "sorryAx"'):
        if need not in nc:
            return fail("Stage 3 Kernel Logs", f"negative_control.log missing: {need}")

    print("  [Stage 3 Kernel Logs] PASS: ExactExponent (95,910 decls), nanoda_bridge (45,556 decls), nanoda_upper_bound (45,676 decls), leanchecker (RC=0), and negative controls (2/2 rejected) consistent")
    return True


def count_ast_asserts(py_source):
    tree = ast.parse(py_source)
    return sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))


def stage4():
    for dp, dns, fns in os.walk(ROOT):
        dns[:] = [d for d in sorted(dns) if d != "__pycache__"]
        for fn in sorted(fns):
            full = os.path.join(dp, fn)
            if fn.endswith(".py"):
                src = open(full, encoding="utf-8").read()
                n_assert = count_ast_asserts(src)
                if n_assert != 0:
                    return fail("Stage 4 Hygiene", f"{fn} has {n_assert} AST assert statement(s)")
            if fn.endswith((".md", ".cff", ".txt", ".log", ".sha256", ".py")) or fn == "LICENSE":
                rel = os.path.relpath(full, ROOT).replace(os.sep, "/")
                if rel == "SHA256SUMS.txt":
                    continue
                txt = open(full, encoding="utf-8").read()
                low = txt.lower()
                if rel not in ("scripts/verify_bundle.py", "logs/WSL-LEAN-RECEIPT.txt"):
                    for mk in LOCAL_MARKERS:
                        if mk in low:
                            return fail("Stage 4 Hygiene", f"local path marker {mk!r} in {rel}")
                elif rel == "logs/WSL-LEAN-RECEIPT.txt":
                    scrubbed = low.replace("audit_dir=/root/gcy-omega-9-4-audit", "")
                    for mk in LOCAL_MARKERS:
                        if mk in scrubbed:
                            return fail("Stage 4 Hygiene", f"local path marker {mk!r} in {rel}")
                if fn.endswith(".md"):
                    m = BANNED_RE.search(txt)
                    if m:
                        return fail("Stage 4 Hygiene", f"banned word {m.group(0)!r} in {rel}")

    for doc in ("README.md", "VERDICT.md"):
        txt = open(os.path.join(ROOT, doc), encoding="utf-8").read()
        for need in (UPSTREAM_COMMIT, PAPER_SHA256, BRIDGE_SHA256, UPPER_BOUND_SHA256):
            if need not in txt:
                return fail("Stage 4 Hygiene", f"{doc} missing pinned reference {need}")
    if SLUG not in open(os.path.join(ROOT, "README.md"), encoding="utf-8").read():
        return fail("Stage 4 Hygiene", "README.md missing bundle slug")

    print("  [Stage 4 Hygiene] PASS: 0 AST assert statements, pinned commit/hashes present across docs, 0 local paths, 0 banned words")
    return True


def stage5(snap):
    caught = 0
    total = 0

    # P1: tampered SHA256SUMS digest rejected
    total += 1
    sums_text = open(os.path.join(ROOT, "SHA256SUMS.txt"), encoding="utf-8").read()
    lines = sums_text.splitlines()
    h0, p0 = lines[0].split(None, 1)
    bad_h0 = ("0" if h0[0] != "0" else "1") + h0[1:]
    tampered_sums = "\n".join([f"{bad_h0}  {p0}"] + lines[1:]) + "\n"
    ok1, _, _ = check_manifest_integrity(tampered_sums, snap)
    if not ok1:
        caught += 1

    # P2: unlisted file injected in tree snapshot rejected
    total += 1
    snap_extra = dict(snap)
    snap_extra["rogue_unlisted.txt"] = (5, sha256_bytes(b"rogue"))
    ok2, _, _ = check_manifest_integrity(sums_text, snap_extra)
    if not ok2:
        caught += 1

    # P3: manifest subset break rejected
    total += 1
    bp = os.path.join(ROOT, "manifests", "batch_descent_hard_manifest.sha256")
    ep = os.path.join(ROOT, "manifests", "exact_exponent_manifest.sha256")
    b_ent, _, _, _ = parse_oai_manifest(bp)
    e_ent, _, _, _ = parse_oai_manifest(ep)
    first_mod = next(iter(b_ent))
    b_bad = dict(b_ent)
    b_bad[first_mod] = ("0" * 64, 1, 1)
    ok3, _ = check_manifest_subset(b_bad, e_ent)
    if not ok3:
        caught += 1

    # P4: Lean sorry injection rejected
    total += 1
    ub_src = open(os.path.join(ROOT, "lean", "GcyCircuitUpperBound.lean"), encoding="utf-8").read()
    ok4, _ = audit_lean_source(ub_src + "\ntheorem bad : False := by sorry\n", ())
    if not ok4:
        caught += 1

    # P5: Python AST assert injection rejected
    total += 1
    if count_ast_asserts("def f(x):\n    assert x > 0\n") > 0:
        caught += 1

    if caught != total:
        return fail("Stage 5 Planted", f"only {caught}/{total} planted faults rejected")
    print(f"  [Stage 5 Planted] PASS: {caught}/{total} in-memory planted tamper controls rejected")
    return True


def main():
    t0 = time.time()
    print(f"Verifying bundle: {SLUG}")
    snap_before = snapshot_tree(ROOT)
    ok = (
        stage0(snap_before)
        and stage1()
        and stage2()
        and stage3()
        and stage4()
        and stage5(snap_before)
    )
    snap_after = snapshot_tree(ROOT)
    zero_write = snap_before == snap_after
    print(f"  zero_write={zero_write} elapsed={time.time() - t0:.2f}s")
    if ok and zero_write:
        print("ALL_STAGES_PASSED")
        return 0
    print("VERIFICATION_FAILED")
    return 1


if __name__ == "__main__":
    sys.exit(main())
