#!/usr/bin/env python3
"""Independent offline verifier for a GCY Tier-2 Standalone Formal Lean Library archive.

Pure Python 3 standard library only, zero Python AST assert statements (safe under
`python -O -I`), and strictly zero writes inside the unpacked archive directory.

Checks performed:
  1. Required archive files (including declared license/notice files) and exact 1-to-1
     SHA256SUMS.txt cryptographic integrity (UTF-8, LF-only, no BOM, zero stray files).
  2. LIBRARY-INDEX.json byte/SHA-256 parity and theorem declaration inventory parity
     (preserving primed declaration names) plus zero byte-identical duplicate `.lean` files.
  3. Lean 4 proof-escape hygiene across every bundled `.lean` module (0 sorry/sorryAx,
     0 admit, 0 custom axioms, 0 native_decide, 0 ofReduceBool, 0 skipKernelTC,
     0 unsafe, 0 implemented_by, 0 partial, 0 extern).
  4. Import-resolution closure audit enforcing every non-standard `import` resolves either
     to a bundled `.lean` module or to an explicit provenance entry in `LIBRARY-INDEX.json`
     (`declared_external_imports`), with zero undeclared or stale external imports.
  5. Transitive import-closure duplicate public declaration collision audit enforcing zero
     undeclared duplicate-declaration clashes across any module's import closure (and zero
     stale entries in `declared_archival_overlaps`).
  6. Live standalone zero-Mathlib Lean 4 compilation with `-DwarningAsError=true` inside
     an isolated temporary directory (unless `--skip-lean` is passed).
  7. Cryptographic before/after directory snapshot confirming strictly zero writes inside
     the unpacked library folder.

Usage:
  python -O -I scripts/verify_library.py --skip-lean
  python -O -I scripts/verify_library.py --lean lean
  python -O -I scripts/verify_library.py --lean /path/to/lean
  python -O -I scripts/verify_library.py
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import pathlib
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

STD_IMPORT_ROOTS = frozenset({"Mathlib", "Std", "Init", "Lean", "Batteries", "Aesop", "Qq"})
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)", re.MULTILINE)
NS_RE = re.compile(r"^\s*(namespace|section|mutual|end)\b(.*)$")
DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped|nonrec)\s+)*"
    r"(theorem|lemma|axiom|def|abbrev|structure|inductive|opaque)\s+"
    r"([A-Za-z_][A-Za-z0-9_.'₀-₉′]*)(?=$|[\s:({\[,;@])(.*)$"
)
SORRY_RE = re.compile(r"\bsorry\b|\bsorryAx\b")
ADMIT_RE = re.compile(r"\badmit\b")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
REDUCE_BOOL_RE = re.compile(r"\bofReduceBool\b")
SKIP_KERNEL_RE = re.compile(r"\bskipKernelTC\b")
UNSAFE_RE = re.compile(r"\bunsafe\b")
IMPLEMENTED_BY_RE = re.compile(r"\bimplemented_by\b")
PARTIAL_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*partial\s+",
    re.MULTILINE,
)
EXTERN_ATTR_RE = re.compile(r'@\[[^\]]*\bextern\b|\bextern\s+"')


class VerificationError(RuntimeError):
    """Raised when an explicit verification precondition cannot be satisfied."""


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments(src: str) -> str:
    """Strip Lean 4 `-- ...` line comments and nested `/- ... -/` block comments, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def extract_signature(lines: list[str], start_idx: int, head_rest: str) -> str:
    buf = [head_rest[:1500]]

    def find_assign(s: str, init_depth: int) -> tuple[int, int]:
        d = init_depth
        j = 0
        m = len(s)
        while j < m:
            c = s[j]
            if c in "({[":
                d += 1
            elif c in ")}]":
                d = max(0, d - 1)
            elif d == 0 and c == ":" and j + 1 < m and s[j + 1] == "=":
                return j, d
            j += 1
        return -1, d

    pos, depth = find_assign(buf[0], 0)
    if pos >= 0:
        sig = buf[0][:pos]
    else:
        for k in range(start_idx + 1, min(len(lines), start_idx + 35)):
            ln = lines[k][:1500]
            if depth == 0 and ln.lstrip().startswith("|"):
                break
            pos, depth = find_assign(ln, depth)
            if pos >= 0:
                buf.append(ln[:pos])
                break
            if depth == 0 and re.search(r"\bwhere\b", ln):
                buf.append(ln.split("where", 1)[0])
                break
            buf.append(ln)
        sig = " ".join(buf)
    return re.sub(r"\s+", " ", sig).strip()


def parse_lean_text(text: str) -> dict:
    clean = strip_lean_comments(text)
    imports = sorted(set(IMPORT_RE.findall(clean)))
    sorry_cnt = len(SORRY_RE.findall(clean))
    admit_cnt = len(ADMIT_RE.findall(clean))
    native_cnt = len(NATIVE_DECIDE_RE.findall(clean))
    reduce_bool_cnt = len(REDUCE_BOOL_RE.findall(clean))
    skip_kernel_cnt = len(SKIP_KERNEL_RE.findall(clean))
    unsafe_cnt = len(UNSAFE_RE.findall(clean))
    implemented_by_cnt = len(IMPLEMENTED_BY_RE.findall(clean))
    partial_cnt = len(PARTIAL_DECL_RE.findall(clean))
    extern_cnt = len(EXTERN_ATTR_RE.findall(clean))

    lines = clean.splitlines()
    stack: list[tuple[str, str]] = []
    theorems: list[dict] = []
    public_decls: set[str] = set()
    axiom_decls = 0

    for idx, ln in enumerate(lines):
        if not ln:
            continue
        head = ln[:2000] if len(ln) > 2000 else ln
        s_strip = head.lstrip()
        if not s_strip:
            continue
        head_tok = s_strip.split(None, 1)[0]
        if head_tok in ("namespace", "section", "mutual", "end"):
            m_ns = NS_RE.match(head)
            if m_ns:
                kw = m_ns.group(1)
                rest_toks = m_ns.group(2).strip().split()
                rest = rest_toks[0] if rest_toks else ""
                if kw == "namespace":
                    stack.append(("namespace", rest))
                elif kw == "section":
                    stack.append(("section", rest))
                elif kw == "mutual":
                    stack.append(("mutual", ""))
                elif kw == "end" and stack:
                    if rest:
                        for s_i in range(len(stack) - 1, -1, -1):
                            if stack[s_i][1] == rest:
                                stack = stack[:s_i]
                                break
                        else:
                            stack.pop()
                    else:
                        stack.pop()
            continue

        if not (
            head_tok in (
                "theorem", "lemma", "axiom", "def", "abbrev", "structure", "inductive", "opaque",
                "private", "protected", "noncomputable", "unsafe", "partial", "local", "scoped", "nonrec",
            )
            or head_tok.startswith("@[")
        ):
            continue

        m_decl = DECL_START_RE.match(head)
        if m_decl:
            kind = m_decl.group(1)
            name = m_decl.group(2)
            rest = m_decl.group(3)
            prefix_mods = head[:m_decl.start(1)]
            ns_parts = [nm for (k, nm) in stack if k == "namespace" and nm]
            qname = ".".join(ns_parts + [name]) if ns_parts else name
            if not re.search(r"\bprivate\b", prefix_mods):
                public_decls.add(qname)
            if kind in ("theorem", "lemma"):
                sig = extract_signature(lines, idx, rest[:1500])
                sig_sha = hashlib.sha256(sig.encode("utf-8")).hexdigest()[:16]
                theorems.append({
                    "kind": kind,
                    "name": name,
                    "qualified_name": qname,
                    "sig_sha256": sig_sha,
                })
            elif kind == "axiom":
                axiom_decls += 1

    return {
        "imports": imports,
        "sorry_count": sorry_cnt,
        "admit_count": admit_cnt,
        "custom_axiom_count": axiom_decls,
        "native_decide_count": native_cnt,
        "reduce_bool_count": reduce_bool_cnt,
        "skip_kernel_count": skip_kernel_cnt,
        "unsafe_count": unsafe_cnt,
        "implemented_by_count": implemented_by_cnt,
        "partial_count": partial_cnt,
        "extern_count": extern_cnt,
        "theorems": theorems,
        "public_decls": public_decls,
    }


def build_bundled_module_map(lean_files: list[str]) -> dict[str, list[str]]:
    mod_map: dict[str, list[str]] = collections.defaultdict(list)
    for rel in sorted(lean_files):
        if rel.startswith("lean/") and rel.endswith(".lean"):
            parts = rel[len("lean/"):-len(".lean")].split("/")
            for k in range(len(parts)):
                mod_map[".".join(parts[k:])].append(rel)
    return mod_map


def detect_closure_collisions(
    lean_files: list[str],
    mod_map: dict[str, list[str]],
    imports_by_file: dict[str, list[str]],
    public_decls_by_file: dict[str, set[str]],
) -> dict[tuple[str, str], dict]:
    def resolve_imp(caller: str, mod: str) -> str | None:
        cands = mod_map.get(mod)
        if not cands:
            return None
        if len(cands) == 1:
            return cands[0]
        caller_parts = caller.split("/")
        caller_tree = caller_parts[1] if len(caller_parts) > 2 else ""
        same_tree = [c for c in cands if len(c.split("/")) > 2 and c.split("/")[1] == caller_tree]
        if same_tree:
            return sorted(same_tree)[0]
        core = [c for c in cands if c.startswith("lean/Core/")]
        if core:
            return sorted(core)[0]
        return sorted(cands)[0]

    def closure(start_rel: str) -> set[str]:
        vis: set[str] = set()
        stack = [start_rel]
        while stack:
            cur = stack.pop()
            for imp in imports_by_file.get(cur, []):
                if imp.split(".", 1)[0] in STD_IMPORT_ROOTS:
                    continue
                tgt = resolve_imp(cur, imp)
                if tgt and tgt not in vis:
                    vis.add(tgt)
                    stack.append(tgt)
        return vis

    pair_map: dict[tuple[str, str], dict] = {}
    for rel in sorted(lean_files):
        cl = closure(rel) | {rel}
        seen_q: dict[str, str] = {}
        for f in sorted(cl):
            for qn in sorted(public_decls_by_file.get(f, set())):
                if qn in seen_q and seen_q[qn] != f:
                    pair = (seen_q[qn], f) if seen_q[qn] < f else (f, seen_q[qn])
                    ent = pair_map.setdefault(pair, {"callers": set(), "decls": set()})
                    ent["callers"].add(rel)
                    ent["decls"].add(qn)
                else:
                    seen_q[qn] = f
    return pair_map


def snapshot_tree(root: pathlib.Path) -> tuple[dict[str, str], set[str]]:
    files: dict[str, str] = {}
    dirs: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(root):
        dp = pathlib.Path(dirpath)
        for d in dirnames:
            dirs.add(str((dp / d).relative_to(root)).replace("\\", "/"))
        for fn in filenames:
            fp = dp / fn
            rel = str(fp.relative_to(root)).replace("\\", "/")
            files[rel] = sha256_bytes(fp.read_bytes())
    return files, dirs


def build_lean_env(lean_exe: pathlib.Path, olean_dir: pathlib.Path | None = None) -> dict[str, str]:
    lean_dir = str(lean_exe.resolve().parent)
    env = dict(os.environ)
    old_path = env.get("PATH", "")
    env["PATH"] = f"{lean_dir}{os.pathsep}{old_path}" if old_path else lean_dir
    if olean_dir is not None:
        env["LEAN_PATH"] = str(olean_dir)
    return env


def probe_lean_version(lean_exe: pathlib.Path) -> tuple[bool, str]:
    env = build_lean_env(lean_exe)
    try:
        proc = subprocess.run(
            [str(lean_exe), "--version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            timeout=30,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        return False, str(exc)
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    banner = combined.splitlines()[0] if combined else ""
    return proc.returncode == 0, banner


def resolve_lean_binary(explicit_lean: str | None) -> pathlib.Path:
    """Resolve Lean 4 executable fail-closed for explicit paths/commands, or auto-detect."""
    if explicit_lean:
        cand = pathlib.Path(explicit_lean)
        if cand.is_file():
            return cand.resolve()
        has_sep = (os.sep in explicit_lean) or (os.altsep is not None and os.altsep in explicit_lean)
        if not has_sep:
            found = shutil.which(explicit_lean)
            if found:
                return pathlib.Path(found).resolve()
        raise VerificationError(f"LEAN_EXECUTABLE_NOT_FOUND: {explicit_lean}")

    env_bin = os.environ.get("LEAN_BIN", "").strip()
    if env_bin:
        cand = pathlib.Path(env_bin)
        if cand.is_file():
            return cand.resolve()
        has_sep = (os.sep in env_bin) or (os.altsep is not None and os.altsep in env_bin)
        if not has_sep:
            found = shutil.which(env_bin)
            if found:
                return pathlib.Path(found).resolve()
        raise VerificationError(f"LEAN_BIN_NOT_FOUND: {env_bin}")

    path_lean = shutil.which("lean")
    if path_lean:
        resolved = pathlib.Path(path_lean).resolve()
        ok, _ = probe_lean_version(resolved)
        if ok:
            return resolved

    home = pathlib.Path.home()
    elan_root = home / ".elan"
    candidates: list[pathlib.Path] = []
    tc_root = elan_root / "toolchains"
    if tc_root.is_dir():
        for exe in ("lean.exe", "lean"):
            candidates.append(tc_root / "leanprover--lean4---v4.34.1" / "bin" / exe)
        for sub in sorted(tc_root.iterdir()):
            if sub.is_dir() and sub.name != "leanprover--lean4---v4.34.1":
                for exe in ("lean.exe", "lean"):
                    candidates.append(sub / "bin" / exe)
    for exe in ("lean.exe", "lean"):
        candidates.append(elan_root / "bin" / exe)

    for cand in candidates:
        if cand.is_file():
            ok, _ = probe_lean_version(cand)
            if ok:
                return cand.resolve()

    raise VerificationError(
        "LEAN_NOT_FOUND: install Lean 4.34.1, pass --lean <path-or-cmd>, or pass --skip-lean"
    )


def main() -> int:
    t_start = time.perf_counter()
    parser = argparse.ArgumentParser(
        description="Verify a GCY Tier-2 Lean Library archive without writing inside it."
    )
    parser.add_argument(
        "--lean",
        type=str,
        default=None,
        help="Path or command name (resolved via PATH) for the Lean 4 executable.",
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help="Skip live Lean 4 compilation and run manifest, index, closure, collision, and hygiene checks only.",
    )
    args = parser.parse_args()

    root = pathlib.Path(__file__).resolve().parent.parent
    pre_snap = snapshot_tree(root)
    failures: list[str] = []

    sums_path = root / "SHA256SUMS.txt"
    index_path = root / "LIBRARY-INDEX.json"
    readme_path = root / "README.md"
    license_path = root / "LICENSE-CC-BY-4.0.txt"

    for req in (sums_path, index_path, readme_path, license_path):
        if not req.is_file():
            failures.append(f"MISSING_REQUIRED_FILE: {req.name}")
    if failures:
        elapsed = time.perf_counter() - t_start
        for msg in failures:
            print("FAIL:", msg)
        print(f"STATUS=FAIL elapsed_s={elapsed:.3f}")
        return 1

    # Stage 1: SHA256SUMS.txt 1-to-1 cryptographic manifest verification
    t_s1 = time.perf_counter()
    expected_sums: dict[str, str] = {}
    for ln in sums_path.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        parts = ln.split("  ", 1)
        if len(parts) != 2 or len(parts[0]) != 64:
            failures.append(f"MALFORMED_SHA256_LINE: {ln[:80]}")
            continue
        expected_sums[parts[1]] = parts[0]

    actual_files = sorted(
        p.relative_to(root).as_posix()
        for p in root.rglob("*")
        if p.is_file() and p.relative_to(root).as_posix() != "SHA256SUMS.txt"
    )
    if set(actual_files) != set(expected_sums.keys()):
        missing = sorted(set(expected_sums.keys()) - set(actual_files))
        stray = sorted(set(actual_files) - set(expected_sums.keys()))
        if missing:
            failures.append(f"MISSING_FILES_FROM_DISK: {missing[:10]}")
        if stray:
            failures.append(f"STRAY_FILES_NOT_IN_SHA256SUMS: {stray[:10]}")

    for rel in actual_files:
        raw = (root / rel).read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            failures.append(f"UTF8_BOM_FOUND: {rel}")
        if b"\r" in raw:
            failures.append(f"CRLF_FOUND: {rel}")
        actual_sha = sha256_bytes(raw)
        if expected_sums.get(rel) != actual_sha:
            failures.append(f"SHA256_MISMATCH: {rel}")
    dt_s1 = time.perf_counter() - t_s1

    # Stage 2: LIBRARY-INDEX.json reconciliation, Lean syntax hygiene, import closure, and collision audit
    t_s2 = time.perf_counter()
    idx_doc = json.loads(index_path.read_text(encoding="utf-8"))
    lib_id = str(idx_doc.get("library_id", ""))

    for extra_lic in idx_doc.get("additional_license_files", []):
        if not (root / str(extra_lic)).is_file():
            failures.append(f"MISSING_DECLARED_LICENSE_FILE: {extra_lic}")

    declared_ext_raw = idx_doc.get("declared_external_imports")
    if not isinstance(declared_ext_raw, list):
        failures.append("MISSING_DECLARED_EXTERNAL_IMPORTS_ARRAY")
        declared_ext_map: dict[str, dict] = {}
    else:
        declared_ext_map = {}
        for item in declared_ext_raw:
            if not isinstance(item, dict):
                failures.append("INVALID_DECLARED_EXTERNAL_IMPORT_ENTRY")
                continue
            mod = str(item.get("module", "")).strip()
            cat = str(item.get("category", "")).strip()
            src = str(item.get("source", "")).strip()
            if not mod or not cat or not src:
                failures.append(f"INCOMPLETE_DECLARED_EXTERNAL_IMPORT: {mod or '<empty>'}")
                continue
            if mod in declared_ext_map:
                failures.append(f"DUPLICATE_DECLARED_EXTERNAL_IMPORT: {mod}")
            declared_ext_map[mod] = item

    declared_ov_raw = idx_doc.get("declared_archival_overlaps", [])
    declared_ov_pairs: set[tuple[str, str]] = set()
    if not isinstance(declared_ov_raw, list):
        failures.append("INVALID_DECLARED_ARCHIVAL_OVERLAPS_ARRAY")
    else:
        for item in declared_ov_raw:
            if not isinstance(item, dict) or not isinstance(item.get("files"), list) or len(item["files"]) != 2:
                failures.append("INVALID_DECLARED_ARCHIVAL_OVERLAP_ENTRY")
                continue
            f_a, f_b = str(item["files"][0]).strip(), str(item["files"][1]).strip()
            reason = str(item.get("reason", "")).strip()
            if not f_a or not f_b or f_a == f_b or not reason:
                failures.append(f"INCOMPLETE_DECLARED_ARCHIVAL_OVERLAP: {f_a} <-> {f_b}")
                continue
            pair = (f_a, f_b) if f_a < f_b else (f_b, f_a)
            if pair in declared_ov_pairs:
                failures.append(f"DUPLICATE_DECLARED_ARCHIVAL_OVERLAP: {pair[0]} <-> {pair[1]}")
            declared_ov_pairs.add(pair)

    indexed_files = {entry["rel_path"]: entry for entry in idx_doc.get("files", [])}
    lean_files = sorted(rel for rel in actual_files if rel.endswith(".lean"))
    if set(lean_files) != set(indexed_files.keys()):
        failures.append(
            f"INDEX_LEAN_FILE_MISMATCH: disk={len(lean_files)} indexed={len(indexed_files)}"
        )

    mod_map = build_bundled_module_map(lean_files)
    observed_ext_mods: set[str] = set()
    undeclared_missing: list[str] = []
    seen_lean_hashes: dict[str, str] = {}
    imports_by_file: dict[str, list[str]] = {}
    public_decls_by_file: dict[str, set[str]] = {}

    re_qsig: set[tuple[str, str]] = set()
    re_ssig: set[tuple[str, str]] = set()
    total_raw_thms = 0
    zero_escape_fields = (
        "sorry_count",
        "admit_count",
        "custom_axiom_count",
        "native_decide_count",
        "reduce_bool_count",
        "skip_kernel_count",
        "unsafe_count",
        "implemented_by_count",
        "partial_count",
        "extern_count",
    )

    for rel in lean_files:
        raw = (root / rel).read_bytes()
        file_sha = sha256_bytes(raw)
        if file_sha in seen_lean_hashes:
            failures.append(f"DUPLICATE_IDENTICAL_LEAN_FILE: {rel} == {seen_lean_hashes[file_sha]}")
        else:
            seen_lean_hashes[file_sha] = rel

        txt = raw.decode("utf-8")
        parsed = parse_lean_text(txt)
        imports_by_file[rel] = parsed["imports"]
        public_decls_by_file[rel] = parsed["public_decls"]

        ent = indexed_files.get(rel)
        if ent is None:
            continue
        if ent["sha256"] != file_sha or ent["bytes"] != len(raw):
            failures.append(f"INDEX_HASH_OR_SIZE_MISMATCH: {rel}")
        for zero_field in zero_escape_fields:
            if parsed[zero_field] != 0:
                failures.append(f"NONZERO_{zero_field.upper()} in {rel}: {parsed[zero_field]}")
        if parsed["theorems"] != ent.get("theorems"):
            failures.append(
                f"THEOREM_LIST_MISMATCH in {rel}: parsed={len(parsed['theorems'])} "
                f"indexed={len(ent.get('theorems', []))}"
            )
        if parsed["imports"] != ent.get("imports"):
            failures.append(
                f"IMPORT_LIST_MISMATCH in {rel}: parsed={len(parsed['imports'])} "
                f"indexed={len(ent.get('imports', []))}"
            )
        for imp in parsed["imports"]:
            top = imp.split(".", 1)[0]
            if top in STD_IMPORT_ROOTS or imp in mod_map:
                continue
            if imp in declared_ext_map:
                observed_ext_mods.add(imp)
            else:
                undeclared_missing.append(f"{rel} -> {imp}")
        total_raw_thms += len(parsed["theorems"])
        for t in parsed["theorems"]:
            re_qsig.add((t["qualified_name"], t["sig_sha256"]))
            re_ssig.add((t["name"], t["sig_sha256"]))

    for miss in undeclared_missing:
        failures.append(f"UNDECLARED_MISSING_IMPORT: {miss}")
    for st in sorted(set(declared_ext_map.keys()) - observed_ext_mods):
        failures.append(f"STALE_DECLARED_EXTERNAL_IMPORT: {st}")

    # Transitive import-closure duplicate public declaration collision audit
    observed_collisions = detect_closure_collisions(lean_files, mod_map, imports_by_file, public_decls_by_file)
    undeclared_collisions = sorted(set(observed_collisions.keys()) - declared_ov_pairs)
    stale_overlaps = sorted(declared_ov_pairs - set(observed_collisions.keys()))
    for pair in undeclared_collisions:
        info = observed_collisions[pair]
        failures.append(
            f"UNDECLARED_CLOSURE_COLLISION: {pair[0]} <-> {pair[1]} "
            f"({len(info['decls'])} shared public decls in {sorted(info['callers'])[:3]})"
        )
    for pair in stale_overlaps:
        failures.append(f"STALE_DECLARED_ARCHIVAL_OVERLAP: {pair[0]} <-> {pair[1]}")

    summary = idx_doc.get("summary", {})
    if summary.get("lean_file_count") != len(lean_files):
        failures.append(
            f"SUMMARY_FILE_COUNT_MISMATCH: {summary.get('lean_file_count')} vs {len(lean_files)}"
        )
    if summary.get("total_structural_theorem_occurrences") != total_raw_thms:
        failures.append(
            f"SUMMARY_RAW_THM_MISMATCH: {summary.get('total_structural_theorem_occurrences')} vs {total_raw_thms}"
        )
    if summary.get("unique_structural_theorems_qsig") != len(re_qsig):
        failures.append(
            f"SUMMARY_QSIG_MISMATCH: {summary.get('unique_structural_theorems_qsig')} vs {len(re_qsig)}"
        )
    if summary.get("unique_structural_theorems_ssig") != len(re_ssig):
        failures.append(
            f"SUMMARY_SSIG_MISMATCH: {summary.get('unique_structural_theorems_ssig')} vs {len(re_ssig)}"
        )
    dt_s2 = time.perf_counter() - t_s2

    # Stage 3: Live zero-Mathlib Lean 4 compilation (strictly zero writes inside unpacked dir)
    t_s3 = time.perf_counter()
    live_compiled = 0
    compile_groups = idx_doc.get("live_compile_groups", [])
    if not args.skip_lean:
        try:
            lean_exe = resolve_lean_binary(args.lean)
        except VerificationError as exc:
            failures.append(str(exc))
            lean_exe = None

        if lean_exe is not None:
            ver_ok, lean_version_banner = probe_lean_version(lean_exe)
            if not ver_ok:
                failures.append(f"LEAN_VERSION_CHECK_FAIL: {lean_version_banner[:200]}")
            else:
                print(f"LEAN_VERSION={lean_version_banner}")
                for grp in compile_groups:
                    grp_name = grp["group"]
                    mods = grp["modules"]
                    with tempfile.TemporaryDirectory(prefix="gcy_lean_verify_") as tmp_s:
                        tmp_dir = pathlib.Path(tmp_s)
                        src_stage = tmp_dir / "src"
                        olean_dir = tmp_dir / "oleans"
                        src_stage.mkdir(parents=True, exist_ok=True)
                        olean_dir.mkdir(parents=True, exist_ok=True)
                        env = build_lean_env(lean_exe, olean_dir=olean_dir)
                        for mod_info in mods:
                            rel_src = mod_info["rel_path"]
                            mod_name = mod_info["module_name"]
                            dst = src_stage / f"{mod_name}.lean"
                            dst.write_bytes((root / rel_src).read_bytes())
                            cmd = [
                                str(lean_exe),
                                "-DwarningAsError=true",
                                "-R",
                                str(src_stage),
                                "-o",
                                str(olean_dir / f"{mod_name}.olean"),
                                str(dst),
                            ]
                            res = subprocess.run(
                                cmd,
                                capture_output=True,
                                text=True,
                                encoding="utf-8",
                                errors="replace",
                                env=env,
                                cwd=str(src_stage),
                                timeout=180,
                            )
                            if res.returncode != 0:
                                err_snip = (res.stdout + " " + res.stderr).strip()[:300].replace("\n", " | ")
                                failures.append(
                                    f"LEAN_COMPILE_FAIL [{grp_name}] {rel_src}: rc={res.returncode} {err_snip}"
                                )
                                break
                            live_compiled += 1
    dt_s3 = time.perf_counter() - t_s3

    # Stage 4: Zero-write check inside unpacked archive directory
    post_snap = snapshot_tree(root)
    if pre_snap != post_snap:
        failures.append("UNPACKED_DIR_MODIFIED_DURING_VERIFICATION")

    elapsed_total = time.perf_counter() - t_start

    if failures:
        print(
            f"LIBRARY={lib_id} STATUS=FAIL issues={len(failures)} "
            f"undeclared_missing_imports={len(undeclared_missing)} "
            f"undeclared_closure_collisions={len(undeclared_collisions)} "
            f"stage_s=({dt_s1:.3f},{dt_s2:.3f},{dt_s3:.3f}) elapsed_s={elapsed_total:.3f}"
        )
        for msg in failures[:30]:
            print("  -", msg)
        return 1

    print(
        f"LIBRARY={lib_id} STATUS=PASS "
        f"lean_files={len(lean_files)} raw_thms={total_raw_thms} "
        f"uniq_qsig={len(re_qsig)} uniq_ssig={len(re_ssig)} "
        f"sorry=0 admit=0 custom_axiom=0 native_decide=0 unsafe=0 implemented_by=0 partial=0 extern=0 "
        f"undeclared_missing_imports=0 declared_external_imports={len(declared_ext_map)} "
        f"undeclared_closure_collisions=0 declared_archival_overlaps={len(declared_ov_pairs)} "
        f"live_compiled={live_compiled} zero_writes=PASS "
        f"stage_s=({dt_s1:.3f},{dt_s2:.3f},{dt_s3:.3f}) elapsed_s={elapsed_total:.3f}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
