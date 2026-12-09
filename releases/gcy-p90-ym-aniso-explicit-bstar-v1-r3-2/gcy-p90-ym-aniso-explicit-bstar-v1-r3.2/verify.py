#!/usr/bin/env python3
"""Trust-root offline verifier for gcy-p90-ym-aniso-explicit-bstar-v1-r3.2 (version 1.1.12).

Pure Python 3 standard library, zero AST assert statements. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
Supported invocation: run with -I -S on a clean interpreter (python3 -B -O -I -S verify.py or python3 -B -O -I -S verify.py --quick). Startup hooks (.pth files, sitecustomize.py, usercustomize.py) are only excluded when -S is given (together with -I); missing -I or -S exits 3 with INCOMPATIBLE_ENVIRONMENT naming the supported command. Obtain the archive SHA-256 digest from a trusted channel (Zenodo record or sidecar) because this root verifier cannot authenticate itself.
Retains B13-R12 _trusted_start() (re-execing under -I -S -B preserving -O with a PYTHON*-free environment and GCY_TRUSTED_START preset-guard refusal before any non-sys/os import) as defense in depth, together with B13-R11 authenticated bootstrap (stripping package directories and '' from sys.path before any non-sys/os import, verifying Stage 0 before loading authenticated scripts via importlib.util.spec_from_file_location), B13-R7 hardcoded per-file SHA-256 pinning, symlinked directory/file and non-regular
filesystem object guards (os.path.islink + os.lstat across both dns and fns), exact file
inventory, SHA256SUMS.txt integrity, absence of bytecode artifacts, and recursive AST
zero-assert across every .py file BEFORE loading scripts/verify_bundle.py or any other
bundle module (P90-R12-02).

Usage (from unpacked bundle root, on a clean interpreter with -I -S):
  python3 -B -O -I -S verify.py               # full supersolution + certificate replay (Stages 0..8)
  python3 -B -O -I -S verify.py --quick       # fast structural/semantic/control gate (Stages 0, 0b, 4b, 5..8)
  python3 -B -O -I -S verify.py --stage0-only # pre-import Stage 0 trust-root check only
"""
import sys, os
if sys.flags.isolated != 1 or sys.flags.no_site != 1:
    sys.stdout.write("INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter\n")
    sys.stdout.flush()
    os._exit(3)
_NEED_SITE = False
def _trusted_start():
    f = sys.flags
    clean_env = not any(k.startswith("PYTHON") for k in os.environ)
    ok = f.isolated and f.dont_write_bytecode and (f.no_site or _NEED_SITE) and clean_env
    if ok:
        return
    if os.environ.get("GCY_TRUSTED_START") == "1":
        sys.stderr.write("TRUSTED_START_FAILED: interpreter flags or environment not as required after re-exec\n")
        os._exit(1)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["GCY_TRUSTED_START"] = "1"
    args = [sys.executable, "-I", "-B"] + ["-O"] * f.optimize + ([] if _NEED_SITE else ["-S"])
    args += [os.path.abspath(sys.argv[0])] + sys.argv[1:]
    if os.name == "nt":
        os._exit(os.spawnve(os.P_WAIT, sys.executable, args, env))
    os.execve(sys.executable, args, env)
_trusted_start()

sys.dont_write_bytecode = True

_BOOTSTRAP_DIR = os.path.dirname(os.path.abspath(__file__))
_BOOTSTRAP_ROOT_NORM = os.path.normcase(os.path.normpath(_BOOTSTRAP_DIR))
_BOOTSTRAP_ROOT_REAL = os.path.normcase(os.path.realpath(_BOOTSTRAP_DIR))


def _bootstrap_is_pkg_path(entry):
    if not entry or entry in (".", "./"):
        return True
    norm = os.path.normcase(os.path.normpath(os.path.abspath(entry)))
    real = os.path.normcase(os.path.realpath(entry))
    for base, cand in ((_BOOTSTRAP_ROOT_NORM, norm), (_BOOTSTRAP_ROOT_REAL, real)):
        if cand == base or cand.startswith(base + os.sep):
            return True
    return False


sys.path[:] = [p for p in sys.path if not _bootstrap_is_pkg_path(p)]

import ast
import hashlib
import importlib.util
import re
import stat

SLUG = "gcy-p90-ym-aniso-explicit-bstar-v1-r3.2"
VERSION = "1.1.12"
ROOT = _BOOTSTRAP_DIR
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
STRICT_SHA256SUM_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\s*/](?:[^\r\n\t]*[^\s])?)$")

PINNED_DIRS = frozenset({"data", "figures", "scripts"})

PINNED_FILE_SHA256 = {
    'CITATION.cff': '37a0f40c0f73f1498306f7d63c5905c9a1952999e82da12345fa8db6a046c9ab',
    'FINDINGS-CLOSURE.md': '95426e7c73601dd244cb403b4e027bf25aff5f3cf756971b5ba71ddf8cd36e0a',
    'LICENSE-CC-BY-4.0.txt': 'f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27',
    'MANUSCRIPT.md': '655eb4a4c6852c6c45344eff48ba6e0d30bee8fa50e877ebda3333723256a82d',
    'README.md': '2eb855c654e40345fa0e0644fcacd11fe38dcdba2b986b92f1f6f5ea26f8afc8',
    'REVIEW-ALLOWLIST.md': '971e2af2f67dd49d0820081630f2fee336609481416e64b83fbf205c3fcaf3c0',
    'claims.json': 'f8e5a5831df94da25cd9362d564482fdeb20883ec23649aba759dc0880595829',
    'data/s3b_cert_U3.json': '3cabcaa92cacad404e7959570af8349dd526674d3aa28c45b577c100183614d1',
    'data/s3b_super_U3.json': '1c996a99d650f28964de853d770373fb2f35438bb5ba84768b9204e0566dc173',
    'data/stage2_cert_n3_robust.json': '5f2eac543f1f20d49ebbc533762746f16918d23edf59e07bb6acf9a1ef020c10',
    'data/stage2_cert_n4_robust.json': '68d0c626ed626a87391842946b0751859ea220a65f4001d03f4c7e482b254162',
    'data/stage3_cert_n3.json': '52e1a631c1b581c51730352f1b6355aaf75bd08c726e44ca36a9f67564c3556d',
    'data/stage3_cert_n4.json': 'c9e571fa62c59c11386abdca8e23601e3a863e557c76a13eda533f5ca2d8c814',
    'data/stage3_cert_n5.json': '01c3ad6afdcd49dd6747c90077233ff20f6420e0262b06a1abaea31527d87d5c',
    'data/stage3_cert_n6.json': '308735c37bc53153facfbc7bb42ccff67ee882de152e1f5d41d93f2f0c378f1e',
    'data/stage3_super_n3.json': '65fdb93393d673bf894f56f6a65577794e6e6ded1526d2cc64a3d620558e8a37',
    'data/stage3_super_n4.json': '65143a9035cbd902bbb54d6585e10c56ada89f19244e725322183d5baf072881',
    'data/stage3_super_n5.json': '2aa5f59ddd8859875841263c0390bcfc65af954cfefbba0f0b82bf95baff30bf',
    'data/stage3_super_n6.json': '143dc97657f777ca23a22a5b2960485b36f01e9a6103c8e7938ca023a62a1eab',
    'figures/fig1-bounds.svg': '8cc9a1880080c285ce1219c8791ececc98b89613eecf3382150143d5348de34d',
    'scripts/gcy_claims.py': '41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6',
    'scripts/gcy_receipts.py': '945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503',
    'scripts/make_figure.py': '0064b4425e6423e987bb0ec4a7e3ad638e6117e6f3f5499041282e538b229f40',
    'scripts/verify_bundle.py': 'bf75d629310abccfd4e7f8d12c54375079a57037c4f46365b6abcb76568e4342',
    'scripts/verify_s3b.py': '89657624c3abee7186a2f8ccb0494f7db169867697dcf18e76700a0e1c2405dc',
    'scripts/verify_ym_aniso.py': '64e7577b4ba1a1828ed689c352518ead482a57d6996763e991971c396b537460',
    'scripts/verify_ym_aniso_stage2.py': 'a3bd567fe82d5ffbf632e7c350ef8d7847f787ff9fced60b7eb1022a9479a3cb',
    'scripts/verify_ym_aniso_stage3.py': 'f7f09a5860cd7f67e97cc95e333bf9ab1a044d1ef52af61de59f236368399885',
}


def _is_bytecode_path(rel):
    parts = rel.replace("\\", "/").split("/")
    return rel.endswith((".pyc", ".pyo")) or "__pycache__" in parts


def _parse_sha256sums(root):
    p = os.path.join(root, "SHA256SUMS.txt")
    if not os.path.exists(p):
        return None, "SHA256SUMS.txt missing"
    st = os.lstat(p)
    if os.path.islink(p) or not stat.S_ISREG(st.st_mode):
        return None, "SHA256SUMS.txt is symlink or non-regular file"
    if st.st_nlink != 1:
        return None, f"SHA256SUMS.txt is hardlinked (st_nlink={st.st_nlink})"
    with open(p, "rb") as fh:
        raw = fh.read()
    if b"\r" in raw:
        return None, "SHA256SUMS.txt: CR/CRLF line endings forbidden (LF required)"
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return None, f"SHA256SUMS.txt: invalid UTF-8: {exc}"
    if not text or not text.endswith("\n"):
        return None, "SHA256SUMS.txt: empty or missing trailing LF"
    lines = text[:-1].split("\n")
    out = {}
    paths = []
    for lineno, line in enumerate(lines, 1):
        m = STRICT_SHA256SUM_LINE_RE.fullmatch(line)
        if not m:
            return None, f"SHA256SUMS.txt:{lineno}: non-canonical manifest line grammar: {line!r}"
        h, rel = m.group(1), m.group(2)
        if rel.startswith("./") or rel.startswith("/") or "//" in rel or "\\" in rel or ".." in rel.split("/"):
            return None, f"SHA256SUMS.txt:{lineno}: non-canonical path {rel!r}"
        if rel in out:
            return None, f"SHA256SUMS.txt:{lineno}: duplicate entry {rel!r}"
        out[rel] = h
        paths.append(rel)
    if not out:
        return None, "SHA256SUMS.txt empty"
    if paths != sorted(paths):
        return None, "SHA256SUMS.txt: manifest paths are not strictly sorted"
    return out, ""


def _interpreter_line():
    f = sys.flags
    fl = []
    if f.isolated:
        fl.append("I")
    if f.no_site:
        fl.append("S")
    if f.dont_write_bytecode:
        fl.append("B")
    if f.optimize:
        fl.append("O")
    return f"INTERPRETER: {sys.version.split()[0]} {sys.executable} flags={','.join(fl)}"


def _parse_cli_guard(args):
    i = 0
    seen_stage0 = False
    seen_other = False
    while i < len(args):
        a = args[i]
        if a == "--quick":
            seen_other = True
            i += 1
        elif a == "--stage0-only":
            seen_stage0 = True
            i += 1
        elif a == "--parity-extra":
            seen_other = True
            i += 1
            if i >= len(args):
                return "--parity-extra requires at least one file path"
            while i < len(args) and not args[i].startswith("--"):
                i += 1
        else:
            return f"forbidden or unknown CLI option: {a!r}"
    if seen_stage0 and seen_other:
        return "--stage0-only cannot be combined with other options"
    return ""


def _trust_root_preflight(root):
    errs = []
    actual_dirs = set()
    actual_files = set()
    for dp, dns, fs in os.walk(root, followlinks=False):
        dns.sort()
        keep_dns = []
        for d in dns:
            dp_child = os.path.join(dp, d)
            rel_d = os.path.relpath(dp_child, root).replace(os.sep, "/")
            st = os.lstat(dp_child)
            if os.path.islink(dp_child) or stat.S_ISLNK(st.st_mode):
                errs.append(f"forbidden symlinked directory: {rel_d}")
                continue
            if not stat.S_ISDIR(st.st_mode):
                errs.append(f"forbidden non-directory entry: {rel_d} (mode={oct(st.st_mode)})")
                continue
            if d == "__pycache__":
                errs.append(f"forbidden bytecode/pycache directory: {rel_d}")
            actual_dirs.add(rel_d)
            keep_dns.append(d)
        dns[:] = keep_dns

        for f in sorted(fs):
            fp = os.path.join(dp, f)
            rel = os.path.relpath(fp, root).replace(os.sep, "/")
            st = os.lstat(fp)
            if os.path.islink(fp) or stat.S_ISLNK(st.st_mode):
                errs.append(f"forbidden symlinked file: {rel}")
                continue
            if not stat.S_ISREG(st.st_mode):
                errs.append(f"forbidden non-regular filesystem object: {rel} (mode={oct(st.st_mode)})")
                continue
            if st.st_nlink != 1:
                errs.append(f"forbidden hardlinked regular file (st_nlink={st.st_nlink}): {rel}")
            actual_files.add(rel)
            if _is_bytecode_path(rel):
                errs.append(f"forbidden bytecode/pycache artifact: {rel}")

    exp_dirs = set(PINNED_DIRS)
    if actual_dirs != exp_dirs:
        errs.append(f"directory inventory mismatch (missing={sorted(exp_dirs - actual_dirs)}, extra={sorted(actual_dirs - exp_dirs)})")

    expected_pinned = set(PINNED_FILE_SHA256.keys())
    actual_non_meta = actual_files - {"SHA256SUMS.txt", "verify.py"}
    missing_files = sorted(expected_pinned - actual_non_meta)
    extra_files = sorted(actual_non_meta - expected_pinned)
    if missing_files:
        errs.append(f"missing pinned file(s): {missing_files}")
    if extra_files:
        errs.append(f"unexpected extra file(s): {extra_files}")

    # Verify hardcoded per-file SHA-256 digests BEFORE importing any sibling module
    disk_hashes = {}
    for rel, exp_h in sorted(PINNED_FILE_SHA256.items()):
        fp = os.path.join(root, rel)
        if not os.path.exists(fp):
            continue
        st = os.lstat(fp)
        if os.path.islink(fp) or not stat.S_ISREG(st.st_mode):
            errs.append(f"forbidden symlink or non-regular pinned file: {rel}")
            continue
        with open(fp, "rb") as fh:
            got_h = hashlib.sha256(fh.read()).hexdigest().lower()
        disk_hashes[rel] = got_h
        if got_h != exp_h:
            errs.append(f"pinned SHA-256 mismatch for {rel}: got {got_h}, expected {exp_h}")

    # Verify SHA256SUMS.txt strictly (including verify.py itself)
    tab, sum_err = _parse_sha256sums(root)
    if tab is None:
        errs.append(sum_err)
    else:
        exp_sums_keys = expected_pinned | {"verify.py"}
        if set(tab.keys()) != exp_sums_keys:
            errs.append(
                f"SHA256SUMS.txt key mismatch (missing={sorted(exp_sums_keys - set(tab))}, "
                f"extra={sorted(set(tab) - exp_sums_keys)})"
            )
        else:
            self_fp = os.path.join(root, "verify.py")
            self_st = os.lstat(self_fp)
            if os.path.islink(self_fp) or not stat.S_ISREG(self_st.st_mode):
                errs.append("verify.py is symlink or non-regular file")
            else:
                with open(self_fp, "rb") as fh:
                    self_h = hashlib.sha256(fh.read()).hexdigest().lower()
                disk_hashes["verify.py"] = self_h
                for rel, exp_h in sorted(tab.items()):
                    got_h = disk_hashes.get(rel)
                    if got_h is None:
                        errs.append(f"SHA256SUMS.txt target missing: {rel}")
                    elif got_h != exp_h:
                        errs.append(f"SHA256SUMS.txt mismatch for {rel}: got {got_h}, expected {exp_h}")

    # Recursive AST zero-assert check across every regular .py file in bundle
    for rel in sorted(f for f in actual_files if f.endswith(".py")):
        fp = os.path.join(root, rel)
        try:
            with open(fp, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=rel)
        except Exception as exc:
            errs.append(f"{rel}: Python parse error: {exc}")
            continue
        lines = sorted(node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert))
        if lines:
            errs.append(f"{rel}: AST assert statement(s) at line(s) {lines}")

    return errs


def _load_authenticated_module(mod_name, file_path):
    spec = importlib.util.spec_from_file_location(mod_name, file_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Failed to build module spec for {file_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def main(args):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    cli_err = _parse_cli_guard(args)
    if cli_err:
        print(f"TRUST_ROOT FAIL: {cli_err}", flush=True)
        return 1

    interp_line = _interpreter_line()
    print(interp_line, flush=True)

    errs = _trust_root_preflight(ROOT)
    if errs:
        print(f"TRUST_ROOT FAIL ({SLUG} v{VERSION}): fail-closed before loading bundle modules", flush=True)
        for e in errs[:20]:
            print(f"  FAIL {e}", flush=True)
        return 1

    print(
        f"TRUST_ROOT PASS ({SLUG} v{VERSION}): "
        f"{len(PINNED_FILE_SHA256)}/{len(PINNED_FILE_SHA256)} pinned files + SHA256SUMS.txt + symlink/lstat guards + recursive AST zero-assert verified pre-import",
        flush=True,
    )
    if "--stage0-only" in args:
        print(interp_line, flush=True)
        print(
            f"VERIFY_BUNDLE: STAGE 0 ONLY PASSED ({SLUG} v{VERSION}; pre-import trust-root check ONLY -- Stages 0b-8 skipped)",
            flush=True,
        )
        return 0

    scripts_dir = os.path.join(ROOT, "scripts")
    for mod_name in (
        "gcy_receipts",
        "gcy_claims",
        "verify_ym_aniso",
        "verify_ym_aniso_stage2",
        "verify_ym_aniso_stage3",
        "verify_s3b",
        "make_figure",
    ):
        _load_authenticated_module(mod_name, os.path.join(scripts_dir, f"{mod_name}.py"))
    verify_bundle = _load_authenticated_module("verify_bundle", os.path.join(scripts_dir, "verify_bundle.py"))
    return verify_bundle.main(args, interpreter_line=interp_line)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
