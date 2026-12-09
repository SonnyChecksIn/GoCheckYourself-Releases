#!/usr/bin/env python3
"""Top-level pure-stdlib offline verifier for gcy-p92-krajicek-rank-obstruction-v1-r3.3 (version 1.2.3).

Honest residual:
- Enforces isolated no-site startup (sys.flags.isolated == 1 and sys.flags.no_site == 1) before any
  import other than sys/os (exiting 3 with the exact retry command on wrong flags), then executes
  verbatim B13-R12 _trusted_start() re-exec (-I -S -B and PYTHON*-free env) as defense in depth
  before any package/stdlib imports, then independently verifies hardcoded trust-root SHA-256
  digests and exact file inventory BEFORE importing any bundle helper module, SHA256SUMS canonical
  uniqueness, exact finite design-space rank/survival computations, rational thresholds, closed JSON
  schemas, supplementary-output grammar, PDF structure and exact page-count match against Tectonic
  log, AST zero-assert across all Python files, endpoint tree snapshot invariance,
  approved_text_digests, REVIEW-ALLOWLIST.md quantifier sign-off, release_state, and
  gcy-claims-v2.5 / gcy-receipts-v1.2 parity with environment-independent non-vacuity kill tests.
- Run with python3 -B -O -I -S verify.py on a clean interpreter. Startup hooks (sitecustomize.py,
  usercustomize.py, and site-packages .pth files) are only excluded when -S is given with -I; exit 3
  means wrong interpreter or flags and names the exact retry command. In scope: clean interpreter
  invoked with -B -O -I -S (+ archive digest from a trusted channel). Out of scope: invocation
  without -I -S and a modified interpreter.
- Does not verify verbatim Proc. AMS 152 (2024) / arXiv source text reconciliation (OPEN).
- Visual typesetting inspection of the rendered PDF remains outside the offline Python verifier.
- Because verify.py and claims.json reside inside the archive, root cannot authenticate itself;
  obtain the external archive SHA-256 digest from a trusted channel (the Zenodo record or sidecar).

Zero AST assert statements, deterministic planted negative controls. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
Usage:
  python3 -B -O -I -S verify.py
  python3 -B -O -I -S verify.py --stage0-only
  python3 -B -O -I -S verify.py --fault bad_f2
  python3 -B -O -I -S verify.py --fault bad_fp_odd
  python3 -B -O -I -S verify.py --fault bad_threshold
  python3 -B -O -I -S verify.py --fault tamper_sha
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

# B13-R11 authenticated bootstrap: strip workspace/cwd entries from sys.path BEFORE any stdlib import.
sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.abspath(__file__))
_ROOT_ABS = os.path.abspath(ROOT)
_ROOT_REAL = os.path.realpath(ROOT)
_ROOT_ABS_SEP = _ROOT_ABS.rstrip(os.sep) + os.sep
_ROOT_REAL_SEP = _ROOT_REAL.rstrip(os.sep) + os.sep
_CLEAN_SYS_PATH: list[str] = []
for _sp in sys.path:
    if _sp in ("", "."):
        continue
    _sp_abs = os.path.abspath(_sp)
    _sp_real = os.path.realpath(_sp)
    if (
        _sp_abs == _ROOT_ABS
        or _sp_real == _ROOT_REAL
        or _sp_abs.startswith(_ROOT_ABS_SEP)
        or _sp_real.startswith(_ROOT_REAL_SEP)
    ):
        continue
    _CLEAN_SYS_PATH.append(_sp)
sys.path[:] = _CLEAN_SYS_PATH

import hashlib
import importlib.util
import re
import stat
from pathlib import Path
SLUG = "gcy-p92-krajicek-rank-obstruction-v1-r3.3"
VERSION = "1.2.3"
KNOWN_FAULTS = ("bad_f2", "bad_fp_odd", "bad_threshold", "tamper_sha")

# B13-R7 trust-root byte pinning: SHA-256 of EVERY file in the package EXCEPT verify.py and SHA256SUMS.txt.
# Verified BEFORE importing any script from scripts/.
PINNED_DIRS: frozenset[str] = frozenset({"data", "paper", "scripts", "scripts/supplementary"})

# PINNED_FILE_SHA256:START
PINNED_FILE_SHA256: dict[str, str] = {
    "CITATION.cff": "81cbc2a824d591bda7c66c7375e174ba2a8992173f6979e716c0e2cb20e0aa4d",
    "FINDINGS-CLOSURE.md": "eb23f57f9a78debd3c6d8803786217314e9d86d79ee0490c5ea8ccb21c0d8f92",
    "LICENSE-CC-BY-4.0.txt": "f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27",
    "MANUSCRIPT.md": "a8280b482566883780dbd415cc8bdd8b20f90777ba371386840ebdb07029ab85",
    "NOTICE.md": "791b38436e66950a01db6183ed1c60e21793a4c6bf99fce14a225bd86f220173",
    "README.md": "416f37d20e9ac41e878961fa5956683ff98ad334ed47be7506d2e17f0a28ae18",
    "REPORT.md": "a8280b482566883780dbd415cc8bdd8b20f90777ba371386840ebdb07029ab85",
    "REVIEW-ALLOWLIST.md": "83c87425e25a815b70ed5aeee7ddfb75788e6d3a8e12564cc835d2a2c1d5101d",
    "claims.json": "7ed49f0c9a857de2a9f835eeefbec6add278a890b5e4d89556f97c35d2b0729c",
    "data/claims.json": "00fb61acac78f613a55ff774de9c785ed881d8156a541cd7c223c7c962217985",
    "paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.log": "e2ccb567764ea200705cb68cc768c856071f99a1fa4e665415f8e68b28de471d",
    "paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.pdf": "8b625af7409710cf48c21f06c1200de8ef829dbe67f213af9ee8665ddd89d786",
    "paper/gcy-p92-krajicek-rank-obstruction-v1-r3.3.tex": "b491a628d9380337f16f5954ff3fe24576f68402d4aba6954e1ad5925d3aae3d",
    "scripts/gcy_claims.py": "41ff263d18292e03a4f165d2b02e1a02b18df0ecd9c93905949e7e309d0e13a6",
    "scripts/gcy_receipts.py": "945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503",
    "scripts/supplementary/php_rank_check-OUTPUT.txt": "6778cee6663560c221f106027a89d6db3d197600e055e7f192b4bfcbec721788",
    "scripts/supplementary/php_rank_check.py": "8dc6ad5a35266458fad9720c6b7c2d3a7b5b16aebf36ebe66b01d2198b133b53",
    "scripts/supplementary/php_rank_check_rref-OUTPUT.txt": "8faaea19539c6b509a113e1b450ff7725ee2175f8846ee91bbf1932f390bba2d",
    "scripts/supplementary/php_rank_check_rref.py": "22613a940e4eb81e7ad2e2101f2dc40e947398e2c38f3c8d8b4d1097d915f4ae",
    "scripts/supplementary/r1_param_checks-OUTPUT.txt": "0af993d6bae3348aeda93c9a03fa40b00a8b662498624e160e447aac30c80df4",
    "scripts/supplementary/r1_param_checks.py": "a49dcb63ba1c417be6fcf0e4408c7df08fc3d3bdde19b0594998ffb2d121a65f",
    "scripts/supplementary/second_read_params-OUTPUT.txt": "ddf12ae3919c4035c48860edb1bc7fd2e4802835dd39502862daa663f50b7265",
    "scripts/supplementary/second_read_params.py": "82fb1f8b6457356a8dfdbc5fbf83b5354a4eee7419a6fee97f3454144fa357fb",
    "scripts/supplementary/second_read_rank1_hunt-OUTPUT.txt": "f572c50c0919178a860bd19e1d4515d159715579c74f9183069d630ceb0c19ee",
    "scripts/supplementary/second_read_rank1_hunt.py": "9118c7297a051615233d0d5cf181bacd64baf7d13bf0b02eb861e28879fb0c2b",
    "scripts/supplementary/second_read_rank_attack-EXTRA-OUTPUT.txt": "38848db66da4da25fbb9010f2df6e9de49abdede918070c8fa1e6f4362f25277",
    "scripts/supplementary/second_read_rank_attack-OUTPUT.txt": "fd917555f7d8f71721789ed48811c2623b927e5d4ffe01ccd8a4f45af6b90a6b",
    "scripts/supplementary/second_read_rank_attack.py": "a9c5175645e0d7440c5b85a3cfa2079daafc6cb47c171e68eccf6ba2caaf1038",
    "scripts/verify_bundle.py": "9fdf86bdefe05a5b061d1c21658121e904f5784780f6a8eb0cab768dda049d90",
}
# PINNED_FILE_SHA256:END


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_trust_root(root_dir: str) -> None:
    """Verify exact bundle inventory and pinned SHA-256 digests BEFORE importing any scripts/* module."""
    base = Path(root_dir)
    require(stat.S_ISDIR(os.stat(base).st_mode), "Package root is not a directory")
    require(bool(PINNED_FILE_SHA256), "PINNED_FILE_SHA256 trust root is empty")
    require((base / "SHA256SUMS.txt").is_file(), "SHA256SUMS.txt missing")

    actual_dirs: set[str] = set()
    actual: set[str] = set()
    for dp, dns, fs in os.walk(base, followlinks=False):
        dns.sort()
        for d in list(dns):
            dp_sub = os.path.join(dp, d)
            rel_d = os.path.relpath(dp_sub, base).replace(os.sep, "/")
            if d == "__pycache__":
                raise ValueError(f"Forbidden __pycache__ directory present: {rel_d}")
            st_d = os.lstat(dp_sub)
            if os.path.islink(dp_sub) or stat.S_ISLNK(st_d.st_mode):
                raise ValueError(f"Forbidden symlink directory in bundle: {rel_d}")
            if not stat.S_ISDIR(st_d.st_mode):
                raise ValueError(f"Forbidden non-directory entry in bundle: {rel_d}")
            actual_dirs.add(rel_d)
        for f in sorted(fs):
            fp = os.path.join(dp, f)
            rel = os.path.relpath(fp, base).replace(os.sep, "/")
            st_f = os.lstat(fp)
            if os.path.islink(fp) or stat.S_ISLNK(st_f.st_mode):
                raise ValueError(f"Forbidden symlink file in bundle: {rel}")
            if not stat.S_ISREG(st_f.st_mode):
                raise ValueError(f"Forbidden non-regular file in bundle: {rel}")
            if st_f.st_nlink != 1:
                raise ValueError(f"Forbidden hardlinked file (st_nlink={st_f.st_nlink}) in bundle: {rel}")
            if f.endswith((".pyc", ".pyo")):
                raise ValueError(f"Forbidden compiled Python artifact: {rel}")
            if rel in ("SHA256SUMS.txt", "verify.py"):
                continue
            actual.add(rel)

    missing_dirs = sorted(set(PINNED_DIRS) - actual_dirs)
    extra_dirs = sorted(actual_dirs - set(PINNED_DIRS))
    require(not missing_dirs and not extra_dirs, f"Trust-root directory inventory mismatch: missing={missing_dirs} extra={extra_dirs}")

    expected = set(PINNED_FILE_SHA256.keys())
    missing = sorted(expected - actual)
    extra = sorted(actual - expected)
    require(not missing, f"Trust-root inventory missing file(s): {missing}")
    require(not extra, f"Trust-root inventory unexpected extra file(s): {extra}")

    for rel, exp_sha in sorted(PINNED_FILE_SHA256.items()):
        fp = base / rel
        require(fp.is_file(), f"Trust-root pinned file missing: {rel}")
        got_sha = hashlib.sha256(fp.read_bytes()).hexdigest()
        require(got_sha == exp_sha, f"Trust-root SHA-256 mismatch for {rel}: got {got_sha}, expected {exp_sha}")

    # B13-R10.3 exact canonical SHA256SUMS.txt grammar check at trust root (pre-import)
    sums_bytes = (base / "SHA256SUMS.txt").read_bytes()
    require(b"\r" not in sums_bytes, "SHA256SUMS.txt: CR/CRLF line endings forbidden (LF required)")
    try:
        sums_text = sums_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError(f"SHA256SUMS.txt: invalid UTF-8: {exc}")
    require(bool(sums_text) and sums_text.endswith("\n"), "SHA256SUMS.txt: empty or missing trailing LF")
    line_re = re.compile(r"^([0-9a-f]{64})  ([^\s*/](?:[^\r\n\t]*[^\s])?)$")
    listed_paths: list[str] = []
    listed_map: dict[str, str] = {}
    for lineno, ln in enumerate(sums_text[:-1].split("\n"), 1):
        m = line_re.fullmatch(ln)
        require(m is not None, f"SHA256SUMS.txt:{lineno}: non-canonical manifest line grammar")
        dig, rel = m.group(1), m.group(2)
        require(
            not (rel.startswith("./") or rel.startswith("/") or "//" in rel or "\\" in rel or ".." in rel.split("/")),
            f"SHA256SUMS.txt:{lineno}: non-canonical path {rel!r}",
        )
        require(rel != "SHA256SUMS.txt", f"SHA256SUMS.txt:{lineno}: must not self-list")
        require(rel not in listed_map, f"SHA256SUMS.txt:{lineno}: duplicate path {rel!r}")
        listed_map[rel] = dig
        listed_paths.append(rel)
    require(listed_paths == sorted(listed_paths), "SHA256SUMS.txt: manifest paths are not strictly sorted")
    expected_sums_paths = sorted(set(PINNED_FILE_SHA256.keys()) | {"verify.py"})
    require(listed_paths == expected_sums_paths, "SHA256SUMS.txt: path inventory mismatch against trust root")
    for rel, dig in listed_map.items():
        got = hashlib.sha256((base / rel).read_bytes()).hexdigest()
        require(got == dig, f"SHA256SUMS.txt: hash mismatch {rel}")


def _load_authenticated_module(mod_name: str, rel_path: str):
    full_path = os.path.join(ROOT, rel_path)
    spec = importlib.util.spec_from_file_location(mod_name, full_path)
    require(spec is not None and spec.loader is not None, f"Failed to build module spec for {rel_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def _load_bundle_modules():
    # B13-R11: load authenticated package modules strictly by absolute file path, never mutating sys.path.
    gc = _load_authenticated_module("gcy_claims", "scripts/gcy_claims.py")
    gr = _load_authenticated_module("gcy_receipts", "scripts/gcy_receipts.py")
    vb = _load_authenticated_module("verify_bundle", "scripts/verify_bundle.py")
    return gc, gr, vb


def ast_audit(gc) -> None:
    py_sources: dict[str, str] = {}
    for dp, dns, fs in os.walk(ROOT, followlinks=False):
        dns.sort()
        for d in dns:
            dp_sub = os.path.join(dp, d)
            st_d = os.lstat(dp_sub)
            if os.path.islink(dp_sub) or stat.S_ISLNK(st_d.st_mode) or not stat.S_ISDIR(st_d.st_mode):
                raise ValueError(f"AST audit rejected symlink/non-directory: {dp_sub}")
        for f in sorted(fs):
            fp = os.path.join(dp, f)
            st_f = os.lstat(fp)
            if os.path.islink(fp) or stat.S_ISLNK(st_f.st_mode) or not stat.S_ISREG(st_f.st_mode) or st_f.st_nlink != 1:
                raise ValueError(f"AST audit rejected symlink/non-regular/hardlinked file: {fp}")
            if f.endswith(".py"):
                rel = os.path.relpath(fp, ROOT).replace(os.sep, "/")
                py_sources[rel] = open(fp, encoding="utf-8").read()
    errs = gc.check_ast_zero_assert(py_sources)
    require(not errs, f"AST audit failed: {'; '.join(errs)}")


def verify_paper_and_notices(vb) -> None:
    pdf_path = os.path.join(ROOT, "paper", f"{SLUG}.pdf")
    log_path = os.path.join(ROOT, "paper", f"{SLUG}.log")
    require(os.path.isfile(pdf_path), "Missing paper PDF")
    require(os.path.isfile(log_path), "Missing paper LaTeX compile log")
    pdf_bytes = open(pdf_path, "rb").read()
    log_text = open(log_path, encoding="utf-8", errors="replace").read()
    errs = vb.validate_pdf_and_tex_log(pdf_bytes, log_text, expected_pages=vb.EXPECTED_PDF_PAGES, slug=SLUG)
    require(not errs, f"Paper PDF/log verification failed: {'; '.join(errs)}")

    notice = open(os.path.join(ROOT, "NOTICE.md"), encoding="utf-8").read()
    for req in (
        SLUG,
        "CC-BY-4.0",
        "Jan Krajíček",
        "arXiv:2301.10617v3",
        "arXiv:2609.35927v2",
        "TomzxCode/p-np",
    ):
        require(req in notice, f"NOTICE.md missing required attribution entry: {req}")


def _run_fault(fault: str) -> int:
    if fault not in KNOWN_FAULTS:
        print(
            f"ERROR: unknown fault name {fault!r}; valid faults: {', '.join(KNOWN_FAULTS)}",
            file=sys.stderr,
        )
        return 2

    try:
        verify_trust_root(ROOT)
        _, gr, vb = _load_bundle_modules()
        claims = gr.load_strict_json(os.path.join(ROOT, "data", "claims.json"), label="data/claims.json")
    except Exception as exc:
        print(f"ERROR: setup failed before fault injection: {exc}", file=sys.stderr)
        return 2

    if fault == "bad_f2":
        mutated = dict(claims, f_2="3/4")
        errs = vb.validate_data_claims_schema(mutated, check_math=True)
        kt_ok, kt_msg = gr.run_kill_test(
            "bad_f2",
            lambda: (not bool(errs), "; ".join(errs[:2])),
            lambda: (not bool(vb.validate_data_claims_schema(claims, check_math=True)), "unmutated claims"),
        )
        if errs and kt_ok:
            print(f"FAIL (expected planted fault bad_f2): {errs[0]} [{kt_msg}]")
            return 1
        print(f"ERROR: planted fault bad_f2 failed non-vacuity check: {kt_msg}", file=sys.stderr)
        return 2

    if fault == "bad_fp_odd":
        mutated = dict(claims, f_p_odd="(2p+1)/p^2")
        errs = vb.validate_data_claims_schema(mutated, check_math=True)
        kt_ok, kt_msg = gr.run_kill_test(
            "bad_fp_odd",
            lambda: (not bool(errs), "; ".join(errs[:2])),
            lambda: (not bool(vb.validate_data_claims_schema(claims, check_math=True)), "unmutated claims"),
        )
        if errs and kt_ok:
            print(f"FAIL (expected planted fault bad_fp_odd): {errs[0]} [{kt_msg}]")
            return 1
        print(f"ERROR: planted fault bad_fp_odd failed non-vacuity check: {kt_msg}", file=sys.stderr)
        return 2

    if fault == "bad_threshold":
        kt_ok, kt_msg = gr.run_kill_test(
            "bad_threshold",
            lambda: (vb.thresholds(7, claims["problem35_threshold_natural"]), "p >= 7 invalid"),
            lambda: (vb.thresholds(claims["problem35_threshold_base2"], claims["problem35_threshold_natural"]), "p >= 11 valid"),
        )
        if kt_ok:
            print(f"FAIL (expected planted fault bad_threshold): p >= 7 rejected [{kt_msg}]")
            return 1
        print(f"ERROR: planted fault bad_threshold failed non-vacuity check: {kt_msg}", file=sys.stderr)
        return 2

    if fault == "tamper_sha":
        kt_ok, diag, kt_msg = vb.run_tamper_sha_control(ROOT)
        if kt_ok and "hash mismatch README.md" in diag:
            print(f"FAIL (expected planted fault tamper_sha): {diag} [{kt_msg}]")
            return 1
        print(f"ERROR: planted fault tamper_sha failed non-vacuity check: diag={diag!r}, {kt_msg}", file=sys.stderr)
        return 2

    return 2


def _interpreter_line() -> str:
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


def main(argv: list[str]) -> int:
    if "--fault" in argv:
        if len(argv) != 2 or argv[0] != "--fault":
            print(
                f"ERROR: invalid --fault invocation; usage: verify.py --fault <{'|'.join(KNOWN_FAULTS)}>",
                file=sys.stderr,
            )
            return 2
        return _run_fault(argv[1])

    stage0_only = False
    if argv == ["--stage0-only"]:
        stage0_only = True
    elif argv:
        print(f"ERROR: unrecognized arguments: {argv!r}", file=sys.stderr)
        return 2

    interp_line = _interpreter_line()
    print(interp_line)

    try:
        verify_trust_root(ROOT)
    except (ValueError, OSError) as exc:
        print(f"[Stage 0 Bootstrap] FAIL: {exc}", file=sys.stderr)
        return 1

    if stage0_only:
        print(f"RECEIPT_PREAMBLE: {interp_line}")
        print(f"STAGE0_ONLY_OK: {SLUG}")
        return 0

    try:
        gc, _, vb = _load_bundle_modules()
        ast_audit(gc)
        verify_paper_and_notices(vb)
    except ValueError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    rc = vb.main([], interp_line=interp_line)
    if rc != 0:
        print("FAIL")
        return rc
    print("PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
