"""Standalone verifier for gcy-ym-massgap-statement v1.0.1."""
from __future__ import annotations

import os
import sys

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
            "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter\n"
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

import hashlib
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
FINAL_RECEIPT = "YM_STATEMENT_V101_VERIFIED_OK"
PACKAGE_VERSION = "v1.0.1"

PINNED_FILE_SHA256 = {
    "FINDINGS-CLOSURE.md": "a14297a2df776d42480a5e68ec86d53e304001b210ecd28c8de24177a2b0c8af",
    "NOTICE": "ed03c8201a442278f47b5682a6ebaf9eeffffafc1107c23cc645c72190d7d448",
    "README.md": "4eb724fc93f34c477ea44a1bd57b6ac35acf366ad477c3ff2b747fe41c88bf04",
    "YangMillsStatement.lean": "4e41a19244898ace4eae2ea956e08451aa2c341daf569d8ac62c1b65e67ee717",
    "lakefile.toml": "08e96bc2653eac38056d99b3442eca066f15a3e2d12763d3e18f2090b3db592c",
    "lean-toolchain": "d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b",
}

REQUIRED_FILES = (
    "FINDINGS-CLOSURE.md",
    "NOTICE",
    "README.md",
    "YangMillsStatement.lean",
    "lakefile.toml",
    "lean-toolchain",
    "verify.py",
)

EXPECTED_CLOSURE_IDS = ("YM-STMT-01", "YM-STMT-02", "YM-STMT-03")

FORBIDDEN_LEAN_TOKENS = (
    (r"\bsorry\b", "Lean 'sorry' placeholder forbidden"),
    (r"\badmit\b", "Lean 'admit' tactic forbidden"),
    (r"\baxiom\b", "Unchecked Lean 'axiom' declaration forbidden"),
    (r"\bnative_decide\b", "'native_decide' compiler-trust tactic forbidden"),
    (r"Lean\.ofReduceBool", "'Lean.ofReduceBool' trusted evaluator forbidden"),
    (r"Lean\.trustCompiler", "'Lean.trustCompiler' trusted compiler axiom forbidden"),
)

REQUIRED_LEAN_PATTERNS = (
    (r"^namespace\s+GcyYm\.Statement\b", "Missing namespace GcyYm.Statement"),
    (r"\bdef\s+IsSimple\b", "Missing GaugeGroup.IsSimple definition"),
    (r"\(\s*∃\s+X\s*∈\s*gauge\.lieAlgebra\s*,\s*∃\s+Y\s*∈\s*gauge\.lieAlgebra\s*,\s*X\s*\*\s*Y\s*-\s*Y\s*\*\s*X\s*≠\s*0\s*\)\s*∧", "Missing non-abelian Lie bracket commutativity guard in GaugeGroup.IsSimple"),
    (r"\bstructure\s+TraceTest\b", "Missing TraceTest structure"),
    (r"excludes\s+\(terms\s*:\s*List\s*\(ℂ\s*×\s*Track\)\)\s*:", "Missing TraceTest.excludes free-field exclusion field"),
    (r"\bstructure\s+YangMillsWitness\b", "Missing YangMillsWitness structure"),
    (r"\bdef\s+YangMillsMassGapStatement\b", "Missing YangMillsMassGapStatement definition"),
    (r"\btheorem\s+u1_not_isSimple\b", "Missing theorem u1_not_isSimple"),
    (r"\btheorem\s+wickProfile_fails_traceTest\b", "Missing theorem wickProfile_fails_traceTest"),
    (r"\btheorem\s+pure_power8_fails_shortDistance\b", "Missing theorem pure_power8_fails_shortDistance"),
    (r"\btheorem\s+free_field_not_witness\b", "Missing theorem free_field_not_witness"),
    (r"INTERPRETATION", "Missing explicit INTERPRETATION marker in Lean statement"),
)

BANNED_PROSE_PATTERNS = (
    r"\bsolved\b",
    r"\bbreakthrough\b",
    r"\buniversal\b",
)


def fail(msg: str, code: int = 1) -> "NoReturn":
    sys.stderr.write(f"VERIFY_FAIL: {msg}\n")
    raise SystemExit(code)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    h_obj = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h_obj.update(chunk)
    return h_obj.hexdigest()


def clean_subprocess_env() -> dict[str, str]:
    env = {}
    for k in ("PATH", "SystemRoot", "WINDIR", "COMSPEC", "TEMP", "TMP", "HOME", "LANG", "LC_ALL"):
        v = os.environ.get(k)
        if v is not None:
            env[k] = v
    return env


def parse_and_verify_stage0(root: pathlib.Path) -> dict[str, str]:
    sums_path = root / "SHA256SUMS.txt"
    if not sums_path.is_file() or sums_path.is_symlink():
        fail("Missing or symlinked SHA256SUMS.txt")
    st_sums = os.lstat(sums_path)
    if stat.S_ISLNK(st_sums.st_mode) or st_sums.st_nlink != 1:
        fail(f"SHA256SUMS.txt must be a regular non-hardlinked file (nlink={st_sums.st_nlink})")

    raw_sums = sums_path.read_bytes()
    if b"\r" in raw_sums:
        fail("SHA256SUMS.txt must use LF line endings only (CR forbidden)")
    try:
        text_sums = raw_sums.decode("utf-8")
    except UnicodeDecodeError as exc:
        fail(f"SHA256SUMS.txt is not valid UTF-8: {exc}")

    if text_sums and not text_sums.endswith("\n"):
        fail("SHA256SUMS.txt must end with newline")

    manifest: dict[str, str] = {}
    seen_order: list[str] = []
    for lineno, line in enumerate(text_sums.splitlines(), 1):
        m = re.fullmatch(r"([0-9a-f]{64})  ([^\s].*)", line)
        if not m:
            fail(f"Malformed SHA256SUMS.txt line {lineno}: {line!r}")
        digest, rel = m.group(1), m.group(2)
        if rel in manifest:
            fail(f"Duplicate entry in SHA256SUMS.txt: {rel}")
        if rel.startswith(("*", "./", "/")) or rel != rel.strip() or chr(92) in rel or ".." in pathlib.PurePosixPath(rel).parts:
            fail(f"Unsafe or non-canonical path in SHA256SUMS.txt: {rel}")
        manifest[rel] = digest
        seen_order.append(rel)

    if seen_order != sorted(seen_order):
        fail("SHA256SUMS.txt entries are not strictly sorted")

    if tuple(sorted(manifest.keys())) != tuple(sorted(REQUIRED_FILES)):
        fail(
            f"SHA256SUMS.txt file set mismatch: got {sorted(manifest.keys())}, "
            f"expected {sorted(REQUIRED_FILES)}"
        )

    on_disk_files: list[str] = []
    for cur_dir, dirs, files in os.walk(root, followlinks=False):
        cur_p = pathlib.Path(cur_dir)
        if dirs:
            fail(f"Unexpected subdirectories inside flat package: {sorted(dirs)}")
        for fn in files:
            fp = cur_p / fn
            st = os.lstat(fp)
            if stat.S_ISLNK(st.st_mode):
                fail(f"Symlink file forbidden inside package: {fp}")
            if st.st_nlink != 1:
                fail(f"Hardlinked file forbidden (nlink={st.st_nlink}): {fp}")
            if fn.endswith((".pyc", ".pyo")):
                fail(f"Bytecode file forbidden inside package: {fp}")
            rel = fp.relative_to(root).as_posix()
            if rel != "SHA256SUMS.txt":
                on_disk_files.append(rel)

    if sorted(on_disk_files) != sorted(REQUIRED_FILES):
        fail(
            f"Package file inventory mismatch: on disk {sorted(on_disk_files)}, "
            f"expected {sorted(REQUIRED_FILES)}"
        )

    for rel, exp_hash in manifest.items():
        actual = sha256_file(root / rel)
        if actual != exp_hash:
            fail(f"SHA-256 mismatch for {rel}: got {actual}, manifest has {exp_hash}")
        if rel in PINNED_FILE_SHA256 and actual != PINNED_FILE_SHA256[rel]:
            fail(
                f"Pinned SHA-256 mismatch for {rel}: got {actual}, "
                f"pinned {PINNED_FILE_SHA256[rel]}"
            )

    return manifest


def snapshot_tree(root: pathlib.Path) -> list[tuple[str, int, str]]:
    snap: list[tuple[str, int, str]] = []
    for cur_dir, dirs, files in os.walk(root, followlinks=False):
        cur_p = pathlib.Path(cur_dir)
        for d in sorted(dirs):
            dp = cur_p / d
            if dp.is_symlink():
                fail(f"Unexpected symlink dir during snapshot: {dp}")
            snap.append(("D:" + dp.relative_to(root).as_posix(), 0, ""))
        for fn in sorted(files):
            fp = cur_p / fn
            st = os.lstat(fp)
            if stat.S_ISLNK(st.st_mode):
                fail(f"Unexpected symlink file during snapshot: {fp}")
            rel = fp.relative_to(root).as_posix()
            snap.append(("F:" + rel, int(st.st_size), sha256_file(fp)))
    return sorted(snap)


def validate_lean_statement(lean_text: str) -> list[str]:
    errs: list[str] = []
    # Strip comments before checking forbidden tokens like sorry/admit/axiom in code
    code_lines: list[str] = []
    in_block = 0
    for line in lean_text.splitlines():
        i = 0
        out_chars: list[str] = []
        n = len(line)
        while i < n:
            if line[i : i + 2] == "/-":
                in_block += 1
                i += 2
                continue
            if line[i : i + 2] == "-/" and in_block > 0:
                in_block -= 1
                i += 2
                continue
            if in_block == 0 and line[i : i + 2] == "--":
                break
            if in_block == 0:
                out_chars.append(line[i])
            i += 1
        code_lines.append("".join(out_chars))
    code_only = "\n".join(code_lines)

    for pat, msg in FORBIDDEN_LEAN_TOKENS:
        if re.search(pat, code_only):
            errs.append(msg)

    for pat, msg in REQUIRED_LEAN_PATTERNS:
        if not re.search(pat, lean_text, flags=re.MULTILINE):
            errs.append(msg)

    # Guard against vacuous non-abelian requirement
    if re.search(r"def\s+IsSimple[^:=]*:=\s*True\b", code_only):
        errs.append("GaugeGroup.IsSimple must not be True")

    return errs


def validate_docs_and_closure(root: pathlib.Path, lean_text: str) -> None:
    toolchain_bytes = (root / "lean-toolchain").read_bytes()
    if toolchain_bytes != b"leanprover/lean4:v4.34.1\n":
        fail(f"Unexpected lean-toolchain bytes: {toolchain_bytes!r}")

    lakefile_raw = (root / "lakefile.toml").read_bytes()
    expected_lake = (
        b'name = "gcy-ym-massgap-statement"\n'
        b'version = "1.0.1"\n'
        b'defaultTargets = ["YangMillsStatement"]\n\n'
        b'[leanOptions]\n'
        b'autoImplicit = false\n\n'
        b'[[require]]\n'
        b'name = "mathlib"\n'
        b'git = "https://github.com/leanprover-community/mathlib4.git"\n'
        b'rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"\n\n'
        b'[[lean_lib]]\n'
        b'name = "YangMillsStatement"\n'
        b'srcDir = "."\n'
    )
    if lakefile_raw != expected_lake:
        fail("lakefile.toml does not match canonical pinned configuration")

    readme = (root / "README.md").read_text(encoding="utf-8")
    if f"**Version:** {PACKAGE_VERSION}" not in readme:
        fail("README.md version mismatch")
    if "not a proof or solution" not in readme.lower() or "statement only" not in readme.lower():
        fail("README.md must state explicitly that this is a problem statement only, not a solution")
    if "`TraceTest`" not in readme or "`INTERPRETATION`" not in readme:
        fail("README.md must explicitly identify TraceTest as an INTERPRETATION clause")
    if "python3 -B -O -I -S verify.py" not in readme or FINAL_RECEIPT not in readme:
        fail("README.md missing B13-R13 threat model or final receipt")

    for pat in BANNED_PROSE_PATTERNS:
        if re.search(pat, readme, flags=re.IGNORECASE):
            fail(f"Banned prose word matched {pat!r} in README.md")

    notice_raw = (root / "NOTICE").read_bytes()
    notice = notice_raw.decode("utf-8")
    expected_notice_fragments = (
        "gcy-ym-massgap-statement v1.0.1",
        "Arthur Jaffe and Edward Witten",
        "Lean 4 (leanprover/lean4:v4.34.1)",
        "d13f23b723b8a846827a245b89c10fc7d3f11612",
        "Apache License, Version 2.0",
        "CC BY 4.0",
        "does not claim or provide a proof",
        "Clay Millennium Prize Problem",
    )
    for frag in expected_notice_fragments:
        if frag not in notice:
            fail(f"NOTICE missing required clause: {frag!r}")
    if len(notice.splitlines()) != 16:
        fail(f"NOTICE unexpected line count: {len(notice.splitlines())} != 16")

    closure = (root / "FINDINGS-CLOSURE.md").read_text(encoding="utf-8")
    if f"**Version:** {PACKAGE_VERSION}" not in closure:
        fail("FINDINGS-CLOSURE.md version mismatch")

    for doc_name, doc_text in (("README.md", readme), ("FINDINGS-CLOSURE.md", closure), ("NOTICE", notice)):
        if re.search(r"\{ln_[a-zA-Z0-9_]+\}", doc_text):
            fail(f"Unfilled template placeholder found in {doc_name}")
        if "clay statement" in doc_text.lower():
            fail(f"Forbidden phrase 'Clay statement' found in {doc_name}")

    row_ids = re.findall(r"^\|\s*`(YM-STMT-\d+)`\s*\|", closure, flags=re.MULTILINE)
    if tuple(row_ids) != EXPECTED_CLOSURE_IDS:
        fail(f"FINDINGS-CLOSURE.md rows mismatch: got {tuple(row_ids)}, expected {EXPECTED_CLOSURE_IDS}")

    # Validate every backticked file:line anchor in README.md and FINDINGS-CLOSURE.md
    for doc_name, doc_text in (("README.md", readme), ("FINDINGS-CLOSURE.md", closure)):
        for target, lineno_s in re.findall(r"`([A-Za-z0-9._-]+\.(?:lean|md|toml|py)):(\d+)`", doc_text):
            tp = root / target
            if not tp.is_file():
                fail(f"{doc_name} anchor points to missing file {target}")
            lineno = int(lineno_s)
            lines = tp.read_text(encoding="utf-8").splitlines()
            if lineno < 1 or lineno > len(lines):
                fail(f"{doc_name} anchor {target}:{lineno} out of range (1..{len(lines)})")

    lean_errs = validate_lean_statement(lean_text)
    if lean_errs:
        fail("Static Lean check failed: " + "; ".join(lean_errs))


def run_negative_controls(root: pathlib.Path, lean_text: str) -> list[tuple[str, str]]:
    kills: list[tuple[str, str]] = []

    def record_kill(name: str, target: str, run_on, run_off) -> None:
        failed, detail_on = run_on()
        if failed:
            fail(f"Control {name} FAILED while active ({target}): {detail_on}")
        pos_ok, detail_off = run_off()
        if not pos_ok:
            fail(f"Control {name} VACUOUS/BROKEN when disabled ({target}): {detail_off}")
        kills.append((name, f"{detail_on} | off={detail_off}"))

    # 1. Stage-0 tamper control (unresealed & resealed NOTICE pinned check)
    def _stage0_on():
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td) / "pkg"
            shutil.copytree(root, td_p, symlinks=True)
            os.chmod(td_p, 0o700)
            for _cp in td_p.rglob("*"):
                os.chmod(_cp, 0o700 if _cp.is_dir() else 0o600)
            np = td_p / "NOTICE"
            np.write_text(np.read_text(encoding="utf-8") + "\nCORRUPTED\n", encoding="utf-8")
            # Even if attacker reseals SHA256SUMS.txt, PINNED_FILE_SHA256 must reject it
            lines = (td_p / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
            new_h = sha256_file(np)
            out = [f"{new_h}  NOTICE" if ln.endswith("  NOTICE") else ln for ln in lines]
            (td_p / "SHA256SUMS.txt").write_bytes(("\n".join(out) + "\n").encode("utf-8"))
            p = subprocess.run(
                [sys.executable, "-B", "-O", "-I", "-S", str(td_p / "verify.py"), "--stage0-only"],
                cwd=str(td_p),
                env=clean_subprocess_env(),
                capture_output=True,
                text=True,
                timeout=30,
            )
            if p.returncode == 0:
                return True, "Resealed corrupted NOTICE unexpectedly passed Stage 0"
            return False, f"Resealed NOTICE tampering rejected (rc={p.returncode})"

    def _stage0_off():
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td) / "pkg"
            shutil.copytree(root, td_p, symlinks=True)
            os.chmod(td_p, 0o700)
            for _cp in td_p.rglob("*"):
                os.chmod(_cp, 0o700 if _cp.is_dir() else 0o600)
            p = subprocess.run(
                [sys.executable, "-B", "-O", "-I", "-S", str(td_p / "verify.py"), "--stage0-only"],
                cwd=str(td_p),
                env=clean_subprocess_env(),
                capture_output=True,
                text=True,
                timeout=30,
            )
            if p.returncode != 0 or "STAGE0_VERIFIED_OK" not in p.stdout:
                return False, f"Clean temp copy failed Stage 0: rc={p.returncode}"
            return True, "Clean temp copy passed Stage 0"

    record_kill("STAGE0_PINNED_TAMPER", "verify.py:parse_and_verify_stage0", _stage0_on, _stage0_off)

    # 2. Planted Fault (a): drop non-abelian Lie bracket check in GaugeGroup.IsSimple
    def _fault_a_on():
        old_a = "(∃ X ∈ gauge.lieAlgebra, ∃ Y ∈ gauge.lieAlgebra,\n    X * Y - Y * X ≠ 0) ∧"
        if old_a not in lean_text:
            return True, "Fault A needle missing from source"
        mut = lean_text.replace(old_a, "True ∧", 1)
        errs = validate_lean_statement(mut)
        if not errs:
            return True, "Fault A (abelian IsSimple) unexpectedly passed validate_lean_statement"
        return False, f"Fault A rejected: {errs[0]}"

    def _fault_a_off():
        errs = validate_lean_statement(lean_text)
        if errs:
            return False, f"Clean Lean source failed validate_lean_statement: {errs}"
        return True, "Unmutated Lean source passed"

    record_kill("PLANTED_FAULT_A_IS_SIMPLE", "verify.py:validate_lean_statement", _fault_a_on, _fault_a_off)

    # 3. Planted Fault (b): drop TraceTest.excludes field
    def _fault_b_on():
        old_b = "  excludes (terms : List (ℂ × Track)) : ¬ traceTwo =ᶠ[𝓝[>] 0] wickProfile terms"
        if old_b not in lean_text:
            return True, "Fault B needle missing from source"
        mut = lean_text.replace(old_b, "", 1)
        errs = validate_lean_statement(mut)
        if not errs:
            return True, "Fault B (missing TraceTest.excludes) unexpectedly passed validate_lean_statement"
        return False, f"Fault B rejected: {errs[0]}"

    def _fault_b_off():
        errs = validate_lean_statement(lean_text)
        return (not errs), ("Unmutated Lean source passed" if not errs else str(errs))

    record_kill("PLANTED_FAULT_B_TRACE_EXCLUDES", "verify.py:validate_lean_statement", _fault_b_on, _fault_b_off)

    # 4. Planted sorry rejection
    def _fault_sorry_on():
        mut = lean_text + "\ntheorem planted_bad : False := by sorry\n"
        errs = validate_lean_statement(mut)
        if not errs:
            return True, "Planted sorry unexpectedly passed"
        return False, f"Planted sorry rejected: {errs[0]}"

    def _fault_sorry_off():
        errs = validate_lean_statement(lean_text)
        return (not errs), ("Unmutated Lean source passed" if not errs else str(errs))

    record_kill("PLANTED_FAULT_SORRY", "verify.py:validate_lean_statement", _fault_sorry_on, _fault_sorry_off)

    # 5 & 6. B13-R13 PYTHONPATH shadow + entry flags controls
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
            env_pp = clean_subprocess_env()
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
                [sys.executable, "-I", "-S", "-B", os.path.join(str(ROOT), "verify.py"), "--stage0-only"],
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
            env_pp = clean_subprocess_env()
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

    record_kill(
        "PYTHONPATH_SHADOW",
        "verify.py:_trusted_start",
        _r13_pp_on,
        _r13_pp_off,
    )

    def _r13_entry_on():
        expected_msg = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter"
        root_script = os.path.join(str(ROOT), "verify.py")
        env_clean = clean_subprocess_env()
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
        root_script = os.path.join(str(ROOT), "verify.py")
        p_ok = subprocess.run([sys.executable, "-B", "-O", "-I", "-S", root_script, "--stage0-only"], cwd=str(ROOT), env=clean_subprocess_env(), capture_output=True, text=True, timeout=60)
        if p_ok.returncode == 0 and "STAGE0_VERIFIED_OK" in p_ok.stdout:
            return True, "-B -O -I -S --stage0-only passed (confirming exit 3 above is strictly entry flags guard)"
        return False, f"clean -B -O -I -S failed: rc={p_ok.returncode} out={p_ok.stdout!r} err={p_ok.stderr!r}"

    record_kill(
        "ENTRY_FLAGS",
        "verify.py:_trusted_start",
        _r13_entry_on,
        _r13_entry_off,
    )

    return kills


def run_optional_lean(root: pathlib.Path) -> None:
    lake_exe = shutil.which("lake")
    if not lake_exe or not (root / ".lake").is_dir():
        fail("--lean requested, but either 'lake' is not on PATH or '.lake' cache is absent in this directory")
    p = subprocess.run([lake_exe, "build", "YangMillsStatement"], cwd=str(root), check=False)
    if p.returncode != 0:
        fail(f"lake build YangMillsStatement exited {p.returncode}")
    print("Lean live build: PASS")


def main(argv: list[str]) -> int:
    flags_str = ",".join(
        flag
        for flag, enabled in (
            ("I", bool(sys.flags.isolated)),
            ("S", bool(sys.flags.no_site)),
            ("B", bool(sys.flags.dont_write_bytecode)),
        )
        if enabled
    )
    print(f"INTERPRETER: exe={sys.executable} flags={flags_str}")
    if len(argv) == 2 and argv[1] == "--stage0-only":
        parse_and_verify_stage0(ROOT)
        print("STAGE0_VERIFIED_OK")
        return 0

    run_lean = False
    if len(argv) == 2 and argv[1] == "--lean":
        run_lean = True
    elif len(argv) != 1:
        fail(f"Unsupported arguments: {argv[1:]}")

    snap_before = snapshot_tree(ROOT)
    manifest = parse_and_verify_stage0(ROOT)
    print(f"Stage 0 manifest & pinned SHA-256 checks: PASS ({len(manifest)} files)")

    lean_text = (ROOT / "YangMillsStatement.lean").read_text(encoding="utf-8")
    validate_docs_and_closure(ROOT, lean_text)
    print("Static Lean AST/axiom/interpretation & closure ledger checks: PASS (3 closure IDs)")

    kills = run_negative_controls(ROOT, lean_text)
    print(f"Negative & planted controls: PASS ({len(kills)}/6)")
    for name, detail in kills:
        print(f"  - {name}: {detail}")

    if run_lean:
        run_optional_lean(ROOT)
    else:
        print("Lean live build: skipped (standalone static verification; pass --lean inside a Lake/.lake workspace)")

    snap_after = snapshot_tree(ROOT)
    if snap_after != snap_before:
        fail("Package directory was modified during verification")

    print(FINAL_RECEIPT)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
