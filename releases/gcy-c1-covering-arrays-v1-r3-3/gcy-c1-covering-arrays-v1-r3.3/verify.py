#!/usr/bin/env python3
"""Top-level pure-stdlib offline trust-root entrypoint for gcy-c1-covering-arrays-v1-r3.3 (v1.2.3; B13-R7 / B13-R9 / B13-R10 / B13-R11 / B13-R12 / B13-R12-5 / B13-R13).

Threat Model & External Trust Root (C1-R16-01 / C1-R17-01 / C1-R17-B12-5 / B13-R12-5 / B13-R13):
In scope: a clean Python 3 interpreter invoked with -I and -S (sole supported command:
`python3 -B -O -I -S verify.py`) plus the archive SHA-256 obtained from a trusted channel
(Zenodo record or sidecar), because the root verifier cannot authenticate itself.
Out of scope: invocation without -I or -S, and a modified interpreter. Startup hooks
(such as `.pth` files, `sitecustomize.py`, and `usercustomize.py`) are only excluded when
`-S` is given (with `-I`). At entry, before any import other than `sys` and `os`, missing
`-I` or `-S` prints `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`
and exits 3.
As defense in depth, verify.py retains _trusted_start() (re-execing under -I -S -B with a
PYTHON*-free environment and GCY_TRUSTED_START preset-guard refusal before other imports,
sys.path sanitization, or Stage 0 checks).
Verification succeeds when the command exits 0 AND prints the exact terminal receipt line
`ALL_STAGES_PASSED` (preceded by the INTERPRETER banner).

Bootstrap & Stage 0 (B13-R11 / B13-R12 / B13-R12-5 / B13-R13):
After the entry flag check and _trusted_start(), strips '', '.', relative paths, and any path inside realpath(ROOT) from
sys.path. Then prints INTERPRETER banner and verifies exact pinned SHA-256 digests, exact directory
inventory (PINNED_DIRS), closed file inventory, single-link regular files (st_nlink == 1), strict
rejection of directory/file symlinks, __pycache__ directories, and non-regular filesystem objects
via os.walk(followlinks=False) + os.lstat downward, and strict canonical SHA256SUMS.txt grammar
BEFORE loading scripts/verify_bundle.py by explicit path via importlib.util.spec_from_file_location
(never adding scripts/ or ROOT to sys.path).
Pure Python 3 stdlib, zero AST assert statements.
The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run.
"""

from __future__ import annotations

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


def sanitize_sys_path_entries(
    entries: list[str],
    root_real: str,
    cwd_real: str,
    *,
    enabled: bool = True,
) -> list[str]:
    """Remove '', '.', relative entries, and any path inside realpath(ROOT) from sys.path (B13-R11.1)."""
    if not enabled:
        return list(entries)
    cleaned: list[str] = []
    root_prefix = root_real + os.sep
    for entry in entries:
        if entry in ("", ".") or not os.path.isabs(entry):
            continue
        try:
            er = os.path.realpath(entry)
        except OSError:
            continue
        if er == root_real or er.startswith(root_prefix):
            continue
        if er == cwd_real and (cwd_real == root_real or cwd_real.startswith(root_prefix)):
            continue
        cleaned.append(entry)
    return cleaned


def _bootstrap_sanitize_sys_path() -> str:
    sys.dont_write_bytecode = True
    root_abs = os.path.dirname(os.path.abspath(__file__))
    root_real = os.path.realpath(root_abs)
    cwd_real = os.path.realpath(os.getcwd())
    sys.path[:] = sanitize_sys_path_entries(list(sys.path), root_real, cwd_real, enabled=True)
    return root_abs


_ROOT_ABS = _bootstrap_sanitize_sys_path()

import hashlib  # noqa: E402
import importlib.util  # noqa: E402
import re  # noqa: E402
import stat  # noqa: E402
from pathlib import Path  # noqa: E402

HERE = Path(_ROOT_ABS)
SCRIPTS = HERE / "scripts"

# B13-R9.1 exact directory inventory
PINNED_DIRS: frozenset[str] = frozenset({"data", "paper", "scripts"})

# B13-R7 trust-root byte pin table (every package file except verify.py and SHA256SUMS.txt)
PINNED_FILE_SHA256: dict[str, str] = {
    'CITATION.cff': '6bdaa6e33a05e59757068837979499e0e0248381db8751cde1ec13696fc5e7f5',
    'FINDINGS-CLOSURE.md': '38832955e59b8437f34a39ae8187d40d345d926f5ade38b9fa178908b7935f5d',
    'LICENSE-CC-BY-4.0.txt': 'f8adeab40a7c958dad14d96ca1fd7cde6e527d9bc44ada69d34cb852b3843d27',
    'MANUSCRIPT.md': 'b276c90aa7aaeca192cecd3e3dd7eef04111a582f6d3efde6485d60fc041afcf',
    'README.md': '1b7966807c9bb3953c7574074ffc6007f20538680180052ed2df9e969dfa265c',
    'REVIEW-ALLOWLIST.md': '1084b59f3fb18dac2cad8fe7537c36d915c911ab8f64c166248ef091fdb81bc3',
    'claims.json': 'b4c89cdfa8138c82c3326174fde89085392d824650abb0ce3d8885d9cdf59373',
    'data/CA_195_4_14_3.MANIFEST.json': 'bc0912bee07d88e910dd07bb74cc3ae571eefd6871ec1dc7bb2dcf0effa79107',
    'data/CA_195_4_14_3.OBSTRUCTION.json': '5d78f7646f11fd55fc727dd0b0f2ad7fa60c4bfa87ff42c0159af3f8917758b3',
    'data/CA_195_4_14_3.txt': 'e30b30f5a3eaff8ddae87d57c4166412b05508c3cd3d7ebef38ac9e1b7d0a210',
    'data/CA_214_4_15_3.MANIFEST.json': '96f1e22e5fd80ccc8512bf0452effbcbc76499594baefeb7a0ce3c3fe00dce98',
    'data/CA_214_4_15_3.txt': '2c9c4d75935413119fe48cb0f7821e04d65c34ca06203e49734e07fb73ed8438',
    'data/CA_324_3_34_5.MANIFEST.json': 'f0b99c997f5b5f9a937ec3d5215d16b7432f6119d1cf40c26063671ad01f4fad',
    'data/CA_324_3_34_5.txt': '8ac28e678a0f941bd1dde3d663cca09305f58f20161b67b28f2c3a39fac42677',
    'data/CA_477_5_12_3.MANIFEST.json': '178b569cc9d47e0de75c4afa8373ca5084f59df11ed5b3019bf612afac857548',
    'data/CA_477_5_12_3.txt': 'e6daed281223a4fa0ab588bde0573e82f754335d4681c854b3a0f023fac48e8e',
    'data/CA_94_5_17_2.MANIFEST.json': '1e35ebaf7611c99ea44e97f8e79641e67363d52a4b5ac5d61ce4890fa86010b6',
    'data/CA_94_5_17_2.txt': 'c2e4768a5d5aa067d96093c8f60349a8bde4ae8ef278e7f3305db66b1b4dd143',
    'data/INCUMBENT-LEDGER.json': '8e34cc8dee6660bc6a89fae3cea0fd9a5ddfc206f19bd0abf9ffbcc3ecfcd650',
    'paper/gcy-c1-covering-arrays-v1-r3.3.log': '90238a18e4703b5ecc9b101ca317a59aad83dd275857ff7d63199600ec56bcd3',
    'paper/gcy-c1-covering-arrays-v1-r3.3.pdf': 'e589fde5827a147f4adc8bc3def827b7e6ee6e1eb7a19fd3a11de04b1780e3d7',
    'paper/gcy-c1-covering-arrays-v1-r3.3.tex': '1efd0cace84fdc8d9be34bc328be3c3a792fb931a400e2c5a3a7653252c966a8',
    'scripts/gcy_claims.py': '6d048f4ecf193d105eda793d1de6fede7154e9012098c725f74f5b85c898aa5b',
    'scripts/gcy_receipts.py': '945d9c1a61d848cfa8f7dabce5b17b18edab9b58e961351a0f9f7e01da930503',
    'scripts/verify_bundle.py': '53f9b9600beaa4a15694df3fe92d51b788c487353723006157686c6969727971',
    'scripts/verify_ca.py': 'de2bf598b0b319eb77000388801365df07fa5af1bb429cfb9c85c1ac7d06b7bc',
}


def interpreter_banner() -> str:
    """Format the B13-R12 INTERPRETER receipt banner."""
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
                    return False, [], [], f"GCY-CTRL-NONREGULAR: non-directory object rejected: {rel}"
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


def check_pinned_bytes(
    root: Path,
    *,
    override: dict[str, bytes] | None = None,
    expected_digests: dict[str, str] = PINNED_FILE_SHA256,
    expected_dirs: frozenset[str] = PINNED_DIRS,
    enforce: bool = True,
    reject_symlinks: bool = True,
    reject_nonregular: bool = True,
    reject_hardlinks: bool = True,
    check_dirs: bool = True,
) -> tuple[bool, str]:
    """Verify exact directory inventory, single-link regular files, and trust-root SHA-256 pins."""
    if not enforce:
        return True, "byte-pin check disabled"

    ok_w, rel_dirs, rel_files, err_w = walk_regular_tree(
        root,
        reject_symlinks=reject_symlinks,
        reject_nonregular=reject_nonregular,
        reject_hardlinks=reject_hardlinks,
        reject_pycache_dirs=check_dirs,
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

    actual_files: set[str] = set()
    for rel in rel_files:
        if rel.endswith((".pyc", ".pyo")) or "__pycache__" in Path(rel).parts:
            return False, f"GCY-CTRL-BYTE-PIN: forbidden bytecode/cache artifact: {rel}"
        if rel not in ("verify.py", "SHA256SUMS.txt"):
            actual_files.add(rel)

    if "SHA256SUMS.txt" not in rel_files:
        return False, "GCY-CTRL-BYTE-PIN: SHA256SUMS.txt missing"
    if "verify.py" not in rel_files:
        return False, "GCY-CTRL-BYTE-PIN: verify.py missing"

    expected_set = set(expected_digests.keys())
    missing = sorted(expected_set - actual_files)
    extra = sorted(actual_files - expected_set)
    if missing or extra:
        return False, f"GCY-CTRL-BYTE-PIN: file inventory mismatch missing={missing} extra={extra}"

    for rel, exp_sha in sorted(expected_digests.items()):
        raw = override[rel] if (override and rel in override) else (root / rel).read_bytes()
        got_sha = hashlib.sha256(raw).hexdigest()
        if got_sha != exp_sha:
            return False, f"GCY-CTRL-BYTE-PIN: SHA-256 mismatch on {rel} (got {got_sha}, expected {exp_sha})"

    return True, f"{len(expected_digests)}/{len(expected_digests)} trust-root byte pins and {len(expected_dirs)}/{len(expected_dirs)} dirs verified"


def check_manifest_grammar(
    root: Path,
    *,
    expected_digests: dict[str, str] = PINNED_FILE_SHA256,
) -> tuple[bool, str]:
    """Verify strict canonical SHA256SUMS.txt grammar and 1-to-1 digest match before loading any package module (B13-R11.2)."""
    sums_path = root / "SHA256SUMS.txt"
    if not sums_path.is_file():
        return False, "GCY-CTRL-MANIFEST: SHA256SUMS.txt missing"
    sums_bytes = sums_path.read_bytes()
    if b"\r" in sums_bytes:
        return False, "GCY-CTRL-MANIFEST: CR/CRLF line endings rejected in SHA256SUMS.txt"
    try:
        sums_txt = sums_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        return False, f"GCY-CTRL-MANIFEST: non-UTF-8 SHA256SUMS.txt: {exc}"
    if not sums_txt or not sums_txt.endswith("\n"):
        return False, "GCY-CTRL-MANIFEST: SHA256SUMS.txt must be non-empty and LF-terminated"

    manifest_line_re = re.compile(r"^([0-9a-f]{64})  ([^\s*][^\t\r\n]*)$")
    entries: dict[str, str] = {}
    ordered_rels: list[str] = []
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
            return False, "GCY-CTRL-MANIFEST: SHA256SUMS.txt must not list itself"
        if rel in entries:
            return False, f"GCY-CTRL-MANIFEST: duplicate entry in SHA256SUMS.txt: {rel}"
        entries[rel] = digest
        ordered_rels.append(rel)

    if ordered_rels != sorted(ordered_rels):
        return False, "GCY-CTRL-MANIFEST: SHA256SUMS.txt entries are not strictly sorted by path"

    expected_keys = set(expected_digests.keys()) | {"verify.py"}
    if set(entries.keys()) != expected_keys:
        return False, (
            f"GCY-CTRL-MANIFEST: SHA256SUMS.txt file set mismatch "
            f"missing={sorted(expected_keys - set(entries))} extra={sorted(set(entries) - expected_keys)}"
        )

    for rel, exp_sha in sorted(expected_digests.items()):
        if entries[rel] != exp_sha:
            return False, f"GCY-CTRL-MANIFEST: SHA256SUMS.txt digest mismatch vs pin on {rel}"

    verify_sha = hashlib.sha256((root / "verify.py").read_bytes()).hexdigest()
    if entries["verify.py"] != verify_sha:
        return False, "GCY-CTRL-MANIFEST: SHA256SUMS.txt digest mismatch on verify.py"

    return True, f"{len(entries)}/{len(entries)} SHA256SUMS.txt entries verified pre-import"


def _load_module_by_path(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load authenticated module {name} from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else list(argv)
    stage0_only = False
    if args == ["--stage0-only"]:
        stage0_only = True
    elif args:
        print(
            f"ERROR: unsupported arguments {args!r}; run 'python3 -B -O -I -S verify.py' (or '--stage0-only')",
            file=sys.stderr,
        )
        return 2

    banner = interpreter_banner()
    print(banner)
    ok_pin, msg_pin = check_pinned_bytes(HERE)
    if not ok_pin:
        print(f"FAIL Trust-Root Byte Pin: {msg_pin}", file=sys.stderr)
        return 1
    ok_man, msg_man = check_manifest_grammar(HERE)
    if not ok_man:
        print(f"FAIL Trust-Root Manifest: {msg_man}", file=sys.stderr)
        return 1
    if stage0_only:
        print(f"PASS Stage 0 (trust-root): {msg_pin}; {msg_man}")
        print(banner)
        print("STAGE0_ONLY_PASSED")
        return 0
    verify_bundle = _load_module_by_path("verify_bundle", SCRIPTS / "verify_bundle.py")
    return verify_bundle.main(interpreter_line=banner)


if __name__ == "__main__":
    raise SystemExit(main())
