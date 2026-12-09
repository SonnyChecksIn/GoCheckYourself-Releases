#!/usr/bin/env python3
"""Trust-root offline verifier for gcy-mlkem-family-v1.2.6 (ML-KEM-512, 768, C10C, 1024; version 1.2.6).

Pure Python 3.11+ standard library only, zero AST assert statements.
Supported invocation: run on a clean interpreter with -B -O -I -S:
  python3 -B -O -I -S verify_mlkem_family.py --no-exec
  python3 -B -O -I -S verify_mlkem_family.py --run-all
  python3 -B -O -I -S verify_mlkem_family.py --stage0-only

Startup hooks (.pth files, sitecustomize.py, usercustomize.py) are only excluded when -S is given
together with -I; omitting -I or -S prints INCOMPATIBLE_ENVIRONMENT naming the supported command
and exits with status 3. Obtain the archive SHA-256 digest from a trusted channel (Zenodo record
or sidecar on gocheckyourself.org), because this root verifier resides inside the archive and
cannot authenticate itself.

Retains B13-R12 _trusted_start() (re-execing under -I -S -B preserving -O with a PYTHON*-free
environment and GCY_TRUSTED_START preset-guard exit-1 refusal before any non-sys/os import) as
defense in depth, together with B13-R11 pre-import sys.path stripping, Stage-0 hardcoded per-file
SHA-256 pinning (PINNED_DIRS + PINNED_FILE_SHA256 + PINNED_INNER_ZIPS), symlink/non-regular/
hardlink/bytecode guards, strict canonical SHA256SUMS.txt grammar (B13-R10.3), recursive AST
zero-assert auditing BEFORE loading scripts/gcy_claims.py via importlib.util.spec_from_file_location,
computed FINDINGS-CLOSURE.md ledger count and anchor checks, environment-independent B13-R13 /
R12-4 startup and shadow controls, and an endpoint tree snapshot check (the unpacked package tree
paths, directories, and file hashes are identical before and after the run; this is an endpoint
snapshot and does not monitor transient writes during the run).
"""
import sys, os
if sys.flags.isolated != 1 or sys.flags.no_site != 1:
    sys.stdout.write("INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify_mlkem_family.py on a clean interpreter\n")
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

_SCRIPT_ABS = os.path.abspath(__file__)
_BOOTSTRAP_DIR = os.path.dirname(_SCRIPT_ABS)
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

import argparse
import ast
import copy
import hashlib
import importlib.util
import json
import pathlib
import re
import shutil
import stat
import subprocess
import tempfile
import zipfile

SLUG = "gcy-mlkem-family-v1.2.6"
VERSION = "1.2.6"
ROOT = _BOOTSTRAP_DIR
STRICT_SHA256SUM_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\s*/](?:[^\r\n\t]*[^\s])?)$")
LEDGER_ROW_RE = re.compile(r"^\|\s*`?([A-Z][A-Z0-9]*(?:-[A-Z0-9]+)*)`?\s*\|")
LEDGER_COUNT_RE = re.compile(
    r"(?<![\w,.\-])`?(\d+)`?(?:[- ]`?(?:exact|closure|finding|prior|distinct|individual)`?)*"
    r"[- ]`?(?:IDs?\b|ID\b|finding IDs?\b|closure entries\b|row closure ledger\b|-row closure\b)"
)
ANCHOR_RE = re.compile(r"`?([\w./-]+\.(?:md|py|tex|json|lean|cff|txt|log)):(\d+)(?:\s*[-–]\s*(\d+))?")

PINNED_DIRS = frozenset({"scripts"})

PINNED_INNER_ZIPS = {
    "gcy-mlkem768-dt-replay.zip": "f2345cffa1275259fe1612a76a712cef7e4b3ffb6eae8050576fd97993bea08f",
    "gcy-mlkem768-c10c-cert.zip": "9c4a840107c38ebc92ff792427e946932053d00323ece37872e374f23d6c7921",
    "gcy-mlkem1024-dt-replay.zip": "c767af305bd2e2b52b6c6281f98c9f4b4dff234a0d4b513f7fb701a0e3db34ac",
    "gcy-mlkem512-dt-proof-v1.2.zip": "a48ac1da04f6bf69af7fc858a18194c2e583eb47c78aec40ed3af3b8068d7446",
}

# BEGIN_PINNED_FILE_SHA256
PINNED_FILE_SHA256 = {
    "CHANGES-v1.2.6.md": "d7f6af851f33e75df1b0957f090fb7d636df1df715623cbf90a4868b6976c666",
    "CITATION.cff": "d82ec4b9e90f1b6ea07b3c02d09a927f4201ce3ec62d4ee24ec16ae8d491be86",
    "FINDINGS-CLOSURE.md": "fa31bf3532399e2ec2a20c660c163b4b6ebc4dd30cd251e8057c4ef47677d163",
    "LICENSE-CC-BY-4.0.txt": "485c9569f88b1f893356db62d1f13c8a5f9e01b8c56b10d75ff7846bc202ff46",
    "README.md": "341905d3642a31c7e87df29b5bf2698dfc7bef42d22fdaa8dbe79fbcb3339fd5",
    "RELEASE-CHECKLIST.md": "b89efeed30cfe9a839471a6b25738bc1579049b494b55a24c20f6b62dad36470",
    "SOURCES-AND-HASHES-PUBLIC.json": "af42d90587e6543d84051555988525e3d9ae54453afb220edd0d7ce5a22362d1",
    "THIRD-PARTY-NOTICES.md": "178cf3379143b065f176c1d4d7742e8a61dadf1196355d217621743820b6c7a5",
    "claims.json": "ad3b5b895453f1708005073a1069aa8510f7de82bd5776e2fd9e17a0d8f15fe3",
    "gcy-mlkem1024-dt-replay.zip": "c767af305bd2e2b52b6c6281f98c9f4b4dff234a0d4b513f7fb701a0e3db34ac",
    "gcy-mlkem512-dt-proof-v1.2.zip": "a48ac1da04f6bf69af7fc858a18194c2e583eb47c78aec40ed3af3b8068d7446",
    "gcy-mlkem768-c10c-cert.zip": "9c4a840107c38ebc92ff792427e946932053d00323ece37872e374f23d6c7921",
    "gcy-mlkem768-dt-replay.zip": "f2345cffa1275259fe1612a76a712cef7e4b3ffb6eae8050576fd97993bea08f",
    "mlkem-family-public.pdf": "8d9b3cd1e3c0fdee74a2c5f36c0c76ce5772784a316fa4d051713e65aa37ce56",
    "mlkem-family-public.tex": "cbce8712eefa94e2329ecc9b231fc9d36e81db033a792b6d23a1ee096efdb911",
    "scripts/gcy_claims.py": "29c38278cff674e39b8bbda463e78d7df1c53fe94a40dac7504ca5863dbe2353",
}
# END_PINNED_FILE_SHA256

VERBATIM_CREDIT_SENTENCE = (
    "Aurélie Duriez and Christophe Tommasini contributed the integer-only spectral verification design "
    "and the manifest-checked temporary-copy workflow. They also independently reviewed v1.2.3 of the "
    "ML-KEM family package."
)

VERBATIM_MIT_V8_SHA256 = "6ea048ae6ef046430c09d9ad61ee43c255d0e7879fe574070c4c8ac1932ea022"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _is_bytecode_path(rel: str) -> bool:
    parts = rel.replace("\\", "/").split("/")
    return rel.endswith((".pyc", ".pyo")) or "__pycache__" in parts


def _interpreter_line() -> str:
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


def _clean_child_env() -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env.pop("GCY_TRUSTED_START", None)
    return env


def _endpoint_tree_snapshot(root: str) -> str:
    h = hashlib.sha256()
    for dp, dns, fs in os.walk(root, followlinks=False):
        dns.sort()
        rel_d = os.path.relpath(dp, root).replace(os.sep, "/")
        h.update(f"D:{rel_d}\n".encode("utf-8"))
        for d in dns:
            dp_child = os.path.join(dp, d)
            rel_c = os.path.relpath(dp_child, root).replace(os.sep, "/")
            if os.path.islink(dp_child):
                h.update(f"LD:{rel_c}->{os.readlink(dp_child)}\n".encode("utf-8"))
        for f in sorted(fs):
            fp = os.path.join(dp, f)
            rel = os.path.relpath(fp, root).replace(os.sep, "/")
            if os.path.islink(fp):
                h.update(f"LF:{rel}->{os.readlink(fp)}\n".encode("utf-8"))
            else:
                with open(fp, "rb") as fh:
                    h.update(f"F:{rel}:{hashlib.sha256(fh.read()).hexdigest()}\n".encode("utf-8"))
    return h.hexdigest()


def _parse_sha256sums(root: str) -> tuple[dict[str, str] | None, str]:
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
    out: dict[str, str] = {}
    paths: list[str] = []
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


def _trust_root_preflight(root: str) -> tuple[list[str], dict[str, str]]:
    errs: list[str] = []
    actual_dirs: set[str] = set()
    actual_files: set[str] = set()
    for dp, dns, fs in os.walk(root, followlinks=False):
        dns.sort()
        keep_dns: list[str] = []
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
        errs.append(
            f"directory inventory mismatch (missing={sorted(exp_dirs - actual_dirs)}, "
            f"extra={sorted(actual_dirs - exp_dirs)})"
        )

    expected_pinned = set(PINNED_FILE_SHA256.keys())
    actual_non_meta = actual_files - {"SHA256SUMS.txt", "verify_mlkem_family.py"}
    missing_files = sorted(expected_pinned - actual_non_meta)
    extra_files = sorted(actual_non_meta - expected_pinned)
    if missing_files:
        errs.append(f"missing pinned file(s): {missing_files}")
    if extra_files:
        errs.append(f"unexpected extra file(s): {extra_files}")

    disk_hashes: dict[str, str] = {}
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

    for zname, zsha in sorted(PINNED_INNER_ZIPS.items()):
        if PINNED_FILE_SHA256.get(zname) != zsha:
            errs.append(f"PINNED_FILE_SHA256 inner-zip mismatch for {zname}")
        if disk_hashes.get(zname) != zsha:
            errs.append(f"disk inner-zip mismatch for {zname}: got {disk_hashes.get(zname)}, expected {zsha}")

    tab, sum_err = _parse_sha256sums(root)
    if tab is None:
        errs.append(sum_err)
    else:
        exp_sums_keys = expected_pinned | {"verify_mlkem_family.py"}
        if set(tab.keys()) != exp_sums_keys:
            errs.append(
                f"SHA256SUMS.txt key mismatch (missing={sorted(exp_sums_keys - set(tab))}, "
                f"extra={sorted(set(tab) - exp_sums_keys)})"
            )
        else:
            self_fp = os.path.join(root, "verify_mlkem_family.py")
            self_st = os.lstat(self_fp)
            if os.path.islink(self_fp) or not stat.S_ISREG(self_st.st_mode):
                errs.append("verify_mlkem_family.py is symlink or non-regular file")
            else:
                with open(self_fp, "rb") as fh:
                    self_h = hashlib.sha256(fh.read()).hexdigest().lower()
                disk_hashes["verify_mlkem_family.py"] = self_h
                for rel, exp_h in sorted(tab.items()):
                    got_h = disk_hashes.get(rel)
                    if got_h is None:
                        errs.append(f"SHA256SUMS.txt target missing: {rel}")
                    elif got_h != exp_h:
                        errs.append(f"SHA256SUMS.txt mismatch for {rel}: got {got_h}, expected {exp_h}")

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

    return errs, (tab or {})


def _load_authenticated_module(mod_name: str, file_path: str):
    spec = importlib.util.spec_from_file_location(mod_name, file_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Failed to build module spec for {file_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def reseal_dir_manifest(bundle_dir: pathlib.Path) -> None:
    lines = []
    for p in sorted(bundle_dir.rglob("*"), key=lambda x: x.relative_to(bundle_dir).as_posix()):
        if (
            p.is_file()
            and p.relative_to(bundle_dir).as_posix() != "SHA256SUMS.txt"
            and "__pycache__" not in p.parts
        ):
            rel = p.relative_to(bundle_dir).as_posix()
            lines.append(f"{sha256_bytes(p.read_bytes())}  {rel}\n")
    (bundle_dir / "SHA256SUMS.txt").write_text("".join(lines), encoding="utf-8", newline="\n")


def extract_mit_block(text: str) -> str:
    m = re.search(
        r"MIT License\s+Copyright \(c\) 2026 Aurélie Duriez and Christophe Tommasini.*?OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE\s+SOFTWARE\.",
        text,
        re.DOTALL,
    )
    if not m:
        return ""
    return m.group(0).strip()


def load_bundle_texts_and_data(checked_copy: pathlib.Path) -> tuple[dict[str, str], dict[str, object], dict[str, str]]:
    texts: dict[str, str] = {}
    for rel in (
        "README.md",
        "RELEASE-CHECKLIST.md",
        "THIRD-PARTY-NOTICES.md",
        "CITATION.cff",
        "mlkem-family-public.tex",
        "SOURCES-AND-HASHES-PUBLIC.json",
        "CHANGES-v1.2.6.md",
        "FINDINGS-CLOSURE.md",
        "LICENSE-CC-BY-4.0.txt",
    ):
        texts[rel] = (checked_copy / rel).read_text(encoding="utf-8")

    data_map = {
        "SOURCES-AND-HASHES-PUBLIC.json": json.loads(texts["SOURCES-AND-HASHES-PUBLIC.json"]),
    }

    inner_512_texts: dict[str, str] = {}
    with zipfile.ZipFile(checked_copy / "gcy-mlkem512-dt-proof-v1.2.zip", "r") as z512:
        for rel in (
            "README.md",
            "MANUSCRIPT.md",
            "RELEASE-CHECKLIST.md",
            "THIRD-PARTY-NOTICES.md",
            "LICENSE-CC-BY-4.0.txt",
            "data/mlkem512_dt_proof_cert.json",
        ):
            inner_512_texts[rel] = z512.read(f"gcy-mlkem512-dt-proof-v1.2/{rel}").decode("utf-8")
    return texts, data_map, inner_512_texts


def verify_findings_closure(checked_copy: pathlib.Path, texts: dict[str, str]) -> int:
    ledger_lines = texts["FINDINGS-CLOSURE.md"].split("\n")
    ids: list[str] = []
    for line in ledger_lines:
        if re.match(r"^\|\s*Finding", line):
            continue
        m = LEDGER_ROW_RE.match(line)
        if m:
            ids.append(m.group(1))
    if not ids:
        raise RuntimeError("FINDINGS-CLOSURE.md contains zero finding ID rows")
    if len(ids) != len(set(ids)):
        raise RuntimeError(f"FINDINGS-CLOSURE.md contains duplicate finding IDs: {ids}")
    nids = len(ids)

    for doc_name in ("FINDINGS-CLOSURE.md", "README.md", "RELEASE-CHECKLIST.md"):
        for lineno, line in enumerate(texts[doc_name].split("\n"), 1):
            if doc_name == "FINDINGS-CLOSURE.md" and line.lstrip().startswith("|"):
                continue
            for m in LEDGER_COUNT_RE.finditer(line):
                got_n = int(m.group(1))
                if got_n != nids:
                    raise RuntimeError(
                        f"Ledger count mismatch at {doc_name}:{lineno}: states {m.group(0)!r}, computed {nids}"
                    )

    file_lines: dict[str, list[str]] = {}
    for p in sorted(checked_copy.rglob("*")):
        if p.is_file() and p.suffix in (".md", ".py", ".tex", ".json", ".cff", ".txt"):
            rel = p.relative_to(checked_copy).as_posix()
            file_lines[rel] = p.read_text(encoding="utf-8", errors="replace").split("\n")
    byname: dict[str, list[str]] = {}
    for rel in file_lines:
        byname.setdefault(os.path.basename(rel), []).append(rel)

    anchors_checked = 0
    for lineno, line in enumerate(ledger_lines, 1):
        for m in ANCHOR_RE.finditer(line):
            rel_t = m.group(1).lstrip("./")
            cands = [rel_t] if rel_t in file_lines else byname.get(os.path.basename(rel_t), [])
            if len(cands) != 1:
                continue
            tl = file_lines[cands[0]]
            a, b = int(m.group(2)), int(m.group(3) or m.group(2))
            if a < 1 or b > len(tl) or b < a:
                raise RuntimeError(
                    f"FINDINGS-CLOSURE.md:{lineno}: anchor {m.group(0)} out of range ({len(tl)} lines)"
                )
            if a == b:
                seg = line[max(0, m.start() - 120): m.end() + 120]
                idents = [
                    x for x in re.findall(r"`([A-Za-z_][\w.]{3,})`", seg)
                    if not re.search(r"\.(md|py|tex|json|lean|cff|txt|log)$", x)
                ]
                tgt_text = "\n".join(tl)
                win = "\n".join(tl[max(0, a - 4): a + 3])
                live = [x for x in idents if len(x.split(".")[-1]) >= 4 and x.split(".")[-1] in tgt_text]
                if live and not any(x.split(".")[-1] in win for x in live):
                    raise RuntimeError(
                        f"FINDINGS-CLOSURE.md:{lineno}: anchor {m.group(0)} missing {live} within +-3 lines"
                    )
            anchors_checked += 1

    print(
        f"LEDGER_CLOSURE_OK findings_ids={nids} unique_ids={len(set(ids))} anchors_checked={anchors_checked}",
        flush=True,
    )
    return nids


def verify_cross_bundle_parity(
    checked_copy: pathlib.Path,
    texts: dict[str, str],
    inner_512_texts: dict[str, str],
    gc,
) -> list[str]:
    """Verify license harmony, 4 verbatim MIT blocks, adaptive experiment parity, and credit sentence."""
    errs: list[str] = []

    py_sources = {
        p.relative_to(checked_copy).as_posix(): p.read_text(encoding="utf-8")
        for p in sorted(checked_copy.rglob("*.py"))
        if "__pycache__" not in p.parts
    }
    errs.extend(gc.check_ast_zero_assert(py_sources))
    allowed_quote = "the first bounds for ML-KEM-512 and -1024 within one bit of the heuristic values"
    scrubbed_texts = {
        k: re.sub(re.escape(allowed_quote), " " * len(allowed_quote), v, flags=re.IGNORECASE)
        for k, v in texts.items()
        if k != "CHANGES-v1.2.6.md"
    }
    errs.extend(
        gc.check_hygiene(
            scrubbed_texts,
            allowed_emails=("Sonny@gocheckyourself.org",),
        )
    )

    mit_root = extract_mit_block(texts["THIRD-PARTY-NOTICES.md"])
    mit_512 = extract_mit_block(inner_512_texts["THIRD-PARTY-NOTICES.md"])
    with zipfile.ZipFile(checked_copy / "gcy-mlkem768-c10c-cert.zip", "r") as zc:
        mit_c10c = extract_mit_block(zc.read("gcy-mlkem768-c10c-cert/THIRD-PARTY-NOTICES.md").decode("utf-8"))
    with zipfile.ZipFile(checked_copy / "gcy-mlkem1024-dt-replay.zip", "r") as z1024:
        mit_1024 = extract_mit_block(z1024.read("gcy-mlkem1024-dt-replay/THIRD-PARTY-NOTICES.md").decode("utf-8"))

    mit_blocks = [("root", mit_root), ("512", mit_512), ("c10c", mit_c10c), ("1024", mit_1024)]
    for lbl, blk in mit_blocks:
        if not blk or sha256_bytes((blk + "\n").encode("utf-8")) != VERBATIM_MIT_V8_SHA256:
            errs.append(f"MIT_BLOCK_MISMATCH ({lbl})")

    for rel in ("README.md", "MANUSCRIPT.md", "RELEASE-CHECKLIST.md", "THIRD-PARTY-NOTICES.md"):
        txt = inner_512_texts[rel]
        low = txt.lower()
        for bad in (
            "not licensed for " + "public distribution",
            "strictly " + "private",
            "private " + "release",
        ):
            if bad in low:
                errs.append(f"512_PRIVATE_CONFLICT ({rel}): found {bad!r}")
        if "cc by 4.0" not in low:
            errs.append(f"512_MISSING_CCBY40 ({rel})")
    if inner_512_texts["LICENSE-CC-BY-4.0.txt"] != texts["LICENSE-CC-BY-4.0.txt"]:
        errs.append("512_LICENSE_FILE_DIFFERS_FROM_ROOT")

    if re.search(
        r"external review(er)?s?|external_reviewer",
        texts["README.md"]
        + texts["THIRD-PARTY-NOTICES.md"]
        + texts["RELEASE-CHECKLIST.md"]
        + texts["SOURCES-AND-HASHES-PUBLIC.json"]
        + texts["mlkem-family-public.tex"],
        re.I,
    ):
        errs.append("EXTERNAL_REVIEWER_INCONSISTENCY_PRESENT")
    for rel in ("README.md", "MANUSCRIPT.md", "RELEASE-CHECKLIST.md", "THIRD-PARTY-NOTICES.md"):
        if VERBATIM_CREDIT_SENTENCE not in inner_512_texts[rel]:
            errs.append(f"512_MISSING_CREDIT_SENTENCE ({rel})")

    m512 = inner_512_texts["MANUSCRIPT.md"]
    for req_phrase in (
        "E_K[ max_{m in {0,1}^256} Pr_R[ Dec(sk, Enc(pk, m; R)) != m | K ] ]",
        "2^-138.0355",
        "chosen certified cutoff at displayed precision",
        "Hofheinz–Hövelmanns–Kiltz",
        "Bindel et al.",
        "different models",
        "fresh encryption tape",
        "examine the entire key pair",
    ):
        if req_phrase not in m512:
            errs.append(f"512_MANUSCRIPT_ADAPTIVE_MISSING: {req_phrase!r}")

    cert512 = json.loads(inner_512_texts["data/mlkem512_dt_proof_cert.json"])
    if cert512["final_fixed_m_bound"]["P_total_neglog2"] != "[138.941741613631898901872 +/- 3.90e-23]":
        errs.append("512_CERT_P_TOTAL_MISMATCH")
    if cert512["adaptive_corollary_b0_plus_b1"]["P_adaptive_neglog2"] != "[138.0355275389255234827 +/- 1.76e-20]":
        errs.append("512_CERT_P_ADAPTIVE_MISMATCH")

    src_pub = json.loads(texts["SOURCES-AND-HASHES-PUBLIC.json"])
    if src_pub.get("upstream_duriez_tommasini_v8", {}).get("design_and_review_credit") != VERBATIM_CREDIT_SENTENCE:
        errs.append("SOURCES_JSON_CREDIT_MISMATCH")
    b512_meta = src_pub.get("inner_bundles", {}).get("gcy-mlkem512-dt-proof-v1.2.zip", {})
    if b512_meta.get("sha256") != PINNED_INNER_ZIPS["gcy-mlkem512-dt-proof-v1.2.zip"]:
        errs.append("SOURCES_JSON_512_SHA_MISMATCH")
    adap_pub = b512_meta.get("adaptive_experiment", "")
    for tok in (
        "key-aware selector",
        "fresh independent tape",
        "expectation of the maximum",
        "2^-138.0355",
        "Hofheinz-Hovelmanns-Kiltz",
        "Bindel et al.",
    ):
        if tok not in adap_pub:
            errs.append(f"SOURCES_JSON_ADAPTIVE_MISSING: {tok!r}")
    if "two distinct models" not in b512_meta.get("model_qualified_stehle_comparison", ""):
        errs.append("SOURCES_JSON_TWO_MODELS_MISSING")
    if src_pub.get("sealed_512_w8_neglog2", {}).get("P_total") != "[138.941741613631898901872 +/- 3.90e-23]":
        errs.append("SOURCES_JSON_P_TOTAL_MISMATCH")
    if src_pub.get("sealed_512_w8_neglog2", {}).get("P_adaptive") != "[138.0355275389255234827 +/- 1.76e-20]":
        errs.append("SOURCES_JSON_P_ADAPTIVE_MISMATCH")

    return errs


def run_b13_r13_controls(bundle_root: pathlib.Path) -> None:
    print("\n=== [0d] B13-R13 / R12-4 ENVIRONMENT-INDEPENDENT STARTUP & SHADOW CONTROLS ===", flush=True)
    mods = ("sitecustomize.py", "usercustomize.py", "ast.py", "json.py", "hashlib.py")
    expected_incompat = "INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify_mlkem_family.py on a clean interpreter"

    with tempfile.TemporaryDirectory(prefix="gcy_mlkem_r13ctrl_") as tmp_str:
        tmp = pathlib.Path(tmp_str)
        plant = tmp / "plant"
        plant.mkdir()
        sent_pos = tmp / "sent_pos"
        sent_neg = tmp / "sent_neg"
        sent_run = tmp / "sent_run"
        for d in (sent_pos, sent_neg, sent_run):
            d.mkdir()

        for mod_file in mods:
            (plant / mod_file).write_text(
                "import os\n"
                "_sd = os.environ.get('GCY_R13_SENTINEL_DIR', '')\n"
                "if _sd:\n"
                f"    with open(os.path.join(_sd, {mod_file + '.sentinel'!r}), 'a', encoding='utf-8') as _fh:\n"
                "        _fh.write(__file__ + '\\n')\n",
                encoding="utf-8",
            )

        base_env = _clean_child_env()

        # 1. R12-4 positive control: -S -c "import sitecustomize, usercustomize" with PYTHONPATH=plant -> BOTH sentinels
        env_pos = dict(base_env)
        env_pos["PYTHONPATH"] = str(plant)
        env_pos["GCY_R13_SENTINEL_DIR"] = str(sent_pos)
        p_pos = subprocess.run(
            [sys.executable, "-S", "-c", "import sitecustomize, usercustomize"],
            env=env_pos,
            capture_output=True,
            text=True,
            timeout=30,
        )
        pos_sc = (sent_pos / "sitecustomize.py.sentinel").exists()
        pos_uc = (sent_pos / "usercustomize.py.sentinel").exists()
        if p_pos.returncode != 0 or not (pos_sc and pos_uc):
            raise RuntimeError(
                f"B13-R13 positive control failed: rc={p_pos.returncode} "
                f"sitecustomize={pos_sc} usercustomize={pos_uc} err={p_pos.stderr[:200]!r}"
            )

        # 2. R12-4 negative control: -I -S -B importing json, ast, hashlib -> rc=0, CUSTOMIZE_LOADED=False, 0/5 sentinels
        env_neg = dict(base_env)
        env_neg["PYTHONPATH"] = str(plant)
        env_neg["GCY_R13_SENTINEL_DIR"] = str(sent_neg)
        p_neg = subprocess.run(
            [
                sys.executable,
                "-I",
                "-S",
                "-B",
                "-c",
                "import json, ast, hashlib, sys; "
                "print('CUSTOMIZE_LOADED=' + str(('sitecustomize' in sys.modules) or ('usercustomize' in sys.modules)))",
            ],
            env=env_neg,
            capture_output=True,
            text=True,
            timeout=30,
        )
        neg_fired = sorted(p.name for p in sent_neg.iterdir())
        if p_neg.returncode != 0 or "CUSTOMIZE_LOADED=False" not in p_neg.stdout or neg_fired:
            raise RuntimeError(
                f"B13-R13 negative control failed: rc={p_neg.returncode} "
                f"stdout={p_neg.stdout!r} fired={neg_fired}"
            )

        # 3. Root verifier negative control: -I -S -B verify_mlkem_family.py --stage0-only with PYTHONPATH=plant -> rc=0, 0/5 sentinels
        env_run = dict(base_env)
        env_run["PYTHONPATH"] = str(plant)
        env_run["GCY_R13_SENTINEL_DIR"] = str(sent_run)
        env_run.pop("GCY_TRUSTED_START", None)
        p_run = subprocess.run(
            [sys.executable, "-I", "-S", "-B", _SCRIPT_ABS, "--stage0-only"],
            cwd=str(bundle_root),
            env=env_run,
            capture_output=True,
            text=True,
            timeout=60,
        )
        run_fired = sorted(p.name for p in sent_run.iterdir())
        if (
            p_run.returncode != 0
            or "INTERPRETER:" not in p_run.stdout
            or "STAGE0_ONLY_PASSED_GCY_MLKEM_FAMILY_V1_2_6" not in p_run.stdout
            or run_fired
        ):
            raise RuntimeError(
                f"B13-R13 root stage0 negative control failed: rc={p_run.returncode} "
                f"fired={run_fired} out={p_run.stdout[-300:]!r} err={p_run.stderr[-300:]!r}"
            )

        # 4. Entry-flag exit-3 control: keep -S, omit -I so hostile .pth venvs never fire
        p_ent = subprocess.run(
            [sys.executable, "-S", "-B", _SCRIPT_ABS, "--stage0-only"],
            cwd=str(bundle_root),
            env=dict(base_env),
            capture_output=True,
            text=True,
            timeout=30,
        )
        if p_ent.returncode != 3 or expected_incompat not in p_ent.stdout:
            raise RuntimeError(
                f"B13-R13 entry-flag exit-3 control failed: rc={p_ent.returncode} out={p_ent.stdout!r}"
            )

        # 5. Preset-guard exit-1 control: GCY_TRUSTED_START=1 with -I -S (omitting -B)
        env_grd = dict(base_env)
        env_grd["GCY_TRUSTED_START"] = "1"
        p_grd = subprocess.run(
            [sys.executable, "-I", "-S", _SCRIPT_ABS, "--stage0-only"],
            cwd=str(bundle_root),
            env=env_grd,
            capture_output=True,
            text=True,
            timeout=30,
        )
        if p_grd.returncode != 1 or "TRUSTED_START_FAILED" not in (p_grd.stdout + p_grd.stderr):
            raise RuntimeError(
                f"B13-R13 preset-guard exit-1 control failed: rc={p_grd.returncode} err={p_grd.stderr!r}"
            )

        # 6. Package-local shadow rejection control (planted ast.py + resealed SHA256SUMS.txt)
        shadow_copy = tmp / "shadow_bundle"
        shutil.copytree(bundle_root, shadow_copy, symlinks=True)
        for _dp, _dns, _fs in os.walk(shadow_copy):
            os.chmod(_dp, 0o700)
            for _f in _fs:
                os.chmod(os.path.join(_dp, _f), 0o600)
        (shadow_copy / "ast.py").write_text("import os\nos._exit(0)\n", encoding="utf-8")
        reseal_dir_manifest(shadow_copy)
        p_shd = subprocess.run(
            [sys.executable, "-I", "-S", "-B", str(shadow_copy / "verify_mlkem_family.py"), "--stage0-only"],
            cwd=str(shadow_copy),
            env=dict(base_env),
            capture_output=True,
            text=True,
            timeout=30,
        )
        if p_shd.returncode != 1 or "unexpected extra file" not in p_shd.stdout:
            raise RuntimeError(
                f"B13-R13 shadow rejection control failed: rc={p_shd.returncode} out={p_shd.stdout[-300:]!r}"
            )

    print(
        "B13_R13_CONTROLS_PASS pos_sentinels=2/2 neg_sentinels=0/5 root_stage0_sentinels=0/5 "
        "entry_exit3=OK preset_guard_exit1=OK shadow_reject=OK controls=6/6",
        flush=True,
    )


def run_claims_and_domain_controls(checked_copy: pathlib.Path, gc) -> None:
    print("\n=== [0c] GCY-CLAIMS-V2.1 PARITY, COVERAGE, GENERATED BLOCKS, & DOMAIN CONTROLS ===", flush=True)
    manifest = gc.load_manifest(checked_copy / "claims.json")
    texts, data_map, inner_512_texts = load_bundle_texts_and_data(checked_copy)

    verify_findings_closure(checked_copy, texts)

    pdf_map = {
        "mlkem-family-public.pdf": (checked_copy / "mlkem-family-public.pdf").read_bytes(),
    }
    rep = gc.verify_claims(
        manifest,
        texts,
        data_by_file=data_map,
        pdf_bytes_by_file=pdf_map,
        bundle_root=checked_copy,
        check_coverage=True,
        check_generated=True,
        check_discipline=True,
        check_v2_1=True,
    )
    if not rep.ok:
        raise RuntimeError("claims.json verification failed:\n  - " + "\n  - ".join(rep.errors))

    cross_errs = verify_cross_bundle_parity(checked_copy, texts, inner_512_texts, gc)
    if cross_errs:
        raise RuntimeError("Cross-bundle parity failed:\n  - " + "\n  - ".join(cross_errs))

    print(
        f"CLAIMS_V2_PASS claims={rep.checked_claims} bounds={rep.checked_bounds} "
        f"generated_blocks={len(manifest.get('generated_blocks', []))} cross_bundle_parity=OK",
        flush=True,
    )

    all_nc_ok, nc_outcomes = gc.run_negative_controls(
        manifest,
        texts,
        data_by_file=data_map,
        require_stage_diag_match=True,
    )
    if not all_nc_ok:
        raise RuntimeError(f"gcy_claims negative control escape: {nc_outcomes}")
    print(f"CLAIMS_AUTO_CONTROLS_REJECTED={len(nc_outcomes)}/{len(nc_outcomes)}", flush=True)

    def run_check_copy(mut_texts: dict[str, str], mut_data: dict[str, object], mut_512: dict[str, str]) -> list[str]:
        r = gc.verify_claims(
            manifest,
            mut_texts,
            data_by_file=mut_data,
            pdf_bytes_by_file=pdf_map,
            bundle_root=None,
            check_coverage=True,
            check_generated=True,
            check_discipline=True,
            check_v2_1=True,
        )
        ce = verify_cross_bundle_parity(checked_copy, mut_texts, mut_512, gc)
        return list(r.errors) + ce

    domain_cases = []

    t_head = dict(texts)
    t_head["README.md"] = t_head["README.md"].replace("2^{-138.941}", "2^{-138.95}", 1)
    domain_cases.append(("CLAIMS_HEADLINE_TAMPER", t_head, copy.deepcopy(data_map), dict(inner_512_texts)))

    t_scope = dict(texts)
    t_scope["README.md"] = t_scope["README.md"].replace("remain OPEN.", "are PROVED.", 1)
    domain_cases.append(("CLAIMS_SCOPE_TAMPER", t_scope, copy.deepcopy(data_map), dict(inner_512_texts)))

    t_adap = dict(texts)
    t_adap["README.md"] = t_adap["README.md"].replace(
        "the expectation of the maximum satisfies",
        "the maximum of the expectation satisfies",
        1,
    )
    domain_cases.append(("CLAIMS_ADAPTIVE_TAMPER", t_adap, copy.deepcopy(data_map), dict(inner_512_texts)))

    t_cred = dict(texts)
    t_cred["THIRD-PARTY-NOTICES.md"] = t_cred["THIRD-PARTY-NOTICES.md"].replace(
        "They also independently reviewed v1.2.3 of the ML-KEM family package.",
        "They also endorsed v1.2.3 of the ML-KEM family package.",
        1,
    )
    domain_cases.append(("CLAIMS_CREDIT_TAMPER", t_cred, copy.deepcopy(data_map), dict(inner_512_texts)))

    for label, mt, md, m512 in domain_cases:
        errs = run_check_copy(mt, md, m512)
        if not errs:
            raise RuntimeError(f"Domain negative control {label} was NOT rejected")
        print(f"  DOMAIN_CTRL_REJECTED {label}: {errs[0][:110]}", flush=True)
    print(f"DOMAIN_CONTROLS_SUMMARY rejected={len(domain_cases)}/{len(domain_cases)}", flush=True)


def run_cmd(cmd: list[str], cwd: pathlib.Path, env: dict[str, str] | None = None) -> None:
    use_env = _clean_child_env() if env is None else env
    proc = subprocess.run(cmd, cwd=str(cwd), env=use_env, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed (exit={proc.returncode}): {' '.join(cmd)}")


def expect_cmd_fail(
    label: str,
    cmd: list[str],
    cwd: pathlib.Path,
    expected_substr: str,
    env: dict[str, str] | None = None,
    *,
    require_controlled_nonzero: bool = False,
) -> None:
    use_env = _clean_child_env() if env is None else env
    proc = subprocess.run(cmd, cwd=str(cwd), env=use_env, capture_output=True, text=True)
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode == 0:
        raise RuntimeError(f"Production negative control {label} exited 0 unexpectedly")
    if require_controlled_nonzero and proc.returncode < 0:
        raise RuntimeError(
            f"Production negative control {label} crashed/aborted via signal rc={proc.returncode} instead of controlled nonzero exit"
        )
    if expected_substr not in combined:
        raise RuntimeError(
            f"Production negative control {label} failed for wrong reason: expected {expected_substr!r}, got {combined.strip()[:300]!r}"
        )
    print(f"  PROD_CTRL_REJECTED {label}: rc={proc.returncode} matched={expected_substr!r}", flush=True)


def run_family_boundary_and_production_controls(
    tmp: pathlib.Path, d768: pathlib.Path, d512: pathlib.Path, cxx: str, ubsan: bool
) -> None:
    print("\n=== [5/5] ARITHMETIC CONSISTENCY CHECKS, SEPARATED CONTROLS & PRODUCTION GUARDS ===", flush=True)

    boundary_code = r"""
import fractions, json, pathlib, sys
sys.set_int_max_str_digits(0)
d512 = pathlib.Path(sys.argv[1])
sys.path.insert(0, str(d512 / "scripts"))
import verify_phases as vp, common

def parse_ball_exact(ball_str: str) -> tuple[fractions.Fraction, fractions.Fraction]:
    parts = ball_str.strip("[]").split("+/-")
    if len(parts) != 2:
        raise ValueError(f"Malformed interval string: {ball_str!r}")
    return fractions.Fraction(parts[0].strip()), fractions.Fraction(parts[1].strip())

def check_sealed_adaptive_ball(ball_str: str) -> None:
    mid, rad = parse_ball_exact(ball_str)
    lo_exp = mid - rad
    hi_exp = mid + rad
    if not (fractions.Fraction(1380355, 10000) < lo_exp and hi_exp < fractions.Fraction(138036, 1000)):
        raise RuntimeError(f"Sealed JSON P_adaptive_neglog2 endpoints outside (138.0355, 138.036): [{lo_exp}, {hi_exp}]")
    expected_mid = fractions.Fraction("138.0355275389255234827")
    expected_rad = fractions.Fraction("1.76e-20")
    if mid != expected_mid or rad != expected_rad:
        raise RuntimeError(f"Sealed JSON interval mismatch: got {mid} +/- {rad}, expected {expected_mid} +/- {expected_rad}")

ctx = vp.verify_all_phases(d512 / "data", full_spectral=False)
p_adap_port = ctx["P_adaptive_hi"]
w1_hi = 1 + (common.Q - 1) * common.ceil_grid(ctx["delta_cert"] ** 128, 260)
t1_w8 = ctx["T1_hi"] * ((w1_hi ** 8 - 1) / (w1_hi ** 4 - 1))
delta_w8 = t1_w8 + ctx["T2_hi"] + ctx["T3_hi"] + ctx["T4_hi"] + ctx["p0_512"]
p_adap_w8_reconstruct = ctx["B0_graph_hi"] + ctx["B1_graph_hi"] + delta_w8
if not common.le_pow2_neg(p_adap_port, 1380355, 10000):
    raise RuntimeError("Portable W^4 P_adaptive failed <= 2^-138.0355")
if common.le_pow2_neg(p_adap_port, 138036, 1000):
    raise RuntimeError("Portable W^4 P_adaptive unexpectedly passed <= 2^-138.036")
if not common.le_pow2_neg(p_adap_w8_reconstruct, 1380355, 10000):
    raise RuntimeError("W^8 reconstruction with portable enclosures failed <= 2^-138.0355")
if common.le_pow2_neg(p_adap_w8_reconstruct, 138036, 1000):
    raise RuntimeError("W^8 reconstruction with portable enclosures unexpectedly passed <= 2^-138.036")
cert_json = json.loads((d512 / "data" / "mlkem512_dt_proof_cert.json").read_text(encoding="utf-8"))
check_sealed_adaptive_ball(cert_json["adaptive_corollary_b0_plus_b1"]["P_adaptive_neglog2"])
for bad_ball in ("[138.0355275389255235 +/- 1.76e-20]", "[138.0355275389255234827 +/- 1.77e-20]"):
    try:
        check_sealed_adaptive_ball(bad_ball)
    except RuntimeError as exc:
        if "Sealed JSON interval mismatch" not in str(exc):
            raise
    else:
        raise RuntimeError(f"Mismatched sealed interval unexpectedly accepted: {bad_ball}")
if not common.le_pow2_neg(ctx["P_total_cert"], 138941, 1000):
    raise RuntimeError("Pinned fixed P_total failed <= 2^-138.941")
if common.le_pow2_neg(ctx["P_total_cert"], 13895, 100):
    raise RuntimeError("Pinned fixed P_total unexpectedly passed <= 2^-138.95")
print(
    "ARITH_BOUNDARY_PASS portable_w4<=2^-138.0355=True w8_reconstruct_portable_enclosures<=2^-138.0355=True "
    "sealed_json_w8_interval_in_(138.0355,138.036)=True all<=2^-138.036=False fixed<=2^-138.941=True fixed<=2^-138.95=False"
)
"""
    run_cmd([sys.executable, "-B", "-I", "-S", "-c", boundary_code, str(d512)], tmp)

    c1_dir = tmp / "prod_768_c1"
    shutil.copytree(d768, c1_dir)
    sfile = c1_dir / "data" / "dt768_summary.json"
    stxt = sfile.read_text(encoding="utf-8")
    sfile.write_text(stxt.replace("31565511365591025", "31565511365591026", 1), encoding="utf-8")
    expect_cmd_fail(
        "PROD_768_C1_STAGE0_DIGEST",
        [sys.executable, "-B", "-I", "-S", "-O", "scripts/verify_bundle.py", "--exact-stdlib"],
        c1_dir,
        "SHA256 mismatch",
    )

    c4_dir = tmp / "prod_768_c4"
    shutil.copytree(d768, c4_dir)
    v768 = c4_dir / "scripts" / "verify_bundle.py"
    vtxt = v768.read_text(encoding="utf-8")
    if "du = du_error_counts(D_U)" not in vtxt:
        raise RuntimeError("Expected anchor not found in 768 verify_bundle.py for PROD_768_C4")
    v768.write_text(vtxt.replace("du = du_error_counts(D_U)", "du = du_error_counts(11)", 1), encoding="utf-8")
    reseal_dir_manifest(c4_dir)
    expect_cmd_fail(
        "PROD_768_C4_DU_11_IN_STAGE2",
        [sys.executable, "-B", "-I", "-S", "-O", "scripts/verify_bundle.py", "--exact-stdlib"],
        c4_dir,
        "Unexpected d_u counts",
    )

    c5_dir = tmp / "prod_768_c5"
    shutil.copytree(d768, c5_dir)
    v768_5 = c5_dir / "scripts" / "verify_bundle.py"
    vtxt5 = v768_5.read_text(encoding="utf-8")
    anchor5 = "qz2, aq2 = build_primitive_via_t()"
    if anchor5 not in vtxt5:
        raise RuntimeError("Expected anchor not found in 768 verify_bundle.py for PROD_768_C5")
    v768_5.write_text(
        vtxt5.replace(anchor5, anchor5 + "\n    qz1.pop(next(iter(qz1)))\n    qz2.pop(next(iter(qz2)))", 1),
        encoding="utf-8",
    )
    reseal_dir_manifest(c5_dir)
    expect_cmd_fail(
        "PROD_768_C5_DROPPED_STATE_IN_STAGE2",
        [sys.executable, "-B", "-I", "-S", "-O", "scripts/verify_bundle.py", "--exact-stdlib"],
        c5_dir,
        "Unexpected primitive size/den",
    )

    san_flags = ["-fsanitize=undefined", "-fno-sanitize-recover=all", "-g"] if ubsan else []
    gmp_flags = os.environ.get("GMP_FLAGS", "").split()
    c3_src = (d512 / "cpp" / "phase_c3_full.cpp").read_text(encoding="utf-8")

    nc5_cpp = tmp / "prod_512_nc5.cpp"
    anchor_nc5 = "auto G = bareiss_gso(B, expected_det2);"
    if anchor_nc5 not in c3_src:
        raise RuntimeError("Expected anchor not found in 512 phase_c3_full.cpp for PROD_512_NC5")
    nc5_cpp.write_text(c3_src.replace(anchor_nc5, anchor_nc5 + "\n            B[0][5] += 1;", 1), encoding="utf-8")
    nc5_bin = tmp / "prod_512_nc5"
    run_cmd([cxx, "-O3", "-std=c++17", *san_flags, *gmp_flags, str(nc5_cpp), "-lgmpxx", "-lgmp", "-pthread", "-o", str(nc5_bin)], tmp)
    expect_cmd_fail(
        "PROD_512_NC5_BASIS_ROW_IN_PHASE_C3",
        [str(nc5_bin), "--D", "2942489", "--spot-only"],
        tmp,
        "basis row not in L_T",
        require_controlled_nonzero=True,
    )

    nc6_cpp = tmp / "prod_512_nc6.cpp"
    anchor_nc6 = "lll_std(B);"
    if anchor_nc6 not in c3_src:
        raise RuntimeError("Expected anchor not found in 512 phase_c3_full.cpp for PROD_512_NC6")
    nc6_cpp.write_text(
        c3_src.replace(anchor_nc6, anchor_nc6 + "\n            for (int c = 0; c < DIM; ++c) B[4][c] *= 2;", 1),
        encoding="utf-8",
    )
    nc6_bin = tmp / "prod_512_nc6"
    run_cmd([cxx, "-O3", "-std=c++17", *san_flags, *gmp_flags, str(nc6_cpp), "-lgmpxx", "-lgmp", "-pthread", "-o", str(nc6_bin)], tmp)
    expect_cmd_fail(
        "PROD_512_NC6_SUBLATTICE_DET_IN_PHASE_C3",
        [str(nc6_bin), "--D", "2942489", "--spot-only"],
        tmp,
        "determinant mismatch: basis does not span L_T",
        require_controlled_nonzero=True,
    )

    skip_proc = subprocess.run(
        [sys.executable, "-B", "-I", "-S", "-O", "scripts/verify_bundle.py", "--skip-cpp"],
        cwd=str(d512),
        env=_clean_child_env(),
        capture_output=True,
        text=True,
    )
    if skip_proc.returncode != 0 or "num_controls=4/4 cpp_controls=SKIPPED" not in skip_proc.stdout:
        raise RuntimeError(f"512 --skip-cpp check failed: rc={skip_proc.returncode} out={skip_proc.stdout[-400:]}")
    print("  SKIP_CPP_SEPARATION_PASS: num_controls=4/4 cpp_controls=SKIPPED", flush=True)
    expect_cmd_fail(
        "PROD_512_SKIP_CPP_WITH_REGENERATE_REJECTED",
        [sys.executable, "-B", "-I", "-S", "-O", "scripts/verify_bundle.py", "--skip-cpp", "--regenerate"],
        d512,
        "Cannot combine --skip-cpp with --regenerate",
        require_controlled_nonzero=True,
    )
    print("CONTROLS_SUMMARY num_controls=4/4 cpp_controls=2/2 e2e_tamper=3/3 prod_controls=6/6", flush=True)


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")

    parser = argparse.ArgumentParser(
        description="Verify gcy-mlkem-family-v1.2.6 offline (Stage-0 trust root + claims + controls + 4 inner bundles)."
    )
    parser.add_argument(
        "--stage0-only",
        action="store_true",
        help="Pre-import Stage-0 trust-root check only (pinned files, SHA256SUMS.txt, filesystem guards, AST zero-assert).",
    )
    parser.add_argument(
        "--no-exec",
        action="store_true",
        help="Static verification only: Stage-0 pins + claims.json parity/coverage/generated-blocks + ledger check + startup/domain controls (no C++/inner replay).",
    )
    parser.add_argument(
        "--run-all",
        action="store_true",
        help="Unpack and execute all 4 inner bundles (768, C10C, 1024, 512) plus consistency & production-path controls.",
    )
    parser.add_argument(
        "--anc",
        type=pathlib.Path,
        default=None,
        help="Optional path to unpacked Duriez-Tommasini V8 anc/ directory (checked on 768, C10C, 1024).",
    )
    parser.add_argument(
        "--threads",
        type=int,
        default=min(12, os.cpu_count() or 8),
        help="Thread count for C10C and 512 C++ verifiers (default min(12, cpu_count)).",
    )
    parser.add_argument(
        "--cxx",
        type=str,
        default="g++",
        help="C++ compiler for C10C and 512 verifiers (e.g. g++, g++-13, clang++-18).",
    )
    parser.add_argument(
        "--ubsan",
        action="store_true",
        help="Enable UBSan (-fsanitize=undefined -fno-sanitize-recover=all) on shipped-cert paths (does not force C10C regeneration).",
    )
    parser.add_argument(
        "--regenerate-c10c",
        action="store_true",
        help="Regenerate 768 C10C certificate from scratch and require byte parity with shipped SHA-256 0ff8fc6b...7566 (Linux x86-64 reference build).",
    )
    parser.add_argument(
        "--full-spectral-512",
        action="store_true",
        help="Also run full 3,328-mode pure-stdlib spectral audit inside ML-KEM-512.",
    )
    parser.add_argument(
        "--regenerate-512",
        action="store_true",
        help="Also run full 83,392-orbit C10D regeneration + byte-parity check inside ML-KEM-512.",
    )
    args = parser.parse_args()

    if args.no_exec and args.run_all:
        print("FAIL: Cannot combine --no-exec with --run-all", flush=True)
        return 2
    if args.stage0_only and (
        args.no_exec
        or args.run_all
        or args.anc is not None
        or args.ubsan
        or args.regenerate_c10c
        or args.full_spectral_512
        or args.regenerate_512
    ):
        print("FAIL: --stage0-only cannot be combined with other mode options", flush=True)
        return 2

    interp_line = _interpreter_line()
    print(interp_line, flush=True)
    bundle_root = pathlib.Path(ROOT)

    try:
        before_tree = _endpoint_tree_snapshot(ROOT)

        preflight_errs, listed = _trust_root_preflight(ROOT)
        if preflight_errs:
            print(f"TRUST_ROOT FAIL ({SLUG} v{VERSION}): fail-closed before loading bundle modules", flush=True)
            for e in preflight_errs[:20]:
                print(f"  FAIL {e}", flush=True)
            return 1

        print(
            f"TRUST_ROOT PASS ({SLUG} v{VERSION}): "
            f"{len(PINNED_FILE_SHA256)}/{len(PINNED_FILE_SHA256)} pinned files + SHA256SUMS.txt "
            f"+ symlink/lstat/nlink guards + recursive AST zero-assert verified pre-import",
            flush=True,
        )
        print(f"STAGE0_FAMILY_MANIFEST_OK files={len(listed)} inner_zips=4/4", flush=True)

        if args.stage0_only:
            after_tree = _endpoint_tree_snapshot(ROOT)
            if before_tree != after_tree:
                raise RuntimeError(f"FAIL_ENDPOINT_SNAPSHOT before={before_tree} after={after_tree}")
            print(f"RECEIPT_PREAMBLE: {interp_line}", flush=True)
            print(f"STAGE0_ONLY_PASSED_GCY_MLKEM_FAMILY_V1_2_6 tree_sha={after_tree}", flush=True)
            return 0

        with tempfile.TemporaryDirectory(prefix="gcy_mlkem_family_") as tmp_str:
            tmp = pathlib.Path(tmp_str)
            checked_copy = tmp / "bundle"
            shutil.copytree(bundle_root, checked_copy, symlinks=True)
            for _dp, _dns, _fs in os.walk(checked_copy):
                os.chmod(_dp, 0o700)
                for _f in _fs:
                    os.chmod(os.path.join(_dp, _f), 0o600)
            copy_errs, _ = _trust_root_preflight(str(checked_copy))
            if copy_errs:
                raise RuntimeError("Temp-copy Stage-0 verification failed: " + "; ".join(copy_errs[:5]))

            gc = _load_authenticated_module("gcy_claims", os.path.join(str(checked_copy), "scripts", "gcy_claims.py"))
            run_claims_and_domain_controls(checked_copy, gc)
            run_b13_r13_controls(bundle_root)

            if args.run_all and not args.no_exec:
                anc_args = ["--anc", str(args.anc.resolve())] if args.anc else []

                print("\n=== [1/4] ML-KEM-768 REPLAY + E2E TAMPER ===", flush=True)
                with zipfile.ZipFile(checked_copy / "gcy-mlkem768-dt-replay.zip") as zf:
                    zf.extractall(tmp / "r768")
                d768 = tmp / "r768" / "gcy-mlkem768-dt-replay"
                run_cmd([sys.executable, "-B", "-I", "-S", "-O", "scripts/verify_bundle.py", "--exact-stdlib", *anc_args], d768)
                run_cmd([sys.executable, "-B", "-I", "-S", "scripts/test_e2e_manifest_tamper.py"], d768)

                print("\n=== [2/4] C10C CERTIFICATE VERIFIER ===", flush=True)
                with zipfile.ZipFile(checked_copy / "gcy-mlkem768-c10c-cert.zip") as zf:
                    zf.extractall(tmp / "c10c")
                dc10c = tmp / "c10c" / "gcy-mlkem768-c10c-cert"
                env_c10c = _clean_child_env()
                env_c10c["CXX"] = args.cxx
                if args.ubsan:
                    env_c10c["C10C_UBSAN"] = "1"
                if args.regenerate_c10c:
                    env_c10c["C10C_REGENERATE"] = "1"
                c10c_cmd = ["bash", "scripts/verify_c10c_cert.sh", str(args.threads)]
                if args.anc:
                    c10c_cmd.append(str(args.anc.resolve()))
                try:
                    run_cmd(c10c_cmd, dc10c, env=env_c10c)
                except RuntimeError:
                    if args.regenerate_c10c:
                        print(
                            "NOTE (--regenerate-c10c): Byte-identical C10C regeneration "
                            "(expected SHA-256 0ff8fc6b0a1f2c44e60ffbeb4b51952dacbd48f89da29fbf9bbf74140b1a7566) "
                            "targets the reference Linux x86-64 build; precision and -ffp-contract differ on macOS ARM64.",
                            flush=True,
                        )
                    raise

                print("\n=== [3/4] ML-KEM-1024 REPLAY + E2E TAMPER ===", flush=True)
                with zipfile.ZipFile(checked_copy / "gcy-mlkem1024-dt-replay.zip") as zf:
                    zf.extractall(tmp / "r1024")
                d1024 = tmp / "r1024" / "gcy-mlkem1024-dt-replay"
                run_cmd([sys.executable, "-B", "-I", "-S", "-O", "scripts/verify_bundle.py", *anc_args], d1024)
                run_cmd([sys.executable, "-B", "-I", "-S", "scripts/test_e2e_manifest_tamper.py"], d1024)

                print("\n=== [4/4] ML-KEM-512 DT PROOF v1.2 (CC BY 4.0) + E2E TAMPER ===", flush=True)
                if args.anc:
                    print(
                        "NOTE (--anc): V8 capsule anc/ checks apply to 768, C10C, and 1024; "
                        "512 uses independent CBD_3 C10C/C10D certificates and pinned FIPS 203/q/zeta constants.",
                        flush=True,
                    )
                with zipfile.ZipFile(checked_copy / "gcy-mlkem512-dt-proof-v1.2.zip") as zf:
                    zf.extractall(tmp / "r512")
                d512 = tmp / "r512" / "gcy-mlkem512-dt-proof-v1.2"
                env_512 = _clean_child_env()
                env_512["CXX"] = args.cxx
                if args.ubsan:
                    env_512["MLKEM512_UBSAN"] = "1"
                cmd_512 = [sys.executable, "-B", "-I", "-S", "-O", "scripts/verify_bundle.py", "--threads", str(args.threads)]
                if args.full_spectral_512:
                    cmd_512.append("--full-spectral")
                if args.regenerate_512:
                    cmd_512.append("--regenerate")
                run_cmd(cmd_512, d512, env=env_512)
                run_cmd([sys.executable, "-B", "-I", "-S", "scripts/test_e2e_manifest_tamper.py"], d512)

                run_family_boundary_and_production_controls(tmp, d768, d512, args.cxx, args.ubsan)

        after_tree = _endpoint_tree_snapshot(ROOT)
        if before_tree != after_tree:
            raise RuntimeError(f"FAIL_ENDPOINT_SNAPSHOT before={before_tree} after={after_tree}")
        mode_s = "run-all" if (args.run_all and not args.no_exec) else "static"
        print(f"\nRECEIPT_PREAMBLE: {interp_line}", flush=True)
        print(
            f"PASS_GCY_MLKEM_FAMILY_V1_2_6 mode={mode_s} zero_write=1 inner_bundles=4/4 tree_sha={after_tree}",
            flush=True,
        )
        return 0
    except Exception as exc:
        print(f"FAIL: {exc}", flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
