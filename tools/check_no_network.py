#!/usr/bin/env python3
"""Checks that the evaluator and the Python code of this repository that a host
runs import no module that opens a network connection.

Usage, from the root of the repository:
  python3 tools/check_no_network.py [ROOT]

Files checked (SCOPE below):
  - evaluator/Main.hs and evaluator/generated/*.hs: every import names a
    module of HASKELL_ALLOWED;
  - parser/*.py, hosts/claude-code/*.py and packaging/triel_lang/*.py, except
    the tests (test_*.py): no import, at any depth of the file, of a module of
    NETWORK or of a submodule of one (import, from ... import); no call of
    __import__, exec, eval or compile as a builtin, and no call of
    import_module, whatever object it is called on, since the module such a
    call imports is not written in the source.

Outside the check: the library lark and the standard library themselves; the
host module that gate.py loads from the path of its configuration, which is
code of the operator; the folders parser/corpus (tools that measure the
corpus) and hosts/claude-code/ihitl (the servers and the script of the runs in
Claude Code, which starts Claude Code itself).

Exit code 0 when nothing is found; 1 with one line per finding.
"""
import ast
import re
import sys
from pathlib import Path

SCOPE_HS = ["evaluator/Main.hs", "evaluator/generated/*.hs"]
SCOPE_PY = ["parser/*.py", "hosts/claude-code/*.py", "packaging/triel_lang/*.py"]
HASKELL_ALLOWED = {"Prelude", "Data.Bits", "Data.Char", "Data.List", "System.Environment",
                   "System.Exit", "System.IO", "TRIEL"}
NETWORK = {"socket", "ssl", "http", "urllib", "urllib3", "ftplib", "smtplib", "poplib", "imaplib",
           "nntplib", "telnetlib", "xmlrpc", "socketserver", "asyncio", "select", "selectors",
           "multiprocessing", "webbrowser", "requests", "httpx", "aiohttp", "websocket",
           "websockets", "grpc", "paramiko", "pycurl"}
BUILTIN_CALLS = {"__import__", "exec", "eval", "compile"}
HS_IMPORT = re.compile(r"^\s*import\s+(?:qualified\s+)?([A-Z][A-Za-z0-9_.']*)")


def files(root: Path, patterns):
    out = []
    for p in patterns:
        out += sorted(f for f in root.glob(p) if f.is_file())
    return out


def check_hs(path: Path, rel: str):
    found = []
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        m = HS_IMPORT.match(line)
        if m and m.group(1) not in HASKELL_ALLOWED:
            found.append(f"{rel}:{n}: import of the Haskell module {m.group(1)}, not in HASKELL_ALLOWED")
    return found


def network(name: str) -> bool:
    return name.split(".")[0] in NETWORK


def check_py(path: Path, rel: str):
    found = []
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=rel)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                if network(a.name):
                    found.append(f"{rel}:{node.lineno}: import {a.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0 and node.module and network(node.module):
                found.append(f"{rel}:{node.lineno}: from {node.module} import ...")
        elif isinstance(node, ast.Call):
            f = node.func
            if isinstance(f, ast.Name) and f.id in BUILTIN_CALLS:
                found.append(f"{rel}:{node.lineno}: call of {f.id}")
            elif isinstance(f, ast.Name) and f.id == "import_module":
                found.append(f"{rel}:{node.lineno}: call of import_module")
            elif isinstance(f, ast.Attribute) and f.attr in ("import_module", "__import__"):
                found.append(f"{rel}:{node.lineno}: call of {f.attr}")
    return found


def main(argv):
    root = Path(argv[1]) if len(argv) > 1 else Path(".")
    findings = []
    hs = files(root, SCOPE_HS)
    py = [f for f in files(root, SCOPE_PY) if not f.name.startswith("test_")]
    if not hs or not py:
        print("no files to check: run from the root of the repository")
        return 1
    for f in hs:
        findings += check_hs(f, f.relative_to(root).as_posix())
    for f in py:
        findings += check_py(f, f.relative_to(root).as_posix())
    for line in findings:
        print(line)
    if findings:
        return 1
    print(f"no networking module: {len(hs)} Haskell and {len(py)} Python files")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
