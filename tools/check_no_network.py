#!/usr/bin/env python3
"""Checks the source of the evaluator and of the Python code of this repository
that a host runs for imports of networking modules and for ways to import or run
code by a name that the source does not show.

Usage, from the root of the repository:
  python3 tools/check_no_network.py [ROOT]

Files checked:
  - evaluator/Main.hs and evaluator/generated/*.hs (SCOPE_HS): every import,
    also one written over several lines, names a module of HASKELL_ALLOWED; no
    foreign import, no import with a package name in quotes, no import safe;
  - parser/*.py, hosts/claude-code/*.py and packaging/triel_lang/*.py, except
    the tests test_*.py (SCOPE_PY), each at any depth of the file:
      * no import (import, from ... import) of a module of NETWORK or of a
        submodule of one, nor of logging.handlers;
      * no import of a module of DYNAMIC, nor of importlib other than
        importlib.util, and importlib.util only in the files of LOADERS;
      * no use, called or not, of the names __import__, exec, eval, compile and
        import_module, of the attribute exec_module outside the files of
        LOADERS, of an attribute __import__, exec, eval or compile of builtins
        or __builtins__, of __builtins__ itself, and no call of getattr whose
        second argument is a string naming one of these.

LOADERS are the two files that load a module from a file: gate.py loads the host
module named by its configuration, host_example.py loads action_hash.py of this
repository.

Not checked: what the standard library and the library lark import (subprocess
itself imports select and selectors); what the programs do that the code starts
(the gate runs triel check, which runs the evaluator, whose source this check
reads); the host module of the operator; the folders parser/corpus (tools that
measure the corpus) and hosts/claude-code/ihitl (the servers and the script of the
runs in Claude Code, which starts Claude Code itself); and a connection opened
through a module outside these lists. It is a check of the source, not a proof
that no connection is opened.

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
NETWORK = {"socket", "_socket", "ssl", "_ssl", "http", "urllib", "urllib3", "ftplib", "smtplib", "poplib", "imaplib",
           "nntplib", "telnetlib", "xmlrpc", "socketserver", "asyncio", "select", "selectors",
           "multiprocessing", "webbrowser", "wsgiref", "requests", "httpx", "aiohttp", "websocket",
           "websockets", "grpc", "paramiko", "pycurl"}
NETWORK_SUBMODULES = {"logging.handlers"}
DYNAMIC = {"ctypes", "cffi", "runpy", "pydoc", "pickle", "marshal", "shelve", "code", "codeop"}
LOADERS = {"hosts/claude-code/gate.py", "hosts/claude-code/host_example.py"}
NAMES = {"__import__", "exec", "eval", "compile", "import_module"}
BUILTIN_ATTRS = {"__import__", "exec", "eval", "compile"}

HS_IMPORT = re.compile(r"^import\s+(?:(safe)\s+)?(?:qualified\s+)?(\"[^\"]*\"\s+)?([A-Za-z][A-Za-z0-9_.']*)",
                       re.M)
HS_FOREIGN = re.compile(r"^\s*foreign\s+import\b", re.M)


def files(root: Path, patterns):
    out = []
    for p in patterns:
        out += sorted(f for f in root.glob(p) if f.is_file())
    return out


def check_hs(path: Path, rel: str):
    text = path.read_text(encoding="utf-8")
    found = []
    for m in HS_FOREIGN.finditer(text):
        found.append(f"{rel}:{text.count(chr(10), 0, m.start()) + 1}: foreign import")
    for m in HS_IMPORT.finditer(text):
        line = text.count("\n", 0, m.start()) + 1
        safe, package, module = m.group(1), m.group(2), m.group(3)
        if safe:
            found.append(f"{rel}:{line}: import safe")
        if package:
            found.append(f"{rel}:{line}: import with a package name {package.strip()}")
        if module not in HASKELL_ALLOWED:
            found.append(f"{rel}:{line}: import of the Haskell module {module}, not in HASKELL_ALLOWED")
    return found


def module_finding(name: str, rel: str):
    top = name.split(".")[0]
    if top in NETWORK or any(name == s or name.startswith(s + ".") for s in NETWORK_SUBMODULES):
        return f"import {name}"
    if top in DYNAMIC:
        return f"import {name}, a module that runs code or calls C"
    if top == "importlib":
        if name == "importlib.util" and rel in LOADERS:
            return None
        return f"import {name}"
    return None


def check_py(path: Path, rel: str):
    found = []
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=rel)
    for node in ast.walk(tree):
        msg = None
        if isinstance(node, ast.Import):
            for a in node.names:
                m = module_finding(a.name, rel)
                if m:
                    found.append(f"{rel}:{node.lineno}: {m}")
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0 and node.module:
                m = module_finding(node.module, rel)
                if not m:
                    for a in node.names:
                        m = m or module_finding(f"{node.module}.{a.name}", rel)
                if m:
                    found.append(f"{rel}:{node.lineno}: {m}")
        elif isinstance(node, ast.Name):
            if node.id in NAMES:
                msg = f"the name {node.id}"
            elif node.id == "__builtins__":
                msg = "the name __builtins__"
        elif isinstance(node, ast.Attribute):
            if node.attr == "import_module" or (node.attr == "exec_module" and rel not in LOADERS):
                msg = f"the attribute {node.attr}"
            elif (node.attr in BUILTIN_ATTRS and isinstance(node.value, ast.Name)
                  and node.value.id in ("builtins", "__builtins__")):
                msg = f"{node.value.id}.{node.attr}"
        elif isinstance(node, ast.Call):
            f = node.func
            if (isinstance(f, ast.Name) and f.id == "getattr" and len(node.args) >= 2
                    and isinstance(node.args[1], ast.Constant) and node.args[1].value in NAMES | {"exec_module"}):
                msg = f"getattr of {node.args[1].value}"
        if msg:
            found.append(f"{rel}:{node.lineno}: {msg}")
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
    print(f"no networking module and no import by a hidden name: {len(hs)} Haskell and {len(py)} Python files")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
