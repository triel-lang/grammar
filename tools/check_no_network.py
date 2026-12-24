#!/usr/bin/env python3
"""Checks the source of the evaluator and of the Python code of this repository
that a host runs: it imports only the modules of a short list, and the check
finds none of the ways it knows to import or run code by a name that the source
does not show.

Usage, from the root of the repository:
  python3 tools/check_no_network.py [ROOT]

Haskell, evaluator/Main.hs and evaluator/generated/*.hs (SCOPE_HS). The check
splits each file into tokens itself: nested comments, pragmas, strings and
characters are recognised as the Haskell 2010 report defines them, and an
import that it cannot read is a finding (closed on failure). The files are
ASCII: the lexer knows the symbols of ASCII only, and GHC reads a Unicode symbol
as part of an operator (--⊕ is an operator, not a comment). Findings:
  - an import of a module outside HASKELL_ALLOWED, written in any layout (over
    several lines, after a semicolon, with comments inside);
  - import safe, an import with a package name, the word foreign;
  - a LANGUAGE pragma with an extension outside HASKELL_EXTENSIONS (so CPP,
    PackageImports and TemplateHaskell are findings), an OPTIONS_GHC or OPTIONS
    pragma with a flag that does not begin with -W (so -F, -pgmF and -XCPP are
    findings), a pragma outside HASKELL_PRAGMAS, and a line that begins with #;
  - a comment, a string or a character that does not end;
  - a character outside ASCII, anywhere in the file.

Python, parser/*.py, hosts/claude-code/*.py and packaging/triel_lang/*.py, except
the tests test_*.py (SCOPE_PY). Each file is parsed from its bytes, as Python
reads it. Findings, at any depth of the file:
  - an encoding declared other than UTF-8, a file that does not parse;
  - an import (import, from ... import) of a module that is neither in
    ALLOWED_PY nor a file of the scope (LOCAL: the names of the files read, and
    triel_lang for packaging/triel_lang/__init__.py), a
    relative import, and importlib.util outside the files of LOADERS; a module
    of the scope can thus import no file that the check does not read;
  - in the folders of the scope, at any depth: a compiled module (.pyc outside
    __pycache__, .pyo, .so, .pyd), and a file or folder that the check does not
    read and that would be imported in place of a module of ALLOWED_PY or of
    LOCAL if its folder were put on the path; not one named triel_lang, which no
    file of the scope imports;
  - a star import (from ... import *);
  - the names __import__, exec, eval, compile, import_module, breakpoint, vars,
    globals and locals, called or not; a name or an attribute of the form
    __x__ outside DUNDERS; the attributes import_module, load_module and
    sys.modules; getattr, setattr, delattr or hasattr with a string that names
    one of these, or with os and a string that names a program of os below;
  - in the files of LOADERS: importlib other than importlib.util.
    spec_from_file_location and importlib.util.module_from_spec; elsewhere the
    attribute exec_module;
  - os.system, os.popen, os.exec*, os.spawn*, os.posix_spawn*, os.startfile,
    imported or as attributes; the keyword shell of a call; the string "-c" in a
    list or a tuple; the keyword cache in any call, and Lark.load, Lark._load
    and Lark.deserialize (the cache and the saved parsers of Lark are pickles);
  - os, sys, subprocess or importlib.util imported under another name.

LOADERS are the two files that load a module from a file: gate.py loads the host
module named by its configuration, host_example.py loads action_hash.py of this
repository.

Not checked: what the modules of ALLOWED_PY and the library lark do and import
themselves; a name built at run time and given to getattr, or a module reached
through an object that the code holds (reflection); what the programs do that
the code starts with subprocess, and their arguments built at run time (the gate
runs triel check, which runs the evaluator, whose source this check reads); the
flags given to GHC outside the files; a compiled file in __pycache__, which
Python may run in place of its source; the host module of the operator; the tests
and the folders parser/corpus (tools that measure the corpus) and
hosts/claude-code/ihitl (the servers and the script of the runs in Claude Code),
which no file of the scope imports. It is a check of the source, not a proof that
no connection is opened: it guards against a networking dependency added by
mistake, not against code written to hide one.

Exit code 0 when nothing is found; 1 with one line per finding, and 1 when a
pattern of the scope or a file of LOADERS matches no file.
"""
import ast
import io
import re
import sys
import tokenize
from pathlib import Path

SCOPE_HS = ["evaluator/Main.hs", "evaluator/generated/*.hs"]
SCOPE_PY = ["parser/*.py", "hosts/claude-code/*.py", "packaging/triel_lang/*.py"]
HASKELL_ALLOWED = {"Prelude", "Data.Bits", "Data.Char", "Data.List", "System.Environment",
                   "System.Exit", "System.IO", "TRIEL"}
HASKELL_EXTENSIONS = {"EmptyDataDecls", "RankNTypes", "ScopedTypeVariables"}
HASKELL_PRAGMAS = {"LANGUAGE", "OPTIONS_GHC", "OPTIONS", "INLINE", "NOINLINE", "INLINABLE",
                   "SPECIALIZE", "SPECIALISE", "UNPACK", "NOUNPACK", "MINIMAL", "COMPLETE"}
ALLOWED_PY = {"argparse", "base64", "calendar", "contextlib", "datetime", "decimal", "fcntl",
              "fractions", "hashlib", "io", "json", "math", "os", "os.path", "pathlib", "re",
              "secrets", "signal", "subprocess", "sys", "time", "unicodedata", "__future__",
              "lark", "lark.exceptions"}
LOADERS = {"hosts/claude-code/gate.py", "hosts/claude-code/host_example.py"}
LOADER_CALLS = {"spec_from_file_location", "module_from_spec"}
NAMES = {"__import__", "exec", "eval", "compile", "import_module", "breakpoint", "vars",
         "globals", "locals"}
DUNDERS = {"__name__", "__doc__", "__file__", "__all__", "__version__", "__init__",
           "__enter__", "__exit__"}
ATTRS = {"import_module", "load_module"}
OS_PROGRAMS = re.compile(r"(system|popen|exec\w*|spawn\w*|posix_spawn\w*|startfile)$")
NO_ALIAS = {"os", "sys", "subprocess", "importlib.util"}
COMPILED = {".pyc", ".pyo", ".so", ".pyd"}
LARK_LOADS = {"load", "_load", "deserialize"}


def files(root: Path, patterns):
    out = []
    for p in patterns:
        out += sorted(f for f in root.glob(p) if f.is_file())
    return out


# --- Haskell ---------------------------------------------------------------------

SYMBOL = set("!#$%&*+./<=>?@\\^|-~:")


def hs_lex(text: str):
    """Tokens (kind, value, line) of a Haskell source, and the pragmas (text,
    line) and errors (line, message) met on the way. Comments are dropped."""
    toks, pragmas, errors = [], [], []
    i, n, line = 0, len(text), 1

    def ident_char(c):
        return c.isalnum() or c in "_'"

    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
            continue
        if c.isspace():
            i += 1
            continue
        if text.startswith("{-", i):
            start, depth, j = line, 0, i
            pragma = text.startswith("{-#", i)
            while j < n:
                if text.startswith("{-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-}", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    if text[j] == "\n":
                        line += 1
                    j += 1
            if depth:
                errors.append((start, "a comment that does not end"))
                return toks, pragmas, errors
            if pragma:
                pragmas.append((text[i + 3:j - 2].strip(" \t\n#"), start))
            i = j
            continue
        if c in SYMBOL:
            j = i
            while j < n and text[j] in SYMBOL:
                j += 1
            run = text[i:j]
            if len(run) >= 2 and set(run) == {"-"}:
                while j < n and text[j] != "\n":
                    j += 1
                i = j
                continue
            toks.append(("sym", run, line))
            i = j
            continue
        if c == '"':
            j, start = i + 1, line
            while True:
                if j >= n or text[j] == "\n":
                    errors.append((start, "a string that does not end"))
                    return toks, pragmas, errors
                if text[j] == "\\":
                    if j + 1 < n and text[j + 1].isspace():
                        j += 1
                        while j < n and text[j].isspace():
                            if text[j] == "\n":
                                line += 1
                            j += 1
                        if j >= n or text[j] != "\\":
                            errors.append((start, "a string gap that does not end"))
                            return toks, pragmas, errors
                        j += 1
                        continue
                    j += 2
                    continue
                if text[j] == '"':
                    break
                j += 1
            toks.append(("str", text[i + 1:j], start))
            i = j + 1
            continue
        if c == "'":
            m = re.compile(r"'(?:[^'\\\n]|\\(?:[^\n']{1,12}|'))'").match(text, i)
            if not m:
                errors.append((line, "a character that the check cannot read"))
                return toks, pragmas, errors
            toks.append(("chr", m.group(0), line))
            i = m.end()
            continue
        if c.isalpha() or c == "_":
            j = i
            while j < n and ident_char(text[j]):
                j += 1
            while (text[i].isupper() and j + 1 < n and text[j] == "."
                   and (text[j + 1].isalpha() or text[j + 1] == "_")):
                k = j + 1
                while k < n and ident_char(text[k]):
                    k += 1
                last = text[j + 1]
                j = k
                if not last.isupper():
                    break
            toks.append(("id", text[i:j], line))
            i = j
            continue
        toks.append(("sym", c, line))
        i += 1
    return toks, pragmas, errors


MODID = re.compile(r"[A-Z][A-Za-z0-9_']*(\.[A-Z][A-Za-z0-9_']*)*$")


def check_hs(path: Path, rel: str):
    text = path.read_text(encoding="utf-8")
    toks, pragmas, errors = hs_lex(text)
    found = [f"{rel}:{ln}: {msg}" for ln, msg in errors]
    for n, line in enumerate(text.split("\n"), 1):
        if any(ord(ch) > 127 for ch in line):
            found.append(f"{rel}:{n}: a character outside ASCII")
    for m in re.finditer(r"^#", text, re.M):
        found.append(f"{rel}:{text.count(chr(10), 0, m.start()) + 1}: a line that begins with #")
    for body, ln in pragmas:
        words = body.split(None, 1)
        kind = words[0].upper() if words else ""
        rest = words[1] if len(words) > 1 else ""
        if kind not in HASKELL_PRAGMAS:
            found.append(f"{rel}:{ln}: the pragma {kind or '(empty)'}, not in HASKELL_PRAGMAS")
        elif kind == "LANGUAGE":
            for ext in (e.strip() for e in rest.split(",")):
                if ext not in HASKELL_EXTENSIONS:
                    found.append(f"{rel}:{ln}: the extension {ext}, not in HASKELL_EXTENSIONS")
        elif kind in ("OPTIONS_GHC", "OPTIONS"):
            for flag in rest.split():
                if not flag.startswith("-W"):
                    found.append(f"{rel}:{ln}: the flag {flag} in {kind}")
    for k, (kind, value, ln) in enumerate(toks):
        if kind != "id":
            continue
        if value == "foreign":
            found.append(f"{rel}:{ln}: the word foreign (foreign import)")
        if value != "import":
            continue
        j = k + 1
        if j < len(toks) and toks[j][1] == "safe":
            found.append(f"{rel}:{ln}: import safe")
            j += 1
        if j < len(toks) and toks[j][1] == "qualified":
            j += 1
        if j < len(toks) and toks[j][0] == "str":
            found.append(f"{rel}:{ln}: import with a package name \"{toks[j][1]}\"")
            j += 1
        if j >= len(toks) or toks[j][0] != "id" or not MODID.match(toks[j][1]):
            found.append(f"{rel}:{ln}: an import that the check cannot read")
        elif toks[j][1] not in HASKELL_ALLOWED:
            found.append(f"{rel}:{ln}: import of the Haskell module {toks[j][1]}, not in HASKELL_ALLOWED")
    return found


# --- Python ----------------------------------------------------------------------

def dotted(node):
    """The dotted name of a chain of attributes on a name, or None."""
    parts = []
    while isinstance(node, ast.Attribute):
        parts.append(node.attr)
        node = node.value
    if isinstance(node, ast.Name):
        return ".".join([node.id] + parts[::-1])
    return None


def attr_finding(full: str, rel: str):
    """A finding for the attribute (or the name imported) full, a dotted name."""
    head, _, attr = full.rpartition(".")
    if attr in ATTRS:
        return f"the attribute {attr}"
    if attr == "exec_module" and rel not in LOADERS:
        return "the attribute exec_module"
    if full == "sys.modules":
        return "sys.modules"
    if head == "os" and OS_PROGRAMS.match(attr):
        return f"os.{attr}, which starts a program"
    if head == "importlib.util" and attr not in LOADER_CALLS:
        return f"importlib.util.{attr}"
    if head == "importlib" and attr != "util":
        return f"importlib.{attr}"
    if head.split(".")[-1] == "Lark" and attr in LARK_LOADS:
        return f"Lark.{attr}, which reads a pickle"
    return None


def import_finding(name: str, rel: str, local):
    if name == "importlib.util":
        return None if rel in LOADERS else "import importlib.util, outside the files of LOADERS"
    if name in ALLOWED_PY or name in local:
        return None
    return f"import {name}, not a module of ALLOWED_PY nor a file of the scope"


def check_py(path: Path, rel: str, local):
    data = path.read_bytes()
    try:
        encoding, _ = tokenize.detect_encoding(io.BytesIO(data).readline)
    except SyntaxError as e:
        return [f"{rel}: an encoding that the check cannot read ({e})"]
    if encoding not in ("utf-8", "utf-8-sig"):
        return [f"{rel}: the encoding {encoding} is declared, not UTF-8"]
    try:
        tree = ast.parse(data, filename=rel)
    except SyntaxError as e:
        return [f"{rel}:{e.lineno}: the file does not parse"]
    found = []
    seen_importlib = set()
    for node in ast.walk(tree):
        if (isinstance(node, ast.Attribute) and node.attr in LOADER_CALLS and rel in LOADERS
                and dotted(node) == f"importlib.util.{node.attr}"):
            seen_importlib.add(id(node.value.value))
    for node in ast.walk(tree):
        msgs = []
        if isinstance(node, ast.Import):
            for a in node.names:
                m = import_finding(a.name, rel, local)
                if m:
                    msgs.append(m)
                if a.asname and a.name in NO_ALIAS:
                    msgs.append(f"import {a.name} as {a.asname}")
        elif isinstance(node, ast.ImportFrom):
            if node.level:
                msgs.append("a relative import")
            elif node.module:
                m = import_finding(node.module, rel, local)
                if m:
                    msgs.append(m)
                for a in node.names:
                    if a.name == "*":
                        msgs.append(f"from {node.module} import *")
                        continue
                    m = attr_finding(f"{node.module}.{a.name}", rel)
                    if m:
                        msgs.append(m)
                    if a.name in NAMES or (a.name.startswith("__") and a.name.endswith("__")
                                           and a.name not in DUNDERS):
                        msgs.append(f"from {node.module} import {a.name}")
        elif isinstance(node, ast.Name):
            if node.id in NAMES:
                msgs.append(f"the name {node.id}")
            elif node.id.startswith("__") and node.id.endswith("__") and node.id not in DUNDERS:
                msgs.append(f"the name {node.id}")
            elif node.id == "importlib" and rel in LOADERS and id(node) not in seen_importlib:
                msgs.append("importlib other than importlib.util." + " and ".join(sorted(LOADER_CALLS)))
        elif isinstance(node, ast.Attribute):
            if node.attr.startswith("__") and node.attr.endswith("__") and node.attr not in DUNDERS:
                msgs.append(f"the attribute {node.attr}")
            full = dotted(node)
            m = attr_finding(full if full else "?." + node.attr, rel)
            if m:
                msgs.append(m)
        elif isinstance(node, ast.Call):
            f = node.func
            if (isinstance(f, ast.Name) and f.id in ("getattr", "setattr", "delattr", "hasattr")
                    and len(node.args) >= 2 and isinstance(node.args[1], ast.Constant)
                    and isinstance(node.args[1].value, str)):
                s = node.args[1].value
                if (s in NAMES | ATTRS | {"exec_module", "modules"}
                        or (s.startswith("__") and s.endswith("__") and s not in DUNDERS)
                        or (dotted(node.args[0]) == "os" and OS_PROGRAMS.match(s))):
                    msgs.append(f"{f.id} of {s}")
            for kw in node.keywords:
                if kw.arg == "shell":
                    msgs.append("the keyword shell")
                if kw.arg == "cache":
                    msgs.append("the keyword cache (of Lark or another call)")
        elif isinstance(node, (ast.List, ast.Tuple)):
            if any(isinstance(e, ast.Constant) and e.value == "-c" for e in node.elts):
                msgs.append('the string "-c" in a list of arguments')
        for m in msgs:
            found.append(f"{rel}:{node.lineno}: {m}")
    return found


def check_folders(root: Path, py):
    """Compiled modules, and files or folders that would be imported in place of
    a module of ALLOWED_PY or of the scope."""
    found = []
    read = {f.resolve() for f in py}
    names = {n.split(".")[0] for n in ALLOWED_PY} | {f.stem for f in py if f.stem != "__init__"}
    for folder in sorted({f.parent for f in files(root, SCOPE_PY)}):
        for entry in sorted(folder.rglob("*")):
            rel = entry.relative_to(root).as_posix()
            if entry.is_file() and entry.suffix in COMPILED and entry.parent.name != "__pycache__":
                found.append(f"{rel}: a compiled module")
        for entry in sorted(folder.rglob("*")):
            rel = entry.relative_to(root).as_posix()
            stem = entry.name.split(".")[0]
            if (entry.resolve() in read or "__pycache__" in entry.parts
                    or (entry.parent == folder and entry.name.startswith("test_"))):
                continue
            if stem in names and (entry.is_dir() or entry.suffix in {".py"} | COMPILED):
                found.append(f"{rel}: imported in place of the module {stem}")
    return found


def main(argv):
    root = Path(argv[1]) if len(argv) > 1 else Path(".")
    findings = []
    empty = [p for p in SCOPE_HS + SCOPE_PY if not files(root, [p])]
    empty += [p for p in sorted(LOADERS) if not (root / p).is_file()]
    if empty:
        print("no files to check for " + ", ".join(empty) + ": run from the root of the repository")
        return 1
    hs = files(root, SCOPE_HS)
    py = [f for f in files(root, SCOPE_PY) if not f.name.startswith("test_")]
    local = {f.parent.name if f.stem == "__init__" else f.stem for f in py}
    for f in hs:
        findings += check_hs(f, f.relative_to(root).as_posix())
    for f in py:
        findings += check_py(f, f.relative_to(root).as_posix(), local)
    findings += check_folders(root, py)
    for line in findings:
        print(line)
    if findings:
        return 1
    print(f"nothing found by check_no_network in {len(hs)} Haskell and {len(py)} Python files")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
