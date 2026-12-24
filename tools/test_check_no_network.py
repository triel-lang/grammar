"""Tests of tools/check_no_network.py, run from the root of the repository:

    python3 -m pytest -q tools/test_check_no_network.py

Each test copies the files of the scope into a temporary directory, changes one
of them, and runs the check there. A wrong check that each test catches:
  - test_import_inside_a_function: a check that reads only the imports at the
    top level of a file;
  - test_submodule_from_import, test_submodule_import_as: a check that reads
    only `import`, or only the first component of a dotted name;
  - test_builtin_import, test_import_module, test_exec: a check that reads only
    import statements and lets a module named in a string through;
  - test_haskell_network, test_haskell_qualified_process: a check that reads only
    unqualified imports, or that allows System.Process;
  - test_new_file_in_hosts, test_new_file_in_parser: a check with a fixed list
    of files instead of the patterns of SCOPE_PY;
  - test_package_init: a check without packaging/triel_lang;
  - test_clean_copy and test_repository: a check that reports something on the
    code of the repository;
  - test_tests_and_ihitl_are_outside: a check that reads the tests or the
    folder ihitl, which the docstring of the check puts outside it;
  - test_python_bypass (one case for each way found by the review of
    05.12.2026): a check with a list of forbidden modules instead of a list of
    allowed ones, one that lets a name, a dunder, sys.modules, load_module, a
    program started by os (also through getattr or a star import) or with
    shell or "-c" through, one that lets the cache of Lark through under
    another name, one that reads the
    file as UTF-8 without its declared encoding, or that allows importlib.util
    in full, exec_module outside the loaders, or os under another name;
  - test_closure: a check that accepts a local import of a file that it does
    not read (a subfolder, a test, the folder ihitl);
  - test_init_in_a_subfolder: a check that takes an __init__.py in a subfolder
    for a module put in place of another;
  - test_compiled_and_shadowing: a check that reads only .py files, or that
    lets a file or a folder, also in a subfolder, take the place of an allowed
    module;
  - test_haskell_bypass (one case for each way found by the review): a check
    that reads imports line by line from the start of a line, that does not
    treat a comment as a space, that takes an operator such as --> or --⊕ for a
    comment, that lets an import it cannot read through, or that does not read
    pragmas and lines of the preprocessor;
  - test_haskell_text_is_not_code: a check that reads imports inside comments
    and strings;
  - test_no_files, test_a_pattern_without_files: a check that passes when the
    root, one pattern of the scope or a file of LOADERS has no file;
  - test_every_name: a check whose list NAMES lacks one of its names;
  - test_allowed_code: a check that flags re.compile, an attribute eval, os.path,
    json.load, subprocess with an argument list, an import of __version__, of
    __future__ or of the package triel_lang;
  - test_loaders_only: a check that allows importlib.util and exec_module in
    every file.
"""
import shutil
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "tools"))
import check_no_network as cnn  # noqa: E402


@pytest.fixture
def copy(tmp_path):
    for pattern in cnn.SCOPE_HS + cnn.SCOPE_PY:
        for f in REPO.glob(pattern):
            target = tmp_path / f.relative_to(REPO)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f, target)
    return tmp_path


def run(root, capsys):
    code = cnn.main(["check_no_network.py", str(root)])
    return code, capsys.readouterr().out


def add(path: Path, text: str):
    path.write_text(path.read_text(encoding="utf-8") + text, encoding="utf-8")


def test_repository(capsys):
    code, out = run(REPO, capsys)
    assert code == 0, out
    assert "nothing found by check_no_network" in out


def test_clean_copy(copy, capsys):
    assert run(copy, capsys)[0] == 0


def test_import_inside_a_function(copy, capsys):
    add(copy / "hosts/claude-code/gate.py", "\n\ndef _probe():\n    import socket\n    return socket\n")
    code, out = run(copy, capsys)
    assert code == 1 and "hosts/claude-code/gate.py" in out and "import socket" in out


def test_submodule_from_import(copy, capsys):
    add(copy / "parser/triel_host.py", "\nfrom urllib.request import urlopen\n")
    code, out = run(copy, capsys)
    assert code == 1 and "parser/triel_host.py" in out and "import urllib.request" in out


def test_submodule_import_as(copy, capsys):
    add(copy / "hosts/claude-code/host_example.py", "\nimport http.client as hc\n")
    code, out = run(copy, capsys)
    assert code == 1 and "import http.client" in out


def test_builtin_import(copy, capsys):
    add(copy / "parser/triel.py", "\n_ssl = __import__(\"ssl\")\n")
    code, out = run(copy, capsys)
    assert code == 1 and "parser/triel.py" in out and "the name __import__" in out


def test_import_module(copy, capsys):
    add(copy / "parser/triel_eval.py", "\nimport importlib\n_a = importlib.import_module(\"asyncio\")\n")
    code, out = run(copy, capsys)
    assert code == 1 and "the attribute import_module" in out


def test_exec(copy, capsys):
    add(copy / "hosts/claude-code/approve.py", "\nexec(\"import socket\")\n")
    code, out = run(copy, capsys)
    assert code == 1 and "the name exec" in out


def test_haskell_network(copy, capsys):
    p = copy / "evaluator/Main.hs"
    p.write_text("import Network.Socket\n" + p.read_text(encoding="utf-8"), encoding="utf-8")
    code, out = run(copy, capsys)
    assert code == 1 and "Network.Socket" in out


def test_haskell_qualified_process(copy, capsys):
    p = copy / "evaluator/generated/TRIEL.hs"
    text = p.read_text(encoding="utf-8")
    assert "import qualified Prelude;" in text
    p.write_text(text.replace("import qualified Prelude;", "import qualified Prelude;\nimport qualified System.Process;", 1),
                 encoding="utf-8")
    code, out = run(copy, capsys)
    assert code == 1 and "System.Process" in out


def test_new_file_in_hosts(copy, capsys):
    (copy / "hosts/claude-code/fetch_rates.py").write_text("import requests\n", encoding="utf-8")
    code, out = run(copy, capsys)
    assert code == 1 and "fetch_rates.py" in out


def test_new_file_in_parser(copy, capsys):
    (copy / "parser/triel_watch.py").write_text("import selectors\n", encoding="utf-8")
    code, out = run(copy, capsys)
    assert code == 1 and "triel_watch.py" in out


def test_package_init(copy, capsys):
    add(copy / "packaging/triel_lang/__init__.py", "\nfrom multiprocessing.connection import Client\n")
    code, out = run(copy, capsys)
    assert code == 1 and "packaging/triel_lang/__init__.py" in out


def test_tests_and_ihitl_are_outside(copy, capsys):
    (copy / "parser/test_new.py").write_text("import socket\n", encoding="utf-8")
    (copy / "hosts/claude-code/ihitl").mkdir(parents=True, exist_ok=True)
    (copy / "hosts/claude-code/ihitl/server.py").write_text("import socket\n", encoding="utf-8")
    assert run(copy, capsys)[0] == 0


# --- Ways around the check that it must catch ---------------------------------------

@pytest.mark.parametrize("name, file, code, word", [
    # a networking module reached through an allowed-looking module (A1, A2)
    ("email_utils", "parser/triel_host.py",
     "\nimport email.utils\n\n\ndef _up(h):\n    return email.utils.socket.create_connection((h, 443))\n",
     "import email.utils"),
    ("logging_config", "hosts/claude-code/gate.py",
     "\n\ndef _log_to(host):\n    import logging.config\n    logging.config.dictConfig({'version': 1})\n",
     "import logging.config"),
    # code run from a string by a module of the standard library (A4, A5, C4, C6, C7)
    ("cprofile", "parser/triel.py", "\n\ndef _profiled(stmt):\n    import cProfile\n    cProfile.run(stmt)\n",
     "import cProfile"),
    ("timeit", "parser/triel.py", "\nimport timeit\n", "import timeit"),
    ("doctest", "parser/triel.py", "\nimport doctest\n", "import doctest"),
    ("pkgutil", "parser/triel_eval.py", "\nimport pkgutil\n_r = pkgutil.resolve_name\n", "import pkgutil"),
    ("low_level_pickle", "parser/triel_eval.py", "\nimport _pickle\n", "import _pickle"),
    ("typing", "parser/triel_eval.py", "\nimport typing\n", "import typing"),
    ("xml_sax", "parser/triel_eval.py", "\nimport xml.sax\n", "import xml.sax"),
    ("ctypes", "parser/triel_to_core.py", "\nimport ctypes\n", "import ctypes"),
    ("from_logging_handlers", "parser/triel_parser.py", "\nfrom logging import handlers\n", "import logging"),
    ("low_level_socket", "parser/triel.py", "\nimport _socket\n", "import _socket"),
    # importlib.util in full in a loader (A6)
    ("find_spec", "hosts/claude-code/gate.py",
     "\n\ndef _load_named(name):\n    import importlib.util\n    return importlib.util.find_spec(name)\n",
     "importlib.util.find_spec"),
    ("importlib_dunder", "hosts/claude-code/host_example.py", "\n_s = importlib.__import__('socket')\n",
     "the attribute __import__"),
    ("importlib_passed", "hosts/claude-code/host_example.py", "\n_lib = importlib\n", "importlib other than"),
    # builtins under another name, sys.modules, reflection (C1, C2, C3, C5, C8, C9)
    ("from_builtins", "packaging/triel_lang/__init__.py", "\nfrom builtins import __import__ as _load\n",
     "import builtins"),
    ("builtins_alias", "hosts/claude-code/action_hash.py", "\nimport builtins as _b\n_run = _b.exec\n",
     "import builtins"),
    ("sys_modules", "parser/triel.py", "\n_imp = sys.modules['builtins'].__import__\n", "sys.modules"),
    ("vars", "parser/triel.py", "\n_t = vars(sys)\n", "the name vars"),
    ("loader", "hosts/claude-code/action_hash.py", "\n_m = type(__loader__)\n", "the name __loader__"),
    ("load_module", "parser/triel.py", "\n_m = _x.load_module('socket')\n", "the attribute load_module"),
    ("breakpoint", "parser/triel.py", "\nbreakpoint()\n", "the name breakpoint"),
    ("subclasses", "parser/triel.py", "\n_c = ().__class__.__base__.__subclasses__()\n", "the attribute __class__"),
    ("getattr_dunder", "parser/triel.py", "\n_f = getattr(sys, '__dict__')\n", "getattr of __dict__"),
    ("getattr_import_module", "parser/triel_host.py", "\n_f = getattr(_m, 'import_module')\n",
     "getattr of import_module"),
    ("builtins_dict", "hosts/claude-code/approve.py", "\n_f = __builtins__['__import__']\n", "__builtins__"),
    # programs started with code (the reservation of the review)
    ("os_system", "parser/triel.py", "\nos.system('true')\n", "os.system"),
    ("from_os_popen", "parser/triel_eval.py", "\nfrom os import popen\n", "os.popen"),
    ("os_execv", "hosts/claude-code/gate.py", "\n_e = os.execv\n", "os.execv"),
    ("shell", "parser/triel_eval.py", "\nsubprocess.run('true', shell=True)\n", "the keyword shell"),
    ("dash_c", "hosts/claude-code/gate.py", "\n_args = [sys.executable, '-c', 'pass']\n", '"-c"'),
    ("os_alias", "parser/triel.py", "\nimport os as _o\n", "import os as _o"),
    ("lark_cache", "parser/triel_parser.py", "\n_p = Lark('start: \"a\"', cache='grammar.cache')\n",
     "the keyword cache"),
    ("lark_cache_alias", "parser/triel_parser.py", "\nfrom lark import Lark as _L\n_p = _L('start: \"a\"', cache=True)\n",
     "the keyword cache"),
    ("lark_cache_attribute", "parser/triel_parser.py", "\nimport lark\n_p = lark.Lark('start: \"a\"', cache=True)\n",
     "the keyword cache"),
    ("lark_load", "parser/triel_parser.py", "\n_p = Lark.load(open('saved.pickle', 'rb'))\n", "Lark.load"),
    ("lark_submodule", "parser/triel_parser.py", "\nimport lark.parsers.lalr_parser\n", "import lark.parsers.lalr_parser"),
    ("star_os", "parser/triel.py", "\nfrom os import *\n_r = system('true')\n", "from os import *"),
    ("star_sys", "parser/triel_eval.py", "\nfrom sys import *\n", "from sys import *"),
    ("getattr_os_system", "parser/triel.py", "\n_r = getattr(os, 'system')('true')\n", "getattr of system"),
    # a relative import
    ("relative", "packaging/triel_lang/__init__.py", "\nfrom . import x\n", "a relative import"),
    ("exec_module_elsewhere", "parser/triel_host.py", "\ndef _load(spec):\n    spec.loader.exec_module(None)\n",
     "the attribute exec_module"),
])
def test_python_bypass(copy, capsys, name, file, code, word):
    add(copy / file, code)
    rc, out = run(copy, capsys)
    assert rc == 1 and file in out and word in out, (name, out)


def test_encoding(copy, capsys):
    # (C10) Python decodes this file as UTF-7, in which +AAo- is a line feed:
    # it then holds the line "import socket"
    (copy / "parser/triel_utf7.py").write_bytes(b"# coding: utf-7\nx = 1 #+AAo-import socket\n")
    rc, out = run(copy, capsys)
    assert rc == 1 and "triel_utf7.py" in out and "utf-7" in out, out


def test_utf8_declared(copy, capsys):
    (copy / "parser/triel_utf8.py").write_bytes(b"# -*- coding: utf-8 -*-\nimport json\n")
    assert run(copy, capsys)[0] == 0


@pytest.mark.parametrize("name, files, importer, word", [
    # a package in a subfolder of the scope (A3)
    ("subfolder", {"parser/triel_util/__init__.py": "import socket\n"}, "import triel_util", "import triel_util"),
    # a test, which the check does not read
    ("test_module", {"parser/test_support.py": "import socket\n"}, "from test_support import x", "import test_support"),
    # a module of the folder ihitl, put on the path by the importer
    ("ihitl", {"hosts/claude-code/ihitl/server.py": "import socket\n"},
     "sys.path.insert(0, 'ihitl')\nimport server", "import server"),
])
def test_closure(copy, capsys, name, files, importer, word):
    for rel, text in files.items():
        (copy / rel).parent.mkdir(parents=True, exist_ok=True)
        (copy / rel).write_text(text, encoding="utf-8")
    target = "hosts/claude-code/gate.py" if name == "ihitl" else "parser/triel_host.py"
    add(copy / target, "\n" + importer + "\n")
    rc, out = run(copy, capsys)
    assert rc == 1 and word in out, (name, out)


@pytest.mark.parametrize("name, rel, word", [
    ("pyc", "parser/fastpath.pyc", "a compiled module"),
    ("so", "hosts/claude-code/fastpath.cpython-312-x86_64-linux-gnu.so", "a compiled module"),
    ("shadow_file", "parser/json.so", "in place of the module json"),
    ("shadow_folder", "parser/decimal/__init__.py", "in place of the module decimal"),
    ("shadow_nested", "hosts/claude-code/ihitl/json.py", "in place of the module json"),
    ("shadow_package", "parser/triel_lang/__init__.py", "in place of the module triel_lang"),
    ("compiled_nested", "parser/corpus/fast.so", "a compiled module"),
])
def test_compiled_and_shadowing(copy, capsys, name, rel, word):
    (copy / rel).parent.mkdir(parents=True, exist_ok=True)
    (copy / rel).write_bytes(b"")
    rc, out = run(copy, capsys)
    assert rc == 1 and word in out, (name, out)


def test_init_in_a_subfolder(copy, capsys):
    (copy / "parser/corpus").mkdir(parents=True, exist_ok=True)
    (copy / "parser/corpus/__init__.py").write_text("", encoding="utf-8")
    assert run(copy, capsys)[0] == 0


def test_pycache_is_not_a_finding(copy, capsys):
    (copy / "parser/__pycache__").mkdir()
    (copy / "parser/__pycache__/triel.cpython-312.pyc").write_bytes(b"")
    assert run(copy, capsys)[0] == 0


@pytest.mark.parametrize("name, text, word", [
    ("foreign", "foreign import ccall \"connect\" c_connect :: Int -> IO Int\n", "foreign"),
    ("foreign_comment", "foreign {- -} import ccall unsafe \"stdlib.h system\" c_system :: Int\n", "foreign"),
    ("package", "import \"network\" Network.Socket\n", "package name"),
    ("package_no_space", "import \"network\"Network.Socket\n", "package name"),
    ("safe", "import safe Data.List\n", "import safe"),
    ("two_lines", "import\n  Network.Socket\n", "Network.Socket"),
    # a comment between the keyword and the name (B1)
    ("block_comment", "import {- -} Foreign.C.Types (CInt (..))\n", "Foreign.C.Types"),
    ("line_comment", "import -- process\n  System.Process (callCommand)\n", "System.Process"),
    # an import not at the start of a line (B2)
    ("after_semicolon", "import Data.List (intercalate); import System.Process (callCommand)\n", "System.Process"),
    ("indented", " import System.Process\n", "System.Process"),
    ("dash_operator", "import TRIEL ((-->)); import System.Process (callCommand)\n", "System.Process"),
    # a Unicode symbol after two dashes: GHC reads an operator, a lexer of ASCII a comment
    ("unicode_operator", "import Data.Char hiding ((--\u2295)); import System.Process (callCommand)\n",
     "outside ASCII"),
    # the preprocessor and programs run by GHC (B3, B4)
    ("cpp", "{-# LANGUAGE CPP #-}\n", "the extension CPP"),
    ("cpp_lower", "{-# language CPP #-}\n", "the extension CPP"),
    ("include", "#include \"imports.inc\"\n", "a line that begins with #"),
    ("pgmF", "{-# OPTIONS_GHC -F -pgmF ./evaluator/pp.sh #-}\n", "the flag -F"),
    ("xcpp", "{-# OPTIONS_GHC -Wall -XCPP #-}\n", "the flag -XCPP"),
    ("template", "{-# LANGUAGE TemplateHaskell #-}\n", "the extension TemplateHaskell"),
    ("source", "{-# SOURCE #-}\n", "the pragma SOURCE"),
    # what the check cannot read is a finding
    ("unreadable", "import imp_macro\n", "cannot read"),
    ("comment_open", "{- an open comment\n", "does not end"),
])
def test_haskell_bypass(copy, capsys, name, text, word):
    p = copy / "evaluator/Main.hs"
    p.write_text(text + p.read_text(encoding="utf-8"), encoding="utf-8")
    rc, out = run(copy, capsys)
    assert rc == 1 and word in out, (name, out)


def test_haskell_text_is_not_code(copy, capsys):
    p = copy / "evaluator/Main.hs"
    text = p.read_text(encoding="utf-8")
    p.write_text(text + "\n{- An example:\nimport Network.Socket\n{- nested -} -}\n"
                 "exampleText :: String\nexampleText = \"import System.Process\"\n"
                 "(-->) :: Int -> Int -> Int\n(-->) a b = a\n-- import Network.HTTP\n",
                 encoding="utf-8")
    code, out = run(copy, capsys)
    assert code == 0, out


def test_no_files(tmp_path, capsys):
    assert run(tmp_path, capsys)[0] == 1


@pytest.mark.parametrize("pattern", sorted(cnn.SCOPE_HS + cnn.SCOPE_PY) + sorted(cnn.LOADERS))
def test_a_pattern_without_files(copy, capsys, pattern):
    for f in copy.glob(pattern):
        f.unlink()
    rc, out = run(copy, capsys)
    assert rc == 1 and "no files to check" in out and pattern in out, out


@pytest.mark.parametrize("name", sorted(cnn.NAMES))
def test_every_name(copy, capsys, name):
    add(copy / "parser/triel_eval.py", f"\n_x = {name}\n")
    rc, out = run(copy, capsys)
    assert rc == 1 and f"the name {name}" in out, out


def test_allowed_code(copy, capsys):
    p = copy / "parser/triel_eval.py"
    p.write_text("from __future__ import annotations\n" + p.read_text(encoding="utf-8"), encoding="utf-8")
    add(copy / "parser/triel_eval.py", "\nfrom lark import __version__ as _lark_version\nimport triel_lang\n"
        "_d = json.load(open('x.json'))\n"
        "_p = re.compile('x')\n_o = Path('.').exists()\n"
        "_r = subprocess.run([sys.executable, '-I', 'x.py'])\n_n = os.path.join('a', 'b')\n"
        "_s = type(_p).__name__\n\n\ndef _f(obj):\n    return obj.eval()\n")
    code, out = run(copy, capsys)
    assert code == 0, out


def test_loaders_only(copy, capsys):
    add(copy / "parser/triel_eval.py", "\nimport importlib.util\n")
    rc, out = run(copy, capsys)
    assert rc == 1 and "parser/triel_eval.py" in out and "importlib.util" in out
