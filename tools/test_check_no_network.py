"""Tests of tools/check_no_network.py, run from the root of the repository:

    python3 -m pytest -q tools/test_check_no_network.py

Each test copies the files of the scope into a temporary directory, changes one
of them, and runs the check there. A wrong check that each test catches:
  - test_import_inside_a_function: a check that reads only the imports at the
    top level of a file;
  - test_submodule_from_import, test_submodule_import_as: a check that compares
    the whole dotted name with NETWORK, or that reads only `import`;
  - test_builtin_import, test_import_module, test_exec: a check that reads only
    import statements and lets a module named in a string through;
  - test_haskell_network, test_haskell_qualified_process: a check that reads only
    unqualified imports, or a deny list that does not name System.Process;
  - test_new_file_in_hosts, test_new_file_in_parser: a check with a fixed list
    of files instead of the patterns of SCOPE_PY;
  - test_package_init: a check without packaging/triel_lang;
  - test_clean_copy and test_repository: a check that reports something on
    code without a networking import;
  - test_tests_and_ihitl_are_outside: a check that reads the tests or the
    folder ihitl, which the docstring of the check puts outside it;
  - the tests of the second group (bypass): a check that flags only calls of
    the names, only the name import_module, only modules of NETWORK by their
    first component, or reads Haskell imports line by line;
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
    assert "no networking module" in out


def test_clean_copy(copy, capsys):
    assert run(copy, capsys)[0] == 0


def test_import_inside_a_function(copy, capsys):
    add(copy / "hosts/claude-code/gate.py", "\n\ndef _probe():\n    import socket\n    return socket\n")
    code, out = run(copy, capsys)
    assert code == 1 and "hosts/claude-code/gate.py" in out and "import socket" in out


def test_submodule_from_import(copy, capsys):
    add(copy / "parser/triel_host.py", "\nfrom urllib.request import urlopen\n")
    code, out = run(copy, capsys)
    assert code == 1 and "parser/triel_host.py" in out and "urllib.request" in out


def test_submodule_import_as(copy, capsys):
    add(copy / "hosts/claude-code/host_example.py", "\nimport http.client as hc\n")
    code, out = run(copy, capsys)
    assert code == 1 and "import http.client" in out


def test_builtin_import(copy, capsys):
    add(copy / "parser/triel.py", "\n_ssl = __import__(\"ssl\")\n")
    code, out = run(copy, capsys)
    assert code == 1 and "parser/triel.py" in out and "__import__" in out


def test_import_module(copy, capsys):
    add(copy / "parser/triel_eval.py", "\nimport importlib\n_a = importlib.import_module(\"asyncio\")\n")
    code, out = run(copy, capsys)
    assert code == 1 and "import_module" in out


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


# --- Bypasses that the check must also catch ----------------------------------

@pytest.mark.parametrize("name, file, code, word", [
    ("alias_import", "parser/triel.py", "\nimp = __import__\nimp('socket')\n", "__import__"),
    ("import_module_as", "parser/triel_eval.py", "\nfrom importlib import import_module as load\nload('socket')\n",
     "import importlib"),
    ("getattr_import_module", "parser/triel_host.py", "\nimport importlib.util\n_f = getattr(importlib, 'import_module')\n",
     "getattr of import_module"),
    ("builtins_dict", "hosts/claude-code/approve.py", "\n_f = __builtins__['__import__']\n", "__builtins__"),
    ("builtins_exec", "hosts/claude-code/action_hash.py", "\nimport builtins\nbuiltins.exec('import socket')\n",
     "builtins.exec"),
    ("ctypes", "parser/triel_to_core.py", "\nimport ctypes\n", "import ctypes"),
    ("logging_handlers", "parser/triel_parser.py", "\nimport logging.handlers\n", "import logging.handlers"),
    ("from_logging_handlers", "parser/triel_parser.py", "\nfrom logging import handlers\n", "logging.handlers"),
    ("runpy", "packaging/triel_lang/__init__.py", "\nimport runpy\n", "import runpy"),
    ("low_level_socket", "parser/triel.py", "\nimport _socket\n", "import _socket"),
    ("exec_module_elsewhere", "parser/triel_host.py", "\ndef _load(spec):\n    spec.loader.exec_module(None)\n",
     "exec_module"),
])
def test_bypass(copy, capsys, name, file, code, word):
    add(copy / file, code)
    rc, out = run(copy, capsys)
    assert rc == 1 and file in out and word in out, (name, out)


@pytest.mark.parametrize("name, text, word", [
    ("foreign", "foreign import ccall \"connect\" c_connect :: Int -> IO Int\n", "foreign import"),
    ("package", "import \"network\" Network.Socket\n", "package name"),
    ("safe", "import safe Data.List\n", "import safe"),
    ("two_lines", "import\n  Network.Socket\n", "Network.Socket"),
])
def test_haskell_bypass(copy, capsys, name, text, word):
    p = copy / "evaluator/Main.hs"
    p.write_text(text + p.read_text(encoding="utf-8"), encoding="utf-8")
    rc, out = run(copy, capsys)
    assert rc == 1 and word in out, (name, out)


def test_loaders_only(copy, capsys):
    add(copy / "parser/triel_eval.py", "\nimport importlib.util\n")
    rc, out = run(copy, capsys)
    assert rc == 1 and "parser/triel_eval.py" in out and "importlib.util" in out
