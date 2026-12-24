"""Tests of tools/check_hidden_characters.py.

Run from the root of the repository:
  python3 -m pytest -q tools/test_check_hidden_characters.py

Each test builds a small git working tree in a temporary directory, adds files
to its index and runs the script on it; the last test runs it on the
repository itself. Every hidden character is written in this file by its code
point (chr), so that the file holds none. The version of Unicode that the script
prints is that of the table of the translator, 15.0.0, on every version of Python.
"""
import os
import subprocess
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parent.parent
SCRIPT = REPO / "tools" / "check_hidden_characters.py"
sys.path.insert(0, str(REPO / "tools"))
sys.path.insert(0, str(REPO / "parser"))
import check_hidden_characters  # noqa: E402
import triel_to_core  # noqa: E402

# The version that the last line names: that of the table, whatever the Python.
UNICODE = "Unicode 15.0.0"

# The kinds of hidden characters of formal/core/CORE.md, section 10.6, in groups.
KINDS = {
    "bidirectional controls": (0x202A, 0x202B, 0x202C, 0x202D, 0x202E, 0x2066, 0x2067, 0x2068, 0x2069),
    "zero width": (0x200B, 0x200C, 0x200D, 0x2060),
    "byte order mark": (0xFEFF,),
    "soft hyphen": (0x00AD,),
    "no-break space": (0x00A0,),
    "line and paragraph separators": (0x2028, 0x2029),
    "C0 controls": (0x0000, 0x001B),
    "DEL": (0x007F,),
    "C1 controls": (0x0085,),
    "private use": (0xE000,),
    "unassigned": (0x0378,),
    "outside the Basic Multilingual Plane": (0xE0001, 0x1D173),
    "invisible printable": (0x034F, 0x115F, 0x1160, 0x17B4, 0x180B, 0x180F, 0x2800, 0x3164, 0xFE00, 0xFE0F,
                            0xFFA0, 0xFFFC, 0x13441, 0x13442, 0x16FE4, 0x1D159, 0xE0100, 0xE01EF),
}
ALL = [cp for cps in KINDS.values() for cp in cps]
# In a name, TAB, LF and CR are hidden too; no name can hold U+0000.
IN_NAMES = [cp for cp in ALL if cp != 0x0000] + [0x0009, 0x000A, 0x000D]
CLEAN = "Clean text: été, правило, 規則, \t a tab.\n"


def u(cp):
    return f"U+{cp:04X}"


def make(tmp_path, files):
    """A git working tree in tmp_path/r with files (name -> bytes or str), each
    added to the index; a name may be bytes."""
    root = tmp_path / "r"
    root.mkdir()
    subprocess.run(["git", "init", "-q", str(root)], check=True, capture_output=True)
    names = []
    for name, data in files.items():
        p = root / (os.fsdecode(name) if isinstance(name, bytes) else name)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data.encode("utf-8") if isinstance(data, str) else data)
        names.append(os.fsdecode(name) if isinstance(name, bytes) else name)
    add(root, *names)
    return root


def add(root, *names):
    subprocess.run(["git", "add", "-f", "--", *names], cwd=root, check=True, capture_output=True)


def check(root):
    """The exit code and the lines of the output of the script on root."""
    r = subprocess.run([sys.executable, str(SCRIPT), str(root)], capture_output=True, text=True, encoding="utf-8")
    return r.returncode, r.stdout.splitlines()


def test_the_rule_is_the_one_of_the_translator():
    assert check_hidden_characters.hidden_characters is triel_to_core.hidden_characters
    assert check_hidden_characters.HIDDEN_UNICODE == triel_to_core.HIDDEN_UNICODE == "15.0.0"


def test_a_clean_tree_passes(tmp_path):
    root = make(tmp_path, {"README.md": CLEAN, "a/b.py": "x = 1\r\ny = 2\r\n", "NOSUFFIX": "plain\n",
                           "empty.txt": ""})
    code, lines = check(root)
    assert code == 0, lines
    assert lines == [f"4 files checked, {UNICODE}: no hidden character"]


@pytest.mark.parametrize("cp", ALL, ids=u)
def test_each_kind_in_a_text_file_fails(tmp_path, cp):
    root = make(tmp_path, {"README.md": CLEAN, "notes.md": "first line\nab" + chr(cp) + "c\n"})
    code, lines = check(root)
    assert code == 1
    assert lines[:-1] == [f"notes.md:2:3: hidden character {u(cp)}"]
    assert lines[-1].startswith("2 files checked") and lines[-1].endswith("1 findings")


def test_each_occurrence_is_a_line(tmp_path):
    rlo, zwsp = chr(0x202E), chr(0x200B)
    root = make(tmp_path, {"t.txt": f"{rlo}x{rlo}\n\n  {zwsp}\n"})
    assert check(root) == (1, ["t.txt:1:1: hidden character U+202E", "t.txt:1:3: hidden character U+202E",
                               "t.txt:3:3: hidden character U+200B",
                               f"1 files checked, {UNICODE}: 3 findings"])


def test_a_cr_alone_fails_and_cr_lf_passes(tmp_path):
    root = make(tmp_path, {"crlf.md": "a\r\nb\r\n", "cr.md": "a\rb\n", "end.md": "a\n\r"})
    code, lines = check(root)
    assert code == 1
    assert lines[:-1] == ["cr.md:1:2: hidden character U+000D", "end.md:2:1: hidden character U+000D"]


def test_a_byte_order_mark_is_not_dropped(tmp_path):
    root = make(tmp_path, {"bom.md": b"\xef\xbb\xbfclean\n"})
    assert check(root)[1][:-1] == ["bom.md:1:1: hidden character U+FEFF"]


@pytest.mark.parametrize("cp", IN_NAMES, ids=u)
def test_each_kind_in_a_file_name_or_a_directory_name_fails(tmp_path, cp):
    c = chr(cp)
    root = make(tmp_path, {f"note{c}.md": "clean\n", f"dir{c}/inner.md": "clean\n", "ok.md": "clean\n"})
    code, lines = check(root)
    assert code == 1
    assert sorted(lines[:-1]) == sorted([f"note<{u(cp)}>.md: hidden character {u(cp)} in the file name",
                                         f"dir<{u(cp)}>/inner.md: hidden character {u(cp)} in the file name"])
    for line in lines:
        assert not [x for x in triel_to_core.hidden_characters(line)], line


def test_a_name_with_two_hidden_characters(tmp_path):
    root = make(tmp_path, {"a" + chr(0x200B) + "b\tc" + chr(0x200B) + ".md": "clean\n"})
    assert check(root)[1][:-1] == ["a<U+200B>b<U+0009>c<U+200B>.md: hidden character U+200B in the file name",
                                   "a<U+200B>b<U+0009>c<U+200B>.md: hidden character U+0009 in the file name"]


def test_a_file_name_that_is_not_utf8_fails(tmp_path):
    root = make(tmp_path, {b"bad\xff.md": "clean\n"})
    code, lines = check(root)
    assert code == 1
    assert lines[:-1] == ["bad<U+DCFF>.md: hidden character U+DCFF in the file name"]


def test_a_file_of_any_suffix_or_of_none_is_read(tmp_path):
    root = make(tmp_path, {"new_kind.zzz": "a" + chr(0x2067) + "b\n", "NOSUFFIX": chr(0x200B) + "\n",
                           "plain.json": "{}\n"})
    code, lines = check(root)
    assert code == 1
    assert lines[:-1] == ["NOSUFFIX:1:1: hidden character U+200B", "new_kind.zzz:1:2: hidden character U+2067"]


def test_a_file_that_is_not_utf8_fails(tmp_path):
    root = make(tmp_path, {"blob.bin": b"\xff\xfe\x00bad\xe2\x80\xae", "ok.md": "clean\n"})
    code, lines = check(root)
    assert code == 1
    assert lines[:-1] == ["blob.bin: not UTF-8"]


@pytest.mark.skipif(os.name == "nt", reason="symbolic links")
def test_a_link_is_checked_by_its_name_and_its_target_and_not_read(tmp_path):
    root = make(tmp_path, {"README.md": "clean\n"})
    rlo = chr(0x202E)
    target = root / f"target{rlo}untracked.txt"
    target.write_text(f"x{rlo}y\n", encoding="utf-8")
    os.symlink(target.name, root / "link_ok")
    os.symlink("README.md", root / ("link" + chr(0x200C)))
    os.symlink("README.md", root / "link_clean")
    add(root, "link_ok", "link" + chr(0x200C), "link_clean")
    code, lines = check(root)
    assert code == 1
    assert lines[:-1] == ["link_ok: hidden character U+202E in the target of the link",
                          "link<U+200C>: hidden character U+200C in the file name"]
    assert lines[-1].startswith("4 files checked")
    assert not any(":1:" in line for line in lines)


@pytest.mark.skipif(os.name == "nt", reason="symbolic links")
def test_a_link_to_a_file_with_a_hidden_character_passes(tmp_path):
    root = make(tmp_path, {"README.md": "clean\n"})
    (root / "outside.txt").write_text("x" + chr(0x202E) + "\n", encoding="utf-8")
    os.symlink("outside.txt", root / "link")
    add(root, "link")
    assert check(root)[0] == 0


def test_a_file_in_the_index_and_not_in_the_tree_fails(tmp_path):
    root = make(tmp_path, {"gone.md": "clean\n", "ok.md": "clean\n"})
    (root / "gone.md").unlink()
    code, lines = check(root)
    assert code == 1 and lines[0].startswith("gone.md: cannot be read: ")


def test_exit_codes(tmp_path):
    assert check(make(tmp_path, {"a.md": "clean\n"}))[0] == 0
    (tmp_path / "r" / "a.md").write_text("x" + chr(0x2060) + "\n", encoding="utf-8")
    assert check(tmp_path / "r")[0] == 1
    plain = tmp_path / "not_a_tree"
    plain.mkdir()
    r = subprocess.run([sys.executable, str(SCRIPT), str(plain)], capture_output=True, text=True,
                       env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(tmp_path)))
    assert r.returncode == 2 and "cannot list the files" in r.stderr
    r = subprocess.run([sys.executable, str(SCRIPT), "a", "b"], capture_output=True, text=True)
    assert r.returncode == 2


def test_the_repository_passes():
    r = subprocess.run([sys.executable, str(SCRIPT)], cwd=REPO, capture_output=True, text=True, encoding="utf-8")
    assert r.returncode == 0, r.stdout[-2000:]
    files = subprocess.run(["git", "ls-files", "-z"], cwd=REPO, capture_output=True).stdout.count(b"\0")
    assert r.stdout.splitlines() == [f"{files} files checked, {UNICODE}: "
                                     "no hidden character"]
