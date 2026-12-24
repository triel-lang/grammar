"""Tests of the table of hidden characters, parser/hidden_characters.txt, and of the
places that read it, the same on every version of Python (CI: the job hidden-table of
parse-examples.yml, on Python 3.10, 3.11, 3.12 and 3.13).

Run from the root of the repository:
  python3 -m pytest -q tools/test_hidden_table.py

The translator reads the set of hidden characters and their names from the table of
Unicode 15.0.0, never from the Unicode database of the Python that runs it
(formal/core/CORE.md, section 10.6), so the set, the names and the words of a refusal
are the same on every Python. The table also holds the canonical combining classes of
Unicode 15.0.0 and the 50 combining marks of unstable class: those of Unicode 14.0.0
and 15.0.0 that Python 3.10 (Unicode 13.0.0) or 3.11 (14.0.0) does not know and gives
class 0, so that whether a string with one of them is in NFC depends on the Python.
The library of a host (unstable_mark of parser/triel_host.py) and the digest of an
approval with "nfc": "require" (hosts/claude-code/action_hash.py, which holds them as
constants of its own) refuse such a string on every Python. The list of the 50 cannot
be made on one Python: tools/make_hidden_table.py only checks that each has a class
other than 0 in 15.0.0, and this file checks, on each Python, that the code points
whose class differs from the table are among them. Every hidden character in this file
is written by its code point (chr), so that the file holds none.
"""
import hashlib
import json
import re
import shutil
import subprocess
import sys
import unicodedata
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "parser"))
sys.path.insert(0, str(REPO / "hosts" / "claude-code"))
import action_hash  # noqa: E402
import triel_host  # noqa: E402
import triel_to_core  # noqa: E402
from triel_to_core import (HIDDEN_NAMES, HIDDEN_TABLE, HIDDEN_UNICODE, MARK_CLASSES,  # noqa: E402
                           UNSTABLE_MARKS, hidden_characters, hidden_fault, read_hidden_table)

# Unicode 15.0.0: the number of hidden code points, and the SHA-256 of their list (the decimal
# code points cp for which hidden_characters("a" + chr(cp) + "a") is not empty, joined by commas).
HIDDEN_COUNT = 965385
HIDDEN_LIST_SHA = "419d1a4fa43661f6c28b11d14c25536e243a138d6f734414a7bd0afe50fd2e43"
# Code points whose answer differs between the versions of Unicode of Python 3.10 to 3.13, with
# what Unicode 15.0.0 says: hidden, with its name in 15.0.0 or "" for none.
HIDDEN = {
    0x31EF: "", 0x2FFC: "", 0x2EBF0: "",               # unassigned in 15.0.0, assigned in 15.1.0
    0x0890: "ARABIC POUND MARK ABOVE",                 # a format character of 14.0.0
    0x1343F: "EGYPTIAN HIEROGLYPH END WALLED ENCLOSURE",  # a format character of 15.0.0
    0x180F: "MONGOLIAN FREE VARIATION SELECTOR FOUR",  # invisible, assigned in 14.0.0
    0x200B: "ZERO WIDTH SPACE",                        # hidden in every version
    0x13441: "EGYPTIAN HIEROGLYPH FULL BLANK",         # printable in 15.0.0, unassigned before it
    0x13442: "EGYPTIAN HIEROGLYPH HALF BLANK",
    0x16FE4: "KHITAN SMALL SCRIPT FILLER",             # printable from 13.0.0 on
    0x1D159: "MUSICAL SYMBOL NULL NOTEHEAD",           # printable in every version
    0xFFFC: "OBJECT REPLACEMENT CHARACTER",
}
# Letters and marks assigned in 15.0.0 (U+0CF3, U+10EFD) and 14.0.0 (U+061D): not hidden.
NOT_HIDDEN = (0x0CF3, 0x10EFD, 0x061D)
# The words of a name that may speak of a blank, and the characters with such a name that show
# something: a picture of a space, a sign that fills a gap, a mark drawn with a dotted circle.
# The fonts that have them draw them (Noto, Unifont and others).
BLANK = re.compile(r"\b(BLANK|EMPTY|FILLER|INVISIBLE|JOINER|NULL|PLACEHOLDER|REPLACEMENT|SPACE|VOID|ZERO WIDTH)\b")
SHOWN = (0x0020, 0x06EA, 0x06EB, 0x2205, 0x2400, 0x2420, 0x2422, 0x29B0, 0x29B1, 0x29B2, 0x29B3, 0x29B4, 0x2D7F,
         0x303F, 0xA837, 0xA8F9, 0xFFFD, 0x10AF6, 0x1107F, 0x1144E, 0x1145B, 0x11945, 0x11C44, 0x11C45, 0x11F48,
         0x1D157, 0x1DA7F, 0x1DA80, 0x1ECAC, 0x1F5C5, 0x1F5C6, 0x1F5C7, 0x1F5CB, 0x1F5CC, 0x1F5CD, 0x1FAB9)
# The number of code points whose class in the Unicode of the Python differs from that of
# 15.0.0, for the versions of Python 3.10 to 3.13: all 50 marks on 13.0.0, ten on 14.0.0.
DIFFER = {"13.0.0": 50, "14.0.0": 10, "15.0.0": 0, "15.1.0": 0}
# The check of NFC: with U+0898 ARABIC SMALL HIGH WORD AL-JUZ (class 230 in 15.0.0, 0 on
# Python 3.10) refused on every Python; without such a mark accepted.
REFUSED = {"U+0627 U+0898 U+0651": chr(0x0627) + chr(0x0898) + chr(0x0651),
           "U+0627 U+0898": chr(0x0627) + chr(0x0898)}
ACCEPTED = {"U+0627 U+064E U+0651": chr(0x0627) + chr(0x064E) + chr(0x0651), "abc": "abc"}
MARK = ("has the combining mark U+0898 at character 2 of the string, whose class is not the same in the "
        "Unicode of every version of Python: whether the string is in NFC would depend on the Python")
MARK_DIGEST = ("a string with the combining mark U+0898, whose class is not the same in the Unicode of every "
               "version of Python: whether it is in NFC would depend on the Python")
OPTIONS = {"over": "input", "encoding": "hex", "nfc": "require"}
# The digest of {"x": "abc"} under OPTIONS on the base of the stage, main before it.
DIGEST_ABC = "270012bdffcdc54c226ac7d3bcc965b48e8c688c39b78313e40c82d96cda2dd4"


def u(cp):
    return f"U+{cp:04X}"


def test_the_table_is_of_unicode_15_0_0():
    assert HIDDEN_UNICODE == "15.0.0"
    assert HIDDEN_TABLE == REPO / "parser" / "hidden_characters.txt"
    assert "unicode 15.0.0" in HIDDEN_TABLE.read_text(encoding="utf-8").splitlines()


def test_the_number_and_the_list_of_the_hidden_code_points():
    hidden = [cp for cp in range(0x110000) if hidden_characters("a" + chr(cp) + "a")]
    assert len(hidden) == HIDDEN_COUNT
    assert hashlib.sha256(",".join(map(str, hidden)).encode()).hexdigest() == HIDDEN_LIST_SHA


@pytest.mark.parametrize("cp", HIDDEN, ids=u)
def test_hidden_with_the_name_of_unicode_15_0_0(cp):
    assert hidden_characters("a" + chr(cp)) == [(1, 2, cp)]
    assert HIDDEN_NAMES.get(cp, "") == HIDDEN[cp]
    name = f" ({HIDDEN[cp]})" if HIDDEN[cp] else ""
    assert hidden_fault("ab" + chr(cp) + "c") == f"has the hidden character {u(cp)}{name} at character 3 of the string"


@pytest.mark.parametrize("cp", NOT_HIDDEN, ids=u)
def test_not_hidden(cp):
    assert hidden_characters("a" + chr(cp) + "a") == []
    assert hidden_fault("ab" + chr(cp) + "c") is None


@pytest.mark.skipif(unicodedata.unidata_version != "15.0.0", reason="the names are those of Unicode 15.0.0")
def test_a_character_whose_name_speaks_of_a_blank_is_hidden_or_shown():
    """A table for a later Unicode has to say of every new one which it is."""
    named = [cp for cp in range(0x110000) if BLANK.search(unicodedata.name(chr(cp), ""))]
    assert tuple(cp for cp in named if not hidden_characters("a" + chr(cp) + "a")) == SHOWN


def test_the_marks_of_unstable_class():
    assert len(UNSTABLE_MARKS) == 50
    assert len(MARK_CLASSES) == 922
    assert all(MARK_CLASSES[cp] != 0 for cp in UNSTABLE_MARKS)
    differ = {cp for cp in range(0x110000) if unicodedata.combining(chr(cp)) != MARK_CLASSES.get(cp, 0)}
    assert differ <= UNSTABLE_MARKS, sorted(map(u, differ - UNSTABLE_MARKS))
    if unicodedata.unidata_version in DIFFER:
        assert len(differ) == DIFFER[unicodedata.unidata_version]
    if unicodedata.unidata_version == "13.0.0":
        assert differ == UNSTABLE_MARKS


@pytest.mark.parametrize("key", REFUSED)
def test_a_string_with_a_mark_of_unstable_class_is_refused(key):
    s = REFUSED[key]
    with pytest.raises(triel_host.HostError) as e:
        triel_host._argument("String", s, "argument 1 of agent wire")
    assert str(e.value) == f"argument 1 of agent wire {MARK}"
    assert triel_host.unstable_mark(s) == MARK
    assert triel_host._misfit(["act", "agent", ["str", s]], ["String"]) == f"its argument 1 {MARK}"
    assert triel_host._recorded(["String"], [{"str": s}]) is False
    opts = action_hash.options(dict(OPTIONS))
    for value in ({"x": s}, {s: "x"}, ["a", [s]]):
        with pytest.raises(action_hash.NoHash) as e:
            action_hash.action_hash("t", value, opts)
        assert str(e.value) == MARK_DIGEST


@pytest.mark.parametrize("key", ACCEPTED)
def test_a_string_without_such_a_mark_is_accepted(key):
    s = ACCEPTED[key]
    assert triel_host._argument("String", s, "argument 1 of agent wire") == {"str": s}
    assert triel_host.unstable_mark(s) is None
    assert triel_host._misfit(["act", "agent", ["str", s]], ["String"]) is None
    assert triel_host._recorded(["String"], [{"str": s}]) is True
    assert action_hash.of_the_form(action_hash.action_hash("t", {"x": s}, action_hash.options(dict(OPTIONS))),
                                   {"encoding": "hex"})


def test_a_string_with_a_hidden_character_is_refused_for_it_first():
    s = chr(0x0627) + chr(0x0898) + chr(0x200B)
    with pytest.raises(triel_host.HostError) as e:
        triel_host._argument("String", s, "argument 1 of agent wire")
    assert str(e.value) == ("argument 1 of agent wire has the hidden character U+200B (ZERO WIDTH SPACE) at "
                            "character 3 of the string")


def test_the_marks_of_action_hash_are_those_of_the_table():
    assert action_hash.MARK_CLASSES == MARK_CLASSES
    assert action_hash.UNSTABLE_MARKS == UNSTABLE_MARKS
    assert isinstance(action_hash.UNSTABLE_MARKS, frozenset)


def test_action_hash_alone_beside_a_host_module(tmp_path):
    """action_hash.py copied alone into an empty folder, as hosts/claude-code/README.md
    installs it beside a host module, where there is no repository and no table."""
    alone = tmp_path / "alone"
    alone.mkdir()
    shutil.copy(REPO / "hosts" / "claude-code" / "action_hash.py", alone / "action_hash.py")
    program = ("import json, sys\n"
               "import action_hash as ah\n"
               f"o = ah.options({OPTIONS!r})\n"
               "out = []\n"
               "for s in ('abc', chr(0x0627) + chr(0x0898)):\n"
               "    try:\n"
               "        out.append(ah.action_hash('t', {'x': s}, o))\n"
               "    except ah.NoHash as e:\n"
               "        out.append('NoHash: ' + str(e))\n"
               "print(json.dumps(out))\n")
    r = subprocess.run([sys.executable, "-B", "-c", program], cwd=alone, capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    assert json.loads(r.stdout) == [DIGEST_ABC, "NoHash: " + MARK_DIGEST]
    assert sorted(p.name for p in alone.iterdir()) == ["action_hash.py"]


def table_lines():
    return HIDDEN_TABLE.read_text(encoding="utf-8").splitlines()


@pytest.mark.parametrize("change", ["another version", "no version", "two versions", "another kind",
                                    "a range out of order", "no unstable", "unstable without class"])
def test_a_table_that_is_not_one_of_unicode_15_0_0_is_refused(tmp_path, change):
    lines = table_lines()
    if change == "another version":
        lines = [line.replace("unicode 15.0.0", "unicode 15.1.0") for line in lines]
    elif change == "no version":
        lines = [line for line in lines if not line.startswith("unicode ")]
    elif change == "two versions":
        lines.append("unicode 15.0.0")
    elif change == "another kind":
        lines.append("block 0000 007F Basic Latin")
    elif change == "a range out of order":
        lines.insert(lines.index("range 0000 0008") + 1, "range 0000 0001")
    elif change == "no unstable":
        lines = [line for line in lines if not line.startswith("unstable ")]
    else:
        lines = [line for line in lines if line != "class 0898 230"]
    table = tmp_path / "hidden_characters.txt"
    table.write_text("\n".join(lines) + "\n", encoding="utf-8")
    with pytest.raises(ValueError):
        read_hidden_table(table)


def test_the_translator_refuses_to_start_without_a_table_of_15_0_0(tmp_path):
    (tmp_path / "parser").mkdir()
    shutil.copy(REPO / "parser" / "triel_to_core.py", tmp_path / "parser" / "triel_to_core.py")
    text = HIDDEN_TABLE.read_text(encoding="utf-8").replace("unicode 15.0.0", "unicode 15.1.0")
    (tmp_path / "parser" / "hidden_characters.txt").write_text(text, encoding="utf-8")
    r = subprocess.run([sys.executable, "-B", "-c", "import triel_to_core"], cwd=tmp_path / "parser",
                       capture_output=True, text=True)
    assert r.returncode == 1 and "ValueError" in r.stderr and "15.0.0" in r.stderr


def test_comments_and_empty_lines_are_skipped(tmp_path):
    table = tmp_path / "hidden_characters.txt"
    table.write_text("\n".join(table_lines()) + "\n\n# a comment\n", encoding="utf-8")
    assert read_hidden_table(table) == (triel_to_core.HIDDEN_RANGES, HIDDEN_NAMES, MARK_CLASSES, UNSTABLE_MARKS)


@pytest.mark.skipif(unicodedata.unidata_version != "15.0.0", reason="the script runs on Unicode 15.0.0 only")
def test_the_table_is_what_the_script_makes():
    r = subprocess.run([sys.executable, str(REPO / "tools" / "make_hidden_table.py"), "--check"], cwd=REPO,
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr
    assert r.stdout == "hidden_characters.txt: as made\n"
