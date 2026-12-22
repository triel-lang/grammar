#!/usr/bin/env python3
"""Makes parser/hidden_characters.txt, the table of the hidden characters of the
translator (formal/core/CORE.md, section 10.6, further rejections) for Unicode 15.0.0.

Usage, from the root of the repository:
  python3 tools/make_hidden_table.py            write the table
  python3 tools/make_hidden_table.py --check    exit 1 if the file differs from what it would write

It runs only on a Python whose unicodedata.unidata_version is 15.0.0 (Python 3.12),
and exits 2 on any other. A code point is hidden when str.isprintable rejects it,
except TAB and LF, or when it is in INVISIBLE_CHARACTERS of parser/triel_to_core.py.
The table holds the ranges of hidden code points and the name of every hidden code
point that has one in Unicode 15.0.0. The translator reads only the table, never
unicodedata, so its verdict and its words are the same on every Python.

It also holds, for the check of NFC of the library of a host and of the digest of an
approval, the canonical combining class of every code point whose class in Unicode
15.0.0 is not 0, and the code points of UNSTABLE: those of them that Python 3.10
(Unicode 13.0.0) or 3.11 (14.0.0) does not know, and so gives class 0. Whether a
string with one of them is in NFC depends on the Python, so both refuse it on every
Python. The list cannot be made on one Python: here the script only checks that each
has a class other than 0 in 15.0.0; tools/test_hidden_table.py, which CI runs on
Python 3.10 to 3.13, checks that the code points whose class on that Python differs
from the class of the table are among them, and on Python 3.10 are all of them.
"""
import sys
import unicodedata
from pathlib import Path

VERSION = "15.0.0"
ROOT = Path(__file__).resolve().parent.parent
TABLE = ROOT / "parser" / "hidden_characters.txt"
# The combining marks of Unicode 14.0.0 and 15.0.0 (class not 0), first and last code point.
UNSTABLE = ((0x0898, 0x089F), (0x08CA, 0x08D2), (0x0C3C, 0x0C3C), (0x1715, 0x1715), (0x1AC1, 0x1ACE),
            (0x1DFA, 0x1DFA), (0x10EFD, 0x10EFF), (0x10F82, 0x10F85), (0x11070, 0x11070), (0x11F41, 0x11F42),
            (0x1E08F, 0x1E08F), (0x1E2AE, 0x1E2AE), (0x1E4EC, 0x1E4EF))


def table_text() -> str:
    # INVISIBLE_CHARACTERS read from the source: the translator itself needs the table.
    import ast
    tree = ast.parse((ROOT / "parser" / "triel_to_core.py").read_text(encoding="utf-8"))
    INVISIBLE_CHARACTERS = next(ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign)
                                and [t.id for t in n.targets if isinstance(t, ast.Name)] == ["INVISIBLE_CHARACTERS"])
    invisible = {cp for a, b in INVISIBLE_CHARACTERS for cp in range(a, b + 1)}
    hidden = [cp for cp in range(0x110000)
              if cp not in (0x09, 0x0A) and (not chr(cp).isprintable() or cp in invisible)]
    ranges = []
    for cp in hidden:
        if ranges and ranges[-1][1] == cp - 1:
            ranges[-1][1] = cp
        else:
            ranges.append([cp, cp])
    lines = [f"# The hidden characters of the translator, formal/core/CORE.md, section 10.6.",
             f"# Made by tools/make_hidden_table.py on a Python with Unicode {VERSION}; do not edit.",
             f"unicode {VERSION}"]
    lines += [f"range {a:04X} {b:04X}" for a, b in ranges]
    lines += [f"name {cp:04X} {unicodedata.name(chr(cp))}" for cp in hidden if unicodedata.name(chr(cp), "")]
    lines += [f"class {cp:04X} {unicodedata.combining(chr(cp))}" for cp in range(0x110000)
              if unicodedata.combining(chr(cp))]
    unstable = [cp for a, b in UNSTABLE for cp in range(a, b + 1)]
    zero = [f"U+{cp:04X}" for cp in unstable if not unicodedata.combining(chr(cp))]
    if zero:
        raise SystemExit(f"make_hidden_table: class 0 in Unicode {VERSION}: {', '.join(zero)}")
    lines += [f"unstable {cp:04X}" for cp in unstable]
    return "\n".join(lines) + "\n"


def main() -> int:
    if unicodedata.unidata_version != VERSION:
        print(f"make_hidden_table: Python {sys.version.split()[0]} has Unicode "
              f"{unicodedata.unidata_version}, not {VERSION}", file=sys.stderr)
        return 2
    text = table_text()
    if "--check" in sys.argv[1:]:
        same = TABLE.read_bytes() == text.encode("utf-8")
        print("hidden_characters.txt: " + ("as made" if same else "differs from what make_hidden_table.py makes"))
        return 0 if same else 1
    TABLE.write_text(text, encoding="utf-8")
    print(f"{TABLE.relative_to(ROOT)}: written")
    return 0


if __name__ == "__main__":
    sys.exit(main())
