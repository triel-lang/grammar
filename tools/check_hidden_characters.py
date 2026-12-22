#!/usr/bin/env python3
"""No file of the repository holds a hidden character, in its name or in its text.

Usage, from the root of the repository (CI: parse-examples.yml):
  python3 tools/check_hidden_characters.py [ROOT]

ROOT, by default the current directory, is a directory of a git working tree;
the files checked are those that git ls-files -s -z lists from the top of that
tree, its output decoded as UTF-8 with errors="surrogateescape". A character is
hidden by the rule of the translator, hidden_characters of
parser/triel_to_core.py (formal/core/CORE.md, section 10.6, further
rejections), which reads the table of Unicode 15.0.0 parser/hidden_characters.txt:
nothing else decides it, and the Unicode of this Python does not. Checked:

  - the name of every file, symbolic links included: its path as git lists it.
    In a name TAB, LF and CR are hidden too, and a byte that is not UTF-8
    becomes a surrogate, U+DC80 to U+DCFF, which is hidden;
  - the text of every file that is not a symbolic link (mode 120000), read from
    the working tree and decoded as UTF-8, with its line ends as they are and
    no byte order mark dropped. A file that does not decode as UTF-8 is a
    finding: the repository holds no binary file, and one bad byte must not
    take a whole file out of the check. The file is read whatever its suffix;
  - the target of every symbolic link, as a name (os.readlink). The file it
    points to is not read.

One line per finding:
  PATH:LINE:COLUMN: hidden character U+XXXX                  (in the text)
  PATH: hidden character U+XXXX in the file name             (once per code point)
  PATH: hidden character U+XXXX in the target of the link    (once per code point)
  PATH: not UTF-8
  PATH: cannot be read: REASON                               (listed by git, not readable)
where PATH shows each hidden character of the name, TAB, LF and CR included,
as <U+XXXX>, so that the line itself hides nothing; LINE and COLUMN count from
1, the column in characters. The last line gives the number of files checked
and the version of Unicode of the table (HIDDEN_UNICODE of the translator,
15.0.0), the same on every version of Python.

Exit code: 0 if there is no finding; 1 if there is one; 2 if git cannot list
the files.
"""
import os
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "parser"))
from triel_to_core import HIDDEN_UNICODE, hidden_characters  # noqa: E402

LINK = "120000"
SUBMODULE = "160000"


def name_hidden(name: str) -> list[int]:
    """The hidden characters of a name, each code point once, in the order of
    the name: those of hidden_characters, and TAB, LF and CR."""
    out = []
    for c in name:
        if (c in "\t\n\r" or hidden_characters(c)) and ord(c) not in out:
            out.append(ord(c))
    return out


def shown(name: str) -> str:
    """The name with each hidden character, TAB, LF and CR included, as <U+XXXX>."""
    return "".join(f"<U+{ord(c):04X}>" if c in "\t\n\r" or hidden_characters(c) else c for c in name)


def listed(root: Path):
    """(mode, path) of every entry of git ls-files -s -z at the top of the
    working tree of root, each path once, in the order of git."""
    top = subprocess.run(["git", "rev-parse", "--show-toplevel"], cwd=root, capture_output=True)
    if top.returncode != 0:
        raise RuntimeError(top.stderr.decode("utf-8", "replace").strip() or "not a git working tree")
    top_dir = Path(os.fsdecode(top.stdout.rstrip(b"\n")))
    r = subprocess.run(["git", "ls-files", "-s", "-z"], cwd=top_dir, capture_output=True)
    if r.returncode != 0:
        raise RuntimeError(r.stderr.decode("utf-8", "replace").strip())
    out, seen = [], set()
    for entry in r.stdout.decode("utf-8", errors="surrogateescape").split("\0"):
        if not entry:
            continue
        info, path = entry.split("\t", 1)
        if path not in seen:
            seen.add(path)
            out.append((info.split(" ", 1)[0], path))
    return top_dir, out


def findings(top: Path, mode: str, path: str) -> list[str]:
    """The lines of the findings of one entry of git ls-files."""
    p = shown(path)
    out = [f"{p}: hidden character U+{cp:04X} in the file name" for cp in name_hidden(path)]
    f = top / path
    if mode == SUBMODULE:
        return out
    try:
        if mode == LINK:
            target = os.readlink(f)
            return out + [f"{p}: hidden character U+{cp:04X} in the target of the link"
                          for cp in name_hidden(target)]
        data = f.read_bytes()
    except OSError as e:
        return out + [f"{p}: cannot be read: {e.strerror or e}"]
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return out + [f"{p}: not UTF-8"]
    return out + [f"{p}:{line}:{col}: hidden character U+{cp:04X}" for line, col, cp in hidden_characters(text)]


def main(argv) -> int:
    sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
    if len(argv) > 2 or (len(argv) == 2 and argv[1].startswith("-")):
        print(__doc__, file=sys.stderr)
        return 2
    try:
        top, entries = listed(Path(argv[1]) if len(argv) == 2 else Path("."))
    except (OSError, RuntimeError) as e:
        print(f"check_hidden_characters: cannot list the files with git: {e}", file=sys.stderr)
        return 2
    lines = [line for mode, path in entries for line in findings(top, mode, path)]
    for line in lines:
        print(line)
    print(f"{len(entries)} files checked, Unicode {HIDDEN_UNICODE}: "
          + (f"{len(lines)} findings" if lines else "no hidden character"))
    return 1 if lines else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
