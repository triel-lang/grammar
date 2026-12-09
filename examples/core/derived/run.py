#!/usr/bin/env python3
"""
Run the evaluator on the cases of derived factors (examples/core/derived).

Usage, from the root of the repository:
    python3 examples/core/derived/run.py [--evaluator PATH]

A case is NAME.in, the input of the evaluator as one S-expression with a list
(derived ...) (evaluator/Main.hs), and NAME.expected, the report it must print.
The input is given to the evaluator on standard input, with --last if NAME ends
in _last. A case passes if the evaluator exits with 0 and prints exactly
NAME.expected ("\\r\\n" and "\\n" are the same line end). A case with a file
NAME.err is an input the evaluator must reject: it passes if the evaluator exits
with 1, prints nothing on standard output, and its standard error starts with
the first line of NAME.err.

The cases written in the language: NAME.triel, a specification with the block
DERIVED, and NAME.scn, its scenario with the trace of NAME.in. Such a case passes
if parser/triel_eval.py NAME.scn prints a SPEC line and then exactly the lines of
NAME.expected, apart from METADATA lines and the INVARIANT line of an invariant
that NAME.expected does not name (the placeholder that the grammar requires), and
if the list (derived ...), the terms and the trace of parser/triel_eval.py
NAME.scn --input are those of NAME.in, token by token (no list is the empty
list). The factors are not compared: an input may declare the derived name as a
hidden factor, or no factor, where the specification declares a placeholder. NAME_last is
checked with parser/triel.py check SPEC NAME.scn --last. A specification of
REJECTED (below) must be rejected by the translator with that reason.

The evaluator is PATH, else the environment variable TRIEL_EVALUATOR, else
evaluator/triel-eval (triel-eval.exe on Windows), as for parser/triel_eval.py; a
relative PATH with a directory part (./triel-eval) is read from the current
directory, and a bare name is looked up on the PATH of the shell. Every NAME.in needs its
NAME.expected, and every NAME.expected and NAME.err its NAME.in, and the cases
are exactly those of the table of README.md (rows that begin with | `NAME` |). Prints PASS or FAIL for every case, the first line that differs for a
FAIL, and "N/M passed" at the end. Exit code: 0 if every case passes, 1 if any
fails or a file is missing, 2 on a usage error. Only the Python 3 standard
library is needed.
"""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
TIMEOUT = 60
# The specifications that the translator must reject, with the reason.
REJECTED = {
    "error_calendar_period": "calendar period of 0",
    "error_repeated_name": "duplicate derived name",
    "limit_stale_amount": "MAX_AGE on the summand of a sum",
}


def default_evaluator():
    env = os.environ.get("TRIEL_EVALUATOR")
    if env:
        return env
    name = "triel-eval.exe" if os.name == "nt" else "triel-eval"
    return str(ROOT / "evaluator" / name)


def lines_of(data):
    text = data.decode("utf-8", errors="replace").replace("\r\n", "\n")
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    return lines


def first_difference(got, want):
    for i in range(max(len(got), len(want))):
        g = got[i] if i < len(got) else "<no line>"
        w = want[i] if i < len(want) else "<no line>"
        if g != w:
            return "line %d: got %r, expected %r" % (i + 1, g, w)
    return None


def run_case(evaluator, name):
    argv = [evaluator] + (["--last"] if name.endswith("_last") else [])
    data = (HERE / (name + ".in")).read_bytes()
    try:
        res = subprocess.run(argv, input=data, capture_output=True, timeout=TIMEOUT, cwd=ROOT)
    except (OSError, subprocess.TimeoutExpired) as e:
        return "the evaluator did not run: %s" % e
    err = HERE / (name + ".err")
    if err.is_file():
        prefix = lines_of(err.read_bytes())[0] if lines_of(err.read_bytes()) else ""
        stderr = lines_of(res.stderr)
        if res.returncode != 1:
            return "exit code %d, expected 1" % res.returncode
        if res.stdout:
            return "a rejected input printed %r" % lines_of(res.stdout)[:1]
        if not prefix or not stderr or not stderr[0].startswith(prefix):
            return "standard error %r does not start with %r" % (stderr[:1], prefix)
        return None
    if res.returncode != 0:
        return "exit code %d, expected 0; standard error %r" % (res.returncode, lines_of(res.stderr)[:1])
    return first_difference(lines_of(res.stdout), lines_of((HERE / (name + ".expected")).read_bytes()))


def tokens(text):
    text = re.sub(r";[^\n]*", "", text)
    return re.findall(r'\(|\)|"(?:[^"\\]|\\.)*"|[^\s()"]+', text)


def part(text, head):
    """The tokens of the first list (head ...) of an S-expression text."""
    t = tokens(text)
    for i in range(len(t) - 1):
        if t[i] == "(" and t[i + 1] == head:
            depth, j = 0, i
            while j < len(t):
                depth += t[j] == "("
                depth -= t[j] == ")"
                j += 1
                if depth == 0:
                    return t[i:j]
    return None


def run_spec(evaluator, name):
    """The case NAME written in the language (NAME.triel, NAME.scn)."""
    scn = HERE / (name + ".scn")
    if not scn.is_file():
        return "%s.triel has no %s.scn" % (name, name)
    rel = str(scn.relative_to(ROOT))
    py = [sys.executable, "-B"]
    try:
        if name.endswith("_last"):
            m = re.search(r'\(spec "([^"]*)"\)', scn.read_text(encoding="utf-8"))
            spec = m.group(1) if m else ""
            res = subprocess.run(py + ["parser/triel.py", "check", spec, rel, "--last", "--evaluator", evaluator],
                                 capture_output=True, timeout=TIMEOUT, cwd=ROOT)
        else:
            res = subprocess.run(py + ["parser/triel_eval.py", rel, "--evaluator", evaluator],
                                 capture_output=True, timeout=TIMEOUT, cwd=ROOT)
    except (OSError, subprocess.TimeoutExpired) as e:
        return "the translator or the evaluator did not run: %s" % e
    got = lines_of(res.stdout)
    if name in REJECTED:
        want = "REJECTED: " + REJECTED[name]
        if res.returncode != 2 or want not in got:
            return "exit code %d, expected 2 with %r" % (res.returncode, want)
        return None
    want = lines_of((HERE / (name + ".expected")).read_bytes())
    named = {l.split()[1] for l in want if l.startswith("INVARIANT ")}
    kept = [l for l in got[1:] if not l.startswith("METADATA ")
            and not (l.startswith("INVARIANT ") and l.split()[1] not in named)]
    if res.returncode not in (0, 3, 5) or not got or not got[0].startswith("SPEC "):
        return "exit code %d, first line %r" % (res.returncode, got[:1])
    diff = first_difference(kept, want)
    if diff:
        return diff
    res = subprocess.run(py + ["parser/triel_eval.py", rel, "--input"], capture_output=True, timeout=TIMEOUT, cwd=ROOT)
    inp = res.stdout.decode("utf-8", errors="replace")
    src = (HERE / (name + ".in")).read_text(encoding="utf-8")
    empty = ["(", "derived", ")"]
    if res.returncode != 0 or (part(inp, "derived") or empty) != (part(src, "derived") or empty):
        return "the list (derived ...) is not that of %s.in" % name
    if part(inp, "trace") != part(src, "trace"):
        return "the trace is not that of %s.in" % name
    if part(inp, "terms") != part(src, "terms"):
        return "the terms are not those of %s.in" % name
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--evaluator", default=None)
    args = ap.parse_args()
    evaluator = args.evaluator or default_evaluator()
    if os.sep in evaluator or (os.altsep and os.altsep in evaluator):
        evaluator = str(Path(evaluator).resolve())

    ins = {p.stem for p in HERE.glob("*.in")}
    problems = []
    for p in sorted(HERE.glob("*.expected")) + sorted(HERE.glob("*.err")):
        if p.stem not in ins:
            problems.append("%s has no %s.in" % (p.name, p.stem))
    for n in sorted(ins):
        if not (HERE / (n + ".expected")).is_file():
            problems.append("%s.in has no %s.expected" % (n, n))
    readme = HERE / "README.md"
    listed = set(re.findall(r"^\| `([A-Za-z0-9_]+)` \|", readme.read_text(encoding="utf-8"), re.M)) if readme.is_file() else set()
    for n in sorted(listed - ins):
        problems.append("%s is in the table of README.md but has no %s.in" % (n, n))
    for n in sorted(ins - listed):
        problems.append("%s.in is not in the table of README.md" % n)
    for m in problems:
        print("MISSING", m)
    if not ins:
        print("no case found")
        return 1

    passed = 0
    for n in sorted(ins):
        if not (HERE / (n + ".expected")).is_file():
            continue
        diff = run_case(evaluator, n)
        if diff is None:
            passed += 1
            print("PASS", n)
        else:
            print("FAIL", n)
            print("  " + diff)
    specs = sorted(p.stem for p in HERE.glob("*.triel"))
    for n in specs:
        if n not in ins:
            problems.append("%s.triel has no %s.in" % (n, n))
            print("MISSING %s.triel has no %s.in" % (n, n))
            continue
        diff = run_spec(evaluator, n)
        if diff is None:
            passed += 1
            print("PASS", n + ".triel")
        else:
            print("FAIL", n + ".triel")
            print("  " + diff)
    total = len(ins) + len(specs)
    print("%d/%d passed" % (passed, total))
    return 0 if passed == total and not problems else 1


if __name__ == "__main__":
    sys.exit(main())
