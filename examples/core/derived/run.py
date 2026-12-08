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
    print("%d/%d passed" % (passed, len(ins)))
    return 0 if passed == len(ins) and not problems else 1


if __name__ == "__main__":
    sys.exit(main())
