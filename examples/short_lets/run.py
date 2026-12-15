#!/usr/bin/env python3
"""
Run the scenarios of the worked example of this folder (README.md): the short lets
of a flat in London and of a flat in Paris, one trace per flat.

Usage, from the root of the repository, once the evaluator is built:
    python3 examples/short_lets/run.py [--evaluator PATH] [--workdir DIR] [--first | --probe]

Each of london.py and paris.py holds its scenarios with the outcome written for every
night, writes their traces into DIR/london or DIR/paris (DIR
a new temporary folder by default), runs parser/triel_eval.py on each, and prints
PASS or FAIL for every scenario and, last, "K/N as expected"; then FAIL for every
prohibition of its specification that holds no night alone in the reports, and when a
report does not have exactly the prohibitions of the specification (checks.py). The two
run at the same time; their output is printed in order.

The evaluator is PATH, else the environment variable TRIEL_EVALUATOR, else
evaluator/triel-eval, as for parser/triel_eval.py; a PATH with a directory part is
read from the current directory, and a bare name is looked up on the PATH of the
shell. Only the Python 3 standard library is needed.

A script is as expected only if it exits with 0, prints no line that starts with
FAIL, and its last line is "N/N as expected" with N the number of its scenarios
below. Then the last line of run.py is "all 24 scenarios as expected" and its exit
code 0; otherwise the last line is "NOT as expected: " and the scripts that are not,
in the order london.py, paris.py, and the exit code 1.

--first runs only the first scenario of each script (l_happy, p_happy), without the
check that every prohibition holds a night alone: with an evaluator that prints
nothing, both scripts must fail. --probe runs only the probe scenario of each script
(probe_written_block), whose written outcome is BLOCK for a night that the evaluator
allows: with the evaluator, both scripts must fail. In both, N is 1.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
COUNTS = {"london.py": 13, "paris.py": 11}


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--evaluator")
    ap.add_argument("--workdir")
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--first", action="store_true")
    group.add_argument("--probe", action="store_true")
    args = ap.parse_args()
    work = Path(args.workdir) if args.workdir else Path(tempfile.mkdtemp(prefix="short_lets_"))
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, SHORT_LETS_WORKDIR=str(work.resolve()))
    env.pop("SHORT_LETS_MODE", None)
    if args.first:
        env["SHORT_LETS_MODE"] = "first"
    if args.probe:
        env["SHORT_LETS_MODE"] = "probe"
    if args.evaluator:
        ev = args.evaluator
        env["TRIEL_EVALUATOR"] = str(Path(ev).resolve()) if os.sep in ev or "/" in ev else ev
    procs = {part: subprocess.Popen([sys.executable, str(HERE / part)], cwd=ROOT, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
             for part in COUNTS}
    failed = []
    for part, p in procs.items():
        out, _ = p.communicate()
        print(f"== {part}")
        print(out, end="" if out.endswith("\n") or not out else "\n", flush=True)
        lines = out.splitlines()
        n = 1 if (args.first or args.probe) else COUNTS[part]
        last = lines[-1] if lines else ""
        ok = (p.returncode == 0 and not any(ln.startswith("FAIL") for ln in lines)
              and re.fullmatch(rf"{n}/{n} as expected", last) is not None)
        if not ok:
            failed.append(part)
    total = len(COUNTS) if (args.first or args.probe) else sum(COUNTS.values())
    print(f"all {total} scenarios as expected" if not failed else "NOT as expected: " + ", ".join(failed))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
