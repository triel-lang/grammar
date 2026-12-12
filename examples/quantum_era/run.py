#!/usr/bin/env python3
"""
Run the scenarios of the worked examples of this folder (README.md): the two
mandates of a post-quantum migration and the mandate of algorithmic trading, each
on its own, and the trades of the trading mandate on one trace with the migration
of Ethereum.

Usage, from the root of the repository, once the evaluator is built:
    python3 examples/quantum_era/run.py [--evaluator PATH] [--workdir DIR] [--first | --probe]

Each of migration_ethereum.py, migration_bitcoin.py, trading.py and joint.py holds
its scenarios with the outcome of every action written before the first run, writes
their traces into a folder of DIR (a new temporary folder by default), runs
parser/triel_eval.py on each, and prints PASS or FAIL for every scenario and, last,
"K/N as expected". The first three also fail unless every prohibition of their
specification holds some action alone in the reports (checks.py). The four run at
the same time; their output is printed in order.

The evaluator is PATH, else the environment variable TRIEL_EVALUATOR, else
evaluator/triel-eval, as for parser/triel_eval.py; a PATH with a directory part is
read from the current directory, and a bare name is looked up on the PATH of the
shell. Only the Python 3 standard library is needed.

A script is as expected only if it exits with 0, prints no line that starts with
FAIL, and its last line is "N/N as expected" with N the number of its scenarios
below. Then the last line of run.py is "all 78 scenarios as expected" and its exit
code 0; otherwise the last line is "NOT as expected: " and the scripts that are not,
and the exit code 1.

--first runs only the first scenario of each script, without the check that every
prohibition holds an action alone: with an evaluator that prints nothing, every
script must fail. --probe runs only the probe scenario of each script, whose written
outcome is BLOCK for an action that the evaluator allows: with the evaluator, every
script must fail. In both, N is 1.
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
COUNTS = {"migration_ethereum.py": 30, "migration_bitcoin.py": 18, "trading.py": 24, "joint.py": 6}


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--evaluator")
    ap.add_argument("--workdir")
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--first", action="store_true")
    group.add_argument("--probe", action="store_true")
    args = ap.parse_args()
    work = Path(args.workdir) if args.workdir else Path(tempfile.mkdtemp(prefix="quantum_era_"))
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, QUANTUM_ERA_WORKDIR=str(work.resolve()))
    env.pop("QUANTUM_ERA_MODE", None)
    if args.first:
        env["QUANTUM_ERA_MODE"] = "first"
    if args.probe:
        env["QUANTUM_ERA_MODE"] = "probe"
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
    total = 4 if (args.first or args.probe) else sum(COUNTS.values())
    print(f"all {total} scenarios as expected" if not failed else "NOT as expected: " + ", ".join(failed))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
