#!/usr/bin/env python3
"""
The checks of an installed wheel (the jobs wheel-linux and wheel-linux-py310 of
.github/workflows/release.yml), also runnable on a machine with a local wheel.

Usage, from the root of the clone (the scenarios name their specifications
relative to it, and the installed triel reads such a path against the current
directory):
    python3 packaging/test_package.py tamper --venv V
    python3 packaging/test_package.py block-allow --venv V
    python3 packaging/test_package.py block --venv V

V is a virtual environment in which the wheel is installed; the programs run
are V/bin/triel and V/bin/python, with TRIEL_EVALUATOR removed from their
environment, so that triel check runs the shipped binary.

tamper       Changes one byte of the installed parser/triel.lark, removes the
             installed parser/triel_host.py, adds a file parser/extra.py under
             triel_lang/, one after the other, restoring after each, and runs
             triel provenance --verify after each change. Prints the lines
             tamper_changed=C, tamper_removed=C, tamper_added=C with the exit
             codes (1 when --verify finds the change).
block-allow  triel check --last on mandate_price_over_limit.scn (BLOCK, exit 3)
             and on mandate_price_approved.scn (ALLOW, exit 0), and with --json
             on the first: the decision of the last object, which is LAST.
             Prints block=C, allow=C and json_last_block=WORD (BLOCK, ALLOW or
             NO DECISION; none when there is no such object).
block        triel check --last on mandate_price_over_limit.scn with LC_ALL=POSIX
             and no other locale variable. Prints block_posix_locale=C.

The printed lines are in the form of $GITHUB_OUTPUT. Exit code: 0 when every
value is the expected one (1, 1, 1; 3, 0, BLOCK; 3), else 1; 2 on a usage
error.
"""
import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

SPEC = "examples/core/merchant_mandate.triel"
OVER = "examples/core/scenarios/mandate_price_over_limit.scn"
APPROVED = "examples/core/scenarios/mandate_price_approved.scn"


def env(**more):
    e = {k: v for k, v in os.environ.items() if k != "TRIEL_EVALUATOR"}
    e.update(more)
    return e


def triel(venv, *args, environ=None):
    r = subprocess.run([str(Path(venv) / "bin" / "triel"), *args], capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=environ or env())
    sys.stderr.write(r.stderr)
    return r


def package_dir(venv) -> Path:
    r = subprocess.run([str(Path(venv) / "bin" / "python"), "-I", "-c",
                        "import importlib.util as u; print(u.find_spec('triel_lang').submodule_search_locations[0])"],
                       capture_output=True, text=True, check=True, env=env())
    return Path(r.stdout.strip())


def verify(venv) -> int:
    r = triel(venv, "provenance", "--verify")
    return r.returncode


def tamper(venv) -> dict:
    pkg = package_dir(venv)
    out = {}
    # a changed byte: one letter of the grammar changes case
    lark = pkg / "parser" / "triel.lark"
    old = lark.read_bytes()
    i = next(k for k, c in enumerate(old) if chr(c).isalpha())
    lark.write_bytes(old[:i] + bytes([old[i] ^ 0x20]) + old[i + 1:])
    try:
        out["tamper_changed"] = verify(venv)
    finally:
        lark.write_bytes(old)
    # a removed file
    host = pkg / "parser" / "triel_host.py"
    aside = pkg.parent / "triel_host.py.aside"
    host.rename(aside)
    try:
        out["tamper_removed"] = verify(venv)
    finally:
        aside.rename(host)
    # an added file
    extra = pkg / "parser" / "extra.py"
    extra.write_text("x = 1\n", encoding="utf-8")
    try:
        out["tamper_added"] = verify(venv)
    finally:
        extra.unlink()
    if verify(venv) != 0:
        print("test_package.py: triel provenance --verify fails after the files were restored", file=sys.stderr)
        out["restored"] = 1
    return out


def last_decision(text):
    try:
        objs = json.loads(text)
    except ValueError:
        return "none"
    if not isinstance(objs, list) or not objs or not isinstance(objs[-1], dict) or objs[-1].get("line") != "LAST":
        return "none"
    ds = [d.get("decision") for d in objs[-1].get("decisions", [])]
    return "NO DECISION" if not ds else "BLOCK" if "BLOCK" in ds else "ALLOW"


def block_allow(venv) -> dict:
    out = {"block": triel(venv, "check", SPEC, OVER, "--last").returncode,
           "allow": triel(venv, "check", SPEC, APPROVED, "--last").returncode}
    r = triel(venv, "check", SPEC, OVER, "--last", "--json")
    out["json_last_block"] = last_decision(r.stdout)
    return out


def block_posix(venv) -> dict:
    e = {k: v for k, v in env().items() if not (k.startswith("LC_") or k in ("LANG", "LANGUAGE", "PYTHONUTF8",
                                                                             "PYTHONIOENCODING"))}
    e["LC_ALL"] = "POSIX"
    return {"block_posix_locale": triel(venv, "check", SPEC, OVER, "--last", environ=e).returncode}


WANT = {"tamper": {"tamper_changed": 1, "tamper_removed": 1, "tamper_added": 1},
        "block-allow": {"block": 3, "allow": 0, "json_last_block": "BLOCK"},
        "block": {"block_posix_locale": 3}}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("check", choices=sorted(WANT))
    ap.add_argument("--venv", required=True)
    a = ap.parse_args(argv)
    got = {"tamper": tamper, "block-allow": block_allow, "block": block_posix}[a.check](a.venv)
    for k, v in got.items():
        print(f"{k}={v}")
    return 0 if got == WANT[a.check] else 1


if __name__ == "__main__":
    sys.exit(main())
