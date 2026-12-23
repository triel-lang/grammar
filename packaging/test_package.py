#!/usr/bin/env python3
"""
The checks of an installed wheel (the jobs wheel-linux, wheel-linux-py310,
wheel-linux-py311 and wheel-linux-py313 of .github/workflows/release.yml) and
of a wheel built twice (the last step of wheel-linux), also runnable on a
machine with a local wheel.

Usage, from the root of the clone (the scenarios name their specifications
relative to it, and the installed triel reads such a path against the current
directory):
    python3 packaging/test_package.py tamper --venv V
    python3 packaging/test_package.py block-allow --venv V
    python3 packaging/test_package.py block --venv V
    python3 packaging/test_package.py same-wheel DIR DIR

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
same-wheel   Two builds of one wheel, each alone in its folder DIR. Prints
             same_wheel=0 when each folder holds exactly one wheel and the two
             have the same name and the same sha256, else same_wheel=1. On the
             standard error: the sha256 of both wheels, and, when they differ,
             each file inside that differs or is in one wheel only, with both
             sha256, and no other file; when no file inside differs, how the
             two archives differ.

The printed lines are in the form of $GITHUB_OUTPUT. Exit code: 0 when every
value is the expected one (1, 1, 1; 3, 0, BLOCK; 3; 0), else 1; 2 on a usage
error.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import zipfile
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


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def members(path):
    """The files inside a wheel, and what the archive records of each besides its bytes."""
    files, records = {}, []
    with zipfile.ZipFile(path) as z:
        for i in z.infolist():
            files[i.filename] = sha(z.read(i))
            records.append((i.filename, i.date_time, i.compress_type, i.external_attr, i.create_system, i.extra,
                            i.comment))
        records.append(z.comment)
    return files, records


def same_wheel(one, two) -> dict:
    found = [sorted(Path(d).iterdir()) if Path(d).is_dir() else [] for d in (one, two)]
    for d, fs in zip((one, two), found):
        if len(fs) != 1 or not fs[0].name.endswith(".whl") or not fs[0].is_file():
            print(f"test_package.py: {d} does not hold exactly one wheel: {[f.name for f in fs]}", file=sys.stderr)
    if any(len(fs) != 1 or not fs[0].name.endswith(".whl") or not fs[0].is_file() for fs in found):
        return {"same_wheel": 1}
    a, b = found[0][0], found[1][0]
    sums = [sha(f.read_bytes()) for f in (a, b)]
    for f, s in zip((a, b), sums):
        print(f"test_package.py: {s}  {f}", file=sys.stderr)
    if a.name == b.name and sums[0] == sums[1]:
        return {"same_wheel": 0}
    if a.name != b.name:
        print(f"test_package.py: the names differ: {a.name}, {b.name}", file=sys.stderr)
    try:
        (fa, ra), (fb, rb) = members(a), members(b)
    except (OSError, zipfile.BadZipFile) as e:
        print(f"test_package.py: a wheel cannot be read as a zip archive: {e}", file=sys.stderr)
        return {"same_wheel": 1}
    differ = [n for n in sorted(set(fa) | set(fb)) if fa.get(n) != fb.get(n)]
    for n in differ:
        print(f"test_package.py: differs: {n}: {fa.get(n, 'not in the first wheel')}, "
              f"{fb.get(n, 'not in the second wheel')}", file=sys.stderr)
    if not differ and sums[0] != sums[1]:
        how = "the order or the records of their files (time, mode, compression)" if ra != rb else \
            "the bytes of the archives only (the compressed data or the layout)"
        print(f"test_package.py: no file inside differs; the two archives differ in {how}", file=sys.stderr)
    return {"same_wheel": 1}


WANT = {"tamper": {"tamper_changed": 1, "tamper_removed": 1, "tamper_added": 1},
        "block-allow": {"block": 3, "allow": 0, "json_last_block": "BLOCK"},
        "block": {"block_posix_locale": 3},
        "same-wheel": {"same_wheel": 0}}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("check", choices=sorted(WANT))
    ap.add_argument("dirs", nargs="*", metavar="DIR", help="same-wheel: the two folders, one wheel in each")
    ap.add_argument("--venv", help="every check but same-wheel: the virtual environment")
    a = ap.parse_args(argv)
    if a.check == "same-wheel":
        if len(a.dirs) != 2 or a.venv:
            ap.error("same-wheel takes two folders and no --venv")
        got = same_wheel(*a.dirs)
    else:
        if a.dirs or not a.venv:
            ap.error(f"{a.check} takes --venv V and no folder")
        got = {"tamper": tamper, "block-allow": block_allow, "block": block_posix}[a.check](a.venv)
    for k, v in got.items():
        print(f"{k}={v}")
    return 0 if got == WANT[a.check] else 1


if __name__ == "__main__":
    sys.exit(main())
