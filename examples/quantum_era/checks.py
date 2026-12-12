"""A check shared by the scripts of this folder: every prohibition of a specification
holds some action alone, in the reports of its scenarios. README.md says so, and a
scenario whose action is held by two prohibitions shows neither of them."""
import os
import re
import tempfile
from pathlib import Path


def blocking(rep):
    """The prohibitions of a report (the numbers of its TERM ... MUST_NOT lines) and,
    for every entry, the set of the monitors that block it."""
    prohibitions = {int(k) for k in re.findall(r"^TERM (\d+) MUST_NOT ", rep, re.M)}
    by_entry = {}
    for ln in rep.splitlines():
        m = re.match(r"MONITOR (\d+) :", ln)
        if m:
            for j, d in re.findall(r"ENTRY (\d+) (BLOCK|ALLOW)", ln):
                if d == "BLOCK":
                    by_entry.setdefault(int(j), set()).add(int(m.group(1)))
    return prohibitions, by_entry


def alone_problems(reports):
    """The prohibitions that hold no entry alone in any of the reports, as a list of
    lines; empty when every prohibition does. No prohibition at all is a problem."""
    prohibitions, alone = set(), set()
    for rep in reports:
        p, by_entry = blocking(rep)
        prohibitions |= p
        alone |= {next(iter(s)) for s in by_entry.values() if len(s) == 1}
    if not prohibitions:
        return ["no prohibition found in the reports"]
    return [f"TERM {k} holds no action alone" for k in sorted(prohibitions - alone)]


# The mode of a run, set by run.py: "all" (every scenario and the check above),
# "first" (the first scenario of each script, for the check with an evaluator that
# prints nothing) or "probe" (only the probe scenario of each script, whose written
# outcome is wrong on purpose, so that the script must fail).
def mode():
    return os.environ.get("QUANTUM_ERA_MODE", "all")


def select(scenarios, probe):
    """The scenarios to run in the mode of the run."""
    if mode() == "first":
        return dict(list(scenarios.items())[:1])
    if mode() == "probe":
        return dict(probe)
    return scenarios


def workdir(name):
    """The folder for the traces of a script: under QUANTUM_ERA_WORKDIR, or under a
    new temporary folder when a script is run alone."""
    base = os.environ.get("QUANTUM_ERA_WORKDIR") or tempfile.mkdtemp(prefix="quantum_era_")
    path = Path(base) / name
    path.mkdir(parents=True, exist_ok=True)
    return path
