"""What the two scripts of this folder share: the trace of a scenario, the run of
parser/triel_eval.py on it, the comparison of its report with the outcomes written
for its nights, and the check that every prohibition holds some night alone.

Gate model (README.md, "How the scenarios are checked"): a held night is not let
and does not enter the trace. So every scenario is checked on its enforced trace
(held nights left out, a tick in their place), where every ALLOW night must be
allowed, every FORCED night (one the host let in spite of a hold) blocked and every
UNGOVERNED night named by no monitor; and every held night is checked on the
enforced trace up to it, with the night as the last entry, where it must be
blocked. Importing this module runs nothing and creates no folder."""
import datetime as dt
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
OUTCOMES = ("ALLOW", "BLOCK", "FORCED", "UNGOVERNED")
MODES = ("all", "first", "probe")
TIME = re.compile(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ")
SHOWN = 10  # the problems printed for one scenario; the rest are counted


def nights(start, k, kind, hour, exp="ALLOW", facts=None, last_exp=None):
    """k consecutive nights from the date start, at hour UTC, each an entry
    (TIME, KIND, FACTS, OUTCOME); the last one may get another outcome."""
    out = []
    for i in range(k):
        d = dt.date.fromisoformat(start) + dt.timedelta(days=i)
        e = last_exp if (last_exp and i == k - 1) else exp
        out.append((f"{d.isoformat()}T{hour}Z", kind, dict(facts or {}), e))
    return out


# --- the mode of a run and the folder of the traces ---------------------------------

def mode():
    """The mode of the run, set by run.py in SHORT_LETS_MODE: "all" (every scenario and
    the check that every prohibition holds a night alone), "first" (the first scenario
    of the script only, for the probe with an evaluator that prints nothing) or
    "probe" (only the probe scenario, whose written outcome is wrong on purpose)."""
    m = os.environ.get("SHORT_LETS_MODE", "all")
    if m not in MODES:
        raise SystemExit(f"SHORT_LETS_MODE is {m!r}, not one of {', '.join(MODES)}")
    return m


def select(scenarios, probe):
    """The scenarios to run in the mode of the run."""
    if mode() == "first":
        return dict(list(scenarios.items())[:1])
    if mode() == "probe":
        return dict(probe)
    return scenarios


def workdir(name):
    """The folder for the traces of a script: under SHORT_LETS_WORKDIR, or under a new
    temporary folder when a script is run alone."""
    base = os.environ.get("SHORT_LETS_WORKDIR") or tempfile.mkdtemp(prefix="short_lets_")
    path = Path(base) / name
    path.mkdir(parents=True, exist_ok=True)
    return path


# --- the trace of a scenario and its report ------------------------------------------

def write(name, s, city, upto=None):
    """The enforced trace of the scenario s: the activation at 08:00 UTC of the date of
    its first night, with the base facts of the city; then for every night a tick with
    its facts and, unless the night is held (BLOCK), the act let_night. With upto=i,
    only the nights before i and then night i itself, its act the last entry. Returns
    the text and, for every night, the index of its act in the trace (None if held)."""
    base = city["base"]
    lines = [f"; {s['note']}", f"(scenario {name}", f'  (spec "{city["spec"]}")']
    d0 = " ".join(f"({k} {v})" for k, v in base.items())
    lines.append(f'  (entry "{s["entries"][0][0][:10]}T08:00:00Z" (activate) (data {d0}))')
    idx, n = [], 1
    for i, (tm, kind, facts, exp) in enumerate(s["entries"]):
        if upto is not None and i > upto:
            break
        data = dict(base)
        for k, v in facts.items():
            if v is None:
                data.pop(k, None)
            else:
                data[k] = v
        d = " ".join(f"({k} {v})" for k, v in data.items())
        lines.append(f'  (entry "{tm}" (tick) (data {d}))')
        n += 1
        if exp == "BLOCK" and i != upto:
            idx.append(None)
        else:
            lines.append(f'  (entry "{tm}" (act agent {city["act"](kind)} must_not) (data {d}))')
            idx.append(n)
            n += 1
    lines[-1] += ")"
    return "\n".join(lines) + "\n", idx


def evaluate(path):
    """The report of parser/triel_eval.py on the scenario file path, with its errors."""
    p = subprocess.run([sys.executable, "parser/triel_eval.py", str(path)], cwd=REPO,
                       capture_output=True, text=True)
    return p.stdout + p.stderr


def monitors(rep):
    """For every entry that a MONITOR line names, the set of the decisions given."""
    dec = {}
    for ln in rep.splitlines():
        if ln.startswith("MONITOR"):
            for j, d in re.findall(r"ENTRY (\d+) (BLOCK|ALLOW)", ln):
                dec.setdefault(int(j), set()).add(d)
    return dec


def decisions(rep):
    """The decision of every entry that a monitor names: BLOCK when any monitor
    blocks it, else ALLOW."""
    return {j: ("BLOCK" if "BLOCK" in s else "ALLOW") for j, s in monitors(rep).items()}


# --- the check that every prohibition holds some night alone -----------------------------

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


def alone_problems(reports, expected):
    """The prohibitions that hold no entry alone in any of the reports, as a list of
    lines; empty when every prohibition does. expected: the numbers of the TERM lines
    of the prohibitions of the specification; every report must name exactly these."""
    alone, bad = set(), []
    for rep in reports:
        p, by_entry = blocking(rep)
        if p != set(expected) and not bad:
            bad.append(f"a report names the prohibitions {sorted(p)}, not {sorted(expected)}")
        alone |= {next(iter(s)) for s in by_entry.values() if len(s) == 1}
    return bad + [f"TERM {k} holds no night alone" for k in sorted(set(expected) - alone)]


# --- one scenario, and a script ------------------------------------------------------------

def form_problems(s, city):
    """What is wrong with the form of the scenario s (README.md, "How the scenarios
    are checked"), as a list of lines."""
    bad = []
    if not (isinstance(s, dict) and set(s) == {"entries", "note", "breach", "gap"}):
        return ["not a dict with the keys entries, note, breach and gap"]
    if not s["entries"]:
        bad.append("no night")
    for e in s["entries"]:
        if not (isinstance(e, (tuple, list)) and len(e) == 4 and isinstance(e[0], str)
                and TIME.fullmatch(e[0]) and any(e[1] is k or (type(e[1]) is int and e[1] == k)
                                                 for k in city["kinds"])
                and isinstance(e[2], dict)
                and all(isinstance(v, str) or v is None for v in e[2].values())
                and e[3] in OUTCOMES):
            bad.append(f"the entry {e} is not (TIME, KIND, FACTS, OUTCOME) with KIND one of "
                       f"{city['kinds']} and OUTCOME one of {', '.join(OUTCOMES)}")
    return bad


def check(name, s, city, out):
    """Write and run the files of the scenario s into the folder out, and compare their
    reports with the outcomes written. Returns the problems and the reports."""
    problems, reports = [], {}
    txt, idx = write(name, s, city)
    p = out / f"{name}.scn"
    p.write_text(txt)
    rep = reports[name] = evaluate(p)
    dec, named = decisions(rep), monitors(rep)
    for i, (tm, kind, facts, exp) in enumerate(s["entries"]):
        if exp in ("ALLOW", "FORCED"):
            got, want = dec.get(idx[i], "NO DECISION"), ("ALLOW" if exp == "ALLOW" else "BLOCK")
            if got != want:
                problems.append(f"{tm}: " + ("FORCED, " if exp == "FORCED" else "")
                                + f"expected {want}, got {got}")
        elif exp == "UNGOVERNED":
            if idx[i] in named:
                problems.append(f"{tm}: expected UNGOVERNED, named by a MONITOR line with "
                                f"{', '.join(sorted(named[idx[i]]))}")
        elif exp == "BLOCK":
            t2, idx2 = write(f"{name}_at{i}", s, city, upto=i)
            p2 = out / f"{name}_at{i}.scn"
            p2.write_text(t2)
            r2 = reports[f"{name}_at{i}"] = evaluate(p2)
            got = decisions(r2).get(idx2[i], "NO DECISION")
            if got != "BLOCK":
                problems.append(f"{tm}: expected BLOCK, got {got}")
    for file, r in reports.items():
        for must in ("ACTIVATION OK", "BLOCK OK", "TYPES OK"):
            if not re.search(rf"^{must}$", r, re.M):
                problems.append(f"{file}.scn: no {must}")
    breached = re.search(r"BREACHED \d+ NOTIFY owner", rep) is not None
    if breached != s["breach"]:
        problems.append(f"a line BREACHED N NOTIFY owner expected {s['breach']}, got {breached}")
    if not s["breach"] and re.search(r"^TERM \d+ MUST_NOT .* : BREACHED\b", rep, re.M):
        problems.append("no breach expected, and a prohibition is BREACHED")
    return problems, reports


def main(city, S, PROBE):
    """Run the scenarios of the mode of the run (select), print PASS or FAIL for each
    and, last, "K/N as expected"; in the mode all, then FAIL for every prohibition that
    holds no night alone. Returns the exit code: 0 when all are as written, else 1."""
    out = workdir(city["folder"])
    chosen = select(S, PROBE)
    fails, every = 0, []
    for name, s in chosen.items():
        problems = form_problems(s, city)
        if not problems:
            problems, reports = check(name, s, city, out)
            every += reports.values()
        fails += bool(problems)
        gap = f"  [gap: {s['gap']}]" if isinstance(s, dict) and s.get("gap") else ""
        shown = problems[:SHOWN] + ([f"and {len(problems) - SHOWN} more"] if len(problems) > SHOWN else [])
        print(("PASS " if not problems else "FAIL ") + name + gap
              + ("" if not problems else "\n   " + "\n   ".join(shown)), flush=True)
    print(f"{len(chosen) - fails}/{len(chosen)} as expected")
    if mode() == "all":
        alone = alone_problems(every, city["prohibitions"])
        for a in alone:
            print("FAIL " + a)
        fails += bool(alone)
    return 1 if fails else 0
