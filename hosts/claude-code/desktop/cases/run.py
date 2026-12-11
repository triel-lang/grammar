#!/usr/bin/env python3
"""
The cases of the example hosts/claude-code/desktop (README.md in this folder): a copy of
parser/host_cases/run.py, as it was when the cases were written, with the
changes that the README lists. Every case NAME runs
through the library of a host, parser/triel_host.py, and, when the library
builds a trace, through triel check --last with the evaluator of --evaluator.

    python3 hosts/claude-code/desktop/cases/run.py [--evaluator EVAL] [NAME ...]

Run from the root of the tree (the default evaluator, evaluator/triel-eval,
is relative to the current directory); the cases and parser/ are found from
this file. Without NAME, every case of this folder runs; --show also prints
the lines of each case. One line per case,
"ok NAME" or "FAIL NAME: ...", and a last line "N cases, F failed"; the exit
code is 0 only when F is 0.

A case is NAME.json (what the host knows, in the form of
parser/host_cases/README.md) and NAME.expected, with its specification:
NAME.triel in this folder if there is one, else the file of ../specs that the
key "spec" of NAME.json names ("spec": "pay66.triel"). In
NAME.expected a line that starts with # is a comment and an empty line is
skipped; every other line is compared exactly with the lines that this
program prints for the case:

  - the decision of the library: ALLOW, or one line per reason to hold, as the
    library returns them, in its order (the text of a HostError that the
    library raises is one such line);
  - when triel check ran: the MONITOR line of every term that --actions gives
    for the subject and the action, in that order, then the line LAST ENTRY.

A case with "steps" (a sequence of calls of decide_next, admit and settle)
prints, for each call of decide_next and of admit, a line CALL k and then such
a block; a call of decide_next with "admit": false that gets a ticket prints
TICKET as its decision, and a later step {"call": "admit", "ticket": k} admits
the ticket of CALL k. settle prints nothing.

The cases args_NAME are those of the study 2.6g of actions with arguments
(research/host26g/REPORT.md on the branch research26g, which their comments
cite). Their NAME.json has the wider form of the study, these keys more:

  "trace"       a trace written by hand, in the JSON form of evaluator/README.md
                ("The trace in JSON"). The library is not called: the trace is
                given to triel check --last with its "spec" replaced by the path
                of the specification of the case, hosts/claude-code/desktop/cases/NAME.triel
                or hosts/claude-code/desktop/specs/FILE, and the case prints lines of triel
                check only: the line by which the translator or the evaluator
                rejects the input, if any, the MONITOR line of every top-level
                prohibition, the lines of "show_terms" and the line LAST ENTRY.
                When triel check fails (exit 1) the case prints its message,
                with TRACE for the path of the trace.
  "show_terms"  [I, ...]: after the MONITOR lines, the line of the report of
                each of these terms, as triel check prints it in text form.
  "declare"     the declaration of the host, given to spec_factors: a list of
                {"subject": S, "action": A, "args": [TYPE, ...]}
                (parser/triel_host.py, spec_factors).
  "args"        the arguments of an action. On the decision, beside "subject"
                and "action", and on a step decide_next, they are values of the
                host, as the "answers" are, and the library types them by the
                declaration: [1], ["1.50"], ["x"], [true], ["supplier"]. On a
                record of the history they are values of the trace, as its
                "data" are: [{"int": 1}].

A case that carries "declare" or "args" compares the answer of triel check
with the elements of triel_to_core.py --actions --values, and shows the
MONITOR lines of the monitors of the subject and the name of the action;
every other case reads the elements of --actions.
"""
import argparse
import contextlib
import io
import json
import os
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PARSER = ROOT / "parser"
sys.path.insert(0, str(PARSER))

import triel  # noqa: E402
import triel_host  # noqa: E402
from triel_to_core import monitored_actions, translate  # noqa: E402

TIMEOUT = 600  # seconds; only named in the reason of judge for a check that did not answer


class CaseError(Exception):
    """The case cannot be read."""


def value(v):
    """A value of the host from the JSON of a case: {"$reading": V, "$time": T}
    is a Reading, {"$no_new_reading": true} is NO_NEW_READING, a record is a
    dict of values, anything else is itself (null is None)."""
    if isinstance(v, dict):
        if "$reading" in v:
            if set(v) != {"$reading", "$time"}:
                raise CaseError(f"a reading has the keys $reading and $time: {v!r}")
            return triel_host.Reading(value(v["$reading"]), v["$time"])
        if "$no_new_reading" in v:
            return triel_host.NO_NEW_READING
        return {k: value(x) for k, x in v.items()}
    return v


def answers(a):
    if not isinstance(a, dict):
        raise CaseError(f"answers are a JSON object: {a!r}")
    return {k: value(x) for k, x in a.items()}


def clock(t):
    if not isinstance(t, str):
        raise CaseError(f"a time is a string, ISO-8601 or decimal seconds: {t!r}")
    return triel_host.seconds(t)


def record(x):
    """A record of the history; its times are strings, kept as the exact
    decimal seconds of the library. "placed", when the case gives it, is kept as
    it is: the time of the tick of the record as the library wrote it in a trace."""
    out = {"subject": x["subject"], "action": x["action"],
           "decided": triel_host.exact(clock(x["decided"])),
           "executed": triel_host.exact(clock(x["executed"])), "data": x["data"]}
    if "placed" in x:
        out["placed"] = x["placed"]
    if "args" in x:
        out["args"] = x["args"]  # values of the trace, as "data"
    return out


def carries_arguments(c):
    """Whether a case carries a declaration or the arguments of an action."""
    return ("declare" in c or "args" in c
            or any(isinstance(x, dict) and "args" in x for x in c.get("history", []))
            or any(isinstance(x, dict) and "args" in x for x in c.get("steps", [])))


def with_args(x):
    """The keyword argument args of decide and decide_next, for a decision or
    a step that has "args"; nothing otherwise."""
    return {"args": x["args"]} if "args" in x else {}


REJECTIONS = ("REJECTED: ", "TIME ORDER REJECTED", "ACTIVATION REJECTED", "BLOCK REJECTED",
              "TYPES ILL-TYPED")


class Case:
    def __init__(self, name, evaluator):
        self.name, self.evaluator = name, evaluator
        self.case = json.loads((HERE / f"{name}.json").read_text(encoding="utf-8"))
        self.spec_file = HERE / f"{name}.triel"
        if not self.spec_file.exists():  # no specification of its own: one of ../specs
            self.spec_file = HERE.parent / "specs" / self.case["spec"]
        self.spec_rel = self.spec_file.relative_to(ROOT).as_posix()
        self.source = self.spec_file.read_bytes().decode("utf-8")
        tr = translate(self.source)
        if tr.rejected:
            self.pairs = []
        else:
            self.pairs = monitored_actions(tr.core, values=carries_arguments(self.case))
        self.tmp = None
        self.n = 0

    def pair(self, subject, action):
        return next((p for p in self.pairs if p["subject"] == subject and p["action"] == action), None)

    def check(self, trace):
        """triel check SPEC TRACE --last, as parser/triel.py runs it, with the
        evaluator of --evaluator: its exit code, the lines of its report and
        its standard error, with TRACE for the path of the trace."""
        self.n += 1
        path = Path(self.tmp) / f"trace{self.n}.json"
        path.write_text(json.dumps(trace, ensure_ascii=False), encoding="utf-8")
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code, lines = triel.check(str(self.spec_file), str(path), self.evaluator, last=True)
        return code, lines, err.getvalue().replace(str(path), "TRACE")

    def terms(self, lines):
        """The lines of the report of the terms of "show_terms"."""
        out = []
        for i in self.case.get("show_terms", []):
            out += [x for x in lines if x.startswith(f"TERM {i} ")]
        return out

    def trace_lines(self):
        """A case with a trace written by hand: lines of triel check only. The
        trace is given with the path of the case's own .triel as its "spec"."""
        trace = dict(self.case["trace"], spec=self.spec_rel)
        code, lines, err = self.check(trace)
        if code == 1:
            return [x for x in err.splitlines() if x.strip()] or ["triel check exit 1, no message"]
        return ([x for x in lines if x.startswith(REJECTIONS)]
                + [x for x in lines if x.startswith("MONITOR ")] + self.terms(lines)
                + [x for x in lines if x.startswith("LAST ENTRY ")])

    def answer(self, trace, subject, action):
        """The answer of triel check on a trace of the library: its exit code,
        its report in JSON (as --json prints it) and its standard error, for
        judge and admit; and the lines of its text report that the case
        shows."""
        code, lines, text = self.check(trace)
        err = io.StringIO()
        err.write(text)
        out = ""
        if code != 1:
            try:
                out = "[\n" + ",\n".join(json.dumps(triel.report_json(x), ensure_ascii=False)
                                         for x in lines) + "\n]"
            except triel.BadLine as e:
                code, out, lines = 1, "", []
                err.write(f"cannot convert the report to JSON: {e}\n")
        pair = self.pair(subject, action)
        shown = []
        for i in (pair["monitors"] if pair else []):
            shown += [x for x in lines if x.startswith(f"MONITOR {i} :")]
        shown += self.terms(lines)
        shown += [x for x in lines if x.startswith("LAST ENTRY ")]
        return (code, out, err.getvalue()), pair, shown

    def run(self):
        with tempfile.TemporaryDirectory(prefix=f"host_cases_{self.name}_") as tmp:
            self.tmp = tmp
            return self.lines()

    def lines(self):
        c = self.case
        if "trace" in c:
            return self.trace_lines()
        try:
            if "declare" in c:
                factors = triel_host.spec_factors(self.source, declare=c["declare"])
            else:
                factors = triel_host.spec_factors(self.source)
        except triel_host.HostError as e:
            return [str(e)]
        store = {f: {"accepted": [[triel_host.exact(clock(t)), v] for t, v in s["accepted"]],
                     "conflict": None if s.get("conflict") is None
                     else triel_host.exact(clock(s["conflict"]))}
                 for f, s in c.get("store", {}).items()}
        a = c.get("activation")
        if a is None or "record" in a:
            act = (a or {}).get("record")
            if act is None:
                raise CaseError("no activation")
            act = {"time": triel_host.exact(clock(act["time"])), "data": act["data"]}
        else:
            until = clock(a["until"]) if "until" in a else None
            act, store, reasons = triel_host.activation(factors, answers(a["answers"]),
                                                        clock(a["clock"]), store, until)
            if reasons:
                return reasons
        history = [record(x) for x in c.get("history", [])]
        if "steps" in c:
            return self.steps(factors, act, history, store)
        trace, store, reasons, _ = triel_host.decide(
            factors, self.spec_rel, act, history, store, answers(c["answers"]),
            c["subject"], c["action"], clock(c["clock"]), **with_args(c))
        if reasons:
            return reasons
        res, pair, shown = self.answer(trace, c["subject"], c["action"])
        reasons = triel_host.judge(*res, trace, pair, TIMEOUT)
        return (reasons or ["ALLOW"]) + shown

    def steps(self, factors, act, history, store):
        out, seq, tickets, k = [], {}, {}, 0
        for s in self.case["steps"]:
            if s["call"] == "decide_next":
                k += 1
                out.append(f"CALL {k}")
                ticket, store, reasons = triel_host.decide_next(
                    seq, factors, self.spec_rel, act, history, store, answers(s["answers"]),
                    s["subject"], s["action"], clock(s["clock"]), **with_args(s))
                if reasons:
                    out += reasons
                    continue
                tickets[k] = ticket
                if s.get("admit", True):
                    lines, seq = self.admit(seq, ticket)
                    out += lines
                else:
                    out.append("TICKET")
            elif s["call"] == "admit":
                k += 1
                out.append(f"CALL {k}")
                lines, seq = self.admit(seq, tickets[s["ticket"]])
                out += lines
            elif s["call"] == "settle":
                if s["executed"] is not None:
                    clock(s["executed"])  # a time is a string
                seq, history = triel_host.settle(seq, history, tickets[s["ticket"]],
                                                 s["executed"])
            else:
                raise CaseError(f"unknown call {s['call']!r}")
        return out

    def admit(self, seq, ticket):
        """admit with the answer of triel check on the trace of the ticket:
        its block of lines and the record of the sequence it returns."""
        res, pair, shown = self.answer(ticket["trace"], ticket["subject"], ticket["action"])
        reasons, seq = triel_host.admit(seq, ticket, *res, pair, TIMEOUT)
        return (reasons or ["ALLOW"]) + shown, seq


def expected(name):
    lines = (HERE / f"{name}.expected").read_text(encoding="utf-8").splitlines()
    return [x for x in lines if x.strip() and not x.startswith("#")]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--evaluator", default="evaluator/triel-eval")
    ap.add_argument("--show", action="store_true", help="also print the lines of each case")
    ap.add_argument("names", nargs="*")
    args = ap.parse_args(argv)
    evaluator = os.path.abspath(args.evaluator)
    names = args.names or sorted(p.stem for p in HERE.glob("*.expected"))
    failed = 0
    for name in names:
        try:
            got = Case(name, evaluator).run()
            want = expected(name)
        except Exception as e:  # noqa: B902 - a case that cannot run fails
            failed += 1
            print(f"FAIL {name}: {type(e).__name__}: {e}")
            continue
        if args.show:
            print("\n".join("  " + x for x in got))
        if got == want:
            print(f"ok {name}")
            continue
        failed += 1
        i = next((i for i, (g, w) in enumerate(zip(got, want)) if g != w), min(len(got), len(want)))
        print(f"FAIL {name}: line {i + 1}: expected {want[i] if i < len(want) else '(nothing)'!r}, "
              f"got {got[i] if i < len(got) else '(nothing)'!r}")
    print(f"{len(names)} cases, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
