"""Tests of the trace of a host (parser/triel_host.py) and of the subcommand
--actions of the translator (parser/triel_to_core.py).

Run from the root of the repository, once the evaluator is built
(evaluator/README.md):

    python3 -m pytest -q parser/test_host.py

The test does not skip: without the evaluator it fails. Times are arguments;
nothing waits. Every trace that triel_host builds is run with triel check
--last in this process. The tests of judge (section C), the check of the answer
of triel check --last, call neither the evaluator nor decide; they still need a
file to run at TRIEL_EVALUATOR, and any executable will do:

    TRIEL_EVALUATOR=/bin/true python3 -m pytest -q parser/test_host.py -k judge
"""
import functools
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).parent))
import triel  # noqa: E402
import triel_host as th  # noqa: E402
from triel_eval import default_evaluator  # noqa: E402
from triel_host import NO_NEW_READING, Reading, seconds  # noqa: E402
from triel_to_core import show_string, translate  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
TRANSLATOR = str(REPO / "parser" / "triel_to_core.py")
ACT = "2026-11-13T09:00:00Z"


@pytest.fixture(scope="session", autouse=True)
def evaluator():
    exe = default_evaluator()
    assert os.path.isfile(exe) and os.access(exe, os.X_OK), \
        f"no evaluator at {exe}: build it first (evaluator/README.md); this test does not skip"
    return exe


@functools.lru_cache(maxsize=None)
def _translate(text):
    return translate(text)


@pytest.fixture(autouse=True)
def translate_once(monkeypatch):
    monkeypatch.setattr(triel, "translate", _translate)


def spec_text(terms, factors, name="host_case"):
    return (f"SPECIFICATION {name} VERSION 1.0.0\n\nSUBJECTS {{\n  agent : SYSTEM,\n"
            f"  supplier : PARTY\n}}\n\nTERMS {{\n  {terms}\n}}\n\nFACTORS {{\n  {factors}\n}}\n\n"
            "INVARIANTS {\n  i : SAFETY : ALWAYS(true)\n}\n")


def write_spec(tmp_path, terms, factors, name="host_case"):
    p = tmp_path / f"{name}.triel"
    p.write_text(spec_text(terms, factors, name), encoding="utf-8")
    return p


def t(s):
    return seconds(s)


class Host:
    """A host that records the activation and the executed actions and asks
    triel check --last before each action."""

    def __init__(self, tmp_path, spec, answers, at=ACT):
        self.tmp, self.spec = tmp_path, spec
        self.factors = th.spec_factors(spec.read_text(encoding="utf-8"))
        self.activation, self.store, reasons = th.activation(self.factors, answers, t(at))
        assert reasons == []
        self.history, self.n = [], 0

    def decide(self, answers, h, action="pay", subject="agent"):
        """(2, reasons) if the host holds the action, else (exit code, report lines, trace)."""
        trace, self.store, reasons, data = th.decide(
            self.factors, str(self.spec), self.activation, self.history, self.store, answers,
            subject, action, t(h))
        self.data = data
        if reasons:
            return 2, reasons, None
        self.n += 1
        p = self.tmp / f"trace{self.n}.json"
        p.write_text(json.dumps(trace), encoding="utf-8")
        code, lines = triel.check(str(self.spec), str(p), last=True)
        return code, lines, trace

    def executed(self, h, at, action="pay", subject="agent"):
        self.history.append({"subject": subject, "action": action, "decided": th.exact(t(h)),
                             "executed": th.exact(t(at)), "data": self.data})


def run_trace(tmp_path, spec, entries):
    p = tmp_path / "hand.json"
    p.write_text(json.dumps({"scenario": "hand", "spec": str(spec), "entries": entries}),
                 encoding="utf-8")
    return triel.check(str(spec), str(p), last=True)


def entry(time, event, data):
    return {"time": time, "event": event, "data": data}


TICK, ARRIVE = {"kind": "tick"}, {"kind": "arrive", "factor": "f"}
PAY = {"kind": "act", "subject": "agent", "action": "pay", "polarity": "must_not"}
TRUE = {"bool": True}


# --- A.1 and A.2: the activation, the history, the tick and the action -------

def test_activation_history_tick_and_action(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN limit < 10",
                      "limit : Integer METADATA")
    host = Host(tmp_path, spec, {"limit": 20}, at="2026-11-13T09:00:00.6Z")
    code, lines, trace = host.decide({"limit": 20}, "2026-11-13T09:10:00.2Z")
    assert code == 0 and lines[-1] == "LAST ENTRY 2 : MONITOR 1 ALLOW"
    e = trace["entries"]
    # entry 0: the activation, its time rounded down; then the tick and the act at T,
    # the host clock rounded up, with the same data
    assert [x["event"]["kind"] for x in e] == ["activate", "tick", "act"]
    assert e[0]["time"] == "2026-11-13T09:00:00Z" and e[0]["data"] == {"limit": {"int": 20}}
    assert e[1]["time"] == e[2]["time"] == "2026-11-13T09:10:01Z"
    assert e[1]["data"] == e[2]["data"] == {"limit": {"int": 20}}
    # a held action never enters the history; an executed one does, with its tick
    # entry, at the time of execution E, never earlier than T
    host.executed("2026-11-13T09:10:00.2Z", "2026-11-13T09:10:00.5Z")
    code, lines, trace = host.decide({"limit": 5}, "2026-11-13T09:20:00Z")
    assert code == 3 and lines[-1] == "LAST ENTRY 4 : MONITOR 1 BLOCK"
    e = trace["entries"]
    assert [(x["time"], x["event"]["kind"]) for x in e[1:3]] == [
        ("2026-11-13T09:10:01Z", "tick"), ("2026-11-13T09:10:01Z", "act")]
    host.executed("2026-11-13T09:20:00Z", "2026-11-13T09:25:07.1Z")
    code, lines, trace = host.decide({"limit": 20}, "2026-11-13T09:30:00Z")
    assert [(x["time"], x["event"]["kind"]) for x in trace["entries"][3:5]] == [
        ("2026-11-13T09:20:00Z", "tick"), ("2026-11-13T09:25:08Z", "act")]


def test_history_in_time_order(tmp_path):
    """An action executed late (a late PostToolUse) is placed by its time E,
    on a history in turn: the next action is decided after that execution,
    whatever the order of the list. A history in which the next action was decided before it is out of turn, and
    decide holds every action on it."""
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN limit < 10", "limit : Integer METADATA")
    host = Host(tmp_path, spec, {"limit": 20})
    host.decide({"limit": 20}, "2026-11-13T09:10:00Z")
    host.executed("2026-11-13T09:10:00Z", "2026-11-13T09:40:00Z")
    code, _, _ = host.decide({"limit": 20}, "2026-11-13T09:45:00Z")
    assert code == 0
    host.executed("2026-11-13T09:45:00Z", "2026-11-13T09:45:01Z")
    code, lines, trace = host.decide({"limit": 20}, "2026-11-13T09:50:00Z")
    times = [x["time"] for x in trace["entries"]]
    assert times == sorted(times) and code == 0
    assert [(x["time"], x["event"]["kind"]) for x in trace["entries"]] == [
        ("2026-11-13T09:00:00Z", "activate"),
        ("2026-11-13T09:10:00Z", "tick"), ("2026-11-13T09:40:00Z", "act"),
        ("2026-11-13T09:45:00Z", "tick"), ("2026-11-13T09:45:01Z", "act"),
        ("2026-11-13T09:50:00Z", "tick"), ("2026-11-13T09:50:00Z", "act")]
    # the same history listed backwards gives the same trace: decide orders it by time
    host.history.reverse()
    code2, lines2, trace2 = host.decide({"limit": 20}, "2026-11-13T09:50:00Z")
    assert (code2, lines2, trace2["entries"]) == (code, lines, trace["entries"])
    # decided at 09:20, before the execution of 09:40: out of turn, held
    host = Host(tmp_path, spec, {"limit": 20})
    host.decide({"limit": 20}, "2026-11-13T09:10:00Z")
    host.executed("2026-11-13T09:10:00Z", "2026-11-13T09:40:00Z")
    host.decide({"limit": 20}, "2026-11-13T09:20:00Z")
    host.executed("2026-11-13T09:20:00Z", "2026-11-13T09:20:01Z")
    code, reasons, trace = host.decide({"limit": 20}, "2026-11-13T09:50:00Z")
    assert (code, reasons, trace) == (2, [
        "the history is out of turn: record 0 (agent pay) was executed after record 1 "
        "(agent pay) was decided"], None)


def test_the_clock_going_back_is_rejected_by_the_evaluator(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN limit < 10", "limit : Integer METADATA")
    host = Host(tmp_path, spec, {"limit": 20})
    host.decide({"limit": 20}, "2026-11-13T09:10:00Z")
    host.executed("2026-11-13T09:10:00Z", "2026-11-13T09:10:00Z")
    code, lines, _ = host.decide({"limit": 20}, "2026-11-13T09:05:00Z")
    assert code == 4 and "TIME ORDER REJECTED ENTRY 3" in lines


# --- A.3 to A.5: readings of the factors with MAX_AGE --------------------------

BLOCK60 = "f : Boolean METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK"


def test_a_value_without_a_source_time_is_held(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false)", BLOCK60)
    host = Host(tmp_path, spec, {"f": NO_NEW_READING})
    for a in (True, Reading(True, None)):
        code, reasons, _ = host.decide({"f": a}, "2026-11-13T09:10:00Z")
        assert (code, reasons) == (2, ["factor f: a value without a source time"])


def test_readings_in_time_order_and_arrive_entries(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false)", BLOCK60)
    host = Host(tmp_path, spec, {"f": Reading(False, "2026-11-13T08:59:00Z")})
    # a reading not later than the last accepted one is not accepted
    host.decide({"f": Reading(True, "2026-11-13T09:09:30.5Z")}, "2026-11-13T09:10:00Z")
    code, lines, trace = host.decide({"f": Reading(False, "2026-11-13T09:09:20Z")},
                                     "2026-11-13T09:10:10Z")
    assert code == 3
    assert [r[0] for r in host.store["f"]["accepted"]] == [th.exact(t("2026-11-13T08:59:00Z")),
                                                          th.exact(t("2026-11-13T09:09:30.5Z"))]
    # one arrive entry per accepted reading not earlier than the activation, at the
    # time of its source rounded down, with the value of the reading
    arr = [x for x in trace["entries"] if x["event"]["kind"] == "arrive"]
    assert [(x["time"], x["data"]["f"]) for x in arr] == [("2026-11-13T09:09:30Z", TRUE)]
    # the activation entry has the reading older than the activation as its value
    assert trace["entries"][0]["data"] == {"f": {"bool": False}}


def test_two_readings_with_one_time_hold_until_a_later_one(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false)", BLOCK60)
    host = Host(tmp_path, spec, {"f": NO_NEW_READING})
    host.decide({"f": Reading(False, "2026-11-13T09:09:58.2Z")}, "2026-11-13T09:10:00Z")
    for h in ("2026-11-13T09:10:00Z", "2026-11-13T09:10:05Z"):
        a = Reading(True, "2026-11-13T09:09:58.2Z") if h.endswith("00Z") else NO_NEW_READING
        code, reasons, _ = host.decide({"f": a}, h)
        assert (code, reasons) == (2, ["factor f: two readings with one time"])
    # the same reading again is no conflict; a later reading ends the conflict
    code, lines, _ = host.decide({"f": Reading(True, "2026-11-13T09:10:06Z")},
                                 "2026-11-13T09:10:07Z")
    assert code == 3


def test_a_reading_from_the_future_is_kept_and_holds(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false)", BLOCK60)
    host = Host(tmp_path, spec, {"f": NO_NEW_READING})
    code, reasons, _ = host.decide({"f": Reading(True, "2026-11-13T09:10:00.5Z")},
                                   "2026-11-13T09:10:00.4Z")
    assert (code, reasons) == (2, ["factor f: a reading from the future"])
    code, lines, trace = host.decide({"f": NO_NEW_READING}, "2026-11-13T09:10:00.5Z")
    assert code == 3 and trace["entries"][1]["time"] == "2026-11-13T09:10:00Z"


def test_use_last_has_no_arrive_entries_and_keeps_an_old_value(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false)",
                      "f : Boolean METADATA MAX_AGE 60 SECONDS ON_STALE USE_LAST")
    assert th.spec_factors(spec.read_text())["f"]["stale"] == "use_last"
    host = Host(tmp_path, spec, {"f": NO_NEW_READING})
    code, lines, trace = host.decide({"f": Reading(True, "2026-11-13T09:09:59Z")},
                                     "2026-11-13T09:10:00Z")
    assert code == 3 and [x["event"]["kind"] for x in trace["entries"]] == [
        "activate", "tick", "act"]


def test_the_trace_never_shows_a_reading_fresher_than_it_is(tmp_path):
    """MAX_AGE 5 SECONDS: a reading 5.0 s old by the exact times is fresh in the
    trace when the times are whole seconds, and held when rounding makes it stale."""
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false)",
                      "f : Boolean METADATA MAX_AGE 5 SECONDS ON_STALE BLOCK")
    host = Host(tmp_path, spec, {"f": NO_NEW_READING})
    code, lines, _ = host.decide({"f": Reading(True, "2026-11-13T09:09:55Z")},
                                 "2026-11-13T09:10:00Z")
    assert code == 3
    # 5.2 s old: stale by the exact times; the trace says stale too, and the
    # action is allowed under DEFAULT(f, false), as the specification says
    host = Host(tmp_path, spec, {"f": NO_NEW_READING})
    code, lines, _ = host.decide({"f": Reading(True, "2026-11-13T09:09:55Z")},
                                 "2026-11-13T09:10:00.2Z")
    assert code == 0


# --- A.6: completeness and types ----------------------------------------------

def test_every_declared_factor_needs_an_answer_and_no_other_name(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false)", "f : Boolean METADATA")
    host = Host(tmp_path, spec, {"f": None})
    assert host.decide({}, "2026-11-13T09:10:00Z")[:2] == (2, ["factor f: no answer from the host"])
    assert host.decide({"f": None, "ff": True}, "2026-11-13T09:10:00Z")[:2] == (
        2, ["ff: not a factor of the specification"])
    assert host.decide({"f": None}, "2026-11-13T09:10:00Z")[0] == 0
    assert host.decide({"f": True}, "2026-11-13T09:10:00Z")[0] == 3


def test_a_misspelt_factor_would_allow_and_is_held(tmp_path):
    """triel check does not reject an unknown name: the misspelt factor gives
    MONITOR 1 ALLOW and exit 0. The host holds the action instead."""
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false)", "f : Boolean METADATA")
    code, lines = run_trace(tmp_path, spec, [
        entry(ACT, {"kind": "activate"}, {}),
        entry("2026-11-13T09:10:00Z", TICK, {"g": TRUE}),
        entry("2026-11-13T09:10:00Z", PAY, {"g": TRUE})])
    assert code == 0 and lines[-1] == "LAST ENTRY 2 : MONITOR 1 ALLOW"
    host = Host(tmp_path, spec, {"f": None})
    assert host.decide({"g": True}, "2026-11-13T09:10:00Z")[:2] == (
        2, ["g: not a factor of the specification", "factor f: no answer from the host"])


def test_a_misspelt_field_of_a_record_would_allow_and_is_held(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(r.f, false)",
                      "r : Record { f : Optional<Boolean> } METADATA")
    code, lines = run_trace(tmp_path, spec, [
        entry(ACT, {"kind": "activate"}, {}),
        entry("2026-11-13T09:10:00Z", TICK, {"r": {"record": {"g": TRUE}}}),
        entry("2026-11-13T09:10:00Z", PAY, {"r": {"record": {"g": TRUE}}})])
    assert code == 0 and "TYPES OK" in lines and lines[-1] == "LAST ENTRY 2 : MONITOR 1 ALLOW"
    host = Host(tmp_path, spec, {"r": None})
    assert host.decide({"r": {"g": True}}, "2026-11-13T09:10:00Z")[:2] == (
        2, ["factor r: g is not a field of the record type"])
    assert host.decide({"r": {"f": True}}, "2026-11-13T09:10:00Z")[0] == 3
    assert host.decide({"r": {}}, "2026-11-13T09:10:00Z")[0] == 0


def test_nested_records(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(r.s.f, false)",
                      "r : Record { s : Record { f : Optional<Boolean> }, n : Integer } METADATA")
    host = Host(tmp_path, spec, {"r": None})
    assert host.decide({"r": {"s": {"f": True, "x": 1}, "n": 1}}, "2026-11-13T09:10:00Z")[:2] == (
        2, ["factor r.s: x is not a field of the record type"])
    assert host.decide({"r": {"s": {"f": True}}}, "2026-11-13T09:10:00Z")[:2] == (
        2, ["factor r.n: no value for a field that is not Optional"])
    assert host.decide({"r": {"s": {"f": True}, "n": 1}}, "2026-11-13T09:10:00Z")[0] == 3


@pytest.mark.parametrize("value,expected", [
    (Decimal("12.50"), {"dec": "12.50"}), (12, {"dec": "12.0"}), ("12.5", {"dec": "12.5"}),
    ("-3", {"dec": "-3.0"}), (Decimal("1E+2"), {"dec": "100.0"}),
    (12.5, None), (True, None), (Decimal("NaN"), None), (Decimal("Infinity"), None),
    ("12,5", None), ("1e3", None)])
def test_decimal_values(value, expected):
    ty = ["prim", "decimal"]
    if expected is None:
        with pytest.raises(th.HostError, match="is not a value of the declared type Decimal"):
            th.typed(ty, value, "factor x")
    else:
        assert th.typed(ty, value, "factor x") == expected


@pytest.mark.parametrize("ty,value,expected", [
    (["prim", "bool"], True, {"bool": True}), (["prim", "bool"], 1, None),
    (["prim", "int"], 3, {"int": 3}), (["prim", "int"], True, None), (["prim", "int"], "3", None),
    (["prim", "int"], 3.0, None),
    (["prim", "string"], "EU", {"str": "EU"}), (["prim", "string"], 3, None),
    (["prim", "datetime"], "2026-11-13T09:00:00Z", {"time": "2026-11-13T09:00:00Z"}),
    (["prim", "datetime"], "2026-11-13T09:00:00.5Z", None),
    (["prim", "datetime"], 1794560400, None),
    (["prim", "datetime"], "1794560400", None), (["prim", "datetime"], "99999999999999999", None),
    (["prim", "datetime"], datetime(2026, 11, 13, 9, tzinfo=timezone.utc), {"time": "2026-11-13T09:00:00Z"}),
    (["prim", "datetime"], datetime(2026, 11, 13, 9), None),
    (["optional", ["prim", "int"]], None, None), (["optional", ["prim", "int"]], 3, {"int": 3})])
def test_other_types(ty, value, expected):
    if expected is None and value is not None:
        with pytest.raises(th.HostError):
            th.typed(ty, value, "factor x")
    else:
        assert th.typed(ty, value, "factor x") == expected


def test_times():
    assert seconds("2026-11-13T09:09:55.9Z") == Decimal(1794561000 - 5) + Decimal("0.9")
    assert th.ceil_s(Decimal("10.1")) == 11 and th.floor_s(Decimal("10.9")) == 10
    for bad in (1.5, True, "2026-11-13T09:00:00", "yesterday"):
        with pytest.raises(ValueError):
            seconds(bad)


# --- A.7: the eight cases, under DEFAULT(f, false) and under PRESENT(f) AND f ----
#
# A reading true forbids the action; in none of the cases is the exit code 0.

CONDITIONS = {"DEFAULT": "DEFAULT(f, false)", "PRESENT": "PRESENT(f) AND f"}


def case_host(tmp_path, cond, clause="MAX_AGE 60 SECONDS ON_STALE BLOCK", at=ACT, first=None):
    spec = write_spec(tmp_path, f"agent MUST_NOT pay WHEN {cond}", f"f : Boolean METADATA {clause}")
    return Host(tmp_path, spec, {"f": first or NO_NEW_READING}, at=at)


def outcomes(host, steps, action="pay"):
    return [host.decide({"f": a}, h, action=action)[:2] for a, h in steps]


@pytest.fixture(params=sorted(CONDITIONS))
def cond(request):
    return CONDITIONS[request.param]


def test_case_a_a_later_false_out_of_order(tmp_path, cond):
    host = case_host(tmp_path, cond)
    out = outcomes(host, [(Reading(True, "2026-11-13T09:10:00.2Z"), "2026-11-13T09:10:00.5Z"),
                          (Reading(False, "2026-11-13T09:09:59Z"), "2026-11-13T09:10:05.5Z")])
    assert [c for c, _ in out] == [3, 3]


def test_case_b_a_value_without_a_source_time(tmp_path, cond):
    host = case_host(tmp_path, cond)
    assert outcomes(host, [(True, "2026-11-13T09:10:00Z")]) == [
        (2, ["factor f: a value without a source time"])]


def test_case_c_true_from_the_future_then_an_older_false(tmp_path, cond):
    host = case_host(tmp_path, cond)
    out = outcomes(host, [(Reading(True, "2026-11-13T09:10:30Z"), "2026-11-13T09:10:00Z"),
                          (Reading(False, "2026-11-13T09:10:05Z"), "2026-11-13T09:10:10Z"),
                          (NO_NEW_READING, "2026-11-13T09:10:31Z")])
    assert out[0] == out[1] == (2, ["factor f: a reading from the future"])
    assert out[2][0] == 3


@pytest.mark.parametrize("order", ["true first", "false first"])
def test_case_d_true_at_58_7_and_false_at_58_2(tmp_path, cond, order):
    true, false = Reading(True, "2026-11-13T09:09:58.7Z"), Reading(False, "2026-11-13T09:09:58.2Z")
    host = case_host(tmp_path, cond)
    first, second = (true, false) if order == "true first" else (false, true)
    # the first reading arrives with the decision on another action, which no
    # prohibition names (exit 5); the second with the decision on pay
    assert outcomes(host, [(first, "2026-11-13T09:10:00Z")], action="inspect")[0][0] == 5
    assert outcomes(host, [(second, "2026-11-13T09:10:01Z")])[0][0] == 3


def test_case_d_equal_times_with_different_values(tmp_path, cond):
    host = case_host(tmp_path, cond)
    out = outcomes(host, [(Reading(False, "2026-11-13T09:09:58.7Z"), "2026-11-13T09:10:00Z"),
                          (Reading(True, "2026-11-13T09:09:58.7Z"), "2026-11-13T09:10:01Z")])
    assert out[1] == (2, ["factor f: two readings with one time"])


def test_case_e_max_age_5_rounding(tmp_path, cond):
    host = case_host(tmp_path, cond, "MAX_AGE 5 SECONDS ON_STALE BLOCK")
    assert outcomes(host, [(Reading(True, "2026-11-13T09:09:55.9Z"), "2026-11-13T09:10:00.1Z")]) == [
        (2, ["factor f: a fresh reading that the trace cannot express"])]
    # the trace without the hold: the arrive entry at 09:09:55 and the tick at
    # 09:10:01 make f stale, and the action would be allowed
    spec = tmp_path / "host_case.triel"
    code, lines = run_trace(tmp_path, spec, [
        entry(ACT, {"kind": "activate"}, {}),
        entry("2026-11-13T09:09:55Z", ARRIVE, {"f": TRUE}),
        entry("2026-11-13T09:10:01Z", TICK, {"f": TRUE}),
        entry("2026-11-13T09:10:01Z", PAY, {"f": TRUE})])
    assert code == 0


def test_case_f_a_reading_before_the_activation(tmp_path, cond):
    host = case_host(tmp_path, cond)
    assert outcomes(host, [(Reading(True, "2026-11-13T08:59:30Z"), "2026-11-13T09:00:10Z")]) == [
        (2, ["factor f: a fresh reading that the trace cannot express"])]
    # given at the activation, the same reading holds too
    host = case_host(tmp_path, cond, first=Reading(True, "2026-11-13T08:59:30Z"))
    assert outcomes(host, [(NO_NEW_READING, "2026-11-13T09:00:10Z")]) == [
        (2, ["factor f: a fresh reading that the trace cannot express"])]
    # and stale by the exact times, the specification decides: f is absent
    assert outcomes(host, [(NO_NEW_READING, "2026-11-13T09:00:31Z")])[0][0] == 0


def test_case_g_use_last_of_any_age(tmp_path, cond):
    host = case_host(tmp_path, cond, "MAX_AGE 60 SECONDS ON_STALE USE_LAST",
                     first=Reading(True, "2026-11-12T09:00:00Z"))
    assert outcomes(host, [(NO_NEW_READING, "2026-11-13T09:10:00Z")])[0][0] == 3


def test_case_h_no_new_reading_after_a_fresh_true(tmp_path, cond):
    host = case_host(tmp_path, cond)
    out = outcomes(host, [(Reading(True, "2026-11-13T09:09:59.5Z"), "2026-11-13T09:10:00Z"),
                          (NO_NEW_READING, "2026-11-13T09:10:10Z")])
    assert [c for c, _ in out] == [3, 3]


# --- Further properties of the trace -----------------------------------------------

def test_a_stale_value_does_not_come_back_in_the_tick_of_an_earlier_action(tmp_path):
    """A factor under ON_STALE BLOCK that is stale at the decision by the exact
    times is absent from the data of its tick entry and of its action, as it is
    for the monitor. A reading that the host learns later, stamped before that
    decision, then cannot make the old value fresh in the entry of the earlier
    action: the earlier action stays PENDING, not BREACHED."""
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false);\n"
                                "  agent ON_BREACH NOTIFY supplier",
                      "f : Boolean METADATA MAX_AGE 5 SECONDS ON_STALE BLOCK")
    host = Host(tmp_path, spec, {"f": NO_NEW_READING}, at="2026-11-13T09:00:00Z")
    assert host.decide({"f": Reading(True, "2026-11-13T09:00:01Z")}, "2026-11-13T09:00:02Z",
                       action="inspect")[0] == 5
    code, lines, trace = host.decide({"f": NO_NEW_READING}, "2026-11-13T09:00:10Z")
    assert code == 0 and trace["entries"][-2]["data"] == {} == trace["entries"][-1]["data"]
    host.executed("2026-11-13T09:00:10Z", "2026-11-13T09:00:10Z")
    code, lines, trace = host.decide({"f": Reading(False, "2026-11-13T09:00:08Z")},
                                     "2026-11-13T09:00:12Z")
    assert code == 0 and lines[-1] == "LAST ENTRY 6 : MONITOR 1 ALLOW"
    code, lines = triel.check(str(spec), str(tmp_path / f"trace{host.n}.json"), last=False)
    assert code == 0 and "TERM 1 MUST_NOT agent pay : PENDING" in lines
    assert "MONITOR 1 : ENTRY 4 ALLOW ENTRY 6 ALLOW" in lines


def test_a_reading_exactly_max_age_old_with_fractions(tmp_path):
    host = case_host(tmp_path, CONDITIONS["DEFAULT"], "MAX_AGE 5 SECONDS ON_STALE BLOCK")
    assert outcomes(host, [(Reading(True, "2026-11-13T09:09:55.5Z"), "2026-11-13T09:10:00.5Z")]) == [
        (2, ["factor f: a fresh reading that the trace cannot express"])]


def test_a_reading_at_the_moment_of_the_activation(tmp_path):
    host = case_host(tmp_path, CONDITIONS["DEFAULT"], at="2026-11-13T09:00:00.6Z",
                     first=Reading(True, "2026-11-13T09:00:00.6Z"))
    code, lines, trace = host.decide({"f": NO_NEW_READING}, "2026-11-13T09:00:03Z")
    assert code == 3
    assert (trace["entries"][1]["time"], trace["entries"][1]["event"]) == ("2026-11-13T09:00:00Z", ARRIVE)


def test_an_activation_takes_a_reading_stamped_up_to_until(tmp_path):
    """The activation is at the clock h that the host gave its sources; until, the
    clock read once they answered, bounds the readings. A reading stamped between the
    two is accepted, is not in the data of entry 0, and has its arrive entry after it,
    so a decision while it is fresh is not held; a reading stamped at until is accepted too.
    Wrong libraries: until_ignored, which takes h as the bound, record_at_until, which
    records the activation at until, and until_exclusive, which takes until for the future."""
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false)", BLOCK60)
    factors = th.spec_factors(spec.read_text(encoding="utf-8"))
    h, until = t("2026-11-13T09:00:00.25Z"), t("2026-11-13T09:00:00.75Z")
    rec, store, reasons = th.activation(factors, {"f": Reading(False, "2026-11-13T09:00:00.5Z")},
                                        h, until=until)
    assert reasons == [] and rec == {"time": th.exact(h), "data": {}}
    assert store["f"]["accepted"] == [[th.exact(t("2026-11-13T09:00:00.5Z")), {"bool": False}]]
    trace, store, reasons, data = th.decide(factors, str(spec), rec, [], store,
                                            {"f": NO_NEW_READING}, "agent", "pay",
                                            t("2026-11-13T09:00:01.5Z"))
    assert reasons == [] and data == {"f": {"bool": False}}
    assert [(x["time"][11:19], x["event"]["kind"]) for x in trace["entries"]] == [
        ("09:00:00", "activate"), ("09:00:00", "arrive"), ("09:00:02", "tick"), ("09:00:02", "act")]
    # a reading later than until is from the future, and so is one later than h without until
    _, _, reasons = th.activation(factors, {"f": Reading(False, "2026-11-13T09:00:00.8Z")}, h,
                                  until=until)
    assert reasons == ["factor f: a reading from the future"]
    _, _, reasons = th.activation(factors, {"f": Reading(False, "2026-11-13T09:00:00.5Z")}, h)
    assert reasons == ["factor f: a reading from the future"]
    # a reading stamped at until itself is accepted. Wrong library: until_exclusive.
    _, store, reasons = th.activation(factors, {"f": Reading(False, "2026-11-13T09:00:00.75Z")}, h,
                                      until=until)
    assert reasons == [] and store["f"]["accepted"] == [[th.exact(until), {"bool": False}]]


def test_arrive_entries_in_time_order_with_the_history(tmp_path):
    """A reading before the T of an executed action and one between its T and
    its E: the arrive entries stand between the entries of that action."""
    host = case_host(tmp_path, CONDITIONS["DEFAULT"])
    assert host.decide({"f": Reading(False, "2026-11-13T09:10:00.2Z")}, "2026-11-13T09:10:00.5Z")[0] == 0
    host.executed("2026-11-13T09:10:00.5Z", "2026-11-13T09:10:04.2Z")
    code, lines, trace = host.decide({"f": Reading(False, "2026-11-13T09:10:02.5Z")},
                                     "2026-11-13T09:10:20Z")
    assert code == 0
    assert [(x["time"][11:19], x["event"]["kind"]) for x in trace["entries"]] == [
        ("09:00:00", "activate"), ("09:10:00", "arrive"), ("09:10:01", "tick"), ("09:10:02", "arrive"),
        ("09:10:05", "act"), ("09:10:20", "tick"), ("09:10:20", "act")]


def test_an_action_is_never_recorded_before_its_decision(tmp_path):
    host = case_host(tmp_path, CONDITIONS["DEFAULT"])
    host.decide({"f": NO_NEW_READING}, "2026-11-13T09:10:00.5Z")
    host.executed("2026-11-13T09:10:00.5Z", "2026-11-13T09:09:59.5Z")
    code, lines, trace = host.decide({"f": NO_NEW_READING}, "2026-11-13T09:20:00Z")
    assert [(x["time"][11:19], x["event"]["kind"]) for x in trace["entries"][1:3]] == [
        ("09:10:01", "tick"), ("09:10:01", "act")]


def test_two_factors_with_max_age(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false) OR DEFAULT(g, false)",
                      "f : Boolean METADATA MAX_AGE 5 SECONDS ON_STALE BLOCK,\n"
                      "  g : Boolean METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK")
    host = Host(tmp_path, spec, {"f": NO_NEW_READING, "g": NO_NEW_READING})
    # f true but stale, g false and fresh: allowed, and f is not in the data
    code, lines, trace = host.decide({"f": Reading(True, "2026-11-13T09:09:50Z"),
                                      "g": Reading(False, "2026-11-13T09:09:58Z")},
                                     "2026-11-13T09:10:00Z")
    assert code == 0 and trace["entries"][-1]["data"] == {"g": {"bool": False}}
    assert host.decide({"f": NO_NEW_READING, "g": Reading(True, "2026-11-13T09:10:05Z")},
                       "2026-11-13T09:10:06Z")[0] == 3
    assert host.decide({"f": Reading(False, "2026-11-13T09:10:07.9Z"), "g": NO_NEW_READING},
                       "2026-11-13T09:10:12.1Z")[:2] == (
        2, ["factor f: a fresh reading that the trace cannot express"])


def test_a_reading_without_a_value(tmp_path):
    host = case_host(tmp_path, CONDITIONS["DEFAULT"])
    assert outcomes(host, [(Reading(None, "2026-11-13T09:09:59Z"), "2026-11-13T09:10:00Z")]) == [
        (2, ["factor f: a reading without a value"])]


# --- B: triel_to_core.py --actions -------------------------------------------------

def actions(path):
    r = subprocess.run([sys.executable, TRANSLATOR, "--actions", str(path)], capture_output=True,
                       text=True, encoding="utf-8", cwd=REPO)
    return r


def report_of(tmp_path, spec):
    """The report of triel check on the trace of the activation alone."""
    code, lines = run_trace(tmp_path, spec, [entry(ACT, {"kind": "activate"}, {})])
    assert code == 5, lines  # the activation entry: NO DECISION
    return lines


def check_against_report(tmp_path, spec):
    """--actions agrees with the TERM and MONITOR lines of the report."""
    r = actions(spec)
    assert r.returncode == 0 and r.stderr == ""
    objs = json.loads(r.stdout)
    report = [triel.report_json(x) for x in report_of(tmp_path, spec)]
    terms = {o["term"]: (o["kind"], o.get("subject"), o.get("action"))
             for o in report if o["line"] == "TERM"}
    monitors = {o["term"] for o in report if o["line"] == "MONITOR"}
    seen = set()
    for o in objs:
        assert set(o) == {"subject", "action", "monitors", "monitor_actions",
                          "composite_prohibitions"}
        assert (o["subject"], o["action"]) not in seen
        seen.add((o["subject"], o["action"]))
        assert sorted(o["monitor_actions"]) == sorted(str(i) for i in o["monitors"])
        for i in o["monitors"]:
            kind, subject, act = terms[i]
            assert kind == "MUST_NOT" and subject == o["subject"] and i in monitors
            assert act == o["monitor_actions"][str(i)]
            assert re.match(re.escape(o["action"]) + r"(\(|$)", act)
        for k in o["composite_prohibitions"]:
            assert terms[k][0] == "COMPOSITE"
    # every top-level prohibition is the monitor of exactly one object
    assert sorted(i for o in objs for i in o["monitors"]) == sorted(monitors) == sorted(
        i for i, x in terms.items() if x[0] == "MUST_NOT")
    return objs


NESTED = """
  paid := agent MUST_NOT pay(supplier) WHEN flag;
  agent MUST deliver THEN agent MUST_NOT leak;
  agent MUST deliver OR agent MUST_NOT refund;
  (agent MUST deliver UNLESS flag DO agent MUST_NOT cancel);
  IF flag THEN agent MUST_NOT pay ELSE agent MUST invoice;
  WHEN flag THEN agent MUST_NOT ship;
  REF paid THEN agent MUST deliver;
  (agent MUST_NOT pay WHEN amount > 100);
  agent MUST_NOT leak WHEN flag"""


def test_actions_of_nested_and_referenced_prohibitions(tmp_path):
    spec = write_spec(tmp_path, NESTED.strip(),
                      "flag : Boolean METADATA,\n  amount : Decimal METADATA", name="nested")
    objs = check_against_report(tmp_path, spec)
    assert objs == [
        {"subject": "agent", "action": "pay", "monitors": [1, 8],
         "monitor_actions": {"1": "pay(supplier)", "8": "pay"}, "composite_prohibitions": [5, 7]},
        {"subject": "agent", "action": "leak", "monitors": [9], "monitor_actions": {"9": "leak"},
         "composite_prohibitions": [2]},
        {"subject": "agent", "action": "refund", "monitors": [], "monitor_actions": {},
         "composite_prohibitions": [3]},
        {"subject": "agent", "action": "cancel", "monitors": [], "monitor_actions": {},
         "composite_prohibitions": [4]},
        {"subject": "agent", "action": "ship", "monitors": [], "monitor_actions": {},
         "composite_prohibitions": [6]}]


def test_actions_in_else_elif_before_unless_and_of_two_subjects(tmp_path):
    terms = """IF flag THEN agent MUST deliver ELSE agent MUST_NOT audit;
  IF flag THEN agent MUST deliver ELIF amount > 5 THEN agent MUST_NOT recall ELSE agent MUST invoice;
  agent MUST_NOT void UNLESS flag DO agent MUST deliver;
  agent MUST_NOT pay WHEN flag;
  supplier MUST_NOT pay WHEN flag"""
    spec = write_spec(tmp_path, terms, "flag : Boolean METADATA,\n  amount : Decimal METADATA",
                      name="branches")
    objs = check_against_report(tmp_path, spec)
    assert [(o["subject"], o["action"], o["monitors"], o["composite_prohibitions"]) for o in objs] == [
        ("agent", "audit", [], [1]), ("agent", "recall", [], [2]), ("agent", "void", [], [3]),
        ("agent", "pay", [4], []), ("supplier", "pay", [5], [])]


def test_actions_with_arguments_as_the_term_lines_print_them(tmp_path):
    terms = ('agent MUST_NOT pay(supplier, 12.50, -3, true, "a\\"b\\\\c é1 ☃") WHEN flag;\n'
             '  agent MUST_NOT pay(DATETIME("2026-11-13T09:00:00Z"), r.f, 0.0)')
    spec = write_spec(tmp_path, terms, "flag : Boolean METADATA,\n  r : Record { f : Integer } METADATA",
                      name="arguments")
    objs = check_against_report(tmp_path, spec)
    assert objs[0]["monitor_actions"] == {
        "1": 'pay(supplier, 12.5, -3, true, "a\\"b\\\\c \\233\\&1 \\9731")',
        "2": "pay(1794560400, r.f, 0)"}


def test_show_string_as_haskell():
    assert show_string("\x00\x0e" + "H\x7f\x0e1\t") == '"\\NUL\\SO\\&H\\DEL\\SO1\\t"'
    assert show_string("é") == '"\\233"' and show_string("é9") == '"\\233\\&9"'


def test_actions_on_examples_without_composite_terms(tmp_path):
    objs = check_against_report(tmp_path, REPO / "examples/core/merchant_mandate.triel")
    assert [(o["action"], o["monitors"], o["composite_prohibitions"]) for o in objs] == [
        ("apply_price_change", [1], []), ("apply_restock", [3], []), ("apply_campaign", [4], [])]


def test_actions_refusals(tmp_path):
    r = actions(REPO / "examples/semantics/prohibition_continuation.triel")
    assert r.returncode == 2
    assert r.stdout.splitlines()[-1] == "REJECTED: §2.6 defines continuations only for obligations"
    bad = tmp_path / "bad.triel"
    bad.write_text("SPECIFICATION bad VERSION 1.0.0\nTERMS {", encoding="utf-8")
    for p in (bad, tmp_path / "missing.triel"):
        r = actions(p)
        assert r.returncode == 1 and r.stdout == "" and "Traceback" not in r.stderr


def test_the_classification_of_the_examples_is_unchanged():
    """With --actions added, the classification of the examples is still the
    expected one. That the translation itself is unchanged is checked against
    the branch main, outside this test."""
    r = subprocess.run([sys.executable, TRANSLATOR, "--classify", "examples"], capture_output=True,
                       text=True, encoding="utf-8", cwd=REPO)
    assert r.stdout == (REPO / "examples/core/classification.expected").read_text(encoding="utf-8")


# --- C: the answer of triel check --last (judge) ---------------------------------
#
# judge reads only its arguments: these tests run neither the evaluator nor
# decide. A trace here is a list of entries of the right length; a report is the
# output of --json as triel check prints it, or something else in its place.

C0 = "triel check exit 0, but "


def trace_of(n):
    """A trace of n entries: the activation, ticks, and the action last."""
    entries = [entry(k, TICK, {}) for k in range(n)]
    entries[0] = entry(0, {"kind": "activate"}, {})
    if n > 1:
        entries[-1] = entry(n - 1, PAY, {})
    return {"scenario": "host", "spec": "host_case.triel", "entries": entries}


def pair_of(*monitors, composite=()):
    """The element of --actions for agent pay, with these monitors."""
    return {"subject": "agent", "action": "pay", "monitors": list(monitors),
            "monitor_actions": {str(m): f"pay(x{m})" for m in monitors},
            "composite_prohibitions": list(composite)}


def last_line(entry_, *decisions, **fields):
    """The LAST line of a report; decisions are (term, decision)."""
    d = {"line": "LAST", "entry": entry_,
         "decisions": [{"term": k, "decision": x} for k, x in decisions]}
    d.update(fields)
    return d


def allow(*terms):
    return [(k, "ALLOW") for k in terms]


def report(*lines):
    return json.dumps([{"line": "TERM", "term": 1, "kind": "MUST_NOT"},
                       {"line": "MONITOR", "term": 1}] + list(lines))


def full(n=3, *terms):
    """The full answer for a trace of n entries and the monitors terms."""
    return report(last_line(n - 1, *allow(*(terms or (1, 2)))))


def missing(m):
    return f"monitor TERM {m} did not decide on the action: arguments not matched " \
           f"(its action is pay(x{m}))"


def extra(terms):
    return f"the LAST line names TERM {terms}, which --actions does not give for this action"


def judged(code, out, n=3, pair=None, err="", timeout=10):
    r = th.judge(code, out, err, trace_of(n), pair, timeout)
    assert isinstance(r, list) and all(isinstance(x, str) and x for x in r), r
    return r


def test_judge_allows_the_full_answer_on_traces_of_any_length():
    for n in (2, 3, 9, 40, 1000):
        for terms in ((1,), (1, 2), (725,), (3, 21, 10 ** 9)):
            assert judged(0, full(n, *terms), n, pair_of(*terms)) == [], (n, terms)
    # the order of the decisions, other lines and other keys do not matter
    out = json.dumps([{"line": "LAST", "entry": 8, "note": "x",
                       "decisions": [{"term": 21, "decision": "ALLOW", "x": 1},
                                     {"term": 3, "decision": "ALLOW"}]},
                      {"line": "MONITOR", "term": 3}])
    assert judged(0, out, 9, pair_of(3, 21)) == []


def test_judge_holds_on_every_exit_code_but_0_whatever_the_report():
    p = pair_of(1, 2)
    for code, reason in [
            (1, "triel check exit 1: the check itself failed: no message"),
            (5, "triel check exit 5: NO DECISION: no monitor decides this action"),
            (6, "triel check exit 6: a code that --last never gives"),
            (7, "triel check exit 7"), (8, "triel check exit 8"), (9, "triel check exit 9"),
            (127, "triel check exit 127"), (255, "triel check exit 255"),
            (256, "triel check exit 256"), (512, "triel check exit 512"),
            (10 ** 6, f"triel check exit {10 ** 6}"), (-1, "triel check exit -1"),
            (-9, "triel check exit -9"), (-15, "triel check exit -15"),
            (-24, "triel check exit -24"), (-64, "triel check exit -64"),
            (-10 ** 6, f"triel check exit {-10 ** 6}")]:
        for out in (full(), "", "not JSON", report(last_line(2, *allow(1, 2)), last_line(2))):
            assert judged(code, out, pair=p) == [reason], (code, out)
    # exit 1: the last line of the standard error
    assert judged(1, full(), pair=p, err="Traceback\n  boom\nValueError: bad\n\n") == [
        "triel check exit 1: the check itself failed: ValueError: bad"]
    assert judged(1, "", pair=p, err=" \n\t\n") == [
        "triel check exit 1: the check itself failed: no message"]
    # exit 2: the constructs of the REJECTED line; those that are not text are left out
    r2 = "triel check exit 2: REJECTED: the translator rejects the specification"
    for out, reason in [
            (report({"line": "REJECTED", "constructs": ["LET"]}), r2 + ": LET"),
            (report({"line": "REJECTED", "constructs": ["LET", "AND"]}), r2 + ": LET, AND"),
            (report({"line": "REJECTED", "constructs": ["LET", 1, None, {"a": 1}]}), r2 + ": LET"),
            (report({"line": "REJECTED", "constructs": "LET"}), r2),
            (report({"line": "REJECTED"}), r2), ("", r2), ("[1, null]", r2)]:
        assert judged(2, out, pair=p) == [reason], out
    # exit 3: the monitors that block
    r3 = "triel check exit 3: BLOCK"
    for out, reason in [
            (report(last_line(2, (1, "BLOCK"))), r3 + ": monitor TERM 1 blocks the action"),
            (report(last_line(2, (1, "BLOCK"), (2, "BLOCK"))),
             r3 + ": monitor TERM 1 blocks the action, monitor TERM 2 blocks the action"),
            (report(last_line(2, (1, "ALLOW"), (725, "BLOCK"))),
             r3 + ": monitor TERM 725 blocks the action"),
            (report(last_line(2, decisions=[{"decision": "BLOCK"}, "BLOCK", 7])),
             r3 + ": monitor TERM None blocks the action"),
            (report(last_line(2, decisions=5)), r3 + ": "),
            (report(last_line(2, decisions=True)), r3 + ": "),
            (report(last_line(2, decisions=None)), r3 + ": "),
            (report({"line": "MONITOR"}), r3), ("", r3), ("{", r3), ('{"line": "LAST"}', r3)]:
        assert judged(3, out, pair=p) == [reason], out
    # exit 4: the line by which the evaluator rejects the trace
    r4 = "triel check exit 4: the evaluator rejects the trace the host built"
    for line, reason in [
            ({"line": "TIME ORDER REJECTED", "entry": 2}, r4 + ": TIME ORDER REJECTED ENTRY 2"),
            ({"line": "TYPES", "result": "ILL-TYPED", "entry": 1, "factor": "f"},
             r4 + ": TYPES ILL-TYPED ENTRY 1 FACTOR f"),
            ({"line": "ACTIVATION", "result": "REJECTED"}, r4 + ": ACTIVATION REJECTED"),
            ({"line": "BLOCK", "result": "REJECTED"}, r4 + ": BLOCK REJECTED"),
            ({"line": "MONITOR"}, r4)]:
        assert judged(4, report(line), pair=p) == [reason], line
    assert judged(4, "", pair=p) == [r4]


def test_judge_holds_on_a_timeout_of_any_length():
    for timeout in (1, 10, 15, 35, 3600, 86400, 10 ** 5):
        for out in (full(), ""):
            assert judged(None, out, pair=pair_of(1, 2), timeout=timeout) == [
                f"the check did not answer within {timeout} s"]
    # the timeout alone, also with composite prohibitions
    assert judged(None, full(), pair=pair_of(1, 2, composite=[4]), timeout=7) == [
        "the check did not answer within 7 s"]


def test_judge_exit_0_without_a_report_that_can_be_read():
    p = pair_of(1, 2)
    for out, reason in [
            ("", "it printed no report"), ("  \n", "it printed no report"),
            ("LAST ENTRY 2 : MONITOR 1 ALLOW", "its report cannot be read"),
            (full()[:-7], "its report cannot be read"), ("null", "its report cannot be read"),
            (" null\n", "its report cannot be read"), ("[", "its report cannot be read"),
            ("true", "its report is not a list of lines"),
            ("false", "its report is not a list of lines"),
            ("0", "its report is not a list of lines"), ("1", "its report is not a list of lines"),
            ('"ALLOW"', "its report is not a list of lines"),
            ("{}", "its report is not a list of lines"),
            (json.dumps(last_line(2, *allow(1, 2))), "its report is not a list of lines"),
            (json.dumps({"lines": [last_line(2, *allow(1, 2))]}),
             "its report is not a list of lines"),
            ("[]", "the report has no LAST line"),
            (json.dumps(["LAST"]), "the report has no LAST line"),
            (json.dumps([["LAST", 2]]), "the report has no LAST line"),
            (report({"line": "MONITOR"}), "the report has no LAST line"),
            (report({"line": "last", "entry": 2, "decisions": []}), "the report has no LAST line")]:
        assert judged(0, out, pair=p) == [C0 + reason], out


def test_judge_deep_nesting_is_a_reason_not_an_exception():
    p = pair_of(1, 2)
    # none of them is JSON, however deep a reader of JSON may go
    for out in ("[" * 100000, "[" * 100000 + "]" * 99999, '{"a": ' * 100000,
                "[" * 50000 + json.dumps(last_line(2, *allow(1, 2))) + "]" * 50001):
        assert judged(0, out, pair=p) == [C0 + "its report cannot be read"]
        assert judged(3, out, pair=p) == ["triel check exit 3: BLOCK"]
        assert judged(2, out, pair=p) == [
            "triel check exit 2: REJECTED: the translator rejects the specification"]
        assert judged(4, out, pair=p) == [
            "triel check exit 4: the evaluator rejects the trace the host built"]
        assert judged(0, out, pair=pair_of(1, 2, composite=[4])) == [
            C0 + "its report cannot be read",
            "the action is named in a prohibition inside the composite term TERM 4, which no "
            "monitor decides"]


def test_judge_needs_exactly_one_last_line():
    p = pair_of(1, 2)
    good, early = last_line(2, *allow(1, 2)), last_line(1, *allow(1, 2))
    for lines, k in [((early, good), 2), ((good, early), 2), ((good, good), 2),
                     ((good, {"line": "MONITOR"}, good, good), 3)]:
        assert judged(0, report(*lines), pair=p) == [C0 + f"the report has {k} LAST lines"]


def test_judge_the_last_line_is_for_the_last_entry_of_the_trace():
    def holds(entry_, n):
        return [C0 + f"the LAST line is for entry {entry_}, not for the last entry {n - 1}"]

    for entry_, n in [(1, 3), (3, 3), (0, 2), (2, 2), (3, 9), (7, 9), (9, 9), (39, 40), (40, 40),
                      (0, 40), (5, 1000), (999, 1000), (1000, 1000), (5, 10 ** 5)]:
        out = report(last_line(entry_, *allow(1)))
        if entry_ == n - 1:
            assert judged(0, out, n, pair_of(1)) == []
        else:
            assert judged(0, out, n, pair_of(1)) == holds(entry_, n), (entry_, n)


def test_judge_the_entry_is_an_integer_of_json():
    for entry_, n, shown in [(True, 2, "True"), (False, 1, "False"), (2.0, 3, "2.0"),
                             (1.0, 2, "1.0"), ("2", 3, "2"), (None, 3, "None"),
                             ([2], 3, "[2]"), ({"n": 2}, 3, "{'n': 2}")]:
        out = report(last_line(entry_, *allow(1)))
        assert judged(0, out, n, pair_of(1)) == [
            C0 + f"the LAST line is for entry {shown}, not for the last entry {n - 1}"], entry_
    assert judged(0, report({"line": "LAST", "decisions": []}), pair=pair_of(1)) == [
        C0 + "the LAST line is for entry None, not for the last entry 2"]


def test_judge_every_decision_is_exactly_allow():
    for bad in ("ALLOW ", " ALLOW", "ALLOW\n", "\tALLOW", "ALLOW\r", "ALLOW\u00a0", "NOT ALLOW",
                "ALLOWED", "allow", "Allow", "BLOCK", "NO DECISION", "", None, True, 1, ["ALLOW"]):
        for decisions in ([(1, bad), (2, "ALLOW")], [(1, "ALLOW"), (2, bad)], [(1, bad), (2, bad)]):
            out = report(last_line(2, *decisions))
            assert judged(0, out, pair=pair_of(1, 2)) == [
                C0 + "a decision of the LAST line is not ALLOW"], (bad, decisions)
        assert judged(0, report(last_line(2, (1, bad))), pair=pair_of(1)) == [
            C0 + "a decision of the LAST line is not ALLOW"], bad
    out = report(last_line(2, decisions=[{"term": 1}, {"term": 2, "decision": "ALLOW"}]))
    assert judged(0, out, pair=pair_of(1, 2)) == [C0 + "a decision of the LAST line is not ALLOW"]


def test_judge_no_decision_is_no_answer():
    no = C0 + "no monitor decided on the action"
    assert judged(0, report(last_line(2)), pair=pair_of()) == [no]
    assert judged(0, report(last_line(2)), pair=None) == [no]
    assert judged(0, report(last_line(2)), pair=pair_of(1, 21)) == [no, missing(1), missing(21)]
    assert judged(0, report(last_line(2)), pair=pair_of(composite=[4])) == [
        no, "the action is named in a prohibition inside the composite term TERM 4, which no "
        "monitor decides"]


def test_judge_decisions_that_cannot_be_read():
    unread = C0 + "the decisions of the LAST line cannot be read"
    cases = [
        ({"line": "LAST", "entry": 2}, ()), (last_line(2, decisions=None), ()),
        (last_line(2, decisions={"term": 1, "decision": "ALLOW"}), (1,)),
        (last_line(2, decisions=5), (1,)), (last_line(2, decisions="ALLOW"), (1,)),
        (last_line(2, decisions=["ALLOW", {"term": 2, "decision": "ALLOW"}]), (2,)),
        (last_line(2, decisions=[None]), ()),
        (last_line(2, decisions=[{"decision": "ALLOW"}]), ()),
        (last_line(2, decisions=[{"term": 1, "decision": "ALLOW"}, {"decision": "ALLOW"}]), (1,)),
        (last_line(2, (True, "ALLOW")), (1,)), (last_line(2, (1.0, "ALLOW")), (1,)),
        (last_line(2, ("1", "ALLOW")), (1,)), (last_line(2, (None, "ALLOW")), ()),
        (last_line(2, (True, "ALLOW"), (2, "ALLOW")), (1, 2)),
        (last_line(2, (1, "ALLOW"), (2.0, "ALLOW")), (1, 2)),
        (last_line(2, (1, "ALLOW"), (False, "ALLOW")), (1,))]
    for line, monitors in cases:
        assert judged(0, report(line), pair=pair_of(*monitors)) == [unread] + [
            missing(m) for m in monitors], line


def test_judge_the_monitors_that_decide_are_those_of_the_pair():
    out12 = report(last_line(2, *allow(1, 2)))
    for out, monitors, reasons in [
            (out12, (1, 2, 3), [missing(3)]),
            (out12, (1, 2, 21), [missing(21)]),
            (out12, (1, 2, 10 ** 6), [missing(10 ** 6)]),
            (report(last_line(2, *allow(1))), (1, 2, 3), [missing(2), missing(3)]),
            (report(last_line(2, *allow(1, 1))), (1, 2), [missing(2)]),
            (report(last_line(2, *allow(725))), (21,), [missing(21), extra([725])]),
            (out12, (1,), [extra([2])]),
            (report(last_line(2, *allow(1, 725))), (1,), [extra([725])]),
            (report(last_line(2, *allow(1, 10 ** 9, 30))), (1,), [extra([30, 10 ** 9])]),
            (out12, (), [extra([1, 2])]),
            (report(last_line(2, *allow(725))), (), [extra([725])])]:
        assert judged(0, out, pair=pair_of(*monitors)) == reasons, (out, monitors)
    # without an element of --actions for the action no monitor decides it
    assert judged(0, out12, pair=None) == [extra([1, 2])]
    assert judged(0, report(last_line(2, *allow(725))), pair=None) == [extra([725])]


def test_judge_composite_prohibitions_hold_on_any_code():
    def comp(*ks):
        return ("the action is named in a prohibition inside the composite term "
                + ", ".join(f"TERM {k}" for k in ks) + ", which no monitor decides")

    for ks in ([4], [5], [3, 700], [10 ** 6]):
        p = pair_of(1, 2, composite=ks)
        assert judged(0, full(), pair=p) == [comp(*ks)]
        assert judged(3, report(last_line(2, (1, "BLOCK"))), pair=p) == [
            "triel check exit 3: BLOCK: monitor TERM 1 blocks the action", comp(*ks)]
        assert judged(5, full(), pair=p) == [
            "triel check exit 5: NO DECISION: no monitor decides this action", comp(*ks)]
        assert judged(-9, full(), pair=p) == ["triel check exit -9", comp(*ks)]
        assert judged(0, "", pair=p) == [C0 + "it printed no report", comp(*ks)]
        assert judged(0, report(last_line(2, *allow(1))), pair=p) == [missing(2), comp(*ks)]
        assert judged(0, full(), pair=pair_of(composite=ks)) == [extra([1, 2]), comp(*ks)]


# --- D: one action at a time -----------------------------------------------------
#
# decide holds the action on a history out of turn (out_of_turn); decide_next,
# admit and settle hold every action while an allowed one waits for its
# outcome. These tests call decide, but not the evaluator; any executable at
# TRIEL_EVALUATOR will do:
#
#     TRIEL_EVALUATOR=/bin/true python3 -m pytest -q parser/test_host.py -k turn

H0 = seconds(ACT)
F_DATA = {"f": {"bool": False}}


def done(d, e, subject="agent", action="pay", **more):
    """A record of the history, decided d and executed e seconds after ACT."""
    r = {"subject": subject, "action": action, "decided": th.exact(H0 + Decimal(str(d))),
         "executed": th.exact(H0 + Decimal(str(e))), "data": F_DATA}
    r.update(more)
    return r


def late(i, k, a="agent pay", b="agent pay"):
    return (f"the history is out of turn: record {i} ({a}) was executed after record {k} "
            f"({b}) was decided")


GATE_FIELDS = {"tool_name": "mcp__payments__pay", "tool_input": {"to": "acme"}}

IN_TURN = {
    "empty": [],
    "one, executed late": [done(10, 600)],
    "two": [done(10, 12), done(20, 21)],
    "the list reversed": [done(20, 21), done(10, 12)],
    "the list not in the order of the decisions": [done(30, 31), done(10, 12), done(20, 21),
                                                   done(40, 40)],
    "executed at the very time of the next decision": [done(10, 20), done(20, 25)],
    "one second by the exact times: executed .4, next decided .6": [done(10, "10.4"),
                                                                     done("10.6", 11)],
    "executed before decided": [done(10, 5), done(12, 12)],
    "other subjects and actions": [done(10, 11), done(12, 13, "supplier", "ship"),
                                   done(14, 15, "agent", "convert")],
    "equal decisions, one executed at once": [done(10, 10), done(10, 12)],
    "equal decisions, one executed at once, the list reversed": [done(10, 12), done(10, 10)],
    "records with the fields of the gate": [done(10, 11, tool_use_id="t1", **GATE_FIELDS),
                                            done(12, 13, tool_use_id="t2", **GATE_FIELDS)],
    "fractions of a second": [done("10.000001", "10.000002"), done("10.000002", "10.5")],
    "a thousand": [done(10 * k, 10 * k + 5) for k in range(1000)],
}

OUT_OF_TURN = {
    "16 against 10: decided at +10 and +15, executed at +20 and +16": (
        [done(10, 20), done(15, 16)], late(0, 1)),
    "the same, the list reversed": ([done(15, 16), done(10, 20)], late(1, 0)),
    "one second by the exact times: executed .7, next decided .5": (
        [done(10, "10.7"), done("10.5", 11)], late(0, 1)),
    "another subject and another action": (
        [done(10, 20), done(15, 15, "supplier", "ship")], late(0, 1, "agent pay", "supplier ship")),
    "another action of the same subject, the list reversed": (
        [done(12, 13, "agent", "convert"), done(10, 20)], late(1, 0, "agent pay", "agent convert")),
    "the list shuffled": ([done(50, 51), done(10, 30), done(20, 21)], late(1, 2)),
    "equal decisions, both executed later": ([done(10, 11), done(10, 12)], late(0, 1)),
    "executed before the next decision is executed, but after it is decided": (
        [done(10, 14), done(12, 20)], late(0, 1)),
    "a late record in the middle of the list": (
        [done(10, 11), done(20, 21), done(30, 45), done(40, 41), done(50, 51)], late(2, 3)),
    "records with the fields of the gate": (
        [done(10, 30, tool_use_id="t1", **GATE_FIELDS),
         done(12, 13, tool_use_id="t2", **GATE_FIELDS)], late(0, 1)),
    "fractions of a second": ([done("10.000001", "10.000003"), done("10.000002", "10.5")],
                              late(0, 1)),
    "a thousand, the last two out of turn": (
        [done(10 * k, 10 * k + 5) for k in range(998)] + [done(9980, 9995), done(9990, 9991)],
        late(998, 999)),
}


@pytest.mark.parametrize("name", sorted(IN_TURN))
def test_turn_a_history_in_turn_has_no_reason(name):
    assert th.out_of_turn(IN_TURN[name]) == []


@pytest.mark.parametrize("name", sorted(OUT_OF_TURN))
def test_turn_a_history_out_of_turn_has_one_reason(name):
    history, reason = OUT_OF_TURN[name]
    assert th.out_of_turn(history) == [reason]


def test_turn_whether_a_history_is_out_of_turn_does_not_depend_on_the_order_of_the_list():
    import itertools
    for history, held in [([done(10, 20), done(15, 16), done(30, 31)], True),
                          ([done(10, 12), done(20, 21), done(30, 31), done(30, 30)], False),
                          ([done(10, 10), done(10, 12), done(12, 13)], False),
                          ([done(10, "10.7"), done("10.5", 11), done(20, 21)], True)]:
        for order in itertools.permutations(history):
            assert (th.out_of_turn(list(order)) != []) == held, order


SEQ_SPEC = spec_text("agent MUST_NOT pay WHEN DEFAULT(f, false)",
                     "f : Boolean METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK")


@functools.lru_cache(maxsize=None)
def seq_factors():
    return th.spec_factors(SEQ_SPEC)


def test_turn_decide_holds_a_history_out_of_turn_and_keeps_the_reading():
    factors = seq_factors()
    act, store, _ = th.activation(factors, {"f": NO_NEW_READING}, H0)
    reading = {"f": Reading(False, H0 + 90)}
    in_turn, out = [done(10, 12), done(15, 16)], [done(10, 20), done(15, 16)]
    trace, store1, reasons, data = th.decide(factors, "host_case.triel", act, in_turn, store,
                                             reading, "agent", "pay", H0 + 100)
    assert trace is not None and reasons == [] and data == F_DATA
    assert store1["f"]["accepted"] == [[th.exact(H0 + 90), {"bool": False}]]
    assert th.decide(factors, "host_case.triel", act, out, store, reading, "agent", "pay",
                     H0 + 100) == (None, store1, [late(0, 1)], data)
    # the reasons of decide stay, and the reason of the history comes last
    wrong = {"f": Reading(False, H0 + 90), "g": 1}
    _, store2, reasons2, data2 = th.decide(factors, "host_case.triel", act, in_turn, store,
                                           wrong, "agent", "pay", H0 + 100)
    assert reasons2 != []
    assert th.decide(factors, "host_case.triel", act, out, store, wrong, "agent", "pay",
                     H0 + 100) == (None, store2, reasons2 + [late(0, 1)], data2)


WAITS = "waits for the outcome of the allowed action {}: the host settles it first"
STALE = "the ticket was decided before the outcome of an earlier action was settled: decide again"
NOT_WAITING = "no allowed action waits for its outcome"
NOT_THIS = "the outcome is not of the action that waits"


def early(k, a="agent pay"):
    return f"the host clock is earlier than the execution of record {k} ({a}): decide again later"


class Seq:
    """A host that decides one action at a time: decide_next, admit with the
    answer of triel check, settle with the outcome. It keeps seq, the store and
    the history between the calls; json=True passes them, and the tickets,
    through JSON at every step, as a host that restarts."""

    def __init__(self, json_=False):
        self.factors = seq_factors()
        self.activation, self.store, _ = th.activation(self.factors, {"f": NO_NEW_READING}, H0)
        self.seq, self.history, self.json = {}, [], json_

    def again(self, x):
        return json.loads(json.dumps(x)) if self.json else x

    def next(self, s, subject="agent", action="pay", answers=None):
        """(ticket or None, reasons) of decide_next at ACT + s seconds."""
        ticket, self.store, reasons = th.decide_next(
            self.again(self.seq), self.factors, "host_case.triel", self.activation,
            self.again(self.history), self.again(self.store), answers or {"f": NO_NEW_READING},
            subject, action, H0 + Decimal(str(s)))
        return self.again(ticket), reasons

    def admit(self, ticket, code=0, out=None, err=""):
        if out is None:
            out = full(len(ticket["trace"]["entries"]))
        reasons, self.seq = th.admit(self.again(self.seq), self.again(ticket), code, out, err,
                                     pair_of(1, 2), 10)
        return reasons

    def settle(self, ticket, executed):
        self.seq, self.history = th.settle(self.again(self.seq), self.again(self.history),
                                           self.again(ticket), executed)


def pending(ticket):
    return {k: ticket[k] for k in ("subject", "action", "decided", "data")}


def test_turn_an_allowed_action_holds_every_action_until_its_outcome():
    host = Seq()
    t1, reasons = host.next("10.25")
    assert reasons == [] and t1["decided"] == th.exact(H0 + Decimal("10.25"))
    assert (t1["subject"], t1["action"], t1["turn"], t1["data"]) == ("agent", "pay", 0, {})
    assert t1["trace"]["entries"][-1]["time"] == "2026-11-13T09:00:11Z"
    assert host.admit(t1) == []
    assert host.seq == {"pending": pending(t1), "turn": 0}
    for subject, action in (("agent", "pay"), ("agent", "convert"), ("supplier", "ship")):
        assert host.next(15, subject, action) == (None, [WAITS.format("agent pay")])
    # a second admit while it waits is held, and the record of the sequence stays
    seq = json.loads(json.dumps(host.seq))
    assert host.admit(t1) == [WAITS.format("agent pay")] and host.seq == seq
    host.settle(t1, H0 + 20)
    assert host.seq == {"pending": None, "turn": 1}
    t2, reasons = host.next(21, "supplier", "ship")
    assert reasons == [] and t2["turn"] == 1
    assert host.admit(t2) == []
    assert host.next(22) == (None, [WAITS.format("supplier ship")])


def test_turn_a_reading_that_comes_while_an_action_waits_is_kept():
    host = Seq()
    t1, _ = host.next(10)
    assert host.admit(t1) == []
    ticket, reasons = host.next(15, answers={"f": Reading(True, H0 + 14)})
    assert (ticket, reasons) == (None, [WAITS.format("agent pay")])
    assert host.store["f"]["accepted"] == [[th.exact(H0 + 14), {"bool": True}]]
    host.settle(t1, H0 + 16)
    t2, reasons = host.next(20)
    assert reasons == [] and t2["data"] == {"f": {"bool": True}}


def test_turn_an_action_held_by_judge_leaves_nothing_waiting():
    host = Seq()
    t1, _ = host.next(10)
    n = len(t1["trace"]["entries"])
    two = report(last_line(n - 1, *allow(1, 2)), last_line(n - 1, *allow(1, 2)))
    for code, out, reason in [
            (3, report(last_line(n - 1, (1, "BLOCK"))),
             "triel check exit 3: BLOCK: monitor TERM 1 blocks the action"),
            (None, full(n), "the check did not answer within 10 s"),
            (0, two, "triel check exit 0, but the report has 2 LAST lines")]:
        assert host.admit(t1, code, out) == [reason]
        assert host.seq == {}
    t2, reasons = host.next(11)
    assert reasons == [] and host.admit(t2) == []


def test_turn_a_ticket_decided_before_the_outcome_of_an_earlier_action_is_held():
    for executed in (H0 + 12, None):
        host = Seq()
        ta, _ = host.next(10)
        tb, _ = host.next(11, "supplier", "ship")  # decided while nothing waits
        assert ta["turn"] == tb["turn"] == 0
        assert host.admit(ta) == []
        host.settle(ta, executed)
        assert host.admit(tb) == [STALE] and host.seq == {"pending": None, "turn": 1}
        tc, reasons = host.next(13, "supplier", "ship")
        assert reasons == [] and tc["turn"] == 1 and host.admit(tc) == []
        # while tc waits, tb is held for both reasons, waiting first
        assert host.admit(tb) == [WAITS.format("supplier ship"), STALE]
        assert host.seq == {"pending": pending(tc), "turn": 1}


def test_turn_the_host_clock_earlier_than_an_execution_holds():
    host = Seq()
    t1, _ = host.next(10)
    host.admit(t1)
    host.settle(t1, H0 + 30)  # executed ahead of the host clock
    for s in (20, "29.5", "29.999999"):
        assert host.next(s) == (None, [early(0)])
    for s in (30, "30.25"):
        ticket, reasons = host.next(s)
        assert reasons == [] and ticket is not None
    # executed before it was decided: the clock is compared with the decision
    host = Seq()
    t1, _ = host.next(40)
    host.admit(t1)
    host.settle(t1, H0 + 35)
    assert host.history[0]["executed"] == th.exact(H0 + 35)
    assert host.next(39) == (None, [early(0)])
    assert host.next(40)[1] == []
    # one reason, for the first record of the list; with a waiting action, both, waiting first
    host = Seq()
    t1, _ = host.next(10)
    host.admit(t1)
    host.settle(t1, H0 + 100)
    t2, _ = host.next(100, "supplier", "ship")
    host.admit(t2)
    host.settle(t2, H0 + 120)
    assert host.next(90) == (None, [early(0)])
    assert host.next(110) == (None, [early(1, "supplier ship")])
    t3, _ = host.next(130)
    assert host.admit(t3) == []
    assert host.next(90) == (None, [WAITS.format("agent pay"), early(0)])


def test_turn_settle_records_an_executed_action_and_counts_every_turn():
    host = Seq()
    t1, _ = host.next(10)
    host.admit(t1)
    given = host.history
    host.settle(t1, H0 + 20)
    assert given == [] and host.seq == {"pending": None, "turn": 1}
    assert host.history == [{"subject": "agent", "action": "pay", "decided": th.exact(H0 + 10),
                             "executed": th.exact(H0 + 20), "data": {}}]
    t2, _ = host.next(21, "agent", "convert")
    host.admit(t2)
    given = host.history
    host.settle(t2, None)  # not executed: never in the history, but the turn counts
    assert host.history == given and len(given) == 1 and host.seq == {"pending": None, "turn": 2}
    t3, reasons = host.next(22)
    assert reasons == [] and t3["turn"] == 2


def test_turn_settle_takes_a_time_of_execution_in_every_form():
    host = Seq()
    forms = [(H0 + 15, H0 + 15),
             ("2026-11-13T09:00:25.25Z", H0 + Decimal("25.25")),
             (int(H0) + 35, H0 + 35),
             (str(H0 + 45), H0 + 45),
             (datetime(2026, 11, 13, 9, 0, 55, 500000, tzinfo=timezone.utc), H0 + Decimal("55.5")),
             (datetime.fromisoformat("2026-11-13T12:01:05+03:00"), H0 + 65),
             (H0 + 68, H0 + 68)]  # before the decision at +70: kept as it is
    for k, (executed, exact) in enumerate(forms):
        ticket, reasons = host.next(10 * k + 10)
        assert reasons == [] and host.admit(ticket) == []
        host.settle(ticket, executed)
        assert host.history[-1]["executed"] == th.exact(exact), executed
        assert host.history[-1]["decided"] == th.exact(H0 + 10 * k + 10)
    assert len(host.history) == len(forms) and host.seq == {"pending": None, "turn": len(forms)}
    assert th.out_of_turn(host.history) == []


def test_turn_settle_refuses_what_it_cannot_read():
    host = Seq()
    t1, _ = host.next(10)
    host.admit(t1)
    seq = host.seq
    for executed, why in [("yesterday", "not a time: 'yesterday'"),
                          (1794560441.5, "not a time: 1794560441.5"),
                          ("2026-11-13T09:00:41", "not a time: '2026-11-13T09:00:41'"),
                          (datetime(2026, 11, 13, 9, 0, 41),
                           "a time without a time zone: datetime.datetime(2026, 11, 13, 9, 0, 41)")]:
        with pytest.raises(th.HostError) as e:
            host.settle(t1, executed)
        assert str(e.value) == f"the time of execution: {why}"
        assert host.seq == seq and host.history == []
    # without an action that waits: at the start, after an outcome, and an outcome given twice
    for s in ({}, {"pending": None, "turn": 3}):
        with pytest.raises(th.HostError) as e:
            th.settle(s, [], t1, H0 + 12)
        assert str(e.value) == NOT_WAITING
    host.settle(t1, H0 + 12)
    with pytest.raises(th.HostError) as e:
        host.settle(t1, H0 + 12)
    assert str(e.value) == NOT_WAITING
    assert host.seq == {"pending": None, "turn": 1} and len(host.history) == 1


def test_turn_settle_takes_only_the_outcome_of_the_action_that_waits():
    host = Seq()
    te, _ = host.next(400)
    host.admit(te)
    host.settle(te, None)
    tf, _ = host.next(400)  # the same subject, action and time of decision, a later turn
    tg, _ = host.next(400, "supplier", "ship")  # another action decided at the same time
    assert tf["decided"] == te["decided"] == tg["decided"] and tf["turn"] == tg["turn"] == 1
    assert host.admit(tf) == []
    seq = host.seq
    for ticket in (te, tg):
        with pytest.raises(th.HostError) as e:
            host.settle(ticket, H0 + 401)
        assert str(e.value) == NOT_THIS
        assert host.seq == seq and host.history == []
    host.settle(tf, H0 + 401)
    assert host.history == [{"subject": "agent", "action": "pay", "decided": th.exact(H0 + 400),
                             "executed": th.exact(H0 + 401), "data": {}}]


def test_turn_a_host_that_restarts_keeps_the_same_sequence():
    def run(host):
        out = []
        t1, r = host.next(10)
        out += [r, host.admit(t1), host.next(11)]
        host.settle(t1, H0 + 12)
        t2, r = host.next(13, "supplier", "ship")
        out += [r, host.admit(t2), host.next(14, answers={"f": Reading(True, H0 + 14)})]
        host.settle(t2, None)
        t3, r = host.next(15)
        out += [r, t3["data"], t3["turn"], host.admit(t3)]
        host.settle(t3, "2026-11-13T09:00:16.5Z")
        out += [host.next(16), host.seq, host.history, host.store]
        return json.loads(json.dumps(out))

    assert run(Seq(json_=True)) == run(Seq())


# --- spec_factors and hidden characters (formal/core/CORE.md, section 10.6) ------
#
# The hidden characters are written as chr() of their code points.

def test_spec_factors_reads_one_byte_order_mark_and_cr_lf():
    plain = seq_factors()
    assert th.spec_factors(chr(0xFEFF) + SEQ_SPEC) == plain
    assert th.spec_factors(SEQ_SPEC.replace("\n", "\r\n")) == plain
    assert th.spec_factors(chr(0xFEFF) + SEQ_SPEC.replace("\n", "\r\n")) == plain


@pytest.mark.parametrize("source, cp", [
    (SEQ_SPEC.replace("SUBJECTS {\n", "SUBJECTS {\r"), 0x000D),
    (SEQ_SPEC.replace("SUBJECTS {\n", "SUBJECTS {\r\r\n"), 0x000D),
    ("-- a note" + chr(0x202E) + "\n" + SEQ_SPEC, 0x202E),
    ("{- a block" + chr(0x2066) + " -}\n" + SEQ_SPEC, 0x2066),
    (chr(0xFEFF) * 2 + SEQ_SPEC, 0xFEFF),
    (SEQ_SPEC + chr(0xFEFF), 0xFEFF),
    (spec_text('agent MUST_NOT pay("x' + "\\u" + '200By") WHEN DEFAULT(f, false)', "f : Boolean METADATA"),
     0x200B),
], ids=["a CR alone", "a CR before CR LF", "U+202E in a -- comment", "U+2066 in a {- -} comment",
        "a second byte order mark", "U+FEFF at the end", "U+200B by an escape in an action argument"])
def test_spec_factors_rejects_a_hidden_character(source, cp):
    with pytest.raises(th.HostError) as e:
        th.spec_factors(source)
    assert str(e.value) == f"the translator rejects the specification: REJECTED: hidden character U+{cp:04X}"
