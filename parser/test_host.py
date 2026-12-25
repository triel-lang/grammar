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
    # entry at its decision and its act at its execution, never before its decision.
    # stage 2.6e, second part: every entry of the history is at its exact time rounded
    # down (it was rounded up: 09:10:01, 09:25:08), so that the trace keeps the order of
    # the exact times; the decision is still at T, the host clock rounded up.
    host.executed("2026-11-13T09:10:00.2Z", "2026-11-13T09:10:00.5Z")
    code, lines, trace = host.decide({"limit": 5}, "2026-11-13T09:20:00Z")
    assert code == 3 and lines[-1] == "LAST ENTRY 4 : MONITOR 1 BLOCK"
    e = trace["entries"]
    assert [(x["time"], x["event"]["kind"]) for x in e[1:3]] == [
        ("2026-11-13T09:10:00Z", "tick"), ("2026-11-13T09:10:00Z", "act")]
    host.executed("2026-11-13T09:20:00Z", "2026-11-13T09:25:07.1Z")
    code, lines, trace = host.decide({"limit": 20}, "2026-11-13T09:30:00Z")
    # executed in a later second than its decision: a second tick right before the act
    assert [(x["time"], x["event"]["kind"]) for x in trace["entries"][3:6]] == [
        ("2026-11-13T09:20:00Z", "tick"), ("2026-11-13T09:25:07Z", "tick"), ("2026-11-13T09:25:07Z", "act")]
    assert trace["entries"][4]["data"] == trace["entries"][5]["data"]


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
        ("2026-11-13T09:10:00Z", "tick"), ("2026-11-13T09:40:00Z", "tick"), ("2026-11-13T09:40:00Z", "act"),
        ("2026-11-13T09:45:00Z", "tick"), ("2026-11-13T09:45:01Z", "tick"), ("2026-11-13T09:45:01Z", "act"),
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


def test_a_reading_stale_by_its_exact_time_only_has_a_warning(tmp_path, capsys):
    """The library leaves out a reading that is stale by its exact time. Where the whole seconds of
    the trace show it fresh, triel check answers as before, with a warning (R12): an arrival that
    stands after a tick of the same second is MAX_AGE old, one second less when the decision stands
    at the host clock rounded down, before a new period; a reading older than the activation stands
    at the activation when the specification has a block DERIVED. No such trace is refused."""
    def last(k, derived, first, before, now, max_age=60):
        spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN 100 < DEFAULT(price, 0)" + (" OR 5 < c" if derived else ""),
                          f"price : Integer METADATA MAX_AGE {max_age} SECONDS ON_STALE BLOCK", f"left_out_{k}")
        if derived:
            text = spec.read_text(encoding="utf-8").replace("INVARIANTS", f"DERIVED {{ c := {derived} }}\n\nINVARIANTS")
            spec.write_text(text, encoding="utf-8")
        host = Host(tmp_path, spec, {"price": first}, at="2026-11-13T09:00:00.1Z")
        if before is not None:
            ticket, host.store, reasons = th.decide_next({"turn": 0}, host.factors, str(spec), host.activation, [],
                                                         host.store, {"price": NO_NEW_READING}, "agent", "pay", t(before))
            assert reasons == []
            host.history.append({"subject": "agent", "action": "pay", "decided": ticket["decided"],
                                 "executed": ticket["decided"], "data": ticket["data"], "placed": ticket["placed"]})
        answer = NO_NEW_READING if before is None else Reading(500, before.replace(".3Z", ".9Z"))
        code, lines, trace = host.decide({"price": answer}, now)
        e = trace["entries"]
        k = max(i for i, x in enumerate(e) if x["event"]["kind"] == "arrive")
        assert e[k]["data"] == {"price": {"int": 500}} and e[-1]["data"] == {}
        assert capsys.readouterr().err == (
            f"{tmp_path / f'trace{host.n}.json'}: warning: entry {len(e) - 1}: price has no value, but its last "
            f"arrival, entry {k}, has one that is still fresh\n")
        return code, lines[-1].split()[-1], t(e[-1]["time"]) - t(e[k]["time"])
    day, minute = "COUNT ON agent pay WITHIN 1 DAY", "COUNT ON agent pay PER 1 MINUTE OFFSET 30 SECONDS"
    moved, none = "2026-11-13T09:00:39.3Z", NO_NEW_READING
    assert last("plain", None, none, moved, "2026-11-13T09:01:39.95Z") == (0, "ALLOW", 60)
    assert last("derived", day, none, moved, "2026-11-13T09:01:39.95Z") == (0, "ALLOW", 60)
    assert last("down", minute, none, moved, "2026-11-13T09:01:29.95Z", 50) == (0, "ALLOW", 49)
    assert last("older", day, Reading(500, "2026-11-13T08:00:00Z"), None, "2026-11-13T09:00:05Z") == (0, "ALLOW", 5)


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
    # stage 2.6e, second part: the tick and the act of the history at their exact times rounded
    # down (they were at 09:10:01 and 09:10:05), in the order of the exact times
    assert [(x["time"][11:19], x["event"]["kind"]) for x in trace["entries"]] == [
        ("09:00:00", "activate"), ("09:10:00", "arrive"), ("09:10:00", "tick"), ("09:10:02", "arrive"),
        ("09:10:04", "tick"), ("09:10:04", "act"), ("09:10:20", "tick"), ("09:10:20", "act")]


def test_an_action_is_never_recorded_before_its_decision(tmp_path):
    host = case_host(tmp_path, CONDITIONS["DEFAULT"])
    host.decide({"f": NO_NEW_READING}, "2026-11-13T09:10:00.5Z")
    host.executed("2026-11-13T09:10:00.5Z", "2026-11-13T09:09:59.5Z")
    code, lines, trace = host.decide({"f": NO_NEW_READING}, "2026-11-13T09:20:00Z")
    # stage 2.6e, second part: the act at max(decided, executed) = 09:10:00.5 rounded down, as
    # its tick (both were at 09:10:01): still not before its decision
    assert [(x["time"][11:19], x["event"]["kind"]) for x in trace["entries"][1:3]] == [
        ("09:10:00", "tick"), ("09:10:00", "act")]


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


# SEQ_SPEC with two terms that name the actions refund of agent and ship of supplier: a
# record of the history of an action that the specification does not name holds every
# action (stage 2.6y, R6).
SEQ_NAMED_SPEC = spec_text("agent MUST_NOT pay WHEN DEFAULT(f, false);\n  agent MUST refund;\n  supplier MUST ship",
                           "f : Boolean METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK")


@functools.lru_cache(maxsize=None)
def seq_named_factors():
    return th.spec_factors(SEQ_NAMED_SPEC)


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

    def __init__(self, json_=False, factors=None):
        self.factors = factors or seq_factors()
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
    # stage 2.6e, third part: admit keeps "placed", the time of the tick of the decision in the
    # trace of the ticket
    return {k: ticket[k] for k in ("subject", "action", "decided", "data", "placed")}


def test_turn_an_allowed_action_holds_every_action_until_its_outcome():
    host = Seq()
    t1, reasons = host.next("10.25")
    assert reasons == [] and t1["decided"] == th.exact(H0 + Decimal("10.25"))
    assert (t1["subject"], t1["action"], t1["turn"], t1["data"]) == ("agent", "pay", 0, {})
    assert t1["trace"]["entries"][-1]["time"] == "2026-11-13T09:00:11Z"
    assert t1["placed"] == "2026-11-13T09:00:11Z"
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
    # (stage 2.6y: a specification that names ship of supplier, R6)
    host = Seq(factors=seq_named_factors())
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
                             "executed": th.exact(H0 + 20), "data": {},
                             "placed": "2026-11-13T09:00:10Z"}]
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
                             "executed": th.exact(H0 + 401), "data": {},
                             "placed": "2026-11-13T09:06:40Z"}]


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


# --- Derived factors (the study research/host26h, REPORT.md) -----------------------
#
# A specification with a block DERIVED: spec_factors gives its derived factors with
# every factor, and decide and activation read them from there.

def derived_text(terms, factors, derived, name="host_derived"):
    return (f"SPECIFICATION {name} VERSION 1.0.0\n\nSUBJECTS {{\n  agent : SYSTEM,\n"
            f"  arm : SYSTEM\n}}\n\nTERMS {{\n  {terms}\n}}\n\nFACTORS {{\n  {factors}\n}}\n\n"
            f"DERIVED {{\n  {derived}\n}}\n\nINVARIANTS {{\n  i : SAFETY : ALWAYS(true)\n}}\n")


def write_derived(tmp_path, terms, factors, derived, name="host_derived"):
    p = tmp_path / f"{name}.triel"
    p.write_text(derived_text(terms, factors, derived, name), encoding="utf-8")
    return p


DAY_TERMS = "agent MUST_NOT pay WHEN DEFAULT(daily_limit, 100.00) < day_total"
DAY_FACTORS = "amount : Decimal METADATA,\n  daily_limit : Decimal METADATA"
DAY_DERIVED = "day_total := TOTAL amount ON agent pay WITHIN 1 DAY"
COMPUTED = "{}: a derived name of the specification, computed from the trace: the host gives no value for it"


def test_derived_spec_factors_gives_the_table_with_every_factor():
    factors = th.spec_factors(derived_text(DAY_TERMS, DAY_FACTORS, DAY_DERIVED))
    assert list(factors) == ["amount", "daily_limit"]
    assert th.derived_names(factors) == ["day_total"]
    assert factors["amount"]["derived"] == factors["daily_limit"]["derived"] == {"table": [
        ["tot", ["path", "day_total"], ["path", "amount"], ["sliding", 86400], ["act", "agent", "pay"]]],
        "actions": [["agent", "pay"]]}
    # A specification without a block DERIVED: the entries of the library before stage 2.6e
    # and, since stage 2.6e, second part, the conditions of the monitors, which every
    # specification has (decide reads the factors that the monitors of the action read from
    # them); since the third part with the name of their form; since stage 2.6y the actions
    # that the specification names (the key named); since stage 2.6t1 the names of the block
    # SUBJECTS (the key subjects).
    assert all(set(f) == {"type", "stale", "max_age", "monitors", "named", "read", "subjects"}
               for f in seq_factors().values())
    assert th.derived(seq_factors()) is None and th.derived_names(seq_factors()) == []
    assert factors["amount"]["monitors"] == factors["daily_limit"]["monitors"] == {"actions": [
        ["agent", "pay", [["lt", ["default", ["path", "daily_limit"], ["const", ["dec", 10000, 2]]],
                                 ["name", ["path", "day_total"]]]]]], "form": "triel-host-monitors/1"}
    assert th.monitor_conditions(seq_factors(), "agent", "pay") == [
        ["eq", ["default", ["path", "f"], ["const", ["bool", "false"]]], ["const", ["bool", "true"]]]]
    assert th.monitor_conditions(seq_factors(), "agent", "refund") == []


def test_derived_a_value_under_a_derived_name_is_held_and_said_computed(tmp_path):
    spec = write_derived(tmp_path, DAY_TERMS, DAY_FACTORS, DAY_DERIVED)
    h = Host(tmp_path, spec, {"amount": None, "daily_limit": "100.00"})
    code, reasons, _ = h.decide({"amount": "5.00", "daily_limit": "100.00", "day_total": "0.00"},
                                "2026-11-13T09:00:30Z")
    assert (code, reasons) == (2, [COMPUTED.format("day_total")])
    # Without it the action goes on: the evaluator computes day_total itself.
    code, lines, _ = h.decide({"amount": "5.00", "daily_limit": "100.00"}, "2026-11-13T09:00:30Z")
    assert code == 0 and lines[-1] == "LAST ENTRY 2 : MONITOR 1 ALLOW"
    # The activation reads the answers with the same rule.
    factors = th.spec_factors(spec.read_text(encoding="utf-8"))
    _, _, reasons = th.activation(factors, {"amount": None, "daily_limit": None, "day_total": "0"},
                                  t(ACT))
    assert reasons == [COMPUTED.format("day_total")]


def test_derived_a_name_neither_a_factor_nor_derived_is_still_refused(tmp_path):
    # daily_limit misspelt: without the reason, DEFAULT(daily_limit, 100.00) would read 100.00
    # and allow a payment of 50.00 over a limit of 10.00 that the host meant to give.
    spec = write_derived(tmp_path, DAY_TERMS, DAY_FACTORS, DAY_DERIVED)
    h = Host(tmp_path, spec, {"amount": None, "daily_limit": "10.00"})
    code, reasons, _ = h.decide({"amount": "50.00", "day_total": "0.00", "daily_limt": "10.00"},
                                "2026-11-13T09:00:30Z")
    assert (code, reasons) == (2, [COMPUTED.format("day_total"),
                                   "daily_limt: not a factor of the specification",
                                   "factor daily_limit: no answer from the host"])
    code, reasons, _ = h.decide({"amount": "50.00", "daily_limit": "10.00", "day_totl": "0.00"},
                                "2026-11-13T09:00:30Z")
    assert (code, reasons) == (2, ["day_totl: not a factor of the specification"])
    code, lines, _ = h.decide({"amount": "50.00", "daily_limit": "10.00"}, "2026-11-13T09:00:30Z")
    assert code == 3 and lines[-1] == "LAST ENTRY 2 : MONITOR 1 BLOCK"


def test_derived_the_table_survives_the_json_of_a_host(tmp_path):
    # hosts/claude-code/gate.py keeps the factors in its state as JSON.
    spec = write_derived(tmp_path, DAY_TERMS, DAY_FACTORS, DAY_DERIVED)
    factors = th.spec_factors(spec.read_text(encoding="utf-8"))
    again = json.loads(json.dumps(factors))
    assert again == factors and th.derived_names(again) == ["day_total"]
    _, _, reasons = th.activation(again, {"amount": None, "daily_limit": None, "day_total": 1}, t(ACT))
    assert reasons == [COMPUTED.format("day_total")]


UNWRITTEN_ARGS = ("derived factor n: the event agent {} has arguments, and this library writes an "
                  "action without its arguments: the trace never has the event")
UNWRITTEN_ACTION = ("derived factor n: no monitor decides the action agent {} as this library writes "
                    "it, so the library never allows it: the trace never has the event")
UNWRITTEN_ARRIVAL = ("derived factor n: the event ARRIVAL f is the arrival of a factor without "
                     "MAX_AGE, which has no time of its source, and this library writes no arrive "
                     "entry for it: the trace never has the event")
GUARD = "agent MUST_NOT withdraw WHEN 2 <= n"
BARE = "agent MUST_NOT transfer WHEN f == true"


@pytest.mark.parametrize("terms, factors, derived, reason", [
    (f"{BARE};\n  {GUARD}", "f : Boolean METADATA", "n := COUNT ON agent transfer(1) WITHIN 1 HOUR",
     UNWRITTEN_ARGS.format("transfer(1)")),
    (f"{BARE};\n  {GUARD}", "f : Boolean METADATA",
     'n := COUNT ON agent transfer(arm, 2, "x") WITHIN 1 HOUR',
     UNWRITTEN_ARGS.format('transfer(arm, 2, "x")')),
    (GUARD, "f : Boolean METADATA", "n := COUNT ON agent login WITHIN 1 HOUR",
     UNWRITTEN_ACTION.format("login")),
    (f"agent MUST_NOT transfer(1) WHEN f == true;\n  {GUARD}", "f : Boolean METADATA",
     "n := COUNT ON agent transfer WITHIN 1 HOUR", UNWRITTEN_ACTION.format("transfer")),
    (f"{BARE};\n  agent MUST_NOT transfer(1) WHEN f == true;\n  {GUARD}", "f : Boolean METADATA",
     "n := COUNT ON agent transfer WITHIN 1 HOUR", UNWRITTEN_ACTION.format("transfer")),
    (f"{BARE};\n  (agent MUST_NOT transfer WHEN f == true) THEN (agent MAY pay);\n  {GUARD}",
     "f : Boolean METADATA", "n := COUNT ON agent transfer WITHIN 1 HOUR",
     UNWRITTEN_ACTION.format("transfer")),
    ("agent MUST_NOT withdraw WHEN n == true", "f : Boolean METADATA",
     "n := RECENT ON ARRIVAL f WITHIN 60 SECONDS", UNWRITTEN_ARRIVAL),
    ("agent MUST_NOT withdraw WHEN n == true",
     "f : Boolean METADATA,\n  g : Boolean METADATA MAX_AGE 1 HOUR ON_STALE BLOCK",
     "n := RUNNING ON ARRIVAL g WITHIN 60 SECONDS RESET ON ARRIVAL f", UNWRITTEN_ARRIVAL),
    (f"{BARE};\n  agent MUST_NOT withdraw WHEN n == true", "f : Boolean METADATA",
     "n := RUNNING ON agent transfer WITHIN 1 HOUR RESET ON agent transfer(2)",
     UNWRITTEN_ARGS.format("transfer(2)")),
], ids=["arguments", "arguments of every kind", "no monitor", "only a monitor with arguments",
        "a monitor with arguments too", "named in a composite term", "arrival without MAX_AGE",
        "a reset by an arrival without MAX_AGE", "a reset with arguments"])
def test_derived_an_event_the_library_does_not_write_holds_every_action(tmp_path, terms, factors,
                                                                         derived, reason):
    spec = write_derived(tmp_path, terms, factors, derived)
    fs = th.spec_factors(spec.read_text(encoding="utf-8"))
    answers = {f: (NO_NEW_READING if fs[f]["stale"] != "none" else False) for f in fs}
    _, _, reasons = th.activation(fs, answers, t(ACT))
    assert reasons == [reason]
    record = {"time": th.exact(t(ACT)), "data": {}}
    for action in ("withdraw", "transfer", "pay"):
        trace, _, reasons, _ = th.decide(fs, str(spec), record, [], {}, answers, "agent", action,
                                         t("2026-11-13T09:00:30Z"))
        assert trace is None and reasons == [reason]


def test_derived_a_count_over_an_action_the_library_writes_blocks(tmp_path):
    # The same limit with the event transfer, which monitor 1 decides: the count is right.
    spec = write_derived(tmp_path, f"{BARE};\n  {GUARD}", "f : Boolean METADATA",
                         "n := COUNT ON agent transfer WITHIN 1 HOUR")
    h = Host(tmp_path, spec, {"f": False})
    assert th.unwritten(h.factors) == []
    for k, at in enumerate(("2026-11-13T09:00:10Z", "2026-11-13T09:00:20Z")):
        code, lines, _ = h.decide({"f": False}, at, action="transfer")
        assert code == 0, lines
        h.executed(at, at, action="transfer")
    code, lines, _ = h.decide({"f": False}, "2026-11-13T09:00:30Z", action="withdraw")
    assert code == 3 and lines[-1] == "LAST ENTRY 6 : MONITOR 2 BLOCK"
    # An arrival of a factor under ON_STALE BLOCK is written as well.
    spec = write_derived(tmp_path, "agent MUST_NOT withdraw WHEN n == true",
                         "f : Boolean METADATA MAX_AGE 1 HOUR ON_STALE BLOCK",
                         "n := RECENT ON ARRIVAL f WITHIN 60 SECONDS", name="arrival")
    h = Host(tmp_path, spec, {"f": NO_NEW_READING})
    assert th.unwritten(h.factors) == []
    code, lines, _ = h.decide({"f": Reading(True, "2026-11-13T09:00:20Z")}, "2026-11-13T09:00:30Z",
                              action="withdraw")
    assert code == 3 and lines[-1] == "LAST ENTRY 3 : MONITOR 1 BLOCK"


def test_derived_a_decision_rounded_into_the_next_period_is_written_in_its_own_period(tmp_path):
    # Periods of 1 DAY from 09:00:00; a payment of 6.00 at 08:30:00 and a limit of 10.00.
    # stage 2.6e, second part: held before (the host clock and T in two periods); now the
    # library writes the decision at the host clock rounded down, in its own period, where
    # n has its value by the exact times.
    spec = write_derived(tmp_path, "agent MUST_NOT pay WHEN 10.00 < n", "amount : Decimal METADATA",
                         "n := TOTAL amount ON agent pay PER 1 DAY OFFSET 9 HOURS")
    h = Host(tmp_path, spec, {"amount": None}, at="2026-11-13T08:00:00Z")
    code, lines, _ = h.decide({"amount": "6.00"}, "2026-11-13T08:30:00Z")
    assert code == 0, lines
    h.executed("2026-11-13T08:30:00Z", "2026-11-13T08:30:00Z")
    # 08:59:59.5 is in the period of the payment, T = 09:00:00 is not: n is 12.00 by the exact
    # times and 6.00 at T; at 08:59:59 it is 12.00, and the evaluator blocks.
    code, lines, trace = h.decide({"amount": "6.00"}, "2026-11-13T08:59:59.5Z")
    assert code == 3 and lines[-1] == "LAST ENTRY 4 : MONITOR 1 BLOCK"
    assert [x["time"] for x in trace["entries"][-2:]] == ["2026-11-13T08:59:59Z"] * 2
    # At 08:59:59 exactly T is the host clock: the evaluator blocks, 12.00 in one period.
    code, lines, _ = h.decide({"amount": "6.00"}, "2026-11-13T08:59:59Z")
    assert code == 3 and lines[-1] == "LAST ENTRY 4 : MONITOR 1 BLOCK"
    # After the boundary both are in the new period: allowed, at T.
    code, lines, trace = h.decide({"amount": "6.00"}, "2026-11-13T09:00:00.3Z")
    assert code == 0 and lines[-1] == "LAST ENTRY 4 : MONITOR 1 ALLOW"
    assert trace["entries"][-1]["time"] == "2026-11-13T09:00:01Z"
    # A count over the same window, with no payment: 0 in both periods. stage 2.6e, third
    # part: T = 09:00:00 lies in another period of the window than the host clock, so the
    # decision is tried at the host clock rounded down first and written there, 08:59:59, in
    # its own period: the act of its record, which a later trace writes at this time
    # ("placed"), then stands in the period of its execution. Before, it was written at T.
    spec = write_derived(tmp_path, "agent MUST_NOT pay WHEN 1 <= n", "amount : Decimal METADATA",
                         "n := COUNT ON agent pay PER 1 DAY OFFSET 9 HOURS", name="count")
    h = Host(tmp_path, spec, {"amount": None}, at="2026-11-13T08:00:00Z")
    code, lines, trace = h.decide({"amount": "6.00"}, "2026-11-13T08:59:59.5Z")
    assert code == 0 and trace["entries"][-1]["time"] == "2026-11-13T08:59:59Z"


@pytest.mark.parametrize("derived, cond, held_at", [
    ("n := RECENT ON ARRIVAL f WITHIN 60 SECONDS", "n == true", 3),
    ("n := RUNNING ON ARRIVAL f WITHIN 60 SECONDS", "n == true", 3),
    ("n := OVER ON ARRIVAL f AFTER 60 SECONDS", "n == false", 3),
    ("n := COUNT ON ARRIVAL f WITHIN 60 SECONDS", "1 <= n", 3),
    ("n := RUNNING ON ARRIVAL f WITHIN 60 SECONDS RESET ON agent reset", "n == true", 3),
], ids=["RECENT", "RUNNING", "OVER", "COUNT", "RUNNING RESET ON"])
def test_derived_an_arrival_rounded_out_of_its_duration_is_decided_at_the_clock_rounded_down(
        tmp_path, derived, cond, held_at):
    terms = f"agent MUST_NOT move WHEN {cond};\n  agent MUST_NOT reset WHEN false"
    spec = write_derived(tmp_path, terms, "f : Boolean METADATA MAX_AGE 1 HOUR ON_STALE BLOCK", derived)
    h = Host(tmp_path, spec, {"f": NO_NEW_READING})
    # f arrives at 10.5; at 70.4 it is 59.9 s old, and 71 - 10 = 61 s old in the trace at T.
    code, lines, _ = h.decide({"f": Reading(True, "2026-11-13T09:00:10.5Z")}, "2026-11-13T09:00:11Z",
                              action="move")
    assert code == 3, lines  # within 60 s in both: blocked by the evaluator
    # stage 2.6e, second part: held before; now the decision is written at 70, the host clock
    # rounded down, where f is 60 s old, within the duration as by the exact times: blocked.
    code, lines, trace = h.decide({"f": NO_NEW_READING}, "2026-11-13T09:01:10.4Z", action="move")
    assert code == 3 and lines[-1] == f"LAST ENTRY {held_at} : MONITOR 1 BLOCK"
    assert trace["entries"][-1]["time"] == "2026-11-13T09:01:10Z"
    # At 70 exactly: T = 70, 60 s in the trace, 59.5 s exactly: both within, the evaluator blocks.
    code, lines, _ = h.decide({"f": NO_NEW_READING}, "2026-11-13T09:01:10Z", action="move")
    assert code == 3 and lines[-1] == f"LAST ENTRY {held_at} : MONITOR 1 BLOCK"
    # At 72.6: 62.1 s and 63 s, both beyond: allowed.
    code, lines, _ = h.decide({"f": NO_NEW_READING}, "2026-11-13T09:01:12.6Z", action="move")
    assert code == 0 and lines[-1] == f"LAST ENTRY {held_at} : MONITOR 1 ALLOW"


def test_derived_an_action_out_of_a_window_by_the_exact_times_is_out_of_it_in_the_trace(tmp_path):
    # The other way: an action outside the window by the exact times. stage 2.6e, second part:
    # held before, since its act was at its execution rounded up, inside the window of T; now it
    # is at its execution rounded down, and outside the window of T as by the exact times.
    spec = write_derived(tmp_path, "agent MUST_NOT pay WHEN 10.00 < n", "amount : Decimal METADATA",
                         "n := TOTAL amount ON agent pay WITHIN 60 SECONDS")
    h = Host(tmp_path, spec, {"amount": None})
    h.data = {"amount": {"dec": "6.00"}}
    h.executed("2026-11-13T09:00:10Z", "2026-11-13T09:00:10.2Z")
    # 60.4 s by the exact times, 71 - 10 = 61 s in the trace: n = 6.00 both ways, allowed.
    code, lines, trace = h.decide({"amount": "6.00"}, "2026-11-13T09:01:10.6Z")
    assert code == 0 and lines[-1] == "LAST ENTRY 4 : MONITOR 1 ALLOW"  # tick 10, act 10, tick 71, act 71
    assert [x["time"][11:19] for x in trace["entries"][1:]] == ["09:00:10", "09:00:10", "09:01:11", "09:01:11"]
    code, lines, _ = h.decide({"amount": "6.00"}, "2026-11-13T09:01:11.6Z")
    assert code == 0 and lines[-1] == "LAST ENTRY 4 : MONITOR 1 ALLOW"


def test_turn_the_entries_at_one_exact_time_are_in_the_order_of_the_decisions():
    import itertools
    factors = seq_named_factors()  # stage 2.6y: a specification that names refund (R6)
    act, store, _ = th.activation(factors, {"f": NO_NEW_READING}, H0)
    # a decided at 10 and executed at 20; b decided and executed at 20; c decided at 20, executed at 20.5.
    a = done(10, 20, data={"f": {"bool": True}})
    b = done(20, 20, action="refund", data={"f": {"bool": False}})
    c = done(20, "20.5", data={})
    traces = []
    for order in itertools.permutations([a, b, c]):
        trace, _, reasons, _ = th.decide(factors, "host_case.triel", act, list(order), store,
                                         {"f": NO_NEW_READING}, "agent", "pay", H0 + 30)
        assert reasons == [], order
        traces.append(trace)
    assert all(x == traces[0] for x in traces)
    shown = [(seconds(e["time"]) - H0, e["event"]["kind"], e["event"].get("action"), e["data"])
             for e in traces[0]["entries"][1:7]]
    shown += [(seconds(e["time"]) - H0, e["event"]["kind"], e["event"].get("action"), e["data"])
              for e in traces[0]["entries"][7:9]]
    # a is executed in a later second than its decision: a second tick before its act.
    # stage 2.6e, second part: c, executed at 20.5, is at 20 (its execution rounded down, it was
    # at 21), right after its tick, so it needs no second tick; the entries 7 and 8 are now its
    # act and the tick of the decision at 30.
    assert shown == [(10, "tick", None, a["data"]), (20, "tick", None, a["data"]), (20, "act", "pay", a["data"]),
                     (20, "tick", None, b["data"]), (20, "act", "refund", b["data"]),
                     (20, "tick", None, c["data"]), (20, "act", "pay", c["data"]),
                     (30, "tick", None, {})]


def test_derived_a_reset_listed_before_the_phase_it_precedes_still_precedes_it(tmp_path):
    terms = ("agent MUST_NOT trade WHEN s == true;\n  agent MUST_NOT open WHEN false;\n"
             "  agent MUST_NOT close WHEN false")
    spec = write_derived(tmp_path, terms, "amount : Decimal METADATA",
                         "s := RUNNING ON agent open WITHIN 1 HOUR RESET ON agent close")
    close = {"subject": "agent", "action": "close", "decided": th.exact(t("2026-11-13T09:00:10Z")),
             "executed": th.exact(t("2026-11-13T09:00:20Z")), "data": {}}
    open_ = {"subject": "agent", "action": "open", "decided": th.exact(t("2026-11-13T09:00:20Z")),
             "executed": th.exact(t("2026-11-13T09:00:20Z")), "data": {}}
    for history in ([close, open_], [open_, close]):
        h = Host(tmp_path, spec, {"amount": None})
        h.history = history
        # The close, executed at 20, comes before the open decided at 20: a phase runs.
        code, lines, _ = h.decide({"amount": "1.00"}, "2026-11-13T09:00:30Z", action="trade")
        assert code == 3 and lines[-1] == "LAST ENTRY 7 : MONITOR 1 BLOCK", (history, lines)


def test_host_cases():
    """Every case of parser/host_cases (its README.md): the decision of the library
    and the lines of triel check that each .expected gives, written by hand."""
    root = Path(__file__).resolve().parents[1]
    r = subprocess.run([sys.executable, str(root / "parser" / "host_cases" / "run.py"),
                        "--evaluator", default_evaluator()],
                       cwd=root, capture_output=True, text=True, timeout=600)
    lines = r.stdout.splitlines()
    assert r.returncode == 0 and lines and lines[-1].endswith(" cases, 0 failed"), r.stdout + r.stderr
    assert int(lines[-1].split()[0]) == len(list((root / "parser" / "host_cases").glob("*.expected")))


# --- Stage 2.6e: the second tick, the arrivals under USE_LAST, whole seconds both ways ---------

def _host_ticks(trace):
    """The acts whose entry before is not a tick with their time and their data
    (host_ticks of formal/core/CORE.md 12.4 asks the time and the amount)."""
    es = trace["entries"]
    return [j for j, x in enumerate(es) if x["event"]["kind"] == "act"
            and not (es[j - 1]["event"]["kind"] == "tick" and es[j - 1]["time"] == x["time"]
                     and es[j - 1]["data"] == x["data"])]


def test_second_tick_the_entry_before_every_act_is_its_tick():
    """On random histories in turn, with readings between the decisions and the
    executions, the entry before every act is a tick with its time and its data,
    and a tick is added only where the act is not right after its own tick."""
    import random
    rng = random.Random(26)
    factors = seq_factors()
    act, store0, _ = th.activation(factors, {"f": NO_NEW_READING}, H0)
    added = 0
    for _ in range(300):
        history, t0 = [], Decimal("1")
        for _ in range(rng.randint(1, 4)):
            d = t0 + Decimal(rng.randint(1, 4000)) / 1000
            e = d + Decimal(rng.choice([0, rng.randint(1, 900), rng.randint(1000, 6000)])) / 1000
            history.append(done(d, e, data={"f": {"bool": rng.random() < 0.5}}))
            t0 = e
        stamps = sorted({H0 + Decimal(rng.randint(1, int(t0 * 1000) + 2000)) / 1000 for _ in range(3)})
        store = {"f": {"accepted": [[th.exact(x), {"bool": True}] for x in stamps], "conflict": None}}
        h = H0 + t0 + 3
        trace, _, reasons, _ = th.decide(factors, "host_case.triel", act, history, store,
                                         {"f": NO_NEW_READING}, "agent", "pay", h)
        assert reasons == [] and _host_ticks(trace) == [], (history, store)
        es = trace["entries"]
        ticks = [j for j, x in enumerate(es) if x["event"]["kind"] == "tick"]
        acts = [j for j, x in enumerate(es) if x["event"]["kind"] == "act"]
        # never two ticks in a row with one time and one data: a second tick only where needed
        assert not any(es[j - 1]["event"]["kind"] == "tick" and es[j - 1]["time"] == es[j]["time"]
                       and es[j - 1]["data"] == es[j]["data"] for j in ticks), history
        assert len(acts) <= len(ticks) <= 2 * len(acts) - 1
        added += len(ticks) - len(acts)
    assert added > 0


def test_second_tick_only_where_the_act_is_not_right_after_its_tick():
    factors = seq_factors()
    act, store, _ = th.activation(factors, {"f": NO_NEW_READING}, H0)
    # executed in the second of its decision, nothing between: no second tick
    trace, _, _, _ = th.decide(factors, "host_case.triel", act, [done("10.2", "10.7")], store,
                               {"f": NO_NEW_READING}, "agent", "pay", H0 + 30)
    assert [x["event"]["kind"] for x in trace["entries"]] == ["activate", "tick", "act", "tick", "act"]
    # executed in a later second: a second tick at the time of the act, with the data of the decision
    # (stage 2.6e, second part: the entries of the history at their times rounded down, 10 and 14;
    # they were at 11 and 15)
    trace, _, _, _ = th.decide(factors, "host_case.triel", act, [done("10.2", "14.6")], store,
                               {"f": NO_NEW_READING}, "agent", "pay", H0 + 30)
    es = trace["entries"]
    assert [(seconds(x["time"]) - H0, x["event"]["kind"]) for x in es] == [
        (0, "activate"), (10, "tick"), (14, "tick"), (14, "act"), (30, "tick"), (30, "act")]
    assert es[2]["data"] == es[3]["data"] == F_DATA
    # a reading stamped between the decision and the execution: its arrive entry stands between the
    # tick and the act, so a second tick follows it (stage 2.6e, second part: the tick at 9.6 rounded
    # down, 9, the arrival and the act at 10; the tick was at 10 and the act at 11)
    store2 = {"f": {"accepted": [[th.exact(H0 + Decimal("10.5")), {"bool": True}]], "conflict": None}}
    trace, _, _, _ = th.decide(factors, "host_case.triel", act, [done("9.6", "10.9")], store2,
                               {"f": NO_NEW_READING}, "agent", "pay", H0 + 30)
    assert [(seconds(x["time"]) - H0, x["event"]["kind"]) for x in trace["entries"]][:5] == [
        (0, "activate"), (9, "tick"), (10, "arrive"), (10, "tick"), (10, "act")]


USE_LAST_SPEC = ("arm MUST_NOT move WHEN n == true", "f : Boolean METADATA MAX_AGE 1 HOUR ON_STALE USE_LAST",
                 "n := RECENT ON ARRIVAL f WITHIN 60 SECONDS")


def test_derived_the_arrivals_of_a_factor_under_use_last_are_written(tmp_path):
    spec = write_derived(tmp_path, *USE_LAST_SPEC)
    fs = th.spec_factors(spec.read_text(encoding="utf-8"))
    record, store, reasons = th.activation(fs, {"f": Reading(False, ACT)}, t(ACT))
    assert reasons == []
    store, _ = th.accept(fs, store, {"f": Reading(True, "2026-11-13T09:00:25.5Z")}, t("2026-11-13T09:00:26Z"))
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [], store, {"f": NO_NEW_READING},
                                     "arm", "move", t("2026-11-13T09:00:30Z"))
    assert reasons == []
    assert [(x["time"][11:19], x["event"]) for x in trace["entries"]][:3] == [
        ("09:00:00", {"kind": "activate"}), ("09:00:00", {"kind": "arrive", "factor": "f"}),
        ("09:00:25", {"kind": "arrive", "factor": "f"})]


def test_derived_a_factor_under_use_last_whose_arrival_no_derived_factor_reads_has_no_arrive_entry(tmp_path):
    spec = write_derived(tmp_path, "arm MUST_NOT move WHEN f == true;\n  arm MUST_NOT lift WHEN n == true",
                         "f : Boolean METADATA MAX_AGE 1 HOUR ON_STALE USE_LAST,\n  g : DateTime METADATA",
                         "n := PAST g")
    fs = th.spec_factors(spec.read_text(encoding="utf-8"))
    record, store, reasons = th.activation(fs, {"f": Reading(False, ACT), "g": None}, t(ACT))
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [], store, {"f": NO_NEW_READING, "g": None},
                                     "arm", "move", t("2026-11-13T09:00:30Z"))
    assert reasons == [] and [x["event"]["kind"] for x in trace["entries"]] == ["activate", "tick", "act"]


def test_derived_an_execution_in_the_last_second_of_a_period_is_in_its_period(tmp_path):
    # stage 2.6e, second part: act_time is gone. Every act is at its execution rounded down,
    # which is in the period of its exact time, also when it was decided in that same last
    # second (act_time kept such an act in the next period), and also with no calendar window.
    spec = write_derived(tmp_path, "agent MUST_NOT pay WHEN 10.00 < n", "amount : Decimal METADATA",
                         "n := TOTAL amount ON agent pay PER 1 DAY OFFSET 9 HOURS")
    fs = th.spec_factors(spec.read_text(encoding="utf-8"))
    record = {"time": th.exact(t("2026-11-13T08:00:00Z")), "data": {}}
    x = {"subject": "agent", "action": "pay", "decided": th.exact(t("2026-11-13T08:59:58.5Z")),
         "executed": th.exact(t("2026-11-13T08:59:59.4Z")), "data": {"amount": {"dec": "6.00"}}}
    y = dict(x, decided=th.exact(t("2026-11-13T08:59:59.1Z")))
    z = dict(x, decided=th.exact(t("2026-11-13T08:59:50.5Z")), executed=th.exact(t("2026-11-13T08:59:55.4Z")))
    for rec, want in ((x, "08:59:59"), (y, "08:59:59"), (z, "08:59:55")):
        for factors in (fs, seq_factors()):
            answers = {"amount": "6.00"} if factors is fs else {"f": NO_NEW_READING}
            trace, _, reasons, _ = th.decide(factors, str(spec), record, [rec], {}, answers, "agent", "pay",
                                             t("2026-11-13T09:00:30Z"))
            assert reasons == [] and [e["time"][11:19] for e in trace["entries"] if e["event"]["kind"] == "act"
                                      ][0] == want
    # the next decision, in the next period, sees none of them: 6.00 alone, allowed
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [y], {}, {"amount": "6.00"}, "agent", "pay",
                                     t("2026-11-13T09:00:30Z"))
    code, lines = run_trace(tmp_path, spec, trace["entries"])
    assert reasons == [] and code == 0 and lines[-1] == "LAST ENTRY 4 : MONITOR 1 ALLOW"
def test_derived_an_action_rounded_out_of_a_sliding_window_is_decided_at_the_clock_rounded_down(tmp_path):
    # An act 59.8 s before the host clock is 61 s before T, its rounded up.
    # stage 2.6e, second part: held before; now the decision is written at the host clock rounded
    # down, where both derived factors have their values by the exact times.
    spec = write_derived(tmp_path, "agent MUST_NOT pay WHEN 10.00 < n;\n  agent MUST_NOT pay WHEN 10.00 < m",
                         "amount : Decimal METADATA",
                         "n := TOTAL amount ON agent pay PER 1 DAY OFFSET 9 HOURS,\n"
                         "  m := TOTAL amount ON agent pay WITHIN 60 SECONDS")
    h = Host(tmp_path, spec, {"amount": None}, at="2026-11-13T08:00:00Z")
    h.data = {"amount": {"dec": "6.00"}}
    h.executed("2026-11-13T08:59:58.5Z", "2026-11-13T08:59:59.4Z")
    # m: 59.8 s by the exact times, 09:01:00 - 08:59:59 = 61 s at T, 60 s at 09:00:59: 12.00;
    # n: the act in the period before, 6.00 at both times
    code, lines, trace = h.decide({"amount": "6.00"}, "2026-11-13T09:00:59.2Z")
    assert code == 3 and lines[-1] == "LAST ENTRY 5 : MONITOR 1 ALLOW MONITOR 2 BLOCK"
    assert trace["entries"][-1]["time"] == "2026-11-13T09:00:59Z"


def test_derived_an_event_and_its_reset_in_one_second_keep_the_order_of_their_exact_times(tmp_path):
    # stage 2.6e, second part: the act of open (10.2) and the arrival of f (10.5) were in another
    # order in the trace (11 and 10), and held; now both are at 10 in the order of the exact
    # times, so s has its value by the exact times and nothing is held. A reset and an event in
    # one second keep their order; the hold that remains is "X or Y" for two at one exact time
    # (test_hold_an_act_and_an_arrival_at_one_exact_time).
    spec = write_derived(tmp_path, "agent MUST_NOT trade WHEN s == true;\n  agent MUST_NOT open WHEN false",
                         "amount : Decimal METADATA,\n  f : Boolean METADATA MAX_AGE 1 HOUR ON_STALE BLOCK",
                         "s := RUNNING ON agent open WITHIN 1 HOUR RESET ON ARRIVAL f")
    fs = th.spec_factors(spec.read_text(encoding="utf-8"))
    record = {"time": th.exact(H0), "data": {}}
    opened = {"subject": "agent", "action": "open", "decided": th.exact(H0 + 10),
              "executed": th.exact(H0 + Decimal("10.2")), "data": {}}
    for stamp, running in (("10.5", False), ("11.5", False), ("9.5", True), ("10.1", True)):
        store = {"f": {"accepted": [[th.exact(H0 + Decimal(stamp)), {"bool": True}]], "conflict": None}}
        trace, _, reasons, _ = th.decide(fs, str(spec), record, [opened], store,
                                         {"amount": "1.00", "f": NO_NEW_READING}, "agent", "trade", H0 + 30)
        assert reasons == [], (stamp, reasons)
        code, lines = run_trace(tmp_path, spec, trace["entries"])
        assert lines[-1].endswith("MONITOR 1 BLOCK" if running else "MONITOR 1 ALLOW"), (stamp, lines)


# --- Stage 2.6e, second part: the value of a derived factor ------------------------------
#
# derived_value computes the value of a derived factor at an entry of a list of entries
# (time, event, data) by the definitions of formal/core/CORE.md 12.1. The values below are
# computed by hand from those definitions.

PAY_EV = ["act", "agent", "pay"]
A3, A4, A5 = ({"amount": {"dec": x}} for x in ("3.00", "4.00", "5.00"))
V_ENTRIES = [
    (0, ("activate",), {}),
    (10, ("tick",), A3),
    (10, ("act", "agent", "pay"), A3),
    (20, ("arrive", "f"), dict(A3, f=TRUE)),
    (30, ("tick",), A4),
    (31, ("act", "agent", "pay"), A4),
    (70, ("tick",), dict(A5, due={"time": th.iso(15)})),
    (70, ("act", "agent", "pay"), A5),
]


def dv(element, j, entries=V_ENTRIES, ages=None):
    return th.show_value(th.derived_value(element, entries, j, ages or {}))


def test_value_each_kind_by_hand():
    s60 = ["sliding", 60]
    # the strict sum (wsum): the pays at 10 (60 s before 70, the bound included) and at 31;
    # at the act at 70, which is itself a pay, that one too
    assert dv(["sum", ["path", "p"], ["path", "amount"], s60, PAY_EV], 6) == "7.00"
    assert dv(["sum", ["path", "p"], ["path", "amount"], s60, PAY_EV], 7) == "12.00"
    assert dv(["sum", ["path", "p"], ["path", "amount"], s60, PAY_EV], 0) == "0"
    # the total with the candidate (wtot): at the tick, 7.00 and its own 5.00; at the act, no candidate
    assert dv(["tot", ["path", "t"], ["path", "amount"], s60, PAY_EV], 6) == "12.00"
    assert dv(["tot", ["path", "t"], ["path", "amount"], s60, PAY_EV], 7) == "12.00"
    # a calendar window of 60 s from 11: 10 is in the period -1, 31 and 70 in the period 0
    assert dv(["tot", ["path", "t"], ["path", "amount"], ["calendar", 60, 11], PAY_EV], 6) == "9.00"
    assert dv(["cnt", ["path", "n"], ["calendar", 60, 11], PAY_EV], 6) == "1"
    assert dv(["cnt", ["path", "n"], ["calendar", 60, 10], PAY_EV], 6) == "0"  # 70 starts the period 1
    # the count (wcnt)
    assert dv(["cnt", ["path", "n"], s60, PAY_EV], 6) == "2"
    assert dv(["cnt", ["path", "n"], ["sliding", 59], PAY_EV], 6) == "1"
    # an event at most k seconds ago (occurred_within): the pay at 31 is 39 s before 70
    assert dv(["recent", ["path", "r"], PAY_EV, 39], 6) == "true"
    assert dv(["recent", ["path", "r"], PAY_EV, 38], 6) == "false"
    assert dv(["recent", ["path", "r"], ["arrive", "f"], 50], 6) == "true"
    # the phases of the first pay, at 10, 60 s before 70 (phase_at)
    assert dv(["running", ["path", "u"], PAY_EV, 60], 6) == "true"
    assert dv(["over", ["path", "o"], PAY_EV, 60], 6) == "false"
    assert dv(["running", ["path", "u"], PAY_EV, 59], 6) == "false"
    assert dv(["over", ["path", "o"], PAY_EV, 59], 6) == "true"
    assert dv(["running", ["path", "u"], ["arrive", "g"], 60], 6) == "false"  # NotYet
    assert dv(["over", ["path", "o"], ["arrive", "g"], 60], 6) == "false"
    # the phase from the first pay after the last reset, the arrival of f at 20 (phase_since):
    # the pay at 31, 39 s before 70; before the reset, the pay at 10
    since = lambda k, r=["arrive", "f"]: ["since", ["path", "s"], PAY_EV, r, k]
    assert dv(since(60), 6) == "true" and dv(since(38), 6) == "false"
    assert dv(since(60), 2) == "true"
    # an entry that is both the reset and the event is a reset: never running
    assert [dv(since(60, PAY_EV), j) for j in range(8)] == ["false"] * 8
    # PAST due AFTER k: due 15 at entry 6; 15 + 50 < 70, but not 15 + 55
    assert dv(["past", ["path", "late"], ["path", "due"], 50], 6) == "true"
    assert dv(["past", ["path", "late"], ["path", "due"], 55], 6) == "false"
    assert dv(["past", ["path", "late"], ["path", "due"], 50], 5) == "no value"


def test_value_strict_sums_and_stale_factors_by_hand():
    s60 = ["sliding", 60]
    # a pay in the window without an amount: the strict sum and the total have no value
    missing = V_ENTRIES[:5] + [(31, ("act", "agent", "pay"), {})] + V_ENTRIES[6:]
    assert dv(["sum", ["path", "p"], ["path", "amount"], s60, PAY_EV], 6, missing) == "no value"
    assert dv(["tot", ["path", "t"], ["path", "amount"], s60, PAY_EV], 6, missing) == "no value"
    assert dv(["cnt", ["path", "n"], s60, PAY_EV], 6, missing) == "2"
    # out of the window it is not read: at 92 the pay at 70 is 22 s old, the one at 31 61 s
    later = missing + [(92, ("tick",), A5)]
    assert dv(["sum", ["path", "p"], ["path", "amount"], ["sliding", 22], PAY_EV], 8, later) == "5.00"
    assert dv(["sum", ["path", "p"], ["path", "amount"], ["sliding", 21], PAY_EV], 8, later) == "0"
    assert dv(["sum", ["path", "p"], ["path", "amount"], ["sliding", 61], PAY_EV], 8, later) == "no value"
    # a candidate without a value
    assert dv(["tot", ["path", "t"], ["path", "amount"], s60, PAY_EV], 4,
              V_ENTRIES[:4] + [(30, ("tick",), {})]) == "no value"
    # a factor under ON_STALE BLOCK is read only while an arrival of it is at most MAX_AGE old
    # (blocked): due has no arrival here, so PAST has no value; with one at 20 it has, at
    # MAX_AGE 50 (70 - 20, still fresh) and not at 49
    past = ["past", ["path", "late"], ["path", "due"], 50]
    assert dv(past, 6, ages={"due": 50}) == "no value"
    with_arrival = V_ENTRIES[:3] + [(20, ("arrive", "due"), A3)] + V_ENTRIES[4:]
    assert dv(past, 6, with_arrival, {"due": 50}) == "true"
    assert dv(past, 6, with_arrival, {"due": 49}) == "no value"
    assert dv(past, 6, with_arrival, {"due": Decimal("49.999")}) == "no value"
    # times with fractions of a second: 70.4 - 10.4 is 60, within the window
    frac = [(Decimal(str(x[0])) + Decimal("0.4"), x[1], x[2]) for x in V_ENTRIES]
    assert dv(["cnt", ["path", "n"], s60, PAY_EV], 6, frac) == "2"
    with pytest.raises(ValueError):
        th.derived_value(["median", ["path", "m"]], V_ENTRIES, 6, {})


# --- Stage 2.6e, second part: the hold by value ---------------------------------------------
#
# decide writes a trace only when every derived factor that the monitors of the action read has
# in it its value by the exact times (one value), and every factor they read under ON_STALE BLOCK
# that is fresh by the exact times is fresh at the tick of the decision. The values by the exact
# times below are computed by hand; H0 is 09:00:00, times are seconds after it.

def hold_spec(tmp_path, terms, factors, derived, name="hold"):
    spec = write_derived(tmp_path, terms, factors, derived, name=name)
    return spec, th.spec_factors(spec.read_text(encoding="utf-8"))


def rec(action, d, e, data=None, subject="agent"):
    return {"subject": subject, "action": action, "decided": th.exact(H0 + Decimal(str(d))),
            "executed": th.exact(H0 + Decimal(str(e))), "data": data or {}}


def decided(tmp_path, spec, fs, history, store, answers, action, h, subject="agent"):
    """(reasons, None) when held, else ([], (time of the decision - H0, the LAST line))."""
    record = {"time": th.exact(H0), "data": {}}
    trace, _, reasons, _ = th.decide(fs, str(spec), record, history, store, answers, subject, action,
                                     H0 + Decimal(str(h)))
    if reasons:
        return reasons, None
    code, lines = run_trace(tmp_path, spec, trace["entries"])
    return [], (seconds(trace["entries"][-1]["time"]) - H0, lines[-1])


def held_by(name, a, b):
    return [f"derived factor {name}: {a} by the exact times, {b} in the trace: decide again later"]


def test_hold_by_value_a_value_that_differs_is_held_and_a_side_with_the_same_value_is_not(tmp_path):
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN 10.00 < n", "amount : Decimal METADATA",
                         "n := TOTAL amount ON agent pay WITHIN 60 SECONDS")
    hist = [rec("pay", "10.1", "10.2", A3), rec("pay", "10.3", "10.9", A4)]
    pay = {"amount": "5.00"}
    # at 70.5: the pay of 10.2 is 60.3 s old, outside; the one of 10.9 59.6 s, inside: n = 4.00 +
    # 5.00 = 9.00. Both acts are at 10 in the trace: 61 s before 71 (n = 5.00), 60 s before 70
    # (n = 12.00). No placement gives 9.00: held, with the value at T = 71.
    assert decided(tmp_path, spec, fs, hist, {}, pay, "pay", "70.5") == (held_by("n", "9.00", "5.00"), None)
    # at 70.1 both are inside, n = 12.00, which the trace has at 70: written there, blocked
    assert decided(tmp_path, spec, fs, hist, {}, pay, "pay", "70.1") == (
        [], (70, "LAST ENTRY 6 : MONITOR 1 BLOCK"))
    # at 70.95 both are outside, n = 5.00, as at T = 71: allowed (the first part of stage 2.6e held it)
    assert decided(tmp_path, spec, fs, hist, {}, pay, "pay", "70.95") == (
        [], (71, "LAST ENTRY 6 : MONITOR 1 ALLOW"))
    # An event on the other side with the same value: r is true while a ping is within 60 s, and
    # the ping of 40.5 is inside both ways. At 70.1 the ping of 10.2 is 59.9 s old by the exact
    # times and at 10, 61 s before T = 71, in the trace; at 70.5 it is 60.3 s old, outside both
    # ways. r is true both ways: written at T, blocked (the first part of stage 2.6e held the
    # decision at 70.5, where its trace had the ping rounded up to 11, 60 s before T).
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN r == true;\n  agent MUST_NOT ping WHEN false",
                         "amount : Decimal METADATA", "r := RECENT ON agent ping WITHIN 60 SECONDS",
                         name="recent")
    hist = [rec("ping", 10, "10.2"), rec("ping", 40, "40.5")]
    for h in ("70.1", "70.5"):
        assert decided(tmp_path, spec, fs, hist, {}, pay, "pay", h) == ([], (71, "LAST ENTRY 6 : MONITOR 1 BLOCK"))


def test_hold_scope_an_action_whose_monitors_read_no_derived_factor(tmp_path):
    terms = ("agent MUST_NOT pay WHEN confirms < 1;\n  agent MUST_NOT confirm WHEN false;\n"
             "  agent MUST_NOT note WHEN false;\n  agent MUST_NOT ping WHEN DEFAULT(alarm, false) == true")
    spec, fs = hold_spec(tmp_path, terms,
                         "amount : Decimal METADATA,\n  alarm : Boolean METADATA MAX_AGE 5 SECONDS ON_STALE BLOCK",
                         "confirms := COUNT ON agent confirm WITHIN 60 SECONDS")
    hist = [rec("confirm", "10.1", "10.2"), rec("confirm", "10.3", "10.9")]
    store = {"alarm": {"accepted": [[th.exact(H0 + Decimal("65.9")), {"bool": True}]], "conflict": None}}
    ans = {"amount": "1.00", "alarm": NO_NEW_READING}
    # at 70.5 confirms is 1 by the exact times (10.9 inside, 10.2 outside), 0 at T = 71 and 2 at 70
    assert decided(tmp_path, spec, fs, hist, store, ans, "pay", "70.5") == (held_by("confirms", "1", "0"), None)
    # the alarm of 65.9 is 4.6 s old by the exact times and 71 - 65 = 6 s at T: ping reads it, held
    assert decided(tmp_path, spec, fs, hist, store, ans, "ping", "70.5") == (
        ["factor alarm: a fresh reading that the trace cannot express"], None)
    # note reads neither: written at T, allowed (the first part of stage 2.6e held it by both)
    assert decided(tmp_path, spec, fs, hist, store, ans, "note", "70.5") == (
        [], (71, "LAST ENTRY 7 : MONITOR 3 ALLOW"))
    # no derived factor at all: a factor read by no monitor of the action changes nothing
    spec2 = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(f, false);\n  agent MUST_NOT refund WHEN false",
                       "f : Boolean METADATA MAX_AGE 5 SECONDS ON_STALE BLOCK", name="plain")
    fs2 = th.spec_factors(spec2.read_text(encoding="utf-8"))
    store2 = {"f": {"accepted": [[th.exact(H0 + Decimal("65.9")), {"bool": True}]], "conflict": None}}
    assert decided(tmp_path, spec2, fs2, [], store2, {"f": NO_NEW_READING}, "pay", "70.5") == (
        ["factor f: a fresh reading that the trace cannot express"], None)
    assert decided(tmp_path, spec2, fs2, [], store2, {"f": NO_NEW_READING}, "refund", "70.5") == (
        [], (71, "LAST ENTRY 3 : MONITOR 2 ALLOW"))


def test_hold_ends_with_no_new_event_for_a_reset(tmp_path):
    # The case of item 1 of section 1 of the task of the second part: the first part of stage
    # 2.6e held every later decision once an event and its reset were in one order by the exact
    # times and in the other in the trace.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT trade WHEN s == true;\n  agent MUST_NOT open WHEN false",
                         "amount : Decimal METADATA,\n  f : Boolean METADATA MAX_AGE 1 HOUR ON_STALE BLOCK",
                         "s := RUNNING ON agent open WITHIN 60 SECONDS RESET ON ARRIVAL f")
    ans = {"amount": "1.00", "f": NO_NEW_READING}
    reading = lambda x: {"f": {"accepted": [[th.exact(H0 + Decimal(x)), {"bool": True}]], "conflict": None}}
    # open at 10.2, its reset at 10.5: the reset comes after the open, s is false; both at 10 in
    # the trace, in that order: written at once, long after, and never held
    for h in ("30", "70.3", "3600"):
        assert decided(tmp_path, spec, fs, [rec("open", 10, "10.2")], reading("10.5"), ans, "trade", h)[0] == []
    # open and its reset at one exact time, 10.5: with the history first the reset follows the open
    # (s false); with the arrival first the open starts a phase, running until 70.5 (s true). Held
    # while the two orders give two values, and no longer once the phase is over, with no new event.
    hist = [rec("open", 10, "10.5")]
    assert decided(tmp_path, spec, fs, hist, reading("10.5"), ans, "trade", "30") == (
        held_by("s", "false or true", "false"), None)
    assert decided(tmp_path, spec, fs, hist, reading("10.5"), ans, "trade", "70.5") == (
        held_by("s", "false or true", "false"), None)
    assert decided(tmp_path, spec, fs, hist, reading("10.5"), ans, "trade", "70.6") == (
        [], (71, "LAST ENTRY 5 : MONITOR 1 ALLOW"))
    assert decided(tmp_path, spec, fs, hist, reading("10.5"), ans, "trade", "3600")[0] == []


def test_hold_a_reading_before_the_activation(tmp_path):
    # A reading stamped 30 s before the activation. stage 2.6e, third part: the trace has its
    # arrive entry right after entry 0, at the time of entry 0, so in the trace it is 30 s
    # later than by the exact times: the decisions between the two are held, and the hold ends
    # by the clock.
    for stale, also in (("USE_LAST", ""), ("BLOCK", ";\n  arm MUST_NOT lift WHEN f == true")):
        spec, fs = hold_spec(tmp_path, "arm MUST_NOT move WHEN n == true" + also,
                             f"f : Boolean METADATA MAX_AGE 1 HOUR ON_STALE {stale}",
                             "n := RECENT ON ARRIVAL f WITHIN 60 SECONDS,\n  c := COUNT ON ARRIVAL f WITHIN 60 SECONDS",
                             name=f"pre_{stale.lower()}")
        record, store, reasons = th.activation(fs, {"f": Reading(True, "2026-11-13T08:59:30Z")}, H0)
        assert reasons == [] and record["data"] == {"f": TRUE}
        ans = {"f": NO_NEW_READING}
        # at 20 the reading is 50 s old: n true by the exact times, and true in the trace, where
        # the arrive entry is 20 s before the decision: written, and the monitor blocks (the
        # library before the second part of stage 2.6e wrote no such entry and allowed the move
        # under USE_LAST; the second part held it)
        assert decided(tmp_path, spec, fs, [], store, ans, "move", 20, subject="arm") == (
            [], (20, "LAST ENTRY 3 : MONITOR 1 BLOCK"))
        # at 31 it is 61 s old: false by the exact times, true in the trace (31 s): held
        assert decided(tmp_path, spec, fs, [], store, ans, "move", 31, subject="arm") == (
            held_by("n", "false", "true"), None)
        # at 60 the arrive entry is still within 60 s of the decision: held; at 60.5 the decision
        # is written at 61, 61 s after the entry: false both ways, allowed
        assert decided(tmp_path, spec, fs, [], store, ans, "move", 60, subject="arm") == (
            held_by("n", "false", "true"), None)
        assert decided(tmp_path, spec, fs, [], store, ans, "move", "60.5", subject="arm") == (
            [], (61, "LAST ENTRY 3 : MONITOR 1 ALLOW"))
        if stale == "BLOCK":
            # lift reads f itself, fresh (50 s <= 1 hour) by the exact times and, with its arrive
            # entry, in the trace: written, and its monitor blocks (f is true)
            assert decided(tmp_path, spec, fs, [], store, ans, "lift", 20, subject="arm") == (
                [], (20, "LAST ENTRY 3 : MONITOR 2 BLOCK"))
        # a later reading at 10: n is true both ways while it is within 60 s, and c, which no
        # monitor reads, is 2 both ways (an older reading before the activation would have no
        # entry): written
        store2, _ = th.accept(fs, store, {"f": Reading(True, H0 + 10)}, H0 + 10)
        assert decided(tmp_path, spec, fs, [], store2, ans, "move", 20, subject="arm") == (
            [], (20, "LAST ENTRY 4 : MONITOR 1 BLOCK"))


def test_hold_an_act_and_an_arrival_at_one_exact_time(tmp_path):
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT trade WHEN s == true;\n  agent MUST_NOT open WHEN false;\n"
                         "  agent MUST_NOT pay WHEN 2 <= n",
                         "amount : Decimal METADATA,\n  f : Boolean METADATA MAX_AGE 1 HOUR ON_STALE BLOCK",
                         "s := RUNNING ON agent open WITHIN 120 SECONDS RESET ON ARRIVAL f,\n"
                         "  n := COUNT ON agent open WITHIN 60 SECONDS")
    ans = {"amount": "1.00", "f": NO_NEW_READING}
    for at, d in (("10.7", "10.2"), ("11", "10")):  # fractional, and whole
        store = {"f": {"accepted": [[th.exact(H0 + Decimal(at)), {"bool": True}]], "conflict": None}}
        hist = [rec("open", d, at)]
        # the order of the open and its reset at one exact time is not known: s is false (open,
        # then reset) or true (reset, then open): held (the first part of stage 2.6e blocked the
        # fractional one, with the arrival rounded down before the act rounded up, and allowed the
        # whole one)
        assert decided(tmp_path, spec, fs, hist, store, ans, "trade", 30) == (
            held_by("s", "false or true", "false"), None)
        # the count of the opens does not depend on that order: n = 1 both ways, allowed
        assert decided(tmp_path, spec, fs, hist, store, ans, "pay", 30) == (
            [], (30, "LAST ENTRY 5 : MONITOR 3 ALLOW" if d == "10.2" else "LAST ENTRY 6 : MONITOR 3 ALLOW"))


def test_hold_an_event_exactly_at_the_edge_of_a_window(tmp_path):
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN n < 1;\n  agent MUST_NOT confirm WHEN false",
                         "amount : Decimal METADATA",
                         "n := COUNT ON agent confirm WITHIN 60 SECONDS")
    ans = {"amount": "1.00"}
    # whole: the confirm at 10 is exactly 60 s before 70, inside (the bound included): n = 1,
    # allowed at T = 70; 70.001 is outside both ways (61 s before T = 71): blocked
    hist = [rec("confirm", 9, 10)]
    assert decided(tmp_path, spec, fs, hist, {}, ans, "pay", 70) == ([], (70, "LAST ENTRY 5 : MONITOR 1 ALLOW"))
    assert decided(tmp_path, spec, fs, hist, {}, ans, "pay", "70.001") == (
        [], (71, "LAST ENTRY 5 : MONITOR 1 BLOCK"))
    # fractional: the confirm at 10.4 is exactly 60 s before 70.4: n = 1. It is at 10 in the
    # trace, 61 s before T = 71 (n = 0) and 60 s before 70: written at 70, allowed; at 70.41 it is
    # outside both ways: blocked at 71 (the first part of stage 2.6e held it, with the act rounded
    # up to 11)
    hist = [rec("confirm", "9.5", "10.4")]
    assert decided(tmp_path, spec, fs, hist, {}, ans, "pay", "70.4") == (
        [], (70, "LAST ENTRY 5 : MONITOR 1 ALLOW"))
    assert decided(tmp_path, spec, fs, hist, {}, ans, "pay", "70.41") == (
        [], (71, "LAST ENTRY 5 : MONITOR 1 BLOCK"))
    # the edge of a period (each day from 09:00:00 = H0): a confirm at 09:00:00 exactly is in the
    # period of a decision at 09:00:00.5 (n = 1, allowed at T = 1); one at 08:59:59.5 is in the
    # period before, for a decision at 09:00:00 (blocked at T = 0) and at 09:00:00.5 (at T = 1)
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN n < 1;\n  agent MUST_NOT confirm WHEN false",
                         "amount : Decimal METADATA", "n := COUNT ON agent confirm PER 1 DAY OFFSET 9 HOURS",
                         name="period")
    assert decided(tmp_path, spec, fs, [rec("confirm", 0, 0)], {}, ans, "pay", "0.5") == (
        [], (1, "LAST ENTRY 4 : MONITOR 1 ALLOW"))
    record = {"time": th.exact(H0 - 10), "data": {}}
    for h, line in ((H0, "LAST ENTRY 4 : MONITOR 1 BLOCK"), (H0 + Decimal("0.5"), "LAST ENTRY 4 : MONITOR 1 BLOCK")):
        trace, _, reasons, _ = th.decide(fs, str(spec), record, [rec("confirm", "-0.7", "-0.5")], {}, ans, "agent",
                                         "pay", h)
        assert reasons == [] and run_trace(tmp_path, spec, trace["entries"])[1][-1] == line


def test_hold_inputs_out_of_the_contract_of_decide(tmp_path):
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN confirms < 1;\n  agent MUST_NOT confirm WHEN false",
                         "amount : Decimal METADATA", "confirms := COUNT ON agent confirm WITHIN 60 SECONDS")
    ans = {"amount": "1.00"}
    record = {"time": th.exact(H0), "data": {}}
    early = "the host clock is earlier than the execution of record 0 (agent confirm): decide again later"

    def reasons(history, h, act=record):
        return th.decide(fs, str(spec), act, history, {}, ans, "agent", "pay", H0 + Decimal(h))[2]
    # an execution later than the host clock, in a later second and in the same second
    assert reasons([rec("confirm", 10, 100)], "50") == [early]
    assert reasons([rec("confirm", 10, "50.9")], "50.5") == [early]
    # a decision later than the host clock
    assert reasons([rec("confirm", 30, 30)], "20") == [
        "the host clock is earlier than the decision of record 0 (agent confirm): decide again later"]
    # a record decided before the activation
    assert reasons([rec("confirm", -5, 3)], "20") == [
        "record 0 (agent confirm) was decided before the activation, 2026-11-13T09:00:00Z"]
    # a host clock earlier than the activation, also in its second
    assert reasons([], "-0.5") == ["the host clock 2026-11-13T08:59:59.5Z is earlier than the "
                                   "activation, 2026-11-13T09:00:00Z"]
    late_act = {"time": th.exact(H0 + Decimal("0.7")), "data": {}}
    assert reasons([], "0.3", late_act) == ["the host clock 2026-11-13T09:00:00.3Z is earlier "
                                            "than the activation, 2026-11-13T09:00:00.7Z"]
    assert th.iso_time(H0 + Decimal("0.250")) == "2026-11-13T09:00:00.25Z" and th.iso_time(H0) == \
        "2026-11-13T09:00:00Z" and th.iso_time(H0 - Decimal("1E-7")) == "2026-11-13T08:59:59.9999999Z"
    # decide_next gives its own reason first, and decide the same again (section 3, item 3 of the
    # task: decide_next stays as it is, and a reason that it also gives may appear twice)
    ticket, _, rs = th.decide_next({}, fs, str(spec), record, [rec("confirm", 10, 100)], {}, ans, "agent", "pay",
                                   H0 + 50)
    assert ticket is None and rs == [early, early]
    # A specification without a block DERIVED: as before, the trace is written and the evaluator
    # rejects its times (hosts/claude-code/test_gate.py, test_trace_rejected_when_the_host_clock_goes_back)
    plain = write_spec(tmp_path, "agent MUST_NOT pay WHEN limit < 10", "limit : Integer METADATA", name="plain")
    pf = th.spec_factors(plain.read_text(encoding="utf-8"))
    trace, _, rs, _ = th.decide(pf, str(plain), record, [rec("pay", 30, 30)], {}, {"limit": 20}, "agent", "pay",
                                H0 + 20)
    assert rs == [] and "TIME ORDER REJECTED ENTRY 3" in run_trace(tmp_path, plain, trace["entries"])[1]


def test_hold_factors_read_by_an_older_library(tmp_path):
    # A dict of spec_factors without the key "monitors", as a host kept it from the library of
    # the first part of stage 2.6e: every decision is held until the specification is read again.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN confirms < 1;\n  agent MUST_NOT confirm WHEN false",
                         "amount : Decimal METADATA", "confirms := COUNT ON agent confirm WITHIN 60 SECONDS")
    old = {n: {k: v for k, v in f.items() if k != "monitors"} for n, f in fs.items()}
    again = ("the factors were read by an older library, which does not keep the monitors of the "
             "specification: read the specification again with spec_factors")
    for factors in (old, json.loads(json.dumps(old)), {n: dict(f, monitors=None) for n, f in old.items()}):
        trace, _, reasons, _ = th.decide(factors, str(spec), {"time": th.exact(H0), "data": {}}, [], {},
                                         {"amount": "1.00"}, "agent", "pay", H0 + 10)
        assert trace is None and reasons == [again]
    plain = {n: {k: v for k, v in f.items() if k != "monitors"} for n, f in seq_factors().items()}
    assert th.decide(plain, "x.triel", {"time": th.exact(H0), "data": {}}, [], {}, {"f": NO_NEW_READING},
                     "agent", "pay", H0 + 10)[2] == [again]
    # the dict made now survives the JSON of a host
    assert th.decide(json.loads(json.dumps(fs)), str(spec), {"time": th.exact(H0), "data": {}}, [], {},
                     {"amount": "1.00"}, "agent", "confirm", H0 + 10)[2] == []


# --- Stage 2.6e, third part ------------------------------------------------------------------------
#
# Every order of the entries at one exact time, the form of the monitors, the reading before the
# activation, the place of a record ("placed"), exact times, inputs out of the contract for every
# specification. The values below are computed by hand from the specification and the exact
# times; H0 is 09:00:00, times are seconds after it.

USE_LAST_2H = "MAX_AGE 2 HOURS ON_STALE USE_LAST"


def amount(x):
    return {"amount": {"dec": x}}


def test_orders_two_arrivals_at_one_exact_time_are_held_with_both_values(tmp_path):
    # Readings of a and of b, both at 10.5: their order is not known. For RUNNING ON ARRIVAL a ...
    # RESET ON ARRIVAL b at 30, the order a, b ends with the reset: not running, false; the order
    # b, a has the event after the reset: running since 10.5, true. The trace has a before b, the
    # order of the names. Both roles of a and b.
    for ev, rs, at_30 in (("a", "b", "false"), ("b", "a", "true")):
        spec, fs = hold_spec(tmp_path, "agent MUST_NOT trade WHEN in_session == true",
                             f"amount : Decimal METADATA,\n  a : Boolean METADATA {USE_LAST_2H},\n"
                             f"  b : Boolean METADATA {USE_LAST_2H}",
                             f"in_session := RUNNING ON ARRIVAL {ev} WITHIN 60 SECONDS RESET ON ARRIVAL {rs}",
                             name=f"two_{ev}{rs}")
        tie = H0 + Decimal("10.5")
        store, reasons = th.accept(fs, {}, {"a": Reading(True, tie), "b": Reading(True, tie)}, H0 + 11)
        assert reasons == []
        ans = {"amount": "1.00", "a": NO_NEW_READING, "b": NO_NEW_READING}
        assert decided(tmp_path, spec, fs, [], store, ans, "trade", 30) == (
            held_by("in_session", "false or true", at_30), None)
        # 60 s after the tie the phase still runs in the order reset, event (70.5 - 10.5 = 60):
        # held; in the trace, written at 71, the event at 10 is 61 s old: false in either order
        assert decided(tmp_path, spec, fs, [], store, ans, "trade", "70.5") == (
            held_by("in_session", "false or true", "false"), None)
        # after that the phase is over in that order too: false in every order, written at 71
        assert decided(tmp_path, spec, fs, [], store, ans, "trade", "70.6") == (
            [], (71, "LAST ENTRY 4 : MONITOR 1 ALLOW"))
        # a later reading of the factor of the reset: the last reset is after every event in
        # every order: false, written
        store2, _ = th.accept(fs, store, {rs: Reading(True, H0 + 20)}, H0 + 20)
        assert decided(tmp_path, spec, fs, [], store2, ans, "trade", 30) == (
            [], (30, "LAST ENTRY 5 : MONITOR 1 ALLOW"))


def test_orders_a_reading_at_the_exact_time_of_a_decision_comes_before_its_tick(tmp_path):
    # s := SUM amount ON ARRIVAL al WITHIN 5 SECONDS reads the amount in the data of the arrive
    # entry, the data of the entry before it.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN s < 3.50;\n  agent MUST_NOT note WHEN false",
                         f"amount : Decimal METADATA,\n  al : Boolean METADATA {USE_LAST_2H}",
                         "s := SUM amount ON ARRIVAL al WITHIN 5 SECONDS", name="between")
    store, _ = th.accept(fs, {}, {"al": Reading(True, H0 + 10)}, H0 + 10)
    ans = {"amount": "1.00", "al": NO_NEW_READING}
    # The input of the review: notes of 4.00 at 5 and of 3.00 and 4.00, both decided and executed
    # at 10; the reading at 10. A reading at the exact time of a decision is in the data of its
    # tick, so it comes before the tick of the first record decided at 10, after the note of 4.00
    # at 5: s = 4.00 in every order, not below 3.50: allowed. The entries: 0 the activation, 1, 2
    # the note at 5, 3 the arrival, 4 to 7 the two notes at 10, 8, 9 the decision.
    hist = [rec("note", 5, 5, amount("4.00")), rec("note", 10, 10, amount("3.00")),
            rec("note", 10, 10, amount("4.00"))]
    assert decided(tmp_path, spec, fs, hist, store, ans, "pay", 12) == (
        [], (12, "LAST ENTRY 9 : MONITOR 1 ALLOW"))
    trace = th.decide(fs, str(spec), {"time": th.exact(H0), "data": {}}, hist, store, ans, "agent", "pay",
                      H0 + 12)[0]
    assert [x["event"]["kind"] for x in trace["entries"]] == [
        "activate", "tick", "act", "arrive", "tick", "act", "tick", "act", "tick", "act"]
    assert trace["entries"][3]["data"] == {"amount": {"dec": "4.00"}, "al": TRUE}
    # with 3.00 in both notes at 10 an arrival after them would read 3.00 and block; it is before
    # them: 4.00, allowed
    hist = [rec("note", 5, 5, amount("4.00")), rec("note", 10, 10, amount("3.00")),
            rec("note", 10, 10, amount("3.00"))]
    assert decided(tmp_path, spec, fs, hist, store, ans, "pay", 12) == (
        [], (12, "LAST ENTRY 9 : MONITOR 1 ALLOW"))
    # A note of 3.00 decided at 8 and executed at 10: its act at 10 is not after a tick of that
    # time, so the reading may stand before it or after it. Before it, the entry before is the
    # tick of the note at 8, with its data, 3.00; after it, the act, 3.00: one value, 3.00, below
    # 3.50: blocked. The entries: 3 the tick at 8, 4 the second tick and 5 the act at 10, 6 the
    # arrival, 7, 8 the decision.
    hist = [rec("note", 5, 5, amount("4.00")), rec("note", 8, 10, amount("3.00"))]
    assert decided(tmp_path, spec, fs, hist, store, ans, "pay", 12) == (
        [], (12, "LAST ENTRY 8 : MONITOR 1 BLOCK"))


def test_orders_the_values_of_the_library_are_those_of_every_order():
    # The library lists only the orders that can change a derived factor (th._orders). Here its
    # values are compared with the values over every order of the model: at one exact time, every
    # interleaving of the acts before the first tick or activation with the arrivals of each
    # factor, followed by the rest of the history. Random tables of one derived factor and
    # random inputs on a grid of half seconds, also histories out of turn, stores with two
    # readings of a factor at one time, and a summand whose readings are entries.
    import itertools
    import random
    rng = random.Random(20261210)
    D = Decimal

    def event():
        if rng.random() < 0.5:
            return ["act", "agent", rng.choice("pq")]
        return ["arrive", rng.choice(["a", "b", "c", "lim"])]

    def window():
        return ["sliding", rng.choice([1, 2, 5, 60])] if rng.random() < 0.7 else \
            ["calendar", rng.choice([2, 5, 10]), rng.choice([0, 1, 3])]

    def element(odd):
        k = rng.choice(["sum", "tot", "cnt", "recent", "running", "over", "since", "since", "sum", "tot", "past"])
        name = ["path", "x"]
        if k in ("sum", "tot"):
            return [k, name, ["path", "lim" if odd and rng.random() < 0.5 else "amount"], window(), event()]
        if k == "cnt":
            return [k, name, window(), event()]
        if k == "since":
            return [k, name, event(), event(), rng.choice([1, 2, 5])]
        if k == "past":
            return [k, name, ["path", "due"], rng.choice([1, 5])]
        return [k, name, event(), rng.choice([1, 2, 5])]

    def factors(table):
        fs = {"amount": {"type": ["prim", "decimal"], "stale": "none", "max_age": None},
              "due": {"type": ["prim", "datetime"], "stale": "none", "max_age": None},
              "a": {"type": ["prim", "bool"], "stale": "use_last", "max_age": None},
              "b": {"type": ["prim", "bool"], "stale": "use_last", "max_age": None},
              "c": {"type": ["prim", "bool"], "stale": "block", "max_age": 3},
              "lim": {"type": ["prim", "decimal"], "stale": "block", "max_age": 4}}
        d = {"table": table, "actions": [["agent", "go"], ["agent", "p"], ["agent", "q"]]}
        m = {"actions": [["agent", "go", [["eq", ["name", ["path", "x"]], ["const", ["bool", "true"]]]]],
                         ["agent", "p", [["false"]]], ["agent", "q", [["false"]]]], "form": th.FORM}
        for f in fs.values():
            f["derived"], f["monitors"] = d, m
        return fs

    compared = more = 0
    for _ in range(3000):
        odd, in_turn = rng.random() < 0.3, rng.random() < 0.6
        e = element(odd)
        fs = factors([e])
        assert th.form_reasons(fs, "agent", "go") == []
        grid = [D(x) / 2 for x in range(rng.choice([3, 4, 6, 14]))]
        act_at = rng.choice(grid[:2])
        history, t = [], act_at
        for _ in range(rng.randint(0, 4)):
            if in_turn:
                d = t + rng.choice([D(0), D("0.5"), D(1)])
                x = t = d + rng.choice([D(0), D(0), D("0.5"), D(1)])
            else:
                d = rng.choice([y for y in grid if y >= act_at])
                x = d + rng.choice([D(0), D("0.5"), D(1), D(2)])
            data = {} if rng.random() < 0.15 else amount(rng.choice(["1.00", "2.00", "4.00"]))
            if rng.random() < 0.3:
                data["lim"] = {"dec": rng.choice(["8.00", "16.00"])}
            history.append({"subject": "agent", "action": rng.choice("pq"), "decided": format(d, "f"),
                            "executed": format(x, "f"), "data": data})
        store = {}
        for f in ("a", "b", "c", "lim"):
            ts = sorted(rng.choice(grid) - (1 if rng.random() < 0.1 else 0) for _ in range(rng.randint(0, 4)))
            ts = ts if odd else sorted(set(ts))
            store[f] = {"accepted": [[format(y, "f"), {"dec": rng.choice(["8.00", "16.00"])} if f == "lim"
                                      else TRUE] for y in ts], "conflict": None}
        last = max([act_at] + [max(D(r["decided"]), D(r["executed"])) for r in history] +
                   [D(r[0]) for s in store.values() for r in s["accepted"]])
        h = last + rng.choice([D(0), D(0), D(0), D("0.25"), D("0.5"), D(1), D(2), D(5)])
        data = dict(amount("1.00"), due={"time": th.iso(int(h) - rng.choice([0, 3, 7]))})
        record = {"time": format(act_at, "f"), "data": amount("32.00") if rng.random() < 0.5 else {}}
        ages = {n: D(f["max_age"]) for n, f in fs.items() if f["stale"] == "block"}
        groups = th._groups(fs, record, history, store, h)
        tail = [(h, ("tick",), data), (h, ("act", "agent", "go"), data)]
        every = [[m + rest for m in th._merges([free] + arrivals)] for _, free, arrivals, rest in groups]
        if math_prod(len(x) for x in every) > 20000:
            continue
        want = []
        for combo in itertools.product(*every):
            entries = th._with_data([r for rows in combo for r in rows]) + tail
            v = th.derived_value(e, entries, len(entries) - 2, ages)
            if not any(th._same(v, u) for u in want):
                want.append(v)
        got = th._exact_values(e, groups, tail, ages, set(th.written(fs)))
        assert len(got) == len(want) and all(any(th._same(v, u) for u in want) for v in got), (
            e, record, history, store, h, got, want)
        compared += 1
        more += len(want) > 1
    assert compared >= 2900 and more >= 10


def math_prod(xs):
    n = 1
    for x in xs:
        n *= x
    return n


def test_orders_the_interleavings_are_every_order_that_keeps_each_sequence():
    # th._merges gives the orders that the test above takes as "every order". Here its orders are
    # compared with the permutations of all the rows that keep the order of each sequence, found
    # by trying every permutation; th._count is their number, the multinomial coefficient.
    import itertools
    for lens in ([], [0], [1], [3], [1, 1], [2, 1], [2, 2], [3, 2], [1, 1, 1], [2, 1, 1], [2, 2, 1],
                 [0, 2, 0, 1], [3, 2, 2], [4, 3], [1, 1, 1, 1, 1]):
        seqs = [[(i, k) for k in range(n)] for i, n in enumerate(lens)]
        rows = [r for s in seqs for r in s]
        brute = {p for p in itertools.permutations(rows)
                 if all([r for r in p if r[0] == i] == s for i, s in enumerate(seqs))}
        got = [tuple(m) for m in th._merges(seqs)]
        assert len(got) == len(set(got)) == len(brute) == th._count(seqs) and set(got) == brute, lens
        assert got[0] == tuple(rows), lens  # the first: the sequences one after another
    # a loop, so more rows at one exact time than Python lets calls stand in one another are listed
    assert list(th._merges([list(range(3000))])) == [list(range(3000))]
    two = list(th._merges([list(range(2500)), ["b"]]))
    assert len(two) == 2501 == th._count([list(range(2500)), ["b"]])
    assert two[0] == list(range(2500)) + ["b"] and two[-1] == ["b"] + list(range(2500))


def test_orders_every_choice_of_one_order_for_each_exact_time():
    # th._choices gives the library every choice of one listed order for each exact time. It is
    # compared here with itertools.product, which the library itself may not import
    # (tools/check_no_network.py): the same choices in the same order.
    import itertools
    for lens in ([], [0], [1], [3], [1, 1], [2, 3], [3, 1, 2], [1, 1, 1, 1], [2, 0, 2], [0, 0], [4, 3, 2, 1]):
        lists = [[(i, k) for k in range(n)] for i, n in enumerate(lens)]
        assert list(th._choices(lists)) == [list(c) for c in itertools.product(*lists)], lens
    # one order at each of 5000 exact times: one choice
    assert list(th._choices([[k] for k in range(5000)])) == [list(range(5000))]


def test_orders_only_those_that_can_change_a_factor_are_listed(tmp_path):
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT trade WHEN in_session == true",
                         f"amount : Decimal METADATA,\n  a : Boolean METADATA {USE_LAST_2H},\n"
                         f"  b : Boolean METADATA {USE_LAST_2H}",
                         "in_session := RUNNING ON ARRIVAL a WITHIN 60 SECONDS RESET ON ARRIVAL b",
                         name="many")
    ans = {"amount": "1.00", "a": NO_NEW_READING, "b": NO_NEW_READING}
    # a and b together at 13 exact times, 10 to 22: 2^13 = 8192 orders of the model. Only the
    # order at the last reset, 22, can change the phase: b, a runs since 22 (true at 30), a, b
    # does not (false): two values, from two orders
    ties = {f: {"accepted": [[th.exact(H0 + k), TRUE] for k in range(10, 23)], "conflict": None} for f in "ab"}
    assert decided(tmp_path, spec, fs, [], ties, ans, "trade", 30) == (
        held_by("in_session", "false or true", "false"), None)
    # with one more reading of b alone, at 25, the last reset is after every event: false,
    # written (entries: the activation, 27 arrivals, the decision)
    more = dict(ties, b={"accepted": ties["b"]["accepted"] + [[th.exact(H0 + 25), TRUE]], "conflict": None})
    assert decided(tmp_path, spec, fs, [], more, ans, "trade", 30) == (
        [], (30, "LAST ENTRY 29 : MONITOR 1 ALLOW"))
    # A store that accept does not make, 8 readings of a and 8 of b at one exact time: 12870
    # orders of the events and the resets at the last reset, more than the library lists
    crowd = {f: {"accepted": [[th.exact(H0 + 10), TRUE]] * 8, "conflict": None} for f in "ab"}
    assert decided(tmp_path, spec, fs, [], crowd, ans, "trade", 30) == (
        ["too many orders at one exact time: more than 5000 orders of the entries at one exact time "
         "can change the derived factor in_session"], None)
    # Another such store: 1500 readings of a and one of b at one exact time, 10. The orders of
    # the model are the 1501 places of b among the readings of a, fewer than 5000, so they are
    # listed: with b last no event follows the last reset (false, the order of the trace), with b
    # anywhere else a reading of a follows it at 10 and the phase runs at 30 (true). The library
    # before this test listed the interleavings by a function that called itself once for each
    # row, and raised RecursionError here.
    row = {"a": {"accepted": [[th.exact(H0 + 10), TRUE]] * 1500, "conflict": None},
           "b": {"accepted": [[th.exact(H0 + 10), TRUE]], "conflict": None}}
    assert decided(tmp_path, spec, fs, [], row, ans, "trade", 30) == (
        held_by("in_session", "false or true", "false"), None)


def forms_spec(tmp_path):
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN limit < spent;\n  agent MUST_NOT note WHEN false",
                         "amount : Decimal METADATA,\n  limit : Decimal METADATA MAX_AGE 2 HOURS ON_STALE BLOCK",
                         "spent := TOTAL amount ON agent pay WITHIN 60 SECONDS", name="forms")
    store, _ = th.accept(fs, {}, {"limit": Reading("100.00", H0 + 1)}, H0 + 1)
    return spec, json.loads(json.dumps(fs)), store


def decide_forms(spec, factors, store, action="pay"):
    return th.decide(factors, str(spec), {"time": th.exact(H0), "data": {}}, [], store,
                     {"amount": "1.00", "limit": NO_NEW_READING}, "agent", action, H0 + 20)


AGAIN = ": read the specification again with spec_factors"


def test_form_the_dict_of_spec_factors_has_the_form_and_is_not_held(tmp_path):
    spec, fs, store = forms_spec(tmp_path)
    assert all(set(f["monitors"]) == {"actions", "form"} and f["monitors"]["form"] == "triel-host-monitors/1"
               for f in fs.values())
    assert th.form_reasons(fs) == [] and th.form_reasons(fs, "agent", "pay") == []
    trace, _, reasons, _ = decide_forms(spec, fs, store)
    assert reasons == [] and trace is not None
    # and it is the same with every factor
    assert fs["amount"]["monitors"] == fs["limit"]["monitors"] and fs["amount"]["derived"] == fs["limit"]["derived"]


def test_form_every_other_form_of_the_monitors_is_held_with_one_reason(tmp_path):
    spec, fs, store = forms_spec(tmp_path)
    good = fs["amount"]["monitors"]
    acts = good["actions"]
    form = "triel-host-monitors/1"
    shape = ("the factors are not in the form that spec_factors writes (the key monitors is not {actions, "
             "form} with the form triel-host-monitors/1 and a list of actions [subject, action, conditions])"
             + AGAIN)
    forms = {
        "{}": {}, "no actions": {"actions": []}, "actions None": {"actions": None},
        "pairs": {"actions": [["agent", "pay"]]}, "a list": [], "a number": 7, "a string": "monitors",
        "no form": {"actions": acts}, "another form": {"actions": acts, "form": "triel-host-monitors/0"},
        "the form a number": {"actions": acts, "form": 1}, "an extra key": dict(good, extra=1),
        "an element [str, str, None]": dict(good, actions=[[x[0], x[1], None] for x in acts]),
        "an element with a number": dict(good, actions=[[1, x[1], x[2]] for x in acts]),
        "an element of four": dict(good, actions=[x + [[]] for x in acts]),
        "actions None with the form": {"actions": None, "form": form},
        "actions a dict with the form": {"actions": {}, "form": form},
        "pairs with the form": {"actions": [["agent", "pay"]], "form": form},
    }
    for name, m in forms.items():
        f = json.loads(json.dumps(fs))
        for v in f.values():
            v["monitors"] = m
        trace, _, reasons, _ = decide_forms(spec, f, store)
        assert trace is None and reasons == [shape], name
        assert th.monitor_conditions(f, "agent", "pay") is None and th.unwritten(f) == [], name
        assert th.activation(f, {"amount": "1.00", "limit": NO_NEW_READING}, H0)[2] == [shape], name
    # the key with some factors only, and with two values
    f = json.loads(json.dumps(fs))
    del f["limit"]["monitors"]
    assert decide_forms(spec, f, store)[2] == [
        "the factors are not in the form that spec_factors writes (the key monitors is not with every "
        "factor)" + AGAIN]
    f = json.loads(json.dumps(fs))
    f["limit"]["monitors"] = dict(good, actions=[])
    assert decide_forms(spec, f, store)[2] == [
        "the factors are not in the form that spec_factors writes (the values of the key monitors "
        "differ)" + AGAIN]
    # An action that the library can write (derived["actions"]) with no monitor in the key
    # monitors, or with an empty list of conditions: "no monitor" would write the decision
    # without a check of a value or of freshness
    for m in (dict(good, actions=[x for x in acts if x[1] != "pay"]),
              dict(good, actions=[[x[0], x[1], [] if x[1] == "pay" else x[2]] for x in acts])):
        f = json.loads(json.dumps(fs))
        for v in f.values():
            v["monitors"] = m
        for action in ("pay", "note"):
            assert decide_forms(spec, f, store, action)[2] == [
                "the factors are not in the form that spec_factors writes (the action agent pay of the key "
                "derived has no monitor with a condition in the key monitors)" + AGAIN]
    # no dict of factors at all
    for f in ({}, [], None, {"amount": 1}):
        assert decide_forms(spec, f, store)[2] == [
            "the factors are not in the form that spec_factors writes (not a dict of factors)" + AGAIN]


def test_form_every_other_form_of_the_derived_factors_is_held_with_one_reason(tmp_path):
    spec, fs, store = forms_spec(tmp_path)
    good = fs["amount"]["derived"]
    assert good == {"table": [["tot", ["path", "spent"], ["path", "amount"], ["sliding", 60],
                               ["act", "agent", "pay"]]], "actions": [["agent", "note"], ["agent", "pay"]]}
    shape = ("the factors are not in the form that spec_factors writes (the key derived is not {table, "
             "actions} with the derived factors as the translator writes them)" + AGAIN)
    el = good["table"][0]
    forms = {
        "{}": {}, "None": None, "a list": [], "a number": 7, "no actions": {"table": good["table"]},
        "an extra key": dict(good, extra=1), "a table that is a dict": dict(good, table={}),
        "actions that are None": dict(good, actions=None), "an action of one name": dict(good, actions=[["agent"]]),
        "an action with a number": dict(good, actions=[["agent", 1]]),
        "an element that is a number": dict(good, table=[7]), "an empty element": dict(good, table=[[]]),
        "an element without its parts": dict(good, table=[["tot", ["path", "spent"]]]),
        "a name that is no path": dict(good, table=[["tot", "spent"] + el[2:]]),
        "a window with a string": dict(good, table=[el[:3] + [["sliding", "60"]] + el[4:]]),
        "an event of one part": dict(good, table=[el[:4] + [["act"]]]),
        "an event that is a string": dict(good, table=[el[:4] + ["pay"]]),
        "a duration that is a string": dict(good, table=[["recent", ["path", "spent"], ["act", "agent", "pay"], "60"]]),
        "an action with arguments that cannot be printed": dict(
            good, table=[el[:4] + [["act", "agent", ["call", "pay", ["path", 1]]]]]),
    }
    for name, d in forms.items():
        f = json.loads(json.dumps(fs))
        for v in f.values():
            v["derived"] = d
        for action in ("pay", "note"):
            trace, _, reasons, _ = decide_forms(spec, f, store, action)
            assert trace is None and reasons == [shape], name
        assert th.derived(f) is None and th.derived_names(f) == [] and th.unwritten(f) == [], name
    # the key with some factors only, and with two values
    f = json.loads(json.dumps(fs))
    del f["limit"]["derived"]
    assert decide_forms(spec, f, store)[2] == [
        "the factors are not in the form that spec_factors writes (the key derived is not with every "
        "factor)" + AGAIN]
    f = json.loads(json.dumps(fs))
    f["limit"]["derived"] = dict(good, actions=[["agent", "pay"]])
    assert decide_forms(spec, f, store)[2] == [
        "the factors are not in the form that spec_factors writes (the values of the key derived "
        "differ)" + AGAIN]
    # The key with no factor: the dict reads as one of a specification without a block DERIVED,
    # but the monitors of pay read spent, which is then neither a factor nor a derived factor:
    # held. note, whose monitor reads no name, is decided: this dict is not told from that of a
    # specification without the block.
    f = json.loads(json.dumps(fs))
    for v in f.values():
        del v["derived"]
    assert decide_forms(spec, f, store)[2] == [
        "the factors are not in the form that spec_factors writes (the monitors of agent pay read spent, "
        "which is neither a declared factor nor a derived factor of the dict)" + AGAIN]
    assert decide_forms(spec, f, store, "note")[2] == []
    # an element of a kind that this library does not compute passes the form; the decision that
    # reads it is held by its value (derived_value), as before
    f = json.loads(json.dumps(fs))
    for v in f.values():
        v["derived"] = dict(good, table=[["median", ["path", "spent"], ["path", "amount"]]])
    assert decide_forms(spec, f, store)[2] == [
        "derived factor spent: a kind of derived factor that this library does not compute: median"]


def test_form_an_argument_of_an_action_that_the_translator_does_not_write_is_held(tmp_path):
    # The form of an event with arguments is checked with show_action of the translator, which
    # computes ten to the power of the decimal places of an argument ["dec", m, k]: with a float
    # there it raises OverflowError, and with a great whole number it does not end. Each is held
    # as another form, with no exception, by decide and by the activation; so is an argument that
    # is no list.
    spec, fs, store = forms_spec(tmp_path)
    good = fs["amount"]["derived"]
    el = good["table"][0]
    shape = ("the factors are not in the form that spec_factors writes (the key derived is not {table, "
             "actions} with the derived factors as the translator writes them)" + AGAIN)

    def with_event(*args):
        f = json.loads(json.dumps(fs))
        for v in f.values():
            v["derived"] = dict(good, table=[el[:4] + [["act", "agent", ["action", "pay"] + list(args)]]])
        return f
    others = {"a float": ["dec", 1, 1e308], "a great whole number": ["dec", 1, 10 ** 11],
              "one place too many": ["dec", 0, 4301], "below zero": ["dec", 5, -1], "true": ["dec", 5, True],
              "a number in a string": ["dec", "5", 2], "of two parts": ["dec", 5], "of four parts": ["dec", 5, 2, 0],
              "no list": 5, "an empty list": [], "a string": "dec", "an object": {"dec": 1}}
    for name, arg in others.items():
        f = with_event(["int", 1], arg)
        for action in ("pay", "note"):
            trace, _, reasons, _ = decide_forms(spec, f, store, action)
            assert trace is None and reasons == [shape], name
        assert th.activation(f, {"amount": "1.00", "limit": NO_NEW_READING}, H0)[2] == [shape], name
        assert th.derived(f) is None and th.unwritten(f) == [], name
    # The forms of argument that the translator writes are in the form; so is a zero with 4300
    # places, the most that the check lets through to show_action (the translator reads a literal
    # of at most 4300 digits, so it writes at most 4299 places, and such an argument is in the
    # form). The action is then held for another reason: the library writes no action with
    # arguments.
    assert th.form_reasons(with_event(["dec", 1, 4299]), "agent", "pay") == []
    f = with_event(["dec", 1250, 2], ["int", 5], ["bool", "true"], ["str", "a"], ["path", "amount"],
                   ["time", 0], ["dec", 0, 4300])
    assert th.form_reasons(f, "agent", "pay") == []
    unwritten = ('derived factor spent: the event agent pay(12.5, 5, true, "a", amount, 0, 0) has arguments, '
                 "and this library writes an action without its arguments: the trace never has the event")
    assert th.unwritten(f) == [unwritten]
    trace, _, reasons, _ = decide_forms(spec, f, store)
    assert trace is None and reasons == [unwritten]
    assert th.activation(f, {"amount": "1.00", "limit": NO_NEW_READING}, H0)[2] == [unwritten]


def test_form_values_that_json_cannot_hold_end_without_an_exception(tmp_path):
    # Values that a dict kept as JSON never has. A list of conditions that contains itself: the
    # names that it reads are found, each list is read once. Values of a key that cannot be
    # compared (a NaN of Decimal that signals raises InvalidOperation when it is compared): they
    # read as values that differ.
    spec, fs, store = forms_spec(tmp_path)
    f = json.loads(json.dumps(fs))
    loop = [["path", "spent"]]
    loop.append(loop)
    m = dict(f["amount"]["monitors"], actions=[[x[0], x[1], loop if x[1] == "pay" else x[2]]
                                               for x in f["amount"]["monitors"]["actions"]])
    for v in f.values():
        v["monitors"] = m
    assert th.names_read(loop) == {"spent"}
    assert th.form_reasons(f, "agent", "pay") == []
    assert th.scope(f, th.monitor_conditions(f, "agent", "pay"))[0] == f["amount"]["derived"]["table"]
    trace, _, reasons, _ = decide_forms(spec, f, store)
    assert reasons == [] and trace is not None  # the monitors are read from the specification
    for key in ("monitors", "derived"):
        f = json.loads(json.dumps(fs))
        for v in f.values():
            v[key] = Decimal("sNaN")
        assert decide_forms(spec, f, store)[2] == [
            f"the factors are not in the form that spec_factors writes (the values of the key {key} "
            "differ)" + AGAIN]
        assert th.activation(f, {"amount": "1.00", "limit": NO_NEW_READING}, H0)[2] == [
            f"the factors are not in the form that spec_factors writes (the values of the key {key} "
            "differ)" + AGAIN]


def test_form_random_values_under_the_two_keys_never_raise(tmp_path):
    # 4,000 dicts of spec_factors with random changes under "monitors" and "derived" (a part
    # replaced by a number, a string, a list or an object, also by a piece that is nearly in the
    # form; a part taken out, doubled, or put in a list; the key with every factor, with some,
    # with values that differ, with none), for a specification with six derived factors (TOTAL,
    # RUNNING ... RESET ON, RECENT, COUNT, SUM and OVER), a history and a store: form_reasons,
    # activation and decide end without an exception, a decision is written only when
    # form_reasons has no reason, and the reason of form_reasons is the first reason of decide.
    import copy
    import random
    spec, fs = hold_spec(
        tmp_path, "agent MUST_NOT pay WHEN 10.00 < spent;\n  agent MUST_NOT note WHEN in_session == true;\n"
        "  agent MUST_NOT ask WHEN recent == true;\n  agent MUST_NOT book WHEN 2 < booked;\n"
        "  agent MUST_NOT send WHEN DEFAULT(ok, false) == false;\n  agent MUST_NOT add WHEN 5.00 < s;\n"
        "  agent MUST_NOT rest WHEN quiet == true",
        f"amount : Decimal METADATA,\n  al : Boolean METADATA {USE_LAST_2H},\n"
        "  ok : Boolean METADATA MAX_AGE 3 SECONDS ON_STALE BLOCK",
        "spent := TOTAL amount ON agent pay WITHIN 3 SECONDS,\n"
        "  in_session := RUNNING ON agent pay WITHIN 4 SECONDS RESET ON ARRIVAL al,\n"
        "  recent := RECENT ON ARRIVAL al WITHIN 2 SECONDS,\n"
        "  booked := COUNT ON agent book PER 5 SECONDS OFFSET 1 SECONDS,\n"
        "  s := SUM amount ON ARRIVAL al WITHIN 5 SECONDS,\n"
        "  quiet := OVER ON ARRIVAL al AFTER 3 SECONDS", name="fuzz")
    actions = ["pay", "note", "ask", "book", "send", "add", "rest"]
    mon, der = fs["amount"]["monitors"], fs["amount"]["derived"]
    form = "triel-host-monitors/1"
    rng = random.Random(20261210)
    D = Decimal
    atoms = [None, True, False, 0, 1, -1, 2, 60, 10 ** 11, 10 ** 400, -10 ** 400, 1e308, float("nan"),
             float("inf"), 0.5, "", "path", "act", "arrive", "dec", "int", "action", "sliding", "calendar",
             "sum", "tot", "cnt", "recent", "running", "over", "since", "past", "other", "agent", "pay", "al",
             "ok", "amount", "spent", form, "triel-host-monitors/2", "actions", "form", "table"]
    pieces = [[], {}, [[]], ["path"], ["path", "x"], ["path", "amount"], ["path", "al"], ["path", "ok"],
              ["dec", 1, 10 ** 11], ["dec", 1, 1e308], ["dec", 0, 5000], ["dec", 5, -1], ["dec", 1250, 2],
              ["action", "pay", ["dec", 1, 1e308]], ["action", "pay", ["dec", 0, 10 ** 11]],
              ["action", "pay", ["int", 5]], ["action", "pay", ["bool", "true"]], ["action", "pay", 5],
              ["action", "pay", ["str", ["a", "b"]]], ["action", "pay", ["int", 10 ** 5000]],
              ["action", "pay", {"0": "dec"}], ["action", 5], ["action"],
              ["act", "agent", "pay"], ["act", "agent", ["action", "pay", ["int", 5]]],
              ["act", "agent", ["action", "pay", ["dec", 1, 10 ** 11]]], ["act", "agent", "nothing"],
              ["arrive", "al"], ["arrive", "ok"], ["arrive", "amount"], ["arrive", "nobody"], ["arrive"],
              ["calendar", 0, 0], ["calendar", 5, 10 ** 400], ["calendar", -5, 1], ["calendar", 5, 1],
              ["calendar", 10 ** 400, 0], ["sliding", -1], ["sliding", 0], ["sliding", 10 ** 2000],
              ["sliding", True], ["sliding", 1.5], ["sliding"],
              ["past", ["path", "late"], ["path", "ok"], 10 ** 2000],
              ["past", ["path", "late"], ["path", "amount"], 1],
              ["sum", ["path", "z"], ["path", "ok"], ["sliding", 5], ["arrive", "al"]],
              ["tot", ["path", "z"], ["path", "al"], ["calendar", 3, 0], ["arrive", "ok"]],
              ["sum", ["path", "z"], ["path", "amount", "x"], ["sliding", 5], ["act", "agent", "pay"]],
              ["since", ["path", "z"], ["arrive", "al"], ["arrive", "ok"], 10 ** 400],
              ["since", ["path", "z"], ["act", "agent", "pay"], ["act", "agent", "pay"], -1],
              ["cnt", ["path", "z"], ["calendar", 0, 0], ["arrive", "al"]],
              ["cnt", ["path", "z"], ["calendar", 1, 0], ["act", "agent", "book"]],
              ["recent", ["path", "z"], ["arrive", "ok"], 10 ** 400],
              ["unknown", ["path", "z"], 1, 2, 3], ["unknown", ["path", "spent"]],
              {"actions": [], "form": form}, {"actions": None, "form": form}, {"table": [], "actions": []},
              {"table": None, "actions": []}, ["agent", "pay", []], ["agent", "pay", None], ["agent", "pay"],
              ["agent", "pay", [["path", "nobody"]]], ["agent", "pay", [["path", "z"]]]]

    def nodes(x, path=()):
        yield path
        for k, y in (enumerate(x) if isinstance(x, list) else x.items() if isinstance(x, dict) else ()):
            yield from nodes(y, path + (k,))

    def get(x, path):
        for k in path:
            x = x[k]
        return x

    def put(root, path, v):
        if not path:
            return v
        get(root, path[:-1])[path[-1]] = v
        return root

    def value(depth=0):
        r = rng.random()
        if r < 0.45 or depth > 3:
            return rng.choice(atoms)
        if r < 0.8:
            return copy.deepcopy(rng.choice(pieces))
        if r < 0.9:
            return [value(depth + 1) for _ in range(rng.randint(0, 4))]
        return {rng.choice(["actions", "form", "table", "x", "0"]): value(depth + 1) for _ in range(rng.randint(0, 3))}

    def changed(x):
        x = copy.deepcopy(x)
        for _ in range(rng.choice([1, 1, 1, 2, 3])):
            ps = list(nodes(x))
            path = rng.choice(ps)
            op = rng.random()
            if op < 0.5 or not path:
                x = put(x, path, copy.deepcopy(get(x, rng.choice(ps))) if rng.random() < 0.25 else value())
                continue
            parent = get(x, path[:-1])
            if op < 0.65:
                del parent[path[-1]]
            elif op < 0.8 and isinstance(parent, list):
                parent.insert(rng.randrange(len(parent) + 1), copy.deepcopy(parent[path[-1]]))
            elif op < 0.9 and isinstance(parent, list):
                rng.shuffle(parent)
            else:
                x = put(x, path, [copy.deepcopy(get(x, path))])
        return x

    def install(f, key, v, how):
        names = list(f)
        for n in names:
            f[n][key] = copy.deepcopy(v) if how == "copies" else v
        if how == "some":
            del f[names[0]][key]
        elif how == "differ":
            f[names[-1]][key] = value()
        elif how == "none":
            for n in names:
                del f[n][key]

    record = {"time": th.exact(H0), "data": {"amount": {"dec": "1.00"}}}
    count = {"written": 0, "form": 0, "other": 0, "in the form and changed": 0}
    for _ in range(4000):
        f = {k: {a: b for a, b in v.items() if a not in ("monitors", "derived")} for k, v in fs.items()}
        how = ["all"] * 6 + ["copies", "some", "differ", "none"]
        install(f, "monitors", changed(mon) if rng.random() < 0.6 else copy.deepcopy(mon), rng.choice(how))
        install(f, "derived", changed(der) if rng.random() < 0.7 else copy.deepcopy(der), rng.choice(how))
        history, t = [], D(0)
        for _ in range(rng.randint(0, 3)):
            t += rng.choice([D(0), D("0.5"), D(1), D(2)])
            e = t + rng.choice([D(0), D("0.5"), D(1)])
            history.append({"subject": "agent", "action": rng.choice(actions), "decided": th.exact(H0 + t),
                            "executed": th.exact(H0 + e),
                            "data": {"amount": {"dec": rng.choice(["1.00", "4.00"])}}})
            t = e
        store = {"al": {"accepted": [[th.exact(H0 + D(x)), True] for x in sorted(rng.sample(
            ["-1", "0", "0.5", "1", "1.5", "2", "3", "4"], rng.randint(0, 3)), key=D)], "conflict": None},
            "ok": {"accepted": [[th.exact(H0 + D(x)), True] for x in sorted(rng.sample(
                ["-0.5", "0", "0.5", "1", "2", "3.5"], rng.randint(0, 2)), key=D)], "conflict": None}}
        answers = {"amount": rng.choice(["1.00", "6.00"]), "al": NO_NEW_READING, "ok": NO_NEW_READING}
        action = rng.choice(actions + ["nothing"])
        h = H0 + t + rng.choice([D(0), D("0.5"), D(1), D(3)])
        whole, mine = th.form_reasons(f), th.form_reasons(f, "agent", action)
        assert len(mine) <= 1 and (not whole or mine == whole)
        assert th.activation(f, answers, H0, {})[2][:len(whole)] == whole
        trace, _, reasons, _ = th.decide(f, str(spec), record, history, store, answers, "agent", action, h)
        assert (trace is None) == bool(reasons) and reasons[:len(mine)] == mine
        assert not (mine and trace is not None)
        count["form" if mine else "other" if reasons else "written"] += 1
        count["in the form and changed"] += not mine and not all(
            x.get("monitors") == mon and x.get("derived") == der for x in f.values())
    assert count["written"] >= 300 and count["form"] >= 3000 and count["other"] >= 200
    assert count["in the form and changed"] >= 300


def test_reading_before_the_activation_over_on_arrival_is_written_at_a_late_clock(tmp_path):
    # quiet := OVER ON ARRIVAL hb AFTER 30 SECONDS and a reading 0.2 s before the activation: by
    # the exact times the phase is over 29.8 s after the activation. The trace has the arrive
    # entry of the reading right after entry 0, at its time, so there the phase is over when the
    # decision is more than 30 s after the activation. (The library of the second part of stage
    # 2.6e wrote no such entry: quiet was false in the trace for ever, and every decision after
    # 29.8 s was held, at any clock.)
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN quiet == false",
                         f"amount : Decimal METADATA,\n  hb : Boolean METADATA {USE_LAST_2H}",
                         "quiet := OVER ON ARRIVAL hb AFTER 30 SECONDS", name="over_pre")
    store, reasons = th.accept(fs, {}, {"hb": Reading(True, H0 - Decimal("0.2"))}, H0)
    assert reasons == []
    ans = {"amount": "1.00", "hb": NO_NEW_READING}
    # at 20: running both ways (20.2 s and 20 s): quiet false, the monitor blocks
    assert decided(tmp_path, spec, fs, [], store, ans, "pay", 20) == (
        [], (20, "LAST ENTRY 3 : MONITOR 1 BLOCK"))
    # at 29.9 and at 30: over by the exact times (30.1 s, 30.2 s), running in the trace at 30
    # (30 s, not more): held, and the hold ends by the clock
    for h in ("29.9", 30):
        assert decided(tmp_path, spec, fs, [], store, ans, "pay", h) == (
            held_by("quiet", "true", "false"), None)
    # at 30.5, written at 31, and at every later clock: over both ways, allowed
    assert decided(tmp_path, spec, fs, [], store, ans, "pay", "30.5") == (
        [], (31, "LAST ENTRY 3 : MONITOR 1 ALLOW"))
    assert decided(tmp_path, spec, fs, [], store, ans, "pay", 3600) == (
        [], (3600, "LAST ENTRY 3 : MONITOR 1 ALLOW"))
    trace = th.decide(fs, str(spec), {"time": th.exact(H0), "data": {}}, [], store, ans, "agent", "pay",
                      H0 + 3600)[0]
    assert trace["entries"][1] == {"time": ACT, "event": {"kind": "arrive", "factor": "hb"},
                                   "data": {"hb": TRUE}}
    # a later reading, at 50, is not the first arrival: at 60 the phase is over both ways
    store2, _ = th.accept(fs, store, {"hb": Reading(True, H0 + 50)}, H0 + 50)
    assert decided(tmp_path, spec, fs, [], store2, ans, "pay", 60) == (
        [], (60, "LAST ENTRY 4 : MONITOR 1 ALLOW"))
    # The bounds above are those of an activation at a whole second. With the activation 0.6 s
    # after one and the reading 0.2 s before it, at 0.4 s, the decisions 29.85 s, 29.9 s and 30 s
    # after the activation (at 30.45, 30.5 and 30.6) are over by the exact times (30.05 s and
    # more after the reading) and in the trace, which has the reading at 0 and the decision at
    # 31: none of them is held.
    late = {"time": th.exact(H0 + Decimal("0.6")), "data": {}}
    store06, reasons = th.accept(fs, {}, {"hb": Reading(True, H0 + Decimal("0.4"))}, H0 + Decimal("0.6"))
    assert reasons == []
    for h in ("30.45", "30.5", "30.6"):
        trace, _, reasons, _ = th.decide(fs, str(spec), late, [], store06, ans, "agent", "pay",
                                         H0 + Decimal(h))
        assert reasons == [] and trace["entries"][-1]["time"] == "2026-11-13T09:00:31Z"
        assert [x["time"] for x in trace["entries"][:2]] == [ACT, ACT]
        assert run_trace(tmp_path, spec, trace["entries"])[1][-1] == "LAST ENTRY 3 : MONITOR 1 ALLOW"
    # An older reading before the activation, 40 s before it, has no entry: at 20 the phase is
    # over by the exact times (60 s) and running in the trace (20 s after the entry of the latest
    # one): held, until 30 s after the activation
    old = {"hb": {"accepted": [[th.exact(H0 - 40), TRUE]] + store["hb"]["accepted"], "conflict": None}}
    assert decided(tmp_path, spec, fs, [], old, ans, "pay", 20) == (held_by("quiet", "true", "false"), None)
    assert decided(tmp_path, spec, fs, [], old, ans, "pay", 31) == (
        [], (31, "LAST ENTRY 3 : MONITOR 1 ALLOW"))


def test_readings_before_the_activation_are_entries_in_the_order_of_their_exact_times(tmp_path):
    # a, b and c are factors whose arrival a derived factor reads, each with a reading before the
    # activation, which is 0.4 s after a whole second: the entries after entry 0 are those
    # readings in the order of their exact times (b 7.4 s, a 2.4 s, c 0.4 s before it), not of the
    # names, at the time of entry 0; an older reading of a has no entry. d is under USE_LAST and
    # no derived factor reads its arrival: the library does not write its arrivals, and its
    # reading before the activation has no entry.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT trade WHEN n == true",
                         f"amount : Decimal METADATA,\n  a : Boolean METADATA {USE_LAST_2H},\n"
                         f"  b : Boolean METADATA {USE_LAST_2H},\n  c : Boolean METADATA {USE_LAST_2H},\n"
                         f"  d : Boolean METADATA {USE_LAST_2H}",
                         "n := RECENT ON ARRIVAL a WITHIN 5 SECONDS,\n  m := COUNT ON ARRIVAL b WITHIN 5 SECONDS,\n"
                         "  k := COUNT ON ARRIVAL c WITHIN 5 SECONDS", name="pre_order")
    assert th.written(fs) == ["a", "b", "c"]
    store = {"a": {"accepted": [[th.exact(H0 - 9), TRUE], [th.exact(H0 - 2), {"bool": False}]], "conflict": None},
             "b": {"accepted": [[th.exact(H0 - 7), TRUE]], "conflict": None},
             "c": {"accepted": [[th.exact(H0), TRUE]], "conflict": None},
             "d": {"accepted": [[th.exact(H0 - 1), TRUE]], "conflict": None}}
    ans = {"amount": "1.00", "a": NO_NEW_READING, "b": NO_NEW_READING, "c": NO_NEW_READING,
           "d": NO_NEW_READING}
    first = [(ACT, None, {}), (ACT, "b", {"b": TRUE}), (ACT, "a", {"b": TRUE, "a": {"bool": False}}),
             (ACT, "c", {"b": TRUE, "a": {"bool": False}, "c": TRUE})]

    def entries(activated, st):
        trace, _, reasons, _ = th.decide(fs, str(spec), {"time": th.exact(activated), "data": {}}, [], st,
                                         ans, "agent", "trade", H0 + 10)
        assert reasons == [] and len(trace["entries"]) == 6  # the four, the tick and the action
        return [(x["time"], x["event"].get("factor"), x["data"]) for x in trace["entries"][:4]]
    assert entries(H0 + Decimal("0.4"), store) == first
    # With the activation at the whole second the reading of c is stamped at the activation
    # itself: its entry is the arrival at that exact time, after the entries of the readings
    # before the activation. A factor with a reading stamped at the activation has no entry for a
    # reading before it: with a reading of c 3 s before the activation too, the entries are the
    # same, and the one of c has the reading at the activation (true, not false).
    assert entries(H0, store) == first
    both = dict(store, c={"accepted": [[th.exact(H0 - 3), {"bool": False}], [th.exact(H0), TRUE]],
                          "conflict": None})
    assert entries(H0, both) == first


def test_reading_at_the_activation_holds_a_sum_on_arrival_for_its_window_or_period(tmp_path):
    # A reading of al stamped exactly at the activation, and a sum of amount over the arrivals of
    # al; amount is 1.00 at the activation and at every decision, the limit 100.00 is never
    # reached. By the exact times the arrival comes before the activation (the reading is in the
    # data of entry 0), where amount has no value yet: a sum over a window or a period that has
    # this arrival has no value. In the trace the arrive entry stands after entry 0 and has its
    # data: there the sum is 1.00, and the total, which adds the amount of the decision, 2.00. So
    # a decision that reads the sum is held while the arrival is in the window or the period,
    # unless the sum has no value in the trace either (the sessions at_none, at_unpaid, at_ping).
    factors = f"amount : Decimal METADATA,\n  al : Boolean METADATA {USE_LAST_2H}"
    allow, block = "LAST ENTRY 3 : MONITOR 1 ALLOW", "LAST ENTRY 3 : MONITOR 1 BLOCK"
    pay = "agent MUST_NOT pay WHEN 100.00 < s"

    def session(name, derived, amount="1.00", reading=Reading(True, H0), later=NO_NEW_READING,
                paid="1.00", terms=pay, history=()):
        spec, fs = hold_spec(tmp_path, terms, factors, derived, name=name)
        record, store, reasons = th.activation(fs, {"amount": amount, "al": reading}, H0)
        assert reasons == [] and ("al" in record["data"]) == (reading is not NO_NEW_READING)

        def at(h):
            trace, _, reasons, _ = th.decide(fs, str(spec), record, list(history), store,
                                             {"amount": paid, "al": later}, "agent", "pay",
                                             H0 + Decimal(str(h)))
            return reasons or run_trace(tmp_path, spec, trace["entries"])[1][-1]
        return at
    # WITHIN 60 SECONDS: held to 60 s after the activation; at 60.5 the arrival is out of the
    # window both ways (the trace is written at 61): the sum is 0, the total 1.00, allowed
    at = session("at_sum", "s := SUM amount ON ARRIVAL al WITHIN 60 SECONDS")
    assert [at(h) for h in (5, 60)] == [held_by("s", "no value", "1.00")] * 2 and at("60.5") == allow
    at = session("at_tot", "s := TOTAL amount ON ARRIVAL al WITHIN 60 SECONDS")
    assert [at(h) for h in (5, 60)] == [held_by("s", "no value", "2.00")] * 2 and at("60.5") == allow
    # PER 1 DAY: the day of the activation, at 09:00:00Z, ends 54,000 s after it. Held to its
    # last second, written in the next day
    at = session("at_day", "s := SUM amount ON ARRIVAL al PER 1 DAY")
    assert [at(h) for h in (5, 53999)] == [held_by("s", "no value", "1.00")] * 2 and at(54000) == allow
    # Not held when amount has no value at the activation: the sum has no value both ways, the
    # trace is written, and the monitor blocks while the arrival is in the window
    at = session("at_none", "s := SUM amount ON ARRIVAL al WITHIN 60 SECONDS", amount=None)
    assert (at(5), at(60), at("60.5")) == (block, block, allow)
    # Not held for a reading stamped after the activation, here 0.5 s after it and given at the
    # decision: its arrival has the amount of the activation both ways, the sum is 1.00
    at = session("at_later", "s := SUM amount ON ARRIVAL al WITHIN 60 SECONDS", reading=NO_NEW_READING,
                 later=Reading(True, H0 + Decimal("0.5")))
    assert (at(5), at(60), at("60.5")) == (allow, allow, allow)
    # Not held either when the trace gives the sum no value for another entry. A total adds the
    # amount of the decision: decided without an amount it has no value both ways, also when the
    # arrival has left the window
    at = session("at_unpaid", "s := TOTAL amount ON ARRIVAL al WITHIN 60 SECONDS", paid=None)
    assert (at(5), at(60), at("60.5")) == (block, block, block)
    # A sum: ping was decided and executed at 10 without an amount, and a reading of al stamped
    # 20 is given at the decision at 30. Its arrive entry has the data of the act of ping, so
    # the amount has no value there, by the exact times and in the trace (entries 0 to 6: the
    # activation, the arrival at it, the tick and the act of ping, the arrival at 20, the tick
    # and the act of pay). Without that reading the decision at 30 is held as above
    two = pay + ";\n  agent MUST_NOT ping WHEN false"
    pinged = [rec("ping", 10, 10, {"al": {"bool": True}})]
    at = session("at_ping", "s := SUM amount ON ARRIVAL al WITHIN 60 SECONDS", terms=two, history=pinged,
                 later=Reading(True, H0 + 20))
    assert at(30) == "LAST ENTRY 6 : MONITOR 1 BLOCK"
    at = session("at_ping_held", "s := SUM amount ON ARRIVAL al WITHIN 60 SECONDS", terms=two,
                 history=pinged)
    assert at(30) == held_by("s", "no value", "1.00")


def test_placed_a_session_has_the_tick_of_each_record_where_its_own_trace_had_it(tmp_path):
    # spent := TOTAL amount ON agent pay WITHIN 60 SECONDS, payments of 6.00 and a limit of 10.00.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN 10.00 < spent", "amount : Decimal METADATA",
                         "spent := TOTAL amount ON agent pay WITHIN 60 SECONDS", name="placed")
    record = {"time": th.exact(H0), "data": {}}
    pair = {"monitors": [1], "composite_prohibitions": [], "monitor_actions": {"1": "pay"}}
    seq, history, n = {}, [], [0]

    def report(trace, last):
        n[0] += 1
        p = tmp_path / f"session{n[0]}.json"
        p.write_text(json.dumps(trace), encoding="utf-8")
        return triel.check(str(spec), str(p), last=last)

    def step(seq, history, h, executed):
        ticket, _, reasons = th.decide_next(seq, fs, str(spec), record, history, {}, {"amount": "6.00"},
                                            "agent", "pay", H0 + Decimal(h))
        assert reasons == []
        code, lines = report(ticket["trace"], True)
        out = json.dumps([triel.report_json(x) for x in lines])
        reasons, seq = th.admit(seq, ticket, code, out, "", pair, 10)
        assert reasons == [] and seq["pending"]["placed"] == ticket["placed"]
        seq, history = th.settle(seq, history, ticket, H0 + Decimal(executed))
        return seq, history, ticket

    # 1. decided at 10 and executed at 10: its trace has its tick at 10
    seq, history, t1 = step(seq, history, "10", "10")
    assert t1["placed"] == "2026-11-13T09:00:10Z" and history[0]["placed"] == t1["placed"]
    # 2. decided at 70.5: by the exact times the payment at 10 is 60.5 s old, out of the window:
    # spent is 6.00. Its trace is written at 71, where the payment is 61 s old: 6.00, allowed.
    seq, history, t2 = step(seq, history, "70.5", "70.6")
    assert t2["placed"] == "2026-11-13T09:01:11Z" == t2["trace"]["entries"][-1]["time"]
    assert history[1] == {"subject": "agent", "action": "pay", "decided": th.exact(H0 + Decimal("70.5")),
                          "executed": th.exact(H0 + Decimal("70.6")), "data": amount("6.00"),
                          "placed": "2026-11-13T09:01:11Z"}
    # 3. a later trace, decided at 200: the tick of record 1 is at its "placed", 71, and its act
    # right after it, at the same time; there the payment at 10 is 61 s old, and no monitor
    # blocks an entry whose action was allowed
    ticket, _, reasons = th.decide_next(seq, fs, str(spec), record, history, {}, {"amount": "6.00"}, "agent",
                                        "pay", H0 + 200)
    assert reasons == []
    es = ticket["trace"]["entries"]
    assert [(x["time"][-6:-1], x["event"]["kind"]) for x in es] == [
        ("00:00", "activate"), ("00:10", "tick"), ("00:10", "act"), ("01:11", "tick"), ("01:11", "act"),
        ("03:20", "tick"), ("03:20", "act")]
    code, lines = report(ticket["trace"], False)
    assert code == 0 and "MONITOR 1 : ENTRY 2 ALLOW ENTRY 4 ALLOW ENTRY 6 ALLOW" in lines
    assert not any("BREACHED" in x for x in lines)
    # A host that keeps no "placed" (hosts/claude-code/gate.py): the tick of record 1 is at its
    # decision rounded down, 70, where the payment at 10 is 60 s old, in the window: the later
    # trace shows 12.00 and a BLOCK at entry 4, whose action was allowed. The decision at 200
    # is still decided by its own values, which are those of the exact times.
    bare = [{k: v for k, v in x.items() if k != "placed"} for x in history]
    trace, _, reasons, _ = th.decide(fs, str(spec), record, bare, {}, {"amount": "6.00"}, "agent", "pay",
                                     H0 + 200)
    assert reasons == [] and [x["time"][-6:-1] for x in trace["entries"]] == [
        "00:00", "00:10", "00:10", "01:10", "01:10", "03:20", "03:20"]
    code, lines = report(trace, False)
    assert "MONITOR 1 : ENTRY 2 ALLOW ENTRY 4 BLOCK ENTRY 6 ALLOW" in lines
    assert any("BREACHED" in x for x in lines)
    assert report(trace, True)[1][-1] == "LAST ENTRY 6 : MONITOR 1 ALLOW"


def test_placed_an_entry_between_the_decision_and_the_execution_comes_after_the_act(tmp_path):
    # in_session := RUNNING ON agent open WITHIN 120 SECONDS RESET ON ARRIVAL alarm. open decided
    # at 10.4 and executed at 12.5; a reading of alarm at 11. By the exact times the reset at 11 is
    # before the event at 12.5: running, true.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT trade WHEN in_session == true;\n  agent MUST_NOT open WHEN false",
                         "amount : Decimal METADATA,\n  alarm : Boolean METADATA MAX_AGE 2 HOURS ON_STALE BLOCK",
                         "in_session := RUNNING ON agent open WITHIN 120 SECONDS RESET ON ARRIVAL alarm",
                         name="placed_between")
    store, _ = th.accept(fs, {}, {"alarm": Reading(True, H0 + 11)}, H0 + 11)
    ans = {"amount": "1.00", "alarm": NO_NEW_READING}
    # without "placed": the tick at 10, the arrival at 11, a second tick and the act at 12: true
    # in the trace too, and the monitor blocks
    hist = [rec("open", "10.4", "12.5", amount("1.00"))]
    assert decided(tmp_path, spec, fs, hist, store, ans, "trade", 20) == (
        [], (20, "LAST ENTRY 6 : MONITOR 1 BLOCK"))
    # with "placed" 11, the decision rounded up: the tick at 11 and the act right after it, then
    # the arrival, also at 11: in the trace the reset is after the event, false: held, with the
    # reason of a hold by value (until the 120 s are over)
    hist = [dict(hist[0], placed="2026-11-13T09:00:11Z")]
    assert decided(tmp_path, spec, fs, hist, store, ans, "trade", 20) == (
        held_by("in_session", "true", "false"), None)
    trace = th.decide(fs, str(spec), {"time": th.exact(H0), "data": {}}, hist, store, ans, "agent", "open",
                      H0 + 20)[0]
    assert [(x["time"][-3:-1], x["event"]["kind"]) for x in trace["entries"]] == [
        ("00", "activate"), ("11", "tick"), ("11", "act"), ("11", "arrive"), ("20", "tick"), ("20", "act")]
    # Every entry is at the greater of its own time and the time of the entry before it: a
    # reading at 10.9, after the decision, has its entry after the act, at 11 and not at 10
    store2 = {"alarm": {"accepted": [[th.exact(H0 + Decimal("10.9")), TRUE]], "conflict": None}}
    trace = th.decide(fs, str(spec), {"time": th.exact(H0), "data": {}}, hist, store2, ans, "agent", "open",
                      H0 + 20)[0]
    assert [(x["time"][-3:-1], x["event"]["kind"]) for x in trace["entries"]] == [
        ("00", "activate"), ("11", "tick"), ("11", "act"), ("11", "arrive"), ("20", "tick"), ("20", "act")]
    assert run_trace(tmp_path, spec, trace["entries"])[0] == 0


def test_placed_a_record_whose_placed_its_trace_could_not_have_is_held(tmp_path):
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN confirms < 1;\n  agent MUST_NOT confirm WHEN false",
                         "amount : Decimal METADATA", "confirms := COUNT ON agent confirm WITHIN 60 SECONDS",
                         name="placed_wrong")
    ans = {"amount": "1.00"}

    def reasons(history):
        return th.decide(fs, str(spec), {"time": th.exact(H0), "data": {}}, history, {}, ans, "agent", "pay",
                         H0 + 20)[2]
    one = rec("confirm", "10.4", 11, amount("1.00"))
    # the decision at 10.4 rounded down, 10, and rounded up, 11, are the two times its tick can have
    for p in ("2026-11-13T09:00:10Z", "2026-11-13T09:00:11Z"):
        assert reasons([dict(one, placed=p)]) == []
    assert reasons([dict(one, placed="2026-11-13T09:00:12Z")]) == [
        "record 0 (agent confirm): placed 2026-11-13T09:00:12Z is neither its decision, "
        "2026-11-13T09:00:10.4Z, rounded down nor rounded up"]
    for p in ("2026-11-13T09:00:11.5Z", "soon", None, 1794560411, "2026-13-13T09:00:11Z"):
        assert reasons([dict(one, placed=p)]) == [
            f"record 0 (agent confirm): placed {p!r} is not a time in whole seconds as a trace writes it "
            "(2026-11-13T09:00:10Z)"]
    # The record before it has its tick and its act at 11; a tick at 10 after them would not
    # stand at its "placed"
    two = [dict(rec("confirm", "10.4", "10.6", amount("1.00")), placed="2026-11-13T09:00:11Z"),
           dict(rec("confirm", "10.7", "10.8", amount("1.00")), placed="2026-11-13T09:00:10Z")]
    assert reasons(two) == ["record 1 (agent confirm): placed 2026-11-13T09:00:10Z is earlier than the entry "
                            "before its tick in the trace, at 2026-11-13T09:00:11Z"]
    # The library does not give such a "placed" itself: with record 0 at 11, a decision at 10.7
    # is not tried at 10, and is written at 11
    ticket, _, rs = th.decide_next({}, fs, str(spec), {"time": th.exact(H0), "data": {}}, two[:1], {}, ans,
                                   "agent", "confirm", H0 + Decimal("10.7"))
    assert rs == [] and ticket["placed"] == "2026-11-13T09:00:11Z"


def test_placed_a_decision_in_the_last_second_of_a_period_and_its_two_limits(tmp_path):
    # Periods of 1 DAY from 09:00:00 (H0); payments of 6.00 and a limit of 10.00; the mandate was
    # given at 08:00:00.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN 10.00 < n", "amount : Decimal METADATA",
                         "n := TOTAL amount ON agent pay PER 1 DAY OFFSET 9 HOURS", name="placed_day")
    record = {"time": th.exact(H0 - 3600), "data": {}}
    pay = {"amount": "6.00"}
    # Decided at 08:59:59.5: the host clock rounded up, 09:00:00, is in the next period, so the
    # decision is tried at 08:59:59 first and written there
    ticket, _, reasons = th.decide_next({}, fs, str(spec), record, [], {}, pay, "agent", "pay",
                                        H0 - Decimal("0.5"))
    assert reasons == [] and ticket["placed"] == "2026-11-13T08:59:59Z"

    def later(executed, placed):
        hist = [dict(rec("pay", "-0.5", executed, amount("6.00")), placed=placed)]
        trace, _, reasons, _ = th.decide(fs, str(spec), record, hist, {}, pay, "agent", "pay", H0 + 10)
        return reasons or run_trace(tmp_path, spec, trace["entries"])[1][-1]
    # executed at 08:59:59.7, in the old period: at 09:00:10 the new period has only the new
    # payment by the exact times, and in the trace, where the act of the record is at 08:59:59
    assert later("-0.3", "2026-11-13T08:59:59Z") == "LAST ENTRY 4 : MONITOR 1 ALLOW"
    # What trying the host clock rounded down first avoids: with its tick at 09:00:00 the act
    # would stand in the new period of the trace, 12.00 there and 6.00 by the exact times, and
    # every decision of that period that reads n would be held
    assert later("-0.3", "2026-11-13T09:00:00Z") == held_by("n", "6.00", "12.00")
    # The limit that stays: executed at 09:00:00.2, in the new period, the payment counts there
    # by the exact times (12.00), but its act is in the old period of the trace, with its tick
    # (6.00): the decisions of the new period that read n are held until it ends
    assert later("0.2", "2026-11-13T08:59:59Z") == held_by("n", "12.00", "6.00")


def test_placed_the_act_at_its_tick_holds_what_its_later_execution_changes(tmp_path):
    # spent := TOTAL amount ON agent pay WITHIN 60 SECONDS, payments of 6.00 and a limit of 10.00.
    # A payment decided at 10 and executed at 40: by the exact times it is in the window of a
    # decision until 100, 60 s after its execution. With "placed" its act stands at its tick, at
    # 10, in the window of a trace written at 70 or earlier.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN 10.00 < spent", "amount : Decimal METADATA",
                         "spent := TOTAL amount ON agent pay WITHIN 60 SECONDS", name="placed_long")
    ans = {"amount": "6.00"}
    bare = [rec("pay", 10, 40, amount("6.00"))]
    hist = [dict(bare[0], placed="2026-11-13T09:00:10Z")]
    # until 70 both have the payment: 12.00, blocked; a decision at 70.5 is written at 70, the host
    # clock rounded down, where the trace still has it
    for h in (70, "70.5"):
        assert decided(tmp_path, spec, fs, hist, {}, ans, "pay", h) == (
            [], (70, "LAST ENTRY 4 : MONITOR 1 BLOCK"))
    # from 71 to 100: 12.00 by the exact times, 6.00 in the trace: held
    for h in (71, "85.5", 100):
        assert decided(tmp_path, spec, fs, hist, {}, ans, "pay", h) == (held_by("spent", "12.00", "6.00"), None)
    # after 100 the payment is out of the window both ways: 6.00, allowed
    assert decided(tmp_path, spec, fs, hist, {}, ans, "pay", "100.5") == (
        [], (101, "LAST ENTRY 4 : MONITOR 1 ALLOW"))
    # The record without "placed" has its act at 40 in the trace, as by the exact times, and these
    # decisions are written (entries: 1 the tick at 10, 2 the second tick and 3 the act at 40, 4
    # and 5 the decision)
    for h in (71, 100):
        assert decided(tmp_path, spec, fs, bare, {}, ans, "pay", h) == (
            [], (h, "LAST ENTRY 5 : MONITOR 1 BLOCK"))
    assert decided(tmp_path, spec, fs, bare, {}, ans, "pay", "100.5") == (
        [], (101, "LAST ENTRY 5 : MONITOR 1 ALLOW"))


def test_placed_a_reading_accepted_later_with_an_earlier_time_shows_a_block_at_an_allowed_entry(tmp_path):
    # What is left with "placed". recent := RECENT ON ARRIVAL alarm WITHIN 60 SECONDS. A move is
    # allowed at 20 with no reading: no arrival, recent is false. At 30 the host gives a reading of
    # alarm timed 15, and the store takes it, since it has no later reading. By the exact times the
    # arrival at 15 is before the decision of the move, so the next trace has its entry before the
    # tick of the move, and at the act of the move, 5 s after it, recent is true there: a BLOCK at
    # entry 3, whose action was allowed. The decision at 30 reads true both ways and is blocked.
    # The same with a reading timed 5 s before the activation, whose entry is right after entry 0,
    # at its time: the move at 20 is 20 s after it.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT move WHEN recent == true",
                         f"amount : Decimal METADATA,\n  alarm : Boolean METADATA {USE_LAST_2H}",
                         "recent := RECENT ON ARRIVAL alarm WITHIN 60 SECONDS", name="placed_late")
    record = {"time": th.exact(H0), "data": {}}
    pair = {"monitors": [1], "composite_prohibitions": [], "monitor_actions": {"1": "move"}}

    def report(trace, last):
        p = tmp_path / "late.json"
        p.write_text(json.dumps(trace), encoding="utf-8")
        return triel.check(str(spec), str(p), last=last)

    for stamp, at in ((15, "15"), (-5, "00")):
        ticket, store, reasons = th.decide_next({}, fs, str(spec), record, [], {},
                                                {"amount": "1.00", "alarm": NO_NEW_READING}, "agent", "move",
                                                H0 + 20)
        assert reasons == [] and ticket["placed"] == "2026-11-13T09:00:20Z"
        code, lines = report(ticket["trace"], True)
        assert lines[-1] == "LAST ENTRY 2 : MONITOR 1 ALLOW"
        reasons, seq = th.admit({}, ticket, code, json.dumps([triel.report_json(x) for x in lines]), "", pair, 10)
        assert reasons == []
        seq, history = th.settle(seq, [], ticket, H0 + 20)
        later, store, reasons = th.decide_next(seq, fs, str(spec), record, history, store,
                                               {"amount": "1.00", "alarm": Reading(True, H0 + stamp)}, "agent",
                                               "move", H0 + 30)
        assert reasons == []
        es = later["trace"]["entries"]
        assert [(x["time"][-3:-1], x["event"]["kind"]) for x in es] == [
            ("00", "activate"), (at, "arrive"), ("20", "tick"), ("20", "act"), ("30", "tick"), ("30", "act")]
        # the later trace does not begin with the trace that was written for the move
        assert es[:3] != ticket["trace"]["entries"] and es[2:4] == ticket["trace"]["entries"][1:]
        code, lines = report(later["trace"], False)
        assert "MONITOR 1 : ENTRY 3 BLOCK ENTRY 5 BLOCK" in lines and any("BREACHED" in x for x in lines)


def test_placed_every_later_trace_begins_with_the_trace_of_each_record(tmp_path):
    # Random sessions in turn through decide_next, admit and settle, every executed action with
    # the "placed" of its ticket: clocks and executions on a grid of quarter seconds, five actions
    # whose monitors read a total and a phase over actions, a phase reset by an arrival, an event
    # of an arrival, a count over a calendar window and a factor under ON_STALE BLOCK; readings of
    # two factors, each stamped after the clock of the call before it and not later than the
    # clock (also between a decision and its execution), some before the activation. Every trace
    # that is written is taken as allowed (triel check is not asked: the claim is about the
    # entries). Then every later trace begins with the trace of each executed action, entry for
    # entry, and no record is held for its "placed".
    import random
    spec, fs = hold_spec(
        tmp_path, "agent MUST_NOT pay WHEN 10.00 < spent;\n  agent MUST_NOT note WHEN in_session == true;\n"
        "  agent MUST_NOT ask WHEN recent == true;\n  agent MUST_NOT book WHEN 2 < booked;\n"
        "  agent MUST_NOT send WHEN DEFAULT(ok, false) == false",
        f"amount : Decimal METADATA,\n  al : Boolean METADATA {USE_LAST_2H},\n"
        "  ok : Boolean METADATA MAX_AGE 3 SECONDS ON_STALE BLOCK",
        "spent := TOTAL amount ON agent pay WITHIN 3 SECONDS,\n"
        "  in_session := RUNNING ON agent pay WITHIN 4 SECONDS RESET ON ARRIVAL al,\n"
        "  recent := RECENT ON ARRIVAL al WITHIN 2 SECONDS,\n"
        "  booked := COUNT ON agent book PER 5 SECONDS OFFSET 1 SECONDS", name="sessions")
    pairs = {a: {"monitors": [k + 1], "composite_prohibitions": [], "monitor_actions": {str(k + 1): a}}
             for k, a in enumerate(["pay", "note", "ask", "book", "send"])}
    rng = random.Random(20261211)
    D = Decimal
    count = {"records": 0, "up": 0, "down": 0, "readings": 0, "between": 0, "held": 0}
    for _ in range(150):
        act_at = H0 + rng.choice([D(0), D("0.25"), D("0.75")])
        store = {}
        if rng.random() < 0.3:
            store, _ = th.accept(fs, store, {"al": Reading(True, act_at - rng.choice([D("0.5"), D(2)]))}, act_at)
        record, store, reasons = th.activation(
            fs, {"amount": "1.00", "al": NO_NEW_READING, "ok": NO_NEW_READING}, act_at, store)
        assert reasons == []
        seq, history, traces = {}, [], []
        clock = called = act_at
        for _ in range(rng.randint(3, 14)):
            before, decided_last = called, (D(history[-1]["decided"]) if history else None)
            clock = clock + rng.choice([D(0), D("0.25"), D("0.5"), D("0.75"), D(1), D(2), D(6)])
            ans = {"amount": rng.choice(["1.00", "4.00", "6.00"]), "al": NO_NEW_READING, "ok": NO_NEW_READING}
            for f in ("al", "ok"):
                stamps = [x for x in (clock, clock - D("0.25"), clock - D("0.5"), clock - 1, clock - 3)
                          if before < x <= clock]
                if stamps and rng.random() < 0.4:
                    ans[f] = Reading(True, rng.choice(stamps))
                    count["readings"] += 1
                    count["between"] += history != [] and decided_last == before and \
                        ans[f].time < D(history[-1]["executed"])
            action = rng.choice(list(pairs))
            called = clock
            ticket, store, reasons = th.decide_next(seq, fs, str(spec), record, history, store, ans, "agent",
                                                    action, clock)
            if ticket is None:
                assert not any("placed" in r for r in reasons), reasons
                count["held"] += 1
                continue
            es = ticket["trace"]["entries"]
            assert all(es[:len(old)] == old for old in traces), (record, history, store, clock)
            if clock != int(clock):
                count["up" if seconds(ticket["placed"]) > clock else "down"] += 1
            out = json.dumps([{"line": "LAST", "entry": len(es) - 1, "decisions": [
                {"term": pairs[action]["monitors"][0], "decision": "ALLOW"}]}])
            reasons, seq = th.admit(seq, ticket, 0, out, "", pairs[action], 10)
            assert reasons == []
            if rng.random() < 0.85:
                clock = clock + rng.choice([D(0), D(0), D("0.25"), D("0.5"), D(1), D(3), D(7)])
                seq, history = th.settle(seq, history, ticket, clock)
                assert history[-1]["placed"] == ticket["placed"]
                traces.append(es)
                count["records"] += 1
            else:
                seq, history = th.settle(seq, history, ticket, None)
    assert count["records"] >= 800 and count["up"] >= 400 and count["down"] >= 100, count
    assert count["readings"] >= 600 and count["between"] >= 20 and count["held"] >= 30, count


def test_exact_times_a_reading_with_19_decimal_places_is_not_rounded(tmp_path):
    # quiet := OVER ON ARRIVAL hb AFTER 60 SECONDS; a reading at 09:00:09.9999999999999999996 and a
    # decision at 70: 60.0000000000000000004 s after it, more than 60: over, quiet is true and the
    # monitor blocks. In 28 digits the time of the reading is 10, and the phase would run.
    spec, fs = hold_spec(tmp_path, "agent MUST_NOT pay WHEN quiet == true",
                         f"amount : Decimal METADATA,\n  hb : Boolean METADATA {USE_LAST_2H}",
                         "quiet := OVER ON ARRIVAL hb AFTER 60 SECONDS", name="exact19")
    # (the sums of this test are made in th.EXACT: H0 + Decimal("9.9999999999999999996") in the
    # default context of 28 digits is H0 + 10)
    assert seconds("2026-11-13T09:00:09.9999999999999999996Z") == Decimal("1794560409.9999999999999999996")
    assert H0 + Decimal("9.9999999999999999996") == H0 + 10
    ans = {"amount": "1.00", "hb": Reading(True, "2026-11-13T09:00:09.9999999999999999996Z")}
    trace, store, reasons, _ = th.decide(fs, str(spec), {"time": th.exact(H0), "data": {}}, [], {}, ans,
                                         "agent", "pay", H0 + 70)
    assert reasons == [] and store["hb"]["accepted"] == [["1794560409.9999999999999999996", TRUE]]
    assert [x["time"] for x in trace["entries"]] == [ACT, "2026-11-13T09:00:09Z", "2026-11-13T09:01:10Z",
                                                     "2026-11-13T09:01:10Z"]
    assert run_trace(tmp_path, spec, trace["entries"])[1][-1] == "LAST ENTRY 3 : MONITOR 1 BLOCK"
    # a reading exactly 60 s before the decision: the phase still runs, allowed
    ans = {"amount": "1.00", "hb": Reading(True, "2026-11-13T09:00:10Z")}
    assert decided(tmp_path, spec, fs, [], {}, ans, "pay", 70) == ([], (70, "LAST ENTRY 3 : MONITOR 1 ALLOW"))
    # a time with more digits than the library computes with is refused, not rounded
    with pytest.raises(ValueError):
        seconds("2026-11-13T09:00:09." + "9" * 1000 + "Z")
    assert seconds("2026-11-13T09:00:09." + "9" * 900 + "Z") == Decimal("1794560409." + "9" * 900)
    # iso_time writes every digit
    assert th.iso_time(Decimal("1794560409.9999999999999999996")) == "2026-11-13T09:00:09.9999999999999999996Z"
    assert th.iso_time(Decimal("1794560400." + "0" * 40 + "1")) == "2026-11-13T09:00:00." + "0" * 40 + "1Z"


def test_exact_times_a_reading_older_than_max_age_by_1e_27_is_stale(tmp_path):
    # ok under MAX_AGE 60 SECONDS ON_STALE BLOCK, read at 10. At 70 it is 60 s old: fresh, in the
    # data of the decision, and the monitor blocks (ok is true). At 70 + 1e-27 it is older than 60
    # s: stale by the exact times, absent from the data, and the action is allowed.
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(ok, false) == true",
                      "ok : Boolean METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK", name="exact27")
    fs = th.spec_factors(spec.read_text(encoding="utf-8"))
    record = {"time": th.exact(H0), "data": {}}
    store, _ = th.accept(fs, {}, {"ok": Reading(True, H0 + 10)}, H0 + 10)
    trace, _, reasons, data = th.decide(fs, str(spec), record, [], store, {"ok": NO_NEW_READING}, "agent",
                                        "pay", H0 + 70)
    assert reasons == [] and data == {"ok": TRUE}
    assert run_trace(tmp_path, spec, trace["entries"])[1][-1] == "LAST ENTRY 3 : MONITOR 1 BLOCK"
    late = Decimal("1794560470." + "0" * 26 + "1")  # 70 + 1e-27; H0 + 70 + Decimal("1E-27") is H0 + 70
    assert th.EXACT.subtract(late, H0 + 70) == Decimal("1E-27") and H0 + 70 + Decimal("1E-27") == H0 + 70
    trace, _, reasons, data = th.decide(fs, str(spec), record, [], store, {"ok": NO_NEW_READING}, "agent",
                                        "pay", late)
    assert reasons == [] and data == {}
    assert trace["entries"][-1]["time"] == "2026-11-13T09:01:11Z"
    assert run_trace(tmp_path, spec, trace["entries"])[1][-1] == "LAST ENTRY 3 : MONITOR 1 ALLOW"
    # A clock whose difference from the reading needs more digits than the library computes with
    # holds the action: nothing is rounded
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [], store, {"ok": NO_NEW_READING}, "agent",
                                     "pay", Decimal("1794560470." + "0" * 1099 + "1"))
    assert trace is None and reasons == [
        "a time or a number with more digits than this library computes exactly (1000 significant digits)"]


def test_contract_a_clock_or_a_record_before_the_activation_is_held_for_every_specification(tmp_path):
    # A specification without a block DERIVED. (Before stage 2.6e, third part, these were held
    # only for a specification with the block; a host clock earlier than the activation in its
    # second gave a trace that the evaluator accepts.)
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN limit < 10", "limit : Integer METADATA", name="plain")
    fs = th.spec_factors(spec.read_text(encoding="utf-8"))
    record = {"time": th.exact(H0), "data": {}}

    def reasons(history, h, act=record):
        return th.decide(fs, str(spec), act, history, {}, {"limit": 20}, "agent", "pay", H0 + Decimal(h))[2]
    assert reasons([], "-0.5") == ["the host clock 2026-11-13T08:59:59.5Z is earlier than the "
                                   "activation, 2026-11-13T09:00:00Z"]
    late_act = {"time": th.exact(H0 + Decimal("0.7")), "data": {}}
    assert reasons([], "0.3", late_act) == ["the host clock 2026-11-13T09:00:00.3Z is earlier "
                                            "than the activation, 2026-11-13T09:00:00.7Z"]
    assert reasons([rec("pay", -5, 3)], "20") == [
        "record 0 (agent pay) was decided before the activation, 2026-11-13T09:00:00Z"]
    # at the activation itself, and with a record decided at it: in the contract
    assert reasons([], "0") == [] and reasons([rec("pay", 0, 0)], "0") == []
    # A record decided or executed later than the host clock is held only for a specification
    # with a block DERIVED (test_hold_inputs_out_of_the_contract_of_decide): here the trace is
    # written with its times as they are, and the evaluator rejects it at the tick of the
    # decision, at 20 after an entry at 30: entry 3 after the tick and the act of a record decided
    # at 30, entry 4 after the tick at 10, the second tick and the act at 30 of a record executed
    # at 30
    for hist, k in (([rec("pay", 30, 30)], 3), ([rec("pay", 10, 30)], 4)):
        trace, _, rs, _ = th.decide(fs, str(spec), record, hist, {}, {"limit": 20}, "agent", "pay", H0 + 20)
        assert rs == [] and f"TIME ORDER REJECTED ENTRY {k}" in run_trace(tmp_path, spec, trace["entries"])[1]


# --- A time that a trace cannot print ---------------------------------------------

NO_TIME = "is not a time that a trace can print (0001-01-01T00:00:00Z to 9999-12-31T23:59:59Z)"
NO_CLOCK = "is not a Decimal or an int of seconds"
NO_DIGITS = "a time or a number with more digits than this library computes exactly (1000 significant digits)"
# times with more than 1000 decimal places: the library keeps every digit of a time, and 10**9
# decimal places would not fit in memory
FINE = (Decimal("1E-999999999"), Decimal("1794560405." + "0" * 1000 + "1"))
FAR, EARLY = Decimal(10) ** 15, Decimal(-10) ** 13   # after the year 9999, before the year 1
# clocks that are no time of a trace, with the reason of each after "the host clock ": outside
# the years (a Decimal and an int; 10**5000 has 16610 bits, the whole part of 5000 * log2(10)
# plus 1), in the second after the last one, not finite; and no Decimal or int of seconds, also
# a float inside the years, which is not exact
NO_CLOCKS = tuple([(h, f"{text} {NO_TIME}") for h, text in (
    (FAR, "1000000000000000"), (EARLY, "-10000000000000"), (10 ** 15, "1000000000000000"),
    (10 ** 5000, "(an int of 16610 bits)"),
    (Decimal(th.LAST_SECOND) + Decimal("0.5"), "253402300799.5"),
    (Decimal(th.FIRST_SECOND) - 1, "-62135596801"), (th.LAST_SECOND + 1, "253402300800"),
    (Decimal("NaN"), "NaN"), (Decimal("sNaN"), "sNaN"), (Decimal("Infinity"), "Infinity"),
    (Decimal("-Infinity"), "-Infinity"), (Decimal("1E+999999999"), "1E+999999999"))] + [
    (h, f"{text} {NO_CLOCK}") for h, text in (
        (None, "None"), (ACT, repr(ACT)), (True, "True"), (1e300, "1e+300"),
        (float(H0) + 5.5, "1794560405.5"), (float("nan"), "nan"))])


def times_spec(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN DEFAULT(ok, false) == true",
                      "ok : Boolean METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK", name="times")
    return spec, th.spec_factors(spec.read_text(encoding="utf-8"))


def test_times_decide_holds_a_clock_or_a_recorded_time_that_a_trace_cannot_print(tmp_path):
    # A trace prints the seconds of the years 1 to 9999. (Before the second round of stage 2.6e,
    # third part, decide at the clock 10**15 raised OverflowError where it printed the time.)
    spec, fs = times_spec(tmp_path)
    record, no = {"time": th.exact(H0), "data": {}}, {"ok": NO_NEW_READING}
    store = {"ok": {"accepted": [[th.exact(H0 + 1), TRUE]], "conflict": None}}

    def held(h=H0 + 5, act=record, history=(), st=store, answers=no):
        trace, kept, reasons, data = th.decide(fs, str(spec), act, list(history), st, answers, "agent",
                                               "pay", h)
        assert trace is None and kept is st and data == {}  # the store as it was given
        return reasons
    for h, why in NO_CLOCKS:
        assert held(h) == [f"the host clock {why}"]
    # a clock that is an int of seconds is read as the Decimal of that number
    by_int = th.decide(fs, str(spec), record, [], store, no, "agent", "pay", int(H0) + 5)
    assert by_int == th.decide(fs, str(spec), record, [], store, no, "agent", "pay", H0 + 5)
    assert by_int[2] == [] and by_int[0]["entries"][-1]["time"] == "2026-11-13T09:00:05Z"
    # the time of the activation
    for tm in ("1000000000000000", "-10000000000000", "NaN", "Infinity", "soon", None):
        assert held(act={"time": tm, "data": {}}) == [f"the activation: its time {tm!r} {NO_TIME}"]
    # the decision or the execution of a record: one reason, for the first such record of the list
    good = rec("pay", 1, 2)
    for key, what in (("decided", "decision"), ("executed", "execution")):
        for tm in ("1000000000000000", "-10000000000000", "NaN", None):
            history = [good, dict(good, **{key: tm}), dict(good, decided="NaN")]
            assert held(history=history) == [f"record 1 (agent pay): its {what} {tm!r} {NO_TIME}"]
    # a reading of the store, or the time that it keeps of two readings with one time
    for tm in ("1000000000000000", "-10000000000000", "NaN"):
        assert held(st={"ok": {"accepted": [[tm, TRUE]], "conflict": None}}) == [
            f"factor ok: the time {tm!r} of a reading of the store {NO_TIME}"]
    assert held(st={"ok": {"accepted": [[th.exact(H0), TRUE]], "conflict": "NaN"}}) == [
        f"factor ok: the time 'NaN' of a reading of the store {NO_TIME}"]
    # A clock or a recorded time with more than 1000 decimal places is held with the reason of a
    # time that the library does not compute exactly, once and after the other reasons; such a
    # time is not printed. A reading given with such a time is not accepted.
    for x in FINE:
        assert held(x) == [NO_DIGITS] and held(act={"time": str(x), "data": {}}) == [NO_DIGITS]
        assert held(history=[good, dict(good, executed=str(x))]) == [NO_DIGITS]
        assert held(st={"ok": {"accepted": [[str(x), TRUE]], "conflict": None}}) == [NO_DIGITS]
        trace, kept, reasons, _ = th.decide(fs, str(spec), record, [], store, {"ok": Reading(True, x)},
                                            "agent", "pay", H0 + 5)
        assert trace is None and kept == store and reasons == [NO_DIGITS]
    assert held(FAR, {"time": "1E-2000", "data": {}}, [dict(good, decided="1E-2000")]) == [
        f"the host clock 1000000000000000 {NO_TIME}", NO_DIGITS]
    # Each has its reason, and nothing else is read: no reason for the answer that is missing here
    assert held(FAR, {"time": "NaN", "data": {}}, [dict(good, executed="NaN")],
                {"ok": {"accepted": [["NaN", TRUE]], "conflict": None}}, answers={}) == [
        f"the host clock 1000000000000000 {NO_TIME}", f"the activation: its time 'NaN' {NO_TIME}",
        f"record 0 (agent pay): its execution 'NaN' {NO_TIME}",
        f"factor ok: the time 'NaN' of a reading of the store {NO_TIME}"]
    # after the reason of the form, for a value that is no dict of factors
    reasons = th.decide({}, str(spec), record, [], store, no, "agent", "pay", FAR)[2]
    assert len(reasons) == 2 and reasons[0].endswith(AGAIN)
    assert reasons[1] == f"the host clock 1000000000000000 {NO_TIME}"
    # A reading that the host gives with such a time is not accepted, and the action is held
    for tm, text in ((FAR, "1000000000000000"), (EARLY, "-10000000000000"), ("1e15", "1E+15")):
        trace, kept, reasons, _ = th.decide(fs, str(spec), record, [], store, {"ok": Reading(True, tm)},
                                            "agent", "pay", H0 + 5)
        assert trace is None and kept == store
        assert reasons == [f"factor ok: the time {text} of the reading {NO_TIME}"]
    # The first and the last second of a trace are written, the year with four digits, and the
    # evaluator reads them. The reading (true) is stamped at the activation, the decision is not
    # later than 60 s after it: ok is fresh and true, and the monitor blocks. The entries: the
    # activation and the arrival at the activation rounded down, the tick and the action at the
    # clock rounded up.
    first, last = Decimal(th.FIRST_SECOND), Decimal(th.LAST_SECOND)
    assert (th.iso(th.FIRST_SECOND), th.iso(th.LAST_SECOND)) == ("0001-01-01T00:00:00Z",
                                                                 "9999-12-31T23:59:59Z")
    assert (seconds("0001-01-01T00:00:00Z"), seconds("9999-12-31T23:59:59Z")) == (first, last)
    assert th.printable(first) and th.printable(last) and th.printable(th.LAST_SECOND)
    assert not th.printable(last + Decimal("0.001")) and not th.printable(th.FIRST_SECOND - 1)
    y1000 = seconds("1000-01-01T00:00:00Z")
    for a, h, times in ((first, first, ["0001-01-01T00:00:00Z"] * 4),
                        (last - 10, last, ["9999-12-31T23:59:49Z"] * 2 + ["9999-12-31T23:59:59Z"] * 2),
                        (y1000 - 10, y1000 - Decimal("0.5"),
                         ["0999-12-31T23:59:50Z"] * 2 + ["1000-01-01T00:00:00Z"] * 2)):
        trace, _, reasons, _ = th.decide(fs, str(spec), {"time": th.exact(a), "data": {}}, [], {},
                                         {"ok": Reading(True, a)}, "agent", "pay", h)
        assert reasons == [] and [x["time"] for x in trace["entries"]] == times
        assert run_trace(tmp_path, spec, trace["entries"])[1][-1] == "LAST ENTRY 3 : MONITOR 1 BLOCK"


def test_times_decide_next_holds_a_clock_or_a_recorded_time_that_a_trace_cannot_print(tmp_path):
    spec, fs = times_spec(tmp_path)
    record, no = {"time": th.exact(H0), "data": {}}, {"ok": NO_NEW_READING}

    def held(seq=None, h=H0 + 5, act=record, history=(), st=None):
        st = {} if st is None else st
        ticket, kept, reasons = th.decide_next(seq or {}, fs, str(spec), act, list(history), st, no,
                                               "agent", "pay", h)
        assert ticket is None and kept is st  # the store as it was given
        return reasons
    for h, why in NO_CLOCKS:
        assert held(h=h) == [f"the host clock {why}"]
    assert [held(h=x) for x in FINE] == [[NO_DIGITS]] * 2
    by_int = th.decide_next({}, fs, str(spec), record, [], {}, no, "agent", "pay", int(H0) + 5)
    assert by_int == th.decide_next({}, fs, str(spec), record, [], {}, no, "agent", "pay", H0 + 5)
    assert by_int[2] == [] and by_int[0]["decided"] == "1794560405"
    assert held(act={"time": "1000000000000000", "data": {}}) == [
        f"the activation: its time '1000000000000000' {NO_TIME}"]
    # A record of the history: its times are not compared with the clock, which a time that is no
    # number does not allow, so there is no reason "the host clock is earlier than the execution".
    # settle does not check the time of an execution: for an outcome after the year 9999 it writes
    # the record, and the next decision holds the history that has it.
    good = rec("pay", 1, 2)
    waits = {"subject": "agent", "action": "pay", "decided": th.exact(H0 + 1), "data": {}}
    _, written = th.settle({"pending": waits, "turn": 0}, [], dict(waits, turn=0), FAR)
    assert written == [dict(waits, executed="1000000000000000")] == [dict(good, executed=th.exact(FAR))]
    assert held(history=written) == [
        f"record 0 (agent pay): its execution '1000000000000000' {NO_TIME}"]
    for key, what in (("decided", "decision"), ("executed", "execution")):
        for tm in ("1000000000000000", "-10000000000000", "NaN", None):
            assert held(history=[good, dict(good, **{key: tm})]) == [
                f"record 1 (agent pay): its {what} {tm!r} {NO_TIME}"]
    assert held(st={"ok": {"accepted": [["-10000000000000", TRUE]], "conflict": None}}) == [
        f"factor ok: the time '-10000000000000' of a reading of the store {NO_TIME}"]
    # while an allowed action waits for its outcome, that reason comes first
    seq = {"pending": {"subject": "agent", "action": "pay", "decided": th.exact(H0 + 1), "data": {}},
           "turn": 0}
    assert held(seq, FAR) == [WAITS.format("agent pay"), f"the host clock 1000000000000000 {NO_TIME}"]
    # In the last second that a trace prints the ticket is given, placed in that second
    last = Decimal(th.LAST_SECOND)
    ticket, _, reasons = th.decide_next({}, fs, str(spec), {"time": th.exact(last - 10), "data": {}},
                                        [], {}, no, "agent", "pay", last - Decimal("0.5"))
    assert reasons == [] and ticket["placed"] == "9999-12-31T23:59:59Z"
    assert ticket["decided"] == "253402300798.5"


def test_times_activation_holds_a_clock_or_a_reading_that_a_trace_cannot_print(tmp_path):
    spec, fs = times_spec(tmp_path)
    no = {"ok": NO_NEW_READING}
    # the host clock: no record, and nothing else is read (answers that are no dict raise nothing)
    for h, why in NO_CLOCKS:
        assert th.activation(fs, no, h) == (None, {}, [f"the host clock {why}"])
        assert th.activation(fs, None, h) == (None, {}, [f"the host clock {why}"])
    # until, the clock that the host read once its sources answered
    assert th.activation(fs, no, H0, None, FAR) == (
        None, {}, [f"the host clock after the answers, 1000000000000000, {NO_TIME}"])
    assert th.activation(fs, no, EARLY, None, Decimal("NaN")) == (None, {}, [
        f"the host clock -10000000000000 {NO_TIME}", f"the host clock after the answers, NaN, {NO_TIME}"])
    assert th.activation(fs, no, H0, None, 2.5) == (
        None, {}, [f"the host clock after the answers, 2.5, {NO_CLOCK}"])
    # a clock with more than 1000 decimal places, and a reading given with such a time
    for x in FINE:
        assert th.activation(fs, no, x) == th.activation(fs, no, H0, None, x) == (None, {}, [NO_DIGITS])
        assert th.activation(fs, {"ok": Reading(True, x)}, H0) == (
            {"time": th.exact(H0), "data": {}}, {"ok": {"accepted": [], "conflict": None}}, [NO_DIGITS])
    # clocks that are ints of seconds are read as the Decimals of those numbers
    late = {"ok": Reading(True, H0 + Decimal("0.5"))}
    by_int = th.activation(fs, late, int(H0), None, int(H0) + 1)
    assert by_int == th.activation(fs, late, H0, None, H0 + 1)
    assert by_int[0] == {"time": "1794560400", "data": {}} and by_int[2] == []
    # a store that has a reading with such a time: returned as it was given
    st = {"ok": {"accepted": [["1000000000000000", TRUE]], "conflict": None}}
    record, kept, reasons = th.activation(fs, no, H0, st)
    assert record is None and kept is st
    assert reasons == [f"factor ok: the time '1000000000000000' of a reading of the store {NO_TIME}"]
    # A reading that the host gives with such a time is not accepted: the record is written
    # without it, and the reason holds the activation
    for tm, text in ((FAR, "1000000000000000"), (EARLY, "-10000000000000")):
        assert th.activation(fs, {"ok": Reading(True, tm)}, H0) == (
            {"time": th.exact(H0), "data": {}}, {"ok": {"accepted": [], "conflict": None}},
            [f"factor ok: the time {text} of the reading {NO_TIME}"])
    # The first and the last second of a trace: the record is written, with the reading stamped at
    # the activation in its data, and decide writes the four entries of its trace in that second
    for h, text in ((Decimal(th.FIRST_SECOND), "0001-01-01T00:00:00Z"),
                    (Decimal(th.LAST_SECOND), "9999-12-31T23:59:59Z")):
        record, store, reasons = th.activation(fs, {"ok": Reading(True, h)}, h)
        assert reasons == [] and record == {"time": th.exact(h), "data": {"ok": TRUE}}
        trace, _, reasons, _ = th.decide(fs, str(spec), record, [], store, no, "agent", "pay", h)
        assert reasons == [] and [x["time"] for x in trace["entries"]] == [text] * 4
        assert [x["event"]["kind"] for x in trace["entries"]] == ["activate", "arrive", "tick", "act"]


# --- Stage 2.6k: actions with arguments -------------------------------------------
#
# The tests of the study 2.6g (research/host26g/REPORT.md on the branch research26g),
# then the tests of stage 2.6k. A host declares, for each action it writes with
# arguments, how many and of which types (spec_factors, declare). Without a
# declaration the library is the library of the base: the tests above pass
# unchanged, and the tests of this section whose names do not contain "args" pass
# with the library of the base too.

from triel_to_core import monitored_actions  # noqa: E402

TRANSFER = [{"subject": "agent", "action": "transfer", "args": ["Integer"]}]
ONE = [{"int": 1}]
NOT_DECLARED = ("is not of the action that the host declares, agent {}: {}; ")
CONTRADICTS = ("TERM {}: the prohibition of agent {} " + NOT_DECLARED
               + "the host never writes it, so the prohibition would never apply")
NOT_WRITTEN = "derived factor n: the event agent {} " + NOT_DECLARED + "the trace never has the event"
NO_VALUES = ("the action has arguments, and the element of --actions has no monitor_values "
             "(triel_to_core.py --actions --values): the monitors that decide it are not known")
UNKNOWN = ("record {} of the history (agent transfer) has no arguments, and the host declares agent "
           "transfer(Integer): its arguments are unknown, which is not an action without arguments")
NOT_FLOAT = ("argument 1 of agent transfer: {} is a float, which is not exact: the host gives an int, a "
             "Decimal or a decimal string")
ANOTHER_TYPE = "argument 1 of agent transfer: {} is not a value of the declared type {}"


def declared_factors(tmp_path, terms, factors="f : Boolean METADATA", derived=None, declare=TRANSFER,
                     name="host_declared"):
    """The file of a specification and its factors, read with the declaration."""
    spec = (write_derived(tmp_path, terms, factors, derived, name) if derived
            else write_spec(tmp_path, terms, factors, name))
    return spec, th.spec_factors(spec.read_text(encoding="utf-8"), declare=declare)


def values_pair(spec, action="transfer", subject="agent"):
    """The element of triel_to_core.py --actions --values for the action."""
    pairs = monitored_actions(translate(spec.read_text(encoding="utf-8")).core, values=True)
    return next((p for p in pairs if (p["subject"], p["action"]) == (subject, action)), None)


def A(name, *args):
    """An action with arguments in the JSON form of a trace."""
    return {"name": name, "args": list(args)}


def act_trace(action, n=3, subject="agent"):
    """A trace of n entries whose last entry is the act of action."""
    trace = trace_of(n)
    trace["entries"][-1] = entry(n - 1, {"kind": "act", "subject": subject, "action": action,
                                        "polarity": "must_not"}, {})
    return trace


def values_of(actions, composite=(), name="transfer"):
    """The element of --actions --values for agent NAME whose monitors 1, 2, ...
    have these actions, in the JSON form of a trace."""
    ms = list(range(1, len(actions) + 1))
    return {"subject": "agent", "action": name, "monitors": ms,
            "monitor_actions": {str(m): th.action_text(a) for m, a in zip(ms, actions)},
            "composite_prohibitions": list(composite),
            "monitor_values": {str(m): a for m, a in zip(ms, actions)}}


def decided_not(i, action):
    return (f"monitor TERM {i} did not decide on the action, and its action, {action}, is the action "
            "of the trace")


def unmatched(i, action):
    return f"monitor TERM {i} did not decide on the action: arguments not matched (its action is {action})"


def test_without_a_declaration_spec_factors_and_unwritten_are_those_of_the_base(tmp_path):
    """Without a declaration a factor has no key "declared".

    stage 2.6k: since stage 2.6e every factor also keeps the monitors (the key
    "monitors"), which the base of the study did not have; since stage 2.6y the
    actions that the specification names (the key "named"); since stage 2.6t1 the
    names of the block SUBJECTS (the key "subjects")."""
    spec = write_derived(tmp_path, f"agent MUST_NOT transfer(1) WHEN f == true;\n  {GUARD}",
                         "f : Boolean METADATA", "n := COUNT ON agent transfer(1) WITHIN 1 HOUR")
    fs = th.spec_factors(spec.read_text(encoding="utf-8"))
    assert {k: sorted(f) for k, f in fs.items()} == {"f": ["derived", "max_age", "monitors", "named", "read", "stale",
                                                            "subjects", "type"]}
    assert th.unwritten(fs) == [UNWRITTEN_ARGS.format("transfer(1)")]
    record = {"time": th.exact(H0), "data": F_DATA}
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [], {}, {"f": False}, "agent", "transfer",
                                     H0 + 30)
    assert trace is None and reasons == [UNWRITTEN_ARGS.format("transfer(1)")]


def test_without_a_declaration_the_act_is_written_without_arguments(tmp_path):
    spec = write_spec(tmp_path, "agent MUST_NOT transfer(1) WHEN f == true;\n  agent MUST_NOT pay WHEN f == true",
                      "f : Boolean METADATA")
    fs = th.spec_factors(spec.read_text(encoding="utf-8"))
    record = {"time": th.exact(H0), "data": F_DATA}
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [done(10, 10, action="transfer")], {},
                                     {"f": False}, "agent", "transfer", H0 + 30)
    assert reasons == []
    assert [x["event"]["action"] for x in trace["entries"] if x["event"]["kind"] == "act"] == ["transfer"] * 2
    code, lines = run_trace(tmp_path, spec, trace["entries"])
    assert code == 5 and lines[-1] == "LAST ENTRY 4 : NO DECISION"


def test_without_a_declaration_judge_holds_a_monitor_with_arguments_as_before():
    # the act of a host that declares nothing has no arguments: monitor_values, if the element has
    # them, are not read, and a monitor that did not decide holds the action
    pair = dict(pair_of(1, 2), monitor_values={"1": "pay", "2": {"name": "pay", "args": [{"int": 1}]}})
    assert judged(0, full(3, 1, 2), pair=pair) == []
    assert judged(0, full(3, 1), pair=pair) == [missing(2)]
    assert judged(0, full(3, 1, 2, 3), pair=pair) == [extra([3])]


def test_judge_args_the_monitors_of_an_action_are_those_of_the_same_arguments():
    one, two = A("transfer", {"int": 1}), A("transfer", {"int": 2})
    pair = values_of([one, two, A("transfer", {"dec": "1.00"})])
    last = lambda *terms: report(last_line(2, *allow(*terms)))  # noqa: E731
    # transfer(1): exactly the monitors of the number 1, however it is written; TERM 2 is of
    # another action and neither is asked for nor may be named
    assert th.judge(0, last(1, 3), "", act_trace(one), pair, 10) == []
    assert th.judge(0, last(1, 3), "", act_trace(A("transfer", {"dec": "1.0"})), pair, 10) == []
    assert th.judge(0, last(1), "", act_trace(one), pair, 10) == [decided_not(3, "transfer(1.00)")]
    assert th.judge(0, last(1, 2, 3), "", act_trace(one), pair, 10) == [extra([2])]
    # transfer(2): TERM 2 alone
    assert th.judge(0, last(2), "", act_trace(two), pair, 10) == []
    assert th.judge(0, last(1, 3), "", act_trace(two), pair, 10) == [decided_not(2, "transfer(2)"),
                                                                    extra([1, 3])]
    # transfer(3): no monitor decides it
    three = act_trace(A("transfer", {"int": 3}))
    assert th.judge(5, report(last_line(2)), "", three, pair, 10) == [
        "triel check exit 5: NO DECISION: no monitor decides this action"]
    assert th.judge(0, last(1), "", three, pair, 10) == [extra([1])]
    assert th.judge(0, report(last_line(2)), "", three, pair, 10) == [C0 + "no monitor decided on the action"]
    # a BLOCK of a monitor of the action
    assert th.judge(3, report(last_line(2, (1, "ALLOW"), (3, "BLOCK"))), "", act_trace(one), pair, 10) == [
        "triel check exit 3: BLOCK: monitor TERM 3 blocks the action"]
    # a composite term that prohibits the name holds every action of the name, as before
    assert th.judge(0, last(1), "", act_trace(one), values_of([one, two], composite=[5]), 10) == [
        "the action is named in a prohibition inside the composite term TERM 5, which no monitor decides"]


def test_judge_args_holds_on_a_monitor_of_another_shape():
    one = A("transfer", {"int": 1})
    out = report(last_line(2, *allow(1)))
    # a monitor with other values in the same places is the monitor of another action
    for same in (A("transfer", {"int": 2}), A("transfer", {"dec": "2.5"}), A("transfer", {"int": -1})):
        assert th.judge(0, out, "", act_trace(one), values_of([one, same]), 10) == []
    # a monitor of the name without arguments, with another number of arguments, or with an
    # argument of another kind, would never decide what this host writes: held
    for other in ("transfer", A("transfer", {"int": 1}, {"int": 2}), A("transfer", {"str": "1"}),
                  A("transfer", {"name": "supplier"}), A("transfer", {"bool": True}),
                  A("transfer", {"time": "2027-01-01T00:00:00Z"})):
        pair = values_of([one, A("transfer", {"int": 2}), other])
        assert th.judge(0, out, "", act_trace(one), pair, 10) == [unmatched(3, th.action_text(other))]
    assert th.action_text("transfer") == "transfer"
    assert th.action_text(A("pay", {"name": "supplier"}, {"str": 'a"b'}, {"bool": True},
                            {"dec": "-1.50"})) == 'pay(supplier, "a\\"b", true, -1.50)'


def test_judge_args_needs_the_element_of_actions_values():
    one = A("transfer", {"int": 1})
    out = report(last_line(2, *allow(1)))
    plain = {k: v for k, v in values_of([one]).items() if k != "monitor_values"}
    assert th.judge(0, out, "", act_trace(one), plain, 10) == [extra([1]), NO_VALUES]
    short = dict(values_of([one, one]), monitor_values={"1": one})
    assert th.judge(0, out, "", act_trace(one), short, 10) == [extra([1]), NO_VALUES]
    other = values_of([A("pay", {"int": 1})], name="pay")
    assert th.judge(0, out, "", act_trace(one), other, 10) == [
        extra([1]), "the element of --actions is for agent pay, not for the action of the trace, agent transfer(1)"]
    assert th.judge(0, out, "", act_trace(one, subject="supplier"), values_of([one]), 10) == [
        extra([1]), "the element of --actions is for agent transfer, not for the action of the trace, "
                    "supplier transfer(1)"]
    assert th.judge(0, out, "", act_trace(one), None, 10) == [extra([1])]
    # an action that is not an action of a trace is the same as nothing
    for bad in ({"name": "transfer"}, {"name": "transfer", "args": [1]}, {"name": "transfer", "args": [{}]}):
        assert not th.same_action(bad, bad)
    assert th.judge(0, out, "", act_trace({"name": "transfer", "args": [1]}), values_of([one]), 10) == [
        unmatched(1, "transfer(1)"), extra([1])]


def test_args_same_action_agrees_with_the_evaluator(tmp_path):
    """For every act of a trace, the monitors that the evaluator has decide it
    are those whose action in --actions --values is the same action by
    same_action: the rule of judge is the rule of the evaluator."""
    terms = ["pay", "transfer(1)", "transfer(1.0)", "transfer(2)", "transfer(-1.50, 2)", 'refund("x")',
             'refund("caf\\u00E9")', "pay(supplier)", "pay(f)", "ship(r.q)", "set(true)",
             'plan(DATETIME("2027-01-01T00:00:00Z"))', 'transfer("1")', 'pay("supplier")', "transfer(1, 2)",
             "pay()", 'refund("cafe\\u0301")']
    spec = write_spec(tmp_path, ";\n  ".join(f"agent MUST_NOT {a} WHEN f == true" for a in terms),
                      "f : Boolean METADATA,\n  r : Record { q : Integer } METADATA")
    pairs = monitored_actions(translate(spec.read_text(encoding="utf-8")).core, values=True)
    values = {int(i): v for p in pairs for i, v in p["monitor_values"].items()}
    assert sorted(values) == list(range(1, len(terms) + 1))
    acts = ["pay", A("pay"), A("transfer", {"int": 1}), A("transfer", {"dec": "1.0"}),
            A("transfer", {"dec": "1.00"}), A("transfer", {"int": 2}), A("transfer", {"int": 3}),
            A("transfer", {"dec": "-1.5"}, {"dec": "2.0"}), A("transfer", {"int": 2}, {"dec": "-1.5"}),
            A("refund", {"str": "x"}), A("refund", {"str": "X"}), A("refund", {"str": "café"}),
            A("refund", {"str": "cafe\u0301"}), A("pay", {"name": "supplier"}), A("pay", {"str": "supplier"}),
            A("pay", {"name": "f"}), A("pay", {"bool": False}), A("ship", {"name": "r.q"}),
            A("ship", {"int": 7}), A("set", {"bool": True}), A("set", {"bool": False}),
            A("plan", {"time": "2027-01-01T00:00:00Z"}), A("plan", {"time": "2027-01-01T00:00:01Z"}),
            A("transfer", {"str": "1"}), A("transfer", {"int": 1}, {"int": 2}), A("transfer", {"name": "f"})]
    data = {"f": {"bool": False}, "r": {"record": {"q": {"int": 7}}}}
    entries = [entry(ACT, {"kind": "activate"}, data)]
    for a in acts:
        entries += [entry("2026-11-13T09:00:10Z", TICK, data),
                    entry("2026-11-13T09:00:10Z", {"kind": "act", "subject": "agent", "action": a,
                                                   "polarity": "must_not"}, data)]
    p = tmp_path / "acts.json"
    p.write_text(json.dumps({"scenario": "acts", "spec": str(spec), "entries": entries}), encoding="utf-8")
    code, lines = triel.check(str(spec), str(p))
    assert code == 0, lines
    deciding = {2 * k: set() for k in range(1, len(acts) + 1)}
    for o in map(triel.report_json, lines):
        if o["line"] == "MONITOR":
            for d in o["decisions"]:
                deciding[d["entry"]].add(o["term"])
    for k, a in enumerate(acts, 1):
        assert deciding[2 * k] == {i for i, v in values.items() if th.same_action(v, a)}, a
    # and the rule is not empty: some acts are decided by two monitors, some by none
    assert deciding[2] == deciding[4] == {1, 16} and deciding[6] == deciding[8] == deciding[10] == {2, 3}
    undecided = [k for k in range(1, len(acts) + 1) if not deciding[2 * k]]
    assert [acts[k - 1] for k in undecided] == [
        A("transfer", {"int": 3}), A("transfer", {"int": 2}, {"dec": "-1.5"}), A("refund", {"str": "X"}),
        A("pay", {"bool": False}), A("ship", {"int": 7}), A("set", {"bool": False}),
        A("plan", {"time": "2027-01-01T00:00:01Z"}), A("transfer", {"name": "f"})]


def test_decide_args_writes_the_acts_with_their_arguments(tmp_path):
    """The acts of the history and of the decision are written with their
    arguments, and judge allows the action by the monitor of its arguments.

    stage 2.6k: since stage 2.6e an act of a record without "placed" is written
    at its execution rounded down: the second act, executed 22.5 s after the
    activation, stands at 22, not at 23, after a second tick at 22."""
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT transfer(1) WHEN f == true;\n"
                                          "  agent MUST_NOT transfer(2) WHEN f == true")
    assert th.declared(fs) == {"signatures": {"agent": {"transfer": ["Integer"]}}, "reasons": [],
                               "actions": [["agent", A("transfer", {"int": 1})],
                                           ["agent", A("transfer", {"int": 2})]]}
    assert json.loads(json.dumps(fs)) == fs  # a host keeps the dict as JSON
    record, store, reasons = th.activation(fs, {"f": False}, H0)
    assert reasons == []
    history = [done(10, 10, action="transfer", args=ONE),
               done(20, "22.5", action="transfer", args=[{"int": 2}])]
    trace, _, reasons, _ = th.decide(fs, str(spec), record, history, store, {"f": False}, "agent",
                                     "transfer", H0 + 30, args=[1])
    assert reasons == []
    assert [(x["time"][-3:-1], x["event"]["action"]) for x in trace["entries"] if x["event"]["kind"] == "act"] \
        == [("10", A("transfer", {"int": 1})), ("22", A("transfer", {"int": 2})), ("30", A("transfer", {"int": 1}))]
    assert _host_ticks(trace) == [] and len(trace["entries"]) == 8  # with the second tick of the second act
    code, lines = run_trace(tmp_path, spec, trace["entries"])
    assert code == 0 and lines[-1] == "LAST ENTRY 7 : MONITOR 1 ALLOW", lines
    out = json.dumps([triel.report_json(x) for x in lines])
    assert th.judge(code, out, "", trace, values_pair(spec), 10) == []
    # the element of --actions without the values does not allow an action with arguments
    plain = {k: v for k, v in values_pair(spec).items() if k != "monitor_values"}
    assert th.judge(code, out, "", trace, plain, 10) == [extra([1]), NO_VALUES]


@pytest.mark.parametrize("types, args, values", [
    (["Integer"], [7], [{"int": 7}]),
    (["Integer"], [-7], [{"int": -7}]),
    (["Decimal"], [7], [{"dec": "7.0"}]),
    (["Decimal"], ["-1.50"], [{"dec": "-1.50"}]),
    (["Decimal"], [Decimal("2.5")], [{"dec": "2.5"}]),
    (["String"], ['café "x"'], [{"str": 'café "x"'}]),
    (["Boolean"], [True], [{"bool": True}]),
    (["DateTime"], ["2027-01-01T00:00:00Z"], [{"time": "2027-01-01T00:00:00Z"}]),
    (["DateTime"], [datetime(2027, 1, 1, tzinfo=timezone.utc)], [{"time": "2027-01-01T00:00:00Z"}]),
    (["Name"], ["supplier"], [{"name": "supplier"}]),
    (["Name"], ["r.q"], [{"name": "r.q"}]),
    (["Integer", "String", "Name"], (1, "x", "f"), [{"int": 1}, {"str": "x"}, {"name": "f"}]),
], ids=["an int", "a negative int", "an int for a Decimal", "a decimal string", "a Decimal", "a string",
        "a bool", "an ISO time", "a datetime", "a name", "a path", "three arguments"])
def test_decide_args_types_the_values_of_the_host_by_the_declaration(tmp_path, types, args, values):
    declare = [{"subject": "agent", "action": "transfer", "args": types}]
    # The record r, for the case "a path": a record of the history names only declared names
    # (stage 2.6t1).
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT pay WHEN f == true",
                                "f : Boolean METADATA,\n  r : Record { q : Integer } METADATA", declare=declare)
    record = {"time": th.exact(H0), "data": F_DATA}
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [], {}, {"f": False, "r": {"q": 1}}, "agent",
                                     "transfer", H0 + 30, args=args)
    assert reasons == [] and trace["entries"][-1]["event"]["action"] == A("transfer", *values)
    assert th.arguments(fs, "agent", "transfer", args) == (values, [])
    assert th.history_arguments(fs, [done(10, 11, action="transfer", args=values)]) == []


@pytest.mark.parametrize("types, args, reason", [
    (["Integer"], ["1"], ANOTHER_TYPE.format("'1'", "Integer")),
    (["Integer"], [True], ANOTHER_TYPE.format("True", "Integer")),
    (["Integer"], [1.0], NOT_FLOAT.format("1.0")),
    (["Decimal"], [1.5], NOT_FLOAT.format("1.5")),
    (["Decimal"], ["1e3"], ANOTHER_TYPE.format("'1e3'", "Decimal")),
    (["String"], [1], ANOTHER_TYPE.format("1", "String")),
    (["String"], ["cafe\u0301"],
     "argument 1 of agent transfer: a string that is not in Unicode NFC, and it is never normalised"),
    (["String"], ["\ud800"], "argument 1 of agent transfer: a string with a surrogate"),
    (["Boolean"], [1], ANOTHER_TYPE.format("1", "Boolean")),
    (["DateTime"], ["2027-01-01"], ANOTHER_TYPE.format("'2027-01-01'", "DateTime")),
    (["DateTime"], ["2027-01-01T00:00:00.5Z"], ANOTHER_TYPE.format("'2027-01-01T00:00:00.5Z'", "DateTime")),
    (["Name"], ["a b"], "argument 1 of agent transfer: 'a b' is not a name"),
    (["Name"], [1], "argument 1 of agent transfer: 1 is not a name"),
    (["Integer"], [None], "argument 1 of agent transfer: no value"),
    (["Integer"], [], "the action agent transfer: 0 arguments, and the host declares agent transfer(Integer)"),
    (["Integer"], [1, 2], "the action agent transfer: 2 arguments, and the host declares agent transfer(Integer)"),
    (["Integer", "String"], [1],
     "the action agent transfer: 1 argument, and the host declares agent transfer(Integer, String)"),
    (["Integer"], None, "the action agent transfer: no arguments, and the host declares agent "
                        "transfer(Integer): unknown arguments are not no arguments"),
    (["Integer"], 1, "the action agent transfer: its arguments are not a list: 1"),
], ids=["a string for an Integer", "a bool for an Integer", "a float for an Integer", "a float for a Decimal",
        "an exponent", "an int for a String", "a string not in NFC", "a surrogate", "an int for a Boolean",
        "a date", "a fraction of a second", "not a name", "an int for a Name", "None", "no argument",
        "two for one", "one for two", "no arguments at all", "not a list"])
def test_decide_args_holds_arguments_that_are_not_those_of_the_declaration(tmp_path, types, args, reason):
    declare = [{"subject": "agent", "action": "transfer", "args": types}]
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT pay WHEN f == true", declare=declare)
    record = {"time": th.exact(H0), "data": F_DATA}
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [], {}, {"f": False}, "agent", "transfer",
                                     H0 + 30, args=args)
    assert trace is None and reasons == [reason]
    ticket, _, reasons = th.decide_next({}, fs, str(spec), record, [], {}, {"f": False}, "agent",
                                        "transfer", H0 + 30, args=args)
    assert ticket is None and reasons == [reason]
    # arguments for an action that the host does not declare are held too
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [], {}, {"f": False}, "agent", "pay",
                                     H0 + 30, args=[1])
    assert trace is None and reasons == [
        "the action agent pay: the host gives arguments for it and does not declare it with arguments"]


@pytest.mark.parametrize("terms, declare, reasons", [
    ("agent MUST_NOT transfer WHEN f == true", TRANSFER,
     [CONTRADICTS.format(1, "transfer", "transfer(Integer)", "it has no arguments")]),
    ("agent MUST_NOT transfer(1) WHEN f == true;\n  agent MUST_NOT transfer(1, 2) WHEN f == true", TRANSFER,
     [CONTRADICTS.format(2, "transfer(1, 2)", "transfer(Integer)", "it has 2 arguments")]),
    ('agent MUST_NOT transfer("1") WHEN f == true;\n  agent MUST_NOT transfer(1.5) WHEN f == true', TRANSFER,
     [CONTRADICTS.format(1, 'transfer("1")', "transfer(Integer)", "its argument 1 is not an Integer"),
      CONTRADICTS.format(2, "transfer(1.5)", "transfer(Integer)", "its argument 1 is not an Integer")]),
    ('agent MUST_NOT pay("supplier") WHEN f == true;\n  agent MUST_NOT pay(supplier) WHEN f == true',
     [{"subject": "agent", "action": "pay", "args": ["Name"]}],
     [CONTRADICTS.format(1, 'pay("supplier")', "pay(Name)", "its argument 1 is not a name")]),
    ("agent MUST_NOT refund(supplier, true) WHEN f == true",
     [{"subject": "agent", "action": "refund", "args": ["String", "DateTime"]}],
     [CONTRADICTS.format(1, "refund(supplier, true)", "refund(String, DateTime)", "its argument 1 is not a String")]),
    ('agent MUST_NOT refund("cafe\\u0301") WHEN f == true',
     [{"subject": "agent", "action": "refund", "args": ["String"]}],
     [CONTRADICTS.format(1, 'refund("cafe\\769")', "refund(String)",
                         "its argument 1 is a string that is not in Unicode NFC")]),
    ("agent MUST_NOT pay WHEN f == true;\n  (agent MUST_NOT transfer WHEN f == true) THEN (agent MAY pay)",
     TRANSFER, [CONTRADICTS.format(2, "transfer", "transfer(Integer)", "it has no arguments")]),
    ("agent MUST_NOT pay WHEN f == true", {"agent": {"transfer": ["Integer"]}},
     ["the declaration of the host is not a list: {'agent': {'transfer': ['Integer']}}"]),
    ("agent MUST_NOT pay WHEN f == true",
     ["transfer", {"subject": "agent", "action": "transfer"},
      {"subject": "agent", "action": "transfer(1)", "args": ["Integer"]},
      {"subject": "agent", "action": "transfer", "args": []},
      {"subject": "agent", "action": "transfer", "args": ["Float"]},
      {"subject": "agent", "action": "transfer", "args": "Integer"},
      {"subject": "agent", "action": "transfer", "args": ["Integer"]},
      {"subject": "agent", "action": "transfer", "args": ["Decimal"]}],
     ["the declaration of the host, element 0: not an object with the keys subject, action and args: 'transfer'",
      "the declaration of the host, element 1: not an object with the keys subject, action and args: "
      "{'subject': 'agent', 'action': 'transfer'}",
      "the declaration of the host, element 2: subject and action are names: 'agent', 'transfer(1)'",
      "the declaration of the host, element 3: args is a list, not empty, of the types Integer, Decimal, "
      "String, Boolean, DateTime, Name: []",
      "the declaration of the host, element 4: args is a list, not empty, of the types Integer, Decimal, "
      "String, Boolean, DateTime, Name: ['Float']",
      "the declaration of the host, element 5: args is a list, not empty, of the types Integer, Decimal, "
      "String, Boolean, DateTime, Name: 'Integer'",
      "the declaration of the host, element 7: the action agent transfer is declared twice"]),
], ids=["without arguments", "another number", "another type", "a string for a name", "a name for a string",
        "a string not in NFC", "inside a composite term", "not a list", "elements that cannot be read"])
def test_args_a_declaration_that_the_specification_contradicts_holds_every_action(tmp_path, terms, declare,
                                                                                  reasons):
    spec, fs = declared_factors(tmp_path, terms, declare=declare)  # never an exception of spec_factors
    assert th.declaration(fs) == reasons
    record, store, got = th.activation(fs, {"f": False}, H0)
    assert got == reasons
    for action in ("open", "withdraw"):  # every action, also one that the specification does not name
        trace, _, got, _ = th.decide(fs, str(spec), record, [], store, {"f": False}, "agent", action,
                                     H0 + 30)
        assert trace is None and got == reasons
        ticket, _, got = th.decide_next({}, fs, str(spec), record, [], store, {"f": False}, "agent",
                                        action, H0 + 30)
        assert ticket is None and got == reasons


def test_args_what_the_declaration_does_not_refuse(tmp_path):
    """Another subject, other values and a number written otherwise are not
    refused.

    stage 2.6k: by decision 5 of the stage an obligation or a permission that
    names the declared action otherwise than the host writes it holds every
    action, as a prohibition does: the specification of the study, with MUST
    transfer and MAY transfer("x"), is now refused by its terms 5 and 6, and the
    rest of the test is that specification without them, and with an obligation
    and a permission that name the action as the host writes it."""
    terms = ("agent MUST_NOT transfer(1) WHEN f == true;\n  agent MUST_NOT transfer(1.0) WHEN f == true;\n"
             "  agent MUST_NOT transfer(-7) WHEN f == true;\n  supplier MUST_NOT transfer WHEN f == true;\n"
             '  agent MUST transfer BY DATETIME("2026-11-14T09:00:00Z");\n  agent MAY transfer("x")')
    spec, fs = declared_factors(tmp_path, terms)
    assert th.declaration(fs) == [
        "TERM 5: the obligation of agent transfer is not of the action that the host declares, agent "
        "transfer(Integer): it has no arguments; the host never writes it, so the obligation would never be "
        "fulfilled",
        'TERM 6: the permission of agent transfer("x") is not of the action that the host declares, agent '
        "transfer(Integer): its argument 1 is not an Integer; the host never writes it, so the permission "
        "would never apply"]
    terms = ("agent MUST_NOT transfer(1) WHEN f == true;\n  agent MUST_NOT transfer(1.0) WHEN f == true;\n"
             "  agent MUST_NOT transfer(-7) WHEN f == true;\n  supplier MUST_NOT transfer WHEN f == true;\n"
             '  agent MUST transfer(2) BY DATETIME("2026-11-14T09:00:00Z");\n  agent MAY transfer(3.0)')
    spec, fs = declared_factors(tmp_path, terms)
    assert th.declaration(fs) == []
    assert th.declared(fs)["actions"] == [["agent", A("transfer", {"int": 1})],
                                          ["agent", A("transfer", {"int": -7})]]
    assert th.signature(fs, "agent", "transfer") == ["Integer"]
    assert th.signature(fs, "supplier", "transfer") is None and th.signature(fs, "agent", "pay") is None
    record = {"time": th.exact(H0), "data": F_DATA}
    # the other subject writes its action without arguments, as before
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [], {}, {"f": False}, "supplier", "transfer",
                                     H0 + 30)
    assert reasons == [] and trace["entries"][-1]["event"]["action"] == "transfer"
    code, lines = run_trace(tmp_path, spec, trace["entries"])
    assert code == 0 and lines[-1] == "LAST ENTRY 2 : MONITOR 4 ALLOW"
    out = json.dumps([triel.report_json(x) for x in lines])
    assert th.judge(code, out, "", trace, values_pair(spec, subject="supplier"), 10) == []


@pytest.mark.parametrize("terms, derived, reasons", [
    (f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  {GUARD}", "n := COUNT ON agent transfer(1) WITHIN 1 HOUR", []),
    (f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  {GUARD}", "n := COUNT ON agent transfer(1.0) WITHIN 1 HOUR", []),
    (f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  {GUARD}", "n := COUNT ON agent transfer WITHIN 1 HOUR",
     [NOT_WRITTEN.format("transfer", "transfer(Integer)", "it has no arguments")]),
    (f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  {GUARD}", "n := COUNT ON agent transfer(1, 2) WITHIN 1 HOUR",
     [NOT_WRITTEN.format("transfer(1, 2)", "transfer(Integer)", "it has 2 arguments")]),
    (f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  {GUARD}", 'n := COUNT ON agent transfer("1") WITHIN 1 HOUR',
     [NOT_WRITTEN.format('transfer("1")', "transfer(Integer)", "its argument 1 is not an Integer")]),
    ("agent MUST_NOT transfer(1) WHEN n == true;\n  agent MUST_NOT withdraw WHEN n == true",
     "n := RUNNING ON agent transfer(1) WITHIN 1 HOUR RESET ON agent transfer",
     [NOT_WRITTEN.format("transfer", "transfer(Integer)", "it has no arguments")]),
    ("agent MUST_NOT transfer(1) WHEN n == true;\n  agent MUST_NOT withdraw WHEN n == true",
     "n := RUNNING ON agent transfer(1) WITHIN 1 HOUR RESET ON agent transfer(2, 3)",
     [NOT_WRITTEN.format("transfer(2, 3)", "transfer(Integer)", "it has 2 arguments")]),
    (f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  {GUARD}", "n := COUNT ON agent transfer(3) WITHIN 1 HOUR",
     [UNWRITTEN_ACTION.format("transfer(3)")]),
    (f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  (agent MUST_NOT transfer(1) WHEN f == true) THEN (agent MAY pay);"
     f"\n  {GUARD}", "n := COUNT ON agent transfer(1) WITHIN 1 HOUR", [UNWRITTEN_ACTION.format("transfer(1)")]),
    ("agent MUST_NOT transfer(1) WHEN n == true;\n  agent MUST_NOT withdraw WHEN n == true",
     "n := RECENT ON ARRIVAL f WITHIN 60 SECONDS", [UNWRITTEN_ARRIVAL]),
    (f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  agent MUST_NOT pay(1) WHEN f == true;\n  {GUARD}",
     "n := COUNT ON agent pay(1) WITHIN 1 HOUR", [UNWRITTEN_ARGS.format("pay(1)")]),
], ids=["written", "written, the number by its value", "the event without arguments", "another number",
        "another type", "a reset without arguments", "a reset with another number", "no monitor",
        "named in a composite term", "an arrival without MAX_AGE", "an action that is not declared"])
def test_args_unwritten_refuses_the_events_that_the_library_does_not_write(tmp_path, terms, derived, reasons):
    spec, fs = declared_factors(tmp_path, terms, derived=derived)
    assert th.declaration(fs) == [] and th.unwritten(fs) == reasons
    record, store, got = th.activation(fs, {"f": False}, H0)
    assert got == reasons
    trace, _, got, _ = th.decide(fs, str(spec), record, [], store, {"f": False}, "agent", "withdraw", H0 + 30)
    assert (trace is None, got) == (bool(reasons), reasons)


def test_args_a_history_that_does_not_say_which_action_was_executed_holds_every_action(tmp_path):
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT transfer(1) WHEN f == true;\n"
                                          "  agent MUST_NOT pay WHEN f == true")
    record = {"time": th.exact(H0), "data": F_DATA}

    def held(history, factors=fs):
        trace, _, reasons, _ = th.decide(factors, str(spec), record, history, {}, {"f": False}, "agent",
                                         "pay", H0 + 100)
        assert (trace is None) == bool(reasons)
        return reasons
    assert held([done(10, 11, action="transfer", args=ONE), done(20, 21)]) == []
    # recorded before the host declared the action: unknown arguments are not "no arguments"
    assert held([done(10, 11, action="transfer")]) == [UNKNOWN.format(0)]
    assert held([done(10, 11), done(20, 21, action="transfer"), done(30, 31, action="transfer")]) == [
        UNKNOWN.format(1)]
    assert th.history_arguments(fs, [done(10, 11, action="transfer")]) == [UNKNOWN.format(0)]
    # arguments that are not values of the trace of the declared types
    for bad in ([], [1], [{"int": 1}, {"int": 2}], [{"dec": "1.0"}], [{"str": "1"}], [{"int": True}], "1", None,
                [{"int": 1, "dec": "1.0"}]):
        assert held([done(10, 11, action="transfer", args=bad)]) == [
            "record 0 of the history (agent transfer): its arguments are not values of the trace for agent "
            f"transfer(Integer): {bad!r}"]
    # arguments of an action that the host does not declare, or no longer declares
    undeclared = ("record 0 of the history (agent pay) has arguments, and the host does not declare the "
                  "action with arguments: the trace cannot say which action was executed")
    assert held([done(10, 11, args=ONE)]) == [undeclared]
    plain = th.spec_factors(spec.read_text(encoding="utf-8"))
    assert held([done(10, 11, args=ONE)], plain) == [undeclared]
    assert held([done(10, 11)], plain) == []


def test_decide_next_args_the_ticket_and_the_records_carry_the_arguments(tmp_path):
    """The ticket, the action that waits and the record of the history carry
    the arguments, and the next decision has the act with them.

    stage 2.6k: since stage 2.6e (third part) the record of settle carries
    "placed", the time of the tick of its decision, and a later trace writes its
    act right after that tick: the act of the first record, executed a second
    after its decision, has no second tick, and the second trace has 5 entries,
    not 6."""
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT transfer(1) WHEN f == true;\n"
                                          "  agent MUST_NOT transfer(2) WHEN f == true")
    pair = values_pair(spec)
    record = {"time": th.exact(H0), "data": F_DATA}
    ticket, store, reasons = th.decide_next({}, fs, str(spec), record, [], {}, {"f": False}, "agent",
                                            "transfer", H0 + 10, args=[1])
    assert reasons == [] and ticket["args"] == ONE and ticket["action"] == "transfer"
    reasons, seq = th.admit({}, ticket, 0, report(last_line(2, *allow(1))), "", pair, 10)
    assert reasons == [] and seq == {"pending": dict(pending(ticket), args=ONE), "turn": 0}
    # the outcome of the same name with other arguments, or without them, is not that of the action that waits
    for other in (dict(ticket, args=[{"int": 2}]), {k: v for k, v in ticket.items() if k != "args"}):
        with pytest.raises(th.HostError, match=NOT_THIS):
            th.settle(seq, [], other, H0 + 11)
    seq, history = th.settle(seq, [], ticket, H0 + 11)
    assert history == [dict(done(10, 11, action="transfer"), placed=ticket["placed"], args=ONE)] and \
        seq == {"pending": None, "turn": 1}
    # the next decision has the act of the history with its arguments; all of it is JSON
    seq, history = json.loads(json.dumps([seq, history]))
    ticket2, store, reasons = th.decide_next(seq, fs, str(spec), record, history, store, {"f": False},
                                             "agent", "transfer", H0 + 20, args=[2])
    assert reasons == [] and json.loads(json.dumps(ticket2)) == ticket2
    assert [x["event"]["action"] for x in ticket2["trace"]["entries"] if x["event"]["kind"] == "act"] == [
        A("transfer", {"int": 1}), A("transfer", {"int": 2})]
    # admit judges the action of the ticket with its arguments: transfer(2) is decided by TERM 2
    assert len(ticket2["trace"]["entries"]) == 5  # the first act stands right after its tick, at its "placed"
    assert th.admit(seq, ticket2, 0, report(last_line(4, *allow(1))), "", pair, 10) == (
        [decided_not(2, "transfer(2)"), extra([1])], seq)
    reasons, seq = th.admit(seq, ticket2, 0, report(last_line(4, *allow(2))), "", pair, 10)
    assert reasons == [] and seq["pending"]["args"] == [{"int": 2}]
    # an action not executed never enters the history
    assert th.settle(seq, history, ticket2, None) == ({"pending": None, "turn": 2}, history)
    # an action without arguments of the same host has a ticket and records as before
    spec2, fs2 = declared_factors(tmp_path, "agent MUST_NOT pay WHEN f == true", name="bare")
    ticket3, _, reasons = th.decide_next({}, fs2, str(spec2), record, [], {}, {"f": False}, "agent", "pay", H0 + 10)
    assert reasons == [] and "args" not in ticket3
    reasons, seq3 = th.admit({}, ticket3, 0, report(last_line(2, *allow(1))), "", pair_of(1), 10)
    assert reasons == [] and seq3 == {"pending": pending(ticket3), "turn": 0}
    assert th.settle(seq3, [], ticket3, H0 + 11)[1] == [dict(done(10, 11), placed=ticket3["placed"])]


def test_args_one_action_at_a_time_and_whole_seconds_hold_with_arguments(tmp_path):
    """One action at a time and the whole seconds of the trace hold with
    arguments as without.

    stage 2.6k: since stage 2.6e an act is written at its execution rounded
    down, and a derived factor is held by its value: the act of transfer(1)
    executed at 10.2 s stands at 10, and n is 0 at 70.6 s by the exact times and
    in the trace, so the study's reason "... is more than 60 s before the host
    clock ..." is gone; two acts at 10.9 s and 10.95 s, both written at 10, give
    n the value 1 by the exact times and 0 or 2 in every trace, and the reason is
    "derived factor n: A by the exact times, B in the trace: decide again
    later". And since stage 2.6e decide holds a decision on a history executed
    later than the host clock for a specification with a block DERIVED
    (out_of_contract), with the reason that decide_next gives: decide_next gives
    it twice."""
    spec, fs = declared_factors(
        tmp_path, f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  agent MUST_NOT transfer(2) WHEN 2 <= n;\n  {GUARD}",
        derived="n := COUNT ON agent transfer(1) WITHIN 60 SECONDS")
    record = {"time": th.exact(H0), "data": F_DATA}

    def decide(history, s, action="withdraw", **kw):
        return th.decide(fs, str(spec), record, history, {}, {"f": False}, "agent", action,
                         H0 + Decimal(str(s)), **kw)

    def one(d, e):
        return done(d, e, action="transfer", args=ONE)

    def two(d, e):
        return done(d, e, action="transfer", args=[{"int": 2}])
    # a history out of turn
    assert decide([one(10, 20), one(15, 16)], 100)[2] == [late(0, 1, "agent transfer", "agent transfer")]
    # whole seconds: transfer(1), an event of n, on the edge of its window; transfer(2) is no event of n
    assert decide([one(10, "10.2")], "70.6")[2] == []
    trace = decide([one(10, "10.2")], "70.6")[0]
    # the act at 10 s, the withdrawal at 71 s (09:01:11)
    assert [x["time"][-3:-1] for x in trace["entries"] if x["event"]["kind"] == "act"] == ["10", "11"]
    assert decide([one("10.9", "10.9"), one("10.92", "10.95")], "70.95")[2] == [
        "derived factor n: 1 by the exact times, 0 in the trace: decide again later"]
    assert decide([two("10.9", "10.9"), two("10.92", "10.95")], "70.95")[2] == []
    assert decide([two(10, "10.2")], "70.6")[2] == []
    assert decide([one(10, "10.2")], "70.6", "transfer", args=[1])[2] == []
    assert decide([one("10.9", "10.9"), one("10.92", "10.95")], "70.95", "transfer", args=[1])[2] == [
        "derived factor n: 1 by the exact times, 0 in the trace: decide again later"]
    # decide_next: the host clock earlier than an execution; for a specification with a block
    # DERIVED decide gives the same reason (out_of_contract)
    assert th.decide_next({}, fs, str(spec), record, [one(10, 50)], {}, {"f": False}, "agent", "transfer",
                          H0 + 30, args=[1])[2] == [early(0, "agent transfer")] * 2
    # the order of the decisions at one time, and the second tick before an act in a later second
    history = [two(20, 25), one(10, "12.5"), one(20, 20)]
    assert th.decision_order(history) == [1, 2, 0]
    trace, _, reasons, _ = decide(history, 30)
    assert reasons == [] and _host_ticks(trace) == []
    assert [(x["time"][-3:-1], x["event"]["kind"], x["event"].get("action")) for x in trace["entries"][1:]] == [
        ("10", "tick", None), ("12", "tick", None), ("12", "act", A("transfer", {"int": 1})),
        ("20", "tick", None), ("20", "act", A("transfer", {"int": 1})),
        ("20", "tick", None), ("25", "tick", None), ("25", "act", A("transfer", {"int": 2})),
        ("30", "tick", None), ("30", "act", "withdraw")]
    code, lines = run_trace(tmp_path, spec, trace["entries"])
    assert code == 3 and lines[-1] == "LAST ENTRY 10 : MONITOR 3 BLOCK", lines  # n = 2 at the withdrawal


# --- Stage 2.6k: the tests of the stage ------------------------------------------------

def otherwise(i, kind, action, types, why):
    """The reason to hold every action for a term that names a declared action
    otherwise than the host writes it (decision 5 of the stage)."""
    would = {"prohibition": "the prohibition would never apply",
             "obligation": "the obligation would never be fulfilled",
             "permission": "the permission would never apply"}[kind]
    return (f"TERM {i}: the {kind} of agent {action} is not of the action that the host declares, agent "
            f"{types}: {why}; the host never writes it, so {would}")


BY = 'BY DATETIME("2026-11-14T09:00:00Z")'


@pytest.mark.parametrize("terms, reasons", [
    (f"agent MUST transfer {BY}", [otherwise(2, "obligation", "transfer", "transfer(Integer)", "it has no arguments")]),
    ("agent MAY transfer(1, 2)", [otherwise(2, "permission", "transfer(1, 2)", "transfer(Integer)", "it has 2 arguments")]),
    ("agent MUST transfer(1) WITHIN 10 DAYS ELSE agent MUST transfer BY 5 DAYS",
     [otherwise(2, "obligation", "transfer", "transfer(Integer)", "it has no arguments")]),
    ('agent MUST transfer("x") WITHIN 10 DAYS ELSE agent MUST transfer(2) BY 5 DAYS',
     [otherwise(2, "obligation", 'transfer("x")', "transfer(Integer)", "its argument 1 is not an Integer")]),
    ("(agent MUST_NOT withdraw WHEN f == true) THEN (agent MAY transfer)",
     [otherwise(2, "permission", "transfer", "transfer(Integer)", "it has no arguments")]),
    ("later := agent MAY transfer(true);\n  (agent MUST_NOT withdraw WHEN f == true) THEN REF later",
     [otherwise(2, "permission", "transfer(true)", "transfer(Integer)", "its argument 1 is not an Integer"),
      otherwise(3, "permission", "transfer(true)", "transfer(Integer)", "its argument 1 is not an Integer")]),
    (f"agent MUST transfer(1) {BY};\n  agent MAY transfer(2.0);\n"
     "  agent MUST transfer(3) WITHIN 10 DAYS ELSE agent MUST transfer(4) BY 5 DAYS", []),
], ids=["MUST without arguments", "MAY with two", "the second action of MUST ... ELSE",
        "the first action of MUST ... ELSE", "inside a composite term", "through REF", "named as the host writes it"])
def test_args_obligation_named_otherwise_holds(tmp_path, terms, reasons):
    """Decision 5 of the stage: an obligation (MUST, both actions of MUST ...
    WITHIN ... ELSE) or a permission (MAY) that names a declared action
    otherwise than the host writes it, at the top level or inside a composite
    term (through REF), holds every action, at the activation and at every
    decision, with a reason that names the term; without the declaration the
    specification is read as at the base."""
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT pay WHEN f == true;\n  " + terms)
    assert th.declaration(fs) == reasons
    record, store, got = th.activation(fs, {"f": False}, H0)
    assert got == reasons
    for action in ("pay", "open"):
        trace, _, got, _ = th.decide(fs, str(spec), record, [], store, {"f": False}, "agent", action, H0 + 30)
        assert (trace is None, got) == (bool(reasons), reasons)
        ticket, _, got = th.decide_next({}, fs, str(spec), record, [], store, {"f": False}, "agent", action,
                                        H0 + 30)
        assert (ticket is None, got) == (bool(reasons), reasons)
    plain = th.spec_factors(spec.read_text(encoding="utf-8"))
    assert th.declaration(plain) == [] and th.activation(plain, {"f": False}, H0)[2] == []
    trace, _, got, _ = th.decide(plain, str(spec), record, [], store, {"f": False}, "agent", "pay", H0 + 30)
    assert got == [] and trace["entries"][-1]["event"]["action"] == "pay"


def test_args_record_with_args_and_no_declaration_holds(tmp_path):
    """Decision 5 of the stage: a record of the history with the key "args" of
    an action that the host does not declare with arguments holds every action,
    with a declaration of other actions and without any; the history says that
    the action had arguments, which no act of the trace could write."""
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT pay WHEN f == true;\n"
                                          "  agent MUST_NOT transfer(1) WHEN f == true")
    plain = th.spec_factors(spec.read_text(encoding="utf-8"))
    record = {"time": th.exact(H0), "data": F_DATA}
    why = ("record {} of the history (agent pay) has arguments, and the host does not declare the action "
           "with arguments: the trace cannot say which action was executed")
    for factors in (fs, plain):
        for args in (ONE, [], None, "1"):
            history = [done(10, 11), done(20, 21, args=args)]
            for action, more in (("pay", {}), ("open", {}), ("transfer", {"args": [1]})):
                if factors is plain and more:
                    continue  # without a declaration transfer is decided without arguments
                trace, _, got, _ = th.decide(factors, str(spec), record, history, {}, {"f": False}, "agent",
                                             action, H0 + 30, **more)
                assert trace is None and got == [why.format(1)], (args, action)
                ticket, _, got = th.decide_next({}, factors, str(spec), record, history, {}, {"f": False},
                                                "agent", action, H0 + 30, **more)
                assert ticket is None and got == [why.format(1)]
        # the same record without the key is the record of the base
        assert th.decide(factors, str(spec), record, [done(10, 11), done(20, 21)], {}, {"f": False}, "agent",
                         "pay", H0 + 30)[2] == []
    # another subject of the declared name: its action is not declared
    held = [dict(done(10, 11, subject="supplier", action="transfer"), args=ONE)]
    assert th.history_arguments(fs, held) == [
        "record 0 of the history (supplier transfer) has arguments, and the host does not declare the action "
        "with arguments: the trace cannot say which action was executed"]


@pytest.mark.parametrize("action, types, term, value, monitor", [
    ("a", "Integer", "a(1.0)", 1, 2),
    ("b", "Decimal", "b(2)", Decimal("2.00"), 3),
    ("b", "Decimal", "b(2)", "2.0", 3),
    ("b", "Decimal", "b(2)", 2, 3),
    ("c", "String", 'c("caf\\u00E9")', "café", 4),
    ("d", "Boolean", "d(true)", True, 5),
    ("e", "DateTime", 'e(DATETIME("2027-01-01T00:00:00Z"))', "2027-01-01T00:00:00Z", 6),
    ("e", "DateTime", 'e(DATETIME("2027-01-01T00:00:00Z"))', datetime(2027, 1, 1, tzinfo=timezone.utc), 6),
    ("g", "Name", "g(supplier)", "supplier", 7),
], ids=["an Integer written 1.0", "a Decimal written 2", "a Decimal string", "an int for a Decimal",
        "a String in NFC", "a Boolean", "a DateTime string", "a datetime", "a Name"])
def test_args_types_of_the_declaration(tmp_path, action, types, term, value, monitor):
    """Decision 5 of the stage: the types of a declaration and the values of the
    host for them (an int, not a bool, for an Integer; an int, not a bool, a
    Decimal or a decimal string for a Decimal; a str in NFC for a String; a bool
    for a Boolean; a datetime with a time zone or an ISO-8601 UTC string with Z
    in whole seconds for a DateTime; a name or a dotted path for a Name; never a
    float), and a specification that writes an Integer as 1.0 or a Decimal as a
    whole number: the act of the host is the action of the monitor for the
    evaluator, and judge allows it by that monitor."""
    declare = [{"subject": "agent", "action": a, "args": [t]} for a, t in
               (("a", "Integer"), ("b", "Decimal"), ("c", "String"), ("d", "Boolean"), ("e", "DateTime"),
                ("g", "Name"))]
    terms = ";\n  ".join(["agent MUST_NOT pay WHEN f == true"] + [
        f"agent MUST_NOT {t} WHEN f == true" for t in
        ("a(1.0)", "b(2)", 'c("caf\\u00E9")', "d(true)", 'e(DATETIME("2027-01-01T00:00:00Z"))', "g(supplier)")])
    spec, fs = declared_factors(tmp_path, terms, declare=declare)
    assert th.declaration(fs) == []
    record = {"time": th.exact(H0), "data": F_DATA}
    trace, _, reasons, _ = th.decide(fs, str(spec), record, [], {}, {"f": False}, "agent", action, H0 + 30,
                                     args=[value])
    assert reasons == []
    code, lines = run_trace(tmp_path, spec, trace["entries"])
    out = json.dumps([triel.report_json(x) for x in lines])
    assert code == 0 and lines[-1] == f"LAST ENTRY 2 : MONITOR {monitor} ALLOW", lines
    assert th.judge(code, out, "", trace, values_pair(spec, action), 10) == []


@pytest.mark.parametrize("types, value, reason", [
    ("Integer", True, ANOTHER_TYPE.format("True", "Integer").replace("transfer", "x")),
    ("Decimal", True, ANOTHER_TYPE.format("True", "Decimal").replace("transfer", "x")),
    ("Decimal", 2.0, NOT_FLOAT.format("2.0").replace("transfer", "x")),
    ("Integer", 1.0, NOT_FLOAT.format("1.0").replace("transfer", "x")),
    ("String", "café", "argument 1 of agent x: a string that is not in Unicode NFC, and it is never normalised"),
    ("DateTime", datetime(2027, 1, 1), ANOTHER_TYPE.format(repr(datetime(2027, 1, 1)), "DateTime").replace(
        "transfer", "x")),
    ("DateTime", datetime(2027, 1, 1, 0, 0, 0, 500000, tzinfo=timezone.utc),
     ANOTHER_TYPE.format(repr(datetime(2027, 1, 1, 0, 0, 0, 500000, tzinfo=timezone.utc)), "DateTime").replace(
         "transfer", "x")),
    ("Name", "r..q", "argument 1 of agent x: 'r..q' is not a name"),
    ("Boolean", "true", ANOTHER_TYPE.format("'true'", "Boolean").replace("transfer", "x")),
], ids=["a bool for an Integer", "a bool for a Decimal", "a float for a Decimal", "a float for an Integer",
        "a String not in NFC", "a datetime without a time zone", "a fraction of a second", "not a path",
        "a string for a Boolean"])
def test_args_types_of_the_declaration_refuse_other_values(tmp_path, types, value, reason):
    """Decision 5 and 8 of the stage: the values that a declared type does not
    take hold the action; a Decimal never takes a bool or a float."""
    declare = [{"subject": "agent", "action": "x", "args": [types]}]
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT pay WHEN f == true", declare=declare)
    record = {"time": th.exact(H0), "data": F_DATA}
    assert th.decide(fs, str(spec), record, [], {}, {"f": False}, "agent", "x", H0 + 30, args=[value])[2] == [reason]


def composite(*terms):
    return ("the action is named in a prohibition inside the composite term "
            + ", ".join(f"TERM {k}" for k in terms) + ", which no monitor decides")


def test_judge_args_composite_values(tmp_path):
    """Decision 4 of the stage: for an action written with arguments, judge holds
    it by a composite term of composite_prohibitions only when an action of the
    list of that term in composite_values (--actions --values) is the act, or
    names it with another shape, or the list cannot be read; an element without
    composite_values holds it by every such term, as at the base, and so does
    every element for an action written without arguments."""
    one, two, three = A("transfer", {"int": 1}), A("transfer", {"int": 2}), A("transfer", {"int": 3})
    out = report(last_line(2, *allow(1)))

    def judged_by(values, act=one, terms=(5, 7)):
        pair = dict(values_of([act]), composite_prohibitions=list(terms))
        if values is not None:
            pair["composite_values"] = values
        return th.judge(0, out, "", act_trace(act), pair, 10)
    assert judged_by({"5": [two], "7": [three, A("transfer", {"dec": "2.5"})]}) == []
    assert judged_by({"5": [two], "7": [three, A("transfer", {"dec": "1.00"})]}) == [composite(7)]
    assert judged_by({"5": [one], "7": [one]}) == [composite(5, 7)]
    # another shape: no arguments, another number of them, an argument of another kind
    for other in ("transfer", A("transfer"), A("transfer", {"int": 1}, {"int": 2}), A("transfer", {"str": "1"}),
                  A("transfer", {"name": "supplier"})):
        assert judged_by({"5": [two], "7": [other]}) == [composite(7)], other
    # a list that cannot be read, and no composite_values at all
    for bad in ({"5": [two]}, {"5": [two], "7": []}, {"5": [two], "7": "transfer(3)"},
                {"5": [two], "7": [A("pay", {"int": 3})]}, {"5": [two], "7": [{"name": "transfer"}]}, ["5", "7"]):
        assert judged_by(bad) == ([composite(5, 7)] if isinstance(bad, list) else [composite(7)]), bad
    assert judged_by(None) == [composite(5, 7)]
    # an action written without arguments: composite_values is not read
    bare = dict(pair_of(1), action="transfer", composite_prohibitions=[5], composite_values={"5": [two]})
    assert th.judge(0, out, "", act_trace("transfer"), bare, 10) == [composite(5)]
    # through the translator and the evaluator: TERM 2 prohibits transfer(2) inside a composite term
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT transfer(1) WHEN f == true;\n"
                                          "  (agent MUST_NOT transfer(2) WHEN f == true) THEN (agent MAY pay)")
    assert th.declaration(fs) == []
    pair = values_pair(spec)
    assert pair["composite_values"] == {"2": [two]}
    plain = {k: v for k, v in pair.items() if k not in ("monitor_values", "composite_values")}
    record = {"time": th.exact(H0), "data": F_DATA}
    for args, code_wanted, held in (([1], 0, []), ([2], 5, ["triel check exit 5: NO DECISION: no monitor "
                                                             "decides this action", composite(2)])):
        trace, _, reasons, _ = th.decide(fs, str(spec), record, [], {}, {"f": False}, "agent", "transfer",
                                         H0 + 30, args=args)
        assert reasons == []
        code, lines = run_trace(tmp_path, spec, trace["entries"])
        assert code == code_wanted, lines
        got = json.dumps([triel.report_json(x) for x in lines])
        assert th.judge(code, got, "", trace, pair, 10) == held
        assert composite(2) in th.judge(code, got, "", trace, plain, 10)


def test_decide_next_args_a_session_with_placed_and_a_count(tmp_path):
    """A session of decide_next, admit and settle with arguments, the checks of
    triel check run: every record carries "placed" and "args", a later trace
    writes the act of a record right after the tick at its "placed" (not at its
    execution), and the derived factor n, a COUNT of transfer(1), counts the act
    at that place: the third transfer(1) and the withdrawal are blocked."""
    spec, fs = declared_factors(
        tmp_path, f"agent MUST_NOT transfer(1) WHEN 2 <= n;\n  agent MUST_NOT transfer(2) WHEN 2 <= n;\n  {GUARD}",
        derived="n := COUNT ON agent transfer(1) WITHIN 1 HOUR")
    pair = values_pair(spec)
    record, store, reasons = th.activation(fs, {"f": False}, H0)
    assert reasons == []
    seq, history = {}, []

    def step(action, at, args=None, executed=None, pair=pair):
        nonlocal seq, history, store
        ticket, store, reasons = th.decide_next(seq, fs, str(spec), record, history, store, {"f": False}, "agent",
                                                action, H0 + Decimal(str(at)), args=args)
        assert reasons == [], reasons
        code, lines = run_trace(tmp_path, spec, ticket["trace"]["entries"])
        reasons, seq = th.admit(seq, ticket, code, json.dumps([triel.report_json(x) for x in lines]), "",
                                pair, 10)
        if not reasons:
            seq, history = th.settle(seq, history, ticket, H0 + Decimal(str(executed)))
            seq, history = json.loads(json.dumps([seq, history]))
        return ticket, reasons
    t1, held = step("transfer", "10.4", [1], "12.7")
    assert held == [] and t1["placed"] == "2026-11-13T09:00:11Z" and t1["args"] == ONE
    assert history[0]["placed"] == t1["placed"] and history[0]["args"] == ONE
    t2, held = step("transfer", 20, [2], "21.5")
    assert held == [] and history[1]["args"] == [{"int": 2}]
    t3, held = step("transfer", 30, [1], "30.2")
    assert held == []
    # the acts of the records at their "placed", right after their ticks; transfer(2) is no event of n
    assert [(x["time"][-3:-1], x["event"]["kind"], x["event"].get("action")) for x in t3["trace"]["entries"][1:]] == [
        ("11", "tick", None), ("11", "act", A("transfer", {"int": 1})),
        ("20", "tick", None), ("20", "act", A("transfer", {"int": 2})),
        ("30", "tick", None), ("30", "act", A("transfer", {"int": 1}))]
    # n = 2: the third transfer(1) and the withdrawal are blocked; transfer(2) is blocked by its own monitor
    for action, args, term in (("transfer", [1], 1), ("withdraw", None, 3), ("transfer", [2], 2)):
        ticket, held = step(action, 40, args, 41)
        assert held == [f"triel check exit 3: BLOCK: monitor TERM {term} blocks the action"], held
        assert ticket["trace"]["entries"][-1]["time"] == "2026-11-13T09:00:40Z"
    assert len(history) == 3 and [x["placed"][-3:-1] for x in history] == ["11", "20", "30"]
    assert seq == {"pending": None, "turn": 3}


def test_args_the_declaration_is_kept_with_every_factor_in_its_form(tmp_path):
    """The declaration is kept under the key "declared" with every factor, and the
    form of the monitors does not change; a dict with the key at some factors and
    not at others, with values that differ, or with a value not in the form that
    spec_factors writes, holds every action, as the key "derived" does; a dict
    without the key at any factor is read as at the base."""
    spec, fs = declared_factors(tmp_path, "agent MUST_NOT transfer(1) WHEN f == true;\n  agent MUST_NOT pay WHEN f == true",
                                factors="f : Boolean METADATA,\n  g : Boolean METADATA")
    plain = th.spec_factors(spec.read_text(encoding="utf-8"))
    assert {n: {k: v for k, v in f.items() if k != "declared"} for n, f in fs.items()} == plain
    assert fs["f"]["declared"] == fs["g"]["declared"] == th.declared(fs)
    assert fs["f"]["monitors"]["form"] == th.FORM
    answers = {"f": False, "g": False}
    record = {"time": th.exact(H0), "data": {"f": {"bool": False}, "g": {"bool": False}}}
    some = {"f": fs["f"], "g": plain["g"]}
    other = json.loads(json.dumps(fs))
    other["g"]["declared"]["signatures"]["agent"]["transfer"] = ["Decimal"]
    broken = json.loads(json.dumps(fs))
    for f in broken.values():
        f["declared"]["actions"] = [["agent", "transfer"]]
    for factors, why in ((some, "the key declared is not with every factor"),
                         (other, "the values of the key declared differ"),
                         (broken, "the key declared is not {signatures, reasons, actions} as spec_factors writes "
                                  "the declaration of the host")):
        assert th.declared(factors) is None
        form = th.form_reasons(factors)
        assert len(form) == 1 and why in form[0], form
        assert th.activation(factors, answers, H0)[2] == form
        trace, _, reasons, _ = th.decide(factors, str(spec), record, [], {}, answers, "agent", "pay", H0 + 30)
        assert trace is None and reasons == th.form_reasons(factors, "agent", "pay")
    trace, _, reasons, _ = th.decide(plain, str(spec), record, [], {}, answers, "agent", "pay", H0 + 30)
    assert reasons == [] and th.declared(plain) is None and th.signature(plain, "agent", "transfer") is None


# --- A record of an action that the specification does not name (R6), a store out of order (R10)

UNNAMED_TERMS = ("agent MUST_NOT pay WHEN n >= 2;\n  agent MUST invoice WITHIN 2 DAYS;\n  arm MAY lift;\n"
                 "  agent MUST pack THEN arm MUST seal")
UNNAMED_DERIVED = "n := COUNT ON agent pay WITHIN 1 HOUR"


def unnamed_decision(tmp_path, records, without_named=False):
    """decide on a payment at ACT + 60 s after the records (SUBJECT, ACTION, MORE), decided and
    executed 10, 20, ... seconds after ACT, under a limit of two payments an hour: the trace,
    the reasons, and the exit code of triel check --last on the trace (None without one)."""
    spec = write_derived(tmp_path, UNNAMED_TERMS, "f : Boolean METADATA", UNNAMED_DERIVED)
    factors = th.spec_factors(spec.read_text(encoding="utf-8"))
    if without_named:  # the dict of a library before the key named
        factors = {n: {k: v for k, v in f.items() if k != "named"} for n, f in factors.items()}
    act, store, reasons = th.activation(factors, {"f": False}, H0)
    assert reasons == []
    history = [done(10 * k, 10 * k, subject, action, **more) for k, (subject, action, more) in enumerate(records, 1)]
    trace, _, reasons, _ = th.decide(factors, str(spec), act, history, store, {"f": False}, "agent", "pay", H0 + 60)
    code = None if trace is None else run_trace(tmp_path, spec, trace["entries"])[0]
    return trace, reasons, code


def unnamed(k, subject, action):
    return f"record {k} of the history ({subject} {action}): the specification has no such action"


def test_r6_a_record_of_an_action_that_the_specification_does_not_name_holds(tmp_path):
    """R6: a record of agent Pay, which the specification does not name, holds the payment with one
    reason, for the first such record; with agent pay in its place the count of the payments has
    it and the payment is blocked. A record of an action that only an obligation names (invoice),
    or a permission (lift of arm), or the second action of a sequence (seal of arm), is left alone.

    Wrong implementation on which it fails (run on it): unnamed_records that finds nothing."""
    pay, other = ("agent", "pay", {}), ("agent", "Pay", {})
    assert unnamed_decision(tmp_path, [pay, other, other])[1:] == ([unnamed(1, "agent", "Pay")], None)
    assert unnamed_decision(tmp_path, [("Agent", "pay", {})])[1:] == ([unnamed(0, "Agent", "pay")], None)
    assert unnamed_decision(tmp_path, [pay, pay])[1:] == ([], 3)
    border = [("agent", "invoice", {}), ("arm", "lift", {}), ("arm", "seal", {}), pay]
    assert unnamed_decision(tmp_path, border)[1:] == ([], 0)


def test_r6_a_record_written_as_a_tick(tmp_path):
    """R6: a record of agent Pay with "tick_only": true is written as a tick with its time and its
    data, and gives no reason; the count does not see it, and the payment is allowed. The key
    changes nothing for a record of agent pay, which the count counts, and nothing for a dict
    without the key named, which the rule does not check: the record of agent Pay is then written
    as an act, without a reason of R6, and triel check refuses the trace (R7). The arguments of
    a record written as a tick are not read (history_arguments).

    Wrong implementation on which it fails (run on it): tick_only that is never true."""
    other, pay = ("agent", "Pay", {"tick_only": True}), ("agent", "pay", {"tick_only": True})
    trace, reasons, code = unnamed_decision(tmp_path, [other, other])
    assert (reasons, code) == ([], 0)
    entries = trace["entries"]
    assert [e["event"] for e in entries[1:4]] == [{"kind": "tick"}] * 3
    assert [e["time"] for e in entries[1:5]] == [th.iso(int(H0) + t) for t in (10, 10, 20, 20)]
    assert all(e["data"] == F_DATA for e in entries[1:5])
    assert unnamed_decision(tmp_path, [pay, pay])[1:] == ([], 3)
    with_args = ("agent", "Pay", {"tick_only": True, "args": [5]})  # not read: no reason
    assert unnamed_decision(tmp_path, [with_args])[1:] == ([], 0)
    trace, reasons, code = unnamed_decision(tmp_path, [other], without_named=True)
    assert (reasons, code) == ([], 1)
    assert {"kind": "act", "subject": "agent", "action": "Pay", "polarity": "must_not"} in [
        e["event"] for e in trace["entries"]]


BACKWARD = ("factor price: the readings of the store are not in the order of their times: {} stands "
            "after {}")


def backward_store(tmp_path, first, second, of="decide"):
    """The reasons of decide, or of activation, on a store of price with a reading at 08:00:FIRST of
    90 and after it one at 08:00:SECOND of 30, under MAX_AGE 300 SECONDS ON_STALE BLOCK and a
    limit of 40, at 08:03:00."""
    factors = th.spec_factors(spec_text("agent MUST_NOT buy WHEN price > 40.0",
                                        "price : Decimal METADATA MAX_AGE 300 SECONDS ON_STALE BLOCK"))
    a, b = (th.exact(seconds(f"2026-11-13T08:00:{x}Z")) for x in (first, second))
    store = {"price": {"accepted": [[a, {"dec": "90.0"}], [b, {"dec": "30.0"}]], "conflict": None}}
    h, none = seconds("2026-11-13T08:03:00Z"), {"price": NO_NEW_READING}
    if of == "activation":
        return th.activation(factors, none, h, store)[2]
    act, _, reasons = th.activation(factors, none, seconds("2026-11-13T07:59:00Z"))
    assert reasons == []
    return th.decide(factors, "x.triel", act, [], store, none, "agent", "buy", h)[2], (a, b)


def test_r10_a_store_whose_readings_are_not_in_the_order_of_their_times(tmp_path):
    """R10: a reading at 08:00:10 and after it one at 08:00:05 holds the decision and the activation,
    with one reason that gives both times as the store has them; in the order of their times they
    give no reason. Two readings with one time are not out of the order of their times: when their
    values differ they have a reason of their own (the tests after this one).

    Wrong implementation on which it fails (run on it): store_order that finds nothing."""
    reasons, (a, b) = backward_store(tmp_path, "10", "05")
    assert reasons == [BACKWARD.format(b, a)]
    assert backward_store(tmp_path, "10", "05", "activation") == [BACKWARD.format(b, a)]
    assert backward_store(tmp_path, "05", "10")[0] == []
    assert backward_store(tmp_path, "05", "10", "activation") == []
    assert not any("not in the order of their times" in r for r in backward_store(tmp_path, "05", "05")[0])
    assert not any("not in the order of their times" in r for r in backward_store(tmp_path, "05", "05", "activation"))


# --- What a store and a history show themselves (stage 2.6t1) -------------------------------
#
# Two readings of a factor with one time and different values, where the order of the list
# would decide; and a name among the arguments of a record of the history that the
# specification does not declare, which no count can name.

TILL = spec_text("agent MUST_NOT pay(supplier) WHEN n >= 1;\n  agent MUST_NOT rest WHEN ok == false;\n"
                 "  agent MUST_NOT buy WHEN price > 40.0;\n  agent MUST_NOT sell WHEN rate > 2.0",
                 "ok : Boolean METADATA,\n  price : Decimal METADATA MAX_AGE 300 SECONDS ON_STALE BLOCK,\n"
                 "  rate : Decimal METADATA MAX_AGE 300 SECONDS ON_STALE USE_LAST,\n"
                 "  order : Optional<Record { id : Integer, box : Optional<Record { open : Boolean }> }> METADATA",
                 name="till").replace("INVARIANTS {", "DERIVED {\n  n := COUNT ON agent pay(supplier) WITHIN 1 DAY\n}\n\n"
                                      "INVARIANTS {")
TILL_ANSWERS = {"ok": True, "price": NO_NEW_READING, "rate": NO_NEW_READING, "order": {"id": 1}}
TILL_DATA = {"ok": {"bool": True}, "order": {"record": {"id": {"int": 1}}}}


@functools.lru_cache(maxsize=None)
def _till_json(args):
    return json.dumps(th.spec_factors(TILL, declare=[{"subject": "agent", "action": "pay", "args": list(args)}]))


def till(*args):
    """The factors of TILL with the declaration of agent pay(ARGS), pay(Name) without args."""
    return json.loads(_till_json(args or ("Name",)))


def till_store(*readings, name="price"):
    """A store with these accepted readings of a factor: (seconds after ACT, a decimal or None)."""
    return {name: {"accepted": [[x if isinstance(x, str) else th.exact(H0 + Decimal(str(x))),
                                 None if v is None else {"dec": v}] for x, v in readings], "conflict": None}}


def till_reasons(store, of="decide", action="buy"):
    """The reasons of decide on the action, or of activation, 100 seconds after ACT, on the store."""
    if of == "activation":
        return th.activation(till(), TILL_ANSWERS, H0 + 100, store)[2]
    return th.decide(till(), "till.triel", {"time": th.exact(H0), "data": TILL_DATA}, [], store, TILL_ANSWERS,
                     "agent", action, H0 + 100)[2]


def one_time_two_values(x, name="price"):
    return f"factor {name}: the store has two readings with one time {x} and different values"


@pytest.mark.parametrize("of", ["decide", "activation"])
def test_two_readings_of_a_store_with_one_time_and_different_values(of):
    """Two prices of one time, 90.0 and 30.0, hold the decision and the activation in both orders of
    the list, where the last one would decide; so does a reading kept without its value beside
    another one, and one time written in two ways, the reason then giving the time of the second
    as it stands in the store. An action that does not read the factor is held too, as by a store
    out of the order of its times. Two readings with one time and one value, or two kept without
    their value, and two times are left alone."""
    x = th.exact(H0 + 25)
    for a, b in (("90.0", "30.0"), ("30.0", "90.0"), (None, "30.0"), ("30.0", None), ("30.0", "30.00")):
        assert till_reasons(till_store((25, a), (25, b)), of) == [one_time_two_values(x)], (a, b)
        assert till_reasons(till_store((25, a), (25, b)), of, "rest") == [one_time_two_values(x)], (a, b)
    assert till_reasons(till_store((x, "90.0"), (x + ".0", "30.0")), of) == [one_time_two_values(x + ".0")]
    assert till_reasons(till_store((x + ".00", "90.0"), (x, "30.0")), of) == [one_time_two_values(x)]
    assert till_reasons(till_store((25, "30.0"), (25, "30.0")), of) == []
    assert till_reasons(till_store((25, "30.0"), (x + ".0", "30.0")), of) == []
    assert till_reasons(till_store((25, None), (25, None), (26, "30.0")), of) == []
    assert till_reasons(till_store((25, "90.0"), ("%s.1" % x, "30.0")), of) == []


@pytest.mark.parametrize("of", ["decide", "activation"])
def test_one_reason_of_a_store_for_a_factor(of):
    """One reason for a factor, for the first fault in the list, whichever it is, and one for each
    factor; a factor under ON_STALE USE_LAST is read too."""
    x, y = th.exact(H0 + 25), th.exact(H0 + 20)
    assert till_reasons(till_store((25, "90.0"), (25, "30.0"), (25, "20.0"), (20, "30.0")), of) == [one_time_two_values(x)]
    assert till_reasons(till_store((25, "90.0"), (20, "30.0"), (20, "40.0")), of) == [BACKWARD.format(y, x)]
    both = {**till_store((25, "90.0"), (25, "30.0")), **till_store((20, "1.0"), (20, "3.0"), name="rate")}
    assert till_reasons(both, of) == [one_time_two_values(x), one_time_two_values(y, "rate")]


def test_accept_writes_no_store_with_two_readings_of_one_time():
    """Two readings of a host with one time and two values are a conflict of accept, which keeps the
    first; with one time the same second, .2 and .8, they are two readings that the store keeps in
    their order, and neither is a reason of the store."""
    f, store = till(), {}
    for v, x in (("90.0", "25"), ("30.0", "25"), ("30.0", "26.2"), ("35.0", "26.8")):
        store, reasons = th.accept(f, store, dict(TILL_ANSWERS, price=Reading(v, H0 + Decimal(x))), H0 + 30)
        assert reasons == (["factor price: two readings with one time"] if (v, x) == ("30.0", "25") else [])
        assert th.store_order(f, store) == []
    assert [v for _, v in store["price"]["accepted"]] == [{"dec": "90.0"}, {"dec": "30.0"}, {"dec": "35.0"}]


TILL_NAMES = {"agent": True, "supplier": True, "ok": True, "price": True, "order": True, "order.id": True,
              "order.box": True, "order.box.open": True, "n": False, "carol": False, "Supplier": False, "order.Id": False,
              "order.open": False, "order.box.id": False, "order.id.x": False, "ok.id": False, "supplier.x": False}


def test_declares_is_the_rule_of_the_translator_and_of_triel_check():
    """The names that declares takes are those that the translator takes as an argument of an action
    in the specification, and those that _Core.declares of triel.py takes: a subject, a factor, a
    field of its record, also through an Optional; not a derived name."""
    f, core = till(), triel._Core(triel.sexp(_translate(TILL).core), ["agent", "supplier"])
    for name, want in TILL_NAMES.items():
        assert th.declares(f, name) is want, name
        assert core.declares(tuple(name.split("."))) is want, name
        rejected = _translate(TILL.replace("agent MUST_NOT rest WHEN", f"agent MUST_NOT hire({name}) WHEN")).rejected
        assert (not rejected) is want, (name, rejected)


def paid_to(*names, action="pay", **more):
    """Records of the history: payments of agent to names, a minute after each other."""
    return [dict(done(60 * k, 60 * k, action=action, args=[{"name": n}], **more), data=TILL_DATA)
            for k, n in enumerate(names, 1)]


def not_declared_name(k, name, n=1, who="agent pay"):
    return (f"record {k} of the history ({who}): argument {n} is the name {name}, which the specification does "
            "not declare")


def till_decide(history, action="rest", args=None, hidden=None, factors=None, store=None, h=3600, spec="till.triel",
                **answers):
    """decide on TILL, an hour after ACT."""
    return th.decide(factors or till(), spec, {"time": th.exact(H0), "data": TILL_DATA}, history, store or {},
                     dict(TILL_ANSWERS, **answers), "agent", action, H0 + h, args, hidden)


def test_a_name_of_the_history_that_is_not_declared_holds_every_action():
    """A record of a payment to carol, or to Supplier, holds the next payment, which the count of
    pay(supplier) would allow, and every other action; one reason, for the first such record. A
    payment to supplier is counted, and one to any declared name holds nothing. The name of the
    action that is decided holds nothing either."""
    for action, args in (("pay", ["supplier"]), ("rest", None)):
        for name, declared in TILL_NAMES.items():
            trace, _, reasons, _ = till_decide(paid_to("agent", name), action, args)
            assert reasons == ([] if declared else [not_declared_name(1, name)]), name
            assert (trace is not None) is declared, name
        assert till_decide(paid_to("carol", "dave"), action, args)[2] == [not_declared_name(0, "carol")]
    trace, _, reasons, _ = till_decide(paid_to("agent"), "pay", ["carol"])
    assert reasons == [] and trace["entries"][-1]["event"]["action"] == A("pay", {"name": "carol"})


def test_the_count_and_the_last_action_with_triel_check(tmp_path):
    """The traces of the test above in triel check --last: after a payment to supplier the next one
    is blocked, after one to agent it is allowed, and a last payment to carol has no decision, exit
    code 5. With the dict of an older library, without the key subjects, the payment to carol is
    written, and triel check refuses the trace, exit code 1."""
    spec = tmp_path / "till.triel"
    spec.write_text(TILL, encoding="utf-8")

    def code(name, *history, **more):
        trace, _, reasons, _ = till_decide(paid_to(*history), "pay", [name], spec=str(spec), **more)
        assert reasons == []
        return checked(spec, trace, tmp_path)[0]
    assert [code("supplier", "supplier"), code("supplier", "agent"), code("carol", "agent")] == [3, 0, 5]
    older = {n: {k: v for k, v in x.items() if k != "subjects"} for n, x in till().items()}
    assert code("supplier", "carol", factors=older) == 1


def test_which_argument_of_a_record_gives_the_reason():
    """One reason for a record, for its first name that is not declared, its number counting every
    argument; a string is no name; the reasons of today for a record come before it, and the
    first record with a fault gives the reason, whatever the fault."""
    f = till("String", "Name", "Name")

    def held(*records):
        return th.history_arguments(f, [dict(done(k, k), **({} if x is None else {"args": x})) for k, x in enumerate(records)])
    s, a, c, d = {"str": "carol"}, {"name": "agent"}, {"name": "carol"}, {"name": "dave"}
    assert held([s, a, a]) == []
    assert held([s, a, c]) == [not_declared_name(0, "carol", 3)]
    assert held([s, c, d]) == [not_declared_name(0, "carol", 2)]
    odd = {"str": "a" + chr(0x2060)}
    assert held([odd, c, a]) == ["record 0 of the history (agent pay): argument 1 has the hidden character U+2060 "
                                 "(WORD JOINER) at character 2 of the string"]
    unknown = ("record {} of the history (agent pay) has no arguments, and the host declares agent pay(String, Name, "
               "Name): its arguments are unknown, which is not an action without arguments")
    assert held([s, c, a], None) == [not_declared_name(0, "carol", 2)]
    assert held(None, [s, c, a]) == [unknown.format(0)]
    assert held([s, c]) == ["record 0 of the history (agent pay): its arguments are not values of the trace for agent "
                            "pay(String, Name, Name): [{'str': 'carol'}, {'name': 'carol'}]"]


def test_a_record_written_as_a_tick_is_not_read_for_its_names():
    f = th.spec_factors(TILL, declare=[{"subject": "agent", "action": x, "args": ["Name"]} for x in ("pay", "note")])
    assert th.history_arguments(f, paid_to("carol", action="note", tick_only=True)) == []
    assert th.history_arguments(f, paid_to("carol", action="note")) == [not_declared_name(0, "carol", who="agent note")]
    # The key changes nothing for an action that the specification names.
    assert th.history_arguments(f, paid_to("carol", tick_only=True)) == [not_declared_name(0, "carol")]


FORM_AGAIN = "the factors are not in the form that spec_factors writes ({}): read the specification again with spec_factors"


def test_the_form_of_the_key_subjects():
    """Every factor keeps the names of the block SUBJECTS, sorted. A dict where only some factors have
    the key, where its values differ or are not a list of names holds every decision and the
    activation, with one reason and without an exception, also with a name in the history that the
    key would decide. A dict without the key, of an older library, holds nothing and is not
    checked."""
    f = till()
    assert [x["subjects"] for x in f.values()] == [["agent", "supplier"]] * 4 and th.form_reasons(f) == []
    some = {n: {k: v for k, v in x.items() if n == "ok" or k != "subjects"} for n, x in f.items()}
    wrong = [(some, "the key subjects is not with every factor"),
             ({n: dict(x, subjects=[n]) for n, x in f.items()}, "the values of the key subjects differ")]
    wrong += [({n: dict(x, subjects=v) for n, x in f.items()}, "the key subjects is not a list of names")
              for v in ("agent", 5, None, {"agent": 1}, ["agent", 1], [["agent"]])]
    for g, why in wrong:
        assert th.form_reasons(g) == [FORM_AGAIN.format(why)]
        assert till_decide(paid_to("carol"), factors=g)[2] == [FORM_AGAIN.format(why)]
        assert th.activation(g, TILL_ANSWERS, H0)[2] == [FORM_AGAIN.format(why)]
    older = {n: {k: v for k, v in x.items() if k != "subjects"} for n, x in f.items()}
    assert th.form_reasons(older) == []
    assert [th.declares(g, "carol") for g in (f, older, *(g for g, _ in wrong[:4]))] == [False] + [True] * 5
    trace, _, reasons, _ = till_decide(paid_to("carol"), factors=older)
    assert reasons == [] and trace is not None


def test_an_effect_after_a_name_that_is_not_declared_is_still_recorded():
    """With hidden, a list, the reason of a name in the history goes into it and not among the
    reasons: no trace and no reason, with the store and the data of any effect, so that the host
    records the effect; with None it holds the action. Without such a name the effect has its
    trace, also when its own argument is a name that is not declared."""
    new = {"price": Reading("30.0", H0 + 3590)}
    for action, args in (("pay", ["supplier"]), ("pay", ["carol"]), ("rest", None)):
        right, wrong = [], []
        trace, store, reasons, data = till_decide(paid_to("agent"), action, args, right, **new)
        assert (trace is not None, reasons, right) == (True, [], [])
        assert till_decide(paid_to("agent", "carol", "dave"), action, args, wrong, **new) == (None, store, [], data)
        assert wrong == [not_declared_name(1, "carol")]
        assert store["price"]["accepted"] == [[th.exact(H0 + 3590), {"dec": "30.0"}]] and data["price"] == {"dec": "30.0"}
        assert till_decide(paid_to("agent", "carol"), action, args, **new)[::2] == (None, [not_declared_name(1, "carol")])


def test_an_effect_after_such_a_name_and_another_fault_is_refused():
    """Every other reason stays a reason, also when it is of a later record than the name: unknown
    arguments, an action that the specification does not name, a store that two readings of one
    time spoil, a missing answer. Before the record with the name, a record with another fault is
    the first one, and its reason alone is given, as today."""
    unknown = ("record {} of the history (agent pay) has no arguments, and the host declares agent pay(Name): its "
               "arguments are unknown, which is not an action without arguments")
    name, bare = paid_to("carol")[0], {k: v for k, v in paid_to("agent", "agent")[1].items() if k != "args"}

    def effect(history, **more):
        told = []
        trace, _, reasons, _ = till_decide(history, "pay", ["supplier"], told, **more)
        assert trace is None
        return reasons, told
    assert effect([name, bare]) == ([unknown.format(1)], [not_declared_name(0, "carol")])
    assert effect([bare, name]) == ([unknown.format(0)], [])
    assert effect([name, dict(bare, action="Pay")]) == (
        ["record 1 of the history (agent Pay): the specification has no such action"], [not_declared_name(0, "carol")])
    assert effect([name], store=till_store((25, "90.0"), (25, "30.0"))) == (
        [one_time_two_values(th.exact(H0 + 25))], [not_declared_name(0, "carol")])
    assert effect([name], price=("30.0", 1)) == (["factor price: a value without a source time"],
                                                 [not_declared_name(0, "carol")])


# --- A hidden character in the data (stage 2.6z, points 7 to 12) ---------------------------
#
# A string with a hidden character (hidden_fault of triel_to_core.py) looks like another string
# and is not equal to it. The library leaves such a value out of the data and holds an action
# whose monitors read it; a reading of a factor with MAX_AGE is accepted without its value; an
# argument is refused. No hidden character stands in this file as itself: each is chr() of its
# code point.

WJ, SHY, RLO = chr(0x2060), chr(0xAD), chr(0x202E)
MALLORY = "mal" + WJ + "lory"


def words(cp, name, k):
    return f"has the hidden character U+{cp:04X} ({name}) at character {k} of the string"


WJ_AT_4 = words(0x2060, "WORD JOINER", 4)
SHY_AT_2 = words(0xAD, "SOFT HYPHEN", 2)
RLO_AT_1 = words(0x202E, "RIGHT-TO-LEFT OVERRIDE", 1)

LEDGER = spec_text('agent MUST_NOT wire WHEN beneficiary == "mallory";\n  agent MUST_NOT audit WHEN frozen;\n'
                   '  agent MUST_NOT ship WHEN DEFAULT(parcel.label, "none") == "fragile";\n'
                   '  IF region == "north" THEN agent MUST notify',
                   "beneficiary : String METADATA,\n  remark : String METADATA,\n  frozen : Boolean METADATA,\n"
                   "  region : String METADATA,\n  parcel : Record { code : String, label : String } METADATA",
                   name="ledger")
LEDGER_ANSWERS = {"beneficiary": "bob", "remark": "r", "frozen": False, "region": "south",
                  "parcel": {"code": "c1", "label": "plain"}}
LEDGER_NAMES = sorted(LEDGER_ANSWERS)


def ledger(tmp_path):
    spec = tmp_path / "ledger.triel"
    spec.write_text(LEDGER, encoding="utf-8")
    return spec, th.spec_factors(LEDGER)


def checked(spec, trace, tmp_path, name="checked"):
    """The exit code of triel check --last on the trace, and whether the trace has a null or a
    hidden character."""
    p = tmp_path / f"{name}.json"
    p.write_text(json.dumps(trace), encoding="utf-8")
    text = json.dumps(trace, ensure_ascii=False)
    return triel.check(str(spec), str(p), last=True)[0], "null" in text or any(
        th.hidden_fault(x) for x in re.findall(r'"str": "((?:[^"\\]|\\.)*)"', text))


def ledger_decide(spec, f, action, at="2026-11-13T09:10:00Z", history=(), **more):
    activation, store, reasons = th.activation(f, LEDGER_ANSWERS, t(ACT))
    assert reasons == []
    return th.decide(f, str(spec), activation, list(history), store, dict(LEDGER_ANSWERS, **more),
                     "agent", action, t(at))


def test_read_is_the_paths_of_every_condition_and_invariant():
    """spec_factors keeps under "read", with every factor, the paths that a condition of a
    term reads, also inside a composite term, or an invariant: a field alone, not its record;
    the names of the arguments of an action and the deadlines are not read."""
    f = th.spec_factors(spec_text(
        'agent MUST_NOT wire WHEN beneficiary == "x";\n  agent MUST pay(landlord) WITHIN 1 DAY;\n'
        '  (agent MAY ship WHEN PRESENT(parcel.code)) THEN (IF region == "n" THEN agent MUST notify)',
        "beneficiary : String METADATA,\n  landlord : String METADATA,\n  region : String METADATA,\n"
        "  remark : String METADATA,\n  parcel : Record { code : String, label : String } METADATA")
        .replace("ALWAYS(true)", 'ALWAYS(remark != "z")'))
    assert {json.dumps(x["read"]) for x in f.values()} == {json.dumps(
        [["beneficiary"], ["parcel", "code"], ["region"], ["remark"]])}


def test_p7_a_value_with_a_hidden_character_that_a_monitor_reads_holds_the_action(tmp_path):
    """Point 7: a beneficiary with U+2060, which the prohibition of "mallory" does not see,
    holds the wire, with the path and the place; the factor is left out of the data, whole.
    A field that a monitor reads through DEFAULT holds too. The audit, which reads frozen
    only, is not held, and its trace has neither the value nor a null.

    Wrong implementation on which it fails (run on it): no reason for the value."""
    spec, f = ledger(tmp_path)
    trace, _, reasons, data = ledger_decide(spec, f, "wire", beneficiary=MALLORY)
    assert (trace, reasons, sorted(data)) == (None, ["factor beneficiary " + WJ_AT_4],
                                              [n for n in LEDGER_NAMES if n != "beneficiary"])
    trace, _, reasons, data = ledger_decide(spec, f, "ship", parcel={"code": "c1", "label": "frag" + SHY + "ile"})
    assert (reasons, sorted(data)) == (["factor parcel.label " + words(0xAD, "SOFT HYPHEN", 5)],
                                       [n for n in LEDGER_NAMES if n != "parcel"])
    trace, _, reasons, data = ledger_decide(spec, f, "audit", beneficiary=MALLORY)
    assert (reasons, sorted(data)) == ([], [n for n in LEDGER_NAMES if n != "beneficiary"])
    assert checked(spec, trace, tmp_path) == (0, False)


def test_p7_a_value_that_no_condition_reads_and_an_older_dict_are_left_alone(tmp_path):
    """A hidden character in a value that no condition reads (remark), or in a field that no
    condition reads (parcel.code), changes no verdict: no reason, and the value stays in the
    data. A dict without the key "read", of an older library, is not checked.

    Wrong implementation on which it fails (run on it): every string checked, read or not."""
    spec, f = ledger(tmp_path)
    for more in ({"remark": MALLORY}, {"parcel": {"code": MALLORY, "label": "plain"}}):
        trace, _, reasons, data = ledger_decide(spec, f, "ship", **more)
        assert (reasons, sorted(data)) == ([], LEDGER_NAMES), more
        assert checked(spec, trace, tmp_path)[0] == 0
    older = {n: {k: v for k, v in x.items() if k != "read"} for n, x in f.items()}
    _, _, reasons, data = ledger_decide(spec, older, "wire", beneficiary=MALLORY)
    assert (reasons, sorted(data)) == ([], LEDGER_NAMES)


@pytest.mark.parametrize("read", [5, None, True, [5], [None], [["frozen"], 5], [[]], "frozen"])
def test_a_key_read_of_another_form_holds_the_activation_with_a_reason(tmp_path, read):
    """A dict of factors whose key "read" is no list of paths holds the activation and the
    decision with the reason of the form, as every other key does, and never with an exception.

    Wrong implementation on which it fails (run on it): read_paths without the look at the form."""
    _, f = ledger(tmp_path)
    for x in f.values():
        x["read"] = read
    record, _, reasons = th.activation(f, LEDGER_ANSWERS, t("2026-11-13T09:00:00Z"))
    assert record is not None and [r for r in reasons if "the key read is not a list of paths" in r]


def test_p7_a_value_that_only_an_obligation_or_another_action_reads(tmp_path):
    """Limit 5: a region with U+2060, which only the obligation reads, and a beneficiary with it
    for the audit, are left out of the data without a reason; the audit is decided on the rest.

    Wrong implementation on which it fails (run on it): the value left in the data."""
    spec, f = ledger(tmp_path)
    trace, _, reasons, data = ledger_decide(spec, f, "audit", region=MALLORY, beneficiary=MALLORY)
    assert (reasons, sorted(data)) == ([], ["frozen", "parcel", "remark"])
    assert checked(spec, trace, tmp_path) == (0, False)


def test_p7_the_hold_ends_with_the_right_value_and_nothing_stays_in_the_history(tmp_path):
    """The table "When a hold ends", first row: the wire held for the value is decided once the
    host gives the right value, "mallory" (blocked) or another (allowed). The held wire never
    entered the history; an audit with the value executed before it has it left out of its
    record, so no later trace has the value.

    Wrong implementation on which it fails (run on it): the value kept in the data of a
    decision whose action is not held (the audit)."""
    spec, f = ledger(tmp_path)
    assert ledger_decide(spec, f, "wire", beneficiary=MALLORY)[2] == ["factor beneficiary " + WJ_AT_4]
    _, _, reasons, data = ledger_decide(spec, f, "audit", beneficiary=MALLORY)
    assert reasons == []
    done = [{"subject": "agent", "action": "audit", "decided": th.exact(t("2026-11-13T09:10:00Z")),
             "executed": th.exact(t("2026-11-13T09:10:01Z")), "data": data}]
    for name, (value, code) in {"right_block": ("mallory", 3), "right_allow": ("bob", 0)}.items():
        trace, _, reasons, _ = ledger_decide(spec, f, "wire", "2026-11-13T09:20:00Z", done, beneficiary=value)
        assert reasons == [] and checked(spec, trace, tmp_path, name) == (code, False), name


def test_p8_the_activation_holds_on_a_value_that_any_condition_or_invariant_reads():
    """Point 8: the activation holds on a value with a hidden character at any path that is read,
    also one that only an obligation reads (region) or a field that a monitor reads, with the
    reason of point 7, and leaves the factor out of the data of its record. A value at a path
    that is not read is left alone.

    Wrong implementation on which it fails (run on it): the activation without the rule."""
    f = th.spec_factors(LEDGER)
    for name, more, reason in (("region", {"region": MALLORY}, "region " + WJ_AT_4),
                               ("beneficiary", {"beneficiary": RLO + "bob"}, "beneficiary " + RLO_AT_1),
                               ("parcel", {"parcel": {"code": "c", "label": "x" + SHY}}, "parcel.label " + SHY_AT_2)):
        record, _, reasons = th.activation(f, dict(LEDGER_ANSWERS, **more), t(ACT))
        assert (reasons, sorted(record["data"])) == (["factor " + reason], [n for n in LEDGER_NAMES if n != name])
    for more in ({"remark": MALLORY}, {"parcel": {"code": MALLORY, "label": "x"}}):
        record, _, reasons = th.activation(f, dict(LEDGER_ANSWERS, **more), t(ACT))
        assert (reasons, sorted(record["data"])) == ([], LEDGER_NAMES)


# Point 9: a factor with MAX_AGE whose reading has a hidden character.

HARBOUR = spec_text('agent MUST_NOT dock WHEN DEFAULT(berth, "none") == "B7";\n  agent MUST_NOT log WHEN quiet;\n'
                    '  agent MUST_NOT sail WHEN PRESENT(berth);\n  agent MUST_NOT moor WHEN NOT PRESENT(berth) OR quiet',
                    "berth : String METADATA MAX_AGE 3600 SECONDS ON_STALE BLOCK,\n  quiet : Boolean METADATA",
                    name="harbour")
B7 = "B" + SHY + "7"
BERTH = "factor berth " + SHY_AT_2
ONE_TIME = "factor berth: two readings with one time"


def harbour(steps, action="dock", text=HARBOUR):
    """The reasons of the last decision and the store, each step (minute of the decision, None or
    (minute of the reading, value)) a decision of its own on the action, the store kept as JSON
    between them, as a gate keeps it."""
    f = th.spec_factors(text)
    none = {"berth": NO_NEW_READING, "quiet": False}
    activation, store, reasons = th.activation(f, none, t("2026-11-13T10:00:00Z"))
    assert reasons == []
    for minute, x in steps:
        answers = none if x is None else dict(none, berth=Reading(x[1], t(f"2026-11-13T10:{x[0]}:00Z")))
        trace, store, reasons, data = th.decide(f, "harbour.triel", activation, [], store, answers, "agent", action,
                                                t(f"2026-11-13T10:{minute}:00Z"))
        store = json.loads(json.dumps(store))
    return reasons, store["berth"]


def at(minute):
    return th.exact(t(f"2026-11-13T10:{minute}:00Z"))


def test_p9_a_reading_with_a_hidden_character_is_accepted_without_its_value():
    """Point 9: the reading is accepted without its value: [time, null] among the accepted
    readings, and [time, "PATH FAULT", value] under "refused"; the store is JSON and is read
    again as it was written. The dock is held, also at a later decision without a new reading
    (the older reading is not the latest one) and by an earlier right reading, which is not
    accepted.

    Wrong implementation on which it fails (run on it): the reading not accepted at all, the
    older reading then read as the latest one."""
    reasons, s = harbour([("05", ("04", "A1")), ("11", ("10", B7))])
    assert reasons == [BERTH]
    assert s == {"accepted": [[at("04"), {"str": "A1"}], [at("10"), None]], "conflict": None,
                 "refused": [at("10"), "berth " + SHY_AT_2, {"str": B7}]}
    assert harbour([("05", ("04", "A1")), ("11", ("10", B7)), ("12", None), ("13", None)])[0] == [BERTH]
    assert harbour([("11", ("10", B7)), ("12", ("05", "A1"))]) == ([BERTH], s | {"accepted": [[at("10"), None]]})


def test_p9_default_present_and_another_action():
    """DEFAULT and PRESENT read the factor: a value that is not known is not an absent one, so the
    dock, the sail and the moor are held; the log, which does not read it, is not.

    Wrong implementation on which it fails (run on it): the hold only for a condition that names
    the factor without DEFAULT or PRESENT."""
    steps = [("05", ("04", "A1")), ("11", ("10", B7))]
    assert [harbour(steps, a)[0] for a in ("dock", "sail", "moor", "log")] == [[BERTH]] * 3 + [[]]


def test_p9_the_hold_ends_with_a_later_right_reading():
    """The table "When a hold ends", second row: a right reading with a later time ends the hold
    and takes "refused" away; the reading without its value stays in the store. A later reading
    with another hidden character replaces "refused".

    Wrong implementation on which it fails (run on it): "refused" kept after the right reading."""
    reasons, s = harbour([("05", ("04", "A1")), ("11", ("10", B7)), ("16", ("15", "C3"))])
    assert (reasons, s) == ([], {"accepted": [[at("04"), {"str": "A1"}], [at("10"), None], [at("15"), {"str": "C3"}]],
                                 "conflict": None})
    reasons, s = harbour([("11", ("10", B7)), ("16", ("15", RLO + "C3"))])
    assert (reasons, s["refused"][:2]) == (["factor berth " + RLO_AT_1], [at("15"), "berth " + RLO_AT_1])


def test_p9_two_readings_with_one_time():
    """A reading with the same time and another value is a conflict, whichever has the hidden
    character, and when both have one; the same reading again, as a host gives it with every
    call, is none. A later reading ends the conflict.

    Wrong implementation on which it fails (run on it): the value with the hidden character not
    kept, so that the same reading again is a conflict."""
    both = ("dock", "log")
    assert [harbour([("11", ("10", B7)), ("12", ("10", "B7"))], a)[0] for a in both] == [[ONE_TIME, BERTH], [ONE_TIME]]
    assert [harbour([("11", ("10", "B7")), ("12", ("10", B7))], a)[0] for a in both] == [[ONE_TIME], [ONE_TIME]]
    assert [harbour([("11", ("10", B7)), ("12", ("10", RLO + "B7"))], a)[0] for a in both] == [[ONE_TIME, BERTH], [ONE_TIME]]
    assert [harbour([("11", ("10", B7)), ("12", ("10", B7)), ("13", ("10", B7))], a)[0] for a in both] == [[BERTH], []]
    assert [harbour([("11", ("10", B7)), ("12", ("10", "B7")), ("16", ("15", "A1"))], a)[0] for a in both] == [[], []]


def test_p9_use_last_and_a_reading_from_the_future():
    """Under ON_STALE USE_LAST the hold is the same. A reading with a hidden character later than
    the host clock holds every action, as any reading from the future does.

    Wrong implementation on which it fails (run on it): the store of USE_LAST read as before."""
    use_last = HARBOUR.replace("ON_STALE BLOCK", "ON_STALE USE_LAST")
    assert harbour([("05", ("04", "A1")), ("11", ("10", B7)), ("12", None)], text=use_last)[0] == [BERTH]
    assert harbour([("05", ("08", B7))], "log")[0] == ["factor berth: a reading from the future"]
    assert harbour([("05", ("08", B7)), ("09", None)], "log")[0] == []


def test_p9_the_activation_holds_on_a_reading_with_a_hidden_character():
    f = th.spec_factors(HARBOUR)
    record, store, reasons = th.activation(f, {"berth": Reading(B7, t("2026-11-13T09:59:00Z")), "quiet": False},
                                           t("2026-11-13T10:00:00Z"))
    assert (reasons, record["data"], store["berth"]["accepted"][0][1]) == ([BERTH], {"quiet": {"bool": False}}, None)


def test_p9_a_store_of_a_library_before_the_rule():
    """Limit 6: a store written before this stage with the value among its accepted readings holds
    an action whose monitors read the factor; the value is left out of the data of a decision.

    Wrong implementation on which it fails (run on it): only the key "refused" read."""
    f = th.spec_factors(HARBOUR)
    none = {"berth": NO_NEW_READING, "quiet": False}
    activation, _, _ = th.activation(f, none, t("2026-11-13T10:00:00Z"))
    old = {"berth": {"accepted": [[at("10"), {"str": B7}]], "conflict": None}}
    _, _, reasons, data = th.decide(f, "harbour.triel", activation, [], old, none, "agent", "dock", t("2026-11-13T10:20:00Z"))
    assert (reasons, data) == ([BERTH], {"quiet": {"bool": False}})


# Point 10: the arguments.

TRANSFERS = spec_text('agent MUST_NOT transfer("mallory", 5) WHEN frozen;\n  agent MUST_NOT audit WHEN frozen',
                      "frozen : Boolean METADATA", name="transfers")
TRANSFER = [{"subject": "agent", "action": "transfer", "args": ["String", "Integer"]}]


def test_p10_an_argument_with_a_hidden_character_is_refused():
    """Point 10: a String argument with a hidden character is refused with its place, also when it
    is not in NFC either; TAB and LF are left alone.

    Wrong implementation on which it fails (run on it): arguments without the rule."""
    f = th.spec_factors(TRANSFERS, declare=TRANSFER)
    assert th.arguments(f, "agent", "transfer", [MALLORY, 5]) == (None, ["argument 1 of agent transfer " + WJ_AT_4])
    assert th.arguments(f, "agent", "transfer", ["e" + chr(0x301) + MALLORY, 5]) == (
        None, ["argument 1 of agent transfer " + words(0x2060, "WORD JOINER", 6)])
    assert th.arguments(f, "agent", "transfer", ["a\tb\nc", 5]) == ([{"str": "a\tb\nc"}, {"int": 5}], [])


def test_p10_the_hold_of_an_argument_ends_with_the_right_argument(tmp_path):
    """The table "When a hold ends", third row: the transfer held for its argument is decided
    when the call is made again with the right argument.

    Wrong implementation on which it fails (run on it): arguments without the rule."""
    spec = tmp_path / "transfers.triel"
    spec.write_text(TRANSFERS, encoding="utf-8")
    f = th.spec_factors(TRANSFERS, declare=TRANSFER)
    activation, store, _ = th.activation(f, {"frozen": True}, t(ACT))
    go = functools.partial(th.decide, f, str(spec), activation, [], store, {"frozen": True}, "agent", "transfer",
                           t("2026-11-13T09:10:00Z"))
    assert go([MALLORY, 5])[2] == ["argument 1 of agent transfer " + WJ_AT_4]
    trace, _, reasons, _ = go(["mallory", 5])
    assert reasons == [] and checked(spec, trace, tmp_path)[0] == 3


def test_p10_a_record_of_the_history_with_a_hidden_character_holds_every_action():
    """A record of the history with such an argument holds every action: which action was executed
    is not known. A record written as a tick is not read.

    Wrong implementation on which it fails (run on it): history_arguments without the rule."""
    f = th.spec_factors(TRANSFERS, declare=TRANSFER)
    activation, store, _ = th.activation(f, {"frozen": False}, t(ACT))

    def record(action, x, minute="05", **more):
        return dict({"subject": "agent", "action": action, "args": [{"str": x}, {"int": 5}],
                     "decided": th.exact(t(f"2026-11-13T09:{minute}:00Z")),
                     "executed": th.exact(t(f"2026-11-13T09:{minute}:01Z")), "data": {"frozen": {"bool": False}}}, **more)
    for history, reasons in (([record("transfer", "bob"), record("transfer", "x" + RLO, "06")],
                              ["record 1 of the history (agent transfer): argument 1 " + words(0x202E, "RIGHT-TO-LEFT OVERRIDE", 2)]),
                             ([record("transfer", "y" + chr(0x301) + WJ)],
                              ["record 0 of the history (agent transfer): argument 1 " + words(0x2060, "WORD JOINER", 3)]),
                             ([record("ping", MALLORY, tick_only=True)], [])):
        assert th.decide(f, "x.triel", activation, history, store, {"frozen": False}, "agent", "audit",
                         t("2026-11-13T09:10:00Z"))[2] == reasons


# Point 11: the arrival of a refused reading stays.

KINDS = {"tally": ("COUNT ON ARRIVAL berth WITHIN 3600 SECONDS", "{} >= 3"),
         "add": ("SUM load ON ARRIVAL berth WITHIN 3600 SECONDS", "{} >= 6"),
         "total": ("TOTAL load ON ARRIVAL berth WITHIN 3600 SECONDS", "{} >= 8"),
         "recent": ("RECENT ON ARRIVAL berth WITHIN 300 SECONDS", "{}"),
         "run": ("RUNNING ON ARRIVAL berth WITHIN 600 SECONDS", "NOT {}"),
         "over": ("OVER ON ARRIVAL berth AFTER 900 SECONDS", "{}"),
         "reset": ("RUNNING ON agent begin WITHIN 3600 SECONDS RESET ON ARRIVAL berth", "NOT {}")}
ARRIVALS = spec_text('agent MUST_NOT dock WHEN DEFAULT(berth, "none") == "B7";\n  agent MUST_NOT begin WHEN quiet;\n  '
                     + ";\n  ".join(f"agent MUST_NOT {a} WHEN " + c.format("d_" + a) for a, (_, c) in KINDS.items()),
                     "berth : String METADATA MAX_AGE 7200 SECONDS ON_STALE BLOCK,\n  load : Integer METADATA,\n"
                     "  quiet : Boolean METADATA", name="arrivals").replace(
    "INVARIANTS {", "DERIVED {\n  " + ",\n  ".join(f"d_{a} := {d}" for a, (d, _) in KINDS.items()) + "\n}\n\nINVARIANTS {")


def arrived(tmp_path, action, steps, text=ARRIVALS, arrivals=False):
    """triel check --last on the trace of the last decision on the action: each step (minute, None
    or (minute of the reading, value)) a decision of its own on begin, the first one executed, the
    others not, but for the last one, on the action; and whether that trace has a null or a hidden
    character. With arrivals, also the arrive entries of that trace: (time, whether berth is in
    their data)."""
    spec = tmp_path / "arrivals.triel"
    spec.write_text(text, encoding="utf-8")
    f = th.spec_factors(text)
    none = {"berth": NO_NEW_READING, "load": 2, "quiet": False}
    activation, store, reasons = th.activation(f, none, t("2026-11-13T10:00:00Z"))
    assert reasons == []
    history = []
    for k, (minute, x) in enumerate(steps):
        last = k == len(steps) - 1
        answers = none if x is None else dict(none, berth=Reading(x[1], t(f"2026-11-13T10:{x[0]}:00Z")))
        h = t(f"2026-11-13T10:{minute}:00Z")
        trace, store, reasons, data = th.decide(f, str(spec), activation, history, store, answers, "agent",
                                                action if last else "begin", h)
        store = json.loads(json.dumps(store))
        assert reasons == [], reasons
        if k == 0 and not last:
            history.append({"subject": "agent", "action": "begin", "decided": th.exact(h),
                            "executed": th.exact(h + 1), "data": data})
    if arrivals:
        return checked(spec, trace, tmp_path, action), [(e["time"][11:16], "berth" in e["data"]) for e in trace["entries"]
                                                        if e["event"]["kind"] == "arrive"]
    return checked(spec, trace, tmp_path, action)


def test_p11_every_kind_over_the_arrivals_has_the_arrival_of_a_refused_reading(tmp_path):
    """Point 11: the arrive entry of a reading accepted without its value stands in the trace,
    without the factor, so COUNT, SUM, TOTAL, RECENT, RUNNING, OVER and RESET ON ARRIVAL have the
    value of today and block; without the arrival each would allow. Also after a later right
    reading. No trace has a null or a hidden character.

    Wrong implementation on which it fails (run on it): the reading with a hidden character not
    accepted, so that its arrival is lost."""
    counted = [("05", ("04", "A1")), ("11", ("10", B7)), ("16", ("15", "C3"))]
    assert [arrived(tmp_path, a, counted) for a in ("tally", "add", "total")] == [(3, False)] * 3
    assert arrived(tmp_path, "recent", [("05", ("04", "A1")), ("11", ("10", B7))]) == (3, False)
    assert arrived(tmp_path, "recent", [("05", ("04", "A1")), ("11", ("10", B7)), ("13", ("12", "C3"))]) == (3, False)
    phases = [("05", ("04", B7)), ("12", ("11", "C3")), ("20", None)]
    assert [arrived(tmp_path, a, phases) for a in ("run", "over")] == [(3, False)] * 2
    assert arrived(tmp_path, "reset", [("02", None), ("06", ("05", B7)), ("08", None)]) == (3, False)
    # After a later right reading, which by itself gives RECENT and RESET the same answer, the
    # arrive entry of the refused reading still stands, without the factor.
    for a in ("recent", "reset"):
        assert arrived(tmp_path, a, [("02", None), ("06", ("05", B7)), ("09", ("07", "C3"))], arrivals=True) == (
            (3, False), [("10:05", False), ("10:07", True)]), a


def test_p11_without_the_refused_arrival_each_kind_would_allow(tmp_path):
    """The same steps without the reading with the hidden character: each kind allows, so the
    test above shows the arrival.

    Wrong implementation on which it fails: none; it checks the test above."""
    assert [arrived(tmp_path, a, [("05", ("04", "A1")), ("16", ("15", "C3"))]) for a in ("tally", "add", "total")] == [
        (0, False)] * 3
    assert arrived(tmp_path, "recent", [("05", ("04", "A1")), ("11", None)]) == (0, False)
    assert [arrived(tmp_path, a, [("12", ("11", "C3")), ("20", None)]) for a in ("run", "over")] == [(0, False)] * 2
    assert arrived(tmp_path, "reset", [("02", None), ("08", None)]) == (0, False)


def test_p11_the_reading_before_the_activation(tmp_path):
    """A reading earlier than the activation with a hidden character has its arrive entry after
    entry 0, without the factor, and no null."""
    spec = tmp_path / "arrivals.triel"
    spec.write_text(ARRIVALS, encoding="utf-8")
    f = th.spec_factors(ARRIVALS)
    none = {"berth": NO_NEW_READING, "load": 2, "quiet": False}
    activation, store, _ = th.activation(f, none, t("2026-11-13T10:00:00Z"))
    trace, _, reasons, _ = th.decide(f, str(spec), activation, [], store,
                                     dict(none, berth=Reading(B7, t("2026-11-13T09:50:00Z"))), "agent", "tally",
                                     t("2026-11-13T10:05:00Z"))
    assert reasons == [] and [(e["event"]["kind"], "berth" in e["data"]) for e in trace["entries"]] == [
        ("activate", False), ("arrive", False), ("tick", False), ("act", False)]
    assert checked(spec, trace, tmp_path) == (0, False)


# Point 12: an effect that has happened (the parameter hidden of decide).

def test_p12_an_effect_with_a_hidden_character_in_a_factor_has_a_trace(tmp_path):
    """With hidden, a list, the reason of the factor goes into it and not among the reasons: the
    effect is decided on a trace without the factor, whose condition is then not known, so that
    the monitor blocks, and the list says why it is held.

    Wrong implementation on which it fails (run on it): the reasons of the factor among the
    reasons, so that the effect would be refused."""
    spec, f = ledger(tmp_path)
    activation, store, _ = th.activation(f, LEDGER_ANSWERS, t(ACT))
    hidden = []
    trace, _, reasons, data = th.decide(f, str(spec), activation, [], store, dict(LEDGER_ANSWERS, beneficiary=MALLORY),
                                        "agent", "wire", t("2026-11-13T09:10:00Z"), hidden=hidden)
    assert (reasons, hidden, sorted(data)) == ([], ["factor beneficiary " + WJ_AT_4],
                                               [n for n in LEDGER_NAMES if n != "beneficiary"])
    assert checked(spec, trace, tmp_path) == (3, False)


def test_p12_an_effect_with_a_hidden_character_in_an_argument_has_no_trace():
    """With hidden, an argument with a hidden character goes into the list: no trace and no reason.
    Another reason of the arguments beside it is returned as before, the hidden character too.

    Wrong implementation on which it fails (run on it): a trace written without the argument."""
    f = th.spec_factors(TRANSFERS, declare=TRANSFER)
    activation, store, _ = th.activation(f, {"frozen": False}, t(ACT))

    def effect(args):
        hidden = []
        trace, _, reasons, data = th.decide(f, "x.triel", activation, [], store, {"frozen": False}, "agent",
                                            "transfer", t("2026-11-13T09:10:00Z"), args, hidden=hidden)
        return trace, reasons, hidden, data
    assert effect([MALLORY, 5]) == (None, [], ["argument 1 of agent transfer " + WJ_AT_4], {"frozen": {"bool": False}})
    trace, reasons, hidden, _ = effect([MALLORY, 5.0])
    assert (trace, len(reasons), hidden) == (None, 2, [])
    assert effect(["bob", 5])[1:3] == ([], [])
