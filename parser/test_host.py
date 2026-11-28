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
    """An action executed late (a late PostToolUse) is placed by its time E."""
    spec = write_spec(tmp_path, "agent MUST_NOT pay WHEN limit < 10", "limit : Integer METADATA")
    host = Host(tmp_path, spec, {"limit": 20})
    host.decide({"limit": 20}, "2026-11-13T09:10:00Z")
    host.executed("2026-11-13T09:10:00Z", "2026-11-13T09:40:00Z")
    host.decide({"limit": 20}, "2026-11-13T09:20:00Z")
    host.executed("2026-11-13T09:20:00Z", "2026-11-13T09:20:01Z")
    code, lines, trace = host.decide({"limit": 20}, "2026-11-13T09:50:00Z")
    times = [x["time"] for x in trace["entries"]]
    assert times == sorted(times) and code == 0
    assert [x["event"]["kind"] for x in trace["entries"]] == [
        "activate", "tick", "tick", "act", "act", "tick", "act"]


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
    for bad in ("ALLOW ", " ALLOW", "ALLOW\n", "\tALLOW", "ALLOW\r", "ALLOW ", "NOT ALLOW",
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
