#!/usr/bin/env python3
"""
triel_host: the trace that a host, the system that runs an agent, builds
from its own records for the command triel check --last before an action of
the agent.

The trace is the JSON trace of evaluator/README.md ("The trace in JSON"):

  entry 0     the activation: the time and the data the host recorded when it
              gave the mandate;
  then        the actions the host recognised as executed, each with its tick
              entry, and an arrive entry for every accepted reading, not
              earlier than the activation, of a factor under MAX_AGE ...
              ON_STALE BLOCK, all in time order;
  last        a tick entry and the action, both at the time T of the decision
              and with the same data.

The functions are pure: the host clock, the records and the data are their
arguments, and nothing here reads a clock, a file or the environment, apart
from the grammar that the translator reads. A time is the exact number of
seconds since 1970-01-01T00:00:00Z (a Decimal); the trace counts whole
seconds, so the time T of the decision is the host clock rounded up, and the
time of an arrive entry is the time of its source rounded down: at the
decision the trace never shows a reading fresher than it is. Where the tick
entry of the decision would say something other than the readings, the action
is held: the reasons are returned (answers that are not a dict raise
HostError), and the host holds the action whenever there is one. A factor
under ON_STALE BLOCK whose reading is stale by the exact times is absent from
the tick entry and the action of the decision, as it is for the monitor. The
entries of earlier actions carry the data of their own decisions; the lines
of the report about them are not read for the decision.

The lines of the report about obligations are exact to two seconds at a
deadline and to one second at FROM, since the activation is rounded down and
the time of execution up; and an obligation whose action is named with
arguments is never fulfilled in this trace, which writes actions without
arguments.

What the host gives for each declared factor (answers):
  - a factor without MAX_AGE: its value, or None for "no value";
  - a factor with MAX_AGE (ON_STALE BLOCK or ON_STALE USE_LAST): a Reading,
    its value and the unrounded time its source stamped it, or NO_NEW_READING.
A name that is not a declared factor, a field that its record type does not
declare, a declared factor without an answer and a value of another type are
errors, never coerced: triel check does not reject an unknown name in the
data, and under DEFAULT(f, d) or PRESENT(f) AND ... a factor that is missing
or misspelt would allow the action.

The readings of the factors with MAX_AGE are kept in a store (a dict that the
host keeps between decisions): for each factor the accepted readings, their
unrounded times in increasing order, and the time of two readings with one
time and different values, if any.

judge reads the answer of triel check SPEC TRACE --last --json: from the exit
code, the standard output and standard error, the trace and the element of
triel_to_core.py --actions for the subject and the action, it gives the
reasons to hold the action, an empty list only when the action may go on
(evaluator/README.md, "Calling from a host"). It reads nothing but its
arguments.

One action at a time. The history holds executed actions only, so the host
decides one action at a time: every decision comes after the execution of
every action allowed before it. decide holds the action on a history out of
turn (out_of_turn): an action executed after a later action was decided.
decide_next, admit and settle keep the rule for a host that calls them under
one lock and keeps their record of the sequence (seq, {} at the start) with
the history, as it keeps the store: decide_next is decide, held while an
allowed action waits for its outcome and while the host clock is earlier than
the execution of an action of the history; admit takes the answer of triel
check (that of judge) and the ticket of decide_next, holds a ticket decided
before the outcome of an earlier action was settled, and otherwise records the
action as waiting for its outcome, a seq the host saves before the action
goes; settle takes the outcome of that action, with its ticket, once the host
knows it: the time of its execution, which enters the history, or None for an
action not executed, which never does.
"""
import re
import sys
from datetime import datetime, timedelta, timezone
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, InvalidOperation
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from triel_to_core import Translation, ident, parser, subtrees, tokens  # noqa: E402

EPOCH = datetime(1970, 1, 1, tzinfo=timezone.utc)
ISO = re.compile(r"([0-9]{4})-([0-9]{2})-([0-9]{2})T([0-9]{2}):([0-9]{2}):([0-9]{2})(\.[0-9]+)?Z")
DECIMAL = re.compile(r"-?[0-9]+(\.[0-9]+)?")


class HostError(Exception):
    """The host holds the action: the specification, the configuration or the
    host's data cannot give a trace."""


class Reading:
    """A reading of a factor with MAX_AGE: its value and the unrounded time
    its source stamped it (an aware datetime, an ISO-8601 UTC string with or
    without a fraction of a second, an int or a Decimal of seconds)."""

    def __init__(self, value, time):
        self.value, self.time = value, time

    def __repr__(self):
        return f"Reading({self.value!r}, {self.time!r})"


class _NoNewReading:
    def __repr__(self):
        return "NO_NEW_READING"


NO_NEW_READING = _NoNewReading()


# --- Times ------------------------------------------------------------------

def seconds(t) -> Decimal:
    """The exact seconds since the epoch of a time; ValueError otherwise. A
    float or a bool is not a time: a float is not exact."""
    if isinstance(t, bool) or isinstance(t, float):
        raise ValueError(f"not a time: {t!r}")
    if isinstance(t, int):
        return Decimal(t)
    if isinstance(t, Decimal):
        if not t.is_finite():
            raise ValueError(f"not a time: {t!r}")
        return t
    if isinstance(t, datetime):
        if t.tzinfo is None:
            raise ValueError(f"a time without a time zone: {t!r}")
        d = t - EPOCH
        whole = Decimal(d.days * 86400 + d.seconds)
        return whole + Decimal(d.microseconds) / 1000000 if d.microseconds else whole
    if isinstance(t, str):
        m = ISO.fullmatch(t)
        if m:
            try:
                base = datetime(*map(int, m.groups()[:6]), tzinfo=timezone.utc)
            except ValueError:
                raise ValueError(f"not a time: {t!r}") from None
            return seconds(base) + (Decimal("0" + m.group(7)) if m.group(7) else 0)
        try:
            return seconds(Decimal(t))
        except InvalidOperation:
            pass
    raise ValueError(f"not a time: {t!r}")


def ceil_s(x: Decimal) -> int:
    return int(x.to_integral_value(rounding=ROUND_CEILING))


def floor_s(x: Decimal) -> int:
    return int(x.to_integral_value(rounding=ROUND_FLOOR))


def iso(n: int) -> str:
    """A whole number of seconds as the ISO-8601 UTC time of a trace."""
    return (EPOCH + timedelta(seconds=n)).strftime("%Y-%m-%dT%H:%M:%SZ")


def exact(x: Decimal) -> str:
    """An exact time as it is kept in the host's records."""
    return format(x, "f")


# --- The factors of the specification ---------------------------------------

def spec_factors(source: str) -> dict:
    """The declared factors, read with the translator: name -> {"type": the
    type of the core, "stale": "block" (MAX_AGE ... ON_STALE BLOCK), "use_last"
    (MAX_AGE ... ON_STALE USE_LAST) or "none", "max_age": seconds or None}.
    HostError if the translator rejects the specification. source is the text
    of the file decoded as UTF-8, with its line ends as they are and its byte
    order mark not dropped: not the text that read_specification of
    triel_to_core.py gives, which has dropped one mark already, so that a
    second mark would pass. It is read as translate reads a file: one byte
    order mark at the start is dropped, a hidden character, also by an escape
    in a string of a condition, of an action argument or of DATETIME, rejects
    it, and CR LF is read as LF."""
    if source.startswith("\ufeff"):
        source = source[1:]
    tr = Translation()
    if not tr.reject_hidden(source):
        tree = parser().parse(source.replace("\r\n", "\n"))
        tr.specification(subtrees(tree)[0])
    if tr.rejected:
        raise HostError("the translator rejects the specification: REJECTED: "
                        + "; ".join(sorted(tr.rejected)))
    kinds = {}
    blocks = {b.data: b for b in subtrees(subtrees(tree)[0])}
    for f in subtrees(blocks["factors_block"]):
        stale = [s for s in subtrees(f) if s.data == "stale_action"]
        kinds[ident(subtrees(f)[0])] = tokens(stale[0])[0] if stale else None
    out = {}
    for _, name, ty, age in tr.core[1][1:]:
        if age[0] == "block":
            out[str(name)] = {"type": ty, "stale": "block", "max_age": age[1]}
        elif kinds.get(name) == "USE_LAST":
            out[str(name)] = {"type": ty, "stale": "use_last", "max_age": None}
        else:
            out[str(name)] = {"type": ty, "stale": "none", "max_age": None}
    return out


def with_max_age(f: dict) -> bool:
    return f["stale"] in ("block", "use_last")


# --- Values -----------------------------------------------------------------

def typed(ty, v, where: str):
    """The JSON value of a trace (evaluator/README.md) for a value v of the host
    and the declared type ty; HostError for a value of another type. None is
    "no value": allowed for a factor and for an Optional field, and then the
    name is left out of the data."""
    if ty[0] == "optional":
        return None if v is None else typed(ty[1], v, where)
    if v is None:
        raise HostError(f"{where}: no value for a field that is not Optional")
    if ty[0] == "record":
        if not isinstance(v, dict) or not all(isinstance(k, str) for k in v):
            raise HostError(f"{where}: expected a record, got {v!r}")
        fields = dict((str(n), t) for n, t in ty[1:])
        for k in v:
            if k not in fields:
                raise HostError(f"{where}: {k} is not a field of the record type")
        out = {}
        for n, t in fields.items():
            if n not in v and t[0] != "optional":
                raise HostError(f"{where}.{n}: no value for a field that is not Optional")
            x = typed(t, v.get(n), f"{where}.{n}")
            if x is not None:
                out[n] = x
        return {"record": out}
    kind = ty[1]
    if kind == "bool" and isinstance(v, bool):
        return {"bool": v}
    if kind == "int" and isinstance(v, int) and not isinstance(v, bool):
        return {"int": v}
    if kind == "decimal" and not isinstance(v, (bool, float)):
        d = None
        if isinstance(v, int):
            d = Decimal(v)
        elif isinstance(v, Decimal) and v.is_finite():
            d = v
        elif isinstance(v, str) and DECIMAL.fullmatch(v):
            d = Decimal(v)
        if d is not None:
            text = format(d, "f")
            return {"dec": text if "." in text else text + ".0"}
    if kind == "string" and isinstance(v, str):
        if any(0xD800 <= ord(c) <= 0xDFFF for c in v):
            raise HostError(f"{where}: a string with a surrogate")
        return {"str": v}
    if kind == "datetime" and (isinstance(v, datetime) or (isinstance(v, str) and ISO.fullmatch(v))):
        try:
            s = seconds(v)
            if s == int(s):
                return {"time": iso(int(s))}
        except (ValueError, OverflowError):
            pass
    raise HostError(f"{where}: {v!r} is not a value of the declared type {_type_text(ty)}")


def _type_text(ty) -> str:
    if ty[0] == "prim":
        return {"bool": "Boolean", "int": "Integer", "decimal": "Decimal", "string": "String",
                "datetime": "DateTime"}[ty[1]]
    if ty[0] == "optional":
        return f"Optional<{_type_text(ty[1])}>"
    return "Record { " + ", ".join(f"{n} : {_type_text(t)}" for n, t in ty[1:]) + " }"


def check_names(factors: dict, answers: dict, reasons: list):
    """Every declared factor has an answer, and every answer is of a declared factor."""
    if not isinstance(answers, dict):
        raise HostError(f"the answers of the host are not a dict: {answers!r}")
    for name in answers:
        if name not in factors:
            reasons.append(f"{name}: not a factor of the specification")
    for name in factors:
        if name not in answers:
            reasons.append(f"factor {name}: no answer from the host")


# --- Readings of the factors with MAX_AGE ------------------------------------

def accept(factors: dict, store: dict, answers: dict, h: Decimal):
    """The store after the answers of the host at the host clock h, and the
    reasons to hold the action:
      - a value without the time of its source: "factor F: a value without a
        source time";
      - a reading not later than the last accepted one is not accepted and
        changes nothing; with the same time and another value the action is
        held until a later reading: "factor F: two readings with one time";
      - a reading later than h is kept, and the action is held while any kept
        reading is later than h: "factor F: a reading from the future"."""
    store = {f: {"accepted": [list(r) for r in s["accepted"]], "conflict": s["conflict"]}
             for f, s in store.items()}
    reasons = []
    for name, f in factors.items():
        if not with_max_age(f) or name not in answers:
            continue
        a = answers[name]
        s = store.setdefault(name, {"accepted": [], "conflict": None})
        if a is NO_NEW_READING:
            pass
        elif not isinstance(a, Reading) or a.time is None:
            reasons.append(f"factor {name}: a value without a source time")
        elif a.value is None:
            reasons.append(f"factor {name}: a reading without a value")
        else:
            try:
                t = seconds(a.time)
                v = typed(f["type"], a.value, f"factor {name}")
            except ValueError as e:
                reasons.append(f"factor {name}: {e}")
                continue
            except HostError as e:
                reasons.append(str(e))
                continue
            last = Decimal(s["accepted"][-1][0]) if s["accepted"] else None
            if last is None or t > last:
                s["accepted"].append([exact(t), v])
                if s["conflict"] is not None and t > Decimal(s["conflict"]):
                    s["conflict"] = None
            elif t == last and v != s["accepted"][-1][1]:
                s["conflict"] = exact(t)
        if s["conflict"] is not None:
            reasons.append(f"factor {name}: two readings with one time")
        if s["accepted"] and Decimal(s["accepted"][-1][0]) > h:
            reasons.append(f"factor {name}: a reading from the future")
    return store, reasons


def latest(store: dict, name: str, h: Decimal):
    """The accepted reading of the factor with the greatest unrounded time not
    later than h, as (time, value), or None."""
    best = None
    for t, v in store.get(name, {"accepted": []})["accepted"]:
        if Decimal(t) <= h:
            best = (Decimal(t), v)
    return best


def state_data(factors: dict, store: dict, answers: dict, h: Decimal, reasons: list) -> dict:
    """The data of a tick entry at the host clock h: the value the host gives
    for a factor without MAX_AGE; for a factor with MAX_AGE the value of its
    reading with the greatest time not later than h, however old (under USE_LAST
    also one older than the activation); absent while there is none."""
    data = {}
    for name, f in factors.items():
        if with_max_age(f):
            r = latest(store, name, h)
            if r is not None:
                data[name] = r[1]
        elif name in answers:
            a = answers[name]
            if isinstance(a, Reading) or a is NO_NEW_READING:
                reasons.append(f"factor {name}: has no MAX_AGE, so the host gives a value or None")
                continue
            if a is None:  # "no value": the factor is absent, whatever its type
                continue
            try:
                v = typed(f["type"], a, f"factor {name}")
            except HostError as e:
                reasons.append(str(e))
                continue
            if v is not None:
                data[name] = v
    return data


# --- The activation -------------------------------------------------------------

def activation(factors: dict, answers: dict, h: Decimal, store: dict = None,
               until: Decimal = None):
    """The record of the activation at the host clock h: (record, store, reasons).
    The record is {"time": exact h, "data": the data of entry 0}; the trace
    gives entry 0 the time h rounded down, so that no later entry is earlier.
    h is the clock the host gave its sources; until (h if None), the clock it
    read once they answered, bounds the readings: a reading later than until is
    from the future, and a reading later than h and not later than until is
    accepted, is not in the data of entry 0, and, for a factor under ON_STALE BLOCK, has its
    arrive entry after it."""
    reasons = []
    check_names(factors, answers, reasons)
    store, more = accept(factors, store or {}, answers, h if until is None else until)
    reasons += more
    data = state_data(factors, store, answers, h, reasons)
    return {"time": exact(h), "data": data}, store, reasons


# --- The trace ----------------------------------------------------------------

def decision_time(decided: Decimal) -> int:
    """T: the host clock of the decision rounded up."""
    return ceil_s(decided)


def execution_time(decided: Decimal, executed: Decimal) -> int:
    """E: the time of execution rounded up, and not earlier than T."""
    return max(decision_time(decided), ceil_s(executed))


def _entry(t: int, event: dict, data: dict) -> dict:
    return {"time": iso(t), "event": event, "data": data}


def _act(subject: str, action: str) -> dict:
    return {"kind": "act", "subject": subject, "action": action, "polarity": "must_not"}


def decide(factors: dict, spec_path: str, activation_record: dict, history: list,
           store: dict, answers: dict, subject: str, action: str, h: Decimal):
    """The trace for the decision on the action of subject at the host clock h.

    history: the executed actions, each {"subject", "action", "decided": exact
    host clock of its decision, "executed": exact time of its execution,
    "data": the data of its tick entry}.

    Returns (trace or None, store, reasons, data): the trace is None whenever
    there is a reason to hold the action; the store is to be kept in either
    case; data is the data of the tick entry of the decision, without a factor
    under ON_STALE BLOCK whose reading is stale by the exact times. A history
    out of turn (out_of_turn) holds the action: the host did not decide one
    action at a time."""
    reasons = []
    check_names(factors, answers, reasons)
    store, more = accept(factors, store, answers, h)
    reasons += more
    data = state_data(factors, store, answers, h, reasons)
    t_now = decision_time(h)
    act_at = Decimal(activation_record["time"])

    # Freshness by the exact times: a reading under ON_STALE BLOCK not older
    # than MAX_AGE must be fresh in the trace at T as well.
    for name, f in factors.items():
        if f["stale"] != "block":
            continue
        r = latest(store, name, h)
        if r is None:
            continue
        fresh_exact = h - r[0] <= f["max_age"]
        fresh_trace = r[0] >= act_at and t_now - floor_s(r[0]) <= f["max_age"]
        if fresh_exact and not fresh_trace:
            reasons.append(f"factor {name}: a fresh reading that the trace cannot express")
        elif not fresh_exact:
            data.pop(name, None)  # stale at the decision: absent, as it is for the monitor
    # A history out of turn: the host did not decide one action at a time.
    reasons += out_of_turn(history)
    if reasons:
        return None, store, reasons, data

    # The recorded entries in time order: (whole seconds, exact time, order, entry).
    rows = []
    for k, x in enumerate(history):
        decided, executed = Decimal(x["decided"]), Decimal(x["executed"])
        rows.append((decision_time(decided), decided, 2 * k,
                     _entry(decision_time(decided), {"kind": "tick"}, x["data"])))
        rows.append((execution_time(decided, executed), max(decided, executed), 2 * k + 1,
                     _entry(execution_time(decided, executed), _act(x["subject"], x["action"]),
                            x["data"])))
    arrivals = []
    for name, f in factors.items():
        if f["stale"] != "block":
            continue
        for t, v in store.get(name, {"accepted": []})["accepted"]:
            t = Decimal(t)
            if act_at <= t <= h:
                arrivals.append((floor_s(t), t, name, v))
    rows.sort(key=lambda r: r[:3])
    entries = [_entry(floor_s(act_at), {"kind": "activate"}, activation_record["data"])]
    keys = [(floor_s(act_at), act_at)]
    for row in rows:
        entries.append(row[3])
        keys.append(row[:2])
    for ts, t, name, v in sorted(arrivals, key=lambda a: a[:2]):
        i = len(entries)
        while i > 1 and keys[i - 1] > (ts, t):
            i -= 1
        d = dict(entries[i - 1]["data"])
        d[name] = v
        entries.insert(i, _entry(ts, {"kind": "arrive", "factor": name}, d))
        keys.insert(i, (ts, t))
    entries.append(_entry(t_now, {"kind": "tick"}, data))
    entries.append(_entry(t_now, _act(subject, action), data))
    return {"scenario": "host", "spec": spec_path, "entries": entries}, store, [], data


# --- One action at a time ---------------------------------------------------

def out_of_turn(history: list) -> list:
    """The reason to hold the action when the history shows that the host did
    not decide one action at a time: in the order of the decisions (by the
    exact time of the decision, then by the time of execution, then by the
    place in the list), an action executed after a later action was decided.
    The time of execution is max(decided, executed), as in the trace. One
    reason, for the first such pair, or none; whether there is one does not
    depend on the order of the list."""
    rows = sorted((Decimal(x["decided"]), max(Decimal(x["decided"]), Decimal(x["executed"])), k)
                  for k, x in enumerate(history))
    done = None  # (the latest time of execution so far, its record)
    for d, e, k in rows:
        if done is not None and done[0] > d:
            i = done[1]
            return [f"the history is out of turn: record {i} ({history[i]['subject']} "
                    f"{history[i]['action']}) was executed after record {k} "
                    f"({history[k]['subject']} {history[k]['action']}) was decided"]
        if done is None or e > done[0]:
            done = (e, k)
    return []


def waiting(seq: dict) -> list:
    """The reason to hold every action while an allowed action waits for its
    outcome in seq, the record of the sequence that the host keeps between
    decisions ({} at the start), as it keeps the store."""
    p = seq.get("pending")
    if p is None:
        return []
    return [f"waits for the outcome of the allowed action {p['subject']} {p['action']}: "
            "the host settles it first"]


def decide_next(seq: dict, factors: dict, spec_path: str, activation_record: dict, history: list,
                store: dict, answers: dict, subject: str, action: str, h: Decimal):
    """decide, held while an allowed action waits for its outcome, and while
    the host clock h is earlier than the execution of an action of the history
    (a source ahead of the host clock, or the clock gone back): an action
    decided then would put the history out of turn. Returns (ticket or None,
    store, reasons): the ticket, {"trace", "subject", "action", "decided",
    "data", "turn"}, goes to admit; the store is to be kept in either case."""
    trace, store, reasons, data = decide(factors, spec_path, activation_record, history, store,
                                         answers, subject, action, h)
    early = [f"the host clock is earlier than the execution of record {k} ({x['subject']} "
             f"{x['action']}): decide again later"
             for k, x in enumerate(history) if max(Decimal(x["decided"]), Decimal(x["executed"])) > h]
    reasons = waiting(seq) + early[:1] + reasons
    if reasons:
        return None, store, reasons
    return ({"trace": trace, "subject": subject, "action": action, "decided": exact(h),
             "data": data, "turn": seq.get("turn", 0)}, store, [])


def admit(seq: dict, ticket: dict, code, out: str, err: str, pair, timeout_seconds):
    """The reasons to hold the action of the ticket after triel check (those of
    judge), and the record of the sequence: when there is no reason, the action
    waits for its outcome, and every later action is held until the host
    settles it; the host saves the seq returned before the action goes. A
    ticket decided before the outcome of an earlier action was settled is held:
    its trace did not have that action. Returns (reasons, seq)."""
    reasons = waiting(seq)
    if ticket["turn"] != seq.get("turn", 0):
        reasons.append("the ticket was decided before the outcome of an earlier action was settled: "
                       "decide again")
    reasons += judge(code, out, err, ticket["trace"], pair, timeout_seconds)
    if reasons:
        return reasons, seq
    return [], {"pending": {"subject": ticket["subject"], "action": ticket["action"],
                            "decided": ticket["decided"], "data": ticket["data"]},
                "turn": seq.get("turn", 0)}


def settle(seq: dict, history: list, ticket: dict, executed):
    """The outcome of the allowed action that waits, the action of ticket:
    executed is the time of its execution, or None when the host knows that it
    was not executed; while the outcome is unknown the host does not call
    settle, and every action stays held. Returns (seq, history), which the host
    keeps together: an executed action enters the history, one not executed
    never does. HostError when no action waits for its outcome, when ticket is
    not the ticket of the action that waits (an outcome given twice, or late),
    or when executed is not a time."""
    p = seq.get("pending")
    if p is None:
        raise HostError("no allowed action waits for its outcome")
    if (ticket["turn"], ticket["subject"], ticket["action"], ticket["decided"]) != \
            (seq.get("turn", 0), p["subject"], p["action"], p["decided"]):
        raise HostError("the outcome is not of the action that waits")
    history = list(history)
    if executed is not None:
        try:
            e = seconds(executed)
        except ValueError as err:
            raise HostError(f"the time of execution: {err}") from None
        history.append({"subject": p["subject"], "action": p["action"], "decided": p["decided"],
                        "executed": exact(e), "data": p["data"]})
    return {"pending": None, "turn": seq.get("turn", 0) + 1}, history


# --- The answer of triel check --last ------------------------------------------

CODE_REASONS = {
    1: "triel check exit 1: the check itself failed",
    2: "triel check exit 2: REJECTED: the translator rejects the specification",
    3: "triel check exit 3: BLOCK",
    4: "triel check exit 4: the evaluator rejects the trace the host built",
    5: "triel check exit 5: NO DECISION: no monitor decides this action",
    6: "triel check exit 6: a code that --last never gives",
}


def _int(x) -> bool:
    """An integer of JSON: an int that is not a bool."""
    return isinstance(x, int) and not isinstance(x, bool)


def rejection(o: dict) -> str:
    """The line of the report by which the evaluator rejects the trace."""
    if o.get("line") == "TIME ORDER REJECTED":
        return f"TIME ORDER REJECTED ENTRY {o.get('entry')}"
    if o.get("line") == "TYPES":
        return f"TYPES ILL-TYPED ENTRY {o.get('entry')} FACTOR {o.get('factor')}"
    return f"{o.get('line')} {o.get('result')}"


def judge(code, out: str, err: str, trace: dict, pair, timeout_seconds) -> list:
    """The reasons to hold the action after triel check SPEC TRACE --last --json.

    code is the exit code of the command, or None when it did not answer within
    timeout_seconds; out and err are its standard output and standard error;
    trace is the trace given to triel check; pair is the element of
    triel_to_core.py --actions for the subject and the action, or None when
    there is no such element.

    The list is empty exactly when the exit code is 0, out is a JSON list
    with exactly one LAST line, that line is for the last entry of the trace,
    its decisions are not empty and every one is ALLOW for a monitor named by
    a JSON integer, those monitors are exactly the monitors of pair, and the
    composite_prohibitions of pair are empty. Only then may the action go on
    (evaluator/README.md, "Calling from a host")."""
    import json
    if code is None:
        return [f"the check did not answer within {timeout_seconds} s"]
    report = None
    try:
        report = json.loads(out) if out.strip() else None
    except (ValueError, RecursionError):
        report = None
    objs = report if isinstance(report, list) else []
    lasts = [o for o in objs if isinstance(o, dict) and o.get("line") == "LAST"]
    last = lasts[-1] if lasts else None
    j = len(trace["entries"]) - 1
    monitors = list(pair["monitors"]) if pair else []
    reasons = []
    if code != 0:
        r = CODE_REASONS.get(code, f"triel check exit {code}")
        if code == 3 and last:
            ds = last.get("decisions")
            r += ": " + ", ".join(f"monitor TERM {d.get('term')} blocks the action"
                                  for d in (ds if isinstance(ds, list) else [])
                                  if isinstance(d, dict) and d.get("decision") == "BLOCK")
        if code == 4:
            bad = [o for o in objs if isinstance(o, dict) and (
                o.get("line") == "TIME ORDER REJECTED" or o.get("result") in ("REJECTED", "ILL-TYPED"))]
            r += f": {rejection(bad[0])}" if bad else ""
        if code == 1:
            r += ": " + (err.strip().splitlines() or ["no message"])[-1]
        if code == 2:
            r += "".join(f": {', '.join(c for c in o['constructs'] if isinstance(c, str))}" for o in objs
                         if isinstance(o, dict) and o.get("line") == "REJECTED"
                         and isinstance(o.get("constructs"), list))
        reasons.append(r)
    elif report is None:
        reasons.append("triel check exit 0, but it printed no report" if not out.strip()
                       else "triel check exit 0, but its report cannot be read")
    elif not isinstance(report, list):
        reasons.append("triel check exit 0, but its report is not a list of lines")
    elif len(lasts) != 1:
        reasons.append("triel check exit 0, but the report has no LAST line" if not lasts
                       else f"triel check exit 0, but the report has {len(lasts)} LAST lines")
    elif not _int(last.get("entry")) or last.get("entry") != j:
        reasons.append(f"triel check exit 0, but the LAST line is for entry {last.get('entry')}, "
                       f"not for the last entry {j}")
    else:
        ds = last.get("decisions")
        if not isinstance(ds, list) or not all(isinstance(d, dict) and _int(d.get("term"))
                                               for d in ds):
            reasons.append("triel check exit 0, but the decisions of the LAST line cannot be read")
            ds = []
        elif not ds:
            reasons.append("triel check exit 0, but no monitor decided on the action")
        elif any(d.get("decision") != "ALLOW" for d in ds):
            reasons.append("triel check exit 0, but a decision of the LAST line is not ALLOW")
        terms = {d.get("term") for d in ds}
        for i in monitors:
            if i not in terms:
                reasons.append(f"monitor TERM {i} did not decide on the action: arguments not "
                               f"matched (its action is {pair['monitor_actions'][str(i)]})")
        extra = sorted(t for t in terms if t not in monitors)
        if extra:
            reasons.append(f"the LAST line names TERM {extra}, which --actions does not give "
                           "for this action")
    if pair and pair["composite_prohibitions"]:
        reasons.append("the action is named in a prohibition inside the composite term "
                       + ", ".join(f"TERM {k}" for k in pair["composite_prohibitions"])
                       + ", which no monitor decides")
    return reasons
