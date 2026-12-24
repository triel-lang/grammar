#!/usr/bin/env python3
"""
triel_host: the trace that a host, the system that runs an agent, builds
from its own records for the command triel check --last before an action of
the agent.

The trace is the JSON trace of evaluator/README.md ("The trace in JSON"):

  entry 0     the activation: the time and the data the host recorded when it
              gave the mandate;
  then        for a specification with a block DERIVED, the reading before
              the activation: for every factor whose arrivals the library
              writes (next) and whose latest accepted reading not later than
              the activation is earlier than the activation, one arrive entry
              with that reading, at the time of entry 0; several such entries
              in the order of the exact times of their readings, then of the
              names of their factors. An older reading has no entry, and
              without a block DERIVED no reading before the activation has
              one;
  then        the actions the host recognised as executed, and an arrive entry
              for every accepted reading, not earlier than the activation and
              not later than the host clock, of a factor under MAX_AGE ...
              ON_STALE BLOCK, or under ON_STALE USE_LAST when a derived factor
              reads its arrival. An action whose record carries "placed"
              (below) has its tick entry at that time and its act right after
              its tick, at the same time. An action without it has its tick
              entry at the time of its decision, a second tick right before
              its act when the entry before the act would otherwise not be
              that tick (the act in a later second, or an arrive entry
              between them), and its act. The ticks, the acts without
              "placed" and the arrivals come in the order of their exact
              times; at one exact time the entries of the history keep the
              order of the decisions, and the arrivals stand, in the order of
              the names of their factors, after the acts that come before the
              first tick of that time and before that tick; at the exact time
              of the activation they stand after entry 0 and the entries of
              the reading before the activation, and before the other entries
              of that time. So the entry before every act is a tick with its
              time and its data, which is host_ticks of formal/core/CORE.md,
              section 12.4;
  last        a tick entry and the action, both at the time of the decision
              and with the same data.

The functions are pure: the host clock, the records and the data are their
arguments, and nothing here reads a clock, a file or the environment, apart
from the grammar that the translator reads in spec_factors (decide reads what
it needs of the specification from the dict of spec_factors). A time is the
exact number of seconds since 1970-01-01T00:00:00Z (a Decimal). Nothing is
rounded: seconds and every sum and difference of times and of amounts in
decide and place are made in the context EXACT, of 1000 significant digits;
seconds refuses an ISO-8601 time whose seconds need more digits (ValueError),
and decide holds the action when a sum or a difference would need more. The
trace counts whole seconds. An entry is written at its exact time rounded
down, the activation included, with two exceptions: the tick and the act of a
record with "placed" stand at that time, and the reading before the
activation stands at the time of entry 0. And every entry stands at the
greater of that time and the time of the entry before it, so the times of the
recorded entries never decrease; a tick that would then not stand at its
"placed" holds the action. The decision is written at the host clock h
rounded up, T = decision_time(h), or at h rounded down (the hold by value,
below), never earlier than a recorded entry for the inputs of the contract of
decide (below). So the trace of a decision can be one second earlier than
decision_time(h), the time T that hosts/claude-code/gate.py writes in its
journal, and the act of an executed action without "placed" is up to one
second earlier than execution_time, the time E of the journal and of the
facts the gate gives.

The hold by value. decide judges a trace by the exact model of the decision:
the activation, the history (a tick at each decision, an act at each
execution, not earlier than its decision), an arrival for every accepted
reading not later than h of a factor the library writes, also every reading
earlier than the activation, and the decision at h, all at their exact times.
The order of the entries at one exact time is known only in part. The entries
of the history keep their order: the activation first, then for each record
its tick before its act, the records in the order of the decisions. The
arrivals of one factor keep the order of the store. An arrival at the exact
time of the activation or of the decision of a record is in the data of that
entry (the data of a decision are the readings not later than its clock), so
it comes before every tick and the activation of that time. Otherwise the
arrivals of different factors may stand in any order among themselves and
anywhere among the acts that come before the first tick or activation of that
time. The tick of the decision at h comes after every recorded entry, also an
arrival exactly at h. The value of a derived factor by the exact times is the
set of its values over every order of this kind. For every derived factor
whose name occurs in the conditions of the monitors of the decided action
(spec_factors keeps them under the key "monitors"), derived_value computes
its value at the decision by the definitions of formal/core/CORE.md 12.1, in
the exact model and in the trace, with one function. Of the orders the
library lists those that can change the factor, and one order where none can
(_orders, which says for each kind of derived factor why no other order
changes it; parser/test_host.py compares its values with those over every
order on random inputs). The decision is written only when in the trace each
such factor has its value by the exact times, one value (orders that give
more than one value hold it: no trace has them all), and every factor that
those conditions read (named in them, or the factor of a PAST or the summand
of a SUM or TOTAL that they read) under ON_STALE BLOCK and fresh by the exact
times is fresh at the tick of the decision. Otherwise it is held, with the
reason "derived factor NAME: A by the exact times, B in the trace: decide
again later" (A is every value by the exact times, joined by " or ", B the
value in the trace that is tried first) or "factor F: a fresh reading that
the trace cannot express". The decision is tried at h rounded up, then at h
rounded down; at h rounded down first when h rounded up lies in another
period than h of a calendar window (PER ... OFFSET ...) of a derived factor
of the block DERIVED, since the act of its record, which a later trace has at
the time of this tick ("placed"), would stand in the next period; not at h
rounded down when a recorded entry is later than it; and at the second of the
two only when the first gives a derived factor another value than its one
value by the exact times. So the decision is held when neither trace that is
tried gives the values; no other trace is tried. When the library would list
more than 5000 orders for one derived factor, the decision is held with a
reason that begins "too many orders at one exact time"; such a hold does not
end while those entries are in the history and the store and can change the
factor (they are the last reset of a RUNNING ... RESET ON, or lie in the
window of a SUM or TOTAL). Orders that cannot change a factor are not
counted: with readings of two factors together at 13 exact times, 8192 orders
of the model, the values are computed from the two orders at the last reset;
eight readings of each of two factors at one exact time, a store that accept
does not make, are held (parser/test_host.py). A factor or a derived factor
that no monitor of the action reads holds it neither way. A factor under
ON_STALE BLOCK whose reading is stale by the exact times is absent from the
tick entry and the action of the decision, as it is for the monitor. Where
the host's data cannot give a trace, the action is held: the reasons are
returned (answers that are not a dict raise HostError), and the host holds
the action whenever there is one. The entries of earlier actions carry the
data of their own decisions; the lines of the report about them are not read
for the decision.

The reading before the activation. By the exact times a reading earlier than
the activation arrived at its own time. In the trace of a specification with
a block DERIVED the latest such reading of a factor whose arrivals the
library writes is an arrive entry after entry 0, at the time of entry 0
whatever its own time is, unless the factor has a reading stamped at the
activation itself; an older one has no entry. A derived factor that reads the
arrival can so have another value in the trace than by the exact times, and
the decision is then held with the reason "decide again later": the
difference ends by the clock, after the duration, the window or the period of
the factor (for OVER ON ARRIVAL hb AFTER 30 SECONDS, an activation at a whole
second and a reading 0.2 s before it, the decisions later than 29.8 s and not
later than 30 s after the activation are held, and every later one is
written; with the activation 0.6 s after a whole second none of these is
held). Without a block DERIVED the trace has no such entry, as in the library
before the third part of stage 2.6e: a decision whose monitors read a factor
under ON_STALE BLOCK is held while the latest reading of that factor is
earlier than the activation and fresh by the exact times ("a fresh reading
that the trace cannot express"), which hosts/claude-code/test_gate.py checks
for the gate.

A reading at the activation. By the exact times the arrival of a reading
stamped exactly at the activation comes before the activation (the data of
entry 0 are the readings not later than its clock; the hold by value, above),
where the summand of a sum has no value yet (it is a factor without MAX_AGE:
the translator refuses MAX_AGE on a summand). In the trace its arrive entry
stands after entry 0 and has the data of entry 0. So a SUM or TOTAL ... ON
ARRIVAL of the factor of that reading has no value by the exact times while
that arrival is in the window or the period of the decision: with WITHIN 60
SECONDS at the decisions not later than 60 s after the activation, with PER 1
DAY at those before the end of the day of the activation. Such a decision
whose monitors read the sum is held ("no value by the exact times, ... in the
trace: decide again later") unless a trace that is tried gives the sum no
value either. In the trace it has none when the summand has none at an arrive
entry of the factor in the window or the period (at the entry of the reading
at the activation when the data of the activation have no summand; at a later
one when the data of the entry of the history before it have none), and a
TOTAL also when the data of the decision have none. The model is not changed
for it.

The place of a record. The tick of a decision stands at h rounded up or at h
rounded down, whichever the hold by value took. decide_next gives the ticket
of a decision that time under "placed" (the time of the last entry of its
trace, ISO-8601 in whole seconds), admit keeps it for the action that waits,
and settle writes it into the record of the history. In a later trace a
record with "placed" has its tick at that time and its act right after its
tick, at the same time: no second tick is written for it, and an entry whose
exact time lies between its decision and its execution comes after its act.
A later trace then begins with the trace that was written for the record,
entry for entry, unless a reading was accepted later with a time not later
than its decision (below); parser/test_host.py checks this on random sessions
in turn whose readings are stamped after the clock of the call before, and it
is not proved. decide holds a history with a record whose "placed" is not a
time in whole seconds, is neither its decision rounded down nor rounded up,
or is earlier than the entry before its tick in the trace. What stays:
  - A host that keeps no "placed", as hosts/claude-code/gate.py, which calls
    decide with its own records: the tick of a record is then at its decision
    rounded down, also when its decision was written at h rounded up, and a
    later trace can show a BLOCK or a BREACHED at an earlier entry whose
    action was allowed (a total over a window that has there a payment that
    the trace of that decision did not have); the theorems on a limit that
    CORE.md 12.4 names are about a trace on which the monitor blocks no
    action, and then do not apply to that trace. The decision of the last
    entry is held by its own values all the same.
  - What is left with "placed": a reading accepted later with a time not
    later than the decision of a record (the store takes it when it has no
    later reading) stands before the tick of that record in a later trace and
    can show a BLOCK there. For RECENT ON ARRIVAL alarm WITHIN 60 SECONDS: a
    move allowed at 20 with no reading, then at 30 a reading timed 15 is
    accepted; the next trace has the arrival at 15 before the tick of the
    move at 20, and a BLOCK at its act. A reading accepted later with a time
    before the activation changes the entry after entry 0, where the trace
    has one (above), in the same way.
  - The act of a record with "placed" stands at the time of its tick, not of
    its execution, and a window counts an action by the time of its entry.
    While a derived factor that a decision reads has another value with the
    act at its tick than with the act at its execution, the decision is held
    ("decide again later"): for a total over 60 seconds and a payment decided
    at 10 and executed at 40, the decisions not earlier than 71 and not later
    than 100, which are written for a record without "placed".
  - A decision written in the last second of a period of a calendar window
    whose action is executed in the next period has its act in the old
    period of the trace, and the decisions of the new period whose monitors
    read that window are held until the period ends. (The other way is
    avoided: a decision whose h rounded up lies in the next period is tried
    at h rounded down first.)

Out of the contract. The contract of decide: the host clock h is not earlier
than the activation, and no record of the history is decided before the
activation, or decided or executed later than h. decide holds, for every
specification, a host clock earlier than the activation, also within its
second, and a record decided before the activation; and, for a specification
with a block DERIVED, a record decided or executed later than h
(out_of_contract). Without the block decide does not hold a history with such
a record: its trace is written, and where the decision is then in an earlier
second than a recorded entry the evaluator rejects it (TIME ORDER), which
hosts/claude-code/test_gate.py checks for the gate.

A time that a trace cannot print. A trace prints the seconds of the years 1
to 9999: iso writes the year with four digits, and the reader of a trace
reads no other time. decide, decide_next and activation hold, with a reason
that gives the time as the host gave it (unprintable; an int of more digits
than Python prints by the number of its bits), a host clock (h, and until of
activation) that is not a finite number of seconds from
0001-01-01T00:00:00Z to 9999-12-31T23:59:59Z, or that is neither a Decimal
nor an int (a float, which is not exact, a bool, None, a string; an int is
read as the Decimal of that number), and a time of the activation, of the
decision or the execution of a record of the history or of a reading of the
store that is not such a number of seconds. The answers of the host are then
not read and the store is returned as it was given; the other reasons that
are given are those that need no time: of the form of the factors, of an
event that the library never writes (activation), of an action that waits
(decide_next). A reading that the host gives with such a time is not accepted
(accept), and the action is held. settle does not check the time of an
execution: decide and decide_next hold the history that has the record it
writes with such a time. A host clock or one of these recorded times with
more than 1000 decimal places is held in the same way, with the reason of a
time with more digits than the library computes exactly, and a reading given
with such a time is not accepted: the library keeps every digit of a time,
and a time of 10**9 decimal places does not fit in memory.

The lines of the report about obligations are not read for the decision.
Every time of the trace is within a second of its exact time, but for the act
of a record with "placed" and the entry of a reading before the activation,
so these lines are exact to two seconds at best: an execution rounded down
can show before a deadline it missed by less than a second, a decision
written at h rounded up can show a deadline as passed that has not passed
yet, and the act of a record with "placed" shows at the time of its decision,
however long its execution took. An obligation is fulfilled in this trace
only by an action written as the obligation names it: one that names its
action with arguments is never fulfilled by an action that the host does not
declare with arguments, and an obligation or a permission that names a
declared action without arguments, with another number of arguments or with
an argument of another type holds every action, at the activation and at
every decision (declaration, below).

Derived factors (a block DERIVED; the list (derived ...) of the evaluator) are
computed by the evaluator from the trace, so the trace must have every event
they read. This library writes two kinds of event: the actions of the history,
which judge allowed and so a monitor decides, each without arguments unless
the host declares the action with arguments (below), and the arrivals of the
factors under MAX_AGE (ON_STALE BLOCK, or ON_STALE USE_LAST when a derived
factor reads the arrival). A specification with a derived factor over any
other event holds every action, at the activation and at every decision
(unwritten): its value would be that of an event that never happened, a count
or a sum of 0 or a phase not yet begun, which allows what a limit on it should
block. Such events are an action with arguments that the host does not
declare; a declared action named without arguments, with another number of
arguments or with an argument of another type; an action that no monitor
decides as the library writes it, and an action whose name a composite term
prohibits, whatever the arguments the composite term names (judge may allow
some of them, by composite_values, but unwritten does not look at the
arguments there); and the arrival of a factor without MAX_AGE. An act of the
history counts in the exact model of the hold by value exactly when it counts
in the trace: _matches compares it with the event of a derived factor by the
rule of the evaluator (same_action, below), its arguments included. The
conditions that the hold by value reads are those of the monitors of the
subject and the name of the action (monitor_conditions), whatever arguments
those monitors name: a decision on transfer(1) is held by the value of a
derived factor that only the monitor of transfer(2) reads.

Actions with arguments. Arguments enumerate; they do not range. The evaluator
matches an action by its subject, its name and its arguments (CORE.md 10.6,
rule 14): the same number of arguments and, in their order, the same
argument, a name (a subject, a factor, a path) being matched as a name and
never read, a value by its kind and its value, a number by its value (1 and
1.0), a string code point by code point, never normalised. The action without
arguments is another action than the action with some, and a term decides,
counts or is fulfilled by only the arguments it names: a monitor of
transfer(1) decides no transfer of another amount, which gets NO DECISION and
is held, and nothing names every transfer. same_action is this rule, and
parser/test_host.py checks it against the evaluator on 26 acts and 17
prohibitions. A host writes an action with arguments only if it declares it:
spec_factors(source, declare=[{"subject": S, "action": A, "args": [TYPE,
...]}, ...]), TYPE one of Integer, Decimal, String, Boolean, DateTime, Name,
kept with every factor under the key "declared". For a declared action
decide and decide_next take args, values of the host typed by the
declaration (arguments), never coerced: an int, not a bool, for an Integer;
an int, not a bool, a Decimal or a decimal string for a Decimal; a str in
Unicode NFC for a String, held when it is not in NFC and never normalised, and
held on every Python when it has one of the 50 combining marks whose class is
not the same in the Unicode of every version of Python (unstable_mark, from the
table of the translator), since whether it is in NFC would depend on the Python; a
bool for a Boolean; a datetime with a time zone or an ISO-8601 UTC string
with Z, in whole seconds, for a DateTime; the text of a name or a dotted path
for a Name, written as a name; a float is never taken, since it is not exact.
The specification may write an Integer as 1.0 and a Decimal as a whole
number. Arguments for an action that the host does not declare are held. The
ticket of decide_next, the action that waits (admit) and the record of
settle carry "args", the arguments as values of the trace, and every act of
the trace and of the exact model is written with its arguments. Unknown is
not none: a record of the history of a declared action without "args", or
with "args" that are not values of the trace of the declared types, holds
every action for as long as it is in the history, and so does a record with
"args" of an action that the host does not declare (history_arguments). So does a
record with a Name argument that the specification does not declare (declares: not
a subject, a factor or a field of a record of a factor), a misspelt name or one of
an older version of the specification: no event of a derived factor can name it,
so a count would leave the action out without a word. The action that is decided
is not held for such a name: triel check --last answers NO DECISION on its trace.
The declaration and the specification must agree (declaration): a prohibition, an
obligation (both actions of MUST ... WITHIN ... ELSE ... too) or a permission,
at the top level or inside a composite term (through REF), that names a
declared action without arguments, with another number of arguments or with
an argument of another type would never apply to an action of this host, so
it holds every action, at the activation and at every decision, with a
reason that names its term; a string argument that is not in Unicode NFC
counts as another type. The same form with other values (transfer(2) beside
transfer(1)) is another action and holds nothing. Without a declaration
every action is written without arguments, as before, and a record of the
history with "args" holds every action.

The form of the factors. spec_factors writes with every factor the conditions
of the monitors, under the key "monitors", as {"actions": [...], "form":
"triel-host-monitors/1"}, for a specification with a block DERIVED its
derived factors under the key "derived", and, with a declaration of the host,
the declaration under the key "declared" ({"signatures", "reasons",
"actions"}; a dict without it at any factor has no declaration), and the
actions that the specification names under the key "named", a sorted list of
[subject, action] (named_pairs; a dict without it at any factor is not
checked by unnamed_records), and the names of the block SUBJECTS under the key
"subjects", a sorted list (a dict without it at any factor is not checked for a
name that is not declared, declares). The host reads the factors again with
spec_factors whenever the file of the specification changes. decide and
activation hold every action, with a reason that says to read the
specification again with spec_factors, for a dict that does not keep these
keys in this form (form_reasons), whatever they hold and never with an
exception: a key that only some factors have or whose values differ, a value
of another form, an action of "derived" without a monitor with a condition.
There is one exception: for a key "read" such as 5, null or [5], which is no
list of lists, activation raises a TypeError, and gives no record of an
activation then either. And decide holds
an action whose monitors read a name that is neither a factor nor a derived
factor of the dict, as the dict of a specification with a block DERIVED does
once "derived" is taken out of it. "Whatever they hold" is said of the
values that JSON gives (dicts, lists, strings, numbers, true, false, null) and
of a list that contains itself; an object with methods of its own for
comparing or for its length is not such a value. The limit: a dict in this
form whose conditions or table were changed by hand, or that was read from
another specification, is not detected, since nothing in the dict says which
specification it is of.

What the host gives for each declared factor (answers):
  - a factor without MAX_AGE: its value, or None for "no value";
  - a factor with MAX_AGE (ON_STALE BLOCK or ON_STALE USE_LAST): a Reading,
    its value and the unrounded time its source stamped it, or NO_NEW_READING.
A name that is not a declared factor, a field that its record type does not
declare, a declared factor without an answer and a value of another type are
errors, never coerced: triel check only warns of an unknown name in the
data, and under DEFAULT(f, d) or PRESENT(f) AND ... a factor that is missing
or misspelt would still allow the action. A derived name of the block DERIVED has no
answer: its value is computed by the evaluator from the trace, which removes
whatever is sent under it (run_xe_sent_ignored); an answer under it is refused
with a reason that says so, since the host that sends it believes it is read.

The readings of the factors with MAX_AGE are kept in a store (a dict that the
host keeps between decisions): for each factor the accepted readings, their
unrounded times in increasing order, and the time of two readings with one
time and different values, if any. A later reading with a string with a
hidden character at a path that the specification reads (hidden_value) is
accepted without its value: [time, None] among the accepted readings, and
under the key "refused" of the factor [time, "PATH has the hidden character
...", the value], until a right reading with a later time is accepted; that
value is there only to be compared with the next reading, and never stands in
the data of a decision or in a trace (accept). A reading stamped earlier than the last
accepted one is not accepted, without a reason to hold, so a host gives the
readings of one factor in the order of their stamps; decide and activation
hold the action on a store given with the readings of a factor out of the
order of their times, or with two readings of a factor one after the other
that have one time and different values, where the order of the list would
decide (store_order); accept writes neither.

judge reads the answer of triel check SPEC TRACE --last --json: from the exit
code, the standard output and standard error, the trace and the element of
triel_to_core.py --actions (--actions --values for an action with arguments)
for the subject and the name of the action, it gives the reasons to hold the
action, an empty list only when the action may go on (evaluator/README.md,
"Calling from a host"). For an action written with arguments, the monitors
that decide it are those of the element whose action in monitor_values is the
action of the last entry of the trace, its arguments included, by the rule
above; the LAST line must name exactly these, each with ALLOW. A monitor of
the same name whose action has another shape than the action of the trace (no
arguments, another number of them, a value of another kind) holds it
("arguments not matched"); one of the same shape with other values does not.
A composite term of composite_prohibitions holds the action only when an
action of its list in composite_values is the action of the trace or has
another shape; an element without monitor_values holds an action with
arguments, and one without composite_values holds it by every composite term,
as at the base. For an action written without arguments the element of
--actions is enough, and nothing of monitor_values and composite_values is
read. It reads nothing but its arguments.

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
knows it: the time of its execution, which enters the history with the
"placed" of the ticket, or None for an action not executed, which never does.
"""
import json
import math
import re
import sys
import unicodedata
from datetime import datetime, timedelta, timezone
from decimal import (ROUND_CEILING, ROUND_FLOOR, Context, Decimal, DivisionByZero, Inexact,
                     InvalidOperation, Overflow)
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from triel_to_core import (MARK_CLASSES, UNSTABLE_MARKS, Translation, hidden_fault, ident,  # noqa: E402
                           monitored_actions, parser, show_action, subtrees, tokens, trace_action)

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

# The arithmetic of times and of sums: every sum and difference is computed in this
# context, with 1000 significant digits, and one that needs more raises
# decimal.Inexact, so that nothing is rounded: seconds then refuses the time
# (ValueError) and decide holds the action. Comparisons of Decimals are exact in
# every context.
EXACT = Context(prec=1000, traps=[InvalidOperation, DivisionByZero, Overflow, Inexact])
INEXACT = ("a time or a number with more digits than this library computes exactly "
           f"({EXACT.prec} significant digits)")


def seconds(t) -> Decimal:
    """The exact seconds since the epoch of a time; ValueError otherwise, also
    for a time whose seconds need more digits than EXACT has. A float or a bool
    is not a time: a float is not exact."""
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
        if not d.microseconds:
            return whole
        return EXACT.add(whole, EXACT.divide(Decimal(d.microseconds), Decimal(1000000)))
    if isinstance(t, str):
        m = ISO.fullmatch(t)
        if m:
            try:
                base = datetime(*map(int, m.groups()[:6]), tzinfo=timezone.utc)
            except ValueError:
                raise ValueError(f"not a time: {t!r}") from None
            if not m.group(7):
                return seconds(base)
            try:  # the fraction as it is written, however many digits: not in 28 digits
                return EXACT.add(seconds(base), Decimal("0" + m.group(7)))
            except Inexact:
                raise ValueError(f"not a time that this library computes exactly: {t!r}") from None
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
    """A whole number of seconds as the ISO-8601 UTC time of a trace, the year
    with four digits (strftime leaves the zeros of a year before 1000 to the
    platform). OverflowError for a second outside the years 1 to 9999: printable
    says beforehand whether a trace can print a time."""
    t = EPOCH + timedelta(seconds=n)
    return f"{t.year:04d}-{t.month:02d}-{t.day:02d}T{t.hour:02d}:{t.minute:02d}:{t.second:02d}Z"


def exact(x: Decimal) -> str:
    """An exact time as it is kept in the host's records."""
    return format(x, "f")


def iso_time(x: Decimal) -> str:
    """An exact time as ISO-8601 in UTC, with its fraction of a second where it
    has one, for the reasons of a hold."""
    n = floor_s(x)
    f = EXACT.subtract(x, n)
    return iso(n) if f == 0 else iso(n)[:-1] + format(f, "f")[1:].rstrip("0") + "Z"


# The times that a trace can print: the seconds of the years 1 to 9999, which iso
# writes and the reader of a trace reads back.
FIRST_SECOND = (datetime(1, 1, 1, tzinfo=timezone.utc) - EPOCH) // timedelta(seconds=1)
LAST_SECOND = (datetime(9999, 12, 31, 23, 59, 59, tzinfo=timezone.utc) - EPOCH) // timedelta(seconds=1)
NO_TIME = "is not a time that a trace can print (0001-01-01T00:00:00Z to 9999-12-31T23:59:59Z)"
NO_CLOCK = "is not a Decimal or an int of seconds"


def printable(x) -> bool:
    """Whether x is a time that a trace can print: a number of seconds (a
    Decimal or an int; not a bool, and not a float, which is not exact) that is
    finite and neither earlier than 0001-01-01T00:00:00Z nor later than
    9999-12-31T23:59:59Z, so that its second, rounded down or rounded up, is of
    the years 1 to 9999."""
    if isinstance(x, bool) or not isinstance(x, (int, Decimal)):
        return False
    if isinstance(x, Decimal) and not x.is_finite():
        return False
    return FIRST_SECOND <= x <= LAST_SECOND


def _decimal(v):
    """The Decimal of a time as a record keeps it (exact), or None for a value
    that is no number."""
    try:
        return Decimal(v)
    except (ArithmeticError, TypeError, ValueError):
        return None


def _too_fine(x) -> bool:
    """Whether a number of seconds has more decimal places than EXACT has digits.
    The library keeps a time with every digit (exact), and a time of 10**9
    decimal places does not fit in memory: decide, decide_next and activation
    hold such a clock or recorded time, with the reason INEXACT, and accept does
    not take a reading with such a time, with the same reason."""
    return isinstance(x, Decimal) and x.is_finite() and x.as_tuple().exponent < -EXACT.prec


def _shown(x) -> str:
    """x for a reason: a number as str gives it, any other value as repr does;
    an int of more digits than Python prints by the number of its bits."""
    try:
        return repr(x) if isinstance(x, bool) or not isinstance(x, (int, float, Decimal)) else str(x)
    except ValueError:
        return f"(an int of {x.bit_length()} bits)"


def _clock(h):
    """A host clock that is an int of seconds as the Decimal of that number."""
    return Decimal(h) if isinstance(h, int) and not isinstance(h, bool) else h


def unprintable(h, activation_record: dict = None, history: list = (), store: dict = None,
                until=None) -> list:
    """The reasons to hold every action for a time that a trace cannot print
    (printable), each with the time as _shown gives it: the host clock h; until,
    the clock that activation takes besides h; the time of the activation; the
    decision or the execution of a record of the history, for the first such
    record of the list; and, for each factor of the store, the first time of an
    accepted reading, or else of its two readings with one time, that is such a
    time. A clock that is neither a Decimal nor an int (a float, a bool, None, a
    string) has the reason "is not a Decimal or an int of seconds". When one of
    these times has more than 1000 decimal places (_too_fine), the reason
    INEXACT comes last, once. When there is such a reason, decide, decide_next
    and activation compute nothing else with a time and do not read the answers:
    to compare, to round or to print such a time can raise."""
    reasons, fine = [], []

    def clock(what, x, end):
        if isinstance(x, bool) or not isinstance(x, (int, Decimal)):
            reasons.append(f"{what} {_shown(x)}{end} {NO_CLOCK}")
        elif not printable(x):
            reasons.append(f"{what} {_shown(x)}{end} {NO_TIME}")
        else:
            fine.append(_too_fine(x))

    def recorded(v) -> bool:
        d = _decimal(v)
        if d is None or not printable(d):
            return False
        fine.append(_too_fine(d))
        return True
    clock("the host clock", h, "")
    if until is not None:
        clock("the host clock after the answers,", until, ",")
    if activation_record is not None and not recorded(activation_record["time"]):
        reasons.append(f"the activation: its time {_shown(activation_record['time'])} {NO_TIME}")
    for k, x in enumerate(history):
        bad = [f"its {what} {_shown(x[key])}" for key, what in (("decided", "decision"),
                                                                 ("executed", "execution"))
               if not recorded(x[key])]
        if bad:
            reasons.append(f"record {k} ({x['subject']} {x['action']}): {bad[0]} {NO_TIME}")
            break
    for name, s in (store or {}).items():
        times = [r[0] for r in s["accepted"]] + ([] if s["conflict"] is None else [s["conflict"]])
        for t in times:
            if not recorded(t):
                reasons.append(f"factor {name}: the time {_shown(t)} of a reading of the store {NO_TIME}")
                break
    return reasons + ([INEXACT] if any(fine) else [])


# --- The factors of the specification ---------------------------------------

FORM = "triel-host-monitors/1"  # the form of the key "monitors" that spec_factors writes


def spec_factors(source: str, declare=None) -> dict:
    """The declared factors, read with the translator: name -> {"type": the
    type of the core, "stale": "block" (MAX_AGE ... ON_STALE BLOCK), "use_last"
    (MAX_AGE ... ON_STALE USE_LAST) or "none", "max_age": seconds or None,
    "monitors": {"actions": the conditions of the monitors of each action, a
    list of [subject, action, conditions], "form": FORM} (monitor_conditions
    below)}, and, when the specification has a block DERIVED, "derived": its
    derived factors (derived below); "monitors" and "derived" are the same in
    every entry, so that a host that keeps the dict as JSON, as
    hosts/claude-code/gate.py keeps it, keeps them too, and decide reads nothing
    else of the specification but "named" (named_pairs), "read" (read_pairs) and
    "subjects", the names of the block SUBJECTS, sorted (declares), which are also
    the same in every entry. decide holds a dict whose "monitors" or "derived"
    are not in this form (form_reasons).
    HostError if the translator rejects the specification. source is the text
    of the file decoded as UTF-8, with its line ends as they are and its byte
    order mark not dropped: not the text that read_specification of
    triel_to_core.py gives, which has dropped one mark already, so that a
    second mark would pass. It is read as translate reads a file: one byte
    order mark at the start is dropped, a hidden character, also by an escape
    in a string of a condition, of an action argument or of DATETIME, rejects
    it, and CR LF is read as LF.

    declare (None: no action is written with arguments, and the dict is that of
    the library without a declaration) is the declaration of the host: a list of
    {"subject": S, "action": A, "args": [TYPE, ...]}, one for each action that
    the host writes with arguments, with at least one TYPE among Integer,
    Decimal, String, Boolean, DateTime and Name. It is kept with every factor
    under the key "declared" (declared below), as "derived" is. A declaration
    that cannot be read, or that the specification contradicts, never raises
    here: its reasons are kept there, and activation and decide return them for
    every action (declaration)."""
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
    table = next((x[1:] for x in tr.core[1:] if x[0] == "derived"), None)
    pairs = monitored_actions(tr.core)
    if table is not None:
        acts = sorted([p["subject"], p["action"]] for p in pairs
                      if p["monitors"] and not p["composite_prohibitions"]
                      and all(a == p["action"] for a in p["monitor_actions"].values()))
        info = json.loads(json.dumps({"table": table, "actions": acts}))
        for f in out.values():
            f["derived"] = info
    terms = next(x[1:] for x in tr.core[1:] if x[0] == "terms")
    mon = json.loads(json.dumps({"actions": sorted(
        [p["subject"], p["action"], [terms[i - 1][3] for i in p["monitors"]]] for p in pairs
        if p["monitors"]), "form": FORM}))
    for f in out.values():
        f["monitors"] = mon
    if declare is not None:
        info = json.loads(json.dumps(_declaration(tr.core, declare)))
        for f in out.values():
            f["declared"] = info
    info = named_pairs(tr.core)
    for f in out.values():
        f["named"] = json.loads(json.dumps(info))
    info = read_pairs(tr.core)
    for f in out.values():
        f["read"] = json.loads(json.dumps(info))
    info = sorted(str(s) for s in tr.subject_names)
    for f in out.values():
        f["subjects"] = list(info)
    return out


def read_pairs(core) -> list:
    """The paths that the specification reads, a sorted list of paths, each a list of
    names (a factor, then the fields of its record type; a derived name): those of the
    condition of every prohibition and permission, also inside a composite term, of
    the conditions of UNLESS and IF, and of every invariant. The arguments of an action
    are not conditions, and a condition that reads a field of a record reads that field
    only. spec_factors keeps them with every factor under the key "read" (hidden_value)."""
    def conditions(t):
        if t[0] in ("must_not", "may"):
            return [t[3]]
        if t[0] in ("then", "or", "and"):
            return conditions(t[1]) + conditions(t[2])
        if t[0] == "unless":
            return conditions(t[1]) + [t[2]] + conditions(t[3])
        if t[0] == "if":
            return [t[1]] + conditions(t[2]) + conditions(t[3])
        return []
    terms = next(x[1:] for x in core[1:] if x[0] == "terms")
    todo = [c for t in terms for c in conditions(t)]
    todo += [i[2][1] for i in next((x[1:] for x in core[1:] if x[0] == "invariants"), [])]
    paths = set()
    while todo:
        x = todo.pop()
        if isinstance(x, list) and len(x) >= 2 and x[0] == "path":
            paths.add(tuple(str(n) for n in x[1:]))
        elif isinstance(x, list):
            todo.extend(x)
    return [list(x) for x in sorted(paths)]


def named_pairs(core) -> list:
    """The subjects and the names of the actions that the specification names, a sorted
    list of [subject, action]: those of every term (a prohibition, an obligation and the
    obligation of its ELSE, a permission, also inside a composite term), those of every
    event of the block DERIVED, and, for S ON_BREACH ... ESCALATE_TO R, the subject R with
    the action of every top-level obligation of S, which the escalation gives R (formal/
    core/CORE.md, section 8.1). The arguments are not part of a pair."""
    def name(a):
        return str(a if isinstance(a, str) else a[1])
    terms = next(x[1:] for x in core[1:] if x[0] == "terms")
    pairs = set()

    def walk(t):
        if t[0] in ("must", "must_not", "may"):
            pairs.add((str(t[1]), name(t[2])))
        elif t[0] == "must_else":
            pairs.update({(str(t[1]), name(t[2])), (str(t[4]), name(t[5]))})
        elif t[0] in ("then", "or", "and"):
            walk(t[1])
            walk(t[2])
        elif t[0] == "unless":
            walk(t[1])
            walk(t[3])
        elif t[0] == "if":
            walk(t[2])
            walk(t[3])
    for t in terms:
        walk(t)
    for t in terms:
        if t[0] == "on_breach":
            for b in t[2:]:
                if b[0] == "escalate_to":
                    pairs |= {(str(b[1]), name(u[2])) for u in terms if u[0] == "must" and str(u[1]) == str(t[1])}
    for e in next((x[1:] for x in core[1:] if x[0] == "derived"), []):
        pairs |= {(str(ev[1]), name(ev[2])) for ev in events(e) if ev[0] == "act"}
    return [list(x) for x in sorted(pairs)]


def _int(x) -> bool:
    """An integer of JSON: an int that is not a bool."""
    return isinstance(x, int) and not isinstance(x, bool)


def _kept(factors, key: str):
    """How the dict of factors keeps a key that spec_factors writes with every
    factor: ("none", None) when no factor has it, ("all", value) when every
    factor has it with equal values, ("some", None) when only some factors have
    it or the dict has no factor, ("differ", None) when its values differ or
    cannot be compared."""
    if not isinstance(factors, dict) or not factors or \
            not all(isinstance(f, dict) for f in factors.values()):
        return "some", None
    have = [f[key] for f in factors.values() if key in f]
    if not have:
        return "none", None
    if len(have) < len(factors):
        return "some", None
    try:
        if any(v is not have[0] and v != have[0] for v in have[1:]):
            return "differ", None
    except Exception:  # values that cannot be compared (too deep, or a NaN that signals)
        return "differ", None
    return "all", have[0]


def _monitors_ok(m) -> bool:
    """The form of "monitors": {"actions": a list of [str, str, list], "form": FORM}."""
    return (isinstance(m, dict) and set(m) == {"actions", "form"}
            and isinstance(m["form"], str) and m["form"] == FORM and isinstance(m["actions"], list)
            and all(isinstance(x, list) and len(x) == 3 and isinstance(x[0], str)
                    and isinstance(x[1], str) and isinstance(x[2], list) for x in m["actions"]))


def _path_ok(x) -> bool:
    return isinstance(x, list) and len(x) >= 2 and x[0] == "path" and all(isinstance(n, str) for n in x[1:])


PLACES = 4300  # the decimal places of an argument of an action that _event_ok lets show_action print


def _event_ok(ev) -> bool:
    """An event of an element of (derived ...): ["arrive", factor], or ["act",
    subject, action] with the action a name, or an action with arguments as the
    translator writes it: a list whose arguments are lists and that show_action
    prints, whatever it raises otherwise. A decimal argument ["dec", m, k] is
    looked at before show_action, which computes ten to the power k: m and k are
    whole numbers and k is from 0 to PLACES. The translator writes no more decimal
    places while Python limits the digits of an integer that it reads to 4300
    (sys.get_int_max_str_digits): it reads a literal of at most 4300 digits, so it
    writes at most 4299 places, and show_action prints such an argument. With that
    limit show_action does not print a number whose denominator in lowest terms is
    ten to the power 4300, so ["dec", 1, 4300] is not in the form and ["dec", 0,
    4300] is."""
    if not isinstance(ev, list) or not ev:
        return False
    if ev[0] == "arrive":
        return len(ev) == 2 and isinstance(ev[1], str)
    if ev[0] != "act" or len(ev) != 3 or not isinstance(ev[1], str):
        return False
    if isinstance(ev[2], str):
        return True
    try:
        if not isinstance(ev[2], list) or not all(isinstance(x, list) and x for x in ev[2][2:]):
            return False
        if any(x[0] == "dec" and not (len(x) == 3 and _int(x[1]) and _int(x[2]) and 0 <= x[2] <= PLACES)
               for x in ev[2][2:]):
            return False
        return isinstance(show_action(ev[2]), str)
    except Exception:  # a value that the translator does not write
        return False


def _window_ok(w) -> bool:
    return isinstance(w, list) and ((len(w) == 2 and w[0] == "sliding" and _int(w[1])) or
                                    (len(w) == 3 and w[0] == "calendar" and _int(w[1]) and _int(w[2])))


def _element_ok(e) -> bool:
    """An element of (derived ...) as the translator writes it: the kind, the
    path of the derived name, and for a kind that this library computes its
    parts as derived_value reads them. An element of another kind passes: place
    holds a decision whose monitors read it (derived_value)."""
    if not (isinstance(e, list) and len(e) >= 2 and isinstance(e[0], str) and _path_ok(e[1])
            and len(e[1]) == 2):
        return False
    k = e[0]
    if k in ("sum", "tot"):
        return len(e) == 5 and _path_ok(e[2]) and _window_ok(e[3]) and _event_ok(e[4])
    if k == "cnt":
        return len(e) == 4 and _window_ok(e[2]) and _event_ok(e[3])
    if k in ("recent", "running", "over"):
        return len(e) == 4 and _event_ok(e[2]) and _int(e[3])
    if k == "since":
        return len(e) == 5 and _event_ok(e[2]) and _event_ok(e[3]) and _int(e[4])
    if k == "past":
        return len(e) == 4 and _path_ok(e[2]) and _int(e[3])
    return True


def _derived_ok(d) -> bool:
    """The form of "derived": {"table": a list of elements of (derived ...),
    "actions": a list of [str, str]}."""
    return (isinstance(d, dict) and set(d) == {"table", "actions"}
            and isinstance(d["table"], list) and isinstance(d["actions"], list)
            and all(isinstance(x, list) and len(x) == 2 and isinstance(x[0], str)
                    and isinstance(x[1], str) for x in d["actions"])
            and all(_element_ok(e) for e in d["table"]))


def derived(factors: dict):
    """The derived factors of the specification as spec_factors gives them with
    every factor, {"table": the elements of the list (derived ...) that the
    translator writes, in its order, "actions": the actions [subject, action]
    that this library can write, those that judge can allow: a monitor decides
    the action as it is written, without arguments, every monitor of it names
    it without arguments, and no composite term names it}, or None without a
    block DERIVED, and for a dict that does not keep it in this form with every
    factor (form_reasons then holds the action)."""
    state, d = _kept(factors, "derived")
    return d if state == "all" and _derived_ok(d) else None


OLDER = ("the factors were read by an older library, which does not keep the monitors of the "
         "specification: read the specification again with spec_factors")


def form_reasons(factors, subject: str = None, action: str = None) -> list:
    """The reason to hold every action when the dict of factors does not keep
    the monitors and the derived factors in the form that spec_factors writes
    (one reason, or none): the specification is read again with spec_factors.
    The form: every factor has the key "monitors", with equal values,
    {"actions": a list of [subject, action, conditions], "form": FORM}; the key
    "derived" is with every factor or with none, with equal values, {"table",
    "actions"} as derived gives them; the key "declared" (the declaration of the
    host) is with every factor or with none, with equal values, {"signatures",
    "reasons", "actions"} as declared gives them, and a dict without it at any
    factor is a dict without a declaration; every action of derived["actions"]
    has an element of the monitors with a condition; the key "named" (the actions
    that the specification names) is with every factor or with none, with equal
    values, a list of [subject, action]; the key "read" (the paths that the
    specification reads, read_pairs) is with every factor or with none, with equal
    values, a list of paths, each a non-empty list of names; the key "subjects" (the
    names of the block SUBJECTS) is with every factor or with none, with equal
    values, a list of names; and, for the action that is decided,
    every name that the conditions of its monitors read is a declared factor or a
    derived name of the table. A dict in this form whose conditions
    or table were changed by hand, or that was read from another specification,
    is not detected: nothing in the dict says which specification it is of."""
    def again(why):
        return [f"the factors are not in the form that spec_factors writes ({why}): read the "
                "specification again with spec_factors"]
    if not isinstance(factors, dict) or not factors or \
            not all(isinstance(f, dict) for f in factors.values()):
        return again("not a dict of factors")
    state, m = _kept(factors, "monitors")
    if state == "none" or (state == "all" and m is None):
        return [OLDER]
    if state != "all":
        return again("the key monitors is not with every factor" if state == "some" else
                     "the values of the key monitors differ")
    if not _monitors_ok(m):
        return again(f"the key monitors is not {{actions, form}} with the form {FORM} and a list "
                     "of actions [subject, action, conditions]")
    state, d = _kept(factors, "derived")
    if state in ("some", "differ"):
        return again("the key derived is not with every factor" if state == "some" else
                     "the values of the key derived differ")
    if state == "all" and not _derived_ok(d):
        return again("the key derived is not {table, actions} with the derived factors as the "
                     "translator writes them")
    dstate, dec = _kept(factors, "declared")
    if dstate in ("some", "differ"):
        return again("the key declared is not with every factor" if dstate == "some" else
                     "the values of the key declared differ")
    if dstate == "all" and not _declared_ok(dec):
        return again("the key declared is not {signatures, reasons, actions} as spec_factors writes "
                     "the declaration of the host")
    nstate, named = _kept(factors, "named")
    if nstate in ("some", "differ"):
        return again("the key named is not with every factor" if nstate == "some" else
                     "the values of the key named differ")
    if nstate == "all" and not (isinstance(named, list) and all(
            isinstance(x, list) and len(x) == 2 and all(isinstance(n, str) for n in x) for x in named)):
        return again("the key named is not a list of [subject, action]")
    rstate, paths = _kept(factors, "read")
    if rstate in ("some", "differ"):
        return again("the key read is not with every factor" if rstate == "some" else
                     "the values of the key read differ")
    if rstate == "all" and not (isinstance(paths, list) and all(
            isinstance(x, list) and x and all(isinstance(n, str) for n in x) for x in paths)):
        return again("the key read is not a list of paths, each a list of names")
    sstate, subjects = _kept(factors, "subjects")
    if sstate in ("some", "differ"):
        return again("the key subjects is not with every factor" if sstate == "some" else
                     "the values of the key subjects differ")
    if sstate == "all" and not (isinstance(subjects, list) and all(isinstance(n, str) for n in subjects)):
        return again("the key subjects is not a list of names")
    names = set(factors)
    if state == "all":
        names |= {e[1][1] for e in d["table"]}
        for s, a in d["actions"]:
            cs = [c for s2, a2, c in m["actions"] if (s2, a2) == (s, a)]
            if not cs or not all(cs):
                return again(f"the action {s} {a} of the key derived has no monitor with a "
                             "condition in the key monitors")
    if subject is not None:
        for s, a, c in m["actions"]:
            if (s, a) == (subject, action):
                unknown = sorted(names_read(c) - names)
                if unknown:
                    return again(f"the monitors of {subject} {action} read {unknown[0]}, which is "
                                 "neither a declared factor nor a derived factor of the dict")
    return []


def derived_names(factors: dict) -> list:
    """The derived names of the specification, in the order of the block."""
    d = derived(factors)
    return [] if d is None else [str(e[1][1]) for e in d["table"]]


def events(element) -> list:
    """The events that an element of (derived ...) reads: the event of SUM,
    TOTAL, COUNT, RECENT, RUNNING and OVER, the event and the reset of RUNNING
    ... RESET ON; none for PAST."""
    k = element[0]
    if k in ("sum", "tot"):
        return [element[4]]
    if k == "cnt":
        return [element[3]]
    if k in ("recent", "running", "over"):
        return [element[2]]
    if k == "since":
        return [element[2], element[3]]
    return []


def unwritten(factors: dict) -> list:
    """The reasons to hold every action of a specification with an event of a
    derived factor that this library never writes, so that the derived value
    would be that of an event that never happened (a count or a sum of 0, a
    phase not yet begun), whatever the host did:
      - an action with arguments that the host does not declare: the library
        writes it without them;
      - an action of a subject and a name that the host declares, named
        without arguments, with another number of arguments or with an
        argument that is not of the declared type: the library writes the
        declared action only with its declared arguments;
      - an action that judge never allows, so that it never enters the history:
        no monitor decides it as the library writes it (with its arguments, for
        a declared action; "decides" by the rule of same_action);
      - an action whose name a composite term prohibits, whatever the arguments
        the composite term names: judge may allow some of these, by
        composite_values, but this function does not look at the arguments there;
      - the arrival of a factor without MAX_AGE: it has no time of its
        source, and the library writes no arrive entry for it."""
    d = derived(factors)
    if d is None:
        return []
    actions = {(s, a) for s, a in d["actions"]}
    dec = declared(factors)
    reasons = []
    for e in d["table"]:
        name = e[1][1]
        for ev in events(e):
            types = None
            if ev[0] == "act" and dec is not None:
                types = dec["signatures"].get(ev[1], {}).get(ev[2] if isinstance(ev[2], str) else ev[2][1])
            if types is not None:
                why = _misfit(ev[2], types)
                if why:
                    reasons.append(f"derived factor {name}: the event {ev[1]} {show_action(ev[2])} is not of "
                                   f"the action that the host declares, {_signature_text(ev[1], types, ev[2])}: "
                                   f"{why}; the trace never has the event")
                elif not any(s == ev[1] and same_action(a, trace_action(ev[2])) for s, a in dec["actions"]):
                    reasons.append(f"derived factor {name}: no monitor decides the action {ev[1]} "
                                   f"{show_action(ev[2])} as this library writes it, so the library never "
                                   "allows it: the trace never has the event")
            elif ev[0] == "act" and not isinstance(ev[2], str):
                reasons.append(f"derived factor {name}: the event {ev[1]} {show_action(ev[2])} has "
                               "arguments, and this library writes an action without its arguments: "
                               "the trace never has the event")
            elif ev[0] == "act" and (ev[1], ev[2]) not in actions:
                reasons.append(f"derived factor {name}: no monitor decides the action {ev[1]} {ev[2]} "
                               "as this library writes it, so the library never allows it: the trace "
                               "never has the event")
            elif ev[0] == "arrive" and factors.get(ev[1], {}).get("stale") not in ("block", "use_last"):
                reasons.append(f"derived factor {name}: the event ARRIVAL {ev[1]} is the arrival of a "
                               "factor without MAX_AGE, which has no time of its source, and this "
                               "library writes no arrive entry for it: the trace never has the event")
    return reasons


def with_max_age(f: dict) -> bool:
    return f["stale"] in ("block", "use_last")


# --- Actions with arguments ------------------------------------------------------
#
# An action is its name and the list of its arguments, and the evaluator matches an
# act with a prohibition, an obligation, a permission or an event of a derived factor
# when the subject, the name and the lists are equal (does and equal_act; CORE.md
# 10.6, rule 14): the same number of arguments, and at each place a name with the
# same name, never the value of a factor in the place of its name, or a value with a
# value of its kind: two numbers of one value, {"int": 1} and {"dec": "1.0"}, two
# strings with the same code points, never normalised, two Booleans, two times. The
# action without arguments is the name. An act of the exact model and of the trace
# is ("act", subject, action), the action in the JSON form of a trace: its name, or
# {"name": NAME, "args": [ARG, ...]}.

ARG_TYPES = {"Integer": "int", "Decimal": "decimal", "String": "string", "Boolean": "bool",
             "DateTime": "datetime", "Name": None}
IDENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*")
TRACE_DEC = re.compile(r"-?[0-9]+\.[0-9]+")
TRACE_TIME = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z")


def _arg_kind(x):
    """The kind of an argument in the JSON form of a trace: "name", "bool",
    "num", "str" or "time"; None for anything else."""
    if not isinstance(x, dict) or len(x) != 1:
        return None
    (k, v), = x.items()
    if k == "name" and isinstance(v, str):
        return "name"
    if k == "bool" and isinstance(v, bool):
        return "bool"
    if k == "int" and _int(v):
        return "num"
    if k == "dec" and isinstance(v, str) and TRACE_DEC.fullmatch(v):
        return "num"
    if k == "str" and isinstance(v, str):
        return "str"
    if k == "time" and isinstance(v, str) and TRACE_TIME.fullmatch(v):
        try:
            seconds(v)
        except ValueError:
            return None
        return "time"
    return None


def _arg_value(x):
    """What the evaluator compares of an argument that has a kind: the value of
    a number, the seconds of a time, and the name, the string or the Boolean as
    it is."""
    (k, v), = x.items()
    if k in ("int", "dec"):
        return Decimal(v)
    return seconds(v) if k == "time" else v


def _parts(a):
    """(name, arguments) of an action in the JSON form of a trace, or None."""
    if isinstance(a, str):
        return a, []
    if isinstance(a, dict) and set(a) == {"name", "args"} and isinstance(a["name"], str) \
            and isinstance(a["args"], list):
        return a["name"], a["args"]
    return None


def same_action(a, b) -> bool:
    """Whether a and b, two actions in the JSON form of a trace ("NAME" or
    {"name": NAME, "args": [ARG, ...]}), are one action for the evaluator: the
    same name, the same number of arguments, and at each place two names that
    are the same, or two values of one kind that are equal, a number by its
    value, a string code point by code point. Anything that is not such an
    action is the same as nothing."""
    pa, pb = _parts(a), _parts(b)
    if pa is None or pb is None or pa[0] != pb[0] or len(pa[1]) != len(pb[1]):
        return False
    for x, y in zip(pa[1], pb[1]):
        k = _arg_kind(x)
        if k is None or k != _arg_kind(y) or _arg_value(x) != _arg_value(y):
            return False
    return True


def same_shape(a, b) -> bool:
    """Whether two actions in the JSON form of a trace have the same number of
    arguments, and at each place two arguments of one kind: a name, a Boolean,
    a number, a string or a time."""
    pa, pb = _parts(a), _parts(b)
    if pa is None or pb is None or len(pa[1]) != len(pb[1]):
        return False
    return all(_arg_kind(x) is not None and _arg_kind(x) == _arg_kind(y) for x, y in zip(pa[1], pb[1]))


def action_text(a) -> str:
    """An action in the JSON form of a trace as a reason shows it."""
    p = _parts(a)
    if p is None:
        return repr(a)

    def arg(x):
        if _arg_kind(x) is None:
            return repr(x)
        (k, v), = x.items()
        return json.dumps(v, ensure_ascii=False) if k in ("str", "bool") else str(v)
    return p[0] + ("(" + ", ".join(arg(x) for x in p[1]) + ")" if p[1] else "")


def _declared_ok(d) -> bool:
    """The form of "declared": {"signatures": {subject: {action: [TYPE, ...]}},
    "reasons": a list of str, "actions": a list of [subject, action] with the
    action in the JSON form of a trace, with arguments}; whatever d holds, never
    with an exception."""
    try:
        if not (isinstance(d, dict) and set(d) == {"signatures", "reasons", "actions"}):
            return False
        sigs, reasons, acts = d["signatures"], d["reasons"], d["actions"]
        if not (isinstance(sigs, dict) and isinstance(reasons, list) and isinstance(acts, list)):
            return False
        for s, m in sigs.items():
            if not (isinstance(s, str) and isinstance(m, dict)):
                return False
            for a, types in m.items():
                if not (isinstance(a, str) and isinstance(types, list) and types
                        and all(isinstance(t, str) and t in ARG_TYPES for t in types)):
                    return False
        if not all(isinstance(r, str) for r in reasons):
            return False
        for x in acts:
            if not (isinstance(x, list) and len(x) == 2 and isinstance(x[0], str)):
                return False
            p = _parts(x[1])
            if p is None or not p[1] or any(_arg_kind(y) is None for y in p[1]):
                return False
        return True
    except Exception:  # a value that cannot be compared or iterated
        return False


def declared(factors: dict):
    """The declaration of the host as spec_factors keeps it with every factor,
    or None without one (and for factors that do not keep it in its form with
    every factor, which form_reasons holds): {"signatures": {subject: {action:
    [TYPE, ...]}}, "reasons": the reasons to hold every action because of the
    declaration (declaration), "actions": the actions [subject, ACTION] with
    arguments, in the JSON form of a trace, that an event of a derived factor may
    name (unwritten): the action of a top-level prohibition of a declared action,
    of the declared form, whose name no composite term prohibits; judge may allow
    more, by composite_values}."""
    state, d = _kept(factors, "declared")
    return d if state == "all" and _declared_ok(d) else None


def signature(factors: dict, subject: str, action: str):
    """The declared types of the arguments of the action, or None for an action
    that the host writes without arguments."""
    d = declared(factors)
    return None if d is None else d["signatures"].get(subject, {}).get(action)


def declaration(factors: dict) -> list:
    """The reasons to hold every action because of the declaration of the host:
    a declaration that cannot be read; a prohibition, an obligation or a
    permission of the specification, at the top level or inside a composite term
    (through REF), that names a declared action otherwise than the host writes it
    (without arguments, with another number of arguments, or with an argument
    that is not of the declared type), since such a term would never apply to an
    action of the host. Both actions of MUST ... WITHIN ... ELSE ... count."""
    d = declared(factors)
    return [] if d is None else list(d["reasons"])


def _signature_text(subject, types, action) -> str:
    name = action if isinstance(action, str) else action[1]
    return f"{subject} {name}({', '.join(types)})"


def _signatures(declare, reasons: list) -> dict:
    """{subject: {action: [TYPE, ...]}} of the declaration of a host; what
    cannot be read is a reason."""
    out = {}
    if not isinstance(declare, list):
        reasons.append(f"the declaration of the host is not a list: {declare!r}")
        return out
    for k, d in enumerate(declare):
        where = f"the declaration of the host, element {k}"
        if not isinstance(d, dict) or set(d) != {"subject", "action", "args"}:
            reasons.append(f"{where}: not an object with the keys subject, action and args: {d!r}")
            continue
        s, a, types = d["subject"], d["action"], d["args"]
        if not (isinstance(s, str) and IDENT.fullmatch(s) and isinstance(a, str) and IDENT.fullmatch(a)):
            reasons.append(f"{where}: subject and action are names: {s!r}, {a!r}")
        elif not isinstance(types, list) or not types \
                or not all(isinstance(t, str) and t in ARG_TYPES for t in types):
            reasons.append(f"{where}: args is a list, not empty, of the types {', '.join(ARG_TYPES)}: "
                           f"{types!r}")
        elif a in out.get(s, {}):
            reasons.append(f"{where}: the action {s} {a} is declared twice")
        else:
            out.setdefault(s, {})[a] = list(types)
    return out


def _misfit(a, types):
    """Why a, an action of the core that names a declared action, is not an
    action that the host writes under the declared types; None when it is one.
    A number without a fraction is an Integer however it is written, 1 or 1.0,
    since the evaluator compares numbers by their value, and a Decimal may be
    written as a whole number; a string that is not in Unicode NFC is never
    written by the host (_argument), and neither is a string with a combining mark
    of unstable class (unstable_mark), whose NFC depends on the Python."""
    args = [] if isinstance(a, str) else a[2:]
    if not args:
        return "it has no arguments"
    if len(args) != len(types):
        return f"it has {len(args)} argument{'' if len(args) == 1 else 's'}"
    for j, (x, t) in enumerate(zip(args, types), 1):
        if t == "String" and x[0] == "str":
            mark = unstable_mark(str(x[1]))
            if mark:  # before NFC: whether it is in NFC would depend on the Python
                return f"its argument {j} {mark}"
            if unicodedata.normalize("NFC", str(x[1])) != str(x[1]):
                return f"its argument {j} is a string that is not in Unicode NFC"
            continue
        if not (t == "Integer" and (x[0] == "int" or (x[0] == "dec" and x[1] % 10 ** x[2] == 0))
                or t == "Decimal" and x[0] in ("int", "dec")
                or t == "Boolean" and x[0] == "bool"
                or t == "DateTime" and x[0] == "time"
                or t == "Name" and x[0] == "path"):
            return f"its argument {j} is not {'an' if t == 'Integer' else 'a'} {t.lower() if t == 'Name' else t}"
    return None


def unstable_mark(s: str):
    """The words of the refusal of a string with a combining mark of unstable class,
    "has the combining mark U+0898 at character 2 of the string, whose class is not
    the same in the Unicode of every version of Python: whether the string is in NFC
    would depend on the Python", or None for a string without one. The mark is the
    first character of s that is in UNSTABLE_MARKS, the 50 combining marks of Unicode
    14.0.0 and 15.0.0 that Python 3.10 (Unicode 13.0.0) or 3.11 (14.0.0) gives class
    0, or whose canonical combining class in the Unicode of the running Python
    (unicodedata.combining) is not its class in Unicode 15.0.0 (MARK_CLASSES, 0 for a
    code point that it does not hold): both come from the table of hidden characters
    of the translator (parser/hidden_characters.txt). Its place is counted in
    characters from 1. Without such a mark a string has one NFC on every Python, so
    the checks of NFC (_misfit, _argument, _recorded) call it first."""
    for i, c in enumerate(s, 1):
        cp = ord(c)
        if cp in UNSTABLE_MARKS or unicodedata.combining(c) != MARK_CLASSES.get(cp, 0):
            return (f"has the combining mark U+{cp:04X} at character {i} of the string, whose class is not the "
                    "same in the Unicode of every version of Python: whether the string is in NFC would depend on "
                    "the Python")
    return None


KINDS = {"must_not": "prohibition", "must": "obligation", "may": "permission"}
WOULD = {"prohibition": "the prohibition would never apply",
         "obligation": "the obligation would never be fulfilled",
         "permission": "the permission would never apply"}


def _term_actions(t, terms, seen):
    """The actions of a term of the core, as (kind, subject, action): those of a
    prohibition, an obligation or a permission, both of MUST ... WITHIN ...
    ELSE ..., and those inside a composite term, through REF (seen: the terms
    already walked, so that a cycle ends)."""
    if t[0] in KINDS:
        yield KINDS[t[0]], t[1], t[2]
    elif t[0] == "must_else":
        yield "obligation", t[1], t[2]
        yield "obligation", t[4], t[5]
    elif t[0] in ("then", "or", "and"):
        yield from _term_actions(t[1], terms, seen)
        yield from _term_actions(t[2], terms, seen)
    elif t[0] == "unless":
        yield from _term_actions(t[1], terms, seen)
        yield from _term_actions(t[3], terms, seen)
    elif t[0] == "if":
        yield from _term_actions(t[2], terms, seen)
        yield from _term_actions(t[3], terms, seen)
    elif t[0] == "ref" and t[1] not in seen:
        yield from _term_actions(terms[t[1]], terms, seen | {t[1]})


def _declaration(core, declare) -> dict:
    """What spec_factors keeps under "declared" (declared above)."""
    reasons = []
    sigs = _signatures(declare, reasons)
    terms = next(x for x in core[1:] if x[0] == "terms")[1:]
    composite = {(p["subject"], p["action"]) for p in monitored_actions(core) if p["composite_prohibitions"]}
    actions = []
    for i, t in enumerate(terms, 1):
        for kind, subject, a in _term_actions(t, terms, {i - 1}):
            name = a if isinstance(a, str) else a[1]
            types = sigs.get(subject, {}).get(name)
            if types is None:
                continue
            why = _misfit(a, types)
            if why:
                reasons.append(f"TERM {i}: the {kind} of {subject} {show_action(a)} is not of the action "
                               f"that the host declares, {_signature_text(subject, types, name)}: {why}; the "
                               f"host never writes it, so {WOULD[kind]}")
            elif kind == "prohibition" and t[0] == "must_not" and (subject, name) not in composite:
                act = trace_action(a)
                if not any(s == subject and same_action(act, b) for s, b in actions):
                    actions.append([subject, act])
    return {"signatures": sigs, "reasons": reasons, "actions": actions}


def _argument(t: str, v, where: str):
    """The value of the trace for v, a value of the host for an argument of the
    declared type t; HostError for a value of another type, for a float, which
    is not exact, and for a string that is not in Unicode NFC, which is never
    normalised: for the evaluator two spellings of one text are two actions. A
    string with a hidden character is refused first (hidden_fault), then one with
    a combining mark of unstable class (unstable_mark), whose NFC depends on the
    Python, and then one that is not in NFC."""
    if v is None:
        raise HostError(f"{where}: no value")
    if isinstance(v, float) and t in ("Integer", "Decimal"):
        raise HostError(f"{where}: {v!r} is a float, which is not exact: the host gives an int, a Decimal "
                        "or a decimal string")
    if t == "Name":
        if isinstance(v, str) and NAME.fullmatch(v):
            return {"name": v}
        raise HostError(f"{where}: {v!r} is not a name")
    x = typed(["prim", ARG_TYPES[t]], v, where)
    fault = hidden_fault(v) if t == "String" else None
    if fault:  # before NFC: this reason names the place
        raise _Hidden(f"{where} {fault}")
    mark = unstable_mark(v) if t == "String" else None
    if mark:  # before NFC: whether it is in NFC would depend on the Python
        raise HostError(f"{where} {mark}")
    if t == "String" and unicodedata.normalize("NFC", v) != v:
        raise HostError(f"{where}: a string that is not in Unicode NFC, and it is never normalised")
    return x


class _Hidden(HostError):
    """A string of the host with a hidden character (hidden_fault): the reason names
    its place, and decide gives it to the list hidden of an effect that has happened."""


def arguments(factors: dict, subject: str, action: str, args):
    """The arguments of the action of a decision as values of the trace, typed
    by the declaration, as (values or None, reasons): None and no reason for an
    action that the host does not declare and gives no arguments for. args are
    values of the host, as its answers are: an int (not a bool) for an Integer;
    an int, a Decimal or a decimal string for a Decimal; a str in Unicode NFC for
    a String; a bool for a Boolean; a datetime with a time zone or an ISO-8601
    UTC string with Z, in whole seconds, for a DateTime; the name or the dotted
    path as a str for a Name. A float is never taken: it is not exact. A String
    with a hidden character (hidden_fault of triel_to_core.py) is refused with
    the reason "argument K of S A has the hidden character ...", K from 1,
    also when it is not in NFC either, so that the place is named: the
    evaluator compares it code point by code point, and a prohibition of the
    string that it looks like would not apply."""
    values, reasons = _arguments(factors, subject, action, args)
    return values, [r for r, _ in reasons]


def hidden_arguments(factors: dict, subject: str, action: str, args) -> tuple:
    """The reasons of arguments in two lists: those of a String with a hidden
    character, and the others."""
    reasons = _arguments(factors, subject, action, args)[1]
    return [r for r, fault in reasons if fault], [r for r, fault in reasons if not fault]


def _arguments(factors: dict, subject: str, action: str, args):
    """arguments, with each reason as (reason, whether it is a hidden character)."""
    types = signature(factors, subject, action)
    who = f"the action {subject} {action}"
    if types is None:
        if args is None:
            return None, []
        return None, [(f"{who}: the host gives arguments for it and does not declare it with arguments", False)]
    sig = _signature_text(subject, types, action)
    if args is None:
        return None, [(f"{who}: no arguments, and the host declares {sig}: unknown arguments are not no "
                       "arguments", False)]
    if not isinstance(args, (list, tuple)):
        return None, [(f"{who}: its arguments are not a list: {args!r}", False)]
    if len(args) != len(types):
        return None, [(f"{who}: {len(args)} argument{'' if len(args) == 1 else 's'}, and the host declares "
                       f"{sig}", False)]
    out, reasons = [], []
    for j, (t, v) in enumerate(zip(types, args), 1):
        try:
            out.append(_argument(t, v, f"argument {j} of {subject} {action}"))
        except HostError as e:
            reasons.append((str(e), isinstance(e, _Hidden)))
    return (None, reasons) if reasons else (out, [])


def _recorded(types: list, args) -> bool:
    """Whether args, the arguments of a record of the history, are values of
    the trace of the declared types, as arguments gives them: a string with a
    combining mark of unstable class (unstable_mark) is not one."""
    if not isinstance(args, list) or len(args) != len(types):
        return False
    for t, x in zip(types, args):
        if _arg_kind(x) is None:
            return False
        (k, v), = x.items()
        if not (t == "Integer" and k == "int" or t == "Decimal" and k in ("int", "dec")
                or t == "String" and k == "str" and unstable_mark(v) is None
                and unicodedata.normalize("NFC", v) == v
                and not any(0xD800 <= ord(c) <= 0xDFFF for c in v)
                or t == "Boolean" and k == "bool" or t == "DateTime" and k == "time"
                or t == "Name" and k == "name" and NAME.fullmatch(v)):
            return False
    return True


def declares(factors: dict, name: str) -> bool:
    """Whether a name, written with dots, is one that the specification declares, as the
    translator takes it for an argument of an action and as triel check takes it
    (_Core.declares of triel.py): a subject, a factor, or a field of a record of a
    factor, also through an Optional. A derived name is not one. True for a dict without
    the key "subjects" (that of an older library), whose names are not checked, and for
    one that keeps no list under the key with every factor, which form_reasons holds."""
    state, subjects = _kept(factors, "subjects")
    if state != "all" or not isinstance(subjects, list):
        return True
    first, *fields = name.split(".")
    if first not in factors:
        return not fields and first in subjects
    ty = factors[first]["type"]
    for n in fields:
        while ty[0] == "optional":
            ty = ty[1]
        ty = next((t for m, t in ty[1:] if m == n), None) if ty[0] == "record" else None
        if ty is None:
            return False
    return True


def history_arguments(factors: dict, history: list, undeclared: list = None) -> list:
    """The reason to hold every action on a history that does not say which
    action was executed: a record of a declared action without arguments (its
    arguments are unknown, which is not an action without arguments), a record
    with arguments that are not values of the trace of the declared types, and a
    record with arguments of an action that the host does not declare, with a
    declaration or without one. A record with a String argument that has a hidden
    character (hidden_fault) is such a record too, whether the string is in NFC or
    not: "record K of the history (S A): argument N has the hidden character ...".
    A record with a Name argument that the specification does not declare (declares)
    is one too: no event of a derived factor can name it, and triel check refuses
    its act: "record K of the history (S A): argument N is the name X, which the
    specification does not declare", for its first such argument, after the other
    reasons for that record. One reason, for the first such record in the order of
    the list. A record written as a tick (tick_only) is not read.

    undeclared: None, or a list, for an effect that has happened (hidden of decide).
    With a list, the reason of a name that is not declared goes into it, for the
    first record that has one, and the records after it are read on for another
    reason, which is returned."""
    for k, x in enumerate(history):
        if tick_only(factors, x):
            continue
        types = signature(factors, x["subject"], x["action"])
        who = f"record {k} of the history ({x['subject']} {x['action']})"
        if types is None and "args" in x:
            return [f"{who} has arguments, and the host does not declare the action with arguments: "
                    "the trace cannot say which action was executed"]
        if types is not None and "args" not in x:
            return [f"{who} has no arguments, and the host declares "
                    f"{_signature_text(x['subject'], types, x['action'])}: its arguments are unknown, which "
                    "is not an action without arguments"]
        fault = _recorded_fault(types, x["args"]) if types is not None else None
        if fault:
            return [f"{who}: {fault}"]
        if types is not None and not _recorded(types, x["args"]):
            return [f"{who}: its arguments are not values of the trace for "
                    f"{_signature_text(x['subject'], types, x['action'])}: {x['args']!r}"]
        for n, v in enumerate(x["args"] if types is not None and not undeclared else [], 1):
            if "name" in v and not declares(factors, v["name"]):
                reason = f"{who}: argument {n} is the name {v['name']}, which the specification does not declare"
                if undeclared is None:
                    return [reason]
                undeclared.append(reason)
                break
    return []


def _recorded_fault(types: list, args):
    """"argument N has the hidden character ..." for the first argument N of a
    record of the history, declared String and given as a string of the trace
    without a surrogate, with a hidden character (hidden_fault); None otherwise."""
    if not isinstance(args, list) or len(args) != len(types):
        return None
    for n, (t, x) in enumerate(zip(types, args), 1):
        if t == "String" and _arg_kind(x) == "str":
            v = x["str"]
            fault = None if any(0xD800 <= ord(c) <= 0xDFFF for c in v) else hidden_fault(v)
            if fault:
                return f"argument {n} {fault}"
    return None


def named(factors: dict):
    """The pairs (subject, action) that the specification names (named_pairs), as a set,
    or None for a dict without the key "named" (that of an older library)."""
    state, pairs = _kept(factors, "named")
    return {(s, a) for s, a in pairs} if state == "all" else None


def tick_only(factors: dict, record: dict) -> bool:
    """Whether decide writes the act of a record of the history as a tick with its time
    and its data: the record has "tick_only": true and the specification names no such
    action (named). The key changes nothing for an action that it names, and nothing
    for a dict without "named"."""
    pairs = named(factors)
    return (record.get("tick_only") is True and pairs is not None
            and (record["subject"], record["action"]) not in pairs)


def unnamed_records(factors: dict, history: list) -> list:
    """The reason to hold every action on a history with a record of an action that
    the specification does not name (named): no term and no event of a derived factor
    names its subject and its action, and triel check refuses a trace with its act.
    One reason, for the first such record in the order of the list; none for a record
    written as a tick (tick_only) and none for a dict without "named"."""
    pairs = named(factors)
    for k, x in enumerate(history if pairs is not None else []):
        if (x["subject"], x["action"]) not in pairs and not tick_only(factors, x):
            return [f"record {k} of the history ({x['subject']} {x['action']}): the specification has "
                    "no such action"]
    return []


def store_order(factors: dict, store) -> list:
    """The reasons to hold an action on a store whose readings of a factor of the
    specification are not in the order of their times, or that has two of them one after
    the other with one time (25 and 25.0 are one) and different values, as accept
    compares them (a reading kept without its value, None, differs from a value): the
    order of the list would decide between the two. For each such factor one reason, for
    the first such reading in the list: the one whose time is earlier than the time of
    the reading before it, both times as they stand in the store, or the second of the
    two, its time as it stands there. Two readings with one time and one value are left
    alone. accept writes no such store."""
    reasons = []
    for name in factors:
        accepted = (store or {}).get(name, {"accepted": []})["accepted"]
        for (t1, v1), (t2, v2) in zip(accepted, accepted[1:]):
            if _decimal(t2) == _decimal(t1) and v1 != v2:
                reasons.append(f"factor {name}: the store has two readings with one time {t2} and "
                               "different values")
                break
            if _decimal(t2) < _decimal(t1):
                reasons.append(f"factor {name}: the readings of the store are not in the order of their "
                               f"times: {t2} stands after {t1}")
                break
    return reasons


def written_action(action: str, args):
    """The action of an act in the JSON form of a trace: the name, for an action
    written without arguments (args None), or {"name": action, "args": args}."""
    return action if args is None else {"name": action, "args": list(args)}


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


def read_paths(factors: dict):
    """The paths that the specification reads (read_pairs), as a set of tuples of
    names, or None for a dict without the key "read" (that of an older library),
    whose values are not checked for a hidden character."""
    state, paths = _kept(factors, "read")
    return {tuple(p) for p in paths} if state == "all" else None


def hidden_value(name: str, v, read) -> str:
    """"PATH has the hidden character ..." for a value v of the factor name in the
    JSON form of a trace that has a string with a hidden character (hidden_fault)
    at a path of read, or in a field of a record at such a path: for the first such
    path in alphabetical order, PATH written with dots (order.note). None for a value
    without one, and for read None (a dict without the key "read"). A string at a
    path that the specification does not read is left alone: it changes no verdict."""
    if read is None:
        return None
    found, todo = [], [((name,), v)]
    while todo:
        path, x = todo.pop()
        if not (isinstance(x, dict) and len(x) == 1):
            continue
        (k, y), = x.items()
        if k == "str" and isinstance(y, str) and any(path[:len(r)] == r for r in read):
            fault = hidden_fault(y)
            if fault:
                found.append((".".join(path), fault))
        elif k == "record" and isinstance(y, dict):
            todo.extend((path + (n,), z) for n, z in y.items())
    return None if not found else " ".join(min(found))


def check_names(factors: dict, answers: dict, reasons: list):
    """Every declared factor has an answer, and every answer is of a declared
    factor; an answer under a derived name is refused with its own reason."""
    if not isinstance(answers, dict):
        raise HostError(f"the answers of the host are not a dict: {answers!r}")
    names = set(derived_names(factors))
    for name in answers:
        if name in names:
            reasons.append(f"{name}: a derived name of the specification, computed from the "
                           "trace: the host gives no value for it")
        elif name not in factors:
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
        reading is later than h: "factor F: a reading from the future";
      - a reading whose time is not a time that a trace can print (printable)
        is not accepted and changes nothing: "factor F: the time T of the
        reading is not a time that a trace can print (...)"; nor is a reading
        whose time has more than 1000 decimal places (_too_fine), with the
        reason INEXACT;
      - a reading later than the last accepted one whose value has a string
        with a hidden character at a path that the specification reads
        (hidden_value) is accepted without its value: the store keeps [time, None]
        among the accepted readings, so that its arrive entry stands in the
        trace without the factor, and [time, "PATH FAULT", value] under the key
        "refused" of the factor, the value only to compare it with the next
        reading of that time. A later reading without the fault takes the key
        away, a later one with the fault replaces it. accept gives no reason
        for it: decide holds the actions whose monitors read the factor, and
        activation every action (refused).
    The rest is the same for a reading with the fault: a reading not later than
    the last accepted one is not accepted, with the same time and another value
    than the one the host gave for the last one it is a conflict, the same
    reading again is none, and a later reading ends a conflict."""
    read = read_paths(factors)
    store = {f: dict({"accepted": [list(r) for r in s["accepted"]], "conflict": s["conflict"]},
                     **({"refused": list(s["refused"])} if "refused" in s else {}))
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
            if not printable(t):
                reasons.append(f"factor {name}: the time {t} of the reading {NO_TIME}")
                continue
            if _too_fine(t):
                if INEXACT not in reasons:
                    reasons.append(INEXACT)
                continue
            last = Decimal(s["accepted"][-1][0]) if s["accepted"] else None
            if last is None or t > last:
                fault = hidden_value(name, v, read)
                s["accepted"].append([exact(t), None if fault else v])
                if fault:
                    s["refused"] = [exact(t), fault, v]
                else:
                    s.pop("refused", None)
                if s["conflict"] is not None and t > Decimal(s["conflict"]):
                    s["conflict"] = None
            elif t == last and v != given_last(s):
                s["conflict"] = exact(t)
        if s["conflict"] is not None:
            reasons.append(f"factor {name}: two readings with one time")
        if s["accepted"] and Decimal(s["accepted"][-1][0]) > h:
            reasons.append(f"factor {name}: a reading from the future")
    return store, reasons


def given_last(s: dict):
    """The value that the host gave for the last accepted reading of a factor of the
    store: that of the key "refused" when the reading was accepted without it."""
    t, v = s["accepted"][-1]
    if v is None and "refused" in s and s["refused"][0] == t:
        return s["refused"][2]
    return v


def refused(factors: dict, store: dict, name: str):
    """"PATH FAULT" while the factor has no value that a decision may read: its last
    accepted reading was accepted without its value (the key "refused" of the store,
    accept), or, in a store of a library before the hidden characters, its last
    accepted value has a string with a hidden character at a path that is read
    (hidden_value); None otherwise."""
    s = (store or {}).get(name)
    if not s or not s["accepted"]:
        return None
    if "refused" in s:
        return s["refused"][1]
    return hidden_value(name, s["accepted"][-1][1], read_paths(factors))


def latest(store: dict, name: str, h: Decimal):
    """The accepted reading of the factor with the greatest unrounded time not
    later than h, as (time, value), or None. The value is None for a reading
    accepted without its value (accept): the older reading is not the latest one."""
    best = None
    for t, v in store.get(name, {"accepted": []})["accepted"]:
        if Decimal(t) <= h:
            best = (Decimal(t), v)
    return best


def state_data(factors: dict, store: dict, answers: dict, h: Decimal, reasons: list,
               faults: dict = None) -> dict:
    """The data of a tick entry at the host clock h: the value the host gives
    for a factor without MAX_AGE; for a factor with MAX_AGE the value of its
    reading with the greatest time not later than h, however old (under USE_LAST
    also one older than the activation); absent while there is none. A factor
    whose value has a string with a hidden character at a path that is read
    (hidden_value), and a factor with MAX_AGE while its last accepted reading has no
    value that may be read (refused), are left out whole, as a factor without a
    value is; faults, when given, gets "PATH FAULT" under the name of each."""
    data = {}
    faults = {} if faults is None else faults
    read = read_paths(factors)
    for name, f in factors.items():
        if with_max_age(f):
            r = latest(store, name, h)
            fault = refused(factors, store, name)
            if fault:
                faults[name] = fault
            elif r is not None and r[1] is not None:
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
            fault = hidden_value(name, v, read)
            if fault:
                faults[name] = fault
            elif v is not None:
                data[name] = v
    return data


# --- Derived factors: what the monitors of an action read -----------------------

def arrivals_read(factors: dict) -> set:
    """The factors whose arrival a derived factor reads (ARRIVAL f)."""
    d = derived(factors)
    return set() if d is None else {ev[1] for e in d["table"] for ev in events(e) if ev[0] == "arrive"}


def written(factors: dict) -> list:
    """The factors whose accepted readings are arrive entries: those under
    ON_STALE BLOCK, and those under ON_STALE USE_LAST whose arrival a derived
    factor reads; in the order of the block FACTORS."""
    read = arrivals_read(factors)
    return [n for n, f in factors.items()
            if f["stale"] == "block" or (f["stale"] == "use_last" and n in read)]


def monitor_conditions(factors: dict, subject: str, action: str):
    """The conditions of the monitors of the action of subject, the prohibitions
    s MUST_NOT a WHEN c that triel_to_core.monitored_actions gives for it, in the
    form of the core ([] for an action that no monitor decides); None for factors
    that do not keep the monitors with every factor in the form that spec_factors
    writes (form_reasons)."""
    state, m = _kept(factors, "monitors")
    if state != "all" or not _monitors_ok(m):
        return None
    return [c for s, a, cs in m["actions"] if s == subject and a == action for c in cs]


def names_read(conditions: list) -> set:
    """The names that conditions of the core read: the first name of every path
    ["path", name, field, ...] in them (a factor, a field of a factor of a record
    type, or a derived name)."""
    names, todo, seen = set(), list(conditions), set()
    while todo:
        x = todo.pop()
        if isinstance(x, list) and id(x) not in seen:
            seen.add(id(x))  # each list once: a list that contains itself ends too
            if len(x) >= 2 and x[0] == "path" and isinstance(x[1], str):
                names.add(x[1])
            else:
                todo.extend(x)
    return names


def scope(factors: dict, conditions: list):
    """What the monitors of an action read, for the hold of its decision: the
    relevant derived factors, the elements of (derived ...) whose names occur in
    the conditions of its monitors, in the order of the block DERIVED; and the
    factors read, the declared factors named in those conditions and the factor
    of a relevant PAST or the summand of a relevant SUM or TOTAL, in the order of
    the block FACTORS."""
    names = names_read(conditions)
    d = derived(factors)
    rel = [e for e in (d["table"] if d else []) if e[1][1] in names]
    for e in rel:
        if e[0] in ("sum", "tot", "past"):
            names.add(e[2][1])
    return rel, [n for n in factors if n in names]


# --- The values of derived factors (formal/core/CORE.md, section 12.1) --------------
#
# A list of entries is a list of (time, event, data): the time a number of seconds
# (an int in a trace, a Decimal in the exact model), the event ("activate",),
# ("tick",), ("act", subject, action) or ("arrive", factor), and the data of the
# entry in the JSON form of the trace. derived_value computes the value of a
# derived factor at an entry of such a list, by the definitions of the core; the
# library computes with it both the values by the exact times and the values in
# the trace it writes, and compares them (decide).


def _matches(event: tuple, spec) -> bool:
    """Whether the event of an entry is the event spec of an element of (derived ...),
    ["act", subject, action] or ["arrive", factor] (EvAct, EvArrive). The action of an
    act is in the JSON form of a trace, with its arguments when it has them, and is
    the action of spec by the rule of the evaluator (same_action): an act counts in
    the exact model exactly when it counts in the trace."""
    if spec[0] == "act":
        if event[0] != "act" or event[1] != spec[1]:
            return False
        if isinstance(spec[2], str) and isinstance(event[2], str):
            return event[2] == spec[2]
        return same_action(event[2], _event_action(spec[2]))
    return event[0] == "arrive" and event[1] == spec[1]


def _event_action(a):
    """The action of an event of (derived ...) in the JSON form of a trace
    (trace_action), or None, which no act is, for an action that the translator
    does not write."""
    try:
        return trace_action(a)
    except Exception:  # an action of another form: _event_ok refuses it
        return None


def fresh_at(entries: list, j: int, name: str, max_age) -> bool:
    """fresh: an arrival of the factor at an entry i <= j at most max_age seconds
    before entry j (an age equal to max_age is still fresh)."""
    tj = entries[j][0]
    return any(ev == ("arrive", name) and EXACT.subtract(tj, t) <= max_age
               for t, ev, _ in entries[:j + 1])


def _read(entries: list, i: int, path, ages: dict):
    """The value of the path ["path", factor, field, ...] at entry i in the state
    with the stale factors removed (blocked): a factor under ON_STALE BLOCK (ages,
    its MAX_AGE) is absent where it is not fresh; None for no value."""
    name = path[1]
    v = entries[i][2].get(name)
    if v is not None and name in ages and not fresh_at(entries, i, name, ages[name]):
        return None
    for field in path[2:]:
        v = v.get("record", {}).get(field) if isinstance(v, dict) else None
    return v


def _number(v):
    """The number of a value of the trace ({"dec": ...} or {"int": ...}), or None."""
    if isinstance(v, dict) and isinstance(v.get("dec"), str) and DECIMAL.fullmatch(v["dec"]):
        return Decimal(v["dec"])
    if isinstance(v, dict) and _int(v.get("int")):
        return Decimal(v["int"])
    return None


def _time_value(v):
    """The seconds of a time value of the trace ({"time": ...}), or None."""
    if isinstance(v, dict) and isinstance(v.get("time"), str):
        try:
            return seconds(v["time"])
        except ValueError:
            return None
    return None


def _period_of(w, t) -> int:
    """The period of a calendar window ["calendar", P, phi] that contains the time t:
    floor((t - phi) / P), which for a whole P >= 1 is floor(floor(t - phi) / P). The
    evaluator rejects a period below 1 (evaluator/Main.hs); so does this function."""
    if not (_int(w[1]) and w[1] >= 1 and _int(w[2])):
        raise ValueError(f"a calendar window this library does not compute: {w}")
    return floor_s(EXACT.subtract(Decimal(t), w[2])) // w[1]


def _in_window(w, ti, tj) -> bool:
    """sliding W: ti at most W seconds before tj; calendar P phi: in the same period."""
    if w[0] == "sliding":
        return EXACT.subtract(tj, ti) <= w[1]
    return _period_of(w, ti) == _period_of(w, tj)


def derived_value(element, entries: list, j: int, ages: dict) -> tuple:
    """The value of the derived factor of an element of (derived ...) at entry j of a
    list of entries, by the definitions of formal/core/CORE.md 12.1, each with the
    stale factors removed (ages: the MAX_AGE of each factor under ON_STALE BLOCK):
      - sum, tot: the strict sum (wsum) of the summand at the entries of the window
        whose event is the event of the element, each read in its own entry; tot
        adds the summand at entry j when its event is not that event (wtot, the
        candidate);
      - cnt: the number of those entries (wcnt);
      - recent: an event at most k seconds before entry j (occurred_within);
      - running, over: the phase of the first event (phase_at);
      - since: the phase of the first event after the last reset (seg_start,
        phase_since); an entry that is both a reset and an event is a reset;
      - past: the time of entry j more than k seconds after the time the factor has
        at entry j (DPast).
    Returns ("num", a Decimal or None) or ("bool", a bool or None); None is "no
    value". ValueError for a kind it does not know."""
    kind = element[0]
    tj = entries[j][0]
    if kind in ("sum", "tot", "cnt"):
        w, ev = (element[2], element[3]) if kind == "cnt" else (element[3], element[4])
        went = [i for i in range(j + 1) if _matches(entries[i][1], ev) and _in_window(w, entries[i][0], tj)]
        if kind == "cnt":
            return ("num", Decimal(len(went)))
        total = Decimal(0)
        parts = went + ([j] if kind == "tot" and not _matches(entries[j][1], ev) else [])
        for i in parts:
            n = _number(_read(entries, i, element[2], ages))
            if n is None:
                return ("num", None)
            total = EXACT.add(total, n)
        return ("num", total)

    def phase(first, k):
        if first is None:
            return "NotYet"
        return "Running" if EXACT.subtract(tj, entries[first][0]) <= k else "Over"
    if kind == "recent":
        ev, k = element[2], element[3]
        return ("bool", any(_matches(e, ev) and EXACT.subtract(tj, t) <= k for t, e, _ in entries[:j + 1]))
    if kind in ("running", "over"):
        ev, k = element[2], element[3]
        first = next((i for i in range(j + 1) if _matches(entries[i][1], ev)), None)
        return ("bool", phase(first, k) == ("Running" if kind == "running" else "Over"))
    if kind == "since":
        ev, reset, k = element[2], element[3], element[4]
        seg = 0
        for i in range(j + 1):
            if _matches(entries[i][1], reset):
                seg = i + 1
        first = next((i for i in range(seg, j + 1) if _matches(entries[i][1], ev)), None)
        return ("bool", phase(first, k) == "Running")
    if kind == "past":
        t = _time_value(_read(entries, j, element[2], ages))
        return ("bool", None if t is None else EXACT.add(t, element[3]) < tj)
    raise ValueError(f"a kind of derived factor that this library does not compute: {kind}")


def show_value(v: tuple) -> str:
    """A value of derived_value as a reason writes it: a number as it is (9.00, 0,
    61), true, false, or "no value"."""
    kind, x = v
    if x is None:
        return "no value"
    if kind == "bool":
        return "true" if x else "false"
    return format(x, "f")


# --- The exact model and the trace ------------------------------------------------
#
# A row is (exact time, event, payload, k): the activation; for the record at the
# place k of the history a tick at its decision and its act at max(decided,
# executed), with the data of the record as payload; an arrival for every accepted
# reading, not later than h, of a factor that the library writes, also one earlier
# than the activation, with its value as payload. k is None but for a record.

CAP = 5000  # the orders of the entries at one exact time that are listed for one derived factor


def _groups(factors: dict, activation_record: dict, history: list, store: dict, h: Decimal) -> list:
    """The recorded rows of the exact model by exact time, in increasing order:
    for each time (t, free, arrivals, rest). The rows of the history at one exact
    time keep their order (the activation first, then for each record its tick
    before its act, the records in the order of the decisions): free are the acts
    before the first tick or activation of that time, rest that tick or activation
    and what follows it. arrivals are the arrivals at that time, one list for each
    factor in the order of the names, each in the order of the store. An arrival at
    the exact time of a tick or of the activation is in the data of that entry (the
    data of a decision are the readings not later than its clock), so in every
    order of the model it comes before rest; the arrivals of different factors may
    stand in any order among themselves and among the acts of free."""
    at = {}
    rows = [(Decimal(activation_record["time"]), ("activate",), activation_record["data"], None)]
    for k in decision_order(history):
        x = history[k]
        decided = Decimal(x["decided"])
        rows.append((decided, ("tick",), x["data"], k))
        executed = max(decided, Decimal(x["executed"]))
        # The act of a record written as a tick keeps its place in the model, where it
        # matches no event; the trace writes it as a tick (TICK_ONLY, _json_entry).
        act = ("act", x["subject"], written_action(x["action"], x.get("args")))
        rows.append((executed, act + ((TICK_ONLY,) if tick_only(factors, x) else ()), x["data"], k))
    for r in rows:
        at.setdefault(r[0], ([], {}))[0].append(r)
    for name in written(factors):
        for t, v in store.get(name, {"accepted": []})["accepted"]:
            t = Decimal(t)
            if t <= h:
                at.setdefault(t, ([], {}))[1].setdefault(name, []).append((t, ("arrive", name), v, None))
    groups = []
    for t in sorted(at):
        hs, arr = at[t]
        k = 0
        while k < len(hs) and hs[k][1][0] == "act":
            k += 1
        groups.append((t, hs[:k], [arr[n] for n in sorted(arr)], hs[k:]))
    return groups


def _in_order(group: tuple) -> list:
    """The rows of a group in one of the orders of the model: the acts of free,
    the arrivals in the order of the names of their factors, then rest. The
    trace has them in this order (placed_entries), with two differences: the
    activation is written first, as entry 0, so the arrivals at its exact time
    stand after it, where the model has them before it; and the act of a record
    with "placed" is written right after its tick."""
    _, free, arrivals, rest = group
    return free + [r for seq in arrivals for r in seq] + rest


def _merges(seqs: list):
    """Every interleaving of the sequences, each keeping its own order; the first
    is the sequences one after another. A loop, not a function that calls itself:
    the rows at one exact time can be more than Python lets calls stand in one
    another."""
    seqs = [s for s in seqs if s]
    total = sum(len(s) for s in seqs)
    at = [0] * len(seqs)  # the rows of each sequence that are placed
    path, rows = [], []  # the sequence of each placed row, and the placed rows
    i = 0  # the sequence that is tried next at this place
    while True:
        if len(rows) == total:
            yield list(rows)
            i = len(seqs)  # nothing more at this place: go back
        while i < len(seqs) and at[i] == len(seqs[i]):
            i += 1
        if i < len(seqs):
            rows.append(seqs[i][at[i]])
            at[i] += 1
            path.append(i)
            i = 0
        elif path:
            i = path.pop()
            at[i] -= 1
            rows.pop()
            i += 1
        else:
            return


def _count(seqs: list) -> int:
    """The number of interleavings of the sequences: the multinomial coefficient
    of their lengths."""
    n, total = 1, 0
    for s in seqs:
        total += len(s)
        n *= math.comb(total, len(s))
    return n


def _choices(lists: list):
    """Every choice of one element of each list, as a list, the last list
    changing first: one choice, the empty one, when there is no list, and none
    when one of the lists is empty."""
    if any(not x for x in lists):
        return
    at = [0] * len(lists)
    while True:
        yield [x[i] for x, i in zip(lists, at)]
        k = len(lists) - 1
        while k >= 0 and at[k] == len(lists[k]) - 1:
            at[k] = 0
            k -= 1
        if k < 0:
            return
        at[k] += 1


def _with_data(rows: list, before: dict = None) -> list:
    """Entries (time, event, data) from rows (time, event, payload, ...): an
    arrive entry has the data of the entry before it (before, for the first) with
    the new value, and without the factor for a reading accepted without its value
    (None, accept); any other entry the data of its payload."""
    out, cur = [], dict(before or {})
    for r in rows:
        if r[1][0] == "arrive":
            cur = dict(cur)
            cur[r[1][1]] = r[2]
            if r[2] is None:
                del cur[r[1][1]]
        else:
            cur = dict(r[2])
        out.append((r[0], r[1], cur))
    return out


class _TooMany(Exception):
    """More than CAP orders of the entries at one exact time can change a derived factor."""


def _orders(element, groups: list, tj: Decimal, names: set) -> list:
    """For each group, the orders of its rows that are listed for the value of the
    derived factor of the element at a decision at tj: every order of the model that
    can give the factor another value, or one order where none can. The value over
    the lists of entries that take one of these orders in every group is then the
    value over every order of the model (_exact_values). names: the factors whose
    readings are rows (written). The reasons, by the definitions of derived_value,
    where the rows of one group have one time and the groups come in the order of
    their times:
      - cnt, recent: the value reads the events and the times of the entries, not
        their order. running, over: it reads the time of the first event, the least
        time of an event. past: it reads the data of the decision and, for a factor
        under ON_STALE BLOCK, the times of its arrivals. No order changes them.
      - since: it reads which events come after the last reset, and the time of the
        first of them. The last reset is in the last group with a reset; an event of
        an earlier group is before it and an event of a later group after it, in every
        order. So only the order of the events and the resets of that group among
        themselves can change the value: its acts of free when one of them is an
        event or a reset, and its arrivals of the factor of the event and of the
        reset, are listed in every order; its other arrivals stand after them.
      - sum, tot: it reads the entries of the event in the window, which no order
        changes, and the summand in the data of each. When the event is an action,
        that is the data of its record. When it is ARRIVAL f, the data of an arrive
        entry are those of the entry before it, and the summand in them is that of
        the last row of the history before it (the summand is not a factor whose
        readings are rows): in a group in the window with an arrival of f and an act
        of free, the acts of free and the arrivals of f are listed in every order,
        and of the orders that give the same sum of the summand at those arrivals
        one is kept. The summand after the group is that of the last row of the
        history in it, the same in every order, so the groups do not depend on each
        other.
      - a summand that is itself a factor whose readings are rows (the translator
        refuses MAX_AGE on a summand, so spec_factors gives none): every order of
        every group is listed.
    For a kind that this library does not compute one order is given: derived_value
    refuses it. _TooMany when one group alone has more than CAP orders to list."""
    kind = element[0]
    out = [[_in_order(g)] for g in groups]

    def every(i, seqs, then):
        if _count(seqs) > CAP:
            raise _TooMany()
        out[i] = [m + then for m in _merges(seqs)]

    if kind in ("cnt", "recent", "running", "over", "past"):
        return out
    if kind == "since":
        ev, reset = element[2], element[3]
        last = None
        for i, g in enumerate(groups):
            if any(_matches(r[1], reset) for r in _in_order(g)):
                last = i
        if last is not None:
            _, free, arrivals, rest = groups[last]
            def reads(seq):
                return any(_matches(r[1], ev) or _matches(r[1], reset) for r in seq)
            first = [s for s in arrivals if reads(s)]
            others = [r for s in arrivals if not reads(s) for r in s]
            if reads(free):
                every(last, [free] + first, others + rest)
            else:
                every(last, first, others + rest)
                out[last] = [free + m for m in out[last]]
        return out
    if kind not in ("sum", "tot"):
        return out
    if element[2][1] not in names:
        w, ev = element[3], element[4]
        if ev[0] != "arrive":
            return out
        before = {}
        for i, g in enumerate(groups):
            t, free, arrivals, rest = g
            mine = [s for s in arrivals if s[0][1][1] == ev[1]]
            if free and mine and _in_window(w, t, tj):
                others = [r for s in arrivals if s[0][1][1] != ev[1] for r in s]
                every(i, [free] + mine, others + rest)
                kept, sums = [], []
                for m in out[i]:
                    entries = _with_data(m, before)
                    total = Decimal(0)
                    for n, x in enumerate(entries):
                        if total is not None and _matches(x[1], ev):
                            v = _number(_read(entries, n, element[2], {}))
                            total = None if v is None else EXACT.add(total, v)
                    if not any((total is None) == (u is None) and total == u for u in sums):
                        sums.append(total)
                        kept.append(m)
                out[i] = kept
            before = _with_data(_in_order(g), before)[-1][2]
        return out
    for i, g in enumerate(groups):
        every(i, [g[1]] + g[2], g[3])
    return out


def _exact_values(element, groups: list, tail: list, ages: dict, names: set) -> list:
    """The values of the derived factor of the element at the tick of the decision
    (the first entry of tail) over every order of the entries at one exact time
    (_orders), each value once, in the order false, true, the numbers upwards, "no
    value". _TooMany when more than CAP lists of entries would be computed."""
    orders = _orders(element, groups, tail[0][0], names)
    n = 1
    for o in orders:
        n *= len(o)
        if n > CAP:
            raise _TooMany()
    values = []
    for combo in _choices(orders):
        entries = _with_data([r for rows in combo for r in rows]) + tail
        v = derived_value(element, entries, len(entries) - 2, ages)
        if not any(_same(v, u) for u in values):
            values.append(v)
    return sorted(values, key=lambda v: (v[1] is None, v[1] if v[1] is not None else 0))


def exact_entries(factors: dict, activation_record: dict, history: list, store: dict, h: Decimal,
                  subject: str, action: str, data: dict, args=None) -> list:
    """The exact model of a decision at the host clock h (the header: the hold by
    value) in one of its orders, that of _in_order: the recorded rows with their
    exact times, then the tick and the act of the decision at h with the data of
    the decision; args are the arguments of its action as values of the trace,
    or None. It is not a trace TRIEL could read: it can have entries before
    the activation."""
    groups = _groups(factors, activation_record, history, store, h)
    return _with_data([r for g in groups for r in _in_order(g)]) + [
        (h, ("tick",), data), (h, ("act", subject, written_action(action, args)), data)]


def _placed(history: list) -> tuple:
    """The whole second of the tick of every record that carries "placed", by its
    place in the history, and the reasons to hold the action: a "placed" that is
    not a time in whole seconds as a trace writes it, or that is neither the
    decision of its record rounded down nor rounded up. One reason of each kind,
    for the first such record in the order of the decisions."""
    placed, reasons, seen = {}, [], set()
    for k in decision_order(history):
        x = history[k]
        if "placed" not in x:
            continue
        p = x["placed"]
        m = ISO.fullmatch(p) if isinstance(p, str) else None
        try:
            at = int(seconds(p)) if m and not m.group(7) else None
        except ValueError:
            at = None
        d = Decimal(x["decided"])
        if at is None:
            kind, why = 0, (f"placed {p!r} is not a time in whole seconds as a trace writes it "
                            f"({iso(floor_s(d))})")
        elif at not in (floor_s(d), ceil_s(d)):
            kind, why = 1, (f"placed {p} is neither its decision, {iso_time(d)}, rounded down nor "
                            "rounded up")
        else:
            placed[k] = at
            continue
        if kind not in seen:
            seen.add(kind)
            reasons.append(f"record {k} ({x['subject']} {x['action']}): {why}")
    return placed, reasons


def placed_entries(groups: list, activation_record: dict, history: list, earlier: bool = True) -> tuple:
    """The recorded entries of the trace, with whole seconds, and [], or None and
    the reasons to hold the action (_placed, and a record whose "placed" is earlier
    than the entry before its tick). The entries:
      - the activation first, at its time rounded down;
      - with earlier, which place gives for a specification with a block DERIVED:
        right after it, at its time, an arrive entry for the latest reading earlier
        than the activation of every factor of the groups (the factors of written)
        whose latest reading not later than the activation is earlier than it, in
        the order of the exact times of those readings, then of the names; older
        readings have no entry, and without earlier no reading before the
        activation has one;
      - then every other row of the exact model, in its order (_in_order): an
        arrival at its exact time rounded down; a record without "placed" with its
        tick at its decision rounded down and its act at max(decided, executed)
        rounded down, and a second tick right before the act when the entry before
        it is not a tick with its time and its data; a record with "placed" with
        its tick at that time and its act right after its tick, at the same time,
        whatever stands between them in the exact model;
      - every entry at the greater of that time and the time of the entry before
        it, so that the times never decrease; a tick that would then not stand at
        its "placed" holds the action.
    So the entry before every act is a tick with its time and its data
    (host_ticks)."""
    placed, reasons = _placed(history)
    if reasons:
        return None, reasons
    act_at = Decimal(activation_record["time"])
    before, rows = {}, []
    for g in groups:
        t, free, arrivals, rest = g
        if t <= act_at:
            for seq in arrivals:  # the groups come in the order of their times: the latest stays
                if t < act_at:
                    before[seq[0][1][1]] = seq[-1]
                else:
                    before.pop(seq[0][1][1], None)
        if t < act_at:
            rows += free + rest   # none for the inputs of the contract of decide
        else:
            rows += [r for r in _in_order(g) if r[1] != ("activate",)]
    start = floor_s(act_at)
    out = [(start, ("activate",), dict(activation_record["data"]))]
    for r in sorted(before.values(), key=lambda r: (r[0], r[1][1])) if earlier else []:
        out.append((start, r[1], _arrived(out[-1][2], r[1][1], r[2])))
    acts = {r[3]: r for r in rows if r[1][0] == "act" and r[3] in placed}
    for r in rows:
        t, ev, p, k = r
        if ev[0] == "act" and k in placed:
            continue  # it stands right after its tick
        own = placed[k] if ev[0] == "tick" and k in placed else floor_s(t)
        if own < out[-1][0] and ev[0] == "tick" and k in placed:
            x = history[k]
            return None, [f"record {k} ({x['subject']} {x['action']}): placed {iso(own)} is earlier "
                          f"than the entry before its tick in the trace, at {iso(out[-1][0])}"]
        at = max(own, out[-1][0])
        data = _arrived(out[-1][2], ev[1], p) if ev[0] == "arrive" else dict(p)
        if ev[0] == "act" and TICK_ONLY not in ev and \
                not (out[-1][1] == ("tick",) and out[-1][0] == at and out[-1][2] == data):
            out.append((at, ("tick",), data))
        out.append((at, ev, data))
        if ev[0] == "tick" and k in placed:
            out.append((at, acts[k][1], data))
    return out, []


def _arrived(data: dict, name: str, v) -> dict:
    """The data of an arrive entry of the factor name after data: with the value v,
    and without the factor for a reading accepted without its value (v None)."""
    out = dict(data, **{name: v})
    if v is None:
        del out[name]
    return out


TICK_ONLY = "tick_only"  # the mark of the act of a record that the trace writes as a tick


def _json_entry(x: tuple) -> dict:
    t, ev, d = x
    if ev[0] == "act" and TICK_ONLY in ev:
        event = {"kind": "tick"}
    elif ev[0] == "act":
        event = _act(ev[1], ev[2])
    elif ev[0] == "arrive":
        event = {"kind": "arrive", "factor": ev[1]}
    else:
        event = {"kind": ev[0]}
    return _entry(t, event, d)


def out_of_contract(history: list, activation_record: dict, h: Decimal, later: bool = True) -> list:
    """The reasons to hold a decision whose inputs are out of the contract of
    decide. For every specification: a host clock earlier than the activation
    (also in its second); a record of the history decided before the activation.
    With later, which decide gives for a specification with a block DERIVED: a
    record decided, or executed, later than the host clock; without a block
    DERIVED the trace of such a history is written, and the evaluator rejects it
    (TIME ORDER) where the decision is then in an earlier second than a recorded
    entry. One reason for each of the three, for the first such record in the
    order of the decisions."""
    act_at = Decimal(activation_record["time"])
    reasons = []
    if h < act_at:
        reasons.append(f"the host clock {iso_time(h)} is earlier than the activation, {iso_time(act_at)}")
    order = [(k, history[k], Decimal(history[k]["decided"])) for k in decision_order(history)]
    for k, x, d in order:
        if d < act_at:
            reasons.append(f"record {k} ({x['subject']} {x['action']}) was decided before the "
                           f"activation, {iso_time(act_at)}")
            break
    for k, x, d in order if later else []:
        if d > h:
            reasons.append(f"the host clock is earlier than the decision of record {k} "
                           f"({x['subject']} {x['action']}): decide again later")
            break
        if max(d, Decimal(x["executed"])) > h:
            reasons.append(f"the host clock is earlier than the execution of record {k} "
                           f"({x['subject']} {x['action']}): decide again later")
            break
    return reasons


def _same(a: tuple, b: tuple) -> bool:
    return a[0] == b[0] and (a[1] is None) == (b[1] is None) and a[1] == b[1]


def _placements(factors: dict, h: Decimal) -> list:
    """The whole seconds at which the decision at the host clock h is tried, in
    turn: h rounded up, then h rounded down; h rounded down first when h rounded up
    lies in another period than h of a calendar window (PER ... OFFSET ...) of a
    derived factor of the block DERIVED, read by the monitors of the action or not:
    the act of the record, which a later trace writes at the time of this tick
    ("placed"), would stand in the next period."""
    up, down = ceil_s(h), floor_s(h)
    if up == down:
        return [up]
    d = derived(factors)
    for e in d["table"] if d else []:
        w = e[3] if e[0] in ("sum", "tot") else e[2] if e[0] == "cnt" else None
        try:
            if w is not None and w[0] == "calendar" and _period_of(w, up) != _period_of(w, h):
                return [down, up]
        except ValueError:
            pass  # a window that this library does not compute: derived_value refuses it at an
            #       entry of its event, and place then holds the decision that reads the factor
    return [up, down]


def place(factors: dict, activation_record: dict, history: list, store: dict, h: Decimal,
          subject: str, action: str, data: dict, conditions: list, args=None):
    """The entries of the trace of the decision, and [], or None and the reasons
    to hold it. A trace is written only when every relevant derived factor
    (scope) has in it its value by the exact times, one value, and every factor
    read under ON_STALE BLOCK that is fresh by the exact times is fresh at its
    tick. The value by the exact times is computed over every order of the entries
    at one exact time (_exact_values); when the orders give a factor more than one
    value, no trace has it. The recorded entries are those of placed_entries; the
    decision is tried at the whole seconds of _placements, in turn, but not at h
    rounded down when a recorded entry is later than it, and the second only when
    the first gives a relevant derived factor another value than its one value by
    the exact times. The reasons are those of the first placement tried: for the
    first relevant derived factor in the order of the block whose value differs,
    "derived factor NAME: A by the exact times, B in the trace: decide again
    later", A every value by the exact times, joined by " or "; when only freshness
    fails, "factor F: a fresh reading that the trace cannot express" for each such
    factor. When more than CAP orders can change a relevant derived factor, the
    reason begins "too many orders at one exact time". args are the arguments of
    the action as values of the trace, or None; the act of the decision has them
    in the exact model and in every trace tried, as every act of the history has
    the arguments of its record."""
    rel, read = scope(factors, conditions)
    ages = {n: Decimal(f["max_age"]) for n, f in factors.items() if f["stale"] == "block"}
    groups = _groups(factors, activation_record, history, store, h)
    act = ("act", subject, written_action(action, args))
    tail = [(h, ("tick",), data), (h, act, data)]
    exact = _with_data([r for g in groups for r in _in_order(g)]) + tail
    names = set(written(factors))
    want = []
    for e in rel:
        try:
            want.append((e, _exact_values(e, groups, tail, ages, names)))
        except ValueError as err:
            return None, [f"derived factor {e[1][1]}: {err}"]
        except _TooMany:
            return None, [f"too many orders at one exact time: more than {CAP} orders of the "
                          f"entries at one exact time can change the derived factor {e[1][1]}"]
    fresh = [n for n in read if n in ages and fresh_at(exact, len(exact) - 2, n, ages[n])]
    recorded, held = placed_entries(groups, activation_record, history, derived(factors) is not None)
    if held:
        return None, held
    first = None
    for at in _placements(factors, h):
        if at < recorded[-1][0] and at < ceil_s(h):
            continue  # a recorded entry is later than h rounded down
        entries = recorded + [(at, ("tick",), data), (at, act, data)]
        k = len(entries) - 2
        bad, many = None, False
        for e, values in want:
            v = derived_value(e, entries, k, ages)
            if len(values) > 1 or not _same(v, values[0]):
                many = len(values) > 1
                bad = (f"derived factor {e[1][1]}: {' or '.join(show_value(u) for u in values)} by "
                       f"the exact times, {show_value(v)} in the trace: decide again later")
                break
        stale = [n for n in fresh if not fresh_at(entries, k, n, ages[n])]
        if bad is None and not stale:
            return entries, []
        if first is None:
            first = [bad] if bad else [f"factor {n}: a fresh reading that the trace cannot express"
                                       for n in stale]
        if bad is None or many:
            break  # the second placement only for the value of a derived factor
    return None, first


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
    arrive entry after it. When h, until or the time of a reading of the store
    is not a time that a trace can print, or h or until is neither a Decimal nor
    an int of seconds (unprintable), there is no record: (None, the store as it
    was given, {} for None, reasons), and the answers are not read. The reasons
    of the declaration of the host (declaration) hold the activation, as they
    hold every decision, and so does a store given with the readings of a
    factor out of the order of their times, or with two of them that have one time
    and different values (store_order). A value of a factor
    with a string with a hidden character at any path that the specification
    reads (hidden_value), a reading of a factor with MAX_AGE among them, holds the
    activation: "factor PATH has the hidden character ...", and the factor is
    left out of the data of the record, whole (state_data); the operator
    activates again with the right value."""
    reasons = form_reasons(factors) + declaration(factors) + unwritten(factors)
    times = unprintable(h, store=store, until=until)
    if times:
        return None, store or {}, reasons + times
    h, until = _clock(h), _clock(until)
    reasons += store_order(factors, store)
    check_names(factors, answers, reasons)
    store, more = accept(factors, store or {}, answers, h if until is None else until)
    reasons += more
    faults = {}
    data = state_data(factors, store, answers, h, reasons, faults)
    reasons += [f"factor {w}" for w in faults.values()]
    return {"time": exact(h), "data": data}, store, reasons


# --- The trace ----------------------------------------------------------------

def decision_time(decided: Decimal) -> int:
    """T: the host clock of the decision rounded up, the time of the decision in
    the journal of hosts/claude-code/gate.py. decide writes the decision there,
    or at the host clock rounded down (the header)."""
    return ceil_s(decided)


def execution_time(decided: Decimal, executed: Decimal) -> int:
    """E: the time of execution rounded up, and not earlier than T, for the
    journal and the facts of hosts/claude-code/gate.py. decide writes the act of
    a record without "placed" at max(decided, executed) rounded down, and the
    act of a record with "placed" at that time, the time of its tick."""
    return max(decision_time(decided), ceil_s(executed))


def _entry(t: int, event: dict, data: dict) -> dict:
    return {"time": iso(t), "event": event, "data": data}


def _act(subject: str, action) -> dict:
    """The event of an act; action in the JSON form of a trace (written_action), a
    copy of which the entry gets."""
    return {"kind": "act", "subject": subject,
            "action": action if isinstance(action, str) else json.loads(json.dumps(action)),
            "polarity": "must_not"}


def decide(factors: dict, spec_path: str, activation_record: dict, history: list,
           store: dict, answers: dict, subject: str, action: str, h: Decimal, args=None,
           hidden=None):
    """The trace for the decision on the action of subject at the host clock h.

    history: the executed actions, each {"subject", "action", "decided": exact
    host clock of its decision, "executed": exact time of its execution,
    "data": the data of its tick entry} and, when the host keeps it (settle),
    "placed": the time of the tick of its decision in the trace written for it,
    and, for an action that the host declares with arguments, "args": its
    arguments as values of the trace. A record of an action that the
    specification does not name (named) and that the host keeps all the same,
    an effect that its configuration maps for instance, has "tick_only": true:
    its act is written as a tick with the same time and the same data, and
    neither unnamed_records nor history_arguments reads it; the key changes
    nothing for a record of an action that the specification names.

    args: the arguments of the action, values of the host (arguments), for an
    action that the host declares with arguments; None otherwise. The act of
    the decision and the acts of the history are written with their arguments,
    in the trace and in the exact model. A name among the arguments of the action
    that the specification does not declare (declares) does not hold it: the trace
    is written, and triel check --last answers NO DECISION, exit code 5.

    A hidden character (hidden_fault of triel_to_core.py) in a string that the
    specification reads (the key "read" of the factors; a dict without it is not
    checked): a factor whose value the host gives with one at a path that is
    read, and a factor with MAX_AGE whose last accepted reading was accepted
    without its value for one (accept), whatever the time of the decision, are
    left out of the data, whole; the action is held, "factor PATH has the hidden
    character ...", when a condition of its monitors reads the factor, any field
    of it, also by DEFAULT or PRESENT: a value that is not known is not an absent
    one. An action that reads only the arrivals of the factor is not held: the
    arrive entry of such a reading stands in the trace, without the factor. A
    String argument with one is refused (arguments).

    hidden: None, or a list, for an effect that has happened, which the host
    records whatever the decision (record_effect of hosts/claude-code/gate.py).
    With a list, the reasons of a hidden character in a factor and in the
    arguments of the action go into that list, not among the reasons: the
    effect is recorded, and the factor is left out of its data. When only such
    reasons refuse its arguments, no trace may have them: decide returns no
    trace and no reason, and the history then holds every action
    (history_arguments). So does the reason of a record of the history with a
    name that the specification does not declare (history_arguments): it holds
    every action, and an effect that has happened must still enter the history,
    so the reason goes into the list, and decide returns no trace and no reason,
    with the store and the data of any effect. Such an effect is recorded and not
    checked: without a trace, gate.py reports no breach for it. Any other reason
    is returned as before, beside them, also that of a later record of the
    history.

    Returns (trace or None, store, reasons, data): the trace is None whenever
    there is a reason to hold the action; the store is to be kept in either
    case; data is the data of the tick entry of the decision, without a factor
    under ON_STALE BLOCK whose reading is stale by the exact times. The action is
    held:
      - for factors that do not keep the monitors and the derived factors in the
        form that spec_factors writes (form_reasons): the specification is read
        again;
      - on inputs out of the contract of decide (out_of_contract): a host clock
        earlier than the activation, a record decided before the activation,
        and, for a specification with a block DERIVED, a record decided or
        executed later than the host clock;
      - for a record whose "placed" is not the time of a tick that its trace
        could have (placed_entries);
      - when no trace that place tries gives the monitors of the action what the
        exact times give them (place): every relevant derived factor its value
        by the exact times, and every factor they read under ON_STALE BLOCK that
        is fresh by the exact times a fresh reading;
      - on a history out of turn (out_of_turn): the host did not decide one
        action at a time;
      - for a time or a number with more digits than EXACT computes exactly;
      - for a host clock, a time of the activation record, of a record of the
        history or of a reading of the store that a trace cannot print, and for
        a host clock that is neither a Decimal nor an int of seconds
        (unprintable): the answers are then not read, the store is returned as
        it was given and the data are {};
      - for the reasons of the declaration of the host (declaration), on
        arguments that are not those of the declaration (arguments: another
        number, a value of another type, a float, a string not in NFC, none for
        a declared action, some for another action), on a history that does
        not say which action was executed, or that has an argument that is a name
        the specification does not declare (history_arguments), and on a record
        of the history whose subject and action the specification does not
        name and that has no "tick_only" (unnamed_records: triel check refuses a
        trace with its act); no trace is then tried;
      - on a store whose readings of a factor are not in the order of their
        times, or that has two of them with one time and different values
        (store_order), read as it was given, before the new answers;
    and for the reasons of unwritten, check_names, accept and state_data."""
    form = form_reasons(factors, subject, action)
    times = unprintable(h, activation_record, history, store)
    if times or form and (not isinstance(factors, dict) or not factors or
                          not all(isinstance(f, dict) for f in factors.values())):
        # not a dict of factors, or a time that a trace cannot print: nothing more is read
        return None, store, form + times, {}
    h = _clock(h)
    if form:
        # nothing of the monitors, of the derived factors and of the declaration is read
        factors = {n: {k: v for k, v in f.items()
                       if k not in ("monitors", "derived", "declared", "named", "read", "subjects")}
                   for n, f in factors.items()}
    reasons = form + declaration(factors) + unwritten(factors)
    values, given = (None, []) if form else _arguments(factors, subject, action, args)
    which = [r for r, _ in given]
    untold = False  # the arguments of an effect, or of the history, that no trace may have (hidden)
    if hidden is not None and given and all(fault for _, fault in given):
        hidden += which
        which, untold = [], True
    undeclared = None if hidden is None else []
    which += [] if form else (history_arguments(factors, history, undeclared)
                              + unnamed_records(factors, history))
    if undeclared:  # a name of the history that is not declared, for an effect that has happened
        hidden += undeclared
        untold = True
    reasons += which + store_order(factors, store)
    conditions = None if form or which else monitor_conditions(factors, subject, action)
    check_names(factors, answers, reasons)
    store, more = accept(factors, store, answers, h)
    reasons += more
    faults = {}
    data = state_data(factors, store, answers, h, reasons, faults)
    read = set() if conditions is None else names_read(conditions)
    (reasons if hidden is None else hidden).extend(f"factor {w}" for n, w in faults.items() if n in read)
    entries = None
    try:
        # A reading under ON_STALE BLOCK that is stale by the exact times is absent, as
        # it is for the monitor.
        for name, f in factors.items():
            r = latest(store, name, h) if f["stale"] == "block" else None
            if r is not None and EXACT.subtract(h, r[0]) > f["max_age"]:
                data.pop(name, None)
        contract = out_of_contract(history, activation_record, h, derived(factors) is not None)
        reasons += contract
        if conditions is not None and not contract and not untold:
            entries, held = place(factors, activation_record, history, store, h, subject, action,
                                  data, conditions, values)
            reasons += held
    except Inexact:
        entries = None
        reasons.append(INEXACT)
    # A history out of turn: the host did not decide one action at a time.
    reasons += out_of_turn(history)
    if reasons or untold:
        return None, store, reasons, data
    return ({"scenario": "host", "spec": spec_path, "entries": [_json_entry(x) for x in entries]},
            store, [], data)


# --- One action at a time ---------------------------------------------------

def decision_order(history: list) -> list:
    """The places of the records of the history in the order of the decisions:
    by the exact time of the decision, then by the time of execution,
    max(decided, executed), then by the place in the list."""
    def key(k):
        decided = Decimal(history[k]["decided"])
        return decided, max(decided, Decimal(history[k]["executed"])), k
    return sorted(range(len(history)), key=key)


def out_of_turn(history: list) -> list:
    """The reason to hold the action when the history shows that the host did
    not decide one action at a time: in the order of the decisions (by the
    exact time of the decision, then by the time of execution, then by the
    place in the list), an action executed after a later action was decided.
    The time of execution is max(decided, executed), as in the trace. One
    reason, for the first such pair, or none; whether there is one does not
    depend on the order of the list."""
    done = None  # (the latest time of execution so far, its record)
    for k in decision_order(history):
        d = Decimal(history[k]["decided"])
        e = max(d, Decimal(history[k]["executed"]))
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
                store: dict, answers: dict, subject: str, action: str, h: Decimal, args=None):
    """decide, held while an allowed action waits for its outcome, and while
    the host clock h is earlier than the execution of an action of the history
    (a source ahead of the host clock, or the clock gone back): an action
    decided then would put the history out of turn. Returns (ticket or None,
    store, reasons): the ticket, {"trace", "subject", "action", "decided",
    "data", "turn", "placed"}, goes to admit; "placed" is the time of the tick
    of the decision in its trace, the time of its last entry, which settle
    writes into the record of the history; the store is to be kept in either
    case. args are the arguments of the action, as decide takes them; the ticket
    of an action with arguments has them under "args", as values of the trace,
    and so have the record of the action that waits (admit) and its record in
    the history (settle). For a host clock or a recorded time that a trace
    cannot print, the reasons are those of decide (unprintable), after the one
    of an action that waits, and the times of the history are not compared with
    the clock."""
    times = unprintable(h, activation_record, history, store)
    h = h if times else _clock(h)
    trace, store, reasons, data = decide(factors, spec_path, activation_record, history, store,
                                         answers, subject, action, h, args)
    early = [] if times else [
        f"the host clock is earlier than the execution of record {k} ({x['subject']} "
        f"{x['action']}): decide again later"
        for k, x in enumerate(history) if max(Decimal(x["decided"]), Decimal(x["executed"])) > h]
    reasons = waiting(seq) + early[:1] + reasons
    if reasons:
        return None, store, reasons
    ticket = {"trace": trace, "subject": subject, "action": action, "decided": exact(h),
              "data": data, "turn": seq.get("turn", 0), "placed": trace["entries"][-1]["time"]}
    act = trace["entries"][-1]["event"]["action"]
    if isinstance(act, dict):
        ticket["args"] = json.loads(json.dumps(act["args"]))
    return ticket, store, []


def admit(seq: dict, ticket: dict, code, out: str, err: str, pair, timeout_seconds):
    """The reasons to hold the action of the ticket after triel check (those of
    judge), and the record of the sequence: when there is no reason, the action
    waits for its outcome, and every later action is held until the host
    settles it; the host saves the seq returned before the action goes. The
    action that waits keeps the "placed" of its ticket, when the ticket has
    one, and its "args", when it has them. A ticket decided before the outcome
    of an earlier action was settled is held: its trace did not have that
    action. Returns (reasons, seq)."""
    reasons = waiting(seq)
    if ticket["turn"] != seq.get("turn", 0):
        reasons.append("the ticket was decided before the outcome of an earlier action was settled: "
                       "decide again")
    reasons += judge(code, out, err, ticket["trace"], pair, timeout_seconds)
    if reasons:
        return reasons, seq
    pending = {"subject": ticket["subject"], "action": ticket["action"],
               "decided": ticket["decided"], "data": ticket["data"]}
    if "placed" in ticket:
        pending["placed"] = ticket["placed"]
    if "args" in ticket:
        pending["args"] = ticket["args"]
    return [], {"pending": pending, "turn": seq.get("turn", 0)}


def settle(seq: dict, history: list, ticket: dict, executed):
    """The outcome of the allowed action that waits, the action of ticket:
    executed is the time of its execution, or None when the host knows that it
    was not executed; while the outcome is unknown the host does not call
    settle, and every action stays held. Returns (seq, history), which the host
    keeps together: an executed action enters the history, with the "placed"
    that admit kept for it (the time of the tick of its decision in the trace
    written for it, where decide writes its tick and its act in every later
    trace) and its "args", one not executed never does. HostError when no action
    waits for its outcome, when ticket is not the ticket of the action that
    waits (an outcome given twice, or late; the arguments are compared too), or
    when executed is not a time."""
    p = seq.get("pending")
    if p is None:
        raise HostError("no allowed action waits for its outcome")
    if (ticket["turn"], ticket["subject"], ticket["action"], ticket["decided"], ticket.get("args")) != \
            (seq.get("turn", 0), p["subject"], p["action"], p["decided"], p.get("args")):
        raise HostError("the outcome is not of the action that waits")
    history = list(history)
    if executed is not None:
        try:
            e = seconds(executed)
        except ValueError as err:
            raise HostError(f"the time of execution: {err}") from None
        record = {"subject": p["subject"], "action": p["action"], "decided": p["decided"],
                  "executed": exact(e), "data": p["data"]}
        if "placed" in p:
            record["placed"] = p["placed"]
        if "args" in p:
            record["args"] = p["args"]
        history.append(record)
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
    composite_prohibitions of pair are empty; for an action with arguments, the
    next paragraph says which monitors and which composite terms count instead.
    Only then may the action go on (evaluator/README.md, "Calling from a host").

    An action with arguments: when the action of the last entry of the trace
    has arguments, pair is the element of triel_to_core.py --actions --values
    for its subject and its name, and the monitors that the LAST line must name
    are, among the monitors of pair, exactly those whose action (monitor_values)
    is that action for the evaluator (same_action). A monitor of the same name
    with other values in the same places is the monitor of another action and
    does not hold this one; a monitor that names the action without arguments,
    with another number of arguments or with an argument of another kind
    (same_shape) holds it, as "arguments not matched": it is the monitor of an
    action that a host that writes these arguments never writes. An element
    without monitor_values holds the action: the monitors that decide it are not
    known. A composite term of composite_prohibitions holds the action only
    when one of the actions of its list in composite_values is that action
    (same_action), or names it with another shape, or cannot be read; an
    element without composite_values (the output of --actions) holds it by
    every such term, as for an action without arguments, for which nothing of
    monitor_values and composite_values is read."""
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
    # The action of the last entry: with arguments, the monitors that decide it
    # are those of the same action; without, every monitor of pair, as before.
    end = trace["entries"][-1] if trace["entries"] else None
    event = end.get("event") if isinstance(end, dict) else None
    act = event.get("action") if isinstance(event, dict) else None
    expected, unmatched, unread = monitors, [], []
    if isinstance(act, dict):
        values = pair.get("monitor_values") if pair else {}
        if pair and (pair["subject"] != event.get("subject") or pair["action"] != act.get("name")):
            unread.append(f"the element of --actions is for {pair['subject']} {pair['action']}, not for "
                          f"the action of the trace, {event.get('subject')} {action_text(act)}")
            expected = []
        elif not isinstance(values, dict) or any(str(i) not in values for i in monitors):
            unread.append("the action has arguments, and the element of --actions has no monitor_values "
                          "(triel_to_core.py --actions --values): the monitors that decide it are not "
                          "known")
            expected = []
        else:
            expected = [i for i in monitors if same_action(values[str(i)], act)]
            unmatched = [i for i in monitors if i not in expected and not same_shape(values[str(i)], act)]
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
            if i in unmatched or (i in expected and i not in terms and not isinstance(act, dict)):
                reasons.append(f"monitor TERM {i} did not decide on the action: arguments not "
                               f"matched (its action is {pair['monitor_actions'][str(i)]})")
            elif i in expected and i not in terms:
                reasons.append(f"monitor TERM {i} did not decide on the action, and its action, "
                               f"{pair['monitor_actions'][str(i)]}, is the action of the trace")
        extra = sorted(t for t in terms if t not in expected)
        if extra:
            reasons.append(f"the LAST line names TERM {extra}, which --actions does not give "
                           "for this action")
    reasons += unread
    if pair and pair["composite_prohibitions"]:
        held = list(pair["composite_prohibitions"])
        if isinstance(act, dict) and not unread and "composite_values" in pair:
            held = [k for k in held if _composite_holds(pair["composite_values"], k, act)]
        if held:
            reasons.append("the action is named in a prohibition inside the composite term "
                           + ", ".join(f"TERM {k}" for k in held)
                           + ", which no monitor decides")
    return reasons


def _composite_holds(values, k, act) -> bool:
    """Whether the composite term k holds act, an action with arguments in the
    JSON form of a trace: values is the composite_values of the element of
    --actions --values; the term holds the action when one of the actions of its
    list is act (same_action) or names it with another shape (same_shape), and
    when its list cannot be read (missing, empty, or not a list of actions of
    the name of act)."""
    vs = values.get(str(k)) if isinstance(values, dict) else None
    if not isinstance(vs, list) or not vs:
        return True
    name = act.get("name")
    for v in vs:
        p = _parts(v)
        if p is None or p[0] != name or same_action(v, act) or not same_shape(v, act):
            return True
    return False
