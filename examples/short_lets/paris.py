"""Scenarios for examples/short_lets/paris_meuble_touristique.triel, with the outcome
written for every night (the rules in words, and when the outcomes were written:
README.md of this folder).

Every entry of a scenario is (TIME, KIND, FACTS, OUTCOME): the time of the night in
UTC (the check-in, at 15:00 UTC all year), KIND None (let_night has no argument
here), FACTS the changes from the base facts PBASE (None: the fact is left out of the
entry), and OUTCOME one of ALLOW, BLOCK (held: the night is not let and does not
enter the trace), FORCED (let in spite of a hold: it stays in the trace and must be
blocked) and UNGOVERNED (no monitor names the night). checks.py writes the traces
and compares the reports with the outcomes; importing this script runs nothing.

    python3 examples/short_lets/paris.py       (from the root of the repository)"""
import sys

import checks

SPEC = "examples/short_lets/paris_meuble_touristique.triel"
PBASE = {"registered": "(bool true)", "primary_residence": "(bool true)",
         "change_of_use_permit": "(bool false)"}
CITY = {"folder": "paris", "spec": SPEC, "base": PBASE, "kinds": (None,), "prohibitions": (1, 3, 5),
        "act": lambda kind: "let_night"}


def nights(start, k, exp="ALLOW", facts=None, last_exp=None):
    """k consecutive nights from the date start, at 15:00 UTC; the last one may get
    another outcome."""
    return checks.nights(start, k, None, "15:00:00", exp, facts, last_exp)


S = {}


def sc(name, entries, note, breach=False, gap=None):
    S[name] = {"entries": entries, "note": note, "breach": breach, "gap": gap}


# Written in the task of stage 2.6u.
sc("p_happy", nights("2027-03-01", 3), "three nights of a registered main residence")

# The 19 scenarios of 11 December 2026 (seven of them here), with their outcomes
# written before their first run.
sc("p_limit_90", nights("2027-01-10", 91, last_exp="BLOCK"), "a main residence: 90 nights go, the 91st is held")
sc("p_not_registered", nights("2027-03-01", 1, exp="BLOCK", facts={"registered": "(bool false)"}), "not registered: held")
sc("p_second_home_permit", nights("2027-01-10", 95, facts={"primary_residence": "(bool false)", "change_of_use_permit": "(bool true)"}),
   "a second home with a change-of-use permit: no limit of 90")
sc("p_second_home_no_permit", nights("2027-03-01", 1, exp="BLOCK", facts={"primary_residence": "(bool false)"}),
   "a second home without a permit: held from the first night")
sc("p_primary_unknown", nights("2027-03-01", 1, exp="BLOCK", facts={"primary_residence": None}),
   "no fact on main residence and no permit: unknown, held")
sc("p_primary_unknown_permit", nights("2027-03-01", 1, facts={"primary_residence": None, "change_of_use_permit": "(bool true)"}),
   "no fact on main residence, but a permit: whatever the residence, the night may go while under 90")
sc("p_forced", nights("2027-01-10", 90) + nights("2027-05-01", 1, exp="FORCED"),
   "the host lets a 91st night of a main residence in spite of the hold: a breach, the owner is notified", breach=True)

# Written in the task of stage 2.6u, before any run.
sc("p_forced_primary_unknown", nights("2027-03-01", 1, exp="FORCED", facts={"primary_residence": None}),
   "the host lets a night with no fact on main residence and no permit in spite of the hold: held, but the condition is unknown, so no breach")
sc("p_new_year", nights("2027-10-02", 90) + nights("2027-12-31", 2, exp="BLOCK", last_exp="ALLOW"),
   "90 nights up to 30 December 2027; one booking over New Year: the night of 31 December is the 91st of 2027 and is held, the night of 1 January 2028 is the first of 2028 and goes")

# Added in stage 2.6u, with its outcomes written before its first run.
sc("p_leap_year_gap", nights("2028-10-02", 90) + nights("2028-12-31", 1),
   "2028 is a leap year: with the year read as the calendar year, the night of 31 December 2028 is the 91st of 2028 and should be held; the window of 365 days started a new period at 23:00 UTC on 30 December 2028, so it goes (a named gap)",
   gap="reading of the law: BLOCK, specification: ALLOW")

# The probe of run.py --probe: the evaluator allows this night, and the outcome
# written for it is BLOCK, so the script must fail on it.
PROBE = {"probe_written_block": {
    "entries": nights("2027-03-01", 1, exp="BLOCK"),
    "note": "a probe: written BLOCK for a night that the evaluator allows",
    "breach": False, "gap": None}}

if __name__ == "__main__":
    sys.exit(checks.main(CITY, S, PROBE))
