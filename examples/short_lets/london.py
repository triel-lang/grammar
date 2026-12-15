"""Scenarios for examples/short_lets/london_short_lets.triel, with the outcome written
for every night (the rules in words, and when the outcomes were written: README.md of
this folder).

Every entry of a scenario is (TIME, KIND, FACTS, OUTCOME): the time of the night in
UTC (the check-in, at 16:00 UTC all year), KIND the argument of let_night (1, a night
of short use; 2, a night of a stay of 90 consecutive nights or more), FACTS the
changes from the base facts LBASE (None: the fact is left out of the entry), and
OUTCOME one of ALLOW, BLOCK (held: the night is not let and does not enter the
trace), FORCED (let in spite of a hold: it stays in the trace and must be blocked)
and UNGOVERNED (no monitor names the night). checks.py writes the traces and
compares the reports with the outcomes; importing this script runs nothing.

    python3 examples/short_lets/london.py      (from the root of the repository)"""
import sys

import checks

SPEC = "examples/short_lets/london_short_lets.triel"
LBASE = {"council_tax_liable": "(bool true)", "direction_25b": "(bool false)",
         "planning_permission": "(bool false)"}
CITY = {"folder": "london", "spec": SPEC, "base": LBASE, "kinds": (1, 2), "prohibitions": (1, 3, 5),
        "act": lambda kind: f"(let_night (int {kind}))"}


def nights(start, k, kind=1, exp="ALLOW", facts=None, last_exp=None):
    """k consecutive nights from the date start, at 16:00 UTC; the last one may get
    another outcome."""
    return checks.nights(start, k, kind, "16:00:00", exp, facts, last_exp)


S = {}


def sc(name, entries, note, breach=False, gap=None):
    S[name] = {"entries": entries, "note": note, "breach": breach, "gap": gap}


# The 19 scenarios of 11 December 2026 (twelve of them here), with their outcomes
# written before their first run; a night of KIND 2 is UNGOVERNED, a correction made
# after that run (README.md, "How the outcomes were written").
sc("l_happy", nights("2027-03-01", 3), "three short nights")
sc("l_limit_90", nights("2027-01-10", 91, last_exp="BLOCK"), "90 short nights go, the 91st is held")
sc("l_long_stay_after_limit", nights("2027-01-10", 90) + nights("2027-05-01", 5, kind=2, exp="UNGOVERNED"),
   "after 90 short nights, the nights of a stay of 90 nights or more go: not short use")
sc("l_permission", nights("2027-01-10", 90) + nights("2027-05-01", 2, facts={"planning_permission": "(bool true)"}),
   "with planning permission the 91st and 92nd nights go")
sc("l_no_council_tax", nights("2027-03-01", 1, exp="BLOCK", facts={"council_tax_liable": "(bool false)"}),
   "the person letting is not liable to council tax: held")
sc("l_council_tax_unknown", nights("2027-03-01", 1, exp="BLOCK", facts={"council_tax_liable": None}),
   "no fact on council tax: unknown, held")
sc("l_direction_25b", nights("2027-03-01", 1, exp="BLOCK", facts={"direction_25b": "(bool true)"}),
   "a direction under section 25B: held")
sc("l_new_year", nights("2027-10-02", 90) + nights("2027-12-31", 2, last_exp="ALLOW", exp="BLOCK"),
   "90 short nights up to 30 December; one booking over New Year: the night of 31 December is the 91st of 2027 and is held, the night of 1 January 2028 is the first of 2028 and goes")
sc("l_cancelled", nights("2027-01-10", 85) + nights("2027-06-01", 5) + nights("2027-07-01", 1, exp="BLOCK"),
   "a booking of 10 nights in April was cancelled: no nights were let, so 85 + 5 = 90 and the next is held")
sc("l_two_platforms", nights("2027-01-10", 45, facts={"platform": '(str "A")'})
   + nights("2027-03-01", 45, facts={"platform": '(str "B")'})
   + nights("2027-05-01", 1, exp="BLOCK", facts={"platform": '(str "A")'}),
   "45 nights on platform A and 45 on B: the 91st, on A, is held")
sc("l_leap_year_gap", nights("2028-10-02", 90) + nights("2028-12-31", 1, exp="ALLOW"),
   "2028 is a leap year: by the law the night of 31 December 2028 is the 91st of 2028 and should be held; the window of 365 days started a new period on 31 December 2028, so it goes (a named gap)",
   gap="law: BLOCK, specification: ALLOW")
sc("l_forced", nights("2027-01-10", 90) + nights("2027-05-01", 1, exp="FORCED"),
   "the host lets a 91st short night in spite of the hold: a breach, the owner is notified", breach=True)

# Written in the task of stage 2.6u, before any run.
sc("l_forced_council_tax_unknown", nights("2027-03-01", 1, exp="FORCED", facts={"council_tax_liable": None}),
   "the host lets a short night with no fact on council tax in spite of the hold: held, but the condition is unknown, so no breach")

# The probe of run.py --probe: the evaluator allows this night, and the outcome
# written for it is BLOCK, so the script must fail on it.
PROBE = {"probe_written_block": {
    "entries": nights("2027-03-01", 1, exp="BLOCK"),
    "note": "a probe: written BLOCK for a short night that the evaluator allows",
    "breach": False, "gap": None}}

if __name__ == "__main__":
    sys.exit(checks.main(CITY, S, PROBE))
