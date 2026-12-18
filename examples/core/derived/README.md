# Cases of the evaluator with derived factors

A derived factor is a name whose value at an entry is computed from the trace up to that entry: a sum or a count over a window, whether an event happened within k seconds, a period that starts with an event ([`formal/core/CORE.md`](../../../formal/core/CORE.md), section 12; [`PLANNED.md`](../../../PLANNED.md)). The evaluator computes them: its input may carry a table of derived factors, a list `(derived …)` after the factors, and the exported function `run_xe` gives every name of the table its value and removes whatever the trace sends under it. A specification declares derived factors in a block `DERIVED` (version 2.6, in development; [`formal/core/CORE.md`](../../../formal/core/CORE.md) 10.6, rule 14). A case here is an input of the evaluator, written in its format ([`evaluator/Main.hs`](../../../evaluator/Main.hs)), and, where the language can write it, the same case as a specification and a scenario.

- `NAME.in` is the input: the specification in the form the translator writes, with its list `(derived …)`, and the trace, times in seconds since 1970-01-01T00:00:00Z. Its comments give the derivation of the report by hand, entry by entry.
- `NAME.expected` is the report that the evaluator must print, exactly. A case whose name ends in `_last` is run with `--last`.
- `NAME.err`, for an input that the evaluator must reject: it must exit with 1, print nothing on standard output, and its message on standard error must start with the first line of this file.
- `NAME.triel` and `NAME.scn`, the same case written in the language: the specification, with its block `DERIVED`, and the scenario with the trace of `NAME.in`. `parser/triel_eval.py NAME.scn` must print a `SPEC` line and then the lines of `NAME.expected`, apart from `METADATA` lines and the line of a placeholder invariant that the grammar requires, and the list `(derived …)`, the terms and the trace it gives the evaluator must be those of `NAME.in`, token by token; the factors are not compared. Where `NAME.in` declares no factor but the derived name, the specification declares one placeholder factor, since the grammar needs one. Three specifications are rejected by the translator, each with the reason `run.py` names: `error_calendar_period`, `error_repeated_name` and `limit_stale_amount` (a summand under `MAX_AGE`); for them the scenario is only what `triel_eval.py` needs to print the rejection. The other cases of `error_*` are inputs that the grammar cannot write (a negative duration, a name of two parts, another kind, window or event, a list out of order).

The table below lists every case; `run.py` fails if a case is missing from it or from the folder.

Run them from the root of the repository, after building the evaluator:

```bash
python3 examples/core/derived/run.py [--evaluator PATH]
```

CI runs them in the job `check-conformance` of `.github/workflows/evaluator.yml`, and `artifact/run.sh` in its step `12-conformance`.

## Cases

| Case | What it shows |
|---|---|
| `limit_day_total` | a limit of 0.02 a day on the total with the candidate (`tot`): three payments of 0.01, the third blocked and a breach |
| `limit_sent_total` | the same, with values that the host sends under the derived name: removed, not read, not type-checked |
| `limit_unknown_amount` | an amount that is not recorded: the total has no value, the monitor blocks, and it is not a breach |
| `limit_stale_amount` | the amount under `MAX_AGE` with `ON_STALE BLOCK`: a stale summand or candidate leaves the total without a value |
| `limit_midnight_sliding` | two payments two seconds apart on the two sides of midnight: the sliding day blocks the second |
| `limit_midnight_calendar` | the same trace with the calendar day: both are allowed |
| `count_one_trade` | one trade a day, a count (`cnt`), which has a value at every entry |
| `grace_after_end` | a period of 90 days that starts with the notice of the end of a basis (`since`) |
| `grace_reset` | the same period after a reset by the notice of a restoration |
| `sent_undeclared` | a number, a string and a record sent under a derived name that is not declared: removed |
| `overlap_60s` | overlapping executions of a host that does not follow the contract: no decision blocks while 16 is paid in four seconds under a limit of 10. `triel check` refuses this trace (the entry before an action is itself a payment, so `TOTAL` does not add its amount); its report is that of `parser/triel_eval.py` |
| `sequential_60s` | the same payments by a host that follows the contract: the second is blocked |
| `decided_before_window` | decided before the window, executed inside it: counted (decision 5 of section 12.3) |
| `executed_after_window_inside` | decided at +10 s, executed at +80 s: a decision at +140 s still counts it |
| `executed_after_window_outside` | the same, a decision at +141 s: it has left the window |
| `sum_window` | the sum without the candidate (`sum`), which lets through the payment that crosses the limit |
| `phases` | `recent`, `running` and `over` over the arrivals of an alarm, and `past` over a time factor |
| `transfers` | two names in one table, events that are actions with arguments, and values sent under a derived name |
| `transfers_last` | `transfers` with `--last` |
| `invariants_calendar` | derived names read by invariants, a calendar window with an offset, `running` with 25 seconds |
| `empty_table` | an empty list `(derived)`: the report of the same input without it |
| `error_name_two_parts` | rejected: the name of a derived factor is one name |
| `error_kind` | rejected: a kind that is not one of the eight |
| `error_window` | rejected: a window that is not sliding or calendar |
| `error_event` | rejected: an event that is not an action or an arrival |
| `error_order` | rejected: the list `(derived …)` after the terms |
| `error_repeated_name` | rejected: a derived name given twice |
| `error_calendar_period` | rejected: a calendar period of 0 |
| `error_negative_window` | rejected: a sliding window of -1 seconds |
| `error_negative_seconds` | rejected: a negative number of seconds |

The inputs of nine of the first fifteen cases of the table also declare the derived name as a hidden factor; the other inputs declare it nowhere. The specifications written in the language never declare it, since rule 14 rejects a derived name that is the name of a factor. For `run_xe` this changes nothing, since what is sent under a name of the table is removed before the types are checked (`run_xe_sent_ignored`). A name of the table that is declared as a factor that is not hidden is still a name of the table: its declared type and `MAX_AGE` are not used.

The evaluator rejects a name given twice, a window W < 0, a calendar period below 1 and a number of seconds k below 0. The definitions give these a meaning (a negative window is empty, a period of 0 is one period), but not the one a writer of a table means. A sum over another derived name is accepted: its summand is read in the data, where the names of the table are removed, so it has a value only on an empty window, and a limit on it blocks.

## Where the expected reports come from

All were written by hand from the definitions of section 12 of `CORE.md`; each input carries its derivation in its comments.

- The first fifteen cases of the table come from a study of derived factors of 29 November 2026, which is not part of this repository. In that study the reports agreed with an evaluation in Isabelle of the evaluator with derived factors and with a prototype of this evaluator, and the expected reports of the six cases `sent_undeclared`, `overlap_60s`, `sequential_60s`, `decided_before_window` and `executed_after_window_*` were fixed before anything was computed on them.
- `sum_window`, `phases`, `transfers`, `transfers_last`, `error_name_two_parts`, `error_kind`, `error_window`, `error_event` and `error_order` were fixed, with their sha256, on 8 December 2026 at 15:26 UTC, before the exported evaluator was first run on them; the first run agreed with all nine.
- `invariants_calendar`, `empty_table`, `error_repeated_name`, `error_calendar_period`, `error_negative_window` and `error_negative_seconds` were fixed in the same way between 16:47 and 16:48 UTC. The first run agreed with all but one line: the invariant `count_defined` of `invariants_calendar` had been derived as T, but `ALWAYS` on a finite trace is never T (`always_never_true`, `CORE.md` section 10.1); the evaluator printed U, and the expected report and its derivation were corrected to U.
