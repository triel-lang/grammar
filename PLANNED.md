# Planned for version 2.6: sums and counts over a window, periods that start with an event

This is a design that the maintainers have decided on and not yet implemented. Nothing in the grammar, the translator or the evaluator of version 2.5.1 changes because of it. It will be implemented in version 2.6, together with its proofs in the formal core. Comments are welcome as issues.

## What it adds

Two kinds of limit that a host computes today and passes in as a factor:

- a sum or a count over a window of time, such as "at most EUR 1,000 of payments in any 24 hours" or "at most one trade a day";
- a period that starts with an event, such as "a cooling-off period of 14 days after each change of the beneficiary" or "the rule applies for 90 days after the basis ends".

Both are to be derived factors: factors declared in `FACTORS` whose value at an entry is computed from the trace up to that entry. Conditions read a derived factor as they read any other factor, so the conditions of the formal core still compare values and do not compute them. The syntax is not fixed yet.

## Sums and counts over a window

**The window.** For an entry j, the window of length W holds the entries i ≤ j whose event is a given action of a given subject, or the arrival of a given factor, and whose time is at most W seconds before the time of j. The boundary is included, as for `MAX_AGE`, where an age equal to the bound is still fresh. The window ends at the current entry and reads only times and events, never data.

**SUM.** The sum of the values that a numeric factor has in the state of each entry of the window, each read in the state of its own entry, so that the sum of past actions does not depend on data that arrives later. Sums are exact, as all numbers of TRIEL are. The sum of an empty window is 0.

**Summands without a value.** If one summand is absent or not a number, the sum has no value, and a condition that compares it is undefined. A monitor that enforces a prohibition with that condition blocks the action, and the action is not a breach, as for any undefined condition of a prohibition (`TECHNICAL_REPORT.md` §2.9). We chose this strict rule because summands may be negative (refunds, corrections): an absent summand then allows any total, and no defined answer of a comparison with the sum is right for every completion of the missing data. A sum that has a value is the sum for every completion.

**CNT.** The number of entries of the window. It reads only times and events, so it always has a value.

**The sum with the checked action.** The condition of a prohibition is read in the state of the entry before the action (`TECHNICAL_REPORT.md` §2.5), and the window that ends there does not contain the action. A sum of past actions therefore lets through the payment that crosses the limit. For limits there will be a second form, the sum of the window together with the amount of the action being checked. An action allowed by the monitor of a prohibition whose condition is `limit < total`, with that form as `total`, then leaves the sum of its window at most the limit. This holds when the host records an entry just before each action, with the time and the data of the action, as `parser/triel_host.py` does.

**Calendar days.** A second kind of window will count the entries of the same calendar day in UTC, or in a time zone with a constant offset. For amounts that are not negative it is the weaker limit, since its window is part of the sliding one: under a daily limit of 0.02 on the sum with the checked action, of two payments of 0.02 at 23:59:59 and 00:00:01 the sliding window blocks the second, and the calendar day allows it. Days with a change of clock time, and months, are not modelled (`TECHNICAL_REPORT.md` §2.6, "What this does not yet cover").

## Periods that start with an event

A derived Boolean factor tells whether an entry lies within k seconds of the first event E after the last reset event R, or of the first E if there is no R. A later E does not extend the period, and once the period is over it stays over until the next R; the next period starts with the first E after that R. An entry whose event is both R and E is a reset, and its E does not start the period. A reset is an event: a factor that changes its value does not by itself start a new period. A period renewed by every event, such as a cooling-off period that starts again with every change, is a count over a window: the period is on while the window of the last k seconds holds such an event. The deadline of an obligation still counts from the activation or from `FROM` (`TECHNICAL_REPORT.md` §2.6).

## Known limits

- One summand without a value leaves the whole window without a sum. A condition that orders that sum against a limit is then undefined, so its monitor blocks the action, as long as that entry is in the window.
- When the missing summands are known to be non-negative and the known part already exceeds the limit, the limit is exceeded for every completion, but the strict sum has no value: the condition is undefined, the action is not a breach, and no handler runs. Bounds on the missing summands would give an interval that records such a breach; this is not part of version 2.6.
- The monitor of the formal core (`monitor_decisions`, and `enforce`, which replaces the actions it blocks by clock ticks) decides every action on the trace as given, where an action it blocked earlier is still an action in the window. After the first blocked action of a window it can block actions that would be within the limit once the blocked one is left out. A host that records executed actions only, as `parser/triel_host.py` does, checks each action on a trace without the blocked ones.
- Calendar months are not modelled: "3 months" is written as a number of days, and the specification should say which.

## What does not change

The definitions and theorems of `formal/core` about conditions, verdicts and the monitor stay as they are. A derived factor is computed before the conditions are read, so the theorems on the finality of the verdicts of prohibitions and of the decisions of the monitor are expected to carry over to conditions that read it, and so are those on their monotonicity in the data, for conditions without `PRESENT` and `DEFAULT`. This, the same for the other places where a condition is read, and the theorems on the evaluator (`run_final`, `run_data_mono`) for an evaluator that computes derived factors are to be proved in version 2.6.

## Under study: statuses of facts

This part is not decided; it is listed so that comments can come early. Today a condition sees one status of a factor, its freshness under `MAX_AGE … ON_STALE BLOCK`, and the host keeps others outside the language, such as whether the outcome of an allowed action is known. The standards around agents use more: whether a receipt of an executed action has arrived, a result of a check that is permitted, not permitted or indeterminate, a grant that has expired. The idea under study is to give a factor a status beside its value: conditions can read it, and only named events change it, so that a change of a value never changes a status by itself, and the reverse. Two requirements come first. Every specification of version 2.5.1 keeps its meaning: a condition that reads no status gives the same answer as today, whatever the statuses. And reading a condition changes nothing, so the order of its parts does not matter. The first is now proved in Isabelle for the value of a condition, the verdict of a prohibition and the decision of the monitor, and the second for the two parts of a conjunction, in a model of conditions with status atoms built on the formal core ([`formal/status`](formal/status/README.md)); the core itself does not change. For the evaluator and for specifications as written, both are still to be proved. A condition without status atoms gets the same value, the same verdict of a prohibition and the same decision of the monitor as in the core, whatever the statuses (`status_free_conservative`, `xverdict_conservative`, `xblocks_conservative`). Values and statuses are two variables: commands on the statuses do not change the value of a condition without status atoms, commands without a part on the statuses do not change a status (`exec_factorizes`, `status_free_ignores_status_cmds`, `value_cmds_keep_status`), and the order of the two parts of a conjunction does not matter (`pure_and_commutes`); a command or a reading with a side effect can break each of these (`side_effect_breaks_status_free`, `side_effect_changes_status_formula`, `side_effect_breaks_commutativity`). The same theories show what each reading of a status that is not yet known gives, for conditions without `PRESENT` and `DEFAULT`: read as undefined, an action that the monitor allowed stays allowed when values arrive and statuses become known, and on a well-formed trace a breach stays a breach and is found no later (`allowed_b_stays_allowed`, `breach_b_not_later`); read as false, an allowed action can become blocked (`total_atom_allowed_can_flip`). Freshness under `MAX_AGE … ON_STALE BLOCK` can be read as such a status already: `ON_STALE BLOCK` reads a value through it (`blockp_is_read_through`), and it depends on the times and the events of the trace, never on a value (`fstat_reads_only_times_events`), although it also changes as time passes, at an entry that is not an arrival. Not decided yet: the construct of the language, which statuses it has and which events set them; nothing in the grammar, the translator or the evaluator changes yet.

## Under study: a missing value in a prohibition

A specification can guard a prohibition with `NOT PRESENT(x) OR …` so that the action is blocked while `x` is missing. The guard is not needed for that when the rest of the condition is undefined without `x`, since an undefined condition already blocks, and it changes the verdict: an action taken without the value is recorded as a breach (`.agents/skills/triel/SKILL.md`, part 4). Whether the language or the translator should warn about this form is under study.

## Under study: hidden characters in data

The translator rejects a hidden character in the text of a specification, as itself or as an escape in a string of a condition, of an action argument or of `DATETIME` (`formal/core/CORE.md`, section 10.6, further rejections). Hidden characters in the data of a trace are not checked yet: a string argument of an action given by the host, or a string value of a factor, may hold U+202E or U+200B, and a value that looks like one that a specification names then does not match it. The decision belongs to version 2.6, together with the normalisation of strings (NFC), by which two strings that differ only in their normalisation would be equal, and with strings that need U+200C or U+200D (ZERO WIDTH NON-JOINER and ZERO WIDTH JOINER), as words of Persian and of the scripts of India do, which the translator now rejects even as a `\u` escape.

## Also planned

A JSON Schema of the trace and of the report of `triel check`, with a version number of the format, is planned for version 2.6 at the latest.

From version 2.6, the wheel `triel` and the image of the artifact are to be built with attestations of their provenance by GitHub (SLSA Build Level 2), which `gh attestation verify` checks.
