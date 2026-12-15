# Short lets in London and Paris: a worked example

An AI agent lets a flat for its owner on several platforms, and a city caps the number of nights of short lets a year. The host, the system that runs the agent, keeps one trace per flat, with the nights let on every platform. A night is the act `let_night`, which the host writes when it gives the guest access for that night, at the check-in. A night that a monitor blocks is held: it is not let, and it does not enter the trace. The example holds two specifications, one for a flat in London and one for a flat in Paris, and 24 scenarios, each with the outcome written for every night; the section "How the outcomes were written" says when, and names the one correction made after a run.

The example is stylised, and its rules are readings of their sources: the maintainers wrote them on 11 December 2026 from the sources named below, and read these sources again on 14 December 2026 (section "The rules in words").

| File | What it holds |
|---|---|
| [`london_short_lets.triel`](london_short_lets.triel) | London: three prohibitions on a night of short use, `let_night(1)`, each with a notice to the owner on a breach, and the number of nights of short use in the calendar year, a derived factor that the evaluator computes from the trace |
| [`paris_meuble_touristique.triel`](paris_meuble_touristique.triel) | Paris: three prohibitions on a night, `let_night`, each with a notice to the owner on a breach, and the number of nights in the calendar year, a derived factor |
| [`london.py`](london.py), [`paris.py`](paris.py) | the scenarios of each city, 13 and 11, each with the outcome written for every night, and the probe scenario of each |
| [`checks.py`](checks.py) | what the two scripts share: the trace of a scenario, the comparison of its reports with the outcomes written, and the check that every report has the prohibitions of its specification and that each of them holds some night alone |
| [`run.py`](run.py) | runs the two scripts and fails unless every scenario of each is as written |

Run them from the root of the repository, after building the evaluator:

```bash
python3 examples/short_lets/run.py [--evaluator PATH] [--workdir DIR]
```

CI runs them in the job `check-conformance` of `.github/workflows/evaluator.yml`, with the two probes below, and `artifact/run.sh` in its steps `12-conformance` and `14-conformance-self-check`. The 24 scenarios take about one minute on two processors, since `parser/triel_eval.py` translates the specification for each run; `run.py` runs the two scripts at the same time. A script can also be run alone, from the root of the repository: `python3 examples/short_lets/london.py`.

## Who and what

- The agent takes bookings for one flat on several platforms. The host keeps one trace per flat with the nights of every platform, so the nights of all the platforms are counted together.
- A night is the act `let_night`, written when the host gives the guest access for that night, at the check-in. A night belongs to the day of its check-in: the night from 31 December to 1 January is a night of 31 December. A booking that is cancelled gives no access and so no night.
- The times of the trace are in UTC. In the scenarios the check-in is at 16:00 UTC in London and at 15:00 UTC in Paris, all year: times of the trace, not local times.
- For every night that a prohibition names (in London a night of short use, in Paris every night) the monitor of each prohibition answers `ALLOW` or `BLOCK`, and a night that a monitor blocks is held. A night that no prohibition names gets no answer (item 2 of "What the example shows about the language"). A night that the host lets in spite of a hold stays in the trace. When the condition of the prohibition is true for it, it is a breach, and the line of the breach carries `NOTIFY owner`.
- The facts come from the host, never from what the agent says: whether the person letting is liable to council tax, whether the flat is registered, whether it is a main residence, whether there is a permission or a permit.

## The rules in words

The rules below are those of the two specifications. The maintainers wrote them on 11 December 2026 from the sources named with each city: for London from the text of section 44 of the Deregulation Act 2015 and its notes, not from a consolidated text of the Act of 1973; for Paris from the pages of the City of Paris. They read these sources again on 14 December 2026 and checked each rule below against them; what is a reading and not the words of a source is named as a reading. Each rule is kept as the specifications hold it.

### London

Source: section 44 of the Deregulation Act 2015, which inserts sections 25A and 25B into the Greater London Council (General Powers) Act 1973, in its text as enacted on [legislation.gov.uk](https://www.legislation.gov.uk/ukpga/2015/20/section/44/enacted), and its explanatory notes, paragraphs 205 to 213 ([legislation.gov.uk](https://www.legislation.gov.uk/ukpga/2015/20/notes/division/5/46)), both read on 14 December 2026. legislation.gov.uk holds the Act of 1973 (1973 c. xxx) only as enacted, a scanned [PDF](https://www.legislation.gov.uk/ukla/1973/30/pdfs/ukla_19730030_en.pdf), with no consolidated text of its section 25. In that scan, read on 14 December 2026 (printed page 21), section 25(2) sets the bound of a stay at twenty-one consecutive nights; the explanatory notes of 2015 (paragraph 207) give ninety, the bound below, and the act that changed it is not read here. Section 25A(2) adds the nights of a use to those of every earlier use of the flat in the same calendar year, whoever made them (section 25A(4)), and the sum must not exceed ninety. Section 25A(3) asks, for each night of the use, that the person who provided the accommodation, or one of them, was liable to council tax for the flat. Section 25B lets the local planning authority or the Secretary of State direct that section 25A does not apply to a flat or an area.

- A night of short use is a night of a stay of fewer than 90 consecutive nights by the same person, for a consideration: money or money's worth, or the employment of the occupant (paragraph 207 of the notes). The host marks a night as one of short use, `let_night(1)`, or as one of a stay of 90 consecutive nights or more, `let_night(2)`, by the planned length of the stay.
- The facts of the host: `council_tax_liable`, the person letting is liable to council tax for the flat for that night; `direction_25b`, a direction under section 25B applies to the flat or its area, so that the exception does not; `planning_permission`, there is planning permission for the change of use. For every fact, no fact means unknown, not "no". A night is held while the condition of a prohibition is not known to be false. With no fact on planning permission, for instance, the first prohibition holds a night past the limit, and it does not hold a night under the limit, since one of the two parts of its condition is then known to be false. A missing fact alone makes no breach: a night let in spite of a hold is a breach only when the condition of a prohibition is true for it (item 4 of "What the example shows about the language").

Each prohibition holds a night of short use only without planning permission (`l_permission`):

1. when 90 nights of short use have already been let in the calendar year (`l_limit_90`);
2. when the person letting is not liable to council tax for the flat for that night (`l_no_council_tax`), or when it is not known (`l_council_tax_unknown`);
3. under a direction under section 25B (`l_direction_25b`).

The nights of a stay of 90 consecutive nights or more are not counted, since the derived factor counts `let_night(1)` only, and no prohibition governs them, since each names `let_night(1)` only (`l_long_stay_after_limit`): such a stay is not temporary sleeping accommodation by the definition in paragraph 207 of the notes, so sections 25 and 25A do not limit its nights; that no other rule limits them is a reading.

### Paris

Source: the pages of the City of Paris [on furnished tourist lets](https://www.paris.fr/pages/meubles-touristiques-3637) (updated 25 March 2026) and [on the limit of 90 days](https://www.paris.fr/pages/location-limitee-a-90-jours-paris-serre-la-vis-sur-les-meubles-touristiques-29653) (updated 19 December 2024: 90 days from 1 January 2025), on paris.fr, read on 14 December 2026. The first page asks for the registration number in every listing; it defines a main residence as a home occupied at least eight months a year, but for a professional obligation, a reason of health or force majeure, and limits its let to 90 days a year; any other home needs a permit for the change of use, with compensation, from the first day.

- The facts of the host: `registered`, the flat is registered and its number is in the listing; `primary_residence`, the flat is the main residence of the person letting (occupied at least eight months a year, but for the reasons that the City names); `change_of_use_permit`, there is a permit for the change of use. As in London, for every fact no fact means unknown, not "no".

1. No night without registration (`p_not_registered`).
2. A main residence: at most 90 nights in the calendar year (`p_limit_90`, `p_new_year`).
3. Any other home: no night without a change-of-use permit, from the first night (`p_second_home_no_permit`); with one, the limit of 90 does not apply (`p_second_home_permit`), a reading: the page states the limit of 90 days for a main residence only.

Two readings, not the words of the source: "90 jours par an" is read as the calendar year, in Paris time, and as nights let.

## The seven ambiguities and how each was decided

| Question | How it was decided |
|---|---|
| The night from 31 December to 1 January | A night belongs to the day of its check-in, and a booking over New Year is split into its nights: a decision of the example, since section 25A(2) names the calendar year only for the earlier uses. After 90 nights from 2 October 2027, the night of 31 December 2027 is the 91st of 2027 and is held, and the night of 1 January 2028 is the first of 2028 and is let (`l_new_year`, `p_new_year`). |
| A cancelled booking | A cancellation gives no access, so no night: the count is of nights let, not of bookings, and a cancelled booking of 10 nights leaves 85 + 5 = 90 nights, after which the next night is held (`l_cancelled`). Section 25A(2) counts nights of use; that a cancelled booking gives no night of use is a reading. |
| Nights on several platforms | One trace per flat: the nights of every platform add up. After 45 nights on one platform and 45 on another, the 91st is held (`l_two_platforms`). |
| A main residence or not (Paris) | No fact means unknown. Without a permit the night is held (`p_primary_unknown`); with a permit, neither the third rule nor, while the count is under 90, the second one holds it, whatever the answer (`p_primary_unknown_permit`). |
| The host present (London) | Not taken. Neither section 44 of the Deregulation Act 2015 nor its explanatory notes, read on 14 December 2026, names such an exception. |
| A limit that changes on a date (Paris, from 120 to 90 days) | Not modelled: a specification has one limit, 90. Versions of a specification by date would be needed, and they are not in this example. The source of the change is the second page of the City of Paris above. |
| The data of the current month | The decision on a night reads the nights that the host already knows, those of every platform in its trace. In the Union, for a flat in an area whose competent authority has asked for the data, the platforms send the activity data every month, and small or micro platforms at the end of the quarter (Article 9(1) and (2) of [Regulation (EU) 2024/1028](https://eur-lex.europa.eu/legal-content/EN/TXT/?uri=CELEX:32024R1028), which applies from 20 May 2026, read on 14 December 2026). By a reading of these words, the data of a month or a quarter reach the authority after it, so for an authority that checks them the count of a period not yet reported stays unknown. |

## What the example shows about the language

1. **There is no period of a calendar year.** A calendar window `PER p OFFSET o` has periods of one fixed length p, which start at o modulo p (the comment of `parser/triel.lark` on `PER`, and `formal/core/CORE.md`, section 12.1); months are not modelled (`PLANNED.md`), and a duration in months or years is rejected (`formal/core/CORE.md`, section 10.5). London counts its nights in `PER 365 DAYS OFFSET 14 DAYS`, and Paris in `PER 365 DAYS OFFSET 335 HOURS`. In UTC, the periods of London start at 00:00 UTC on 1 January 2027 and on 1 January 2028; those of Paris start at 23:00 UTC on 31 December 2026 and on 31 December 2027, midnight in Paris. These bounds are exact for 2027 and for 1 January 2028. But the period that starts on 1 January 2028, a leap year, ends on 30 December 2028, and the next one starts on 31 December 2028: at 00:00 UTC on 31 December 2028 in London, and at 23:00 UTC on 30 December 2028 in Paris (midnight in Paris on 31 December). By the first rule of London, after 90 nights of short use from 2 October 2028 the night of 31 December 2028 is the 91st of 2028 and should be held; the specification lets it pass, since it is the first night of a new period (`l_leap_year_gap`). With the year of Paris read as the calendar year, the same holds in Paris (`p_leap_year_gap`). The scripts print both with their gap.
   Which bounds the scenarios show: `l_new_year` and `p_new_year` show that a period ends between the nights of 31 December 2027 and 1 January 2028 (at 16:00 UTC in London, at 15:00 UTC in Paris); `l_leap_year_gap` and `p_leap_year_gap` show that the night of 31 December 2028 is not in one period with the 90 nights before it, from 2 October 2028. The exact times of the bounds (00:00 UTC on 1 January 2028 and on 31 December 2028 in London, 23:00 UTC on 31 December 2027 and on 30 December 2028 in Paris), and the bounds of 2027, are computed from the offset only.
2. **A night that no prohibition governs gets no decision.** The prohibitions of London name `let_night(1)`. A night of a long stay, `let_night(2)`, is named by no `MONITOR` line of the report, so the evaluator gives no decision on it, and the scenarios write it `UNGOVERNED` (`l_long_stay_after_limit`). `NO DECISION` is not a permission (`evaluator/README.md`, `.agents/skills/triel/SKILL.md`). The library of a host and the gate of this repository hold an action that no monitor decides. A host that lets a night of a long stay go does so by a rule of its own, outside the specification. The note of `l_long_stay_after_limit`, that these nights "go", means that the law does not limit them.
3. **The kind of a night is the argument of the act**, `let_night(1)` and `let_night(2)`. An argument of an action is a literal or a declared name, the name of a subject or of a factor (`parser/triel_to_core.py`), so `let_night("short")` would also do, while a bare word that is not declared, `let_night(short)`, is rejected as "action argument (undeclared name)". A draft of 11 December 2026 read this as "only a number"; a string literal is accepted too.
4. **An unknown fact holds a night, but it is no breach.** With no fact on council tax in London, or on the main residence in Paris without a permit, the condition of a prohibition is unknown, and the night is held (`l_council_tax_unknown`, `p_primary_unknown`). A night that the host lets all the same is blocked but is no breach, since unknown is not "yes" (`l_forced_council_tax_unknown`, `p_forced_primary_unknown`; `formal/core/CORE.md`, `undefined_guard_blocks_not_breach`). A night let over the limit is a breach, and the owner is notified (`l_forced`, `p_forced`).

## The bounds of the example

- The host decides whether a night is one of short use by the planned length of the stay. A guest who checks in for 100 nights and leaves after 30 has made those nights short after the fact; the specification does not count them again.
- Section 25A(2) counts the nights of a use together with those of the earlier uses of the year. On the words of section 25A(1) and (2), with a stay read as one use, a stay that would take the year past ninety nights is outside the exception as a whole, its first nights included. The specification decides night by night: it lets the nights of such a stay up to the 90th and holds the rest. A host that weighs a booking as a whole needs a rule of its own.
- "90 jours par an" in Paris is read as the calendar year and as nights: an assumption, not the words of the source.
- The times of the trace are in UTC: the check-in at 16:00 UTC in London and at 15:00 UTC in Paris, all year, not a local time. A night is dated by the time of its check-in in the trace, and no check-in of the scenarios is near a bound of a period (00:00 UTC in London, 23:00 UTC in Paris).
- The rules do not check the facts of the host: registration, council tax, the main residence, a permission or a permit. They do not see whether the guest is the same person throughout the stay.

## How the scenarios are checked

- Each scenario is a list of nights `(TIME, KIND, FACTS, OUTCOME)`: TIME in UTC; KIND the argument of `let_night` in London (1 or 2) and `None` in Paris; FACTS the changes from the base facts of the city, a fact given `None` being left out of the entry; and OUTCOME one of `ALLOW`, `BLOCK` (held), `FORCED` (let in spite of a hold) and `UNGOVERNED` (no monitor names the night). The trace begins with the activation at 08:00 UTC of the date of its first night, with the base facts: in London, the person letting liable to council tax, no direction under section 25B and no planning permission; in Paris, a registered main residence without a permit. Every night has a tick of the host with its facts before it.
- A held night is not let and does not enter the trace. So every scenario is checked on its enforced trace, where a held night is left out and a tick stands in its place: every `ALLOW` night must be allowed, every `FORCED` night blocked, and every `UNGOVERNED` night named by no `MONITOR` line. Every held night is checked on the enforced trace up to it, with the night as the last entry, where it must be blocked. Every report must have `ACTIVATION OK`, `BLOCK OK` and `TYPES OK`, and the report of the enforced trace a line with `BREACHED N NOTIFY owner` exactly when the scenario breaches, and no prohibition `BREACHED` when it does not.
- Every prohibition of each specification holds some night alone in the reports of its scenarios: in London `l_limit_90`, `l_no_council_tax` and `l_direction_25b`, in Paris `p_not_registered`, `p_limit_90` and `p_second_home_no_permit`. In a run of all the scenarios (not with `--first` or `--probe`) the scripts fail otherwise (`checks.py`), and they fail too when the prohibitions of a report are not exactly the terms 1, 3 and 5, the three that `london.py` and `paris.py` name.
- Each script prints `PASS` or `FAIL` for every scenario, with the gap of a scenario that has one, then `N/N as expected`, then a `FAIL` line for each thing that the check of the prohibitions finds wrong, and exits with 1 unless all is as written. `run.py` takes a script as expected only if it exits with 0, prints no `FAIL` line and ends with the line for its number of scenarios (13 and 11).
- Two probes show that the comparison of the written outcomes can fail, and CI runs both: with an evaluator that prints nothing (`run.py --first --evaluator /bin/true`) both scripts must fail on their first scenario, `l_happy` and `p_happy`; and with the evaluator, each script must fail on its probe scenario `probe_written_block`, which writes `BLOCK` for a night that the evaluator allows (`run.py --probe`). The probes do not reach the check of the `UNGOVERNED` nights, the breaches, or the check of `checks.py`: for those, CI shows only that the comparison passes, not that it can fail.

## How the outcomes were written

The 19 scenarios of 11 December 2026, 12 of London and 7 of Paris, were written with the outcome of every night before their first run, by a script outside the repository. All 19 came out as written, one of them once the check was corrected after the first run: the nights of a long stay in `l_long_stay_after_limit` were written `ALLOW`, the evaluator gave them no decision, and the check was changed to take no decision as the outcome of such a night (item 2 above). Here these nights are written `UNGOVERNED`, and the scripts check that no monitor names them; nothing else of the 19 changed. `p_happy`, `l_forced_council_tax_unknown`, `p_forced_primary_unknown` and `p_new_year` were written by the maintainers when the example was brought into the repository, the last three before any run, and the maintainers ran them on scripts of their own. `p_leap_year_gap` was added then too, and its outcomes were committed before its first run. The first run of the 24 scenarios in the repository gave every outcome as written.

## Scenarios

| What is checked | Scenarios |
|---|---|
| Three nights with the base facts | `l_happy`, `p_happy` |
| The limit of 90 nights | `l_limit_90`, `p_limit_90` |
| A booking over New Year | `l_new_year`, `p_new_year` |
| A leap year: the gap of the window | `l_leap_year_gap`, `p_leap_year_gap` |
| A long stay after the limit (London) | `l_long_stay_after_limit` |
| Planning permission (London) | `l_permission` |
| Council tax: not liable, not known (London) | `l_no_council_tax`, `l_council_tax_unknown` |
| A direction under section 25B (London) | `l_direction_25b` |
| A cancelled booking | `l_cancelled` |
| Two platforms | `l_two_platforms` |
| Registration (Paris) | `p_not_registered` |
| A second home with and without a permit (Paris) | `p_second_home_permit`, `p_second_home_no_permit` |
| A main residence not known, without and with a permit (Paris) | `p_primary_unknown`, `p_primary_unknown_permit` |
| A night let in spite of a hold: over the limit, a breach; with a fact unknown, no breach | `l_forced`, `p_forced`, `l_forced_council_tax_unknown`, `p_forced_primary_unknown` |
