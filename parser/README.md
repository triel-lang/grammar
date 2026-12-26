# TRIEL reference parser

A reference parser for TRIEL v2.5, built from the published grammar
(`TRIEL-grammar-v2_5-core.ebnf`) using [Lark](https://github.com/lark-parser/lark)
1.3.1 (Earley, dynamic lexer).

## Files

- `triel.lark`: the grammar, a rule-for-rule translation of the EBNF. The two
  are kept in step by hand.
- `triel_parser.py`: parses specifications; with `--check-ambiguity` it also
  reports the ambiguous nodes of each parse tree, and fails when a file has one
  (the derivations are counted in `test_ambiguity.py`).
- `test_parser_cli.py`: the tests of the command line of `triel_parser.py`
  with `--check-ambiguity`, its exit code and its last line when a file has
  more than one parse tree.
- `test_ambiguity.py`: the ambiguity regression tests and the check of the
  LALR(1) table (`TECHNICAL_REPORT.md` §2.12).
- `test_documents.py`: the code blocks marked `triel` of the documents of its
  list `DOCUMENTS`, every grammar excerpt of `TECHNICAL_REPORT.md` and every
  usage example of the grammar file conform to the grammar, and every folder of
  `formal/` is named in `README.md`, `LICENSE.md`, `AGENTS.md` and
  `artifact/ARTIFACT.md`.
- `triel_to_core.py`: the translator to the formal core.
- `hidden_characters.txt`: the table of the hidden characters of Unicode
  15.0.0 that the translator reads, made by `tools/make_hidden_table.py`.
- `triel_eval.py`: the scenario driver of the evaluator.
- `test_triel_to_core.py`: the tests of the translator and of the driver.
- `corpus/`: the corpus of the translator, specifications with the outcome of
  their translation and the exact core term or the classes of the reasons, the
  table of the classes of the reasons, and `measure.py`, which counts what the
  corpus catches (`corpus/README.md`).
- `test_corpus.py`: the check of the corpus against the translator.
- `triel.py`: the command `triel check`, which runs the translator and the
  evaluator on a specification and a trace, a scenario or the same scenario in
  JSON, and prints the report as text or JSON (`evaluator/README.md`); and
  `triel actions`, the output of `triel_to_core.py --actions`, and with
  `--values` that of `--actions --values`.
- `test_triel_check.py`: the tests of `triel check` and `triel actions`, and
  of the reading of a relative spec path in the installed package.
- `triel_host.py`: the trace that a host, the system that runs an agent, builds
  from its own records for `triel check --last` before an action of the agent,
  and `judge`, which reads the answer of `triel check --last --json` (the exit
  code, the standard output and standard error, the trace and the element of
  `--actions` for the subject and the action) and returns the reasons to hold
  the action, an empty list only when the action may go on. `decide_next`,
  `admit` and `settle` decide one action at a time: while an allowed action
  waits for its outcome every action is held, `settle` takes the outcome only
  with the ticket of the action that waits, `admit` holds a ticket decided
  before the outcome of an earlier action was settled, and `decide_next` holds
  while the host clock is earlier than the execution of an action of the
  history; `decide` holds the action on a history out of turn. `decide`
  writes an entry at its exact time rounded down, but for the reading before
  the activation and a record with `placed` (both below), and never earlier
  than the entry before it: every entry stands at the greater of that time and
  the time of the entry before it. It writes the decision at the host clock
  rounded up or down, and holds a decision when neither trace gives a
  derived factor that the monitors of the action read its value by the exact
  times, the one value that it has over every order that the entries at one
  exact time can have (`derived_value`, by `formal/core/CORE.md` 12.1). For a
  specification with a block `DERIVED`, the latest reading before the
  activation of a factor whose arrivals the library writes (a factor under
  `MAX_AGE` with `ON_STALE BLOCK`, or under `ON_STALE USE_LAST` when a derived factor reads
  its arrival) is an arrive entry right after the activation, at the time of
  the activation, unless the factor has a reading stamped at the activation
  itself. The ticket of
  `decide_next` has the second at which the tick of the decision was written
  (`placed`); `settle` writes it into the record of the executed action, and
  in a later trace the tick of a record with `placed` stands at that second
  and its act right after it; an entry whose exact time lies between the
  decision of that record and the second of its tick, when the tick stands at
  the clock rounded up, is then written at the second of that tick.
  `spec_factors` keeps the conditions of the
  monitors with every factor, as `{"actions": [...], "form":
  "triel-host-monitors/1"}`, and `decide` holds every action for a dict that
  does not keep the monitors and the derived factors in the form in which
  `spec_factors` writes them. Times and amounts are computed without rounding
  (1000 significant digits). `decide` holds the inputs out of its contract: a
  host clock earlier than the activation and a record decided before the
  activation, for every specification, and, for a specification with a block
  `DERIVED`, a record decided or executed later than the host clock. `decide`,
  `decide_next` and `activation` hold a host clock or a recorded time that a
  trace cannot print: a time outside the years 1 to 9999, a number that is not
  finite, and a clock that is neither a Decimal nor an int of seconds; and a
  clock or a recorded time with more than 1,000 decimal places. The
  header of the file says what stays open: a host that keeps no `placed`, a
  reading accepted later with a time not later than the decision of a record,
  an action executed in the next period of a calendar window, and a dict of
  factors changed by hand. A host that declares an action
  (`spec_factors(source, declare=[...])`) writes it with its arguments, typed
  by the declaration and never coerced (`decide(..., args=...)`, and `"args"`
  in each record of the history); arguments enumerate, and `judge` matches
  them by `monitor_values` and `composite_values` of `--actions --values`. The
  header says the rule: `same_action`, the types, unknown arguments of the
  history, and a term that names a declared action otherwise.
- `host_cases/`: the cases of `triel_host.py` on derived factors and, in the
  cases `args_*`, on actions with arguments, each a specification, what the
  host knows and the expected decision written by hand, with `run.py`
  (`host_cases/README.md`).
- `test_host.py`: the tests of `triel_host.py` and of `triel_to_core.py --actions`,
  and the run of `host_cases/`.

## What the parser is

- A faithful translation of the EBNF into a runnable grammar, used to check
  that files under `examples/` actually conform to the grammar they're meant
  to demonstrate.
- A diagnostic tool: `--check-ambiguity` reports when the grammar admits more
  than one parse tree for a given input, and then exits with 1. Every example
  and every probe input of `test_ambiguity.py` has exactly one;
  `TECHNICAL_REPORT.md` §2.12 states what this establishes and what it does
  not.
- Not the only reader: `triel_to_core.py`, `triel_eval.py` and `triel.py` take
  no text with two readings. Such a text, for example `alice MUST_NOT pay WHEN
  stop OR IFPRESENT(n) THEN bob MUST ship`, where `IF` and `PRESENT(n)` stand without a space, is a syntax
  error there, with `the text can be read in two ways` after the line and the
  column and exit code 1. This parser, without `--check-ambiguity`, prints `OK`
  for it. A comma directly between a whole number and exactly three digits in a
  list of values, as in `pay(1,500)`, is a syntax error there too: `1,500 can be
  read in two ways: write 1500, or a space after the comma`. The grammar reads
  two values in it, so this parser prints `OK`, also with `--check-ambiguity`.

## What the parser is not

- **Not a compiler.** It checks syntax only. It does not check the
  semantic-analysis rules noted in the grammar's own SEMANTIC RULES section
  (e.g. `QUORUM_THRESHOLD` bounds, `Progress<T>` completion constraints),
  and it does not implement or check anything about the temporal-logic or
  zero-knowledge *semantics* of a specification — those are defined
  separately in `TECHNICAL_REPORT.md` §2.5–§2.9. Trace satisfaction for the
  fragment inside the formal core is computed by the evaluator exported from
  `formal/core` (see below), wherever its answer is definite (a composite term with `UNLESS` can be
  answered `UNKNOWN`), and the semantic-analysis rules that apply to
  that fragment (`TECHNICAL_REPORT.md` §2.6–§2.9, declared names, the
  well-formedness of a `TERMS` block) are checked by `triel_to_core.py`.
  Nothing here produces or checks a zero-knowledge proof.
- **Not a validator of well-formedness beyond syntax.** A file can parse
  successfully and still, for example, read a hidden `ZK<T>` field (one
  without `WITHOUT REVEALING ALL`) directly in an invariant — the grammar as
  published does not forbid this, and neither does this parser. The
  translator `triel_to_core.py` rejects it (`ZK flow rule`).
- **Not a reader of what a comment was meant to be.** A multi-line comment
  ends at the first `-}` after its `{-` (the end of section 12 of the grammar
  file). When its own `-}` was forgotten and a later line has one, as in
  `{- a note`, a new line, `bob MUST ship; -- old -}`, everything up to there
  is the comment: the term between them is not read, and nothing is said. And
  a comment on one line may stand before a bracket, so `SET {- 5 -- old -} {1`,
  a new line, `}` is the set `{1}`. `triel_to_core.py` prints the terms that it
  read: compare them with the text.

## Usage

```bash
pip install lark==1.3.1 pytest
python3 parser/triel_parser.py --check-ambiguity examples/*.triel examples/eudi/*.triel examples/semantics/*.triel examples/core/*.triel examples/core/derived/*.triel examples/quantum_era/*.triel examples/short_lets/*.triel
python3 parser/triel_parser.py --check-ambiguity examples/hello_triel.triel
python3 parser/test_ambiguity.py
python3 parser/test_documents.py
```

Exit code is non-zero if any file fails to parse or, with `--check-ambiguity`,
has an ambiguous node in its parse tree. The second, fourth and
fifth commands are those of `.github/workflows/parse-examples.yml`, which runs
on every push to `main` and every pull request to `main`; the third checks one
file for ambiguity.

## Translation to the formal core and the evaluator

`triel_to_core.py` translates a specification into the core of
[`formal/core`](../formal/core/CORE.md) (section 10). Every construct is
translated, printed as metadata, or rejected by name; only the outermost
unsupported construct is reported.

```bash
python3 parser/triel_to_core.py examples/core/core_deadline_cure.triel   # core AST
python3 parser/triel_to_core.py examples/core/derived/phases.triel       # with (derived ...)
python3 parser/triel_to_core.py --classify examples                      # ACCEPTED / REJECTED
python3 parser/triel_to_core.py --actions examples/core/merchant_mandate.triel   # actions, JSON
python3 parser/triel_to_core.py --actions --values examples/core/merchant_mandate.triel   # with the values
python3 parser/triel_eval.py examples/core/scenarios/deadline_cure_ok.scn
python3 -m pytest parser/test_triel_to_core.py
```

`--actions` prints a JSON array with one object for each pair of a subject and
the name of an action that a prohibition names, in the order of first
appearance: `monitors`, the numbers of the `TERM` lines of the top-level
prohibitions of that action, whose monitors decide it; `monitor_actions`, the
action of each of them as its `TERM` line prints it, with its arguments, keyed
by the number of that line; and
`composite_prohibitions`, the numbers of the `TERM` lines of the composite
terms that hold a prohibition of that action, which no monitor decides.
`--actions --values` adds to each object `monitor_values`, the action of each
monitor of `monitors` as a trace in JSON writes it (`{"name": ..., "args":
[...]}`, or the name alone without arguments), keyed by the number of its
`TERM` line, and, when `composite_prohibitions` is not empty,
`composite_values`, for each of those terms, keyed by its number, the actions of its prohibitions
of that action in the order of the text, also through `REF`; it changes
nothing else, and `--actions` alone prints what it printed before. `--values`
without `--actions` exits 2. The exit code is 2, with the line `REJECTED: ...`, for a rejected specification,
and 1 for a file that cannot be read or does not parse.

`triel_eval.py` runs a scenario through the evaluator built from
[`evaluator/`](../evaluator/README.md). The path in `(spec PATH)` is relative
to the root of the repository. In the installed package (the wheel of
[`packaging/README.md`](../packaging/README.md)), which has no repository, it is
relative to the current directory: `find_spec` reads it so when `installed()` is
true, that is, when `PROVENANCE.json` stands at the root above `parser/`. Strings are read with the escapes `\n`,
`\t`, `\"` and `\\`, and any other character after a backslash is an error, with
the number of its line. CR LF in the file is read as LF, a CR alone is not
changed, and a CR that then stands before a line end in a string is an error,
with the number of its line. The driver does not refuse a hidden character in a
string, such as U+200B or a CR alone; `triel check` does where a condition or
an invariant reads the string, or where it is an argument. Nor does the driver
check the order of the times: the evaluator rejects a trace whose times decrease (`TIME ORDER REJECTED`). Exit codes: 0 accepted or
evaluated, 2 rejected, 1 parse or input error; 2 also for a usage error (a
missing argument, an unknown option), with a usage message on standard error
and no `REJECTED:` line.

`triel.py check SPEC.triel TRACE [--json] [--last] [--evaluator PATH] [--core FILE]` does
the same for a trace of `SPEC.triel`, given as a scenario or in JSON, and
prints the report as text (the output of `triel_eval.py`) or as JSON; `--last`
adds the decisions of the monitors on the last entry; `--evaluator PATH` names
the evaluator binary, which is otherwise taken from the environment variable
`TRIEL_EVALUATOR`, else `evaluator/triel-eval` (`triel-eval.exe` on
Windows). `--core FILE` keeps the translation of the specification in `FILE`,
a UTF-8 JSON object with the keys `key`, `header` (the lines `SPEC` and
`METADATA` as the report prints them), `rejected` (the reasons of the line
`REJECTED:`), `subjects` (the names of the block `SUBJECTS`, in alphabetical
order, which the checks of the trace read) and `core` (the core term, or `null`
for a rejected specification); a file without `subjects` is not used. The key is the SHA-256 of the version of lark, the version of
Python, the bytes of the specification and the bytes of `triel_to_core.py`,
`triel.lark`, `triel.py` and `triel_eval.py` and of the table of hidden
characters that `triel_to_core.py` reads (`hidden_characters.txt`), each part
with its length before it, as the gate makes the key of its cache, so that a
changed table does not reuse a kept translation; the specification is read once, so
the key and the translation are of the same bytes. When `FILE` holds a
translation under that key, `triel check` uses it and does not translate;
otherwise it translates, and writes `FILE` whole, under the temporary name
`.NAME.PID.tmp` in the same folder (`PID` the number of the process), then a
rename. A `FILE` that is missing, cannot be read, is not such an object or has
another key is not used, and a `FILE` that cannot be written is not written;
neither is an error. The report and the exit code are, byte for byte, those
without `--core` whenever `FILE` was written by `triel check` itself. `FILE` is
trusted as the specification is: whoever can write it decides the translation,
so it belongs where only the owner of the specification can write (the gate of
`hosts/claude-code/` keeps it in its `state_dir`). Exit codes, in the order they are checked: 1 an error in the input (a
file that cannot be read, a trace that is not well formed or names another
specification, a specification that does not parse), 2 the specification is
rejected, 1 any other error (the evaluator cannot be run or fails, or its report
is not recognised), 4 the trace is rejected, 1 the trace is refused, 3 an action blocked (with `--last`, the last one), then 6 without `--last` a violation
on record, or 5 with `--last` no decision on the last action, and 0 otherwise.
A refusal is also exit code 1, with no report: the trace shows a fault itself
(for example an entry before an action that is itself an event of a `TOTAL`
that its monitor reads, an entry before the action with other data than the
action, or no value of a factor whose last arrival is still fresh), and standard
error has one line `TRACE: MESSAGE` for each; a trace that is not refused may get
warnings, lines `TRACE: warning: MESSAGE`, which change neither the report nor
the code (`evaluator/README.md`, "Refusals and warnings").
A usage error of the command (a missing argument, an unknown option) comes
before all of these and exits 2, with a usage message on standard error and no
`REJECTED:` line.
See [`evaluator/README.md`](../evaluator/README.md#triel-check).

`triel.py actions SPEC.triel` prints the actions of the prohibitions of the
specification and their monitors: byte for byte the standard output, the
standard error and the exit code of `triel_to_core.py --actions SPEC.triel`;
`triel.py actions --values SPEC.triel` those of `--actions --values`.
Installed, the command is `triel actions SPEC.triel`.

```bash
python3 parser/triel.py actions examples/core/merchant_mandate.triel
python3 parser/triel.py check examples/core/merchant_mandate.triel examples/core/scenarios/mandate_price_over_limit.scn --last
python3 -m pytest parser/test_triel_check.py
```
