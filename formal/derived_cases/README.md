# The cases of derived factors proved in Isabelle

The session `TRIEL_Derived_Cases` proves, in Isabelle/HOL, the reports of 20 cases of
[`examples/core/derived`](../../examples/core/derived): for each case `NAME`, the lemma
`case_NAME` states

    run_xe TABLE SPEC OBS = LINES

where `run_xe` is the function of `formal/core/TRIEL_Derived_Exec.thy` that the evaluator
runs, `TABLE`, `SPEC` and `OBS` are the terms that `tools/derived_cases_to_isabelle.py`
writes from `NAME.in` (the table of derived factors, the specification and the trace), and
`LINES` are the lines of the expected report `NAME.expected`, each written as a term of type
`line`. The generator writes the terms that `evaluator/Main.hs` builds from `NAME.in` and
prints as those lines; that it does so is not proved (see the last section). Each lemma is proved `by code_simp`, and none depends
on an oracle. The session builds on `TRIEL_Core` and does not change it.

## Files

| File | Written | What it holds |
|---|---|---|
| `TRIEL_Derived_Cases.thy` | by `tools/derived_cases_to_isabelle.py` | the 20 lemmas, each `by code_simp`, and a `text` for the cases without a lemma |
| `No_Oracles_Cases.thy` | by `tools/derived_cases_to_isabelle.py` | the check of oracles, which exports `output/no_oracles_cases.txt` |
| `Literal_Equal.thy` | by hand | four code equations of the equality of string literals |
| `ROOT` | by hand | the one session `TRIEL_Derived_Cases` |
| `no_oracles_cases.expected` | copied from `output/` after a build | the list that the check of oracles must write: one line per lemma and their number |

Do not edit the two generated theories: change the generator or the examples, and run the
generator again. The folder `output/` is written by the build and is not committed.

The comment of `ROOT` refers to the report of check 2.6i, which is not in this repository.
What it says there: Isabelle2025-2 refuses two sessions with one directory ("Duplicate use
of directory"), so the check of oracles is a theory of the session `TRIEL_Derived_Cases`,
after the lemmas, and not a session of its own on top of it.

## What is proved

The 20 cases with a lemma:

`count_one_trade`, `decided_before_window`, `empty_table`, `executed_after_window_inside`,
`executed_after_window_outside`, `grace_after_end`, `grace_reset`, `invariants_calendar`,
`limit_day_total`, `limit_midnight_calendar`, `limit_midnight_sliding`, `limit_sent_total`,
`limit_stale_amount`, `limit_unknown_amount`, `overlap_60s`, `phases`, `sent_undeclared`,
`sequential_60s`, `sum_window`, `transfers`.

The other ten cases of the folder have no lemma, and no case was left out for its time
(the header of `TRIEL_Derived_Cases.thy` says `Skipped cases: none`):

- `transfers_last` is run with `--last`. Its last line, `LAST ENTRY J : ...`, is printed by
  `evaluator/Main.hs`, which selects it from the lines that `run_xe` computes; it is not a
  line of `run_xe`.
- `error_calendar_period`, `error_event`, `error_kind`, `error_name_two_parts`,
  `error_negative_seconds`, `error_negative_window`, `error_order`, `error_repeated_name`
  and `error_window` have a file `NAME.err`: the evaluator rejects their input before it
  calls `run_xe`, so there is no report of `run_xe` to state.

## Why code_simp and not eval

Both methods compute with code equations: those of the core and of HOL, from which the
evaluator is exported. They differ in what the result rests on.

- `by eval` hands the statement to the code generator, which translates it into Standard
  ML, compiles and runs it, and turns the value `True` into a theorem through the oracle
  `Code_Generator.holds_by_evaluation`. Such a theorem trusts the code generator, its
  translation into ML, and the compiler and run time of Poly/ML, besides the kernel of
  Isabelle.
- `by code_simp` rewrites the statement with the code equations, which are theorems, by
  the simplifier of Isabelle, inside the logic: every step is an inference of the kernel,
  and the result is an ordinary theorem without an oracle. It trusts the kernel of
  Isabelle, with the axioms and definitions of HOL and of `TRIEL_Core` that every theorem
  of the core rests on.

A lemma proved `by eval` would state the same, but rest on more than the kernel of
Isabelle; the check of oracles fails the build if one of the 20 lemmas is proved so (see
the probe below).

## Literal_Equal.thy

The code equations of `String.literal` are on its constructors: the empty literal
`STR ''''` (which is `0`) and `String.Literal`, a character and the rest. Isabelle/HOL
(`HOL/String.thy`) gives a code equation of `HOL.equal` on literals only for two non-empty
literals (`String.equal_literal`). The code generator does not need more: in the target
languages, the equality of literals is the language's own, and normalization by evaluation
rewrites `x = x` to `True`. `code_simp` rewrites with the code equations alone, so
it reduces `STR ''ab'' = STR ''ab''` only to `STR '''' = STR ''''`, and
`STR ''a'' = STR ''ab''` only to `STR '''' = STR ''b''`. Inside a condition the comparison
of two equal names, or of a name with a longer one that begins with it, is never decided,
and the evaluator compares names from its first step (the check of the types looks each
declared name up in the data of the first entry). In check 2.6i, on the core of stage 2.6c, `code_simp`
stopped without `Literal_Equal.thy` on `empty_table` and on `phases`, with a goal that
contains `STR '''' = STR ''''`.

`Literal_Equal.thy` adds the four code equations of `HOL.equal` on literals, one for each
pair of constructors:

    HOL.equal (String.Literal b0 ... b6 s) (String.Literal a0 ... a6 r) <-> (b0 <-> a0) & ... & (b6 <-> a6) & HOL.equal s r
    HOL.equal (STR '''') (STR '''') <-> True
    HOL.equal (STR '''') (String.Literal b0 ... b6 s) <-> False
    HOL.equal (String.Literal b0 ... b6 s) (STR '''') <-> False

Each is a lemma proved in the theory from the definition of the equality
(`by (simp add: equal_eq)`) and declared `[code]`: the equality means what it meant, and
the declaration only lets the code equations use them. Code equations declared in a theory replace those that it inherits for
the same constant, so the first, `String.equal_literal` of `HOL/String.thy`, is stated
again and the four are in force together. The theory is not part of `TRIEL_Core`: the
export of the evaluator does not see it, and `evaluator/generated/TRIEL.hs` does not change.

## The check of oracles and its probe

`No_Oracles_Cases.thy` runs after the lemmas, in the same session. It fails the build if
the named facts of the theory `TRIEL_Derived_Cases` are not exactly the 20 lemmas, if one
of them depends on an oracle (`Thm_Deps.all_oracles`: an unfinished proof, or a result of
evaluation by the code generator, as by `eval`, is one), if `Literal_Equal` has no named
fact, or if one of its named facts depends on an oracle. It then exports
`output/no_oracles_cases.txt`, one line `case_NAME: without oracles` per lemma and the line
`Lemmas without oracles: 20`; CI compares it with `no_oracles_cases.expected`.

A check that never fails shows nothing, so CI also runs a probe: in a scratch copy of this
folder, the line `by code_simp` that ends the lemma `case_empty_table`, and no other line,
becomes `by eval`. `by eval` proves the lemma, through the oracle, and the build of the copy
must fail, with the line

    Lemma case_empty_table depends on an oracle: Code_Generator.holds_by_evaluation

in its log.

## How to run it

From the root of the repository, with Isabelle2025-2 and with the PDF document of
`TRIEL_Core` switched off in `formal/core/ROOT` (`options [document = false]`, as
[`AGENTS.md`](../../AGENTS.md) says; do not commit that change):

```bash
python3 tools/derived_cases_to_isabelle.py
git diff --exit-code -- formal/derived_cases
isabelle build -e -v -d formal/core -D formal/derived_cases
diff -u formal/derived_cases/no_oracles_cases.expected formal/derived_cases/output/no_oracles_cases.txt
```

The generator reads `examples/core/derived` and writes the two theories into this folder
(`--root DIR` and `--out-dir DIR` change where it reads and writes); `git diff` shows that
they are the committed ones. The build builds `TRIEL_Core` if its heap is not there, then
the session, and fails if a lemma is not proved or if the check of oracles fails; `-e`
writes `output/no_oracles_cases.txt`.

The workflow [`.github/workflows/derived_cases.yml`](../../.github/workflows/derived_cases.yml)
runs these four steps and the probe on every push to `main`, `stage*` and `check*` that
changes `formal/core`, this folder, `examples/core/derived`, the generator or the workflow.
Every step runs even when an earlier one fails, and the result of each, the exported list
and the result of the probe are posted as a comment on the commit.

## Times

Each lemma timed alone in check 2.6i, on the core of stage 2.6c, and not measured again in
stage 2.6i (check 2.6i: a session of its own on top of `TRIEL_Core` with one
thread, holding `Literal_Equal.thy` and the one lemma; the time is that of the line
`Finished` of its build, the start of the session included), on a machine with 4 cores:

| Case | Time | Case | Time |
|---|---|---|---|
| `count_one_trade` | 0:00:09 | `limit_sent_total` | 0:00:10 |
| `decided_before_window` | 0:00:10 | `limit_stale_amount` | 0:00:10 |
| `empty_table` | 0:00:10 | `limit_unknown_amount` | 0:00:09 |
| `executed_after_window_inside` | 0:00:08 | `overlap_60s` | 0:00:10 |
| `executed_after_window_outside` | 0:00:08 | `phases` | 0:00:28 |
| `grace_after_end` | 0:00:15 | `sent_undeclared` | 0:00:09 |
| `grace_reset` | 0:00:09 | `sequential_60s` | 0:00:08 |
| `invariants_calendar` | 0:00:15 | `sum_window` | 0:00:08 |
| `limit_day_total` | 0:00:09 | `transfers` | 0:00:08 |
| `limit_midnight_calendar` | 0:00:08 | | |
| `limit_midnight_sliding` | 0:00:08 | | |

The sum is 209 s; the longest case, `phases`, has four derived names. The whole session,
with `Literal_Equal` and the check of oracles, took 0:00:58 in check 2.6i, on the core of
stage 2.6c, and 0:00:34 to 0:00:35 in stage 2.6i, on the core of stage 2.6j, each on a
machine with 4 cores with the heap of `TRIEL_Core` present; building that heap took 0:03:56
to 0:04:31 in stage 2.6i. The probe takes about as long as the session. The timeout of
`ROOT`, 7200 s, is the larger of 7200 s and twice the sum of the times divided by the number
of cores (104.5 s on 4 cores).

## What it does not show

- The cases of `--last` (`transfers_last`) and the cases whose input is rejected (the nine
  `error_*` cases): they have no lemma.
- It checks `run_xe` of the theories, in the logic. It does not check `evaluator/Main.hs`
  (which reads `NAME.in`, builds the terms, calls the exported `run_xe` and prints the
  lines), nor the exported Haskell `evaluator/generated/TRIEL.hs`, nor its compilation by
  GHC. That the terms of a lemma are those that `Main.hs` builds from `NAME.in`, and that
  its lines are those that `Main.hs` prints, rests on the generator, which writes them from
  the same files; it is not proved.
- It does not check the translator: the cases written in the language (`NAME.triel` and
  `NAME.scn`) are checked by `examples/core/derived/run.py`, not here.
- The expected reports `NAME.expected` were written by hand from the definitions of section
  12 of `formal/core/CORE.md` ([`examples/core/derived/README.md`](../../examples/core/derived/README.md),
  "Where the expected reports come from"). A lemma shows that `run_xe` agrees with the
  report; it does not show that the definitions say what a writer of a table means.
