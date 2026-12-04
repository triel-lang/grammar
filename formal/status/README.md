# Statuses of facts

The sessions `TRIEL_Status` (this folder) and `TRIEL_Status2` (`traces/`) study, on top of
`TRIEL_Core`, a status of a fact kept beside its value: conditions can read it, and only
commands of their own change it. The language has no such construct yet; it is under study
([`PLANNED.md`](../../PLANNED.md), "Under study: statuses of facts"), and these theories
answer questions that come before its design. They model conditions with status atoms; they
are not about TRIEL specifications as written today. Nothing in the grammar, the translator,
the evaluator or `formal/core` changes.

`TRIEL_Status_Defs.thy` and `traces/TRIEL_Status2_Defs.thy` hold the definitions;
`TRIEL_Status_Names.thy`, `TRIEL_Status_Fresh.thy`, `traces/TRIEL_Status2_Traces.thy` and
`traces/TRIEL_Status2_Arrival.thy` hold the theorems and their proofs, without unfinished
proofs. `TRIEL_Status_Statements.thy` and `traces/TRIEL_Status2_Statements.thy` restate every
theorem of the section "What is proved" below, and the probes, and prove each statement only
by the theorem of that name (`by (fact ...)`), so a theorem weaker than its statement fails
the build. The sessions `TRIEL_Status_Checks` and `TRIEL_Status2_Checks` (`checks/`,
`traces/checks/`) fail if a named fact of the theories of definitions and proofs depends on
an Isabelle oracle (an unproved assumption), except the equations that Isabelle/HOL
generates for the Quickcheck tool of a datatype, as `formal/checks` does for the core. The
second also fails if `TRIEL_Status2_Traces.thy` or `TRIEL_Status2_Arrival.thy` adds an axiom
or a constant. The workflow `.github/workflows/status.yml` fixes the definitions, the two
theories of statements, the ROOT files and the theories of the checks by their SHA-256,
refuses in the four theories of proofs the commands and words that the workflow of the
bridge to MFOTL refuses, and builds the four sessions anew.

## Build

The workflow [`.github/workflows/status.yml`](../../.github/workflows/status.yml) builds the
two sessions, then the checks of their named facts on their heaps. From the root of the
repository, with the PDF document of `TRIEL_Core` switched off in `formal/core/ROOT`
(`options [document = false]`, as [`AGENTS.md`](../../AGENTS.md) says), its two commands are:

```bash
isabelle build -b -v -d formal/core -d formal/status -d formal/status/traces TRIEL_Status TRIEL_Status2
isabelle build -e -v -d formal/core -d formal/status -d formal/status/traces TRIEL_Status_Checks TRIEL_Status2_Checks
```

## Definitions

Part 1 (`TRIEL_Status_Defs.thy`):

- An extended state is a pair `(σ, τ)`: the values `σ`, as in the core, and the statuses
  `τ`, a second map from status names to statuses. The status of a name is a variable of its
  own.
- Conditions with status atoms, `xexpr`: `XBase e` for a condition `e` of the core,
  `XStatus m k` ("the status of `m` is `k`"), and `XNot`, `XAnd`, `XOr` with the strong
  Kleene connectives of the core. `status_free φ` holds when `φ` has no status atom, and
  `lower φ` is then the same condition in the core.
- Two readings of a status atom: `xeval` reads it as false while the status is not set,
  `xeval_b` as undefined while the status is not set.
- Commands: `SetVal` and `DelVal` on the values, `SetStat` and `DelStat` on the statuses,
  and `Joint`, which sets a value and a status in one command, visibly. `exec` runs a list
  of commands; `vpart` and `spart` are its commands on the values and on the statuses.
- For the counterexamples: commands with a side effect (`RedSetVal` sets a value and, as a
  side effect, a status; `RedSetStat` the reverse; run by `rexec`), and a condition whose
  evaluation sets a status (`SSet`, evaluated by `seval`).
- Freshness as a status: `fstat M π j f` is `Fresh` or `Stale` for a factor `f` under
  `ON_STALE BLOCK` (`M f = Some m`, with `m` its `MAX_AGE`) at the entry `j` of the trace
  `π`, and none for any other factor. `read_through σ τ` is the state `σ` without the values
  of the factors whose status is `Stale`.

Part 2 (`traces/TRIEL_Status2_Defs.thy`):

- The statuses of a trace: `T j` are the statuses of the entry `j`. `xforbidden` and
  `xpr_verdict` are the breach and the verdict of a prohibition, as `forbidden` and
  `pr_verdict` of the core, with the condition read on the values and the statuses of the
  entry before the action, by `xeval` or by `xeval_b`. `xblocks` is the decision of the
  monitor: it blocks the action unless the condition is known to be false.
- `skeeps T T' n`: the statuses of the first `n` entries are the same. `srefines T T' n`:
  in the first `n` entries a status that is set keeps its value, and a status that is not
  set may become set.
- `sample_at π f q i v`: the entry `i` is an arrival of the factor `f`, and the value of
  `f # q` in it is `v`. `reads_last_sample M π j`: in the entry `j`, every value of a factor
  under `ON_STALE BLOCK` (`M f = Some m`) is the value of the last arrival of that factor at
  or before `j`.

## What is proved

The theorems below are restated in the two theories of statements; the other lemmas of the
files are steps of their proofs or further results that are not restated. "Without
`PRESENT` and `DEFAULT`" is `xpresent_free φ`.

A condition that reads no status keeps its meaning:

- `status_conservative`: read by `xeval`, `XBase e` has the value of `e` in the core,
  whatever the statuses (it holds by the definition of `xeval`).
- `status_free_conservative`: read by `xeval`, a condition without status atoms has the
  value of `lower φ` in the core, whatever the statuses.
- `xverdict_conservative`, `xverdict_conservative_b`: the verdict of a prohibition whose
  condition has no status atom is the verdict `pr_verdict` of the core for `lower φ`,
  whatever the statuses of the entries, with either reading.
- `xblocks_conservative`, `xblocks_conservative_b`: the same for the decision of the
  monitor and `blocks` of the core.
- `monotone_carries_over`: read by `xeval`, the monotonicity of the core (`T2_monotone`)
  carries over: a defined value of a condition without status atoms, `PRESENT` and
  `DEFAULT` stays the same when values arrive, whatever happens to the statuses.

Values and statuses are two variables:

- `exec_factorizes`: running a list of commands on the pair `(σ, τ)` runs its commands on
  the values on `σ` and its commands on the statuses on `τ`, separately.
- `factorization_iff_no_side_effects`: for any kind of command, every list of commands runs
  in this way if and only if every single command does, that is, changes the values only by
  its part on the values and the statuses only by its part on the statuses.
- `status_free_ignores_status_cmds`: run from the same state, two lists of commands with the
  same commands on the values give every condition without status atoms the same value.
- `value_cmds_keep_status`: commands without a part on the statuses keep the value of every
  status atom, read by `xeval`.
- `pure_and_commutes`: read by `xeval`, `XAnd φ ψ` and `XAnd ψ φ` have the same value:
  the order of the two parts of a conjunction does not matter.

Counterexamples, each on concrete values:

- `side_effect_breaks_factorization`: with a command that has a side effect, running a list
  is no longer running its two parts separately.
- `side_effect_changes_status_formula`: a command without a part on the statuses changes
  the value of a status atom.
- `side_effect_breaks_status_free`: a command without a part on the values changes the
  value of a condition without status atoms.
- `side_effect_breaks_commutativity`: when evaluating a condition sets a status, the value
  of a conjunction depends on the order of its parts.

A status that is not yet known:

- `xstatus_total_not_mono`: read by `xeval`, a status atom can be false while its status is
  not set and true once it is set.
- `xstatus_bot_mono`: read by `xeval_b`, a defined value of a condition without `PRESENT`
  and `DEFAULT` stays the same when values arrive and statuses become set.
- `allowed_b_stays_allowed`: read by `xeval_b`, an action that the monitor allowed is still
  allowed when values arrive and statuses become set, for a condition without `PRESENT` and
  `DEFAULT`.
- `xforbidden_b_refine_mono`, `breach_b_not_later`: read by `xeval_b`, for such a condition,
  a breach at an entry is still a breach when values arrive in the trace and statuses of its
  entries become set, and on a well-formed trace (`is_trace`) the verdict is a breach at the
  same time or earlier.
- `total_atom_allowed_can_flip`: read by `xeval`, an action that the monitor allowed can be
  blocked once a status becomes set.

Verdicts and decisions on a trace:

- `xverdict_final`: a decided verdict stays the same when the trace goes on, as long as the
  statuses of its entries are not rewritten, with any reading.
- `rewritten_status_changes_verdict`: read by `xeval_b`, a decided verdict can change if a
  status of a past entry is replaced by another, also when the same statuses stay set.
- `xenforced_no_breach`: if the monitor allowed every action of the prohibition, the verdict
  is `Pending`, not a breach.

Freshness under `MAX_AGE` and `ON_STALE BLOCK` as a status:

- `blockp_is_read_through`: the state that `ON_STALE BLOCK` gives to conditions (`blockp` of
  the core) is the state read through the status of freshness, `read_through (st π j)
  (fstat M π j)`.
- `read_through_depends_on_status`: the value of a condition read through the statuses can
  depend on the statuses.
- `fstat_reads_only_times_events`: the status of freshness at an entry depends only on the
  times and the events of the entries up to it, not on any value.
- `arrival_sets_fresh`: at an arrival of a factor whose `MAX_AGE` is not negative, its
  status is `Fresh`.
- `arrival_changes_stale_to_fresh`: on a concrete trace, a stale factor becomes fresh at its
  arrival.
- `tick_keeps_status`: a stale factor stays stale at the next entry unless that entry is
  its arrival, whatever the values of that entry, when the time does not go back.
- `fresh_expires_only_by_time`: a fresh factor that is stale at the next entry has been made
  stale by the time passing: the time of the next entry is later.
- `value_without_arrival_reads_fresh`: a value of a factor that changes at an entry that is
  not its arrival can still be read as fresh.

The value that a decision under `ON_STALE BLOCK` reads:

- `blockp_reads_a_sample`: on a well-formed trace, if `reads_last_sample M π j` holds, every
  value of a factor that `ON_STALE BLOCK` gives at the entry `j` is the value of an arrival of
  that factor at or before `j`, at most its `MAX_AGE` earlier.
- `value_without_arrival_not_a_sample`: without that condition, `ON_STALE BLOCK` can give a
  value that no arrival of the factor at or before that entry carried.
- `reads_last_sample_prefix`: the condition at an entry still holds when the trace is cut
  after that entry.

Every theorem above with premises, except `arrival_sets_fresh`, has a probe, a lemma named
after it with `_witness`, which shows on concrete values that its premises can all hold and
that its conclusion says something; for `arrival_sets_fresh`, `arrival_changes_stale_to_fresh`
shows an arrival on concrete values.

## What is not proved

- Anything about TRIEL as written today: the language has no status, and the theorems are
  about the model `xexpr` with `xeval` and `xeval_b`. Which statuses a construct of the
  language would have, which events would set them and how they would be written is not
  decided.
- Where the statuses come from: the statuses `T` of a trace are given from outside, and
  nothing here says that a host records them correctly.
- That freshness changes only at an arrival: it also changes as time passes, at an entry that
  is not an arrival (`status_expires_at_a_tick` shows it on a concrete trace). What is proved
  is that no value changes it (`fstat_reads_only_times_events`).
- That `ON_STALE BLOCK` reads a sample on every trace: `value_without_arrival_not_a_sample`
  shows that it does not. Whether a host builds traces that satisfy `reads_last_sample` at
  the entry of a decision is not proved here.
- That a verdict is final when the statuses of past entries can be rewritten:
  `rewritten_status_changes_verdict` shows that it is not.
- That the reading `xeval` keeps the guarantees of the core for a status that becomes known:
  `xstatus_total_not_mono` and `total_atom_allowed_can_flip` show that it does not. The
  results for statuses that become known are proved for `xeval_b`, and for conditions
  without `PRESENT` and `DEFAULT`.
- The theorems about the evaluator of the core (`run_final`, `run_data_mono`) for an
  evaluator that reads statuses.
