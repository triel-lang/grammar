# Evaluator of the TRIEL core

`generated/TRIEL.hs` is exported by Isabelle from the theories of `formal/core`, by the `export_code` at the end of [`formal/core/TRIEL_Derived_Exec.thy`](../formal/core/TRIEL_Derived_Exec.thy), and must not be edited. CI checks that it is exactly what `isabelle build -e -D formal/core` produces. `Main.hs` reads the input and prints the report; every verdict and every decision of a monitor is computed by the exported function `run_xe`, the evaluator `run` of `formal/core/CORE.md`, section 10, with a table of derived factors (section 12). An input without a table of derived factors, that of a specification without a block `DERIVED`, gets the report of `run` (`run_xe_conservative`: `run_xe [] = run`), so below `run` is named for it. The module also exports `run`, `check_action` and `enforce`, the fail-closed monitor of a prohibition as a decision on one action (`blocks`, executed by a code equation) and as a function on traces (sections 8 and 9, decision 37).

Build with GHC (checked with 9.6.7; only `base` is needed):

```bash
ghc -O1 -ievaluator/generated -outputdir evaluator/build -o evaluator/triel-eval evaluator/Main.hs
```

The Python programs of `parser/` need the library lark (`pip install lark==1.3.1`). Run a scenario through the translator and the evaluator:

```bash
python3 parser/triel_eval.py examples/core/scenarios/deadline_cure_ok.scn
```

The input format is described at the top of `Main.hs`, the scenario and report formats in [`examples/core/README.md`](../examples/core/README.md).

`triel-eval --last` prints the report followed by one more line, `LAST ENTRY J : ...`, with the decisions of the `MONITOR` lines at the last entry J of the trace ([`examples/core/README.md`](../examples/core/README.md#output)). `Main.hs` selects these decisions from the `MONITOR` lines that `run_xe` computed; it does not compute or change them.

## Derived factors

The input may carry a table of derived factors, a list `(derived DF*)` after `(factors F*)`; its grammar is at the top of `Main.hs`. Each entry names a derived factor, `(path NAME)` with one name, and gives its kind: `sum` (the sum of a factor over the entries of a window), `tot` (the same sum with the amount of the action being checked), `cnt` (the number of entries of a window), `recent`, `running`, `over` and `since` (whether an event happened, or a period that starts with an event is running or over, within k seconds) or `past` (a time factor is more than k seconds past), with a window `(sliding W)` or `(calendar P F)` and an event `(act SUBJECT ACTION)` or `(arrive FACTOR)` (`formal/core/CORE.md`, section 12.1). A name given twice, a window W < 0, a period below 1 and a number of seconds k below 0 are rejected. `run_xe` removes whatever the trace sends under the names of the table, then gives each of these names the value computed from the trace, and the conditions read it as any other factor. A name of the table that is also declared as a factor is a name of the table: its declared type and `MAX_AGE` are not used. The summand of a sum is read in the data of the trace, where the names of the table are removed, so a sum over another derived name has a value only on an empty window, and a limit on it blocks. The theorems of finality, of stability under more data (for specifications whose conditions have no `PRESENT` and `DEFAULT`) and of noninterference of `run` are proved for `run_xe` as well (`run_xe_final`, `run_xe_data_mono`, `run_xe_noninterference`), with two more: what is sent under a derived name changes nothing (`run_xe_sent_ignored`), and an allowed action under a limit on the total of a sliding window leaves the amounts of every interval of that length within the limit (`run_xe_allowed_spend_le`; section 12.2 lists its assumptions).

A specification declares derived factors in a block `DERIVED`, which the translator writes as that list (version 2.6, in development; [`PLANNED.md`](../PLANNED.md), `formal/core/CORE.md` 10.6, rule 14). The cases in [`examples/core/derived`](../examples/core/derived/README.md) are written in the input format of the evaluator, and as specifications with their scenarios. With a total over a sliding window of one day the evaluator took about 0.13 s for 8,000 entries, 0.25 s for 16,000 and 0.60 s for 32,000, and 0.11 s, 0.23 s and 0.46 s on the same trace without derived factors (best of three runs, GHC 9.4.7). These are traces with a prohibition, with or without derived factors. With one more term or invariant on the same trace, it took between 0.21 s and 0.25 s for 16,000 entries with an obligation, a permission or an invariant, and between 0.23 s and 0.28 s with a composite term (a sequence, a choice, an exception, a conditional), where a sequence took 7.6 s for 250 entries before its line had a code equation of its own (one run, measured for the task of stage 2.6j); with these terms the time grew 1.7 to 2.6 times when the trace doubled, from 8,000 to 32,000 entries. The times with the code equation of a sequence were measured by the session of stage 2.6j; a second series of them on the same day, in another container, gave times of the same order (`formal/core/CORE.md`, section 12.4). No bound on the time is proved (`formal/core/CORE.md`, section 12.4).

```bash
python3 examples/core/derived/run.py
```

## triel check

`triel check` is one command for a developer: given a specification and a recorded trace, it prints the verdicts of the norms and the decisions of the fail-closed monitor of each top-level prohibition.

```bash
python3 parser/triel.py check SPEC.triel TRACE [--json] [--last] [--evaluator PATH] [--core FILE]
```

It runs from the root of the repository once the evaluator is built (above), with Python 3 and `lark==1.3.1`, like `parser/triel_eval.py`. The program is `parser/triel.py`, next to the translator and the scenario driver whose functions it calls; it needs no installation step, and it finds the translator's grammar and the evaluator relative to the repository, as the driver does. On a Unix shell, `alias triel='python3 parser/triel.py'` gives the command its short name.

What it does, step by step:

1. reads `TRACE`, a scenario written as a `.scn` file or in JSON (below); the trace names its specification, which must be the file `SPEC.triel`;
2. translates the specification with `parser/triel_to_core.py`; if the translator rejects it, the report ends with the line `REJECTED: ...` and the command stops;
3. converts the trace with the functions of `parser/triel_eval.py` and runs the evaluator, which prints the report;
4. prints the report: as text, exactly as `parser/triel_eval.py` prints it, or with `--json` as JSON, one object per line of the report.

The evaluator binary is taken from `--evaluator`, else from the environment variable `TRIEL_EVALUATOR`, else `evaluator/triel-eval` (`triel-eval.exe` on Windows), as for `parser/triel_eval.py`.

### Installed with pip

On Linux x86_64 the package `triel` installs the command `triel` (`triel check`, `triel actions SPEC` as `python3 parser/triel_to_core.py --actions SPEC`, `triel provenance`), the library `triel_host` and the evaluator ([`packaging/README.md`](../packaging/README.md)). The files of `parser/` are installed unchanged in `triel_lang/parser/`, next to the record `PROVENANCE.json`; the evaluator is `triel_lang/evaluator/triel-eval`, and `TRIEL_EVALUATOR` and `--evaluator` choose another binary as above. Installed, the programs read a relative path of a specification in a trace, `(spec "PATH")`, against the current directory, since there is no repository: `find_spec` of `parser/triel_eval.py` does so when `PROVENANCE.json` stands above `parser/`.

The chain from the theorems to the installed binary: Isabelle checks the theorems; `TRIEL.hs` is exported from them; the job `export` of `.github/workflows/release.yml` repeats the export and the check that the committed code is the exported code; GHC 9.6.7, from a bindist pinned by its sha256 whose bignum backend is native, compiles `TRIEL.hs` with `Main.hs` in the Alpine image pinned by its digest into one static binary without GMP and without glibc; the log of the run shows the sha256 of the bindist and of the binary, the link trace and the owners of the linked libraries, the versions of the Alpine packages, the license texts and the GHC version measured in the binary; the wheel records the commit, the sha256 of `TRIEL.hs`, `Main.hs`, the binary and every file, the bindist, the image, the packages and the run, and is installed and checked with the conformance suite in the same run. `triel provenance` prints that record and the binary that `triel check` will run; `triel provenance --verify` exits 1 on a changed, a removed or an added file under `triel_lang/`.

### Example

The mandate of a shop agent, [`examples/core/merchant_mandate.triel`](../examples/core/merchant_mandate.triel), on the scenario in which the agent applies a price change of 35 percent without the owner's approval:

```bash
python3 parser/triel.py check examples/core/merchant_mandate.triel examples/core/scenarios/mandate_price_over_limit.scn --last
```

```
SPEC merchant_mandate
METADATA PROVENANCE_REQUIRED true
METADATA SOURCE stock_units inventory_feed
ACTIVATION OK
BLOCK OK
TYPES OK
TERM 1 MUST_NOT agent apply_price_change : BREACHED 1794301801 NOTIFY owner
TERM 2 ON_BREACH agent : BOUND 1
TERM 3 MUST_NOT agent apply_restock : PENDING
TERM 4 MUST_NOT agent apply_campaign : PENDING
TERM 5 ON_BREACH agent : BOUND 4
INVARIANT budget_limit_set : U
MONITOR 1 : ENTRY 2 BLOCK
MONITOR 3 : NO ACTION
MONITOR 4 : NO ACTION
LAST ENTRY 2 : MONITOR 1 BLOCK
```

The exit code is 3: the monitor of the price rule (`TERM 1`) blocks the change at entry 2, the last entry. Without `--last` the report is the same without its last line, and the exit code is 3 because a `MONITOR` line has a `BLOCK`. On `mandate_price_approved.scn`, where the owner approved the change, the last line is `LAST ENTRY 2 : MONITOR 1 ALLOW` and the exit code is 0.

### --last

`--last` answers the question an agent asks before it acts: may the action I am about to take be taken now? The trace ends with that action, and the evaluator adds the line

```
LAST ENTRY J : NO DECISION | (MONITOR I (BLOCK | ALLOW))+
```

with the decision, at the last entry J, of the monitor of every top-level prohibition `TERM I` whose action it is. The decisions are the ones the evaluator prints in the `MONITOR` lines: they are computed by the exported function `run`, through `monitor_decisions` of `formal/core/TRIEL_Breach.thy`, which reads the condition of the prohibition in the blocked state of entry J − 1 with `blocks`, the function exported as `check_action`. A decision is `BLOCK` exactly when `enforce` replaces the action by a tick (`monitor_decisions_enforce`), and it does not change when entries are appended later, unless the longer trace is rejected for its time order or its types (`run_final`). `Main.hs` only selects the decisions at entry J and prints them. Since the decision reads the state of entry J − 1, and the freshness of a factor with `MAX_AGE` is counted at the time of that entry, entry J − 1 must give the data at the time of the action: if the last entry recorded is earlier, add a `tick` entry with the same time as the action before it, which the example above can do without because nothing changed between its last two entries and none of the factors in its data has a `MAX_AGE`.

`NO DECISION` means that no monitor decided on the last entry: it is not the prohibited action of the subject of a top-level prohibition (the name and the arguments must both match: `pay` is not the prohibited action of `MUST_NOT pay(supplier)`), or it is the activation entry, or the report has no `MONITOR` line (no top-level prohibition, or a rejected trace). It is not a permission: its exit code is 5, or 4 when the trace is rejected (the `LAST` line then also reads `NO DECISION`).

### Exit codes

The exit code is read from the words of the lines of the report, through their JSON objects; the conditions are checked in the order of the table, and the first that holds gives the code.

| Order | Code | When |
|---|---|---|
| 1 | 1 | An error in the input: a file that cannot be read, a trace that is not well formed or names another specification, a specification that does not parse. The message is on standard error, and nothing is printed on standard output. |
| 2 | 2 | The translator rejects the specification: the report ends with the line `REJECTED: ...`. |
| 3 | 1 | Any other error: an evaluator that cannot be run or fails, a report that is not recognised (a line that is not one of the lines of `examples/core/README.md`, Output), or with `--last` no `LAST` line of one of its forms at the end (an evaluator built before the option ignores it). The message is on standard error, and nothing is printed on standard output. |
| 4 | 4 | The evaluator rejects the trace, with or without `--last`: a line that begins with `TIME ORDER REJECTED`, `ACTIVATION REJECTED`, `BLOCK REJECTED` or `TYPES ILL-TYPED`. Nothing is decided on a rejected trace. |
| 5 | 1 | A refusal: the trace has a fault that it shows itself and that would make the report answer on other data than the trace means (below, "Refusals and warnings"). One line `TRACE: MESSAGE` on standard error for each fault, in the order of the entries, and nothing on standard output. |
| 6 | 3 | A monitor blocks an action: a `MONITOR` line has `BLOCK`; with `--last`, the `LAST` line has `BLOCK`. |
| 7 | 6 | Without `--last` only: the report records a violation and no monitor blocks: a `TERM` line whose verdict, the word after its colon, is `BREACHED` or `ELSE BREACHED` (also when a continuation follows, `CURE FULFILLED` or `ESCALATED S FULFILLED`: a breach cured or handled in time stays a breach on record), a composite line with `STATUS VIOLATED`, or an invariant `F`. The words `VIOLATED YES` and `VIOLATED NO` of a composite line, before `STATUS`, are not a violation. |
| 7 | 5 | With `--last` only: `LAST ENTRY J : NO DECISION`, the monitor made no decision on the last action. |
| 8 | 0 | Without `--last`: none of the above, so the report is computed, no monitor blocks and no violation is recorded. With `--last`: the `LAST` line has `ALLOW` and no `BLOCK`. |

A usage error of the command (a missing argument, an unknown option, an option without its value) comes before all of these: its code is 2, as for a rejected specification, but standard error has a usage message, and there is no `REJECTED:` line.

With `--last` the code answers only the question about the last action: 0 means that the last action is `ALLOW`, and a violation earlier in the trace does not change the code. Without `--last`, 0 means that the report is computed, no monitor blocked anything, and no violation is on record.

#### Refusals and warnings

After the evaluator, and only when it has not rejected the trace (code 4, which keeps its report and gets none of these lines), the command reads the core term and the entries of the trace for faults that the trace shows itself; it does so also when the translation is read from the file of `--core`. Entry J is numbered as in the report: the activation is entry 0. "The action of entry J is monitored by P" means that P is a top-level `MUST_NOT`, entry J is an `act`, and its subject and action are those of P by the rule of the evaluator (`formal/core/CORE.md` 10.6, rule 14). No option turns a rule off.

A refusal gives exit code 1, prints nothing on standard output, and prints on standard error one line `TRACE: MESSAGE` for each fault, in the order of the entries; a refused trace gets no warnings. The refusals:

- `entry J: the entry before the action is itself an event of D; TOTAL does not add the amount of the action`: the action of entry J is monitored by a prohibition whose condition reads the derived factor D of the kind `TOTAL`, and entries J − 1 and J both match the event of D. `TOTAL` adds the amount of the entry before the action only if that entry is not itself such an action (`formal/core/CORE.md`, section 12.1, `wtot`), so the amount of the action would be left out of the limit: write a `tick` entry right before each such action.
- `entry J: the entry before the action and the action differ in NAME`: the action of entry J is monitored by P, and entries J − 1 and J differ in a name or a path (written with dots) that the condition of P reads, in the summand of a `TOTAL` or in the factor of a `PAST` that it reads; a name present in one entry and absent in the other is a difference. A derived name is not compared, nor is a name that no condition of the action reads. Values are compared as the evaluator compares them: `5`, `5.0` and `5.00` are one number. The monitor reads the entry before the action, so the two must have the same data.
- `entry J: no rule and no derived factor names the action A of S`: entry J is an `act` whose subject is not declared in `SUBJECTS`, or whose action no term and no event of `DERIVED` names (the recipient R of `S ON_BREACH ... ESCALATE_TO R` is named with the actions of the top-level obligations of S). With `--last` the last entry is left out: an action that no monitor decides keeps `NO DECISION` and code 5. A host therefore leaves out of the trace the actions that its specification does not name at all.
- `entry J: argument K of S A has the hidden character U+XXXX (NAME) at character N of the string`: entry J is an `act` of S A, any action, the last one too, whose argument K, counted from 1, is a string with a hidden character: one of the list of the translator (`hidden_characters` of `parser/triel_to_core.py`, `formal/core/CORE.md`, section 10.6, further rejections), such as U+200B ZERO WIDTH SPACE, U+202E RIGHT-TO-LEFT OVERRIDE, U+00A0 NO-BREAK SPACE or U+00AD SOFT HYPHEN. The code has four to six digits; NAME is the name of the character in Unicode 15.0.0, from the table of hidden characters of the translator (`parser/hidden_characters.txt`), left out with its brackets for a character that has none (U+000D); N counts the characters of the string from 1, line ends included, and names the first hidden character. TAB, LF and CR before LF are not hidden. The set of hidden characters and their names are those of Unicode 15.0.0, frozen in that table (`formal/core/CORE.md`, section 10.6), whatever the version of the Python that runs the command: one trace has one answer on every Python. One line for each such argument.
- `entry J: PATH has the hidden character U+XXXX (NAME) at character N of the string`: PATH, written with dots, is a string in the data of entry J at a path that the specification reads, or under it: a path of the condition of a term, also inside a composite term, or of an invariant. A value sent under a derived name that a condition reads is checked too. One line for a path, at the first entry that has it. The evaluator compares strings character by character, so such a string looks like the value that a prohibition names on the screen and is not equal to it, and the prohibition would not apply; nothing is removed or corrected, the source of the value corrects it. A string at a path that nothing reads is left alone, and so are a string that is not in Unicode NFC and letters of any script. The rule has its limits: words that need U+200C or U+200D (ZERO WIDTH NON-JOINER and ZERO WIDTH JOINER), as words of Persian and of the scripts of India do, emoji joined by U+200D or written with U+FE0F and text copied with U+00A0 or U+00AD are refused where a condition reads them; letters that look alike, such as the Cyrillic `е` in the place of the Latin `e`, a space or a letter case more, and two strings that differ only in their Unicode normalisation are not caught. Names are not strings of the data: a factor, an action or a subject whose name has a hidden character is another name, with the lines above; so is a name as an argument, `(name X)`, which the next line refuses, and the name of a field of a record, which gets a warning. `parser/triel_eval.py` and the evaluator alone do not check either.
- `entry J: argument K of S A is the name X, which the specification does not declare`: entry J is an `act` of S A, any action, whose argument K, counted from 1, is a name `(name X)` that the specification does not declare: not a subject, not a factor and not a field of a record of a factor, written with dots; a derived name is not one either. Names are compared letter by letter, so `Mallory` is not `mallory`. A count, a total or a prohibition of the action with a declared name would leave such an action out without a word. A name with a hidden character gets the end `: the name has the hidden character U+XXXX (NAME) at character N of the string`. One line for each such argument. With `--last` the last entry is left out: an action with such a name is decided by no monitor and keeps `NO DECISION` and code 5.
- `entry J: F has a value, but its last arrival, entry K, has none`: entry J is the last entry of the trace, an action monitored by P, the condition of P reads F, itself or in a `PAST` that it reads, F is under `MAX_AGE ... ON_STALE BLOCK`, and the last entry `(arrive F)`, entry K, does not have F in its data. The evaluator counts the freshness of F from the entry `(arrive F)`, with a value or without, so the older value would look as fresh as that entry. In every other case it is a warning (below).
- `entry J: F has another value than at its last arrival, entry K`: entry J is the last entry of the trace, an action monitored by P, the condition of P reads F, itself or in a `PAST` that it reads, F is under `MAX_AGE ... ON_STALE BLOCK`, and the value of F in entry J is not the one of the last entry `(arrive F)`, entry K. The evaluator counts the freshness of F from that entry, so an older value, or one that never arrived, would look as fresh as the newer one (`formal/core/CORE.md`, section 8.1: a factor is fresh if its value arrived in time). In an earlier entry it is the warning below on a new value.

A warning prints one line `TRACE: warning: MESSAGE` on standard error for each fault; a warning changes neither the report nor the exit code, also with `--json`. The warnings:

- `entry J: no rule and no derived factor names the action A of S; they name it for another subject or with other arguments`: the subject is declared and the name of the action is named, but not for this subject, or only with arguments of another number or kind. The same name with other values in the same places is another action, and gets no line of this kind.
- `entry J: the entry before the action has the time T1, the action T2; freshness and windows are read at T1`: the action of entry J is monitored by P, the two times differ, and the condition of P reads a factor under `MAX_AGE ... ON_STALE BLOCK` or a derived factor.
- `entry J: the data name N is not a factor of the specification`: a name of the data of entry J is neither a declared factor nor a derived name; one line for a name, at the first entry that has it. Such a name is not read by any condition, so a misspelt factor is absent, and under `DEFAULT` it may allow the action.
- `entry J: the entry is (arrive F), and F is not a factor of the specification`.
- `entry J: F has a new value but the entry is not (arrive F)`: F is a factor under `MAX_AGE ... ON_STALE BLOCK`, or a derived factor reads `ON ARRIVAL F`, and entry J, not the activation, has a value of F that differs from the last one given before it, or the first one, and is not `(arrive F)`. This form also speaks of a correct trace: the library of a host writes a reading at the time of its source, so a reading that the host got after a later decision stands before the `tick` of that decision, which has the older value; that is why it is a warning.
- `entry J: F has a value, but its last arrival, entry K, has none`: as the refusal above, in every other case; F is a factor of the line before this one, and one line is given for an entry K, at the first entry that has a value of F after it. A correct trace may have it: the library of a host writes a reading that it refused for a hidden character as an arrival without a value, and such a reading may stand before the `tick` of a decision made earlier on the older value.
- `entry J: the entry is (arrive F) with the time of entry K, and the two differ in F`: entries K and J are two arrivals of F, one after the other, with one time and different values, or only one of them has a value. The later one in the trace counts. A trace counts whole seconds, so two readings of one second in their right order look the same: that is why it is a warning.
- `entry J: the data name F.N is not a field of its record type`: the value of the factor F in the data of entry J has a field N, also in a record inside it, that the type of F does not declare; one line for a path, at the first entry that has it, and none for what stands inside such a field. An `Optional` field misspelt is absent, and under `DEFAULT` it may allow the action.

One fault gives one line, also when several prohibitions read the same factor. Within one entry the lines come in the order of the lists above, and the lines of one kind by their names in alphabetical order; the lines of the arguments by K.

### What the proof covers, and what it does not

Covered: every verdict and every decision in the report is computed by the code that Isabelle exported from the theories of `formal/core` (`run`, with the monitor of section 8.1 and decision 37 of `formal/core/CORE.md`), and the theorems about them are proved there. The command decides nothing: the exit code is read from the words of the lines the evaluator printed.

Not covered by the proof:

- the translator `parser/triel_to_core.py`, the reading of the trace in `parser/triel_eval.py` and `parser/triel.py`, the reading and printing in `Main.hs`, and the conversion of the report to JSON. They are checked by tests (`parser/test_triel_to_core.py`, `parser/test_triel_check.py`), not proved; the conversion to JSON is also checked on every line it converts, by converting the object back to the line;
- what happens outside the command. The trace is data given to it: whoever records the times, the events and the values of the factors is responsible for them, and nothing here checks that they are true. The command does not watch a running system and does not stop anything: to keep an agent from taking a blocked action, the system that runs the agent must call the command with `--last` before the action and hold the action back on any exit code other than 0. That interception is outside the command and is not checked.
- the build of the binary and of the wheel of the package `triel` (section "Installed with pip"): GHC 9.6.7 with its runtime and base libraries, libffi as bundled with GHC, musl, the GCC runtime library and the binutils and gcc of the Alpine packages, which compile and link the exported code with `Main.hs`, and GitHub Actions, which builds the wheel. The log of the run and `PROVENANCE.json` record what was built from what, and the conformance suite runs on the installed binary; the build is not reproducible by construction, and until an attestation binds a wheel to its run the URL of the run in the wheel is a claim of the wheel ([`packaging/README.md`](../packaging/README.md));
- the library `parser/triel_host.py`, with which a host builds the trace, and the adapter for Claude Code in `hosts/claude-code/` (section "Calling from a host"). They are checked by tests (`parser/test_host.py`, `hosts/claude-code/test_gate.py`), not proved: the tests check their code, not that a host runs it before every action.

Imports: in CI, `tools/check_no_network.py` reads the source of the evaluator (`evaluator/Main.hs` and the exported code) and the Python files that a host runs (`parser/*.py`, `hosts/claude-code/*.py` and `packaging/triel_lang/*.py`, the package `triel`; tests excluded). It splits each Haskell file into tokens itself, comments, pragmas, strings and characters included. A file may import only the modules of a short list, with no foreign import, no preprocessor and no option of GHC other than warnings; an import that the check cannot read is a finding. It parses each Python file from its bytes; a file that declares an encoding other than UTF-8 is a finding. A file may import only the modules of a short list of the standard library, lark, and the other files that the check reads; a compiled module in these folders, outside `__pycache__`, is a finding. It finds no `__import__`, `exec`, `eval`, `compile`, `sys.modules` or `load_module`, no name of the form `__x__` outside a short list, and no program started by `os`, by a shell, or with `-c` written in a list of arguments, in the forms that it recognises. Only `gate.py` and `host_example.py` load a module from a file, with two functions of `importlib.util`. Its docstring lists what it does not cover: what the allowed modules and lark do themselves, a name built at run time and given to `getattr`, a module reached through an object that the code holds, a compiled file in `__pycache__`, the programs that the code starts with `subprocess` and their arguments, the flags given to GHC outside the files, and the host module of the operator. It guards against a networking dependency added by mistake, not against code written to hide one: it is a check of the source, not a proof that no connection is opened.

### Calling from a host

To keep an agent from a blocked action, the system that runs the agent, the host, calls the command before the action. The contract for any host:

- **Before the action, on every path.** The host calls `triel check SPEC TRACE --last` before every action that the specification decides, on every path by which the agent can take that action, and holds the action back on any exit code other than 0 and whenever the check itself fails: a timeout, a report that cannot be read, a failure of the host's own code.
- **The host builds the trace**, from its own records and not from what the agent says. `parser/triel_host.py` builds it: entry 0 is the activation, with the time and the data the host recorded when it gave the mandate; then the actions the host recognised as executed, each with its tick entry, and an `arrive` entry for each accepted reading, a value with the time its source stamped it, of a factor under `MAX_AGE ... ON_STALE BLOCK`, not earlier than the activation and, outside the three cases below, at the time of its source; last a `tick` entry and the action, both at the time of the decision and with the same data. The trace counts whole seconds. Outside three cases, the time of the decision is the host clock rounded up and the time of an `arrive` entry the time of its source rounded down, so that the trace never shows at the decision a reading fresher than it is. In these three cases the trace can show a younger age than the real one: for a specification with a block `DERIVED` only, the library also writes a decision at the host clock rounded down, first when the clock rounded up lies in another period of a calendar window, else when the trace at the clock rounded up gives a derived factor another value than it has by the exact times; with a block `DERIVED`, the latest reading before the activation has its `arrive` entry at the activation, not at its own time rounded down; and, with or without the block, a reading between an earlier decision and the second of its tick (the key `placed` of a record of the history) has its `arrive` entry at that second, also when the decision is at the clock rounded up. Under `DEFAULT(f, d)` and `PRESENT(f) AND ...` an absent factor can allow the action, so wherever the tick entry of the decision would say something other than the readings the library holds the action: a value without the time of its source, two readings with one time and different values, a reading later than the host clock, a reading fresh by the exact times but stale in the trace. A factor under `ON_STALE BLOCK` whose reading is stale by the exact times is absent from the tick entry of the decision, as it is for the monitor. A host that declares an action writes it, in the decision and in the history, with the arguments it gives, typed by the declaration and never coerced; a record of the history whose arguments are not known holds every action, and so does one with a name as an argument that the specification does not declare. The entries of earlier actions carry the data of their own decisions; the lines of the report about them are not read for the decision. Every declared factor needs an answer of the host, and a name that is not a factor, or a field that its record type does not declare, is an error: the command only warns of an unknown name or field in the data ("Refusals and warnings"), and the action that a misspelt factor allows is still allowed, exit code 0. The host does not write into the trace an action that the specification does not name: `triel check` refuses such a trace. A host that keeps such a record in its history (an effect that the configuration maps, for instance) gives it to `decide` with the key `"tick_only": true`, and does not leave it out: `decide` writes it as a `tick` with the same time and the same data, so that an `arrive` entry after it still takes its data and its time still holds a host clock that went back; without the key the record holds every action. The host reads the factors again with `spec_factors` whenever the file of the specification changes; `decide` does not detect a dict read from another text. A reading stamped earlier than the last accepted one of its factor is not accepted, and without a reason to hold, so a count `ON ARRIVAL` does not have it: a host gives the readings of one factor in the order of their stamps, and `decide` and `activation` hold the action on a store whose readings of a factor are not in the order of their times, or that has two of them with one time and different values.
- **The history holds executed actions only.** An action that was held, or allowed and not executed, never enters it. While the host does not know whether an allowed action was executed, it holds every later action until that is settled; recording a failed action as executed would make an obligation `FULFILLED` by an action that never happened. `decide_next`, `admit` and `settle` of `parser/triel_host.py` keep this rule in code for a host that calls all three under one lock, keeps the record of the sequence that `admit` and `settle` return with the history, as it keeps the store, and saves the record that `admit` returns before the action goes. Once `admit` has let an action through, they hold every later action until `settle`, given the ticket of that action, records its outcome; the host records that the action was not executed only when it knows that, and `settle` refuses an outcome that comes a second time or with another ticket. `admit` also holds a decision made before the outcome of the previous action was settled, and `decide_next` holds a decision while the host clock is earlier than the execution of an action of the history. `decide` holds the action on a history out of turn, one in which an action was executed after a later action was decided; it sees only executed actions, so it finds this once both actions are in the history, and from then on it holds every action.
- **A string with a hidden character is not compared.** The library holds an action when a condition of its own monitors reads a value with a hidden character, also through `DEFAULT` or `PRESENT` (`factor PATH has the hidden character U+XXXX (NAME) at character N of the string`), or when such a string is one of its arguments (`argument K of S A has the hidden character ...`); `activation` holds on such a value at any path that the specification reads. The factor is left out of the data of the decision and of the record, whole, so the value never enters a trace or the history, and the hold ends when the host gives the right value, or the call is made again with the right argument. A reading of a factor with `MAX_AGE` with such a value is accepted without it: the store has `[time, null]` among its `accepted` readings and, under the key `refused` of the factor, `[time, "PATH has the hidden character ...", value]`, the value only to compare it with the next reading. The hold then ends when a right reading with a later time is accepted: an earlier one does not end it, one with the same time is a conflict, and the same reading again is none; the `null` is never written into a trace, and a derived factor `ON ARRIVAL` has the arrival of a refused reading, whose `arrive` entry stays without the factor. A record of the history with such an argument holds every action until a new mandate, since which action was executed is not known: `record K of the history (S A): argument N has the hidden character ...`. The library checks a value in this way only with the dict of its own store, whose key `read` names the paths that the conditions read: a dict without that key, of an older library, or with `read` changed by hand is not checked here, the value enters the store and every later trace, and `triel check` then refuses each of those traces with exit 1 ("Refusals and warnings") until the end of the mandate. For an effect that has happened, `decide` takes the last parameter `hidden`, a list (`None` by default): the reasons of a hidden character in a factor and in the arguments go into it, not among the reasons, so that the effect is recorded; with such an argument it returns no trace. The reason of a record of the history with a name that the specification does not declare goes into it too, and there is again no trace: a later effect is recorded, although such a record holds every action. Limits, as for `triel check` ("Refusals and warnings"): words that need U+200C or U+200D, emoji and text copied with U+00A0 or U+00AD are held; letters that look alike, a space or a letter case more and a string in another normalisation are not caught; a name as an argument is checked only as one that the specification does not declare (above); `parser/triel_eval.py` does not check; and the library leaves out without a reason a value with a hidden character that only an obligation or an invariant reads, or a condition of another action, so the trace of the decision has no value there.
- **Exit code 0 is not enough.** The action goes on only when the exit code is 0, the `LAST` line is for the last entry of the trace, its decisions are not empty and all `ALLOW`, and its monitors are exactly the `monitors` that `python3 parser/triel_to_core.py --actions SPEC` gives for the subject and the action: the monitor of a prohibition that names the action with arguments does not decide on the action named without them. An action that the host writes with arguments, which it declares to `spec_factors` of `parser/triel_host.py` (`declare=`), is decided by the monitors of `python3 parser/triel_to_core.py --actions --values SPEC` whose action (`monitor_values`) is that action with those arguments by the rule of the evaluator (`formal/core/CORE.md` 10.6, rule 14): a monitor of the same action with other values decides another action, and one that names the action without arguments, with another number of arguments or with an argument of another kind holds it. Arguments enumerate: a term decides only the values it names, so an action whose arguments no top-level prohibition names gets no decision and is held. The Python function `judge` of `parser/triel_host.py` checks these conditions and the next one (a prohibition inside a composite term) from what the host passes to it: the exit code of `triel check SPEC TRACE --last --json`, or `None` when the command did not answer within its timeout; its standard output and standard error; the trace; and the element of `--actions` for the subject and the action. It returns the reasons to hold the action, and the action goes on only when that list is empty. The adapter for Claude Code below uses it. `judge` does not check the other duties of the host: that the check is made before the action on every path, that the host builds the trace from its own records, and that the history holds executed actions only.
- **A prohibition inside a composite term holds the action.** No monitor decides such a prohibition, so exit code 0 says nothing about it: an action for which `--actions` gives a non-empty `composite_prohibitions` is held whatever the exit code. For an action with arguments, a composite term holds it only when one of the prohibitions of its list in `composite_values` (`--actions --values`) is that action, or names it with another shape; without `composite_values` every such term holds it.

The library `parser/triel_host.py` and the adapter below are not covered by the proof: they are checked by tests (`parser/test_host.py`, `hosts/claude-code/test_gate.py`, `hosts/claude-code/test_gate_args.py`).

#### Claude Code

`hosts/claude-code/` is an adapter for Claude Code: command hooks for PreToolUse, PostToolUse, PostToolUseFailure and PermissionDenied that follow this contract, and an example of the managed settings that deploy them ([`hosts/claude-code/README.md`](../hosts/claude-code/README.md)).

- The adapter checks only MCP tools. Every other path to an action of the specification, the built-in tools such as Bash and WebFetch, another MCP server that reaches the same backend, is closed by the configuration of the host: managed settings and `managed-mcp.json`.
- Of the exit codes of a command hook only 2 blocks a tool call; any other non-zero code, a hook that cannot start and a timeout are non-blocking errors: the call goes on ([hooks](https://code.claude.com/docs/en/hooks#exit-code-output)). `"onFailure": "block"` on the hook blocks the call in those cases too ([hooks](https://code.claude.com/docs/en/hooks#block-the-action-when-a-hook-fails)). In runs in Claude Code 2.1.323, a hook in shell form whose command was not found (exit code 127 of the shell), a hook in exec form whose program was not found, a hook that exited 1 and a hook that timed out let the call reach the MCP server without `onFailure`, and held it with `"onFailure": "block"`; the adapter exits 2 on every code of the command other than 0 and on every failure of its own, and its settings set `"onFailure": "block"`.
- When the check allows the call, the hook exits 0 and prints nothing: an `ALLOW` of the monitors is not the consent of the user, and the call goes on to the permission rules of Claude Code.
- The adapter needs Claude Code 2.1.295 or later, the first version with `onFailure`; its example settings require 2.1.323, for fixes of managed settings and of the sandbox ([`hosts/claude-code/README.md`](../hosts/claude-code/README.md)).

### The trace in JSON

A trace in JSON is a scenario of [`examples/core/README.md`](../examples/core/README.md#scenarios), written one to one: the same entries, times as ISO-8601 strings in UTC, and the same events, actions and values. Nothing else may appear: an unknown key, a key given twice or a missing key is an error. A file whose first character other than white space is `{` is read as JSON, any other as a `.scn` file. The JSON is converted to the scenario and checked by the same code, so both forms give the same evaluator input and the same report. This JSON, and the JSON of the report, is for now an internal format without a version number; a JSON Schema with a version of the format is planned ([`PLANNED.md`](../PLANNED.md)).

| `.scn` | JSON |
|---|---|
| `(scenario NAME (spec "PATH") ENTRY ...)` | `{"scenario": "NAME", "spec": "PATH", "entries": [ENTRY, ...]}` |
| `(entry "TIME" EVENT (data (FACTOR VALUE) ...))` | `{"time": "TIME", "event": EVENT, "data": {"FACTOR": VALUE, ...}}` |
| `(activate)`, `(tick)` | `{"kind": "activate"}`, `{"kind": "tick"}` |
| `(arrive FACTOR)` | `{"kind": "arrive", "factor": "FACTOR"}` |
| `(act SUBJECT ACTION POLARITY)` | `{"kind": "act", "subject": "SUBJECT", "action": ACTION, "polarity": "must"}` (or `"may"`, `"must_not"`) |
| `NAME`, `(NAME ARG ...)` (an action) | `"NAME"`, `{"name": "NAME", "args": [ARG, ...]}` |
| `(name X)` (an argument) | `{"name": "X"}` |
| `(bool true)`, `(bool false)` | `{"bool": true}`, `{"bool": false}` |
| `(int N)` | `{"int": N}`, a JSON integer |
| `(dec D)` | `{"dec": "D"}`, the decimal literal as a string, such as `"12.50"`, so that it stays exact |
| `(str "...")` | `{"str": "..."}` |
| `(time "TIME")` | `{"time": "TIME"}` |
| `(record (FIELD VALUE) ...)` | `{"record": {"FIELD": VALUE, ...}}` |

`PATH` is read as in a `.scn` file: in a clone, relative to the root of the repository; with the package installed, relative to the current directory (section "Installed with pip"). A name (`NAME`, `FACTOR`, `SUBJECT`, `FIELD`, `X`, the polarity) is one word, without white space, parentheses, `"` or `;`; a `.scn` file also accepts the subject and the polarity of an `act`, the factor of an `arrive` and the name of the scenario in quotes, such as `(act "agent x" ...)`, which has no form in JSON, but not the name of an action, of an argument, of a factor of `data` or of a field; the order of the keys of `data` and `record` is the order of the fields. The scenario `mandate_price_over_limit.scn` in JSON:

```json
{"scenario": "mandate_price_over_limit",
 "spec": "examples/core/merchant_mandate.triel",
 "entries": [
  {"time": "2026-11-10T09:00:00Z", "event": {"kind": "activate"},
   "data": {"budget_limit": {"dec": "5000.00"}, "reorder_point": {"int": 10}}},
  {"time": "2026-11-10T09:10:00Z", "event": {"kind": "tick"},
   "data": {"budget_limit": {"dec": "5000.00"}, "reorder_point": {"int": 10},
            "price_delta_pct": {"dec": "35.0"}, "price_change_approved": {"bool": false}}},
  {"time": "2026-11-10T09:10:01Z",
   "event": {"kind": "act", "subject": "agent", "action": "apply_price_change", "polarity": "must_not"},
   "data": {"budget_limit": {"dec": "5000.00"}, "reorder_point": {"int": 10},
            "price_delta_pct": {"dec": "35.0"}, "price_change_approved": {"bool": false}}}]}
```

### The report in JSON

With `--json` the report is a JSON array with one object per line of the text report, in the same order. Each object is the line taken apart into its words, with nothing added: the key `"line"` names the kind of line, and every other key is a word or a group of words of that line: a word of the line, such as `"kind": "MUST"`, or what a placeholder of the line in [`examples/core/README.md`, Output](../examples/core/README.md#output) stands for, under the key that the table below gives. Times, entries and the numbers of terms are JSON integers; every other word is a string, exactly as printed, but for those that the table gives as null or true (an action `pay(landlord, 1200)`, an amount `250.5`, a quoted value `"EU"` with its quotes). Converting each object back gives the line it came from; the command checks this for every line before it prints, and fails with exit code 1 otherwise.

| Line of `examples/core/README.md`, Output | JSON object |
|---|---|
| `SPEC <spec-name>` | `"line": "SPEC"`, `"name"`: `<spec-name>` |
| `METADATA <key> <value>` | `"line": "METADATA"`, `"key"`: `<key>`, `"value"`: `<value>` |
| `METADATA DID <s> <did>` | `"line": "METADATA"`, `"key": "DID"`, `"subject"`: `<s>`, `"did"`: `<did>` with its quotes |
| `METADATA PROVES <factor> <constraint>` | `"key": "PROVES"`, `"factor"`: `<factor>`, `"constraint"`: `<constraint>` |
| `METADATA BOUND_TO <factor> <s> <nonce>` | `"key": "BOUND_TO"`, `"factor"`: `<factor>`, `"subject"`: `<s>`, `"nonce"`: `<nonce>` |
| `METADATA POLARITY <factor> <number>`, `METADATA THRESHOLD <factor> <number>`, `METADATA SENSITIVITY_BOUND <factor> <number>` | `"key"`: the keyword, `"factor"`: `<factor>`, `"number"`: `<number>` |
| `METADATA SOURCE <factor> <s>` | `"key": "SOURCE"`, `"factor"`: `<factor>`, `"subject"`: `<s>` |
| `REJECTED: <constructs>` | `"line": "REJECTED"`, `"constructs"`: the list of the constructs of `<constructs>`, in the order of the line |
| `TIME ORDER REJECTED ENTRY <j>` | `"line": "TIME ORDER REJECTED"`, `"entry"`: `<j>` |
| `ACTIVATION OK`, `ACTIVATION REJECTED` | `"line": "ACTIVATION"`, `"result"`: `"OK"` or `"REJECTED"` |
| `BLOCK OK`, `BLOCK REJECTED` | `"line": "BLOCK"`, `"result"`: `"OK"` or `"REJECTED"` |
| `TYPES OK`, `TYPES ILL-TYPED ENTRY <j> FACTOR <factor>` | `"line": "TYPES"`, `"result"`: `"OK"` or `"ILL-TYPED"`; with `ILL-TYPED`, `"entry"`: `<j>`, `"factor"`: `<factor>` |
| `TERM <i> MUST <s> <a> DEADLINE <t> : <ob-status>`, `TERM <i> MUST <s> <a> DEADLINE NONE : <ob-status>` | `"line": "TERM"`, `"term"`: `<i>`, `"kind": "MUST"`, `"subject"`: `<s>`, `"action"`: `<a>`, `"deadline"`: `<t>`, or `null` for `NONE`, `"status"`: `<ob-status>` (below) |
| `TERM <i> MUST <s> <a> DEADLINE <t> ELSE <s2> <a2> DEADLINE <t2> : <else-status>`, `TERM <i> MUST <s> <a> DEADLINE <t> ELSE <s2> <a2> DEADLINE NONE : <else-status>` | as `MUST`, with `"fallback": {"subject": <s2>, "action": <a2>, "deadline": <t2> or null}`; `"status"`: `<else-status>`, which is `{"verdict": "FULFILLED"}`, `{"verdict": "PENDING"}`, or, after `ELSE`, `{"verdict": "ELSE", "fallback": ...}`, whose `"fallback"` is the verdict that follows `ELSE` (below) |
| `TERM <i> MUST_NOT <s> <a> : PENDING`, `TERM <i> MUST_NOT <s> <a> : BREACHED <t>`, `TERM <i> MUST_NOT <s> <a> : BREACHED <t> <actions>` | `"kind": "MUST_NOT"`, `"subject"`: `<s>`, `"action"`: `<a>`, `"status"`: a verdict (below) with `"actions"`: the list of the actions of `<actions>` (below), empty without them |
| `TERM <i> MAY <s> <a> : FULFILLED`, `TERM <i> MAY <s> <a> : PENDING` | `"kind": "MAY"`, `"subject"`: `<s>`, `"action"`: `<a>`, `"status"`: a verdict |
| `TERM <i> ON_BREACH <s> : BOUND <n>` | `"kind": "ON_BREACH"`, `"subject"`: `<s>`, `"bound"`: `<n>`, or `null` for `UNBOUND`, the word `Main.hs` prints when `bound_to` finds no norm for the handler, which no report has (`examples/core/README.md`, Output) |
| `TERM <i> COMPOSITE : DONE <x> INTERRUPTED <x> VIOLATED <x> STATUS <c-status>` | `"kind": "COMPOSITE"`, `"done"`, `"interrupted"`, `"violated"`: each `<x>`, `"YES"`, `"NO"` or `"UNKNOWN"`; `"status"`: `<c-status>`, which is `{"outcome": "VIOLATED", "entry": <j>}` (and so for `INTERRUPTED` and `DONE`), `{"outcome": "OPEN"}` or `{"outcome": "UNKNOWN"}` |
| `INVARIANT <inv-name> : T`, `INVARIANT <inv-name> : F`, `INVARIANT <inv-name> : U` | `"line": "INVARIANT"`, `"name"`: `<inv-name>`, `"value"`: `"T"`, `"F"` or `"U"` |
| `MONITOR <i> : NO ACTION`, `MONITOR <i> : <decisions>` | `"line": "MONITOR"`, `"term"`: `<i>`, `"decisions"`: a list of `{"entry": <j>, "decision": "BLOCK" or "ALLOW"}`, one for each decision of `<decisions>`, empty for `NO ACTION` |
| `LAST ENTRY <j> : NO DECISION`, `LAST ENTRY <j> : <last-decisions>` | `"line": "LAST"`, `"entry"`: `<j>`, `"decisions"`: a list of `{"term": <i>, "decision": "BLOCK" or "ALLOW"}`, one for each decision of `<last-decisions>`, empty for `NO DECISION` |

The parts of a `TERM` line, after the placeholders `<ob-status>`, `<else-status>`, `<actions>` and `<continuation>` of `examples/core/README.md`, Output:

- a verdict, `FULFILLED`, `PENDING` or `BREACHED <t>`: `{"verdict": "FULFILLED"}`, `{"verdict": "PENDING"}`, `{"verdict": "BREACHED", "time": <t>}`;
- `<ob-status>`: a verdict; after `BREACHED <t>`, also `"actions"`, the list of the actions of `<actions>`, empty without them, and `"continuation"`: `<continuation>`, one of `{"continuation": "CLOSED"}`, `{"continuation": "TERMINATED"}`, `{"continuation": "CURE"}` with the keys of a verdict, `{"continuation": "ESCALATED", "subject": <s>}` with the keys of a verdict;
- an action of `<actions>`: `NOTIFY <s>` is `{"action": "NOTIFY", "subject": <s>}`; `PENALTY <amount>` is `{"action": "PENALTY", "amount": <amount>}`; `PENALTY <amount> CAPPED` is `{"action": "PENALTY", "amount": <amount>, "capped": true}`; `PENALTY UNDEFINED` is `{"action": "PENALTY", "undefined": true}`; `PENALTY NEGATIVE <amount>` is `{"action": "PENALTY", "negative": true, "amount": <amount>}`.

The first lines of the example above, with `--json`:

```json
[
{"line": "SPEC", "name": "merchant_mandate"},
{"line": "METADATA", "key": "PROVENANCE_REQUIRED", "value": "true"},
...
{"line": "TERM", "term": 1, "kind": "MUST_NOT", "subject": "agent", "action": "apply_price_change", "status": {"verdict": "BREACHED", "time": 1794301801, "actions": [{"action": "NOTIFY", "subject": "owner"}]}},
...
{"line": "MONITOR", "term": 1, "decisions": [{"entry": 2, "decision": "BLOCK"}]},
...
{"line": "LAST", "entry": 2, "decisions": [{"term": 1, "decision": "BLOCK"}]}
]
```
