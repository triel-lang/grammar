# Artifact: the TRIEL 2.5.1 core in Isabelle/HOL

## What this is

This artifact reproduces the machine-checked results and the executable checks
behind the paper. It contains:

- `formal/core/`: the core of TRIEL 2.5.1 (the errata to 2.5) in Isabelle/HOL, with the derived factors
  planned for version 2.6 (section 12 of `CORE.md`), 16 theories (session
  `TRIEL_Core`). All theorems are proved; there is no `sorry`, `oops` or
  `axiomatization`.
- `formal/checks/`: the session `TRIEL_Core_Checks` (`No_Oracles.thy`), built on top of `TRIEL_Core`, which checks that no named theorem of the theories of `formal/core/ROOT` depends on an oracle, except the equations of the Quickcheck generators (`full_exhaustive`, `narrowing`) which Isabelle/HOL generates for a datatype and asserts with the oracle `Pure.skip_proof` instead of proving them; no other named theorem depends on them.
- `evaluator/`: an evaluator of the core. Its Haskell code
  (`evaluator/generated/TRIEL.hs`) is exported by Isabelle from
  `formal/core/TRIEL_Derived_Exec.thy`: the evaluator `run_xe`, which is `run` of
  `formal/core/TRIEL_Exec.thy` when its input gives no derived factor;
  `evaluator/Main.hs` only reads the input and prints the report.
- `parser/`: the reference parser of the TRIEL 2.5 grammar (which 2.5.1 does
  not change), the translator
  `parser/triel_to_core.py` from TRIEL specifications to terms of the core, and
  the command `parser/triel.py` (`triel check`), which runs the translator and
  the evaluator on a trace and prints the report as text or JSON.
- `examples/`: 63 TRIEL specifications, 138 scenarios in `examples/core/scenarios`
  (implementation traces
  with expected reports written by hand, except four that are the evaluator's
  output, checked against a derivation by hand), and 30 cases of the evaluator
  with derived factors, written in its input format and, 23 of them, also as
  specifications with the block `DERIVED` (`examples/core/derived`), and two
  worked examples in three specifications, with 78 scenarios that their own
  scripts write and check (`examples/quantum_era`), and a worked example of
  short lets in two specifications, with 24 scenarios that its own scripts write
  and check (`examples/short_lets`).
- `artifact/`: the Docker image (`Dockerfile`), the script that runs the checks
  of three CI workflows, with the exceptions listed below (`run.sh`), and the
  Isabelle session `TRIEL_Paper`
  (`isabelle/Paper_Theorems.thy`), which lists by name 107 theorems, every theorem cited
  in the paper and more, the 21 definitions that the
  formal sections of the paper restate and the 5 functions of the evaluator that
  the paper names; and `bench.sh`, which measures the time and the memory of the
  translation of a trace and of the evaluator on generated traces (not a step
  of `run.sh`).
- `artifact/comparison/`: the running example `core_invoice_agent` in Cedar and
  Dogwood, with the recorded outputs of cedar-policy-cli 4.14.0 and dogwood
  1.1.0 and a script that repeats the runs (`artifact/comparison/README.md`).
  The tools need network access to install, so this is not a step of `run.sh`.

`artifact/run.sh` runs, in one command, every check of the repository's CI
workflows `isabelle.yml`, `evaluator.yml` and `parse-examples.yml` except: in
`isabelle.yml`, the jobs build-log (the build with the PDF document), afp,
afp-2026 and afp-2026-lint (the build and the lint of the copy for the Archive
of Formal Proofs that `tools/make_afp_copy.sh` writes); in `evaluator.yml`, the
tests of the command line of the parser (`parser/test_parser_cli.py`), the
check of the corpus of the translator (`parser/test_corpus.py`), the test of
the documentation for AI agents (`parser/test_skill.py`), the tests of the
trace of a host (`parser/test_host.py`) and of the adapter for Claude Code
(`hosts/claude-code/test_gate.py`, `test_gate_args.py` and
`test_gate_mapped.py`), the job check-desktop (the tests, the cases, the
scripted run and the time of the example of a desktop,
`hosts/claude-code/desktop`), the tests of the checks of CI
(`tools/test_ci61.sh`), the check of the workflow files
(`tools/check_workflows.py`) and the check of the imports of the code that a
host runs (`tools/check_no_network.py`, with its tests); in
`parse-examples.yml`, the check that the table of hidden characters
`parser/hidden_characters.txt` is what `tools/make_hidden_table.py` makes and
has the version of Unicode that `formal/core/CORE.md` names, the check of
hidden characters in the files of the repository
(`tools/check_hidden_characters.py`, with its tests), the tests of the download
of the licence texts of the wheel (`packaging/test_check_evaluator.py`), the
tests of the generator of the lemmas of the derived cases
(`tools/test_derived_cases_to_isabelle.py`) and the job hidden-table
(`tools/test_hidden_table.py` on Python 3.10, 3.11, 3.12 and 3.13).
It then builds `TRIEL_Paper` and prints a
summary whose numbers are all computed by the run.

The artifact does not build the bridge from the core to MFOTL in
`formal/mfotl` (the workflow `mfotl.yml` builds it, with sessions of the
Archive of Formal Proofs), nor the theories in `formal/evidence`,
`formal/status` and `formal/derived_cases`; the anonymous archive (section
"Anonymous archive") leaves all four folders out.

## Requirements

- x86-64 Linux host (or any Docker host that runs `linux/amd64` images) with
  Docker 20.10 or later.
- CPU: 4 cores recommended; Isabelle uses up to 4 threads.
- Memory: 10 GB. The memory peak is the clean Isabelle build of `TRIEL_Core`
  (Poly/ML and the Isabelle/Scala process); the memory measured is that charged
  to the container (its cgroup, page cache included). With Isabelle2025-2 using
  4 threads, for version 2.5.1 on a 4-core machine with 16 GB, it reached 8.2
  GiB in a run without a limit; with the container limited to 10 GiB
  (`--memory=10g`) the build passed in each of three runs, with peaks of 7.0 to
  7.8 GiB; at 8 GiB it was killed for lack of memory in two of four runs. All
  other steps stay below 2 GiB. On GitHub-hosted runners (4 cores, 15.6 GiB)
  without a limit, where Isabelle2025-2 used 2 threads (as the build logs
  state), the workflow `.github/workflows/artifact.yml` read peaks from 6.73 to
  7.42 GiB in the nineteen runs listed under "Times on GitHub-hosted runners"
  below; it keeps the value as `memory-peak.txt` with the logs of the run.
- Docker Desktop on macOS or Linux, or on Windows with the Hyper-V backend: set
  the memory limit to at least 10 GB in Settings → Resources → Advanced. Docker
  Desktop on Windows with the WSL 2 backend: set `memory=10GB` in the `[wsl2]`
  section of `%UserProfile%\.wslconfig`, then run `wsl --shutdown`.
- Disk: 10 GB for the image (3.1 GB compressed download, the same size for
  `docker save | gzip`), and about 0.2 GB inside the container for a run.
- Network: only to build the image (base images, Ubuntu packages and Python
  wheels). Running the image needs no network; the measured run used
  `--network none`.

Measured on a 4-core x86-64 virtual machine with 16 GB of memory:

| Phase | Time |
|---|---|
| Download of the two base images | 2 min |
| Image build (`docker build`), without cache | 3 min |
| `run.sh`, all 11 steps | 21 min |
| of which: clean Isabelle build of `TRIEL_Core` | 2 min |
| of which: the scenarios | 3.5 min |
| of which: translator and driver tests (pytest) | 8.5 min |
| of which: parsing of the examples with the ambiguity check | 4 min |
| of which: ambiguity regression tests | 2 min |
| of which: excerpts of the documents | 14 s |
| of which: session `TRIEL_Paper` (on the heap of `TRIEL_Core`) | 12 s |

The times of `run.sh` in the table are those of version 2.5.1 (47 scenarios, 27
examples), measured with the container limited to 10 GiB; the download and the
image build were measured for version 2.5, with the same `Dockerfile`. These
runs, and the runs on GitHub-hosted runners below, were made before the steps
12 to 15 of `run.sh` (the conformance suite and the check for oracles) were
added, with steps 01 to 11.

### Times on GitHub-hosted runners

The job `artifact` of `.github/workflows/artifact.yml` builds the image and
runs `run.sh` on every push to `main`, on a GitHub-hosted runner (the label
`ubuntu-latest` in #56 to #59, `ubuntu-24.04` from #60), and reads the memory
peak of the container. The nineteen runs
below are those, from the first run that read the memory peak (#56) to the
run #176 of this version, in which `run.sh` passed all 11 steps; the runs #56
to #75 are of sources with 28 examples and 54 scenarios, the runs #169 and
#176 of the sources of this version, with 32 examples and 97 scenarios. Over
these runs:

| Phase | Range over the nineteen runs |
|---|---|
| Job `artifact` (disk clean-up, image build and `run.sh`) | 16:14 to 38:28 min |
| Image build (`docker build`, base images included) | 1:14 to 2:18 min |
| `run.sh`, all 11 steps | 766 to 1855 s (12.8 to 30.9 min) |
| of which: clean Isabelle build of `TRIEL_Core` | 85 to 250 s |
| of which: the scenarios | 124 to 389 s |
| of which: translator and driver tests (pytest) | 318 to 873 s |
| of which: parsing of the examples with the ambiguity check | 123 to 247 s |
| of which: ambiguity regression tests | 67 to 118 s |
| Memory peak of the container | 6.73 to 7.42 GiB |

| Run | Date (UTC) | Theories | Job `artifact` | Image build | `run.sh` | Memory peak |
|---|---|---:|---:|---:|---:|---:|
| #56 | 2026-10-26 | 12 | 23:26 | 2:18 | 1175 s | 6.94 GiB |
| #57 | 2026-10-26 | 12 | 23:29 | 2:13 | 1213 s | 7.15 GiB |
| #58 | 2026-10-26 | 12 | 23:05 | 2:06 | 1202 s | 7.03 GiB |
| #59 | 2026-10-26 | 12 | 23:39 | 2:08 | 1186 s | 6.95 GiB |
| #60 | 2026-10-27 | 12 | 20:59 | 1:14 | 1141 s | 6.91 GiB |
| #61 | 2026-10-27 | 12 | 16:14 | 1:38 | 766 s | 6.93 GiB |
| #62 | 2026-10-27 | 12 | 21:17 | 1:15 | 1156 s | 7.02 GiB |
| #63 | 2026-10-27 | 12 | 22:34 | 1:14 | 1214 s | 7.05 GiB |
| #67 | 2026-10-27 | 13 | 19:53 | 1:42 | 931 s | 6.95 GiB |
| #68 | 2026-10-27 | 13 | 22:53 | 1:18 | 1201 s | 7.04 GiB |
| #69 | 2026-10-27 | 13 | 19:03 | 1:48 | 951 s | 6.74 GiB |
| #70 | 2026-10-27 | 13 | 18:42 | 1:44 | 889 s | 7.12 GiB |
| #71 | 2026-10-27 | 13 | 21:30 | 1:45 | 1054 s | 6.73 GiB |
| #72 | 2026-10-27 | 13 | 18:25 | 1:42 | 891 s | 6.96 GiB |
| #73 | 2026-10-27 | 13 | 22:36 | 1:17 | 1221 s | 7.05 GiB |
| #74 | 2026-10-27 | 13 | 16:30 | 1:41 | 770 s | 7.20 GiB |
| #75 | 2026-10-27 | 13 | 23:28 | 1:21 | 1219 s | 7.01 GiB |
| #169 | 2026-11-05 | 14 | 34:00 | 1:20 | 1855 s | 7.07 GiB |
| #176 | 2026-11-05 | 14 | 38:28 | 1:31 | 1803 s | 7.42 GiB |

Runs #61 to #63 are of the same commit. #67 to #73 are of drafts of this
version with the new theory before its last three theorems (646 statements,
57 paper theorems): #68 and #69 of one tree, #70 and #71 of a second, #72 and
#73 of a third, which differ in documentation and in the checks of the
anonymous archive. #74 and #75 are of one tree with all of it (658
statements, 60 paper theorems); since then the sources differ in
documentation, in 10 theorems already proved and added to the list,
in the example `gdpr_art33_notification` with its six scenarios, in the
translation of conditions into the composition algebra (decision 35 of
`formal/core/CORE.md`, 20 proved statements and 5 listed theorems), in the
stability of verdicts under more data (decision 36, 58 proved statements and
12 listed theorems) and in the monitor as a function on traces (decision 37,
28 proved statements and 14 listed theorems) and in five theorems cited in the
paper and added to the list, 764 proved statements and 106
listed theorems in all, whose runs are not in the table. On these sources (29
examples, 60 scenarios), three runs of the job `artifact` on 30 October 2026, on
`ubuntu-24.04` runners with 4 CPUs and 15.6 GiB, took for `run.sh`, from the
line with the CPUs to the line `RESULT: all 11 steps passed`: 1125 s, 1265 s and
1308 s, with memory peaks of 6.87, 7.11 and 7.02 GiB (the last two of one tree). Since
then one theorem already proved (`present_free_equitone_nd`) and five
functions have been added to the list. On these sources with the list complete (107 listed
theorems), two runs of the job `artifact` on 3 November 2026, on the same
runners, took 1009 s and 823 s for `run.sh` and 20:55 and 17:08 min for the
whole job, with memory peaks of 7.07 and 6.79 GiB. Since then the examples
`sensor_overheat`, `merchant_mandate` and `merchant_low_stock` with 37
scenarios have been added (32 examples, 97 scenarios, 405 translator and
driver tests); their runs are not in the table. In the runs #64 to #66 of drafts of this version, `run.sh` failed in
the step pytest: the test that every name in backquotes in `CORE.md` is defined
in the theories failed on the name of a file, since corrected; they are not in
the table. In November 2026 the theory `TRIEL_Signals.thy` was added
(continuous signals between samples, section 11 of `formal/core/CORE.md`), 14
theories and 984 proved statements after the changes of its independent
review; the runs #169 (the tree
before the review, with 960 statements) and #176 (after it) of the job `artifact`
are in the table. Since then the example `purpose_limitation_gate` with four
scenarios has been added (33 examples, 101 scenarios, 413 translator and driver
tests); its runs are not in the table. In the same month the command
`triel check` (`parser/triel.py`) was added with the 512 tests of
`parser/test_triel_check.py`, which the step pytest runs with those of the
translator (925 translator and driver
tests); its runs are not in the table. Since then the translator rejects `==`
and `!=` between values of different types and two invariants with one name,
and the evaluator and the drivers read and write UTF-8 whatever the locale (483
tests of `parser/test_triel_to_core.py` and 514 of `parser/test_triel_check.py`,
997 translator and driver tests); their runs are not in the table. Since then the
example `treasury_mandate` with 26 scenarios has been added (34 examples, 127
scenarios, 536 tests of `parser/test_triel_to_core.py` and 618 of
`parser/test_triel_check.py`, 1154 translator and driver tests); its runs are
not in the table. In December 2026 the package `triel` (`packaging/`) was
added, and with it 21 tests in `parser/test_triel_check.py` (536 tests of
`parser/test_triel_to_core.py` and 639 of `parser/test_triel_check.py`, 1175
translator and driver tests); their runs are not in the table. Since then the
example `data_tracker_audit` with 11 scenarios has been added (35 examples,
138 scenarios, 558 tests of `parser/test_triel_to_core.py` and 684 of
`parser/test_triel_check.py`, 1242 translator and driver tests); its runs are
not in the table. Since then the translator rejects a specification with a
hidden character (642 tests of `parser/test_triel_to_core.py` and 688 of
`parser/test_triel_check.py`, 1330 translator and driver tests); its runs are
not in the table. Since then a specification can declare derived factors in a
block `DERIVED` (58 examples, 756 tests of `parser/test_triel_to_core.py` and
688 of `parser/test_triel_check.py`, 1444 translator and driver tests); its runs
are not in the table. Since then the two worked examples of
`examples/quantum_era`, in three specifications, have been added (61 example
specifications); step 12 runs their 78 scenarios, about five minutes on two
processors, and step 14 their two probes; its runs are not in the table. Since
then the worked example of `examples/short_lets`, in two specifications, has
been added (63 example specifications); step 12 runs its 24 scenarios, about one
minute on two processors, and step 14 its two probes; its runs are not in the
table. Since then the translator and `triel check` refuse more, each with its
tests (1155 tests of `parser/test_triel_to_core.py` and 743 of
`parser/test_triel_check.py`, 1898 translator and driver tests); their runs are
not in the table. The time on a shared runner varies from run to run, and so
does its CPU.

## Running

From the root of the repository (or of the unpacked archive):

```bash
docker build -f artifact/Dockerfile -t triel-artifact .
docker run --rm triel-artifact
```

The second command runs `artifact/run.sh`. It copies the repository to a
scratch directory inside the container and runs every step there, so nothing
in the image is modified. It exits with 0 if every step passed. To keep the logs
on the host:

```bash
mkdir -p results && chmod 777 results
docker run --rm -e RESULTS_DIR=/results -v "$PWD/results:/results" triel-artifact
```

`results/` then holds one log per step, `summary.txt`, `classification.txt`,
`paper_theorems.txt`, `no_oracles.txt` and the reports of the scenarios (`scenarios/*.out`).

Expected end of the output:

```
=== Summary
theories checked by Isabelle (TRIEL_Core)    16 (.thy files in formal/core: 16)
proved statements (lemma/theorem/corollary)  1354
paper theorems found, without oracles        107 of 107
named facts of TRIEL_Core without oracles    4885 (excluded: 60 Quickcheck generator facts with Pure.skip_proof)
scenarios matching .expected                 138 of 138
examples accepted by the core                58 of 63
translator and driver tests (pytest)         1898 passed in ...
examples parsed with one derivation          63 of 63
ambiguity regression checks passed           300
document excerpts conforming to the grammar  17
wall-clock time                              ...
...
RESULT: all 15 steps passed
```

For a shell in the image, with Isabelle, GHC and Python on the `PATH`:

```bash
docker run --rm -it --entrypoint bash triel-artifact
```

### The steps of run.sh

| Step | What it checks | CI workflow |
|---|---|---|
| 01-no-sorry | no `sorry`, `oops`, `axiomatization` in `formal/core/*.thy` and `artifact/isabelle/*.thy`; no `quick_and_dirty` or `skip_proofs` in the `ROOT` files | isabelle.yml |
| 02-isabelle-build | clean build of `TRIEL_Core` (`isabelle build -b -c -e -v -D formal/core`), which also exports the evaluator code | isabelle.yml, evaluator.yml |
| 03-exported-code | the exported code is identical to `evaluator/generated/` | evaluator.yml |
| 04-build-evaluator | GHC builds `evaluator/triel-eval` from the exported code and `Main.hs` | evaluator.yml |
| 05-classification | the translator classifies every example as in `examples/core/classification.expected` | evaluator.yml |
| 06-scenarios | every scenario gives exactly its `.expected` report | evaluator.yml |
| 07-pytest | the tests of the translator and the driver, and of `triel check` | evaluator.yml |
| 08-parse-examples | every example parses with exactly one derivation | parse-examples.yml |
| 09-ambiguity-tests | the ambiguity regression tests and the LALR(1) check of the grammar | parse-examples.yml |
| 10-document-excerpts | every TRIEL excerpt of the documents, every grammar excerpt of `TECHNICAL_REPORT.md` and every usage example of the grammar file conforms to the grammar, and every folder of `formal/` is named in `README.md`, `LICENSE.md`, `AGENTS.md` and this file | parse-examples.yml |
| 11-paper-theorems | the session `TRIEL_Paper` builds: each of the 107 names is a theorem of `TRIEL_Core` that depends on no oracle, and each of the 21 definitions and 5 functions exists | — |
| 12-conformance | the conformance suite (`examples/core/conformance/run.py`) with the reference implementation, on the levels `verdicts` and `monitor`, the cases of derived factors (`examples/core/derived/run.py`), and the scenarios of the worked examples of `examples/quantum_era` (`examples/quantum_era/run.py`) and of `examples/short_lets` (`examples/short_lets/run.py`) | evaluator.yml |
| 13-conformance-manifest | `examples/core/conformance/manifest.json` names the committed evaluator and exactly the scenarios on disk, each with the specification it names and its expected report; the sha256 of every file it lists matches; every level has lines, each with a word; and every expected report has a line of every level | evaluator.yml |
| 14-conformance-self-check | `run.py` passes a command that prints the expected reports, on both levels, fails a command that prints nothing, on both levels, and passes a command that prints the expected reports without the `MONITOR` lines on the level `verdicts` and fails it on the level `monitor`; `examples/core/derived/run.py` fails an evaluator that prints nothing; every script of `examples/quantum_era` and of `examples/short_lets` fails with an evaluator that prints nothing and on its probe scenario | evaluator.yml |
| 15-no-oracles | the imports of `formal/checks/No_Oracles.thy` are the theories of `formal/core/ROOT`; the session `TRIEL_Core_Checks` builds on the heap of `TRIEL_Core`: no named theorem of these theories depends on an oracle, except the equations of the Quickcheck generators (`full_exhaustive`, `narrowing`) which Isabelle/HOL generates for a datatype and asserts with the oracle `Pure.skip_proof` instead of proving them, and no other named theorem depends on them; the theories in `no_oracles.txt` are those of `ROOT` | isabelle.yml |

As in CI, the PDF document of `TRIEL_Core` is switched off (it needs LaTeX):
step 02 applies the same `sed` to the scratch copy of `formal/core/ROOT` as the
CI workflows do. Proof checking is not affected. The job `build-log` of
`isabelle.yml` is not a step: it makes the log `formal/core/build.log`, with the
PDF document, and checks nothing that the other steps do not.

The number of proved statements is counted by `artifact/count_statements.py`:
the commands `lemma`, `theorem` and `corollary` (and `proposition`,
`schematic_goal`, of which there are none) in `formal/core/*.thy`, outside
comments, quotations and text blocks.

## Speed of the translation and of the evaluator: bench.sh

`artifact/bench.sh` measures, on generated traces of growing length, the time
and the memory of the two programs that check a trace. It is not a step of
`run.sh`. In the image:

```bash
mkdir -p bench-results && chmod 777 bench-results
docker run --rm -e RESULTS_DIR=/results -v "$PWD/bench-results:/results" \
  --entrypoint artifact/bench.sh triel-artifact
```

- **Traces.** `artifact/bench_trace.py` writes, with the fixed seed 20261027,
  scenarios of 10^2, 10^3, 10^4, 10^5 and 10^6 entries for
  `examples/core/core_invoice_agent.triel` and for
  `examples/core/core_sequence.triel`, whose three terms are composite; the
  file describes what the entries contain. The traces are written to a scratch
  directory and removed, never committed; `traces.sha256` lists their SHA-256.
- **Two phases, measured apart.** *translate* is
  `python3 parser/triel_eval.py SCENARIO --input`: Python starts, the
  specification is parsed (lark) and translated (`triel_to_core.py`), both once
  whatever the length of the trace, and the scenario is read and the input of
  the evaluator written to a file. *evaluate* is `evaluator/triel-eval` on that
  file.
- **Statistics.** Each point is run 5 times: the median, the minimum and the
  maximum of the wall-clock times, and as peak memory the largest "Maximum
  resident set size" that `/usr/bin/time -v` reports over the runs.
- **Limit.** Every run is started under `timeout 120` (`timeout 60` from 10^6
  entries). A point that does not finish is reported as `timeout`, with no
  time, and all longer traces of that example are skipped (`skipped`) in both
  phases.
- **Output** in `RESULTS_DIR`: `bench.csv`, `bench.md` (the same as a Markdown
  table), `runs.csv` (every run), `machine.txt` (CPU, cores, memory, kernel,
  GHC, Python, lark), `traces.sha256` and the reports of the evaluator. The job
  `bench` of `.github/workflows/artifact.yml` runs it in the same image on every
  push to `main`, on a runner of its own, and keeps the results as the artifact
  `bench-results` of the run.

Results of the job `bench` in the ten runs #66 to #75 of the workflow
(2026-10-27), with the sources of that date, on GitHub-hosted runners with 4
cores and 15.6 GiB: an AMD EPYC
7763 in #66 and #71 to #75, an AMD EPYC 9V74 in #67 and #70, an AMD EPYC 9V45
in #68 and #69; GHC 9.6.7, Python 3.12.3, lark 1.3.1. The evaluator has since
been exported again (with the `MONITOR` lines, 2026-10-30) and its `Main.hs`
has changed, and so have `parser/triel_eval.py` and `parser/triel_to_core.py`.
The table has not been updated since: the job `bench` runs `bench.sh` on the
current sources on every push to `main`, and its results are in the artifact
`bench-results` of each run, not in this table. The runs #68 to #75
printed the same `traces.sha256`; #66 and #67 ran the same `bench_trace.py`
with the same seed, before `bench.sh` printed the hashes. For each point the
table gives the median of its 5 runs as a range over the ten CI runs, the
minimum and maximum of all 50 runs, and the peak memory:

| Example | Entries | Phase | Median, s | All runs, s | Peak memory, MiB |
|---|---:|---|---:|---:|---:|
| core_invoice_agent | 10^2 | translate | 2.19–3.98 | 2.16–4.08 | 52.0–52.2 |
| core_invoice_agent | 10^2 | evaluate | 0.012–0.014 | 0.012–0.015 | 9.2–9.5 |
| core_invoice_agent | 10^3 | translate | 2.24–3.98 | 2.19–4.02 | 56.5–56.9 |
| core_invoice_agent | 10^3 | evaluate | 0.093–0.174 | 0.093–0.185 | 15.7–17.8 |
| core_invoice_agent | 10^4 | translate | 2.73–4.75 | 2.67–4.81 | 92.1–92.4 |
| core_invoice_agent | 10^4 | evaluate | timeout (120 s) in all ten | | |
| core_invoice_agent | 10^5, 10^6 | both | skipped | | |
| core_sequence | 10^2 | translate | 2.05–3.88 | 2.01–3.98 | 49.4–50.1 |
| core_sequence | 10^2 | evaluate | 0.022–0.053 | 0.022–0.063 | 10.0–10.2 |
| core_sequence | 10^3 | translate | 2.09–3.93 | 2.02–3.96 | 53.2–53.4 |
| core_sequence | 10^3 | evaluate | 13.0–29.0 | 12.5–29.4 | 12.7–12.9 |
| core_sequence | 10^4 | translate | 2.37–4.41 | 2.31–4.48 | 72.7–72.9 |
| core_sequence | 10^4 | evaluate | timeout (120 s) in all ten | | |
| core_sequence | 10^5, 10^6 | both | skipped | | |

These measurements were taken before the code equations of `formal/core/CORE.md`, section 12.2, were added; the times of the current evaluator on traces of up to 128,000 entries are in `formal/core/CORE.md`, section 12.4.

What these measurements show, and nothing beyond them:

- **On these traces, the time of the evaluator grows faster than linearly
  with their length.** For `core_invoice_agent`, ten times more entries took
  7.2 to 13.4 times longer from 10^2 to 10^3 entries (the ratio of the medians
  within each CI run; at 10^2 entries the medians are only 12 to 14 ms, so the
  ratio is coarse), and the trace of 10^4 entries did not finish within 120 s, more
  than 689 times the largest median at 10^3. For `core_sequence`, from 10^2 to
  10^3 entries the median grew 403 to 675 times within each CI run, and 10^4
  entries did not finish within 120 s. So no trace of 10^5 or 10^6 entries was
  run, and there is no time for them.
- The peak memory of the evaluator stayed below 18 MiB up to 10^3 entries.
  `runs.csv` also records the memory a run had reached when it timed out.
- The translation took 2.0 to 4.8 s per run at every length measured, 10^2 to
  10^4 entries, already 2.0 to 4.1 s at 10^2; its peak memory grew from about
  50 MiB to 92 MiB.
- Between runners the medians differ by a factor of up to 1.9 (translation)
  and 2.4 (evaluation; 2.2 at 10^3 entries): the absolute times depend on the
  machine.

## Claims of the paper

Every claim below is checked by `docker run --rm triel-artifact`. The commands
in the second column read the logs of a run with `RESULTS_DIR` (see Running).
Statements are printed in Isabelle's ASCII notation (`\<Longrightarrow>` is ⟹,
`\<sqsubseteq>` is ⊑); they are the statements in the theories, with schematic
variables `?x`.

| Claim | Command | Expected output |
|---|---|---|
| The core is machine-checked: 16 theories, 1354 proved statements, no unproved or assumed results | `grep -E '^(theories\|proved)' results/summary.txt`; `cat results/01-no-sorry.log` | `16 (.thy files in formal/core: 16)`, `1354`; `no sorry, oops or axiomatization ...` |
| The evaluator is the code exported from the checked theories | `cat results/03-exported-code.log` | `evaluator/generated is the exported code` |
| The evaluator gives the expected report on every scenario | `grep -c '^ok ' results/06-scenarios.log` | `138` |
| 58 of the 63 example specifications are inside the core | `grep -c ': ACCEPTED$' results/classification.txt`; `grep REJECTED results/classification.txt` | `58`; `execute_renaming.triel: REJECTED: EXECUTE`, `prohibition_continuation.triel: REJECTED: §2.6 defines continuations only for obligations`, and three specifications of `examples/core/derived` that the translator must reject (`error_calendar_period`, `error_repeated_name`, `limit_stale_amount`) |
| Every listed theorem (every theorem cited in the paper, and more) exists under its name and depends on no oracle | `tail -1 results/paper_theorems.txt` | `Paper theorems without oracles: 107` |
| No named theorem of the 16 theories depends on an oracle, except the equations of the Quickcheck generators (`full_exhaustive`, `narrowing`) which Isabelle/HOL generates for a datatype and asserts with the oracle `Pure.skip_proof` instead of proving them; no other named theorem depends on them | `grep '^Named facts of TRIEL_Core' results/no_oracles.txt` | `Named facts of TRIEL_Core without oracles: 4885 (excluded: 60 Quickcheck generator facts with Pure.skip_proof)` |
| Finality of verdicts: a definite verdict of a prohibition or of an invariant without a deadline does not change when the trace is extended, and on a trace (times that do not decrease) neither does a definite verdict of an obligation with a deadline or of EVENTUALLY … WITHIN, nor the status of an obligation with a breach handler once the window of the obligation and the window of the handler's continuation (`CURE_BY` or `ESCALATE_TO`) are decided (`handle_breach_final`); the evaluator rejects a list of observations whose times decrease, so for `run` a decided line stays the same when observations are appended, unless the longer list is rejected for its time order or its types. A property of the design | `grep -A1 -E '\.(ob_verdict_final\|pr_verdict_final\|inv_final\|sinv_final\|handle_breach_final\|run_final\|time_order_rejected)$' results/paper_theorems.txt` | `TRIEL_Breach.ob_verdict_final`, `TRIEL_Breach.pr_verdict_final`, `TRIEL_Invariants.inv_final`, `TRIEL_Invariants.sinv_final` (EVENTUALLY … WITHIN), `TRIEL_Breach.handle_breach_final` (breach handlers), `TRIEL_Exec.run_final`, `TRIEL_Exec.time_order_rejected`, each with its statement, e.g. `inv_eval ?\<iota> ?\<pi> = Some ?b \<Longrightarrow> inv_eval ?\<iota> (?\<pi> @ ?\<rho>) = Some ?b` |
| Two obligations in sequence need two actions; a prohibition in a composite term can be violated, and, on a trace whose times do not decrease, its trace semantics agrees with its verdict; the status of a composite term (read on the first prefix that violates the term or ends it, Done or Interrupted, by an executed action; conservative when a prefix has several readings) is final and, for a term without AND, sound, Violated before Done is needed, and the modes of the traces refine the denotation; for a term without AND, a violated prefix is reported as a violation at that entry or before it unless the status is unknown, which needs UNLESS, or the term ended earlier, Done or Interrupted, by an executed action before any reading had reached a prohibition, and this exception cannot be dropped; for such terms, consequences for a prohibition after a reading has reached one, at the end of a sequence (no exception when the first part has no UNLESS and no AND) and in a branch of OR (no exception but an unknown status) | `grep -A1 -E '\.(must_then_must_two_actions\|violated_reachable\|then_mustnot_violated\|mustnot_violated_breach\|breach_mustnot_violated\|status_final\|status_sound\|violation_over_done\|fden_den\|then_mustnot_held\|then_mustnot_status\|status_no_missed_violation\|reached_prohibition_watched\|then_mustnot_watched\|or_mustnot_watched\|violation_after_completion)$' results/paper_theorems.txt` | the sixteen theorems with their statements |
| Stability of the values of conditions: a definite value T or F of a condition without PRESENT and DEFAULT, on flat states and on nested data, and of a condition built from equitone atoms, does not change when the data is extended. This is about conditions, not about the verdicts of norms over time | `grep -A1 -E '\.(T2_monotone\|T2_nd_monotone\|present_free_equitone\|verdict_stable\|verdict_stable_nd\|cond_equitone)$' results/paper_theorems.txt` | `TRIEL_Core.T2_monotone`, `TRIEL_ND.T2_nd_monotone`, `TRIEL_Ex.present_free_equitone`, `TRIEL_Indicators.verdict_stable`, `TRIEL_Indicators.verdict_stable_nd`, `TRIEL_Indicators.cond_equitone` with their statements |
| PRESENT and DEFAULT are the exceptions: each breaks monotonicity and stability (DEFAULT for a value type with two different values); PRESENT is the total indicator E | `grep -A3 -E '\.(T3_present_not_monotone\|present_flips\|Ex_breaks_stability\|T3_default_not_monotone\|default_breaks_stability\|T5_present\|present_is_Ex)$' results/paper_theorems.txt` | the seven theorems with their statements, e.g. `\<exists>\<sigma> \<sigma>' x. \<sigma> \<sqsubseteq> \<sigma>' \<and> eval (EPresent x) \<sigma> \<noteq> eval (EPresent x) \<sigma>'` |
| Stability of the verdicts of norms under more data, in the report: on the same observations read with more data (`obs_le`), when the conditions of prohibitions and permissions and the formulas of invariants have no PRESENT and DEFAULT (`present_free_spec`): if the observations were accepted (`LTypes None` in the report), the report has the same number of lines and an obligation keeps its status, a breached prohibition stays breached at the same or an earlier time, a fulfilled permission stays fulfilled, a definite invariant stays the same, unless the richer data is ill-typed (`run_data_mono`); without that condition on the observations, a breached prohibition stays breached at the same or an earlier time, unless the richer data is ill-typed (`run_data_mono_breach`), and a prohibition pending on the richer data was pending before (`run_data_mono_pending`); on traces (`data_le`): `ob_verdict_data_indep`, `pr_verdict_data_mono`, `pr_verdict_pending_data_mono`, `may_verdict_data_mono`, `sinv_data_mono_le`. With PRESENT a breach can be withdrawn (`pr_verdict_present_not_mono`) | `grep -A4 -E '\.(run_data_mono\|run_data_mono_breach\|run_data_mono_pending\|pr_verdict_data_mono\|pr_verdict_present_not_mono)$' results/paper_theorems.txt` | the five theorems with their statements, e.g. `present_free_spec ?sp \<Longrightarrow> obs_le ?obs ?obs' \<Longrightarrow> LTypes None \<in> set (run ?sp ?obs) \<Longrightarrow> ?i < length (run ?sp ?obs) \<Longrightarrow> length (run ?sp ?obs') = length (run ?sp ?obs) \<and> line_refines (run ?sp ?obs ! ?i) (run ?sp ?obs' ! ?i) \<or> (\<exists>e. LTypes (Some e) \<in> set (run ?sp ?obs'))` |
| IF: denotation, classical reading when the data is complete, stability of the branch once the condition is defined, for a condition without PRESENT and DEFAULT, the ELSE branch when the condition is undefined; UNLESS distributes over IF; the locale of the term semantics is satisfiable | `grep -A2 -E '\.(den_if\|if_classical\|if_branch_stable\|if_undefined_else\|unless_if\|interleaving_satisfiable)$' results/paper_theorems.txt` | `TRIEL_Terms.term_semantics.den_if`, `...if_classical`, `...if_branch_stable`, `...if_undefined_else`, `TRIEL_Trace.unless_if`, `TRIEL_Trace.interleaving_satisfiable` with their statements |
| References between the elements of a block that the evaluator accepts (`refs_ok`) are acyclic, and resolving them preserves the denotation | `grep -A1 -E '\.(resolve_den\|block_den\|refs_ok_acyclic)$' results/paper_theorems.txt` | `TRIEL_Exec.term_semantics.resolve_den`, `TRIEL_Exec.term_semantics.block_den`, `TRIEL_Exec.refs_ok_acyclic` with their statements |
| An undefined guard does not make a prohibition breached | `grep -A2 -E '\.(undefined_guard_blocks_not_breach\|enforced_no_breach)$' results/paper_theorems.txt` | `TRIEL_Breach.undefined_guard_blocks_not_breach` (two conclusions), `TRIEL_Breach.enforced_no_breach` |
| The fail-closed monitor of a prohibition is a function on traces, `enforce`, which replaces every blocked action by a tick with the same time and state: its output is never breached (soundness) and keeps the times in their order; it changes exactly the blocked actions, is idempotent, and leaves a trace unchanged exactly when the trace has no blocked action; when the condition is defined at every entry, it leaves a trace unchanged exactly when the verdict is pending (transparency), and, again when the condition is defined at every entry, no breach-free edit of the trace that keeps its length and its states keeps an action it blocks (minimality); an action under an undefined condition is blocked and is not a breach; for a condition without PRESENT and DEFAULT, what it lets through is false in every completion of the data, and more data never makes it block more. The evaluator prints its decisions (`MONITOR` lines, `examples/core/README.md`), which `run_final` covers | `grep -A3 -E '\.(enforce_sound\|enforce_is_trace\|enforce_preserves_time_order\|enforce_idempotent\|enforce_blocks_exactly\|enforce_id_iff\|enforce_transparent\|enforce_undefined_blocks\|enforce_minimal\|enforce_allows_sound\|monitor_decisions_enforce\|blocks_data_mono\|blocked_action_data_mono)$' results/paper_theorems.txt`; `grep -h '^MONITOR' results/scenarios/invoice_*.out` | `TRIEL_Breach.enforce_sound`, e.g. `pr_verdict ?s ?a ?c (enforce ?s ?a ?c ?\<pi>) = Pending`, `...enforce_transparent`, e.g. `(\<And>j. j < length ?\<pi> \<Longrightarrow> eval ?c (st ?\<pi> j) \<noteq> None) \<Longrightarrow> (enforce ?s ?a ?c ?\<pi> = ?\<pi>) = (pr_verdict ?s ?a ?c ?\<pi> = Pending)`, the other theorems with their statements; seven `MONITOR 2 : ...` lines, `ENTRY 2 BLOCK` for `invoice_approval_missing` and `invoice_over_limit`, `ENTRY 3 BLOCK` for `invoice_stale_quote`, `ENTRY 2 ALLOW` for `invoice_approved` and `invoice_within_limit`, `NO ACTION` for the two owner traces |
| Completions of the data (a completion is a total valuation that agrees with the state wherever the state is defined): for a condition without PRESENT and DEFAULT, if the fail-closed monitor does not block, the condition is false in every completion, and a true condition is true in every completion; allowing the action when the condition is not known to be true, or reading a comparison with an absent operand as false, can allow an action that the monitor blocks and whose condition is true in a completion; strong Kleene evaluation is not complete with respect to completions; with two different values, it is, on conditions without PRESENT and DEFAULT, the most defined of the sound evaluations that combine the values of the atoms by four connectives, and none of these is complete | `grep -A6 -E '\.(monitor_sound_completions\|breach_certain_completions\|skip_reading_unsound\|absent_false_unsound\|stale_quote_completion\|kleene_not_complete\|kleene_sound_conn\|kleene_optimal\|compositional_incomplete)$' results/paper_theorems.txt` | `TRIEL_Completions.monitor_sound_completions`, e.g. `\<lbrakk>present_free ?c; \<not> blocks ?c ?\<sigma>; completion ?\<sigma> ?\<sigma>'\<rbrakk> \<Longrightarrow> eval ?c ?\<sigma>' = Some False`, `...breach_certain_completions`, `...skip_reading_unsound`, `...absent_false_unsound`, `...stale_quote_completion` (the stale quote of the running example), `...kleene_not_complete`, `...kleene_sound_conn`, `...kleene_optimal`, `...compositional_incomplete` with their statements |
| Conditions are terms of the composition algebra extended with the atoms E_p of `PRESENT`, and the equitonicity of a condition without PRESENT and DEFAULT follows from closure under the base compositions | `grep -A1 -E '\.(comp_closure_equitone\|interp_equitone\|cond_fm_correct\|cond_equitone_from_closure\|Ex_R_is_not_eps)$' results/paper_theorems.txt` | the five theorems of `TRIEL_Compositions` with their statements |
| The expressions the evaluator reads (literals, comparisons, PRESENT, NOT, AND, OR, IMPLIES) are conditions, and so terms of the extended algebra, with the same value on every datum; the stability of Theorem 2, for expressions without PRESENT and DEFAULT, on nested data and on flat states, is derived from the closure theorem through this translation | `grep -A1 -E '\.(expr_cond_correct\|expr_cond_Ex_free\|T2_nd_from_closure\|expr_fm_correct\|T2_from_closure)$' results/paper_theorems.txt` | `TRIEL_Compositions.expr_cond_correct`, e.g. `cond_eval (catom_eval ?I) (expr_cond ?e) ?d = eval_nd ?e ?d`, `...expr_cond_Ex_free`, `...T2_nd_from_closure`, `...expr_fm_correct`, `...T2_from_closure` with their statements |
| A missed deadline with ELSE puts the fallback in force instead of a breach; on a trace whose times do not decrease, the verdict is final once it is decided, the verdict of the fallback included | `grep -A1 -E '\.else_(taken\|no_breach\|alt_breached\|final)$' results/paper_theorems.txt` | `TRIEL_Breach.else_taken`, `...else_no_breach`, `...else_alt_breached`, `...else_final` with their statements |
| Hidden data does not influence the report (noninterference). A property of the design: the evaluator removes the hidden factors before it reads anything | `grep -A1 -E '\.(run_noninterference\|run_erase\|erase_flat\|flow_safe_eval\|flow_safe_evalV)$' results/paper_theorems.txt` | `TRIEL_Exec.run_noninterference`, e.g. `erase_obs (hidden ?fs) ?obs = erase_obs (hidden ?fs) ?obs' \<Longrightarrow> run (Spec ?fs ?blk ?invs) ?obs = run (Spec ?fs ?blk ?invs) ?obs'`, and the other four |

`artifact/isabelle/Paper_Theorems.thy` names each theorem with its theory
(`TRIEL_Breach.ob_verdict_final`). Theorems proved inside the locale
`term_semantics` carry the locale name too (`TRIEL_Terms.term_semantics.den_if`),
and their statements have the locale predicate `term_semantics ?interleave` as
a premise. If a name is renamed or removed in `formal/core`, `thm` fails and
so does the build of `TRIEL_Paper`. The ML block at the end of the theory
checks with `Thm_Deps.all_oracles` that no listed theorem depends on an oracle
(an unfinished proof would show up as the oracle `Pure.skip_proof`).

## Trusted base

The results rest on the following, which are not proved here:

- **Isabelle2025-2**: the kernel of Isabelle/HOL and Poly/ML. This is the
  usual trusted base of an Isabelle development.
- **Code export**: Isabelle's code generator, which turns the definitions of
  `TRIEL_Exec.thy` and `TRIEL_Derived_Exec.thy` into `evaluator/generated/TRIEL.hs`. The correspondence of
  the Haskell code to the HOL definitions is the code generator's, not a theorem
  of this development.
- **GHC 9.6.7** and its runtime, which build and run the evaluator.
- **`evaluator/Main.hs`** (hand-written, 515 lines): reads the input
  S-expression and prints the report; with `--last` it also selects, from the
  `MONITOR` lines, the decisions at the last entry. Every verdict is computed by
  the exported function `run_xe`, which is `run` when the input gives no derived
  factor (`run_xe_conservative`), but the reading, the selection and the printing
  are not proved.
- **`parser/triel_to_core.py` is not proved.** It is the translator from TRIEL
  specifications to terms of the core, written in Python. Nothing proves that it
  translates a specification into the core term with the intended meaning, or
  that it rejects exactly the constructs outside the core. It is checked only
  by tests: the 1155 tests of `parser/test_triel_to_core.py`, the classification
  of the 63 examples, and the 138 scenarios of `examples/core/scenarios`. The same holds for
  `parser/triel_eval.py`, which converts a scenario into the input of the
  evaluator, for `parser/triel.py`, which reads a trace as a scenario or in
  JSON and converts the report to JSON, checked by the 743 tests of
  `parser/test_triel_check.py`, and for the grammar `parser/triel.lark` with the parser library
  lark 1.3.1.
- **The expected outputs** (`examples/core/classification.expected` and the
  `.expected` files of the scenarios) are written by hand, except those of the
  four scenarios `purpose_*`: these are the reports printed by the evaluator,
  which agreed with a derivation by hand (`examples/core/README.md`). A
  scenario passes when the evaluator agrees with them.
- **The counting in the summary**: `artifact/count_statements.py` counts the
  statement commands syntactically. The number of theories is read from the
  build log of Isabelle.

## Working without a network

Building the image needs a network; running it does not. To move the image to
a machine without a network:

```bash
docker save triel-artifact | gzip > triel-artifact.tar.gz     # on a machine with network
docker load < triel-artifact.tar.gz                           # on the offline machine
docker run --rm --network none triel-artifact
```

The compressed file is about 3.1 GB. With `--network none` the container has
no network at all; the run passes.

## Versions

Both base images are pinned by digest in `artifact/Dockerfile`:

- `makarius/isabelle:Isabelle2025-2` (Ubuntu 24.04, Isabelle2025-2 with the HOL
  heap), which also provides Python 3.12.3;
- `haskell:9.6.7-slim`, from which only GHC 9.6.7 (`/opt/ghc/9.6.7`) is
  copied.

The Python packages are installed from `artifact/requirements.txt` with
`--require-hashes`: lark 1.3.1 (as in CI), pytest 9.1.1 and its dependencies.
The Ubuntu packages (C toolchain and libraries for GHC, `python3-venv`, and
`time`, the GNU time of `bench.sh`) come
from the Ubuntu 24.04 archive at build time and are not pinned.

## Anonymous archive

`artifact/anonymize.sh [-w WORDS_FILE] [OUTPUT.tar.gz]` writes a source archive
of the current commit (or of the commit `REF`, e.g. `REF=v2.5.1`) for
double-blind review. It leaves out `.git`, the contributor license agreement
with its workflow, the script itself, `artifact/check_anonymous.sh`, the
theories that the artifact does not build (`formal/mfotl`, `formal/evidence`,
`formal/status`, `formal/derived_cases`) with their workflows, and the workflow `release.yml` and
`packaging/accept71.py`, which name branches and runs
of CI. The
name of the author is found without a list of words: the script reads it from
the places where the repository states it (`formal/core/document/root.tex`,
`NOTICE`, `LICENSE.md`, the headers of both EBNF files and the Contact section
of `README.md`) and replaces it, and each of its words, everywhere; names of
other people, such as those of the authors of the works cited, are kept. The address
of the repository and of the project's sites are replaced too, as are the
account of the maintainer and the surname of the author, and every word listed
in the optional `WORDS_FILE`, which is kept outside the repository. Text that
points to the history of the project is rewritten as well: the commit hashes of
the tags v2.5.1 and v2.5 and of the commit archived are removed (`LICENSE.md`
of v2.5.1 cites the hash of v2.5), and where a file names a review or a
revision by the number of its stage of the development, the text
becomes "an independent review" or "an earlier revision". The name of the
language is kept. The script fails, and writes nothing, if any of these words,
a hash of a commit of the repository, an e-mail address or a stage is left in a
file (the words also in a file name), if a replacement is joined to letters
(`ANONYMOUS` or
`ANONYMIZED` followed by a letter of any alphabet, or such a letter followed by
`ANONYM`: a word was replaced inside a longer word, such as the name of someone
else), if a name of another person that it keeps is joined directly to a
replacement, or if `root.tex` or `NOTICE` names no author. `README.md`,
`AGENTS.md` and other texts that the archive keeps still name the parts that
it leaves out, and so does `tools/test_ci61.sh`, which reads `mfotl.yml` and
`evidence.yml`: it is not meant to run on the archive, and it is not a step of
`run.sh`.

The archive is reproducible: the same commit gives the same bytes, whoever
writes it, with GNU tar and GNU gzip. The files are listed sorted by name, with
the time 2000-01-01 00:00:00 UTC, owner and group 0 without names and the modes
644 and 755, and gzip stores no file name and no time. The script prints the
SHA-256 of the archive, so an archive written locally can be compared with the
one of the CI run of the same commit.

Both scripts need GNU grep built with PCRE (`grep -P`, used with the locale
`C.UTF-8` for the letters of any alphabet); without it they stop with an error
instead of skipping those checks.

`artifact/check_anonymous.sh ARCHIVE.tar.gz` searches a written archive again,
independently of the script that wrote it: the hashes of the tags, the name of
the author, the account of the maintainer, the address of the repository, the
sites of the project, e-mail addresses and replacements joined to letters of
any alphabet or to the name of another person that the archive keeps, in
the file names, the tar headers and the contents of every file. The workflow `.github/workflows/artifact.yml`
writes the archive of the commit pushed on every push to `main`, searches it, and keeps it
as the artifact `triel-artifact-anonymous` of the run; the result of the search
is the separate artifact `anonymous-archive-check`. The archive is not
committed.
