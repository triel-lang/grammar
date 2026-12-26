# TRIEL

[![Parse examples against grammar](https://github.com/triel-lang/grammar/actions/workflows/parse-examples.yml/badge.svg?branch=main)](https://github.com/triel-lang/grammar/actions/workflows/parse-examples.yml?query=branch%3Amain)
[![Isabelle build of formal/core](https://github.com/triel-lang/grammar/actions/workflows/isabelle.yml/badge.svg?branch=main)](https://github.com/triel-lang/grammar/actions/workflows/isabelle.yml?query=branch%3Amain)
[![Evaluator exported from formal/core](https://github.com/triel-lang/grammar/actions/workflows/evaluator.yml/badge.svg?branch=main)](https://github.com/triel-lang/grammar/actions/workflows/evaluator.yml?query=branch%3Amain)
[![Bridge from the core to MFOTL](https://github.com/triel-lang/grammar/actions/workflows/mfotl.yml/badge.svg?branch=main)](https://github.com/triel-lang/grammar/actions/workflows/mfotl.yml?query=branch%3Amain)
[![Evidence of the value of a condition](https://github.com/triel-lang/grammar/actions/workflows/evidence.yml/badge.svg?branch=main)](https://github.com/triel-lang/grammar/actions/workflows/evidence.yml?query=branch%3Amain)
[![Statuses of facts](https://github.com/triel-lang/grammar/actions/workflows/status.yml/badge.svg?branch=main)](https://github.com/triel-lang/grammar/actions/workflows/status.yml?query=branch%3Amain)
[![Artifact image](https://github.com/triel-lang/grammar/actions/workflows/artifact.yml/badge.svg?branch=main)](https://github.com/triel-lang/grammar/actions/workflows/artifact.yml?query=branch%3Amain)

The badges show the branch `main` only. Some runs in the Actions tab are red on purpose: they run a check of CI on a copy with a deliberate fault, to show that the check catches that fault.

An open specification language for norms in contracts, compliance, the use of data, digital identity and the mandates of AI agents, with one precise, checkable meaning.

TRIEL stands for *Trace Rule and Invariant Expression Language*: a language for rules and invariants over traces. The name also reads as "three", which turned out to fit: a condition is true, false or undefined; the verdict on a norm is fulfilled, pending or breached; the verdict on an invariant is true, false or inconclusive. The words undefined, absent, inconclusive, pending and unknown are used as fixed in [`formal/core/CORE.md`](formal/core/CORE.md), section 1.

Website, the language as a whole: https://triel.dev

TRIEL for AI agents, checking an agent's action before it acts: https://triel.ai

A TRIEL specification states who must, may or must not do what, by when, on which data, and what follows a breach. Such norms come from contracts, regulation and compliance, the use of data, digital identity and the mandates of AI agents; [`WHERE_TO_USE.md`](WHERE_TO_USE.md) lists the areas with worked examples. The meaning of a specification is defined precisely: for the fragment covered by the formal core, the verdict of every top-level obligation and prohibition on a finite trace of events is computed mechanically; a composite term with `UNLESS` can be answered `UNKNOWN`. This repository contains the language and its machine-checked core; `TECHNICAL_REPORT.md` §4 states its scope.

## The problem

Software specifications and their implementations tend to drift apart over time. A specification is written once; the implementation is built, maintained, and modified separately — and the two slowly diverge. This gap is a common source of costly failures, compliance issues, and audit findings.

## The approach

TRIEL gives the rules one authoritative meaning that a machine can check, so that an implementation and an audit are checked against the same text rather than against separate readings of it.

## Status

This repository contains the core language grammar (EBNF), released as an open specification, together with a formal semantics of its core in Isabelle/HOL.

Current version: v2.5.1, errata to v2.5: the grammar is that of v2.5 (`TRIEL-grammar-v2_5-core.ebnf`), and the semantics of the formal core is corrected as listed below. Version 2.5.1 is the three files of the Specification at tag `v2.5.1`. On `main` these files, the theories and the evaluator have changed since (the monitor of a prohibition, completions of the data, continuous signals, corrections of §2.9, the block `DERIVED` of version 2.6, in development, with 13 more reserved words (sections 5a and 11a of the grammar file), and corrections of the wording and of the claims of all three files, which `git diff v2.5.1 main` shows); these changes are not part of version 2.5.1 and are not covered by its OWFa 1.0 statement (the Open Web Foundation Final Specification Agreement 1.0; see the section "License" below). What is planned for version 2.6 is described in [`PLANNED.md`](PLANNED.md). Earlier versions are in the history of this repository; `TRIEL-grammar-v2.3.3-core.ebnf` is kept for reference.

Version 2.5.1 corrects errors in the semantics of v2.5. The grammar does not change. The corrections:

* an action is the event of an entry after the one where the term is reached, so `alice MUST pay THEN alice MUST pay` needs two payments; in v2.5 one was enough (`TECHNICAL_REPORT.md` §2.5)
* a prohibition inside a composite term is violated by its first forbidden action; in v2.5 no term could end `Violated`. The report gives the status of a composite term, read on the first prefix of the trace that is a violation of the term, or that completes it by an executed action while no reading has reached a prohibition, with `Violated` before `Done` (proved for terms without `AND`); it is final. When a prefix has several readings the status is conservative: it does not miss a violation that a reading admits, unless the status is unknown, which needs `UNLESS` in the term or in a term that it reaches through `REF`, or the term was already completed by an executed action before any reading had reached a prohibition (proved for terms without `AND`). So `alice MUST pay THEN bob MUST_NOT leak` and `alice MUST pay OR bob MUST_NOT leak` are reported violated when Bob leaks after Alice pays, while in `bob MUST_NOT leak THEN alice MUST pay` a leak after the payment is not (§2.5)
* the polarity written in an event is ignored by the trace semantics, as it already was by the verdicts (§2.5, §2.6)
* the evaluator rejects a trace whose times decrease, instead of giving verdicts on it, and the finality of verdicts is proved for the evaluator itself, unless the longer list of observations is rejected for its time order or its types (§2.6; `formal/core/CORE.md`, section 9, decision 33)
* the translator rejects what the evaluator would reject as an ill-formed block (a handler with no obligation or prohibition of its subject before it at the top level, two handlers for one norm, two continuations), a record type with a duplicate field, and a deadline or `FROM` read from a factor that is not a `DateTime`; the scenario driver reads strings as the evaluator does
* the texts claim no more than is established: the scope of the formal core (§4), invariants on a finite prefix (§2.5), unambiguity (§2.12) and zero-knowledge factors (§1.3); the code blocks marked `triel` of the documents that `parser/test_documents.py` lists are checked against the grammar in CI

Version 2.5 is version 2.4 (first published in July 2026) with the revisions made since in response to an independent technical audit and while formalising the core. Some of them are not backward-compatible:

* `REPLACES` names the specification whose version it replaces, and `IMPORT`, `EXECUTE` and `REPLACES` must pin the content they refer to with `HASH` (`TECHNICAL_REPORT.md` §2.10)
* `UNTIL` is no longer part of an obligation (§2.2)
* there is no `Float` type and no exponent notation: every numeric literal is exact (§2.9)
* semantic rules make optional fields required where they matter: `PROOF_SYSTEM` and `CURVE` with zero-knowledge factors, `BOUND_TO` on a zero-knowledge factor whose source has a `DID` (§2.8), `ON_STALE` with `MAX_AGE`, `PROVENANCE_REQUIRED: true` for data from an `ORACLE`, and `CURRENCY` with a `PENALTY` (§2.9)

Version 2.5 also adds `PRESENT`, `DEFAULT` and `CAP` (§2.9), signed literals and trailing separators (§2.11), and gives the language a trace semantics (§2.5), a breach and deadline semantics (§2.6) and an information-flow rule for zero-knowledge factors (§2.7).

Relative to v2.3.3, v2.4 added three extensions:

* `REPLACES` in the declaration block, for chaining specification versions
* an optional `WITHIN` deadline on `EVENTUALLY(...)` invariants, for bounded liveness properties
* a `Progress<T>` composite type, for expressing graduated status (not only boolean done/not-done)

The work on this repository is done with the help of AI assistants. Its claims do not rest on trust in the authors: Isabelle checks the theorems, and on every push to `main` and every pull request to `main` the CI workflows check that the evaluator is the code exported from them and that it gives the reports expected.

## Formal core

[`formal/core`](formal/core/CORE.md) formalises the semantics of a core of TRIEL in Isabelle/HOL: its definitions, the theorems proved about them, and the design decisions made with them. An evaluator exported from these theories ([`evaluator/`](evaluator/README.md)) computes the verdicts of a specification on a trace, and the decisions of the fail-closed monitor of each top-level prohibition (a prohibition inside a composite term has no monitor and no verdict of its own: the report gives the status of the composite term), a function on traces proved sound, and transparent when the condition of the prohibition is defined at every entry of the trace. [`parser/triel_to_core.py`](parser/README.md) translates a specification into the core and checks the semantic rules that apply to it, or rejects by name the constructs that lie outside it. [`examples/core/`](examples/core/README.md) holds specifications and scenarios with their expected reports; `examples/core/classification.expected` lists which examples the core accepts.

Four further developments build on the session `TRIEL_Core` and change nothing in it, each with its own workflow. [`formal/mfotl`](formal/mfotl/README.md) relates the core to the metric first-order temporal logic MFOTL of the AFP entry `MFOTL_Checker`: a condition of the core is a pair of MFOTL formulas, and the verdict of a norm on a prefix of a trace and the decision of the monitor are read from MFOTL formulas (`.github/workflows/mfotl.yml`). [`formal/evidence`](formal/evidence/README.md) defines the evidence of the value of a condition in one state: which names the value rests on and, for an undefined value, which missing names it waits for (`.github/workflows/evidence.yml`). [`formal/status`](formal/status/README.md) studies a status of a fact kept beside its value, which conditions can read; the language has no such construct yet (`.github/workflows/status.yml`). [`formal/derived_cases`](formal/derived_cases/README.md) proves the reports of 20 cases of [`examples/core/derived`](examples/core/derived/README.md), each as a lemma (`.github/workflows/derived_cases.yml`).

## Checking a trace: triel check

Install. On Linux x86_64, the wheel of the package `triel` (Python 3.10 or later), installed with `pip install` and the path of the wheel file, installs the command `triel` (`triel check`, `triel actions`, `triel provenance`), the library of a host `triel_host`, and the evaluator as one static binary, built in CI from the code exported from the theories and checked there with the conformance suite; [`packaging/README.md`](packaging/README.md) says how the wheel is built and checked, and what it records. There is no release of this project on PyPI: install the wheel with `pip install` and the path of the wheel file, and do not run `pip install triel`, which would install whatever another party may publish under that name. The wheel is built by the workflow `release.yml`: download the artifact `wheels` of a run of that workflow on `main` whose job `accept` passed, in the Actions tab of the repository (a GitHub account is needed, and the artifact is kept for 7 days), or build a wheel locally as [`packaging/README.md`](packaging/README.md) says in its section "Build and check" (a wheel built locally is not the wheel of CI: its record names no CI run, and it holds no license texts). With the package installed, `triel check` replaces `python3 parser/triel.py check` below, and a relative path of a specification in a trace is read against the current directory.

`triel check` takes a specification and a recorded trace (what happened, when, and with which data) and prints the verdict on every rule and the decision of the monitor of every top-level prohibition: for each occurrence of the prohibited action of its subject, `BLOCK` or `ALLOW`. With `--last` it adds the decision on the last entry of the trace: an agent that is about to act writes the action as the last entry and asks whether it may take it now. The monitor reads the state of the entry before the action, so that entry must give the data at the time of the action: if the last entry recorded is earlier, the agent first adds a `tick` entry with the same time as the action, which the example below can do without because nothing changed between its last two entries and none of the factors in its data has a `MAX_AGE`. The trace is a scenario file (`.scn`) or the same scenario in JSON, and `--json` prints the report as JSON.

After building the evaluator ([`evaluator/README.md`](evaluator/README.md); building it needs GHC, the Haskell compiler) and installing the parser library (`pip install lark==1.3.1`; where the Python of the system refuses it with `externally-managed-environment`, as on Ubuntu 24.04, first `python3 -m venv .venv`, which needs the package `python3-venv` there, and `. .venv/bin/activate`), from the root of the repository:

```bash
python3 parser/triel.py check examples/core/merchant_mandate.triel examples/core/scenarios/mandate_price_over_limit.scn --last
```

The report contains `MONITOR 1 : ENTRY 2 BLOCK` and ends with `LAST ENTRY 2 : MONITOR 1 BLOCK`: the agent applies a price change of 35 percent without the owner's approval, and the monitor of the price rule blocks it, so the exit code is 3. The exit codes: 3 when a monitor blocks an action (with `--last`, the last one); 4 when the evaluator rejects the trace; 6 when, without `--last`, nothing is blocked but the report records a violation; 5 when, with `--last`, the monitor made no decision on the last action; 0 when, without `--last`, nothing is blocked and no violation is recorded, or, with `--last`, the last action is allowed; 2 when the translator rejects the specification, and also for a usage error of the command (a missing argument, an unknown option), which prints a usage message on standard error and no `REJECTED:` line; 1 for any other error. When several apply, the order of precedence is given in [`evaluator/README.md`](evaluator/README.md#exit-codes), section "Exit codes". With `--last` the code answers only the question about the last action. The monitor reads the data of the entry before the action, the `tick`; `triel check` refuses a trace in which the action gives another value than that entry to a factor that the monitor reads, exit code 1.

What is proved and what is not. Every verdict and every decision is computed by the code exported from the Isabelle theories of `formal/core`; the command only reads the files, runs the translator and the evaluator, and prints. The translator, the reading of the trace and the printing are tested, not proved. Isabelle's code generator is trusted, and the theorems are about strings of ASCII characters: a string or a name with another character is outside the type they are proved for (`formal/core/CORE.md`, section 10.6). The binary of the evaluator is compiled by GHC; the installed package adds as trusted GHC 9.6.7 with its runtime and base libraries, musl, the GCC runtime library, the build of the wheel in CI and the installation by pip ([`packaging/README.md`](packaging/README.md)). Collecting the data of the trace, and stopping an agent's call to a tool when the answer is `BLOCK`, happen outside the command and are not checked here. The formats, the exit codes and the JSON are described in [`evaluator/README.md`](evaluator/README.md#triel-check).

## A sum over a window (version 2.6, in development)

Version 2.6 is in development, not released. A derived factor is a name whose value is computed from the trace; a host does not record it. The specification `examples/core/derived/limit_day_total.triel`:

```triel
SPECIFICATION limit_day_total VERSION 1.0.0

SUBJECTS {
  agent : PARTY
}

TERMS {
  agent MUST_NOT pay WHEN daily_limit < day_total
}

FACTORS {
  amount      : Decimal METADATA,
  daily_limit : Decimal METADATA
}

DERIVED {
  day_total := TOTAL amount ON agent pay WITHIN 1 DAY
}

INVARIANTS {
  placeholder : ALWAYS(true)
}
```

```bash
python3 parser/triel.py check examples/core/derived/limit_day_total.triel examples/core/derived/limit_day_total.scn --last
```

The scenario `examples/core/derived/limit_day_total.scn` has three payments of 0.01 under a limit of 0.02, each with a `tick` entry before it. The report ends with these lines, exit code 3: with the third payment the total would be 0.03.

```text
MONITOR 1 : ENTRY 2 ALLOW ENTRY 4 ALLOW ENTRY 6 BLOCK
LAST ENTRY 6 : MONITOR 1 BLOCK
```

`TOTAL` adds to the sum of the window the amount at the entry before the action, when that entry is not itself such an action. Unlike the example of the section "Checking a trace", this trace needs, before each payment, an entry with the amount that is not itself a payment, such as a `tick`: without it `triel check` refuses the trace (exit code 1), and the evaluator alone leaves the amount out and can allow a payment over the limit. `WITHIN 1 DAY` is a sliding window, its bound included. The limit bounds the window only when the amounts and the limit are not negative: a refund written as a negative payment can break the bound. When an amount in the window is missing, the total has no value and the action is blocked; this is not a breach. The window holds only the entries of the trace, which starts at the activation: a payment made before it is not in the sum. The value is computed by the code exported from the theories; the translation of the block is tested, not proved ([`formal/core/CORE.md`](formal/core/CORE.md), section 12).

## For AI agents

An agent that uses TRIEL reads [`.agents/skills/triel/SKILL.md`](.agents/skills/triel/SKILL.md), a skill in the Agent Skills format: how to check an action before taking it, how to write rules given in words as a specification and test it, and how to read the report. An agent that changes this repository reads [`AGENTS.md`](AGENTS.md).

## Examples

The `examples/` directory contains sample TRIEL specifications:

* `hello_triel.triel` — minimal valid specification
* `delivery_agreement.triel` — obligations, deadlines, and breach handling
* `age_verification.triel` — an age check whose `age` factor is declared hidden (`ZK<Integer> PROVES(self >= 18)`): the specification states what must be provable about it and, by the flow rule, may not read its value; the proof itself is produced and checked outside TRIEL
* `eudi/eudi_driving_license.triel` — EUDI Wallet-style issuance and presentation policy for a driving license credential, combining conditional obligations and a zero-knowledge age predicate
* `semantics/` — small specifications accompanying the semantics in `TECHNICAL_REPORT.md` §2.5, §2.6, §2.9 and §2.10: obligations and deadlines, `UNLESS` and its laws, missing and stale data, hierarchical names, and `EXECUTE` bindings
* `core/` — specifications inside the formal core, with scenarios and expected reports
  * `core/conformance/` — the core conformance suite: a manifest of the scenarios with their expected reports, and a runner that compares the reports of any implementation with the expected reports

Every example is parsed against the grammar, with an ambiguity check, on every push to `main` and every pull request to `main` (`.github/workflows/parse-examples.yml`). The same workflow checks the grammar for ambiguity: exactly one derivation for every example and probe input (Earley, `lexer=dynamic`), and an LALR(1) table whose only conflicts are four that, by an argument made by hand, are not ambiguities (`TECHNICAL_REPORT.md` §2.12). A text that can be read in two ways, as some texts can in which two words stand without a space, is a syntax error of the translator. The workflow also checks, with `parser/test_documents.py`, that the code blocks marked `triel` of the documents that this script lists and every usage example of the grammar file conform to the grammar, and that every folder of `formal/` is named in this file, `LICENSE.md`, `AGENTS.md` and `artifact/ARTIFACT.md`.

Of these, `age_verification.triel` and `eudi_driving_license.triel` show identity and credential checks with hidden zero-knowledge factors; see `TECHNICAL_REPORT.md` §4 for the fuller scope statement. The areas for which the repository has worked examples, and what each example shows, are listed in [`WHERE_TO_USE.md`](WHERE_TO_USE.md).

## Foundations

TRIEL is a separate piece of work that draws on several traditions: strong Kleene logic over partial data, free logic, the composition-nominative approach to program logics developed by M. Nikitchenko, S. Shkilniak and colleagues at Taras Shevchenko National University of Kyiv (from which it takes several definitions), deontic logic and contrary-to-duty obligations, temporal logic with three-valued verdicts for runtime verification, and the enforcement of policies by execution monitors. `FOUNDATIONS.md` states what TRIEL takes from each and, for each construct, which definitions and results it uses and which questions remain open; `RELATED_WORK.md` compares TRIEL with the closest languages. [`OPEN_PROBLEMS.md`](OPEN_PROBLEMS.md) states problems about the formal core that are open and that the maintainers are not working on, each with what counts as a result.

## License

- The TRIEL Language Specification, versions 2.5 and 2.5.1 (`TRIEL-grammar-v2_5-core.ebnf`, `TECHNICAL_REPORT.md`, `formal/core/CORE.md`; version 2.5 in the state of tag `v2.5`, version 2.5.1 in the state of tag `v2.5.1`), is made available under the Open Web Foundation Final Specification Agreement 1.0 (OWFa 1.0). The OWFa 1.0 statement for version 2.4 remains in effect.
- The code in `formal/core/` (the Isabelle theories, `ROOT`, `document/` and the build log), `formal/mfotl/`, `formal/evidence/` and `formal/status/` is available under the [Apache License 2.0](LICENSE-APACHE) or the [BSD 3-Clause License](LICENSE-BSD), at your option. The other code (`evaluator/`, `parser/`, `examples/`, `hosts/`, `packaging/`, `tools/`, `artifact/`, `formal/checks/`, `formal/derived_cases/`, `.github/`) is licensed under the [Apache License 2.0](LICENSE-APACHE).
- The skill for AI agents (`.agents/skills/triel/`, which `.claude/skills/triel` links to) is text licensed under the [Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/legalcode) (CC BY 4.0), with no patent license.
- Contributions are accepted under the [TRIEL Contributor License Agreement](CLA.md); see [CONTRIBUTING.md](CONTRIBUTING.md).

[LICENSE.md](LICENSE.md) governs, including what the specification does not cover.

### What you may do, in plain words

This summary changes nothing in [LICENSE.md](LICENSE.md) or in the agreements it names, which decide every question; it is not legal advice.

- **The Specification.** You may copy, publish, change and implement the three files of the Specification, for any purpose, commercial or not. A work derived from them must name the Specification and its version.
- **Patents on the Specification.** Under OWFa 1.0, Dmitri Chistyakov promises not to assert against an implementation the patent claims he owns or controls that it infringes. This covers only claims infringed where the Specification describes the infringing functionality in detail, not where it merely refers to it. The promise covers an implementation only to the extent that it implements the Specification, and only if it implements all of its required parts. He also agrees to grant a no-charge, royalty-free license to those claims, on reasonable and non-discriminatory terms, for the same uses. Everything OWFa 1.0 gives, the copyright license included, ends for anyone who brings, maintains or joins a suit claiming that an implementation of the Specification infringes their patents, unless that suit answers one first brought against them. The promise covers each version named in LICENSE.md (2.4, 2.5 and 2.5.1); a later version needs a statement of its own.
- **The code.** Under the Apache License 2.0 you may use, change and redistribute the code, for any purpose, commercial or not. Whoever redistributes it must include the license, keep the notice in `NOTICE` and the copyright, patent, trademark and attribution notices of the source, and mark the files they changed. Section 3 of the license gives a patent license for the claims of each contributor that their contribution necessarily infringes, alone or combined with the code. That patent license ends for anyone who starts a patent suit, a counterclaim included, claiming that the code infringes a patent.
- **The code in `formal/core/`, `formal/mfotl/`, `formal/evidence/` and `formal/status/`** can also be taken under the BSD 3-Clause License, which the Archive of Formal Proofs accepts. That license contains no patent license, and LICENSE.md adds none to it. If you need one for this code, take it under the Apache License 2.0.
- **The skill for AI agents.** Under CC BY 4.0 you may copy, share and adapt the text of `.agents/skills/triel/SKILL.md`, for any purpose, commercial or not, if you give credit, link to the license and say whether you changed it. It gives no patent rights. The code that the skill runs is in `parser/` and `evaluator/`, under the Apache License 2.0.
- **What is outside.** No other patent rights and no trademark rights are granted. Section 1 of LICENSE.md lists what the Specification does not cover. The earlier grammar `TRIEL-grammar-v2.3.3-core.ebnf` keeps the terms stated in its own header. All other files not named in sections 1, 2 and 3 of LICENSE.md, `README.md`, `AGENTS.md`, `RELATED_WORK.md` and `FOUNDATIONS.md` among them, are not licensed under these terms.
- **Contributions.** A contributor keeps the copyright and the authorship of a contribution and grants the licenses stated in the CLA to the Maintainer and to those who receive the repository or a product of the Maintainer. The Maintainer may use a contribution in any product, open or closed, and may assign the agreement. The contributor's patent license covers the claims that the contribution necessarily infringes, alone or combined with the repository or with the product that includes it; it ends for anyone who starts a patent suit claiming that the contribution or the repository infringes a patent. A contribution to the Specification carries the same OWFa 1.0 commitment as the Specification itself.

## Security

To report a vulnerability, please do not describe it in a public issue: see [SECURITY.md](SECURITY.md).

## Contact

Dmitri Chistyakov


