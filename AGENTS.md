# AGENTS.md

This repository holds TRIEL: the grammar of the language, the semantics of its core in Isabelle/HOL, an evaluator exported from the theories, a translator from specifications to the core, and examples. This file is for changing the repository. To use TRIEL instead (check an action against a specification, write a specification, read a report), read `.agents/skills/triel/SKILL.md`.

## Map

- `formal/core/`: the theories of the core (session `TRIEL_Core`) and `formal/core/CORE.md`.
- `formal/checks/`: the session `TRIEL_Core_Checks`, which checks the named theorems of `TRIEL_Core` for oracles.
- `formal/mfotl/`, `formal/evidence/`, `formal/status/`: three developments that build on the session `TRIEL_Core`, each with its README and its workflow (`mfotl.yml`, `evidence.yml`, `status.yml`), which also runs when a push to `main` changes `formal/core/` or `formal/checks/`: the bridge from the core to MFOTL (sessions `TRIEL_MFOTL` and `TRIEL_MFOTL_Accept`), the evidence of the value of a condition (`TRIEL_Evidence`, `TRIEL_Evidence_Accept`, `TRIEL_Evidence_Lex`), and the statuses of facts (`TRIEL_Status`, `TRIEL_Status2` and their checks).
- `formal/derived_cases/`: a development that builds on the session `TRIEL_Core`, with its README and its workflow (`derived_cases.yml`), which runs when a push to `main` or to a branch whose name begins with `stage` or `check` changes `formal/core/`, `formal/derived_cases/`, `examples/core/derived/`, `tools/derived_cases_to_isabelle.py` or the workflow: the session `TRIEL_Derived_Cases`, the 20 cases of `examples/core/derived` that `run_xe` computes, each a lemma proved by `code_simp`, and the check that none depends on an oracle, with its probe. `TRIEL_Derived_Cases.thy` and `No_Oracles_Cases.thy` are written by `tools/derived_cases_to_isabelle.py` and never edited by hand; the workflow checks that they are what the generator writes.
- `evaluator/`: the evaluator, `evaluator/generated/TRIEL.hs` exported from `formal/core/` and `evaluator/Main.hs`.
- `packaging/`: the package `triel`, installed with `pip install` and the path of the wheel file: the wheel with the evaluator built as a static binary in Alpine Linux, built and checked by the CI workflow `release.yml` (`packaging/README.md`).
- `parser/`: the reference parser, the translator to the core, the scenario driver, `triel check` and their tests (`parser/README.md`).
- `examples/`: example specifications; `examples/core/` holds those inside the core, with scenarios, expected reports and the conformance suite, `examples/quantum_era/` two worked examples whose scripts write their scenarios and check the outcome written for every action (`examples/quantum_era/README.md`), and `examples/short_lets/` a worked example of short lets in London and Paris whose scripts do the same for every night (`examples/short_lets/README.md`).
- `hosts/`: adapters that call `triel check` from the system that runs an agent; `hosts/claude-code/` holds the hooks for Claude Code (`hosts/claude-code/README.md`), and `hosts/claude-code/desktop/` an example of a host module for an agent that works at a screen, run on a fake desktop, which the job check-desktop of `evaluator.yml` checks (`hosts/claude-code/desktop/README.md`), and `hosts/claude-code/browser/` an example of a host module for an agent that works in a real browser through the Playwright MCP server, with an application that, with `--check-permit`, checks the permit (`hosts/claude-code/browser/README.md`); CI does not run the example of a browser.
- `artifact/`: Docker image and `run.sh`, which repeats the checks of the CI workflows `isabelle.yml`, `evaluator.yml` and `parse-examples.yml` in one command, except the jobs build-log, afp, afp-2026 and afp-2026-lint of `isabelle.yml` (the build with the PDF document, and the build and the lint of the copy for the AFP that `tools/make_afp_copy.sh` writes) and, of `evaluator.yml`, `parser/test_parser_cli.py`, `parser/test_corpus.py`, `parser/test_skill.py`, `parser/test_host.py`, `hosts/claude-code/test_gate.py`, `hosts/claude-code/test_gate_args.py`, `hosts/claude-code/test_gate_mapped.py`, the job check-desktop, `tools/test_ci61.sh`, `tools/check_workflows.py` and `tools/check_no_network.py` with `tools/test_check_no_network.py`, and, of `parse-examples.yml`, the check of the table of hidden characters (`tools/make_hidden_table.py --check` and the version of Unicode that `formal/core/CORE.md` names), `tools/check_hidden_characters.py` with `tools/test_check_hidden_characters.py`, `packaging/test_check_evaluator.py`, `tools/test_derived_cases_to_isabelle.py` and the job hidden-table (`tools/test_hidden_table.py`).
- `tools/`: helper scripts.
- `.github/workflows/`: the CI workflows.
- `.agents/skills/triel/`: the skill for agents that use TRIEL; `.claude/skills/triel` is a link to it.
- At the root: the grammar `TRIEL-grammar-v2_5-core.ebnf`, `TECHNICAL_REPORT.md`, `FOUNDATIONS.md`, `RELATED_WORK.md`, `PLANNED.md` (what is planned for version 2.6), `OPEN_PROBLEMS.md` (open problems about the formal core), `WHERE_TO_USE.md` (the areas with worked examples), `SECURITY.md` (how to report a vulnerability), and the license files.

## Build and check

Run the commands from the root of the repository; they are the commands of the CI workflows.

`evaluator.yml` (Evaluator exported from formal/core): export the evaluator with Isabelle2025-2, build it with GHC 9.6.7, and check it.

```bash
isabelle build -e -v -D formal/core
git diff --exit-code -- evaluator/generated
ghc -O1 -ievaluator/generated -outputdir evaluator/build -o evaluator/triel-eval evaluator/Main.hs
pip install lark==1.3.1 pytest
python3 parser/triel_to_core.py --classify examples > /tmp/classification.txt
diff -u examples/core/classification.expected /tmp/classification.txt
python3 examples/core/conformance/run.py --level verdicts
python3 examples/core/conformance/run.py --level monitor
python3 examples/core/derived/run.py
python3 examples/quantum_era/run.py
python3 examples/short_lets/run.py
python3 -m pytest -q parser/test_triel_to_core.py
python3 -m pytest -q parser/test_parser_cli.py
python3 -m pytest -q parser/test_corpus.py
python3 -m pytest -q parser/test_triel_check.py
python3 -m pytest -q parser/test_skill.py
python3 -m pytest -q parser/test_host.py
python3 -m pytest -q hosts/claude-code/test_gate.py
python3 -m pytest -q hosts/claude-code/test_gate_args.py
python3 -m pytest -q hosts/claude-code/test_gate_mapped.py
python3 -m pytest -q hosts/claude-code/desktop/test_desktop.py
python3 hosts/claude-code/desktop/cases/run.py --evaluator evaluator/triel-eval
python3 hosts/claude-code/desktop/e2e/run_e2e.py --evaluator evaluator/triel-eval --workdir "$RUNNER_TEMP/e2e" > "$RUNNER_TEMP/e2e.txt"
grep -v '^#' hosts/claude-code/desktop/e2e/expected.txt | diff -u - "$RUNNER_TEMP/e2e.txt"
python3 hosts/claude-code/desktop/measure_pre.py --evaluator evaluator/triel-eval --workdir "$RUNNER_TEMP/measure" --bound 1.0
python3 tools/check_no_network.py
python3 -m pytest -q tools/test_check_no_network.py
```

`RUNNER_TEMP` is a folder of the runner outside the repository; locally, set it to an empty folder, for instance one that mktemp -d makes. The workflow also runs every scenario of `examples/core/scenarios/` with `python3 parser/triel_eval.py` and compares the report with its expected report, checks the sha256 of every file in `examples/core/conformance/manifest.json`, and checks the conformance runner itself and the workflow files (`tools/test_ci61.sh`, `tools/check_workflows.py`). Before the Isabelle build it switches off the PDF document in its copy of `formal/core/ROOT`, since LaTeX is not installed; do the same locally without LaTeX, and do not commit that change.

`parse-examples.yml` (Parse examples against grammar):

```bash
pip install lark==1.3.1 pytest==9.2.0
python3 parser/triel_parser.py --check-ambiguity examples/*.triel examples/eudi/*.triel examples/semantics/*.triel examples/core/*.triel examples/core/derived/*.triel examples/quantum_era/*.triel examples/short_lets/*.triel
python3 parser/test_ambiguity.py
python3 parser/test_documents.py
python3 tools/check_hidden_characters.py
python3 tools/make_hidden_table.py --check
python3 -m pytest -q tools/test_check_hidden_characters.py
python3 -m pytest -q packaging/test_check_evaluator.py
python3 -m pytest -q tools/test_derived_cases_to_isabelle.py
python3 -m pytest -q tools/test_hidden_table.py
```

The workflow also fails unless `tools/make_hidden_table.py --check` passes on its Python 3.12, Unicode 15.0.0 (another Python has another Unicode, and the script then exits 2): the table `parser/hidden_characters.txt`, which the translator reads instead of the Unicode of the Python that runs it, is what the script makes, and its version is the one that `formal/core/CORE.md`, section "10.6 The translator and the trusted base", names for the rule of hidden characters, read from the one sentence there that names the table. The last command is the job hidden-table, which runs it on Python 3.10, 3.11, 3.12 and 3.13. `tools/check_hidden_characters.py` fails on a hidden character, by the rule of the translator, in the name, the text or the target of a link of any file of the repository; write such a character as an escape.

`isabelle.yml` (Isabelle build of formal/core), job `build`: no `sorry`, `oops` or `axiomatization` in `formal/core/*.thy`, then the session and the check for oracles.

```bash
isabelle build -b -v -D formal/core
isabelle build -e -v -d formal/core -D formal/checks
```

## What must not break

- `evaluator/generated/TRIEL.hs` is exported by Isabelle from the theories of `formal/core` (the `export_code` at the end of `formal/core/TRIEL_Derived_Exec.thy`) and is never edited by hand. Change the theories and export it again; CI checks that the committed file is exactly what Isabelle exports.
- `parser/triel.lark` and `TRIEL-grammar-v2_5-core.ebnf` are kept in step by hand: change both.
- The expected reports `examples/core/scenarios/*.expected` and the expected classification `examples/core/classification.expected` were written by hand from the text of the specifications, so that the evaluator is not checked against its own output. The exceptions, and which expected reports were committed before the evaluator was run on them, are listed in `examples/core/README.md`, in the paragraph that begins "The expected outputs": among them are the scenarios added after the independent reviews of `sensor_overheat` and of the merchant examples, the 26 scenarios `examples/core/scenarios/treasury_*.scn`, and the four scenarios `examples/core/scenarios/purpose_*.scn`, whose expected outputs are the reports printed by the evaluator, which agreed with the derivation by hand. Do not write an expected report from the output of the evaluator. The same holds for the outcomes in the scripts of `examples/quantum_era` and `examples/short_lets`; the README of each says when they were written and lists the changes made after the first run.
- The three files of the Specification are listed in `LICENSE.md`, section 1. Version 2.5.1 is these files at tag v2.5.1: a change of the grammar or of the semantics of the formal core on `main` is not part of it and is not covered by its OWFa 1.0 statement (`README.md`, section "Status").
- Contributions are accepted under the Contributor License Agreement (`CLA.md`); `CONTRIBUTING.md` says how to sign it.
