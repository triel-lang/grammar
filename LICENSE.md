# License

This repository contains material under different terms: the TRIEL Language Specification (section 1), code (section 2), the skill for AI agents (section 3), and other files (section 4). This file governs; the summary in `README.md` does not.

## 1. TRIEL Language Specification, version 2.5.1: OWFa 1.0

The TRIEL Language Specification is made available under the Open Web Foundation Final Specification Agreement 1.0 (OWFa 1.0).

Bound Entity: Dmitri Chistyakov
Specification: TRIEL Language Specification, version 2.5.1 (Core Language Edition), errata to version 2.5
Date: October 21, 2026

The Specification consists of exactly these files, in the state of tag `v2.5.1`:

- `TRIEL-grammar-v2_5-core.ebnf`
- `TECHNICAL_REPORT.md`
- `formal/core/CORE.md`

No other file in this repository is part of the Specification.

**What the Specification covers.** The Specification defines the TRIEL language: its syntax, its semantic rules and the meaning of its core. It does not define any method of compiling a TRIEL specification. Compilation, intermediate representations, the generation of output artifacts, and the hashing or signing of output artifacts are outside the Specification. Where the Specification says that a behavior is compiler-defined, it refers to that behavior and does not describe it. The `HASH` values that the Specification requires on `IMPORT`, `EXECUTE` and `REPLACES` pin the content of inputs only.

Full text of the agreement: https://www.openwebfoundation.org/the-agreements/the-owf-1-0-agreements-granted-claims/owfa-1-0

**Earlier versions.** The OWFa 1.0 statements made on July 17, 2026 for the TRIEL Language Specification, version 2.4 (Core Language Edition), and on October 16, 2026 for version 2.5 (Core Language Edition), which consists of the same three files in the state of tag `v2.5` (commit `57c5410`), remain in effect for those versions.

## 2. Code: Apache License 2.0, or BSD-3-Clause for `formal/core/`, `formal/mfotl/`, `formal/evidence/` and `formal/status/`

The code in `formal/core/` is available, at your option, under the Apache License, Version 2.0, or under the BSD 3-Clause License (SPDX: `Apache-2.0 OR BSD-3-Clause`). It comprises the Isabelle theories, `ROOT`, `document/` and the build log. `formal/core/CORE.md` is not code; it is part of the Specification (section 1).

The code in `formal/mfotl/` is available on the same terms. It comprises the Isabelle theories and the `ROOT` files in `formal/mfotl/` and its subfolders.

The code in `formal/evidence/` is available on the same terms. It comprises the Isabelle theories and the `ROOT` files in `formal/evidence/` and its subfolders.

The code in `formal/status/` is available on the same terms. It comprises the Isabelle theories and the `ROOT` files in `formal/status/` and its subfolders.

All other code is licensed under the Apache License, Version 2.0:

- `evaluator/`: the evaluator, including the Haskell code exported from `formal/core/`.
- `parser/`: the reference parser, the translator to the core and their tests.
- `examples/`: example specifications, scenarios and expected results.
- `hosts/`: the adapters that call `triel check` from the system that runs an agent, and their tests.
- `packaging/`: the scripts that build and check the wheel of the package `triel`, and the files of this folder that the wheel ships.
- `tools/`: helper scripts.
- `artifact/`: the Dockerfile of the artifact image, its scripts, the comparison with other tools and its recorded outputs, and the theory that names the theorems cited in the paper.
- `formal/checks/`: the session `TRIEL_Core_Checks`, which checks the named theorems of `formal/core/` for oracles.
- `formal/derived_cases/`: the session `TRIEL_Derived_Cases`, which proves the reports of 20 cases of `examples/core/derived/`.
- `.github/`: the CI workflows.

The full text of the Apache License 2.0 is in `LICENSE-APACHE`; the notice to keep when redistributing under it is in `NOTICE`. The full text of the BSD 3-Clause License is in `LICENSE-BSD`.

Copyright 2026 Dmitri Chistyakov.

## 3. Skill for AI agents: CC BY 4.0

The skill for AI agents in `.agents/skills/triel/`, which `.claude/skills/triel` links to, is licensed under the Creative Commons Attribution 4.0 International License (SPDX: `CC-BY-4.0`). The license covers the text only: the whole text of `SKILL.md`, the commands, traces and fragments of specifications in it included. It grants no patent rights (section 5). The code that the skill runs is in `parser/` and `evaluator/`, under section 2.

Full text of the license: https://creativecommons.org/licenses/by/4.0/legalcode

© 2026 Dmitri Chistyakov

## 4. Other files

`TRIEL-grammar-v2.3.3-core.ebnf`, an earlier grammar kept for reference, keeps the terms stated in its own header.

All other files, including `README.md`, `AGENTS.md`, `RELATED_WORK.md` and `FOUNDATIONS.md`, are not licensed under this file. © 2026 Dmitri Chistyakov.

## 5. Patents and trademarks

No patent rights are granted other than those stated in OWFa 1.0 for the Specification and in section 3 of the Apache License 2.0 for the code. No trademark rights are granted.

## 6. Contributions

Contributions are accepted under the TRIEL Contributor License Agreement (`CLA.md`). How to sign it is described in `CONTRIBUTING.md`.

