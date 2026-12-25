# The package triel

The wheel of the package `triel`, installed with pip on Linux x86_64 (`pip install` with the path of the wheel file), installs:

- the command `triel`:
  - `triel check SPEC TRACE [--json] [--last] [--evaluator PATH] [--core FILE]`, exactly as `python3 parser/triel.py check` ([`evaluator/README.md`](../evaluator/README.md#triel-check));
  - `triel actions SPEC`, exactly as `python3 parser/triel_to_core.py --actions SPEC`;
  - `triel provenance [--verify]`, the record of the build (below);
- the library of a host, `triel_host` ([`parser/triel_host.py`](../parser/triel_host.py)): `import triel_lang` puts the folder of the programs of `parser/` on `sys.path`, so that `import triel_host` follows;
- the evaluator: one static binary, compiled in CI from the code exported from `formal/core`.

The distribution is `triel`, the import package `triel_lang`; Python 3.10 or later, and `lark==1.3.1`: to find a second reading of a text the translator works inside the Earley parser of lark, and with a lark that does not have the two parts it needs there, such as 1.1.5, it stops with a `RuntimeError` that names 1.3.1. Version 0.1.0. The wheel is built by [`.github/workflows/release.yml`](../.github/workflows/release.yml) and is tagged `py3-none-manylinux_2_17_x86_64`: the binary does not depend on the version of Python or of the C library of the machine. A wheel built in CI is the artifact `wheels` of a run of `release.yml`: take it from a run on `main` in which the job `accept` passed (the jobs `publish`, `testpypi`, `attest` and `verify-attestation` of point 7 and point 8 below do not run there), in the Actions tab of the repository (a GitHub account is needed, and the artifact is kept for 7 days); section "Build and check" below says how to build a wheel locally. There is no release of this project on PyPI: install the wheel with `pip install` and the path of the wheel file, and do not run `pip install triel`, which would install whatever another party may publish under that name. On another platform, build the evaluator from a clone ([`evaluator/README.md`](../evaluator/README.md)) and set `TRIEL_EVALUATOR` or pass `--evaluator`.

A trace names its specification by a path; in the installed package, which has no repository, a relative path is read against the current directory (in a clone, against the root of the repository).

## The layout of the package

```
triel_lang/__init__.py           the launcher: packaging/triel_lang/__init__.py
triel_lang/parser/               triel.py, triel_eval.py, triel_to_core.py, triel_host.py, triel.lark,
                                 hidden_characters.txt (the table of hidden characters of the translator)
triel_lang/evaluator/triel-eval  the evaluator
triel_lang/LICENSE-APACHE, NOTICE, THIRD_PARTY_NOTICES
triel_lang/licenses/             the licence texts of the components of the evaluator
triel_lang/PROVENANCE.json       the record of the build
```

The files of `parser/` are byte for byte those of the commit named in `PROVENANCE.json`. `PROVENANCE.json` holds the commit, the sha256 of `evaluator/generated/TRIEL.hs` and `evaluator/Main.hs` at that commit, the path and the sha256 of the binary, the GHC bindist and its sha256, the Alpine image, the versions of the Alpine packages `musl-dev`, `gcc` and `binutils` it was built with, the URL of the CI run, and the sha256 of every other file under `triel_lang/`.

## From the proved theories to the binary: the chain

1. The theorems of `formal/core` are checked by Isabelle (trusted: Isabelle/HOL).
2. `evaluator/generated/TRIEL.hs` is exported from the theories (trusted: the code generator of Isabelle).
3. The job `export` of `release.yml` repeats, in the run that builds the wheel, the three steps of `evaluator.yml` that export the code and check that the committed code is the exported code, one right after the other.
4. GHC 9.6.7, from the bindist `ghc-9.6.7-x86_64-alpine3_12-linux-static-int_native.tar.xz` pinned by its sha256, compiles `TRIEL.hs` with `Main.hs` into one static binary, in the image `alpine:3.20` pinned by its digest ([`build_in_alpine.sh`](build_in_alpine.sh)). Its bignum backend is native, so the binary contains no GMP; it is linked against musl, so it contains no glibc, and it loads nothing at run time: no program interpreter, no shared library. Trusted: GHC, its runtime and its base libraries, libffi 3.4.6 as bundled with GHC, musl, the GCC runtime library, and the binutils and gcc of the Alpine packages of the day, whose versions the record names. `Main.hs` is tested, not proved.
5. The log of the job `evaluator-alpine` shows: the line of docker that it pulled the pinned image; the sha256 of the bindist (`BINDIST_SHA256`); the link trace of `ld --trace`, every object and archive that went into the binary (`LINKED`); the owners of the libraries of musl and gcc (`OWNER`) and the versions of the packages (`APK`); the sha256 of each licence text (`LICENSE_SHA256`); the GHC version measured in the binary (`+RTS --info`); the sha256 of the binary (`EVALUATOR_SHA256`). Each of these lines is printed by its own step of the host, from a file that `build_in_alpine.sh` wrote; [`check_evaluator.py`](check_evaluator.py) checks that the binary is static, holds no mark of GMP or glibc, and that its link trace is the expected one: the 21 expected names, each in the folder of its component.
6. [`build_wheel.py`](build_wheel.py) writes every file of the repository it ships from `git show HEAD:PATH`, refuses a working tree whose shipped files differ from HEAD, and takes the binary and the licence texts from the artifact of `evaluator-alpine`. The job `wheel-linux` (Python 3.12) installs the wheel in a new virtual environment and checks it ([`test_package.py`](test_package.py)): `triel provenance --verify`; that `--verify` finds a changed, a removed and an added file; `triel check --last` gives `BLOCK` (exit 3) and `ALLOW` (exit 0), also as JSON and under the POSIX locale; and the conformance suite of `examples/core/conformance` on both levels, with the installed `triel`. Its last step builds the wheel a second time, from the same commit and the same artifact of `evaluator-alpine`, into another folder, and checks that the two files have the same name and the same sha256 (`test_package.py same-wheel`, which names each file inside that differs). The jobs `wheel-linux-py310`, `wheel-linux-py311` and `wheel-linux-py313` (Python 3.10, 3.11 and 3.13) install the same wheel and check `triel provenance --verify` and `triel check --last`: `BLOCK` (exit 3), `ALLOW` (exit 0), and `BLOCK` in the JSON of the first.
7. The job `summary` posts the values on the commit as a comment ([`summary.py`](summary.py)); the job `accept` runs `packaging/accept71.py check-set` (the wheel against the commit and against the log of `evaluator-alpine`) and `check-summary` in the same run, and refuses a run in which one of these values is wrong or missing, those of the second build and of Python 3.10, 3.11 and 3.13 among them. Two jobs upload the wheel of the run, each under one condition, and nothing is uploaded in any other run. The job `publish` uploads it to PyPI: in the repository `triel-lang/grammar` only, on the push of the tag `v2.6`, after the jobs `accept` and `verify-attestation` succeeded. The job `testpypi` uploads it to TestPyPI: in that repository only, when the workflow is started by hand on `main` with its input `testpypi` on, after the job `accept` succeeded. Each of the two downloads the artifact `wheels` of its run, compares the file with the name and the sha256 that `wheel-linux` gave, and refuses a wheel whose name or whose `METADATA` is not of version 2.6.0, the `RELEASE_VERSION` of `release.yml`; it builds nothing and runs no code of the repository. The jobs name the environments `pypi` and `testpypi`; whether somebody has to approve an upload is a setting of these environments in the repository, not of the workflow file.
8. The user installs the wheel. Trusted: GitHub Actions and pip. Only a wheel of version 2.6.0 that is built for the tag `v2.6` on a commit of `main` gets an artifact attestation, which binds the file to its run: the job `attest` signs it, in the repository `triel-lang/grammar` only, once GitHub has answered that the commit of the tag is on `main`, and the job `verify-attestation` checks the attestation with the command below. The same wheel gets no second attestation when the run is started again; a run that builds the wheel anew ("Re-run all jobs", or the tag pushed again) can give a wheel with other bytes, which gets one of its own. The command that checks a wheel, `WHEEL` being its file:

   ```bash
   gh attestation verify WHEEL --repo triel-lang/grammar --signer-workflow triel-lang/grammar/.github/workflows/release.yml --source-ref refs/tags/v2.6
   ```

   Without the last two options the command also accepts a wheel attested on another branch or by another workflow of the repository. The attestation says from which commit and by which workflow the wheel was built, and nothing more. For a wheel without an attestation, as that of every run on a branch is, the URL of the run in `PROVENANCE.json` is a claim of the wheel.

Not given: a reproducible build (the same commit gave the same binary in two runs, but nothing guarantees it); a proof of `Main.hs`, of the translator, of `triel_host`, or of what a host records. The pin of the bindist rests on the file `SHA256SUMS` of one host, whose signature is not checked.

## triel provenance

`triel provenance` prints `PROVENANCE.json` and the binary that `triel check` will run: the shipped one, or the one named by `TRIEL_EVALUATOR`; `triel check --evaluator PATH` runs another binary too. `triel provenance --verify` checks the installed files against the record and exits 1, naming each, on a changed file, a removed file, or a file under `triel_lang/` that the record does not list. The bytecode that Python writes (`__pycache__/*.pyc`) is not checked. The check is of the integrity of the installation, not a proof of how CI built the files: whoever can change the files can change the record too.

## Licences

The evaluator contains code of other projects; `THIRD_PARTY_NOTICES` names each component, its licence, and the files of its licence texts:

- TRIEL (Apache-2.0);
- the GHC runtime system and the libraries rts, ghc-prim, ghc-bignum and base (BSD-3-Clause);
- libffi 3.4.6, bundled with GHC as libCffi (MIT);
- musl 1.2.5 (MIT);
- the GCC runtime library libgcc, libgcc_eh, crtbeginT.o and crtend.o (GPL-3.0-or-later WITH GCC-exception-3.1).

The licence texts are fetched at build time from the pinned upstream archives of [`licence_sources.json`](licence_sources.json), each archive and each text checked by its sha256, and written into the wheel; when the site of an archive does not answer, its texts are taken from GitHub (`AT_TAG` of [`check_evaluator.py`](check_evaluator.py)), each checked by the same sha256 ([`test_check_evaluator.py`](test_check_evaluator.py)). They are never committed, since they name other people and `artifact/check_anonymous.sh` must not find them in the repository. The texts of GCC are those of the release 13.2.0; Alpine builds a snapshot of 13.2.1. The notices are a reading of the texts, not legal advice.

## Build and check

In CI, `release.yml` runs on every push to `main` and to the branches that it names, on tags `v*`, and by hand. Locally, a wheel can be built before CI with an evaluator built on the machine; its version is `0.1.0+local`, its record has no bindist, image, packages or run, it has no licence texts, and it is never a release:

```bash
python3 packaging/build_wheel.py --local --evaluator evaluator/triel-eval --out /tmp/wheels
python3 -m venv /tmp/v && /tmp/v/bin/pip install /tmp/wheels/triel-0.1.0+local-py3-none-manylinux_2_17_x86_64.whl
python3 packaging/test_package.py tamper --venv /tmp/v
python3 packaging/test_package.py block-allow --venv /tmp/v
python3 packaging/test_package.py block --venv /tmp/v
```

`packaging/accept71.py` is the acceptance script of the package: CI runs its checks `check-set` and `check-summary` in the job `accept`. It also holds checks of parts that are not in this repository.
