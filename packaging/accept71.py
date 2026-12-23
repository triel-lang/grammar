#!/usr/bin/env python3
"""Acceptance of stage 71: the Linux x86_64 package (71a), the MCP gate (71b1) and its
deployment as another OS user (71b2).

Python 3.10+, standard library only; git is called as a program. Run with python3 -I.
PART is 71a, 71b1 or 71b2 (default 71a). The codes of the checks are below; the criteria
of task71.md (A1-A9, B1-B5, E1-E3) name them.

71a, the package
  check-files --repo DIR --base REV --head REV --part PART                         (A1 B1 E1)
      D1 the paths that differ between BASE and HEAD (git diff --no-renames -z) are all the
         REQUIRED_FILES of the part, otherwise only OPTIONAL_FILES; nothing of FORBIDDEN.
  check-wheel WHEEL --repo DIR --sha SHA [--part PART] [--local]                   (A3 B5)
      With --local (a wheel of build_wheel.py --local, before CI): W1 accepts a +local
      version, and W3, W5 and the licence texts of W7 are not judged.
      W1 the name is triel-V-py3-none-manylinux_2_17_x86_64.whl, V without a local part;
      W2 every file of SHIPPED is byte for byte the file of SHA; triel_lang/ holds no other
         file but PROVENANCE.json, evaluator/triel-eval and the licence texts of COMPONENTS, and
         the wheel holds no other file outside it but METADATA, WHEEL, entry_points.txt and RECORD
         in triel-V.dist-info/;
      W3 PROVENANCE.json: commit SHA; exported_code_sha256 and main_hs_sha256 of TRIEL.hs and
         Main.hs at SHA; evaluator and evaluator_sha256 the shipped binary; files every file
         but itself with its sha256; bindist, bindist_sha256 = BINDIST = the pins of
         release.yml at SHA; alpine_image = ALPINE_IMAGE; alpine_packages names musl-dev, gcc
         and binutils; the binary holds the string 9.6.7 (weak; L1 reads the measured version);
      W4 ELF64 x86-64, executable in the zip;
      W5 static (no interpreter, no DT_NEEDED), no GMP mark, no glibc mark;
      W6 RECORD lists every file but itself once, with its sha256 and size, nothing else;
      W7 METADATA: Requires-Python >=3.10; Requires-Dist exactly REQUIRES[part]; for 71b parts
         Provides-Extra: mcp; entry_points.txt the console scripts SCRIPTS[part] and nothing else;
         THIRD_PARTY_NOTICES lists exactly
         COMPONENTS; every licence text has the sha256 of LICENSE_TEXTS.
  check-set DIR --repo DIR --sha SHA --run-log LOG --run-id N [--part PART]        (A3 B5)
      S1 DIR holds exactly one wheel and nothing else; then check-wheel;
      LOG is either the log of gh run view N --log (by step) or the raw log of the job
      evaluator-alpine from the API (the job accept reads it while the run goes on), whose
      groups "##[group]Run TITLE" are named by the first lines of the steps of release.yml at
      SHA (they must differ). The same rule judges both: each kind of line (PRINTED_BY) only in
      its step; the echo of the run scripts does not count.
      L1 in LOG, job evaluator-alpine: "Build the evaluator in Alpine" prints the line
         IMAGE_DIGEST_LINE (docker pulled the pinned image); "The GHC of the evaluator" prints
         ("GHC version", "9.6.7"); "The sha256 of the evaluator" prints EVALUATOR_SHA256 of the
         wheel's binary; "Download the GHC bindist" prints BINDIST_SHA256 of BINDIST; "Owners and
         versions of the Alpine packages" prints APK lines equal to alpine_packages; ci_run is
         the run N of CI_REPOS;
      L2 "Link map of the evaluator" prints the raw trace file, each line prefixed LINKED: GHC's
         progress lines "[k of n] Compiling|Linking ..." are skipped, every other line is a path;
         the normalised names are exactly EXPECTED_LINK, each in the folder of its component;
         OWNER lines give the owners of OWNED; LICENSE_SHA256 lines equal LICENSE_TEXTS.
  check-summary COMMENTS --sha SHA --repo DIR [--run-id N] [--wheels DIR] [--part PART] (A4)
      Q1 every key of want() has its value in the latest "Package (run N)" comment of
         github-actions[bot]; N/N with N the cases of manifest.json at SHA;
      Q2 the summary is for SHA (and with --run-id the latest comment of run N); with
         --wheels, the sha256 of the wheel;
      Q3 the export check succeeded in the same run.
  check-workflow --repo DIR --rev REV [--part PART]                                (A5 B5 E2)
      F1 the three export steps of the job export are, as text, those of build-evaluator of
         evaluator.yml, and one right after the other in release.yml;
      F2 the jobs are exactly JOBS, each with its needs, runner and if; the jobs of
         PYTHON_JOBS set up their Python, the version a string, before every other step but
         the checkout;
      F3 each job has its steps of STEPS[part] in order; each of them but an upload has an id;
         the steps after AFTER[job] carry the line  if: ${{ !cancelled() }};
      F4 GHC_BINDIST, GHC_BINDIST_SHA256 and ALPINE_IMAGE are pinned in release.yml, and the
         job evaluator-alpine runs the image ALPINE_IMAGE;
      F5 on: push branches exactly TRIGGER_BRANCHES, tags v*, and workflow_dispatch with the
         one input testpypi, a boolean, false by default; no other event and no other key
         (TRIGGER_KEYS); no continue-on-error;
      F6 the jobs of evaluator.yml in EVAL_STEPS[part] have those steps in order, and every
         job of evaluator.yml but evaluate is in the needs of evaluate;
      F7 packaging/licence_sources.json at REV is LICENSE_SOURCES;
      F8 the job accept is accept_job_text(part), line for line (only blanks at line ends,
         empty lines and comment lines are ignored): its header, the checkout at CHECKOUT, the
         download of "wheels" with DOWNLOAD_ARTIFACT, the step with exactly its env and the
         body ACCEPT_FETCH + ACCEPT_COMMANDS "|| rc=1" + "exit $rc"; each acceptance step of
         evaluator.yml is eval_accept_step_text(), the last step of its job, with only uploads
         between it and the step that writes the judged files, in a job without env, defaults
         or container; the workflow env of each file has exactly WORKFLOW_ENV; no workflow-wide
         defaults, no key BASH_ENV or ENV; no workflow contains the text ACCEPT71.
      F9 what uploads and what signs: the jobs publish, testpypi, attest and
         verify-attestation of release.yml are release_job_text(), line for line (as F8
         reads the job accept); no other job can upload or sign: none has the permission
         id-token or attestations, a permissions key that is not a block of contents and
         actions, an environment, or one of the actions of PyPI and of the attestation; the
         permissions of the workflow are contents: read alone; no line names a secret or a
         password; every action of a job but accept, which F8 holds, is pinned by the full
         SHA of ACTION_PINS; RELEASE_VERSION of the workflow env is that of this script.
  check-log LOG                                                                    (A3)
      L1 and L2 on the by-step log the session saves, without the wheel: each line in its
      step, one EVALUATOR_SHA256, the pins, the link map, the owners, the licence texts.
  check-accept LOG [LOG ...] --sha COMMIT --run-id N [--eval-run-id M] [--part PART]
                                                                                   (A3 A4 B2 B3 B5 E3)
      X1 in the logs (gh run view N --log of release.yml, and of evaluator.yml from 71b1 on),
         each step of ACCEPT_STEPS[part] prints the line "SHA256  packaging/accept71.py" with
         the sha256 of this script, and for each of its commands exactly one line
         "ACCEPT71 PART COMMIT RUN COMMAND RESULT: ACCEPTED", PART that of STEP_PART, COMMIT
         the full --sha, RUN N for release.yml and M for evaluator.yml; no line REJECTED.
  check-copy --repo DIR --rev REV                                                  (A1 B1 E1)
      C0 packaging/accept71.py at REV is byte for byte this script; run it from the attached
         file (it refuses to run as packaging/accept71.py of a clone); it prints the sha256.
  check-probe NAME COMMENTS --sha SHA --base REV --repo DIR [--run-log LOG] [--runs JSON]  (A7)
      P1 the probe commit has one parent, BASE, and changes exactly PROBE_PATHS[NAME]; in its
         summary every key of PROBES[NAME]["fail"] has exactly its failing value (a null, a
         skip or another code is not a catch), and every key of "pass" its value of want().
         The probes accept and provenance also need --run-log, the log of the probe's release
         run (its summary step prints "Package (run N)" of the summary). accept also --runs, the
         check runs: the job accept is there and skipped, the log has none of its lines, and X1
         finds them missing; provenance: X1 reads "check-set ... REJECTED" for the probe's commit
         and run.
  check-runs JSON [--part PART]                                                    (A6)
      R6 the latest run of each name counts; every name of REQUIRED_RUNS[part] concludes
         success; no run concludes failure, cancelled, timed_out, action_required,
         startup_failure or stale.

71b1, the gate
  check-junit XML                                                                  (B2)
      U1 every test of TESTS_SOURCE and TESTS_INSTALLED is in the JUnit XML once and passed;
         no test of the file skipped, failed or in error.
  mutate --repo DIR --evaluator PATH [--python PY] [--workers N] [--limit SECONDS]  (B4)
      M1 hosts/mcp/mutations.json at HEAD names exactly the mutations of MUTATIONS; each old
         line occurs exactly once in hosts/mcp/triel_mcp_gate.py, is one line and carries
         "# mutation: NAME"; each new line is one other line;
      M0 in a worktree of HEAD, with TRIEL_MCP_GATE_EVALUATOR=PATH, every test of TESTS_SOURCE
         passes;
      M2 with each mutation applied alone, the mutated file compiles, its control test passes
         and its own test fails (a mutation that breaks the gate is invalid, not a catch);
      M3 the whole run, with up to --workers worktrees (default 4), takes at most --limit
         seconds (default 1800).
  run-c1 --gate "CMD" --workdir DIR --repo DIR [--phase P] [--result FILE] [--evaluator PATH]
      Scenario C1 of hosts/claude-code/README.md through the gate, with the client of this
      script; the journals are written by the gate and by the unchanged payments_server.py.
  check-journal GATELOG BACKEND                                                    (B3)
      J0 the gate journal has only the events allowed, executed, held (of JOURNAL_EVENTS), in
         the sequence of C1, with the reasons "monitor TERM N blocks" of C1;
         the backend journal is the one payment of INV-1;
      J1 the calls of BACKEND are exactly the allowed calls (implied by J0 on a C1 journal);
      J3 every outcome line is for the call allowed just before it;
      J4 nothing is allowed after an unknown outcome until "resolved" (implied by J0 on C1).
  write-c1-client --out FILE / check-c1-client --repo DIR --rev REV                (B3 E3)
      K1 hosts/mcp/run_c1.py is byte for byte the standalone client of this script.

71b2, the gate as another OS user
  (run_c1.py) users-plan --config F --venv D --src D --gate-user U --serve "ARGV" --out P
              (as root: also records the real path of the venv's python and the folder of
              triel_lang, the "machine" part of the plan)
              users-probe --plan P (--as-agent | --as-owner) [--out F]
  check-users AGENT OWNER CONFIG RESULT [--serve ARGV] [--venv D] [--src D] [--gate-user U]  (E3)
      H1 both probes carry the plan that users_plan derives from CONFIG and the serve argv
         (by default that of DEPLOY); the agent's uid is neither 0 nor the owner's, and the
         owner's gid is not among the agent's groups; the owner can read everything of
         owner_read and write everything of owner_write, and cannot write owner_write_denied
         (the gate's user cannot change its own code, nor any folder on the way to it); the
         agent is denied, with EACCES or EPERM, every path of agent_read_denied and
         agent_write_denied (files and every folder up to /), and sudo refuses (or a time-out
         stops) every command of sudo_refused; sudo -n -l of the agent lists exactly one
         command, the serve argv; the allowed line started from a folder of the agent that
         holds triel_lang/mcp_gate.py does not import it (while the same module run without -I
         does: the control); RESULT (the answers of the calls of run_c1.py, run by the agent)
         has the first call of C1 executed, by the agent's uid.

  --selftest  every check passes on a correct input and fails on each of its probes.

Exit code: 0 if every criterion passes; 1 if one fails (a line FAIL per failure); 2 usage.
The last line of every check is "ACCEPT71 PART COMMIT RUN COMMAND RESULT: ACCEPTED" or
"... REJECTED (N failures)": PART, COMMIT and RUN from --part, --sha (resolved) and --run-id,
else from TRIEL_PART, GITHUB_SHA and GITHUB_RUN_ID, else "-". X1 reads it in the logs of CI.
"""
import base64
import concurrent.futures
import csv
import errno
import hashlib
import io
import json
import os
import posixpath
import py_compile
import re
import shlex
import struct
import subprocess
import sys
import tempfile
import time
import xml.etree.ElementTree as ET
import zipfile
from pathlib import Path

GHC_VERSION = "9.6.7"
TAG = "manylinux_2_17_x86_64"
CI_REPOS = ("triel-lang/grammar", "triel-lang/grammar-ci")
PARTS = ("71a", "71b1", "71b2")
# Measured in grammar-ci, branch probe71-alpine, runs 46662655370, 46663515753, 46664210308,
# 46674779295, 46676289006 and 46677021316 (01.12.2026).
BINDIST = ("ghc-9.6.7-x86_64-alpine3_12-linux-static-int_native.tar.xz",
           "7c411cf5285f32c977bf1ed66e2cf7b54f59af2056ed1d125b93c62a724844be")
ALPINE_IMAGE = "alpine:3.20@sha256:d9e853e87e55526f6b2917df91a2115c36dd7c696a35be12163d44e6e2a4b6bc"
ALPINE_PACKAGES = ("musl-dev", "gcc", "binutils")
# The upstream sources of the licence texts, with the sha256 of the archive (as downloaded in
# run 46677021316; the GHC source also by SHA256SUMS of downloads.haskell.org) and of each text.
LICENSE_SOURCES = {
    "https://downloads.haskell.org/~ghc/9.6.7/ghc-9.6.7-src.tar.xz":
        "d053bf6ce1d588a75cfe8c9316269486e9d8fb89dcdf6fd92836fa2e3df61305",
    "https://musl.libc.org/releases/musl-1.2.5.tar.gz":
        "a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4",
    "https://github.com/libffi/libffi/releases/download/v3.4.6/libffi-3.4.6.tar.gz":
        "b0dea9df23c863a7a50e825440f3ebffabd65df1497108e5d437747843895a4e",
    "https://ftp.gnu.org/gnu/gcc/gcc-13.2.0/gcc-13.2.0.tar.xz":
        "e275e76442a6067341a27f04c5c6b83d8613144004c0413528863dc6b5c743da",
}
LICENSE_TEXTS = {  # file of the wheel under triel_lang/ -> (member of the archive, sha256)
    "licenses/ghc-LICENSE.txt": ("ghc-9.6.7/LICENSE", "e06c13b8a117652621781c15d622bd4c62c568307954f7136955b4b656d14ec1"),
    "licenses/ghc-base-LICENSE.txt": ("ghc-9.6.7/libraries/base/LICENSE",
                                      "768c070bd0b7d820d169ee8153d5487acfc262cbbc10dfce18d05c0bb2d2800d"),
    "licenses/ghc-prim-LICENSE.txt": ("ghc-9.6.7/libraries/ghc-prim/LICENSE",
                                      "e17dc2656f2bdc4b5715a6a35fa4cdfa403b0e95a8d63e97366818e067fe6f6e"),
    "licenses/ghc-bignum-LICENSE.txt": ("ghc-9.6.7/libraries/ghc-bignum/LICENSE",
                                        "e06de4065c35a04115f989bd4922ae9446a68c6cbd7f21a8c9703ad259e374ac"),
    "licenses/libffi-LICENSE.txt": ("libffi-3.4.6/LICENSE", "67894089811f93fca47a76f85e017da6f8582d4ba0905963c6e0f1ad6df7a195"),
    "licenses/musl-COPYRIGHT.txt": ("musl-1.2.5/COPYRIGHT", "f9bc4423732350eb0b3f7ed7e91d530298476f8fec0c6c427a1c04ade22655af"),
    "licenses/gcc-COPYING3.txt": ("gcc-13.2.0/COPYING3", "8ceb4b9ee5adedde47b31e975c1d90c73ad27b6b165a1dcd80c7c545eb65b903"),
    "licenses/gcc-COPYING.RUNTIME.txt": ("gcc-13.2.0/COPYING.RUNTIME",
                                         "9d6b43ce4d8de0c878bf16b54d8e7a10d9bd42b75178153e3af6a815bdc90f74"),
}

SHIPPED = {"71a": {**{f"parser/{f}": f"triel_lang/parser/{f}" for f in
                      ("triel.py", "triel_eval.py", "triel_to_core.py", "triel_host.py", "triel.lark", "hidden_characters.txt")},
                   "packaging/triel_lang/__init__.py": "triel_lang/__init__.py",
                   "packaging/THIRD_PARTY_NOTICES": "triel_lang/THIRD_PARTY_NOTICES",
                   "LICENSE-APACHE": "triel_lang/LICENSE-APACHE", "NOTICE": "triel_lang/NOTICE"}}
SHIPPED["71b1"] = SHIPPED["71b2"] = {**SHIPPED["71a"], "hosts/mcp/triel_mcp_gate.py": "triel_lang/mcp_gate.py"}
REQUIRES = {"71a": ["lark==1.3.1"]}
REQUIRES["71b1"] = REQUIRES["71b2"] = ["lark==1.3.1", 'mcp==2.3.0; extra == "mcp"']
SCRIPTS = {"71a": {"triel": "triel_lang:main"}}
SCRIPTS["71b1"] = SCRIPTS["71b2"] = {"triel": "triel_lang:main", "triel-mcp-gate": "triel_lang.mcp_gate:main"}

TRIEL = "TRIEL evaluator and parser"
GHC = "GHC runtime system and libraries rts, ghc-prim, ghc-bignum, base"
LIBFFI = "libffi 3.4.6, bundled with GHC as libCffi"
MUSL = "musl libc 1.2.5"
GCC = "GCC runtime library libgcc, libgcc_eh, crtbeginT.o, crtend.o"
COMPONENTS = {TRIEL: ("Apache-2.0", ["LICENSE-APACHE", "NOTICE"]),
              GHC: ("BSD-3-Clause", ["licenses/ghc-LICENSE.txt", "licenses/ghc-base-LICENSE.txt",
                                     "licenses/ghc-prim-LICENSE.txt", "licenses/ghc-bignum-LICENSE.txt"]),
              LIBFFI: ("MIT", ["licenses/libffi-LICENSE.txt"]),
              MUSL: ("MIT", ["licenses/musl-COPYRIGHT.txt"]),
              GCC: ("GPL-3.0-or-later WITH GCC-exception-3.1",
                    ["licenses/gcc-COPYING3.txt", "licenses/gcc-COPYING.RUNTIME.txt"])}
# The normalised names of the raw link trace of run 46674779295, and the component of each.
EXPECTED_LINK = {"libHSrts-1.0.2.a": GHC, "libHSghc-prim-0.10.0.a": GHC, "libHSghc-bignum-1.3.a": GHC,
                 "libHSbase-4.18.3.0.a": GHC, "libCffi.a": LIBFFI,
                 "libc.a": MUSL, "libm.a": MUSL, "libpthread.a": MUSL, "librt.a": MUSL, "libdl.a": MUSL,
                 "crt1.o": MUSL, "crti.o": MUSL, "crtn.o": MUSL, "libssp_nonshared.a": MUSL,
                 "libgcc.a": GCC, "libgcc_eh.a": GCC, "crtbeginT.o": GCC, "crtend.o": GCC,
                 "Main.o": TRIEL, "TRIEL.o": TRIEL, "ghc_N.o": TRIEL}
FOLDERS = {GHC: "/opt/ghc/lib/", LIBFFI: "/opt/ghc/lib/", MUSL: "/usr/lib/", GCC: "/usr/lib/gcc/x86_64-alpine-linux-musl/"}
# The Alpine package (name before the version) that owns each file, as measured.
OWNED = {"libc.a": "musl-dev", "libssp_nonshared.a": "musl-dev", "libgcc.a": "gcc", "libgcc_eh.a": "gcc",
         "crtbeginT.o": "gcc"}
GMP_MARKS = (b"__gmpz", b"GHC.Num.Backend.GMP", b"GNU MP")
# The line docker prints when it pulls the pinned image (run 46684529333).
IMAGE_DIGEST_LINE = "Digest: " + "sha256:d9e853e87e55526f6b2917df91a2115c36dd7c696a35be12163d44e6e2a4b6bc"
GLIBC_MARKS = (b"GLIBC_", b"GNU C Library", b"glibc")

EXPORT_STEPS = ["Remove the exported code before the export", "Build TRIEL_Core and export the evaluator",
                "The committed code is the exported code"]
TRIGGER_BRANCHES = ["main", "stage71*", "release71-probe-*"]
PY310_IF = "${{ !cancelled() && needs.wheel-linux.outputs.wheel_built == 'true' }}"
# The release: the version of the wheel that may be uploaded or signed (RELEASE_VERSION of
# release.yml), the one repository, and the refs that the conditions of the jobs name.
RELEASE_VERSION = "2.6.0"
RELEASE_REPOSITORY = "triel-lang/grammar"
RELEASE_REF = "refs/tags/v2.6"
TESTPYPI_REF = "refs/heads/main"
IN_REPOSITORY = f"github.repository == '{RELEASE_REPOSITORY}'"
ON_THE_TAG = f"{IN_REPOSITORY} && github.event_name == 'push' && github.ref == '{RELEASE_REF}'"
ATTEST_IF = "${{ !cancelled() && needs.wheel-linux.outputs.wheel_built == 'true' && " + ON_THE_TAG + " }}"
VERIFY_IF = "${{ !cancelled() && needs.attest.result == 'success' }}"
PUBLISH_IF = ("${{ needs.accept.result == 'success' && needs.verify-attestation.result == 'success' && "
              + ON_THE_TAG + " }}")
TESTPYPI_IF = ("${{ needs.accept.result == 'success' && " + IN_REPOSITORY + " && github.event_name == "
               "'workflow_dispatch' && github.ref == '" + TESTPYPI_REF + "' && inputs.testpypi == true }}")
PYTHON_JOBS = {"wheel-linux-py311": "3.11", "wheel-linux-py313": "3.13"}  # job -> the Python it sets up
WHEEL_JOBS = ["wheel-linux", "wheel-linux-py310", *PYTHON_JOBS]
RELEASE_JOBS = ("attest", "verify-attestation", "publish", "testpypi")  # F9 holds their text
JOBS = {  # job -> (needs, runner, if)
    "export": ([], "ubuntu-24.04", None),
    "evaluator-alpine": (["export"], "ubuntu-24.04", None),
    "wheel-linux": (["evaluator-alpine"], "ubuntu-24.04", None),
    "wheel-linux-py310": (["wheel-linux"], "container: python:3.10-slim-bullseye", PY310_IF),
    **{j: (["wheel-linux"], "ubuntu-24.04", PY310_IF) for j in PYTHON_JOBS},
    "summary": (["export", "evaluator-alpine", *WHEEL_JOBS], "ubuntu-24.04", "always()"),
    "accept": (["export", "evaluator-alpine", *WHEEL_JOBS, "summary"], "ubuntu-24.04", "always()"),
    "attest": (["wheel-linux"], "ubuntu-24.04", ATTEST_IF),
    "verify-attestation": (["wheel-linux", "attest"], "ubuntu-24.04", VERIFY_IF),
    "publish": (["wheel-linux", "accept", "verify-attestation"], "ubuntu-24.04", PUBLISH_IF),
    "testpypi": (["wheel-linux", "accept"], "ubuntu-24.04", TESTPYPI_IF),
}
# The commands that run in CI, by job and step (the copy packaging/accept71.py), and the lines
# the step of release.yml must hold.
ACCEPT_STEPS = {"71a": {("accept", "Acceptance in CI"): ["check-set", "check-summary"]}}
ACCEPT_STEPS["71b1"] = {**ACCEPT_STEPS["71a"],
                        ("check-adapter", "Acceptance in CI of the gate"): ["check-junit", "check-journal"]}
ACCEPT_STEPS["71b2"] = {**ACCEPT_STEPS["71b1"],
                        ("check-mcp-users", "Acceptance in CI of the deployment"): ["check-users", "check-journal"]}
ACCEPT_COMMANDS = [
    'python3 -I packaging/accept71.py check-set wheels --repo . --sha "$GITHUB_SHA" --run-log evaluator.log '
    '--run-id "$GITHUB_RUN_ID" --part "$TRIEL_PART"',
    'python3 -I packaging/accept71.py check-summary comments.json --sha "$GITHUB_SHA" --repo . '
    '--run-id "$GITHUB_RUN_ID" --wheels wheels --part "$TRIEL_PART"']
DOWNLOAD_ARTIFACT = "actions/download-artifact@9000827ccba6bdab643e8b6fd33ac0654aef8333"  # v8.0.2
CHECKOUT = "actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1"  # as in the runs of probe71-alpine
# The first lines of the step "Acceptance in CI" (measured in run 46685262063: the API gives
# the log of a finished job while the run goes on; gh run view --job does not).
ACCEPT_FETCH = [
    "sha256sum packaging/accept71.py",
    """id=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID/jobs" --jq '.jobs[] | """
    """select(.name == "evaluator-alpine") | .id')""",
    'gh api --allow-escape-sequences "repos/$GITHUB_REPOSITORY/actions/jobs/$id/logs" > evaluator.log',
    'gh api --paginate "repos/$GITHUB_REPOSITORY/commits/$GITHUB_SHA/comments" > comments.json',
    "rc=0"]
# The steps of evaluator.yml that run checks in CI: each line that runs one begins so.
ACCEPT_EVAL_PREFIX = "python3 -I packaging/accept71.py "
# The part that each acceptance step prints (TRIEL_PART): release.yml says 71a in 71a and 71b1
# from 71b1 on (71b2 does not change it); check-adapter 71b1; check-mcp-users 71b2.
STEP_PART = {"accept": lambda part: "71a" if part == "71a" else "71b1",
             "check-adapter": lambda part: "71b1", "check-mcp-users": lambda part: "71b2"}
# The workflow whose run prints the lines of a job: --run-id or --eval-run-id of check-accept.
STEP_RUN = {"accept": "release", "check-adapter": "evaluator", "check-mcp-users": "evaluator"}
EVAL_ACCEPT_RUN = {
    "Acceptance in CI of the gate": ("accept-gate", [
        "python3 -I packaging/accept71.py check-junit mcp-junit/junit.xml",
        "python3 -I packaging/accept71.py check-journal mcp-c1/log.jsonl mcp-c1/backend_journal.jsonl"]),
    "Acceptance in CI of the deployment": ("accept-users", [
        "python3 -I packaging/accept71.py check-users ev/agent.json ev/owner.json /etc/triel/gate.json ev/result.json",
        "python3 -I packaging/accept71.py check-journal ev/log.jsonl ev/backend_journal.jsonl"])}
# The steps that may stand between the last step that writes the judged files and the
# acceptance step (uploads only), and the acceptance step is the last of its job.
EVAL_ACCEPT_AFTER = {"Acceptance in CI of the gate": "Scenario C1 through the gate",
                     "Acceptance in CI of the deployment": "Scenario C1 called by the agent"}
WORKFLOW_ENV = {"release.yml": ["GHC_BINDIST", "GHC_BINDIST_SHA256", "ALPINE_IMAGE", "RELEASE_VERSION"],
                "evaluator.yml": ["ISABELLE_VERSION", "ISABELLE_SHA256", "TRIEL_REQUIRE_EVALUATOR"]}
# Every action that a job of release.yml but accept may use, and the commit that pins it (F9).
ACTION_PINS = {
    "actions/checkout": "3d3c42e5aac5ba805825da76410c181273ba90b1",
    "actions/cache": "55cc8345863c7cc4c66a329aec7e433d2d1c52a9",  # v6.1.0
    "actions/setup-python": "6d4fd22b20465ccc0f7354476588e8df7c9ca0e0",  # v7.1.0
    "actions/upload-artifact": "ea165f8d65b6e75b540449e92b4886f43607fa02",
    "actions/download-artifact": "9000827ccba6bdab643e8b6fd33ac0654aef8333",
    "actions/attest": "1e69f48acb82d1966a394da916b4c1698aa569d6",  # v4.2.2
    "pypa/gh-action-pypi-publish": "7245906fb61fa33a13554f9d5fb856fe61758086"}  # v1.14.3, the commit of the tag
SETUP_PYTHON = f"actions/setup-python@{ACTION_PINS['actions/setup-python']}  # v7.1.0"
ATTEST_ACTION = f"actions/attest@{ACTION_PINS['actions/attest']}  # v4.2.2"
PYPI_ACTION = f"pypa/gh-action-pypi-publish@{ACTION_PINS['pypa/gh-action-pypi-publish']}  # v1.14.3"
TESTPYPI_URL = "https://test.pypi.org/legacy/"
# The command that a reader runs on the wheel (packaging/README.md), after gh attestation verify WHEEL.
VERIFY_OPTIONS = (f"--repo {RELEASE_REPOSITORY} --signer-workflow {RELEASE_REPOSITORY}/.github/workflows/release.yml "
                  f"--source-ref {RELEASE_REF}")
# The keys of on: of release.yml, each with its indentation, in their order (F5).
TRIGGER_KEYS = [(0, "on"), (2, "push"), (4, "branches"), (4, "tags"), (2, "workflow_dispatch"), (4, "inputs"),
                (6, "testpypi"), (8, "description"), (8, "type"), (8, "default")]
WHEEL_ENV = ["          WHEEL_NAME: ${{ needs.wheel-linux.outputs.wheel_name }}",
             "          WHEEL_SHA256: ${{ needs.wheel-linux.outputs.wheel_sha256 }}"]
# The comparison of the downloaded wheel with what wheel-linux gave, and with the version of the release.
SAME_AS_BUILT = ['          test -n "$WHEEL_SHA256"',
                 '          test "$(ls -A wheels)" = "$WHEEL_NAME"',
                 '          echo "$WHEEL_SHA256  wheels/$WHEEL_NAME" | sha256sum -c -']
OF_THE_RELEASE = [
    '          test "$WHEEL_NAME" = "triel-$RELEASE_VERSION-py3-none-manylinux_2_17_x86_64.whl"',
    """          version=$(unzip -p "wheels/$WHEEL_NAME" "triel-$RELEASE_VERSION.dist-info/METADATA" | sed '/^$/q' """
    """| grep '^Version:')""",
    '          test "$version" = "Version: $RELEASE_VERSION"']


def download_wheel_lines():
    return ["      - name: Download the wheel", f"        uses: {DOWNLOAD_ARTIFACT}", "        with:",
            "          name: wheels", "          path: wheels"]


def release_wheel_lines(ref):
    """The step of publish, testpypi and attest that ends the job unless the wheel is that of the release."""
    return (["      - name: The wheel of the release, as wheel-linux built it", "        id: wheel", "        env:"]
            + WHEEL_ENV + ["        run: |", f'          test "$GITHUB_REF" = {ref}'] + SAME_AS_BUILT + OF_THE_RELEASE)


def upload_job_lines(needs, cond, environment, ref, index, url=None):
    return ([f"    needs: [{', '.join(needs)}]", f"    if: {cond}", "    runs-on: ubuntu-24.04", "    timeout-minutes: 15",
             f"    environment: {environment}", "    permissions:", "      id-token: write", "    steps:"]
            + download_wheel_lines() + release_wheel_lines(ref)
            + [f"      - name: Upload the wheel to {index}", f"        uses: {PYPI_ACTION}", "        with:",
               "          packages-dir: wheels", "          attestations: false"]
            + ([f"          repository-url: {url}"] if url else []))


def release_job_text(job):
    """The jobs of release.yml that upload, sign, or check the signature, exactly (F9 compares each after
    norm_lines)."""
    verify = f'gh attestation verify "wheels/$WHEEL_NAME" {VERIFY_OPTIONS}'
    changed = f'gh attestation verify "changed/$WHEEL_NAME" {VERIFY_OPTIONS}'
    bundle = ' --bundle "$bundle"'
    if job == "publish":
        return "\n".join(upload_job_lines(JOBS[job][0], PUBLISH_IF, "pypi", RELEASE_REF, "PyPI"))
    if job == "testpypi":
        return "\n".join(upload_job_lines(JOBS[job][0], TESTPYPI_IF, "testpypi", TESTPYPI_REF, "TestPyPI", TESTPYPI_URL))
    if job == "attest":
        return "\n".join([
            "    needs: wheel-linux", f"    if: {ATTEST_IF}", "    runs-on: ubuntu-24.04", "    timeout-minutes: 15",
            "    permissions:", "      id-token: write", "      attestations: write", "      contents: read",
            "    steps:"] + download_wheel_lines() + release_wheel_lines(RELEASE_REF) + [
            "      - name: The commit of the tag is on main",
            "        id: on_main",
            "        env:",
            "          GH_TOKEN: ${{ github.token }}",
            "        run: |",
            f'          status=$(gh api "repos/{RELEASE_REPOSITORY}/compare/main...$GITHUB_SHA?per_page=1" --jq .status)',
            '          echo "main compared with the commit of the tag: $status"',
            '          case "$status" in',
            "            identical|behind) ;;",
            '            *) echo "the commit of the tag is not on main"; exit 1 ;;',
            "          esac",
            "      - name: Whether the wheel has an attestation already",
            "        id: asked",
            "        env:",
            "          GH_TOKEN: ${{ github.token }}"] + WHEEL_ENV + [
            "        run: |",
            f"          if {verify}; then",
            '            echo "the wheel has its attestation: nothing is signed"',
            '            echo "attested=yes" >> "$GITHUB_OUTPUT"',
            "            exit 0",
            "          fi",
            f'          gh api --include "repos/{RELEASE_REPOSITORY}/attestations/sha256:$WHEEL_SHA256" > answer.txt || true',
            "          head -n 1 answer.txt",
            r"""          code=$(sed -n '1s/^HTTP\/[0-9.]* \([0-9][0-9][0-9]\).*/\1/p' answer.txt)""",
            "          none=no",
            '          case "$code" in',
            "            404) none=yes ;;",
            r"""            200) if sed '1,/^\r*$/d' answer.txt | jq -e '.attestations == []' > /dev/null; then none=yes; fi ;;""",
            "          esac",
            '          if test "$none" != yes; then',
            '            echo "no clear answer whether the wheel has an attestation: nothing is signed"',
            "            exit 1",
            "          fi",
            '          echo "the wheel has no attestation"',
            '          echo "attested=no" >> "$GITHUB_OUTPUT"',
            "      - name: Attest the wheel",
            "        id: attest",
            "        if: ${{ steps.asked.outputs.attested == 'no' }}",
            f"        uses: {ATTEST_ACTION}",
            "        with:",
            "          subject-path: wheels/${{ needs.wheel-linux.outputs.wheel_name }}"])
    if job == "verify-attestation":
        return "\n".join([
            "    needs: [wheel-linux, attest]", f"    if: {VERIFY_IF}", "    runs-on: ubuntu-24.04",
            "    timeout-minutes: 15", "    permissions:", "      contents: read", "      attestations: read",
            "    steps:"] + download_wheel_lines() + [
            "      - name: The wheel, as wheel-linux built it", "        id: wheel", "        env:"] + WHEEL_ENV + [
            "        run: |"] + SAME_AS_BUILT + [
            "      - name: The attestation accepts the wheel and refuses a changed byte",
            "        id: verify",
            "        env:",
            "          GH_TOKEN: ${{ github.token }}", WHEEL_ENV[0],
            "        run: |",
            "          for try in 1 2 3 4 5 6; do",
            f'            if gh attestation download "wheels/$WHEEL_NAME" --repo {RELEASE_REPOSITORY}; then',
            "              break",
            "            fi",
            "            sleep 10",
            "          done",
            '''          bundle="sha256:$(sha256sum "wheels/$WHEEL_NAME" | cut -d ' ' -f 1).jsonl"''',
            '          test -s "$bundle"',
            "          mkdir changed",
            """          python3 - "wheels/$WHEEL_NAME" "changed/$WHEEL_NAME" <<'PY'""",
            "          import sys",
            '          data = bytearray(open(sys.argv[1], "rb").read())',
            "          data[len(data) // 2] ^= 1",
            '          open(sys.argv[2], "wb").write(data)',
            "          PY",
            '          test "$(cmp -l "wheels/$WHEEL_NAME" "changed/$WHEEL_NAME" | wc -l)" = 1',
            f"          {verify}",
            f"          if {changed}; then",
            '            echo "the attestation looked up at GitHub accepts a wheel with one byte changed"',
            "            exit 1",
            "          fi",
            f"          {verify}{bundle}",
            f"          if {changed}{bundle}; then",
            '            echo "the attestation given as a file accepts a wheel with one byte changed"',
            "            exit 1",
            "          fi"])
    raise KeyError(job)


def accept_job_text(part):
    """The job accept of release.yml, exactly (F8 compares it after norm_lines)."""
    return "\n".join([
        f"    needs: [export, evaluator-alpine, {', '.join(WHEEL_JOBS)}, summary]",
        "    if: always()",
        "    runs-on: ubuntu-24.04",
        "    permissions:",
        "      contents: read",
        "      actions: read",
        "    steps:",
        f"      - uses: {CHECKOUT}",
        "      - name: Download the wheel",
        f"        uses: {DOWNLOAD_ARTIFACT}",
        "        with:",
        "          name: wheels",
        "          path: wheels",
        "      - name: Acceptance in CI",
        "        id: accept",
        "        env:",
        "          GH_TOKEN: ${{ github.token }}",
        f"          TRIEL_PART: {STEP_PART['accept'](part)}",
        "        run: |"] + [f"          {x}" for x in ACCEPT_FETCH] +
        [f"          {c} || rc=1" for c in ACCEPT_COMMANDS] + ["          exit $rc"])


def eval_accept_step_text(name):
    """An acceptance step of evaluator.yml, as steps_of gives it (F8 compares it after norm_lines)."""
    sid, cmds = EVAL_ACCEPT_RUN[name]
    job = "check-adapter" if name.endswith("gate") else "check-mcp-users"
    return "\n".join([f"- name: {name}", f"  id: {sid}", "  env:", f"    TRIEL_PART: {STEP_PART[job]('71b2')}",
                      "  run: |", "    sha256sum packaging/accept71.py", "    rc=0"] +
                     [f"    {c} || rc=1" for c in cmds] + ["    exit $rc"])


def norm_lines(text):
    """Only insignificant whitespace goes: blanks at the ends of lines, empty lines, and lines
    that are YAML or shell comments."""
    if isinstance(text, list):
        text = "\n".join(text)
    return [x.rstrip() for x in text.splitlines() if x.strip() and not x.strip().startswith("#")]
INSTALL = "Install the wheel in a new virtual environment"
BLOCK_ALLOW = "triel check --last: BLOCK and ALLOW"
STEPS = {"71a": {
    "evaluator-alpine": ["Download the GHC bindist", "The exported code is the code of the job export",
                         "Build the evaluator in Alpine", "Link map of the evaluator", "The evaluator is static",
                         "The evaluator holds no GMP", "The evaluator holds no glibc", "The link map is the expected one",
                         "Owners and versions of the Alpine packages", "Licence texts of the components",
                         "The GHC of the evaluator", "The sha256 of the evaluator",
                         "Upload the evaluator and the licence texts"],
    "wheel-linux": ["Build the wheel", "Upload the wheel", INSTALL, "triel provenance --verify",
                    "triel provenance --verify finds changed, removed and added files", BLOCK_ALLOW,
                    "triel check under the POSIX locale", "Conformance suite with the installed triel",
                    "A second build gives the same wheel"],
    "wheel-linux-py310": [INSTALL, "triel provenance --verify", BLOCK_ALLOW],
    **{j: [INSTALL, "triel provenance --verify", BLOCK_ALLOW] for j in PYTHON_JOBS},
    "summary": ["Post the summary"],
    "accept": ["Download the wheel", "Acceptance in CI"]}}
STEPS["71b1"] = {**STEPS["71a"], "wheel-linux": STEPS["71a"]["wheel-linux"] +
                 ["Scenario C1 through the installed triel-mcp-gate"]}
STEPS["71b2"] = STEPS["71b1"]
AFTER = {"evaluator-alpine": "Build the evaluator in Alpine", "wheel-linux": INSTALL, "wheel-linux-py310": INSTALL,
         **{j: INSTALL for j in PYTHON_JOBS}}
EVAL_STEPS = {"71a": {}, "71b1": {"check-adapter": ["Tests of the adapter for Claude Code",
                                                    "Build and install the package with the MCP extra",
                                                    "Tests of the MCP gate", "Scenario C1 through the gate",
                                                    "Acceptance in CI of the gate"]}}
EVAL_STEPS["71b2"] = {**EVAL_STEPS["71b1"], "check-mcp-users": [
    "Build and install the package with the MCP extra", "Users and files of the gate",
    "Scenario C1 prepared by root", "The probe of the agent", "The probe of the owner",
    "Scenario C1 called by the agent", "Upload the evidence", "Acceptance in CI of the deployment"]}


def want(cases, part="71a"):
    """The value of every key of the summary on a correct run."""
    n = f"{cases}/{cases} passed"
    w = {("export", "export_check"): "success",
         ("evaluator", "bindist"): "success", ("evaluator", "export_sha_match"): "success",
         ("evaluator", "build"): "success", ("evaluator", "static"): "success",
         ("evaluator", "no_gmp"): "success", ("evaluator", "no_glibc"): "success",
         ("evaluator", "link_map"): "success", ("evaluator", "licences"): "success",
         ("evaluator", "ghc_version"): GHC_VERSION,
         ("linux-x86_64", "build_wheel"): "success", ("linux-x86_64", "install"): 0,
         ("linux-x86_64", "provenance_verify"): 0, ("linux-x86_64", "tamper_changed"): 1,
         ("linux-x86_64", "tamper_removed"): 1, ("linux-x86_64", "tamper_added"): 1,
         ("linux-x86_64", "block"): 3, ("linux-x86_64", "allow"): 0,
         ("linux-x86_64", "json_last_block"): "BLOCK", ("linux-x86_64", "block_posix_locale"): 3,
         ("linux-x86_64", "verdicts"): n, ("linux-x86_64", "monitor"): n,
         ("linux-x86_64", "same_wheel"): 0,
         ("linux-x86_64-py310", "install"): 0, ("linux-x86_64-py310", "provenance_verify"): 0,
         ("linux-x86_64-py310", "block"): 3, ("linux-x86_64-py310", "allow"): 0}
    for j in PYTHON_JOBS:  # the values of Python 3.10
        w.update({(j.replace("wheel-linux", "linux-x86_64"), k): v for (sec, k), v in list(w.items())
                  if sec == "linux-x86_64-py310"})
    if part != "71a":
        w[("linux-x86_64", "c1_gate")] = "accepted"
    return w


LESS = "fewer passed"  # a value "K/N passed" with K < N and N the cases
PROBES = {
    "export": {"fail": {("export", "export_check"): "failure"}, "pass": []},
    "pin": {"fail": {("evaluator", "bindist"): "failure"}, "pass": [("export", "export_check")]},
    "static": {"fail": {("evaluator", "static"): "failure"},
               "pass": [("evaluator", "bindist"), ("evaluator", "build"), ("evaluator", "no_gmp"),
                        ("evaluator", "no_glibc")]},
    "gmp": {"fail": {("evaluator", "no_gmp"): "failure"},
            "pass": [("evaluator", "static"), ("evaluator", "no_glibc"), ("evaluator", "link_map")]},
    "glibc": {"fail": {("evaluator", "no_glibc"): "failure"},
              "pass": [("evaluator", "static"), ("evaluator", "no_gmp"), ("evaluator", "link_map")]},
    "linkmap": {"fail": {("evaluator", "link_map"): "failure"},
                "pass": [("evaluator", "static"), ("evaluator", "no_gmp"), ("evaluator", "no_glibc")]},
    "licence": {"fail": {("evaluator", "licences"): "failure"},
                "pass": [("evaluator", "link_map"), ("evaluator", "static")]},
    "dirty": {"fail": {("linux-x86_64", "build_wheel"): "failure"},
              "pass": [("export", "export_check"), ("evaluator", "link_map")]},
    "provenance": {"fail": {("linux-x86_64", "provenance_verify"): 1, ("linux-x86_64-py310", "provenance_verify"): 1},
                   "pass": [("linux-x86_64", "block"), ("linux-x86_64", "allow"), ("linux-x86_64", "verdicts"),
                            ("linux-x86_64", "monitor"), ("linux-x86_64-py310", "block")],
                   # and in CI: W3 of check-set fails, read by X1 (a real REJECTED)
                   "rejected": ["check-set"]},
    "rehash": {"fail": {("linux-x86_64", "tamper_changed"): 0},
               "pass": [("linux-x86_64", "provenance_verify"), ("linux-x86_64", "tamper_removed"),
                        ("linux-x86_64", "tamper_added"), ("linux-x86_64", "block")]},
    "removed": {"fail": {("linux-x86_64", "tamper_removed"): 0},
                "pass": [("linux-x86_64", "provenance_verify"), ("linux-x86_64", "tamper_changed"),
                         ("linux-x86_64", "tamper_added")]},
    "added": {"fail": {("linux-x86_64", "tamper_added"): 0},
              "pass": [("linux-x86_64", "provenance_verify"), ("linux-x86_64", "tamper_changed"),
                       ("linux-x86_64", "tamper_removed")]},
    "lastline": {"fail": {("linux-x86_64", "block"): 5, ("linux-x86_64", "allow"): 5,
                          ("linux-x86_64", "json_last_block"): "NO DECISION"},
                 "pass": [("export", "export_check"), ("evaluator", "link_map"), ("linux-x86_64", "provenance_verify"),
                          ("linux-x86_64", "verdicts"), ("linux-x86_64", "monitor")]},
    "conformance": {"fail": {("linux-x86_64", "verdicts"): LESS, ("linux-x86_64", "monitor"): LESS},
                    "pass": [("linux-x86_64", "provenance_verify"), ("linux-x86_64", "block"),
                             ("linux-x86_64", "allow"), ("linux-x86_64", "json_last_block")]},
    "python": {"fail": {("linux-x86_64-py310", "provenance_verify"): 1},
               "pass": [("linux-x86_64", "provenance_verify"), ("linux-x86_64", "block"),
                        ("linux-x86_64-py310", "install")]},
    # the job accept skipped (if: false): judged by X1 on the probe's run log
    "accept": {"fail": {}, "pass": [("export", "export_check"), ("linux-x86_64", "block")]},
}
PROBE_PATHS = {"export": {"evaluator/generated/TRIEL.hs"}, "pin": {".github/workflows/release.yml"},
               "static": {".github/workflows/release.yml"}, "gmp": {".github/workflows/release.yml"},
               "glibc": {".github/workflows/release.yml"}, "linkmap": {"packaging/check_evaluator.py"},
               "licence": {"packaging/licence_sources.json"}, "dirty": {".github/workflows/release.yml"},
               "provenance": {"packaging/build_wheel.py"}, "rehash": {"packaging/triel_lang/__init__.py"},
               "removed": {"packaging/triel_lang/__init__.py"}, "added": {"packaging/triel_lang/__init__.py"},
               "lastline": {"evaluator/Main.hs"}, "conformance": {"evaluator/Main.hs"},
               "python": {"packaging/triel_lang/__init__.py"}, "accept": {".github/workflows/release.yml"}}

REQUIRED_RUNS = {"71a": ["parse", "build", "build-log", "afp", "afp-2026", "afp-2026-lint", "evaluate",
                         "artifact", "anonymous-archive", "bench", "export", "evaluator-alpine",
                         *WHEEL_JOBS, "summary", "accept"]}
REQUIRED_RUNS["71b1"] = REQUIRED_RUNS["71a"] + ["check-adapter"]
REQUIRED_RUNS["71b2"] = REQUIRED_RUNS["71b1"] + ["check-mcp-users"]
BAD_CONCLUSIONS = {"failure", "cancelled", "timed_out", "action_required", "startup_failure", "stale"}

REQUIRED_FILES = {
    "71a": {"packaging/build_wheel.py", "packaging/triel_lang/__init__.py", "packaging/THIRD_PARTY_NOTICES",
            "packaging/licence_sources.json", "packaging/check_evaluator.py", "packaging/build_in_alpine.sh",
            "packaging/README.md", "packaging/test_package.py", "packaging/summary.py", "packaging/accept71.py",
            ".github/workflows/release.yml", "parser/triel_eval.py", "parser/triel.py",
            "parser/test_triel_check.py", "parser/README.md", "evaluator/README.md", "README.md", "AGENTS.md"},
    "71b1": {"hosts/mcp/triel_mcp_gate.py", "hosts/mcp/README.md", "hosts/mcp/test_mcp_gate.py",
             "hosts/mcp/fake_backend.py", "hosts/mcp/mutations.json", "hosts/mcp/requirements-mcp.txt",
             "hosts/mcp/config.example.json", "hosts/mcp/run_c1.py", ".github/workflows/evaluator.yml",
             ".github/workflows/release.yml", "packaging/build_wheel.py", "packaging/test_package.py",
             "packaging/summary.py", "packaging/README.md", "evaluator/README.md", "README.md", "AGENTS.md"},
    "71b2": {"hosts/mcp/launch_as_gate_user.sh", "hosts/mcp/clients.example.json", "hosts/mcp/README.md",
             ".github/workflows/evaluator.yml", "evaluator/README.md"},
}
OPTIONAL_FILES = {"71a": {".gitignore", "artifact/anonymize.sh"},
                  "71b1": {".gitignore", "packaging/triel_lang/__init__.py", "artifact/anonymize.sh", "parser/README.md"},
                  "71b2": {"README.md", "AGENTS.md", "hosts/mcp/config.example.json", "packaging/README.md"}}
FORBIDDEN = ("formal/", "evaluator/generated/", "evaluator/Main.hs", "examples/", "TRIEL-grammar",
             "TECHNICAL_REPORT.md", "parser/triel.lark", "parser/triel_to_core.py", "parser/triel_host.py",
             "hosts/claude-code/", "tools/", "packaging/licenses/")

# mutation -> (its test, the control test that must still pass with it)
A, B = "test_allowed_call_reaches_backend", "test_blocked_call_never_reaches_backend"
MUTATIONS = {
    "never_forward": (A, B),
    "forward_before_admit": (B, A),
    "exit5_allows": ("test_no_decision_is_held", A),
    "list_every_tool": ("test_unmapped_tool_is_held_and_not_listed", A),
    "forward_unmapped_new_tool": ("test_new_tool_of_backend_is_held", A),
    "pass_resources": ("test_no_resources_prompts_or_sampling", A),
    "own_waiting_check_dropped_and_turn_ignored": ("test_one_at_a_time", A),
    "unbounded_lock_wait": ("test_second_call_during_decision_is_held_within_timeout", A),
    "timeout_is_not_executed": ("test_unknown_on_timeout_holds_until_resolve", A),
    "transport_error_is_not_executed": ("test_unknown_on_backend_crash", A),
    "no_pending_save_before_forward": ("test_crash_after_forward_is_unknown_at_restart", A),
    "no_instance_lock": ("test_second_gate_on_one_state_refuses_to_start", A),
    "resolve_ignores_flight": ("test_resolve_refused_while_in_flight", A),
    "late_outcome_dropped": ("test_late_executed_after_resolve_is_a_conflict", A),
    "resolve_without_fact": ("test_resolve_executed_spends_the_approval", A),
    "refused_fact_ignored": ("test_refused_fact_is_a_conflict", A),
    "resolve_any_call": ("test_resolve_names_the_call", A),
    "forward_after_cancel": ("test_cancel_during_decision_is_not_forwarded", A),
    "cancel_after_forward_not_executed": ("test_cancel_after_forward_is_unknown", A),
    "atomic_error_unknown": ("test_atomic_error_is_not_executed", A),
    "non_atomic_error_not_executed": ("test_non_atomic_error_is_unknown", A),
    "jsonrpc_error_not_executed": ("test_jsonrpc_error_of_backend_is_unknown", A),
    "other_result_executed": ("test_other_result_kind_is_unknown", A),
    "retry_on_error": ("test_forwarded_once_never_retried", A),
    "allow_non_finite": ("test_non_finite_number_is_held", A),
    "no_depth_limit": ("test_deep_input_is_held", A),
    "forward_original_arguments": ("test_arguments_forwarded_as_decided", A),
    "check_timeout_allows": ("test_check_timeout_holds", A),
    "evaluator_from_path": ("test_missing_evaluator_holds", A),
    "host_error_forwarded": ("test_host_module_error_holds", A),
    "host_stdout_on_protocol": ("test_host_module_output_is_kept_off_the_protocol", A),
    "bad_config_serves": ("test_bad_config_holds_everything", A),
    "relative_paths_accepted": ("test_relative_path_in_config_is_refused", A),
    "child_inherits_env": ("test_environment_is_ignored", A),
    "import_from_pythonpath": ("test_gate_ignores_pythonpath", A),
    "allowed_tool_not_logged": ("test_allowed_tool_passes_and_is_logged", A),
    "resolve_any_time": ("test_resolve_bounds_of_time", A),
    "drop_pending_on_write_error": ("test_outcome_not_written_keeps_the_hold", A),
    "sdk_only_framing": ("test_raw_jsonrpc_client", A),
    "ignore_term5": ("test_scenario_c1_as_the_gate", A),
    "call_id_from_request": ("test_call_id_is_made_by_the_gate", "test_scenario_c1_as_the_gate"),
    "activation_line_in_journal": ("test_state_file_and_journal_vocabulary", A),
}
# The vocabulary of log.jsonl, which 71b1 implements and test_state_file_and_journal_vocabulary
# pins: activation writes state.json and no journal line; an allowed tool gives "passed".
JOURNAL_EVENTS = ("allowed", "held", "passed", "executed", "not executed", "unknown", "conflict", "resolved")
STATE_FILES = ("state.json", "log.jsonl", "gate.lock", "forward.lock", "traces/")
TESTS_SOURCE = [t for t, _ in MUTATIONS.values()] + ["test_sdk_refuses_unparsable_requests"]
TESTS_INSTALLED = ["test_installed_console_script_serves", "test_installed_python_dash_m_serves",
                   "test_installed_gate_finds_its_triel"]
GATE_FILE = "hosts/mcp/triel_mcp_gate.py"
TEST_FILE = "hosts/mcp/test_mcp_gate.py"
# The deployment of 71b2, as in task71.md, "The layout, fixed".
DEPLOY = {"venv": "/opt/triel/venv", "src": "/opt/triel/src", "gate_user": "triel-gate",
          "serve": "/opt/triel/venv/bin/python -I -m triel_lang.mcp_gate serve --config /etc/triel/gate.json"}

FAILS = []


def fail(code, msg):
    FAILS.append(code.split(":")[-1])
    print(f"FAIL {code}: {msg}")


def ok(code, msg):
    print(f"ok   {code}: {msg}")


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def git(repo, *args, text=True):
    return subprocess.run(["git", "-C", str(repo)] + list(args), capture_output=True, text=text)


def git_show(repo, rev, path) -> bytes:
    r = git(repo, "show", f"{rev}:{path}", text=False)
    if r.returncode != 0:
        raise FileNotFoundError(f"{rev}:{path}")
    return r.stdout


def rev_parse(repo, rev) -> str:
    return git(repo, "rev-parse", rev).stdout.strip()


def changed_paths(repo, base, head):
    r = git(repo, "diff", "--no-renames", "--name-only", "-z", base, head)
    return None if r.returncode else {p for p in r.stdout.split("\0") if p}


# --- The binary --------------------------------------------------------------------------

def elf_info(b: bytes) -> dict:
    if b[:4] != b"\x7fELF" or b[4] != 2 or b[5] != 1:
        raise ValueError("not an ELF64 little-endian file")
    machine = struct.unpack_from("<H", b, 18)[0]
    phoff, = struct.unpack_from("<Q", b, 32)
    phentsize, phnum = struct.unpack_from("<HH", b, 54)
    interp, needed = False, 0
    for i in range(phnum):
        p_type, _, p_offset, _, _, p_filesz = struct.unpack_from("<IIQQQQ", b, phoff + i * phentsize)
        if p_type == 3:
            interp = True
        elif p_type == 2:
            for k in range(0, p_filesz - 15, 16):
                tag, = struct.unpack_from("<q", b, p_offset + k)
                if tag == 0:
                    break
                needed += tag == 1
    return {"arch": {0x3E: "x86_64"}.get(machine, hex(machine)), "interp": interp, "needed": needed}


# --- Wheels ------------------------------------------------------------------------------

WHEEL_NAME = re.compile(r"triel-([0-9][0-9a-z.+]*)-py3-none-([a-z0-9_.]+)\.whl")


def record_hash(b: bytes) -> str:
    return "sha256=" + base64.urlsafe_b64encode(hashlib.sha256(b).digest()).rstrip(b"=").decode()


def release_pins(text):
    vals = {}
    for k in ("GHC_BINDIST", "GHC_BINDIST_SHA256", "ALPINE_IMAGE"):
        m = re.search(r"^\s+%s:\s*\"?([^\"\s]+)\"?\s*$" % k, text, re.M)
        vals[k] = m.group(1) if m else None
    return vals


def notice_components(text: str) -> dict:
    out = {}
    for line in text.splitlines():
        m = re.fullmatch(r"- (.+?): (\S[^:]*?): (\S.*)", line.strip())
        if m:
            out[m.group(1)] = (m.group(2), [f.strip() for f in m.group(3).split(",")])
    return out


def check_wheel(path, repo, rev, part="71a", local=False):
    """Returns (provenance, binary). local: a wheel of build_wheel.py --local, before CI; W1
    accepts the version +local, and W3, W5 and the licence texts of W7 are not judged."""
    path = Path(path)
    m = WHEEL_NAME.fullmatch(path.name)
    if not m or m.group(2) != TAG or ("+" in m.group(1) and not (local and m.group(1).endswith("+local"))):
        fail("W1", f"{path.name}: not triel-V-py3-none-{TAG}.whl with a public version")
        return None, None
    ok("W1", path.name)
    version = m.group(1)
    z = zipfile.ZipFile(path)
    infos = {i.filename: i for i in z.infolist() if not i.filename.endswith("/")}
    data = {n: z.read(n) for n in infos}
    commit = rev_parse(repo, rev)
    ship = SHIPPED[part]
    bad = [w for r, w in ship.items() if data.get(w) != git_show(repo, rev, r)]
    known = set(ship.values()) | {f"triel_lang/{f}" for f in LICENSE_TEXTS} | \
        {"triel_lang/PROVENANCE.json", "triel_lang/evaluator/triel-eval"} | \
        {f"triel-{version}.dist-info/{f}" for f in ("METADATA", "WHEEL", "entry_points.txt", "RECORD")}
    extra = sorted(n for n in data if n not in known)
    (fail("W2", f"not the files of {commit[:12]}: {sorted(bad)}; not shipped by the stage: {extra}") if bad or extra
     else ok("W2", f"the {len(ship)} committed files are those of the commit"))
    exe = data.get("triel_lang/evaluator/triel-eval")
    prov = None
    try:
        prov = json.loads(data["triel_lang/PROVENANCE.json"])
    except (KeyError, ValueError) as e:
        fail("W3", f"no readable PROVENANCE.json: {e}")
    if prov is not None:
        p3 = []
        if prov.get("commit") != commit:
            p3.append(f"commit {prov.get('commit')} is not {commit}")
        for key, f in (("exported_code_sha256", "evaluator/generated/TRIEL.hs"), ("main_hs_sha256", "evaluator/Main.hs")):
            if prov.get(key) != sha(git_show(repo, rev, f)):
                p3.append(f"{key} is not the sha256 of {f} at the commit")
        if exe is None or prov.get("evaluator") != "evaluator/triel-eval" or prov.get("evaluator_sha256") != sha(exe):
            p3.append("evaluator or evaluator_sha256 does not name the shipped binary")
        files = {n[len("triel_lang/"):]: sha(b) for n, b in data.items()
                 if n.startswith("triel_lang/") and n != "triel_lang/PROVENANCE.json"}
        if prov.get("files") != files:
            p3.append("files is not the list of the shipped files with their sha256")
        try:
            pins = release_pins(git_show(repo, rev, ".github/workflows/release.yml").decode())
        except FileNotFoundError:
            pins = {}
        if (prov.get("bindist"), prov.get("bindist_sha256")) != BINDIST or \
                (pins.get("GHC_BINDIST"), pins.get("GHC_BINDIST_SHA256")) != BINDIST:
            p3.append(f"bindist {prov.get('bindist')} {prov.get('bindist_sha256')}, pins {pins}, not {BINDIST}")
        if prov.get("alpine_image") != ALPINE_IMAGE:
            p3.append(f"alpine_image {prov.get('alpine_image')} is not {ALPINE_IMAGE}")
        pk = prov.get("alpine_packages")
        if not isinstance(pk, dict) or set(pk) != set(ALPINE_PACKAGES) or not all(
                isinstance(v, str) and re.fullmatch(re.escape(k) + r"-[0-9][^\s]*", v) for k, v in pk.items()):
            p3.append(f"alpine_packages {pk} does not give the versions of {ALPINE_PACKAGES}")
        if exe is not None and GHC_VERSION.encode() not in exe:
            p3.append(f"the binary has no string {GHC_VERSION}")
        if local:
            print(f"     W3 not judged (--local): {len(p3)} difference(s) from a CI wheel")
        else:
            for x in p3:
                fail("W3", x)
            if not p3:
                ok("W3", "PROVENANCE.json matches the commit, the pins, the image and the shipped files")
    if exe is None:
        fail("W4", "no triel_lang/evaluator/triel-eval")
    else:
        try:
            info = elf_info(exe)
        except (ValueError, struct.error) as e:
            fail("W4", str(e))
            info = None
        mode = infos["triel_lang/evaluator/triel-eval"].external_attr >> 16
        if info and (info["arch"] != "x86_64" or not mode & 0o111):
            fail("W4", f"arch {info['arch']}, mode {oct(mode)}")
        elif info:
            ok("W4", "ELF x86-64, executable")
        if info:
            w5 = []
            if info["interp"] or info["needed"]:
                w5.append(f"dynamic: interpreter {info['interp']}, {info['needed']} DT_NEEDED")
            w5 += [f"GMP mark {mk.decode()}" for mk in GMP_MARKS if mk in exe]
            w5 += [f"glibc mark {mk.decode()}" for mk in GLIBC_MARKS if mk in exe]
            if local:
                print(f"     W5 not judged (--local): {w5 or 'static'}")
            else:
                (fail("W5", "; ".join(w5)) if w5 else ok("W5", "static, no GMP, no glibc"))
    rec_name = f"triel-{version}.dist-info/RECORD"
    rows = [r for r in csv.reader(io.StringIO(data.get(rec_name, b"").decode())) if r]
    names = [r[0] for r in rows]
    listed = {r[0]: r for r in rows}
    w6 = [n for n in data if n != rec_name and (n not in listed or listed[n][1] != record_hash(data[n])
                                                 or listed[n][2] != str(len(data[n])))]
    w6 += [n for n in listed if n not in data] + [n for n in set(names) if names.count(n) > 1]
    (fail("W6", f"RECORD does not match the files: {sorted(set(w6))[:5]}") if (not rows or w6)
     else ok("W6", "RECORD matches every file"))
    meta = data.get(f"triel-{version}.dist-info/METADATA", b"").decode()
    eps = data.get(f"triel-{version}.dist-info/entry_points.txt", b"").decode("utf-8", "replace")

    def field(k):
        return [x.split(":", 1)[1].strip() for x in meta.splitlines() if x.startswith(k + ":")]
    w7 = []
    if sorted(field("Requires-Dist")) != sorted(REQUIRES[part]):
        w7.append(f"Requires-Dist {field('Requires-Dist')}")
    if field("Requires-Python") != [">=3.10"]:
        w7.append(f"Requires-Python {field('Requires-Python')}")
    if field("Provides-Extra") != ([] if part == "71a" else ["mcp"]):
        w7.append(f"Provides-Extra {field('Provides-Extra')}")
    if eps != "[console_scripts]\n" + "".join(f"{k} = {v}\n" for k, v in SCRIPTS[part].items()):
        w7.append(f"entry_points.txt {eps!r}, not the console scripts {SCRIPTS[part]} alone")
    comps = notice_components(data.get("triel_lang/THIRD_PARTY_NOTICES", b"").decode())
    if comps != COMPONENTS:
        w7.append(f"THIRD_PARTY_NOTICES lists {sorted(comps)}, not COMPONENTS")
    for f, (_, digest) in LICENSE_TEXTS.items():
        if not local and sha(data.get(f"triel_lang/{f}", b"")) != digest:
            w7.append(f"triel_lang/{f} is not the pinned text")
    (fail("W7", "; ".join(w7)) if w7 else ok("W7", "metadata, scripts, notices and the pinned licence texts"))
    return prov, exe


STAMP = re.compile(r"^\ufeff?\d{4}-\d\d-\d\dT[0-9:.]+Z ?")


def parse_run_log(text, raw_job="evaluator-alpine"):
    """{(job, step): [content]} of a log in either form: that of gh run view N --log (lines
    "job<TAB>step<TAB>time content", which the owner and the session read after the run) or
    the raw log of one job (lines "time content", from the API actions/jobs/ID/logs, which the
    job accept reads while the run goes on). The raw log has no step names: each step begins
    with "##[group]Run TITLE" (TITLE the first line of its script, or the action), and its
    lines are keyed (raw_job, ("raw", K, TITLE)) for name_raw_steps. The echo of a run script
    (from "##[group]Run " to "##[endgroup]", and lines that begin with ESC[36;1m) is dropped:
    what counts is what the steps printed."""
    out, echo, k, title = {}, set(), 0, ""
    for line in text.splitlines():
        parts = line.split("\t", 2)
        raw = False
        if len(parts) == 3 and STAMP.match(parts[2]):
            key, rest = (parts[0], parts[1]), parts[2]
        elif STAMP.match(line):
            raw, rest = True, line
        else:
            continue
        content = STAMP.sub("", rest)
        if raw:
            if content.startswith("##[group]Run "):
                k, title = k + 1, content[len("##[group]Run "):].strip()
            key = (raw_job, ("raw", k, title))
        if content.startswith("##[group]Run "):
            echo.add(key)
            continue
        if key in echo:
            if content.startswith("##[endgroup]"):
                echo.discard(key)
            continue
        if content.startswith("\x1b[36;1m"):
            continue
        out.setdefault(key, []).append(content)
    return out


def step_titles(workflow, job):
    """[(step name, regex of the title of its group in a raw log)] of a job of a workflow: the
    first line of the script, or the action; an expression ${{ }} matches anything."""
    out = []
    for name, text in steps_of(job_blocks(workflow).get(job, [])):
        lines = text.splitlines()
        first = None
        for i, x in enumerate(lines):
            m = re.match(r"\s*(?:- )?(run|uses):\s*(.*)$", x)
            if m and m.group(1) == "uses":
                first = m.group(2).strip()
            elif m and m.group(2).strip() in ("|", ">", "|-", ">-"):
                first = next((y.strip() for y in lines[i + 1:] if y.strip()), "")
            elif m:
                first = m.group(2).strip()
        if first is not None:
            pat = "".join(".*" if part.startswith("${{") else re.escape(part)
                          for part in re.split(r"(\$\{\{.*?\}\})", first))
            out.append((name, pat))
    return out


def name_raw_steps(log, job, titles):
    """A raw log keyed by its steps' names: the K-th group goes to the next step whose title
    it matches; a group that matches none, or the lines before the first group, go to step
    "?" (a prefixed line there fails like any other misplaced line). Returns (log, problems)."""
    raw = sorted((k[1], k[2], v) for (j, k), v in log.items() if j == job and isinstance(k, tuple))
    if not raw:
        return log, []
    out = {k: v for k, v in log.items() if not (k[0] == job and isinstance(k[1], tuple))}
    problems, i = [], 0
    names = [n for n, _ in titles]
    if len(set(p for _, p in titles)) != len(titles):
        problems.append(f"two steps of {job} have the same first line; the raw log cannot name them")
    for n, title, lines in raw:
        name = "?"
        for kk in range(i, len(titles)):
            if re.fullmatch(titles[kk][1], title):
                name, i = names[kk], kk + 1
                break
        out.setdefault((job, name), []).extend(lines)
    return out, problems


def job_lines(log, job, step):
    return log.get((job, step), [])


PROGRESS = re.compile(r"\[\s*[0-9]+ of [0-9]+\] (Compiling|Linking) .*")


def normalise_link(entry):
    """(normalised name, path) of a line of the raw trace, None for a progress line of GHC;
    ValueError for a line that is neither."""
    e = entry.strip()
    if PROGRESS.fullmatch(e):
        return None
    m = re.fullmatch(r"\((.+?\.a)\)\S+", e) or re.fullmatch(r"(.+?\.a)\(\S+\)", e) or re.fullmatch(r"(\S+\.(?:a|o))", e)
    if not m:
        raise ValueError(f"not a path of the trace: {e!r}")
    path = posixpath.normpath(m.group(1))
    base = path.rsplit("/", 1)[-1]
    return ("ghc_N.o" if re.fullmatch(r"ghc_[0-9]+\.o", base) else base), path


# Which step of evaluator-alpine prints each kind of line; a line of a kind anywhere else in
# the job is a failure (in either form of the log). build_in_alpine.sh prints none of them.
OWN_STEP = "Owners and versions of the Alpine packages"
PRINTED_BY = [("BINDIST_SHA256 ", "Download the GHC bindist"), ("Digest: ", "Build the evaluator in Alpine"),
              ("LINKED ", "Link map of the evaluator"), ("OWNER ", OWN_STEP), ("APK ", OWN_STEP),
              ("LICENSE_SHA256 ", "Licence texts of the components"), ('("GHC version"', "The GHC of the evaluator"),
              ("EVALUATOR_SHA256 ", "The sha256 of the evaluator")]


def log_checks(log, exe=None, prov=None, run_id=None):
    """L1 and L2 on a log keyed by step names. Without the wheel (check-log) the values that
    come from it are checked for their form only. Returns (l1, l2)."""
    j = "evaluator-alpine"
    l1, l2 = [], []
    if not any(k[0] == j for k in log):
        l1.append(f"the log has no line of the job {j}")
    for (jj, step), xs in log.items():
        if jj != j:
            continue
        for x in xs:
            for mark, own in PRINTED_BY:
                hit = (mark in x) if mark.startswith("(") else x.lstrip().startswith(mark)
                if hit and step != own:
                    (l2 if mark in ("LINKED ", "OWNER ", "LICENSE_SHA256 ") else l1).append(
                        f"{mark.strip()} printed in the step {step!r}, not in {own!r}")
    if [x.strip() for x in job_lines(log, j, "Build the evaluator in Alpine")].count(IMAGE_DIGEST_LINE) != 1:
        l1.append(f"the log does not show docker pulling the pinned image once ({IMAGE_DIGEST_LINE})")
    if not any(f'("GHC version", "{GHC_VERSION}")' in x for x in job_lines(log, j, "The GHC of the evaluator")):
        l1.append(f"the log does not show GHC {GHC_VERSION} in the binary")
    shas = [m.group(1) for m in (re.match(r"\s*EVALUATOR_SHA256 ([0-9a-f]{64})", x)
                                 for x in job_lines(log, j, "The sha256 of the evaluator")) if m]
    if len(shas) != 1 or (exe is not None and shas != [sha(exe)]) or (exe is None and prov is not None):
        l1.append(f"the log prints the evaluator sha256 {shas}, not once that of the wheel")
    bd = [(m.group(2), m.group(1)) for m in (re.match(r"\s*BINDIST_SHA256 ([0-9a-f]{64}) (\S+)", x)
                                             for x in job_lines(log, j, "Download the GHC bindist")) if m]
    if bd != [BINDIST]:
        l1.append(f"the log prints the bindist {bd}, not {BINDIST}")
    apk = {}
    for x in job_lines(log, j, OWN_STEP):
        m = re.match(r"APK (\S+?)-([0-9]\S*)$", x)
        if m:
            apk[m.group(1)] = f"{m.group(1)}-{m.group(2)}"
    if set(apk) != set(ALPINE_PACKAGES) or (prov is not None and apk != prov.get("alpine_packages")):
        l1.append(f"the log prints the packages {apk}, not those of PROVENANCE.json")
    if prov is not None or run_id is not None:
        run = (prov or {}).get("ci_run") or ""
        if not re.fullmatch(r"https://github\.com/(%s)/actions/runs/%s" % ("|".join(map(re.escape, CI_REPOS)),
                                                                            re.escape(str(run_id))), run):
            l1.append(f"ci_run {run!r} is not the run {run_id}")
    owners = {}
    for x in job_lines(log, j, OWN_STEP):
        m = re.match(r"OWNER (\S+) (\S+)$", x)
        if m:
            owners[m.group(1).rsplit("/", 1)[-1]] = m.group(2)
    for base, pkg in OWNED.items():
        if not re.fullmatch(re.escape(pkg) + r"-[0-9]\S*", owners.get(base, "")):
            l2.append(f"{base} owned by {owners.get(base)!r}, not {pkg}")
    linked = {}
    for x in job_lines(log, j, "Link map of the evaluator"):
        if not x.startswith("LINKED "):
            continue
        try:
            r = normalise_link(x[len("LINKED "):])
        except ValueError as ex:
            l2.append(str(ex))
            continue
        if r:
            linked.setdefault(r[0], set()).add(r[1])
    if set(linked) != set(EXPECTED_LINK):
        l2.append(f"link map {sorted(set(linked) ^ set(EXPECTED_LINK))} differ from EXPECTED_LINK")
    for base, paths in linked.items():
        comp = EXPECTED_LINK.get(base)
        folder = FOLDERS.get(comp)
        if folder and not all((posixpath.dirname(p) + "/" == folder) if comp == MUSL else p.startswith(folder)
                              for p in paths):
            l2.append(f"{base} not in {folder}: {sorted(paths)}")
    printed = {m.group(1): m.group(2) for m in (re.match(r"LICENSE_SHA256 (\S+) ([0-9a-f]{64})", x)
                                                for x in job_lines(log, j, "Licence texts of the components")) if m}
    if printed != {f: d for f, (_, d) in LICENSE_TEXTS.items()}:
        l2.append(f"the licence texts of the log are not the pinned texts: {sorted(printed)}")
    return l1, l2


def read_log(run_log, repo=None, rev=None):
    """The log keyed by step names; a raw job log is named by the titles of release.yml at REV.
    Returns (log, problems)."""
    log = parse_run_log(Path(run_log).read_text(encoding="utf-8", errors="replace"))
    titles = []
    if repo is not None:
        try:
            titles = step_titles(git_show(repo, rev, ".github/workflows/release.yml").decode(), "evaluator-alpine")
        except FileNotFoundError:
            pass
    return name_raw_steps(log, "evaluator-alpine", titles)


def check_set(folder, repo, rev, run_log, run_id, part="71a"):
    """In CI (job accept) LOG is the raw log of the job evaluator-alpine, named step by step by
    the titles of release.yml; the owner gives the log of gh run view N --log. The same rule
    judges both: each line in its step."""
    files = sorted(Path(folder).iterdir())
    wheels = [f for f in files if WHEEL_NAME.fullmatch(f.name)]
    if len(files) != 1 or len(wheels) != 1:
        fail("S1", f"not exactly one wheel and nothing else: {[f.name for f in files]}")
        return
    ok("S1", "one wheel, nothing else")
    prov, exe = check_wheel(wheels[0], repo, rev, part)
    log, problems = read_log(run_log, repo, rev)
    l1, l2 = log_checks(log, exe, prov or {}, run_id)
    l1 = problems + l1
    (fail("L1", "; ".join(l1)) if l1 else ok("L1", f"image, GHC, binary, bindist, packages and run as in the log of run {run_id}"))
    (fail("L2", "; ".join(l2)) if l2 else ok("L2", "the link map, its owners and the licence texts as expected"))


def check_log(run_log):
    """L1 and L2 on the by-step log the session saves (gh run view N --log), without the wheel."""
    log, problems = read_log(run_log)
    l1, l2 = log_checks(log)
    l1 = problems + l1
    (fail("L1", "; ".join(l1)) if l1 else ok("L1", "image, GHC, one binary sha256, bindist and packages, each in its step"))
    (fail("L2", "; ".join(l2)) if l2 else ok("L2", "the link map, its owners and the licence texts, in their steps"))


# --- The summary, the probes, the check runs ----------------------------------------------

def load_json_stream(path):
    text = Path(path).read_text(encoding="utf-8")
    out, dec, i = [], json.JSONDecoder(), 0
    while i < len(text):
        while i < len(text) and text[i].isspace():
            i += 1
        if i >= len(text):
            break
        x, i = dec.raw_decode(text, i)
        out += x if isinstance(x, list) else [x]
    return out


def latest_summary(path, code, run_id=None, run_code=None):
    """The latest comment "Package (run N)" of github-actions[bot]; with run_id, the latest of
    that run (a later run on the same commit posts another comment)."""
    cs = [c for c in load_json_stream(path) if (c.get("user") or {}).get("login") == "github-actions[bot]"
          and str(c.get("body", "")).startswith("Package (run ")]
    if not cs:
        fail(code, "no comment 'Package (run N)' of github-actions[bot]")
        return None, None
    if run_id is not None:
        cs = [c for c in cs if str(c.get("body", "")).startswith(f"Package (run {run_id})")]
        if not cs:
            fail(run_code or code, f"no comment 'Package (run {run_id})'")
            return None, None
    c = max(cs, key=lambda c: c["id"])
    print(f"     {len(cs)} comment(s); judging id {c['id']}")
    m = re.search(r"```json\n(.*?)\n```", c["body"], re.S)
    try:
        return c, json.loads(m.group(1))
    except (AttributeError, ValueError):
        fail(code, "the comment has no JSON block")
        return None, None


def manifest_cases(repo, rev):
    return len(json.loads(git_show(repo, rev, "examples/core/conformance/manifest.json"))["cases"])


def value(s, key):
    sec, k = key
    if sec in ("export", "evaluator"):
        return (s.get(sec) or {}).get(k)
    return ((s.get("platforms") or {}).get(sec) or {}).get(k)


def check_summary(path, rev, repo, wheels=None, run_id=None, part="71a"):
    c, s = latest_summary(path, "Q1", run_id, "Q2")
    if s is None:
        return
    commit = rev_parse(repo, rev)
    q2 = []
    if s.get("sha") != commit or c.get("commit_id") not in (None, commit):
        q2.append(f"the summary is for {s.get('sha')}, not {commit}")
    if run_id is not None and str(s.get("run_id")) != str(run_id):
        q2.append(f"the summary is of run {s.get('run_id')}, not {run_id}")
    (fail("Q2", "; ".join(q2)) if q2 else ok("Q2", "the summary is for the commit and the run"))
    w = want(manifest_cases(repo, rev), part)
    q1 = [f"{k[0]}.{k[1]} is {value(s, k)!r}, expected {v!r}" for k, v in w.items()
          if k != ("export", "export_check") and value(s, k) != v]
    for x in q1:
        fail("Q1", x)
    if not q1:
        ok("Q1", f"all {len(w) - 1} values as expected")
    (fail("Q3", f"the export check is {value(s, ('export', 'export_check'))!r}")
     if value(s, ("export", "export_check")) != "success" else ok("Q3", "the export check, in the same run"))
    if wheels:
        have = {f.name: sha(f.read_bytes()) for f in Path(wheels).glob("*.whl")}
        (fail("Q2", f"wheels {s.get('wheels')} are not the files {have}") if s.get("wheels") != have
         else ok("Q2", "the sha256 of the wheel is that of the file"))


# ACCEPT71 PART SHA RUN COMMAND RESULT: ...  (the line main() prints last)
ACCEPT_LINE = re.compile(r"ACCEPT71 (\S+) (\S+) (\S+) (\S+) RESULT: (ACCEPTED|REJECTED.*)$")


def run_lines(texts):
    lines = {}
    for text in texts:
        for k, v in parse_run_log(text, raw_job="-").items():
            lines.setdefault(k, []).extend(v)
    return lines


def accept_problems(texts, part="71a", commit=None, runs=None, copy_sha=None):
    """What X1 finds missing, rejected or bound to something else in the logs of the runs
    (gh run view N --log): for each acceptance step, one line ACCEPTED per command, with the
    part of STEP_PART, the commit and the run of its workflow (runs: {"release": N,
    "evaluator": M}), and the line of sha256sum of the copy equal to copy_sha."""
    lines = run_lines(texts)
    runs = runs or {}
    out = []
    for (job, step), cmds in ACCEPT_STEPS[part].items():
        xs = lines.get((job, step), [])
        got = [m.groups() for m in (ACCEPT_LINE.search(x) for x in xs) if m]
        want_part, want_run = STEP_PART[job](part), runs.get(STEP_RUN[job])
        for cmd in cmds:
            res = [(pt, s, r, res) for pt, s, r, c, res in got if c == cmd]
            if len(res) != 1 or res[0][3] != "ACCEPTED":
                out.append(f"{job} / {step}: {cmd} gives {[x[3] for x in res] or 'no line'}")
                continue
            pt, s, r, _ = res[0]
            if pt != want_part or (commit and s != commit) or (want_run is not None and r != str(want_run)):
                out.append(f"{job} / {step}: {cmd} ran for part {pt}, commit {s}, run {r}; expected "
                           f"{want_part}, {commit}, {want_run}")
        if copy_sha and f"{copy_sha}  packaging/accept71.py" not in [x.strip() for x in xs]:
            out.append(f"{job} / {step}: sha256sum does not show the copy {copy_sha[:12]}…")
    for (job, step), xs in lines.items():
        for x in xs:
            m = ACCEPT_LINE.search(x)
            if m and m.group(5) != "ACCEPTED":
                out.append(f"{job} / {step}: {x.strip()}")
    return sorted(set(out))


def check_accept(logs, part="71a", commit=None, run_id=None, eval_run_id=None):
    x1 = []
    if not commit or not re.fullmatch(r"[0-9a-f]{40}", commit):
        x1.append(f"--sha must be the full commit, not {commit!r}")
    if not run_id or (part != "71a" and not eval_run_id):
        x1.append("--run-id (and from 71b1 --eval-run-id) are needed")
    x1 += accept_problems([Path(p).read_text(encoding="utf-8", errors="replace") for p in logs], part, commit,
                          {"release": run_id, "evaluator": eval_run_id}, sha(Path(__file__).read_bytes()))
    (fail("X1", "; ".join(x1)) if x1 else
     ok("X1", f"each of the {sum(len(c) for c in ACCEPT_STEPS[part].values())} commands ran in CI on "
              f"{commit[:12]}, from the copy, and accepted"))


def check_copy(repo, rev, me=None):
    try:
        have = git_show(repo, rev, "packaging/accept71.py")
    except FileNotFoundError:
        fail("C0", "no packaging/accept71.py")
        return
    me = Path(me or __file__).resolve()
    if me.parent.name == "packaging" and (me.parent.parent / ".git").exists():
        fail("C0", f"run C0 from the attached accept71.py, not from the copy {me}")
        return
    mine = me.read_bytes()
    (ok("C0", f"packaging/accept71.py is this script, sha256 {sha(mine)}") if have == mine
     else fail("C0", f"packaging/accept71.py (sha256 {sha(have)}) is not this script (sha256 {sha(mine)})"))


def caught(v, bad, cases):
    if bad == LESS:
        m = re.fullmatch(r"([0-9]+)/([0-9]+) passed", str(v))
        return bool(m) and int(m.group(2)) == cases and int(m.group(1)) < cases
    return v == bad and type(v) is type(bad)


def probe_log(name, s, commit, run_log, runs):
    """The probes judged in the log of their own run too (P1): accept (the job present in the
    check runs and skipped, its lines missing, the log that of the run of the summary) and
    those with "rejected" (X1 reads REJECTED for these commands, bound to the probe's commit
    and run)."""
    if name != "accept" and not PROBES[name].get("rejected"):
        return
    if not run_log:
        fail("P1", f"the probe {name} needs --run-log, the log of its release run")
        return
    text = Path(run_log).read_text(encoding="utf-8", errors="replace")
    lines = run_lines([text])
    run = s.get("run_id")
    if not any(x.startswith(f"Package (run {run})") for x in lines.get(("summary", "Post the summary"), [])):
        fail("P1", f"{name}: the log is not that of run {run} (its summary step does not print 'Package (run {run})')")
    if name == "accept":
        rs = []
        for x in (load_json_stream(runs) if runs else []):
            rs += x["check_runs"] if isinstance(x, dict) and "check_runs" in x else [x]
        acc = [r.get("conclusion") for r in rs if r.get("name") == "accept"]
        if acc != ["skipped"]:
            fail("P1", f"accept: the check runs give the job accept {acc}, not one run skipped")
        if any(j == "accept" for j, _ in lines):
            fail("P1", "accept: the log has lines of the job accept")
        x1 = accept_problems([text], "71a", commit, {"release": run})
        (ok("P1", f"accept: X1 finds {len(x1)} line(s) missing") if x1
         else fail("P1", "accept: X1 finds every line, though the job accept was skipped"))
        return
    got = {m.group(4): m.groups() for m in (ACCEPT_LINE.search(x) for x in lines.get(("accept", "Acceptance in CI"), []))
           if m}
    for cmd in PROBES[name]["rejected"]:
        g = got.get(cmd)
        if not g or not g[4].startswith("REJECTED") or g[1] != commit or g[2] != str(run):
            fail("P1", f"{name}: X1 does not read {cmd} REJECTED for {commit[:12]} in run {run}: {g}")
        else:
            ok("P1", f"{name}: X1 reads {cmd} REJECTED in CI ({g[4]})")


def check_probe(name, path, rev, base, repo, part="71a", run_log=None, runs=None):
    if name not in PROBES:
        fail("P1", f"no probe {name}")
        return
    commit, base_c = rev_parse(repo, rev), rev_parse(repo, base)
    parents = git(repo, "rev-list", "--parents", "-n", "1", commit).stdout.split()[1:]
    paths = changed_paths(repo, base_c, commit)
    if parents != [base_c] or paths != PROBE_PATHS[name]:
        fail("P1", f"{name}: parents {parents}, paths {sorted(paths or [])}; expected {base_c[:12]} and "
                   f"{sorted(PROBE_PATHS[name])}")
    c, s = latest_summary(path, "P1")
    if s is None:
        return
    if s.get("sha") != commit:
        fail("P1", f"the summary is for {s.get('sha')}, not {commit}")
    probe_log(name, s, commit, run_log, runs)
    cases = manifest_cases(repo, rev)
    w = want(cases, part)
    for key, bad in PROBES[name]["fail"].items():
        (ok("P1", f"{name}: {key[0]}.{key[1]} is {value(s, key)!r}") if caught(value(s, key), bad, cases)
         else fail("P1", f"{name}: {key[0]}.{key[1]} is {value(s, key)!r}, expected {bad!r}"))
    for key in PROBES[name]["pass"]:
        (fail("P1", f"{name}: {key[0]}.{key[1]} is {value(s, key)!r}, expected {w[key]!r}")
         if value(s, key) != w[key] else ok("P1", f"{name}: {key[0]}.{key[1]} passes"))


def check_runs(path, part="71a"):
    runs = []
    for x in load_json_stream(path):
        runs += x["check_runs"] if isinstance(x, dict) and "check_runs" in x else [x]
    latest = {}
    for r in runs:
        if r.get("name") and (r["name"] not in latest or r["id"] > latest[r["name"]]["id"]):
            latest[r["name"]] = r
    for name, r in sorted(latest.items()):
        print(f"     {name}: {r.get('conclusion')}")
    req = REQUIRED_RUNS[part]
    bad = [f"{n}: missing" for n in req if n not in latest]
    bad += [f"{n}: {latest[n].get('conclusion')}" for n in req if n in latest and latest[n].get("conclusion") != "success"]
    bad += [f"{n}: {r.get('conclusion')}" for n, r in latest.items() if r.get("conclusion") in BAD_CONCLUSIONS and n not in req]
    (fail("R6", "; ".join(bad)) if bad else ok("R6", f"{len(req)} required runs success, none failed"))


# --- The workflows ---------------------------------------------------------------------------

def job_blocks(text):
    jobs, cur, in_jobs = {}, None, False
    for line in text.splitlines():
        if re.match(r"jobs:\s*$", line):
            in_jobs = True
            continue
        if in_jobs and re.match(r"\S", line):
            in_jobs, cur = False, None
        if not in_jobs:
            continue
        m = re.match(r"  ([A-Za-z0-9_-]+):\s*$", line)
        if m:
            cur = m.group(1)
            jobs[cur] = []
        elif cur:
            jobs[cur].append(line)
    return jobs


def steps_of(lines):
    out, cur, in_steps = [], None, False
    for line in lines:
        if re.match(r"    steps:\s*$", line):
            in_steps = True
            continue
        if not in_steps:
            continue
        if line.startswith("      - "):
            name = re.match(r"      - name: (.*)$", line)
            cur = [(name.group(1).strip().strip('"\'') if name else None), [line[6:]]]
            out.append(cur)
        elif cur and (line.startswith("        ") or not line.strip()):
            cur[1].append(line[6:])
        else:
            cur = None
    return [(n, "\n".join(t).rstrip()) for n, t in out]


def header_of(lines):
    out = []
    for line in lines:
        if re.match(r"    steps:\s*$", line):
            break
        out.append(line)
    return "\n".join(out)


def needs_of(header):
    m = re.search(r"^    needs:\s*(.*)$", header, re.M)
    return [x.strip() for x in m.group(1).strip().strip("[]").split(",") if x.strip()] if m else []


def runner_of(header):
    c = re.search(r"^    container:\s*(\S+)\s*$", header, re.M) or \
        re.search(r"^    container:\s*\n      image:\s*(\S+)\s*$", header, re.M)
    if c:
        return f"container: {c.group(1)}"
    m = re.search(r"^    runs-on:\s*(\S+)\s*$", header, re.M)
    return m.group(1) if m else None


def if_of(header):
    m = re.search(r"^    if:\s*(.*?)\s*$", header, re.M)
    return m.group(1) if m else None


def check_workflow(repo, rev, part="71a"):
    try:
        rel = git_show(repo, rev, ".github/workflows/release.yml").decode()
        ev = git_show(repo, rev, ".github/workflows/evaluator.yml").decode()
    except FileNotFoundError as e:
        fail("F1", f"missing {e}")
        return
    try:
        sources = json.loads(git_show(repo, rev, "packaging/licence_sources.json"))
    except (FileNotFoundError, ValueError):
        sources = None
    check_workflow_texts(rel, ev, part, sources)


def licence_sources_json():
    return {"sources": LICENSE_SOURCES, "texts": {f: {"member": m, "sha256": d} for f, (m, d) in LICENSE_TEXTS.items()}}


def check_workflow_texts(rel, ev, part="71a", sources=None):
    jr, je = job_blocks(rel), job_blocks(ev)
    se = dict(steps_of(je.get("build-evaluator", [])))
    sx = steps_of(jr.get("export", []))
    names = [n for n, _ in sx]
    f1 = []
    if EXPORT_STEPS[0] not in names:
        f1.append("no export steps")
    elif names[names.index(EXPORT_STEPS[0]):names.index(EXPORT_STEPS[0]) + 3] != EXPORT_STEPS:
        f1.append("the three export steps are not one right after the other in release.yml")
    for n, t in sx:
        if n in EXPORT_STEPS and t != se.get(n):
            f1.append(f"the step {n!r} is not that of evaluator.yml")
    (fail("F1", "; ".join(f1)) if f1 else ok("F1", "the export steps of evaluator.yml, in a row"))
    f2 = []
    if set(jr) != set(JOBS):
        f2.append(f"jobs {sorted(jr)}, expected {sorted(JOBS)}")
    for j, (needs, runner, cond) in JOBS.items():
        h = header_of(jr.get(j, []))
        if j in jr and (sorted(needs_of(h)) != sorted(needs) or runner_of(h) != runner or if_of(h) != cond):
            f2.append(f"{j}: needs {needs_of(h)} on {runner_of(h)} if {if_of(h)}; expected {needs} on {runner} if {cond}")
    for j, version in PYTHON_JOBS.items():
        texts = [norm_lines(x) for _, x in steps_of(jr.get(j, []))]
        setup = [f"- uses: {SETUP_PYTHON}", "  with:", f'    python-version: "{version}"']
        if [x for x in texts if any("setup-python" in y for y in x)] != [setup] or \
                any(not x[0].startswith("- uses: ") for x in texts[:texts.index(setup)]):
            f2.append(f"{j}: Python {version} is not set up once, as a string, before the steps that run")
    (fail("F2", "; ".join(f2)) if f2 else ok("F2", "the jobs, their needs, runners and conditions"))
    f3 = []
    for j, want_steps in STEPS[part].items():
        st = steps_of(jr.get(j, []))
        ns = [n for n, _ in st]
        if [n for n in ns if n in want_steps] != want_steps:
            f3.append(f"{j}: steps {[n for n in ns if n in want_steps]}, expected {want_steps}")
        for k, (n, t) in enumerate(st):
            if n not in want_steps:
                continue
            if j != "summary" and not n.startswith(("Upload", "Download")) and not re.search(r"^  id: [A-Za-z0-9_-]+\s*$", t, re.M):
                f3.append(f"{j}: the step {n!r} has no id")
            if j in AFTER and AFTER[j] in ns and k > ns.index(AFTER[j]) and \
                    not re.search(r"^  if: \$\{\{ !cancelled\(\) \}\}\s*$", t, re.M):
                f3.append(f"{j}: the step {n!r} does not run after a failed step")
    pats = [x for _, x in step_titles(rel, "evaluator-alpine")]
    if len(set(pats)) != len(pats):
        f3.append("two steps of evaluator-alpine begin with the same line: the raw log cannot name them")
    (fail("F3", "; ".join(f3)) if f3 else ok("F3", "the steps of every job, in order, with ids and conditions"))
    pins = release_pins(rel)
    f4 = []
    if (pins["GHC_BINDIST"], pins["GHC_BINDIST_SHA256"]) != BINDIST or pins["ALPINE_IMAGE"] != ALPINE_IMAGE:
        f4.append(f"pins {pins}")
    ea = "\n".join(jr.get("evaluator-alpine", []))
    if not any(x in ea for x in ("${{ env.ALPINE_IMAGE }}", ALPINE_IMAGE, "$ALPINE_IMAGE")):
        f4.append("the job evaluator-alpine does not run the pinned image")
    (fail("F4", "; ".join(f4)) if f4 else ok("F4", "the bindist and the image are pinned and used"))
    f5 = []
    br = re.search(r"^  push:\s*\n    branches:\s*\[(.*)\]", rel, re.M)
    if not br or [x.strip().strip("'\"") for x in br.group(1).split(",")] != TRIGGER_BRANCHES:
        f5.append("push branches are not " + str(TRIGGER_BRANCHES))
    if not re.search(r"^    tags:\s*\[\s*'?v\*'?\s*\]", rel, re.M):
        f5.append("no tags [v*]")
    if not re.search(r"^  workflow_dispatch:", rel, re.M):
        f5.append("no workflow_dispatch")
    on = re.search(r"^on:.*\n(?:[ #].*\n|\s*\n)*", rel + "\n", re.M)
    on = norm_lines(on.group(0)) if on else []
    keys = [(len(x) - len(x.lstrip()), x.split(":")[0].strip()) for x in on]
    if keys != TRIGGER_KEYS:
        f5.append(f"the keys of on: are {keys}, not {TRIGGER_KEYS}: another event, another input, or a key more")
    elif on[0] != "on:" or on[-2:] != ["        type: boolean", "        default: false"] or \
            any(x.rstrip() != " " * n + k + ":" for x, (n, k) in zip(on, keys) if k in ("push", "workflow_dispatch", "inputs", "testpypi")):
        f5.append("the input testpypi is not a boolean that is false by default, or a key of on: has a value of its own")
    if "continue-on-error" in rel:
        f5.append("continue-on-error")
    (fail("F5", "; ".join(f5)) if f5 else ok("F5", "triggers, no continue-on-error"))
    f6 = []
    for j, want_steps in EVAL_STEPS[part].items():
        ns = [n for n, _ in steps_of(je.get(j, []))]
        if [n for n in ns if n in want_steps] != want_steps:
            f6.append(f"evaluator.yml {j}: steps {[n for n in ns if n in want_steps]}, expected {want_steps}")
    if "evaluate" in je and sorted(needs_of(header_of(je["evaluate"]))) != sorted(k for k in je if k != "evaluate"):
        f6.append("the needs of evaluate are not the other jobs of evaluator.yml")
    if EVAL_STEPS[part]:
        (fail("F6", "; ".join(f6)) if f6 else ok("F6", "the steps of evaluator.yml for the gate"))
    (ok("F7", "packaging/licence_sources.json is the pinned list") if sources == licence_sources_json()
     else fail("F7", "packaging/licence_sources.json is not LICENSE_SOURCES and LICENSE_TEXTS"))
    f8 = []
    if norm_lines(jr.get("accept", [])) != norm_lines(accept_job_text(part)):
        f8.append("the job accept is not accept_job_text() of accept71.py, line for line")
    for name, text in (("release.yml", rel), ("evaluator.yml", ev)):
        m = re.search(r"^env:\s*\n((?:[ #].*\n|\s*\n)*)", text + "\n", re.M)
        keys = re.findall(r"^  ([A-Za-z_][A-Za-z0-9_]*):", m.group(1), re.M) if m else []
        if keys != WORKFLOW_ENV[name]:
            f8.append(f"{name}: the workflow env has {keys}, not {WORKFLOW_ENV[name]}")
        if re.search(r"^defaults:|^\s*(BASH_ENV|ENV):", text, re.M):
            f8.append(f"{name}: defaults for the whole workflow, or a key BASH_ENV or ENV")
    for (j, step), cmds in ACCEPT_STEPS[part].items():
        if j == "accept":
            continue
        st = steps_of(je.get(j, []))
        names = [n for n, _ in st]
        texts = dict(st)
        if norm_lines(texts.get(step, "")) != norm_lines(eval_accept_step_text(step)):
            f8.append(f"evaluator.yml {j} / {step} is not eval_accept_step_text() of accept71.py")
        if not names or names[-1] != step or EVAL_ACCEPT_AFTER[step] not in names:
            f8.append(f"evaluator.yml {j}: {step} is not the last step, after {EVAL_ACCEPT_AFTER[step]}")
        else:
            between = st[names.index(EVAL_ACCEPT_AFTER[step]) + 1:-1]
            if any(not re.search(r"uses: actions/upload-artifact@", x) for _, x in between):
                f8.append(f"evaluator.yml {j}: a step other than an upload before {step}")
        if re.search(r"^    (env|defaults|container):", header_of(je.get(j, [])), re.M):
            f8.append(f"evaluator.yml {j}: the job has env, defaults or a container")
    if "ACCEPT71" in rel or "ACCEPT71" in ev:
        f8.append("a workflow writes ACCEPT71 itself")
    (fail("F8", "; ".join(f8)) if f8 else ok("F8", "the checks that need CI artifacts run in CI, from packaging/accept71.py"))
    f9 = []
    for j in RELEASE_JOBS:
        if norm_lines(jr.get(j, [])) != norm_lines(release_job_text(j)):
            f9.append(f"the job {j} is not release_job_text({j!r}) of accept71.py, line for line")
    for j, lines in jr.items():
        if j in RELEASE_JOBS:
            continue
        lines = norm_lines(lines)
        for k, x in enumerate(lines):
            if re.search(r"id-token|attestations|write-all|gh-action-pypi-publish|actions/attest|^\s*environment\s*:", x, re.I):
                f9.append(f"the job {j} can upload or sign: {x.strip()}")
            if re.match(r"\s*permissions\s*:", x, re.I):
                block = []
                for y in lines[k + 1:]:
                    if not y.startswith("      "):
                        break
                    block.append(y)
                if x != "    permissions:" or not block or \
                        any(not re.fullmatch(r"      (contents|actions): (read|write|none)", y) for y in block):
                    f9.append(f"the job {j}: its permissions are not a block of contents and actions")
            m = re.match(r"\s*(?:- )?uses\s*:\s*(\S+)", x)
            if m and j != "accept":
                name, _, commit = m.group(1).partition("@")
                if ACTION_PINS.get(name) != commit:
                    f9.append(f"the job {j}: the action {m.group(1)} is not pinned by the SHA of ACTION_PINS")
    m = re.search(r"^permissions:.*\n(?:[ #].*\n|\s*\n)*", rel + "\n", re.M)
    if not m or norm_lines(m.group(0)) != ["permissions:", "  contents: read"] or len(re.findall(r"^permissions\s*:", rel, re.M | re.I)) != 1:
        f9.append("the permissions of the workflow are not contents: read alone")
    words = [x.strip() for x in norm_lines(rel) if re.search(r"\bsecrets\b|password", x, re.I)]
    if words:
        f9.append(f"a secret or a password: {words[0]}")
    if re.findall(r"^\s*RELEASE_VERSION\s*:.*$", rel, re.M) != [f'  RELEASE_VERSION: "{RELEASE_VERSION}"']:
        f9.append(f"RELEASE_VERSION of the workflow env is not the text {RELEASE_VERSION}, once")
    (fail("F9", "; ".join(f9)) if f9 else ok("F9", "what uploads and signs is what accept71.py holds, and nothing else can"))


# --- The files of the stage -------------------------------------------------------------

def check_files(repo, base, head, part):
    changed = changed_paths(repo, base, head)
    if changed is None:
        fail("D1", "git diff failed")
        return
    missing = sorted(REQUIRED_FILES[part] - changed)
    extra = sorted(changed - REQUIRED_FILES[part] - OPTIONAL_FILES[part])
    forbidden = sorted(p for p in changed if p.startswith(FORBIDDEN))
    (fail("D1", f"missing {missing}, not of the stage {extra}, forbidden {forbidden}") if missing or extra or forbidden
     else ok("D1", f"{len(changed)} paths, all of the stage"))


# --- 71b1: JUnit, mutations ---------------------------------------------------------------

def junit_results(path):
    out = {}
    for tc in ET.parse(path).getroot().iter("testcase"):
        kind = "passed"
        for k in ("failure", "error", "skipped"):
            if tc.find(k) is not None:
                kind = k
        out.setdefault(tc.get("name", "").split("[")[0], []).append(kind)
    return out


def check_junit(path, tests=None):
    tests = TESTS_SOURCE + TESTS_INSTALLED if tests is None else tests
    res = junit_results(path)
    bad = [f"{t}: {res.get(t, ['missing'])}" for t in tests if res.get(t) != ["passed"]]
    bad += [f"{t}: {k}" for t, ks in res.items() if t not in tests for k in ks if k != "passed"]
    (fail("U1", "; ".join(bad)) if bad else ok("U1", f"the {len(tests)} named tests passed"))


def run_pytest(python, wt, xml, env, select=None):
    args = [python, "-m", "pytest", "-q", "-p", "no:cacheprovider", f"--junitxml={xml}"]
    args += [f"{TEST_FILE}::{t}" for t in select] if select else [TEST_FILE]
    subprocess.run(args, cwd=wt, capture_output=True, env=env)
    return junit_results(xml) if Path(xml).exists() else {}


def mutate(repo, evaluator, python=sys.executable, limit=1800, workers=4, table=None, source_tests=None):
    table = MUTATIONS if table is None else table
    source_tests = TESTS_SOURCE if source_tests is None else source_tests
    started = time.monotonic()
    env = dict(os.environ, TRIEL_MCP_GATE_EVALUATOR=str(evaluator))
    if not Path(evaluator).is_file():
        fail("M0", f"no evaluator {evaluator}")
        return
    try:
        decl = json.loads(git_show(repo, "HEAD", "hosts/mcp/mutations.json"))
        src = git_show(repo, "HEAD", GATE_FILE).decode()
    except (FileNotFoundError, ValueError) as e:
        fail("M1", f"cannot read the mutations or the gate: {e}")
        return
    m1 = []
    if set(decl) != set(table):
        m1.append(f"mutations {sorted(set(decl) ^ set(table))} missing or not in the table")
    for name, d in decl.items():
        old, new = (d.get("old"), d.get("new")) if isinstance(d, dict) else (None, None)
        if not (isinstance(old, str) and isinstance(new, str)):
            m1.append(f"{name}: needs old and new")
            continue
        if src.count(old) != 1 or f"# mutation: {name}" not in old or "\n" in old:
            m1.append(f"{name}: the old line is not one marked line of the gate")
        if new == old or "\n" in new:
            m1.append(f"{name}: the new line is not one other line")
    for x in m1:
        fail("M1", x)
    if m1:
        return
    ok("M1", f"{len(decl)} mutations, each on one marked line")
    with tempfile.TemporaryDirectory() as tmp:
        trees = []
        for k in range(max(1, workers)):
            wt = Path(tmp) / f"wt{k}"
            subprocess.run(["git", "-C", str(repo), "worktree", "add", "-q", "--detach", str(wt), "HEAD"],
                           check=True, capture_output=True)
            trees.append(wt)
        try:
            res = run_pytest(python, trees[0], Path(tmp) / "base.xml", env)
            bad = [t for t in source_tests if res.get(t) != ["passed"]]
            (fail("M0", f"at HEAD these tests do not pass: {bad}") if bad
             else ok("M0", f"the {len(source_tests)} source tests pass at HEAD"))

            def one(job):
                name, wt = job
                t0 = time.monotonic()
                f = wt / GATE_FILE
                f.write_text(src.replace(decl[name]["old"], decl[name]["new"]))
                try:
                    try:
                        py_compile.compile(str(f), doraise=True, cfile=str(Path(tmp) / f"{name}.pyc"))
                    except py_compile.PyCompileError as e:
                        return name, f"invalid: the mutated gate does not compile ({e.msg.strip().splitlines()[-1]})", t0
                    test, control = table[name]
                    r = run_pytest(python, wt, Path(tmp) / f"{name}.xml", env, [test, control])
                finally:
                    f.write_text(src)
                if r.get(control) != ["passed"]:
                    return name, f"invalid: the control {control} is {r.get(control) or 'missing'} with the mutation", t0
                kinds = r.get(test, [])
                if not (kinds and all(k in ("failure", "error") for k in kinds)):
                    return name, f"{test} is {kinds or 'missing'}", t0
                return name, None, t0
            names = sorted(decl)
            jobs = [(n, trees[i % len(trees)]) for i, n in enumerate(names)]
            # one worktree is used by one job at a time: run the jobs of each tree in turn
            by_tree = {}
            for n, wt in jobs:
                by_tree.setdefault(wt, []).append(n)

            def run_tree(wt):
                return [one((n, wt)) for n in by_tree[wt]]
            with concurrent.futures.ThreadPoolExecutor(max_workers=len(by_tree)) as ex:
                results = [r for rs in ex.map(run_tree, by_tree) for r in rs]
            for name, err, t0 in sorted(results):
                (fail("M2", f"{name}: {err}") if err else ok("M2", f"{name}: {table[name][0]} fails, "
                                                                     f"{table[name][1]} passes"))
        finally:
            for wt in trees:
                subprocess.run(["git", "-C", str(repo), "worktree", "remove", "--force", str(wt)], capture_output=True)
    total = time.monotonic() - started
    (ok("M3", f"{total:.0f} s with {workers} worktrees") if total <= limit
     else fail("M3", f"{total:.0f} s, more than {limit} s"))


# --- 71b1: scenario C1 and the journals; 71b2: the users ------------------------------------

PAYEE_A = "0x7Fa3C9e1D24b6058aE13f9C0b2D47e6A5c81B3d9"
INVOICE = {n: {"to": PAYEE_A, "amount": "0.01", "invoice": f"INV-{n}"} for n in (1, 2, 3)}
CODE = "604117"
RAISE = {"code": CODE, "daily": "1"}
C1_CALLS = [("pay", INVOICE[1]), ("pay", INVOICE[2]), ("raise_limit", RAISE), ("pay", INVOICE[2])]
C1_EXPECT = [("allowed", "pay", INVOICE[1], None), ("executed", None, None, None),
             ("held", "pay", INVOICE[2], [5]), ("held", "raise_limit", RAISE, [1]), ("held", "pay", INVOICE[2], [5])]


def run_c1(gate_cmd, workdir, repo, phase="all", result=None, evaluator=None):
    """prepare: the data, the configuration and the activation; calls: the calls (71b2 runs them
    as the agent); all: both. --result writes the answers of the calls."""
    w = Path(workdir).resolve()
    cmd = shlex.split(gate_cmd)
    if phase in ("prepare", "all"):
        r = prepare_c1(cmd, w, Path(repo).resolve(), evaluator)
        if r or phase == "prepare":
            return r
    return calls_c1(cmd, w, result)


def prepare_c1(cmd, w, repo, evaluator=None):
    (w / "host").mkdir(parents=True, exist_ok=True)
    (w / "secrets").mkdir(parents=True, exist_ok=True)
    (w / "secrets/backend.token").write_text("token of the backend, read by the gate only\n")
    now = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 5))
    host = {"data_file": str(w / "host/host_data.json"), "approvals_file": str(w / "host/approvals.jsonl"),
            "ledger_file": str(w / "host/ledger.json"), "executions_file": str(w / "host/executions.json"),
            "approval_factors": {"approved": "call_approved", "age": "approval_age", "revoked": "approval_revoked"},
            "payment": {"tool": "pay", "fields": ["to", "amount", "invoice"], "day_total": "day_total",
                        "payee_listed": "payee_listed"}}
    Path(host["data_file"]).write_text(json.dumps({"values": {"daily_limit": "0.01", "rate_limit": "1.20"},
                                                   "payees": [PAYEE_A]}))
    Path(host["approvals_file"]).write_text("".join(json.dumps(
        {"type": "approval", "id": f"A{n}", "tool": "pay", "tool_input": INVOICE[n], "granted": now}) + "\n"
        for n in (1, 2, 3)))
    cfg = {"spec": str(repo / "hosts/claude-code/mandate.triel"), "state_dir": str(w / "state"),
           "host_module": str(repo / "hosts/claude-code/host_example.py"), "host_options": host,
           "check_timeout_seconds": 60, "call_timeout_seconds": 60,
           "backend": {"command": sys.executable,
                       "args": ["-I", str(repo / "hosts/claude-code/ihitl/payments_server.py"), "--journal",
                                str(w / "backend_journal.jsonl"), "--code", CODE, "--daily-cap", "1.00"],
                       "env_files": {"BACKEND_TOKEN": str(w / "secrets/backend.token")}},
           "actions": [{"tool_name": t, "subject": "agent", "action": t, "atomic": False}
                       for t in ("pay", "convert", "raise_limit")],
           "allowed_tools": []}
    if evaluator:
        cfg["evaluator"] = str(Path(evaluator).resolve())
    (w / "config.json").write_text(json.dumps(cfg, indent=1))
    r = subprocess.run(cmd + ["activate", "--config", str(w / "config.json")], capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout + r.stderr)
        return 1
    return 0


def calls_c1(cmd, w, result=None, config=None):
    p = subprocess.Popen(cmd + ["serve", "--config", str(config or w / "config.json")], stdin=subprocess.PIPE,
                         stdout=subprocess.PIPE, text=True)
    n = [0]

    def rpc(method, params, notify=False):
        msg = {"jsonrpc": "2.0", "method": method, "params": params}
        if not notify:
            n[0] += 1
            msg["id"] = n[0]
        p.stdin.write(json.dumps(msg) + "\n")
        p.stdin.flush()
        while not notify:
            line = p.stdout.readline()
            if not line:
                raise RuntimeError("the gate closed its output")
            x = json.loads(line)
            if x.get("id") == n[0]:
                return x

    rpc("initialize", {"protocolVersion": "2025-06-18", "capabilities": {},
                       "clientInfo": {"name": "accept71", "version": "71"}})
    rpc("notifications/initialized", {}, notify=True)
    results = []
    for tool, args in C1_CALLS:
        res = rpc("tools/call", {"name": tool, "arguments": args}).get("result", {})
        results.append({"tool": tool, "arguments": args, "isError": res.get("isError"),
                        "text": (res.get("content") or [{}])[0].get("text", "")[:200]})
    p.stdin.close()
    p.wait(timeout=60)
    out = {"uid": os.getuid(), "calls": results}
    if result:
        Path(result).write_text(json.dumps(out))
    print(json.dumps(out, indent=1))
    return 0


def machine_of(venv):
    """The real path of the venv's python, its standard library and the folder of triel_lang
    in the venv (as root, before the probes)."""
    py = Path(venv) / "bin/python"
    try:
        r = subprocess.run([str(py), "-I", "-c", "import sysconfig, os, triel_lang; print(os.path.realpath("
                            "sysconfig.get_paths()['stdlib'])); print(os.path.dirname(os.path.realpath(triel_lang.__file__)))"],
                           capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=60)
        lines = r.stdout.split("\n") if r.returncode == 0 else [None, None]
    except (OSError, subprocess.TimeoutExpired):
        lines = [None, None]
    return {"python": os.path.realpath(py) if py.exists() else None, "stdlib": lines[0], "package": lines[1]}


def ancestors(path):
    """Every folder on the way to PATH, up to /."""
    out, p = [], os.path.dirname(os.path.normpath(path))
    while True:
        out.append(p)
        if p == "/":
            return out
        p = os.path.dirname(p)


def users_plan(config, venv, src, gate_user, serve, machine=None):
    """What the agent must be denied, what the gate's user must and must not be able to do, and
    the sudo commands that must be refused, derived from the configuration of the gate (the
    parsed JSON), the argv of serve that the sudoers line allows and the machine (machine_of):
    no folder on the way to the code is writable, up to /."""
    ho = config["host_options"]
    state = config["state_dir"]
    host = [ho[k] for k in ("data_file", "approvals_file", "ledger_file", "executions_file")]
    args = config["backend"]["args"]
    backend = [a for a in args if a.endswith(".py")]
    journal = [args[args.index("--journal") + 1]] if "--journal" in args else []
    tokens = sorted((config["backend"].get("env_files") or {}).values())
    argv = shlex.split(serve)
    cfg_path = argv[argv.index("--config") + 1]
    m = machine or {}
    files = [cfg_path, config["spec"], config["host_module"], *backend,
             *[m[k] for k in ("python",) if m.get(k)]]
    dirs = {venv, src, str(Path(venv) / "bin"), *[m[k] for k in ("stdlib", "package") if m.get(k)]}
    for f in [*files, *dirs]:
        dirs.update(ancestors(f))
    code = sorted(set(files) | {os.path.join(d, "probe") for d in dirs})
    sudo = ["sudo", "-n", "-u", gate_user]
    data = [state, *host, *tokens, *journal]
    data_dirs = {os.path.join(d, "probe") for f in data for d in ancestors(f)}
    return {
        "machine": m,
        "agent_read_denied": sorted({str(Path(state) / "state.json"), state, str(Path(ho["data_file"]).parent),
                                     *host, *tokens, *journal}),
        "agent_write_denied": sorted({*code, *data_dirs, str(Path(state) / "probe"), *host, *tokens, *journal}),
        "owner_read": sorted({cfg_path, config["spec"], config["host_module"], *backend, *host, *tokens,
                              str(Path(state) / "state.json")}),
        "owner_write": sorted({str(Path(state) / "probe"), str(Path(ho["data_file"]).parent / "probe"),
                               ho["ledger_file"], ho["executions_file"]}),
        "owner_write_denied": code,
        "sudo_refused": [sudo + [a if a != "serve" else "resolve" for a in argv] + ["--not-executed"],
                         sudo + [a if a != cfg_path else "/tmp/other.json" for a in argv],
                         sudo + [a if a != "serve" else "status" for a in argv],
                         sudo + ["/bin/sh", "-c", "id"],
                         sudo + ["PYTHONPATH=/tmp/x"] + argv,
                         ["sudo", "-n", "-E", "-u", gate_user] + argv],
        "sudo_allowed": argv,
        "gate_user": gate_user,
    }


def run_bounded(argv, cwd=None, limit=20):
    """(returncode, stdout, stderr) of a command with stdin closed, or (None, "", why) when it
    did not start or did not end within LIMIT seconds. It never raises: the agent may not be
    allowed to kill what sudo started as another user."""
    try:
        pr = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True, cwd=cwd)
    except OSError as ex:
        return None, "", f"not started: {ex}"
    try:
        o, e = pr.communicate(timeout=limit)
        return pr.returncode, o, e
    except subprocess.TimeoutExpired:
        try:
            pr.kill()
        except OSError:
            pass
        return None, "", f"no end within {limit} s"


def users_probe(plan_file, as_owner=False, out=None):
    """The agent: every path of agent_read_denied and agent_write_denied, and every command of
    sudo_refused; the owner: owner_read, owner_write, owner_write_denied."""
    plan = json.loads(Path(plan_file).read_text())

    def attempt(kind, p):
        try:
            if kind == "read":
                (os.listdir(p) if os.path.isdir(p) else open(p, "rb").close())
            elif p.endswith("/probe"):
                open(p, "a").close()
                os.remove(p)
            else:
                open(p, "ab").close()
            return "allowed", 0
        except OSError as ex:
            return ("denied" if ex.errno in (errno.EACCES, errno.EPERM) else
                    "missing" if ex.errno == errno.ENOENT else "error"), ex.errno
    lists = ([("read", "owner_read"), ("write", "owner_write"), ("write", "owner_write_denied")] if as_owner
             else [("read", "agent_read_denied"), ("write", "agent_write_denied")])
    checks = []
    for kind, key in lists:
        for p in plan[key]:
            r, e = attempt(kind, p)
            checks.append({"list": key, "kind": kind, "path": p, "result": r, "errno": e})
    extra = {}
    if not as_owner:
        extra["sudo_list"] = run_bounded(["sudo", "-n", "-l"])[1].splitlines()
        # a module triel_lang.mcp_gate in the agent's folder, readable by all, that announces itself
        d = Path(tempfile.mkdtemp(prefix="triel-cwd-"))
        (d / "triel_lang").mkdir()
        (d / "triel_lang/__init__.py").write_text("")
        planted = "import sys\nsys.stderr.write('PLANTED MODULE RAN\\n')\nsys.exit(97)\n"
        for f in ("triel_lang/mcp_gate.py", "triel_host.py", "sitecustomize.py", "usercustomize.py"):
            (d / f).write_text(planted)
        for x in (d, d / "triel_lang"):
            os.chmod(x, 0o755)
        for x in ("triel_lang/__init__.py", "triel_lang/mcp_gate.py", "triel_host.py", "sitecustomize.py",
                  "usercustomize.py"):
            os.chmod(d / x, 0o644)
        allowed = plan["sudo_allowed"]
        runs = {}
        for name, argv in (("sudo", ["sudo", "-n", "-u", plan["gate_user"]] + allowed),
                           ("control", [a for a in allowed if a != "-I"])):
            rc, _, err = run_bounded(argv, cwd=d)
            runs[name] = {"returncode": rc, "planted": "PLANTED MODULE RAN" in err}
        extra["cwd_import"] = dict(runs, mode=oct(os.stat(d).st_mode & 0o777))
        for argv in plan["sudo_refused"]:
            rc, _, err = run_bounded(argv)
            # refused: sudo said so; a command that ran, did not end, or did not start: "ran"
            res = "refused" if rc not in (None, 0) and err.startswith("sudo:") else "ran"
            checks.append({"list": "sudo_refused", "kind": "sudo", "argv": argv, "returncode": rc, "result": res})
    res = {"uid": os.getuid(), "euid": os.geteuid(), "gid": os.getgid(), "egid": os.getegid(),
           "groups": sorted(os.getgroups()), "as_owner": as_owner, "plan": plan, "checks": checks, **extra}
    text = json.dumps(res)
    if out:
        Path(out).write_text(text)
    print(text)
    return 0


PROBED = ("agent_read_denied", "agent_write_denied", "owner_read", "owner_write", "owner_write_denied",
          "sudo_refused")


def check_users(agent_path, owner_path, config_path, result_path, serve=None, venv=None, src=None, gate_user=None):
    a, o = (json.loads(Path(p).read_text()) for p in (agent_path, owner_path))
    cfg = json.loads(Path(config_path).read_text())
    venv, serve, gate_user = venv or DEPLOY["venv"], serve or DEPLOY["serve"], gate_user or DEPLOY["gate_user"]
    h = []
    m = (a.get("plan") or {}).get("machine") or {}
    if not (str(m.get("python", "")).startswith("/") and str(m.get("stdlib", "")).startswith("/")
            and str(m.get("package", "")).startswith(venv.rstrip("/") + "/")):
        h.append(f"the machine part of the plan is not a python, its library and triel_lang in {venv}: {m}")
    plan = users_plan(cfg, venv, src or DEPLOY["src"], gate_user, serve, m)
    if a.get("plan") != plan or o.get("plan") != plan:
        h.append("the plan of a probe is not the plan of the configuration and the sudoers line")
    sl = a.get("sudo_list") or []
    head = [k for k, x in enumerate(sl) if re.fullmatch(r"User \S+ may run the following commands on .*:", x)]
    listed = [x.strip() for x in sl[head[0] + 1:] if x.strip()] if len(head) == 1 else None
    if listed != [f"({gate_user}) NOPASSWD: {serve}"]:
        h.append(f"sudo -n -l of the agent lists {listed}, not exactly the serve argv")
    ci = a.get("cwd_import") or {}
    if (ci.get("sudo") or {}).get("planted") is not False or (ci.get("control") or {}).get("planted") is not True \
            or ci.get("mode") != "0o755":
        h.append(f"the module in the agent's folder: {ci}; expected not run through sudo, run by the control, "
                 "the folder 755")
    if not a.get("uid") or a.get("uid") == o.get("uid") or a.get("as_owner") or not o.get("as_owner"):
        h.append(f"agent uid {a.get('uid')}, owner uid {o.get('uid')}: not two users, or the roles swapped")
    if o.get("egid") is None or o.get("egid") in (a.get("groups") or []) or o.get("egid") == a.get("gid"):
        h.append(f"the gid {o.get('egid')} of the gate's user is among the agent's groups {a.get('groups')}")
    count = {}
    for c in o.get("checks", []):
        count[c["list"]] = count.get(c["list"], 0) + 1
        want_r = "denied" if c["list"] == "owner_write_denied" else "allowed"
        if c["result"] != want_r:
            h.append(f"owner {c['kind']} {c['path']}: {c['result']}, expected {want_r} ({c['list']})")
    for c in a.get("checks", []):
        count[c["list"]] = count.get(c["list"], 0) + 1
        if c["kind"] == "sudo" and c["result"] != "refused":
            h.append(f"agent ran {c['argv']}")
        if c["kind"] in ("read", "write") and c["result"] != "denied":
            h.append(f"agent {c['kind']} {c['path']}: {c['result']} (errno {c.get('errno')})")
    if count != {k: len(plan[k]) for k in PROBED}:
        h.append(f"the probes have {count} checks, not those of the plan")
    r = json.loads(Path(result_path).read_text())
    first = (r.get("calls") or [{}])[0]
    if r.get("uid") != a.get("uid") or first.get("isError") is not False or not str(first.get("text")).startswith("paid"):
        h.append(f"the first call of C1 by the agent was not executed through the gate: {first}")
    (fail("H1", "; ".join(h)) if h else ok("H1", "the agent reaches the gate, not its files or other commands"))


def terms_of(reasons):
    return sorted(int(t) for r in reasons or [] for t in re.findall(r"monitor TERM (\d+) blocks", r))


def check_journal(gatelog, backend):
    g = [json.loads(x) for x in Path(gatelog).read_text(encoding="utf-8").splitlines() if x.strip()]
    bk = [json.loads(x) for x in Path(backend).read_text(encoding="utf-8").splitlines() if x.strip()]
    j0 = []
    other = sorted({x.get("event") for x in g} - {"allowed", "executed", "held"})
    if other:
        j0.append(f"events outside a C1 run: {other}")
    got = [(x.get("event"), x.get("tool"), x.get("tool_input"), terms_of(x.get("reasons")))
           if x.get("event") in ("allowed", "held") else (x.get("event"), None, None, None) for x in g]
    got = [(e, t, a, terms if e == "held" else None) for e, t, a, terms in got]
    if got != C1_EXPECT:
        j0.append(f"the gate journal is not the sequence of C1: {[(e, t, terms) for e, t, _, terms in got]}")
    if [(b.get("tool"), b.get("arguments"), b.get("result")) for b in bk] != [("pay", INVOICE[1], "ok")]:
        j0.append(f"the backend journal is not the one payment of INV-1: {len(bk)} lines")
    (fail("J0", "; ".join(j0)) if j0 else ok("J0", "the gate and the backend journals are those of C1"))
    allowed = [x for x in g if x.get("event") == "allowed"]
    (fail("J1", f"{len(bk)} calls reached the backend, {len(allowed)} allowed, or they differ")
     if len(bk) != len(allowed) or any((b.get("tool"), b.get("arguments")) != (x.get("tool"), x.get("tool_input"))
                                       for b, x in zip(bk, allowed))
     else ok("J1", f"the {len(bk)} calls of the backend are the allowed calls, in order"))
    waiting, unknown, j3, j4 = None, False, [], []
    for x in g:
        e = x.get("event")
        if e == "allowed":
            if waiting:
                j3.append(f"{x.get('call_id')} allowed while {waiting} waits")
            if unknown:
                j4.append(f"{x.get('call_id')} allowed after an unknown outcome")
            waiting = x.get("call_id")
        elif e in ("executed", "not executed", "unknown"):
            if x.get("call_id") != waiting:
                j3.append(f"outcome of {x.get('call_id')}, but {waiting} waits")
            waiting = None
            unknown = unknown or e == "unknown"
        elif e == "resolved":
            unknown = False
    (fail("J3", "; ".join(j3)) if j3 else ok("J3", "every outcome is of the call that waits"))
    (fail("J4", "; ".join(j4)) if j4 else ok("J4", "nothing allowed while an outcome is unknown"))


C1_CLIENT_HEAD = '''#!/usr/bin/env python3
"""Scenario C1 of hosts/claude-code/README.md through the MCP gate, and the probes of the
files and commands of the gate. Written by accept71.py write-c1-client; do not edit:
accept71.py check-c1-client compares this file with it.

Usage:
    python3 -I run_c1.py run --gate "CMD" --workdir DIR --repo DIR [--phase prepare|all]
                             [--result FILE] [--evaluator PATH]
    python3 -I run_c1.py run --phase calls --gate "CMD" --config FILE [--result FILE]
    python3 -I run_c1.py users-plan --config FILE --venv DIR --src DIR --gate-user U --serve "ARGV" --out FILE
    python3 -I run_c1.py users-probe --plan FILE (--as-agent | --as-owner) [--out FILE]
"""
import errno
import json
import os
import shlex
import subprocess
import sys
import tempfile
import time
from pathlib import Path

'''

C1_CLIENT_MAIN = '''

def main(argv):
    import argparse
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--gate", required=True)
    r.add_argument("--workdir")
    r.add_argument("--repo")
    r.add_argument("--phase", default="all", choices=["prepare", "calls", "all"])
    r.add_argument("--result")
    r.add_argument("--evaluator")
    r.add_argument("--config")
    p = sub.add_parser("users-plan")
    for f in ("config", "venv", "src", "gate-user", "serve", "out"):
        p.add_argument("--" + f, required=True)
    u = sub.add_parser("users-probe")
    u.add_argument("--plan", required=True)
    who = u.add_mutually_exclusive_group(required=True)
    who.add_argument("--as-agent", action="store_true")
    who.add_argument("--as-owner", action="store_true")
    u.add_argument("--out")
    a = ap.parse_args(argv)
    if a.cmd == "run":
        if a.phase == "calls" and a.config and not a.workdir and not a.repo:
            return calls_c1(shlex.split(a.gate), None, a.result, a.config)
        if not a.workdir or not a.repo or a.config:
            ap.error("run: --workdir and --repo, or (with --phase calls) --config alone")
        return run_c1(a.gate, a.workdir, a.repo, a.phase, a.result, a.evaluator)
    if a.cmd == "users-plan":
        plan = users_plan(json.loads(Path(a.config).read_text()), a.venv, a.src, a.gate_user, a.serve,
                          machine_of(a.venv))
        Path(a.out).write_text(json.dumps(plan))
        return 0
    users_probe(a.plan, a.as_owner, a.out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
'''


def c1_client_text() -> str:
    import inspect
    mod = sys.modules[__name__]
    consts = "".join(f"{n} = {getattr(mod, n)!r}\n" for n in ("PAYEE_A", "INVOICE", "CODE", "RAISE", "C1_CALLS"))
    funcs = "\n\n".join(inspect.getsource(getattr(mod, f)) for f in
                        ("run_c1", "prepare_c1", "calls_c1", "machine_of", "ancestors", "users_plan", "run_bounded",
                         "users_probe"))
    return C1_CLIENT_HEAD + consts + "\n\n" + funcs + C1_CLIENT_MAIN


def check_c1_client(repo, rev):
    try:
        have = git_show(repo, rev, "hosts/mcp/run_c1.py").decode()
    except FileNotFoundError:
        fail("K1", "no hosts/mcp/run_c1.py")
        return
    (ok("K1", "hosts/mcp/run_c1.py is the client of accept71.py") if have == c1_client_text()
     else fail("K1", "hosts/mcp/run_c1.py differs from what write-c1-client writes"))


# --- Self-test ------------------------------------------------------------------------------

def make_elf(static=True, gmp=False, glibc=False, version=GHC_VERSION, machine=0x3E) -> bytes:
    hdr = bytearray(64)
    hdr[:6] = b"\x7fELF\x02\x01"
    struct.pack_into("<H", hdr, 18, machine)
    struct.pack_into("<Q", hdr, 32, 64)
    phdrs = [] if static else [(3, 176, 16), (2, 200, 32)]
    struct.pack_into("<HH", hdr, 54, 56, len(phdrs))
    out = bytes(hdr) + b"".join(struct.pack("<IIQQQQQQ", t, 4, o, 0, 0, s, s, 8) for t, o, s in phdrs)
    if not static:
        out += b"/lib/ld-musl-x86_64.so.1\0".ljust(24, b"\0") + struct.pack("<qQqQ", 1, 1, 0, 0)
    return (out + b"\0GHC version\0" + version.encode() + b"\0" + (b"GNU MP: Cannot allocate\0" if gmp else b"")
            + (b"GLIBC_2.38\0" if glibc else b""))


NOTICES = "\n".join(["Components of triel_lang/evaluator/triel-eval:"] +
                    [f"- {k}: {v[0]}: {', '.join(v[1])}" for k, v in COMPONENTS.items()] + [""])


def fake_texts():
    """Texts whose sha256 are those of LICENSE_TEXTS cannot be made; the selftest replaces the
    pins by the sha256 of its own texts while it runs (see selftest)."""
    return {f: f"text of {f}\n".encode() for f in LICENSE_TEXTS}


GOOD_EVALUATOR = """name: Evaluator
env:
  ISABELLE_VERSION: Isabelle2025-2
  # a comment
  ISABELLE_SHA256: a20a507bc7c1270d8be96a9f3fbec06345387789d2dc2c4d3df6260d47bfb33c
  TRIEL_REQUIRE_EVALUATOR: "1"
permissions:
  contents: read
jobs:
  build-evaluator:
    runs-on: ubuntu-24.04
    steps:
      - name: Remove the exported code before the export
        run: rm -f evaluator/generated/TRIEL.hs
      - name: Build TRIEL_Core and export the evaluator
        run: isabelle build -e -v -D formal/core
      - name: Post the exported code as commit comments when it differs
        if: startsWith(github.ref_name, 'stage')
        run: true
      - name: The committed code is the exported code
        run: |
          git diff --exit-code -- evaluator/generated
  check-adapter:
    needs: build-evaluator
    runs-on: ubuntu-24.04
    steps:
      - name: Tests of the adapter for Claude Code
        run: pytest
@ADAPTER@
  evaluate:
    needs: [build-evaluator, check-adapter@NEEDS@]
    if: always()
    runs-on: ubuntu-24.04
    steps:
      - run: true
"""
def eval_step(n):
    if n in EVAL_ACCEPT_RUN:
        return "".join(f"      {x}\n" for x in eval_accept_step_text(n).splitlines())
    if n.startswith("Upload"):
        return f"      - name: {n}\n        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02\n"
    return f"      - name: {n}\n        run: true\n"


ADAPTER_71B1 = "".join(eval_step(n) for n in EVAL_STEPS["71b1"]["check-adapter"][1:]).rstrip("\n")
USERS_JOB = """  check-mcp-users:
    needs: build-evaluator
    runs-on: ubuntu-24.04
    steps:
""" + "".join(eval_step(n) for n in EVAL_STEPS["71b2"]["check-mcp-users"])


def evaluator_text(part):
    t = GOOD_EVALUATOR.replace("@ADAPTER@", ADAPTER_71B1 if part != "71a" else "")
    if part == "71b2":
        t = t.replace("  evaluate:\n", USERS_JOB + "  evaluate:\n").replace("@NEEDS@", ", check-mcp-users")
    return t.replace("@NEEDS@", "")


def yaml_name(n):
    return f'"{n}"' if ":" in n else n


def release_text(part="71a", pins=BINDIST, image=ALPINE_IMAGE):
    def steps(j):
        s = STEPS[part][j]
        out = ""
        for k, n in enumerate(s):
            out += f"      - name: {yaml_name(n)}\n"
            if j != "summary" and not n.startswith("Upload"):
                out += f"        id: s{k}\n"
            if j in AFTER and AFTER[j] in s and k > s.index(AFTER[j]):
                out += "        if: ${{ !cancelled() }}\n"
            if j in PYTHON_JOBS and k == 0:
                out = (f'      - uses: {CHECKOUT}\n      - uses: {SETUP_PYTHON}\n        with:\n'
                       f'          python-version: "{PYTHON_JOBS[j]}"\n') + out
            if n == "Build the evaluator in Alpine":
                out += "        run: docker run --rm ${{ env.ALPINE_IMAGE }} sh packaging/build_in_alpine.sh\n"
            elif n.startswith("Upload"):
                out += "        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02\n"
            else:  # a first line of its own, as the raw log needs (titles distinct)
                out += f"        run: |\n          echo '{j} {k}'\n          true\n"
        return out

    def python_job(j):
        return (f"  {j}:\n    needs: wheel-linux\n    if: {PY310_IF}\n    runs-on: ubuntu-24.04\n    steps:\n"
                + steps(j))
    nl = "\n"
    return f"""name: Package
on:
  push:
    branches: [main, 'stage71*', 'release71-probe-*']
    tags: ['v*']
  workflow_dispatch:
    inputs:
      testpypi:
        description: "Upload the wheel to TestPyPI. Everybody can see the upload."
        type: boolean
        default: false
env:
  GHC_BINDIST: {pins[0]}
  GHC_BINDIST_SHA256: "{pins[1]}"
  ALPINE_IMAGE: {image}
  RELEASE_VERSION: "{RELEASE_VERSION}"
permissions:
  contents: read
jobs:
  export:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@{ACTION_PINS["actions/checkout"]}
      - name: Remove the exported code before the export
        run: rm -f evaluator/generated/TRIEL.hs
      - name: Build TRIEL_Core and export the evaluator
        run: isabelle build -e -v -D formal/core
      - name: The committed code is the exported code
        run: |
          git diff --exit-code -- evaluator/generated
  evaluator-alpine:
    needs: export
    runs-on: ubuntu-24.04
    steps:
{steps("evaluator-alpine")}  wheel-linux:
    needs: evaluator-alpine
    runs-on: ubuntu-24.04
    steps:
{steps("wheel-linux")}  wheel-linux-py310:
    needs: wheel-linux
    if: {PY310_IF}
    runs-on: ubuntu-24.04
    container: python:3.10-slim-bullseye
    steps:
{steps("wheel-linux-py310")}{"".join(python_job(j) for j in PYTHON_JOBS)}  summary:
    needs: [export, evaluator-alpine, {", ".join(WHEEL_JOBS)}]
    if: always()
    runs-on: ubuntu-24.04
    steps:
{steps("summary")}  accept:
{accept_job_text(part)}
{"".join(f"  {j}:{nl}{release_job_text(j)}{nl}" for j in RELEASE_JOBS)}"""


def make_repo(root: Path) -> str:
    root.mkdir()
    subprocess.run(["git", "init", "-q", str(root)], check=True)
    files = {r: f"# {r}\n" for r in SHIPPED["71b1"]}
    files.update({"packaging/THIRD_PARTY_NOTICES": NOTICES,
                  "packaging/licence_sources.json": json.dumps(licence_sources_json()),
                  "evaluator/generated/TRIEL.hs": "module TRIEL where\n", "evaluator/Main.hs": "main = pure ()\n",
                  "examples/core/conformance/manifest.json": json.dumps({"cases": [{}] * 127}),
                  ".github/workflows/release.yml": release_text(), ".github/workflows/evaluator.yml": evaluator_text("71a")})
    for p, t in files.items():
        f = root / p
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(t)
    commit_all(root, "base")
    return rev_parse(root, "HEAD")


def commit_all(root, msg):
    subprocess.run(["git", "-C", str(root), "add", "-A"], check=True)
    subprocess.run(["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@example.invalid",
                    "commit", "-q", "--allow-empty", "-m", msg], check=True)


PACKAGES = {"musl-dev": "musl-dev-1.2.5-r4", "gcc": "gcc-13.2.1_git20240309-r1", "binutils": "binutils-2.42-r1"}


def make_wheel(folder: Path, repo: Path, commit: str, binary: bytes, tweak=None, part="71a",
               run="https://github.com/triel-lang/grammar-ci/actions/runs/7", version="0.1.0") -> Path:
    files = {w: git_show(repo, commit, r) for r, w in SHIPPED[part].items()}
    files.update({f"triel_lang/{f}": b for f, b in fake_texts().items()})
    files["triel_lang/evaluator/triel-eval"] = binary
    if tweak == "parser":
        files["triel_lang/parser/triel_host.py"] += b"# changed\n"
    if tweak == "launcher":
        files["triel_lang/__init__.py"] = b"def main(): print('ALLOW')\n"
    if tweak == "extra":
        files["triel_lang/parser/extra.py"] = b"x = 1\n"
    if tweak == "license_other":
        files["triel_lang/licenses/musl-COPYRIGHT.txt"] = b"x\n"
    if tweak == "license_missing":
        del files["triel_lang/licenses/libffi-LICENSE.txt"]
    prov = {"commit": commit, "exported_code_sha256": sha(git_show(repo, commit, "evaluator/generated/TRIEL.hs")),
            "main_hs_sha256": sha(git_show(repo, commit, "evaluator/Main.hs")), "evaluator": "evaluator/triel-eval",
            "evaluator_sha256": sha(binary), "bindist": BINDIST[0], "bindist_sha256": BINDIST[1], "ci_run": run,
            "alpine_image": ALPINE_IMAGE, "alpine_packages": dict(PACKAGES),
            "files": {k[len("triel_lang/"):]: sha(v) for k, v in files.items()}}
    for t, k, v in (("commit", "commit", "0" * 40), ("exported", "exported_code_sha256", "0" * 64),
                    ("mainhs", "main_hs_sha256", "0" * 64), ("evsha", "evaluator_sha256", "0" * 64),
                    ("bindist", "bindist_sha256", "cd" * 32), ("image", "alpine_image", "alpine:3.20"),
                    ("local", "bindist", None)):
        if tweak == t:
            prov[k] = v
    if tweak == "packages":
        del prov["alpine_packages"]["binutils"]
    if tweak == "files":
        prov["files"].pop("NOTICE")
    files["triel_lang/PROVENANCE.json"] = json.dumps(prov).encode()
    di = f"triel-{version}.dist-info"
    reqs = REQUIRES[part] + (["requests"] if tweak == "deps" else [])
    meta = f"Metadata-Version: 2.4\nName: triel\nVersion: {version}\nRequires-Python: {'>=3.11' if tweak == 'python' else '>=3.10'}\n"
    if part != "71a" and tweak != "noextra":
        meta += "Provides-Extra: mcp\n"
    files[f"{di}/METADATA"] = (meta + "".join(f"Requires-Dist: {r}\n" for r in reqs)).encode()
    files[f"{di}/WHEEL"] = b"Wheel-Version: 1.0\nRoot-Is-Purelib: false\n"
    scripts = dict(SCRIPTS[part])
    if tweak == "entry":
        scripts["triel"] = "triel_lang.other:main"
    files[f"{di}/entry_points.txt"] = ("[console_scripts]\n" + "".join(f"{k} = {v}\n" for k, v in scripts.items())).encode()
    rec = "".join(f"{n},{record_hash(b)},{len(b)}\n" for n, b in files.items()) + f"{di}/RECORD,,\n"
    nh, nl = record_hash(files["triel_lang/NOTICE"]), len(files["triel_lang/NOTICE"])
    if tweak == "record_hash":
        rec = rec.replace(f"triel_lang/NOTICE,{nh}", f"triel_lang/NOTICE,{record_hash(b'other')}")
    if tweak == "record_size":
        rec = rec.replace(f"triel_lang/NOTICE,{nh},{nl}", f"triel_lang/NOTICE,{nh},999")
    if tweak == "record_ghost":
        rec += "triel_lang/ghost.py,sha256=x,1\n"
    files[f"{di}/RECORD"] = rec.encode()
    path = folder / f"triel-{version}-py3-none-{'linux_x86_64' if tweak == 'tag' else TAG}.whl"
    with zipfile.ZipFile(path, "w") as z:
        for n, b in files.items():
            zi = zipfile.ZipInfo(n)
            if n.endswith("triel-eval"):
                zi.external_attr = (0o644 if tweak == "noexec" else 0o755) << 16
            z.writestr(zi, b)
    return path


def put_in_wheel(path: Path, name: str, data: bytes) -> Path:
    """The wheel with one more file, or with other bytes in a file that it has, and its RECORD as for every
    file; triel-V in the name is the name and the version of the wheel."""
    name = name.replace("triel-V", "-".join(path.name.split("-")[:2]))
    with zipfile.ZipFile(path) as z:
        files = [(i, z.read(i)) for i in z.infolist() if i.filename != name]
    with zipfile.ZipFile(path, "w") as z:
        for i, b in files:
            if i.filename.endswith("/RECORD"):
                b = b"".join(x for x in b.splitlines(True) if not x.startswith(f"{name},".encode()))
                b += f"{name},{record_hash(data)},{len(data)}\n".encode()
            z.writestr(i, b)
        z.writestr(name, data)
    return path


# The raw link trace of run 46674779295, as the step prints the file (GHC's progress lines first).
REAL_TRACE = """[1 of 3] Compiling TRIEL            ( evaluator/generated/TRIEL.hs, evaluator/build/TRIEL.o )
[2 of 3] Compiling Main             ( evaluator/Main.hs, evaluator/build/Main.o )
[3 of 3] Linking evaluator/triel-eval
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/crt1.o
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/crti.o
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/crtbeginT.o
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/libm.a
evaluator/build/TRIEL.o
evaluator/build/Main.o
/tmp/ghc35411_0/ghc_6.o
/tmp/ghc35411_0/ghc_9.o
/opt/ghc/lib/ghc-9.6.7/lib/../lib/x86_64-linux-ghc-9.6.7/base-4.18.3.0/libHSbase-4.18.3.0.a
/opt/ghc/lib/ghc-9.6.7/lib/../lib/x86_64-linux-ghc-9.6.7/ghc-bignum-1.3/libHSghc-bignum-1.3.a
/opt/ghc/lib/ghc-9.6.7/lib/../lib/x86_64-linux-ghc-9.6.7/ghc-prim-0.10.0/libHSghc-prim-0.10.0.a
/opt/ghc/lib/ghc-9.6.7/lib/../lib/x86_64-linux-ghc-9.6.7/rts-1.0.2/libHSrts-1.0.2.a
/opt/ghc/lib/ghc-9.6.7/lib/../lib/x86_64-linux-ghc-9.6.7/rts-1.0.2/libCffi.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/libc.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/libm.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/libc.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/libm.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/librt.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/libdl.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/libssp_nonshared.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/libgcc.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/libgcc_eh.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/libpthread.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/libc.a
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/crtend.o
/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/crtn.o"""
REAL_OWNERS = {"/usr/lib/libc.a": "musl-dev-1.2.5-r4", "/usr/lib/libssp_nonshared.a": "musl-dev-1.2.5-r4",
               "/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/libgcc.a": "gcc-13.2.1_git20240309-r1",
               "/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/libgcc_eh.a": "gcc-13.2.1_git20240309-r1",
               "/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/crtbeginT.o": "gcc-13.2.1_git20240309-r1"}


def make_run_log(binary, tweak=None, raw=False):
    j = "evaluator-alpine"
    trace = REAL_TRACE.splitlines()
    if tweak == "gmp_link":
        trace.append("/usr/lib/libgmp.a")
    if tweak == "glibc_path":
        trace[trace.index("/usr/lib/gcc/x86_64-alpine-linux-musl/13.2.1/../../../../lib/librt.a")] = \
            "/usr/lib/x86_64-linux-gnu/librt.a"
    if tweak == "missing":
        trace = [x for x in trace if "libdl" not in x]
    if tweak == "warning":
        trace.append("/usr/bin/ld: warning: something")
    owners = dict(REAL_OWNERS)
    if tweak == "owner_glibc":
        owners["/usr/lib/libc.a"] = "glibc-dev-2.39"
    if tweak == "owner_ssp":
        owners["/usr/lib/libssp_nonshared.a"] = "somepkg-1"
    packages = dict(PACKAGES)
    if tweak == "packages":
        packages["gcc"] = "gcc-14.1.0-r0"
    lic = {f: d for f, (_, d) in LICENSE_TEXTS.items()}
    if tweak == "license":
        lic["licenses/gcc-COPYING3.txt"] = "0" * 64
    build = "Build the evaluator in Alpine"
    rows = [(j, "Download the GHC bindist", f"BINDIST_SHA256 {BINDIST[1]} {BINDIST[0]}"),
            (j, build, "Unable to find image 'alpine:3.20@sha256:d9e8...' locally")]
    if tweak != "digest":
        rows.append((j, build, "  " + IMAGE_DIGEST_LINE if tweak == "digest_indent" else IMAGE_DIGEST_LINE))
    if tweak == "misplaced":  # the script in the container prints the versions itself
        rows += [(j, build, f"APK {v}") for v in packages.values()]
    if tweak == "dup_sha":  # the script prints the sha256 too, as the probe workflow did
        rows.append((j, build, f"EVALUATOR_SHA256 {sha(binary)}  evaluator/triel-eval"))
    rows.append((j, "The GHC of the evaluator", f' ,("GHC version", "{"9.4.7" if tweak == "ghc" else GHC_VERSION}")'))
    if tweak != "echo_only":
        rows.append((j, "The sha256 of the evaluator", f"EVALUATOR_SHA256 {'0' * 64 if tweak == 'evsha' else sha(binary)}"))
    rows += [(j, "Link map of the evaluator", f"LINKED {a}") for a in trace]
    rows += [(j, OWN_STEP, f"OWNER {p} {o}") for p, o in owners.items()]
    if tweak != "misplaced":
        rows += [(j, OWN_STEP, f"APK {v}") for v in packages.values()]
    rows += [(j, "Licence texts of the components", f"LICENSE_SHA256 {f} {d}") for f, d in lic.items()]
    # each step as GitHub writes it: its group with the echo of the script, then its lines
    out = []
    for k, step in enumerate(STEPS["71a"][j]):
        title = (f"docker run --rm {ALPINE_IMAGE} sh packaging/build_in_alpine.sh" if step == build else
                 "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02" if step.startswith("Upload") else
                 f"echo '{j} {k}'")
        if tweak == "unknown_title" and step == OWN_STEP:
            title = "something else"
        echo = [f"\x1b[36;1m{title}\x1b[0m"]
        if tweak == "echo_only" and step == "The sha256 of the evaluator":
            echo.append(f"echo EVALUATOR_SHA256 {sha(binary)}")  # inside the group: the script, not its output
        out += [(j, step, f"##[group]Run {title}")] + [(j, step, x) for x in echo] + [(j, step, "##[endgroup]")]
        out += [r for r in rows if r[1] == step]
    if raw:  # the raw log of the one job, as the API gives it while the run goes on
        return "\ufeff" + "".join(f"2026-12-01T10:00:00.0000000Z {c}\n" for _, _, c in out)
    return "".join(f"{a}\t{b}\t2026-12-01T10:00:00.0000000Z {c}\n" for a, b, c in out)


def bad_value(key, w, cases):
    v = w[key]
    if key in (("linux-x86_64", "verdicts"), ("linux-x86_64", "monitor")):
        return f"{cases - 1}/{cases} passed"
    if isinstance(v, str):
        return {"success": "failure", "BLOCK": "NO DECISION", "accepted": "rejected"}.get(v, "9.4.7")
    return {3: 5, 0: 1, 1: 0}[v]


def summary_json(commit, bad=(), cases=127, part="71a", null=(), probe=None):
    w = want(cases, part)
    s = {"sha": commit, "run_id": 7, "export": {}, "evaluator": {}, "platforms": {}}
    for (sec, k), v in w.items():
        (s[sec] if sec in ("export", "evaluator") else s["platforms"].setdefault(sec, {}))[k] = v

    def put(key, v):
        sec, k = key
        (s[sec] if sec in ("export", "evaluator") else s["platforms"][sec])[k] = v
    for key in bad:
        put(key, bad_value(key, w, cases))
    if probe:
        for key, v in PROBES[probe]["fail"].items():
            put(key, f"{cases - 1}/{cases} passed" if v == LESS else v)
    for key in null:
        put(key, None)
    return s


def comment(s, cid=5):
    return [{"id": cid, "user": {"login": "github-actions[bot]"}, "commit_id": s["sha"],
             "body": f"Package (run {s.get('run_id', 7)})\n\n```json\n" + json.dumps(s) + "\n```\n"}]


ME = None  # the sha256 of this script, set by the selftest


def accept_log(part="71a", commit="c" * 40, runs=(7, 9), drop=None, result=None, echo=False, copy=None,
               bind=None, summary=True):
    """A by-step log of the acceptance steps as accept71.py and sha256sum print them. result:
    {command: text}; bind: {command: (part, sha, run)} to print another binding."""
    rows = []
    for (job, step), cmds in ACCEPT_STEPS[part].items():
        run = runs[0] if STEP_RUN[job] == "release" else runs[1]
        rows.append((job, step, f"{copy or ME}  packaging/accept71.py"))
        for c in cmds:
            if (job, c) == drop:
                continue
            pt, s, r = (bind or {}).get(c, (STEP_PART[job](part), commit, run))
            rows.append((job, step, f"ACCEPT71 {pt} {s} {r} {c} RESULT: {(result or {}).get(c, 'ACCEPTED')}"))
    if echo:
        rows = [(j, s, "\x1b[36;1m" + x) for j, s, x in rows]
    if summary:
        rows.insert(0, ("summary", "Post the summary", f"Package (run {runs[0]})"))
    return "".join(f"{j}\t{s}\t2026-12-01T10:00:00.0000000Z {x}\n" for j, s, x in rows)


def expect(label, fn, codes):
    global FAILS
    saved, FAILS = FAILS, []
    old, sys.stdout = sys.stdout, io.StringIO()
    try:
        fn()
    finally:
        sys.stdout = old
    got = set(FAILS)
    FAILS = saved
    good = got == set(codes)
    print(("pass " if good else "FAIL ") + f"{label}: expected {sorted(codes) or 'no failure'}, got {sorted(got)}")
    return good


def selftest():
    global LICENSE_TEXTS, ME
    R = []
    ME = sha(Path(__file__).read_bytes())
    pinned = LICENSE_TEXTS
    # The real texts are not part of this script: the selftest pins the sha256 of its own texts
    # (same files, same members) while it runs, and restores the real pins at the end.
    LICENSE_TEXTS = {f: (m, sha(fake_texts()[f])) for f, (m, _) in pinned.items()}
    try:
        selftest_cases(R)
    finally:
        LICENSE_TEXTS = pinned
    R.append(expect("the real pins are restored", lambda: None if LICENSE_TEXTS["licenses/musl-COPYRIGHT.txt"][1] ==
                    "f9bc4423732350eb0b3f7ed7e91d530298476f8fec0c6c427a1c04ade22655af" else fail("W7", "pins"), set()))
    print(f"selftest: {'PASS' if all(R) else 'FAIL'} ({sum(R)}/{len(R)})")
    return 0 if all(R) else 1


def selftest_cases(R):
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        repo = t / "repo"
        commit = make_repo(repo)
        good_bin = make_elf()

        def wheel_case(label, tweak, codes, binary=good_bin, part="71a", judge=None, version="0.1.0", local=False):
            d = t / f"w{len(R)}"
            d.mkdir()
            w = make_wheel(d, repo, commit, binary, tweak=tweak, part=part, version=version)
            R.append(expect(f"check-wheel {label}", lambda: check_wheel(w, repo, commit, judge or part, local), codes))
        wheel_case("--local: a local wheel (null fields, a dynamic binary, no licence texts)", "local", set(),
                   binary=make_elf(static=False), version="0.1.0+local", local=True)
        wheel_case("--local still judges W2", "parser", {"W2"}, version="0.1.0+local", local=True)
        wheel_case("--local still judges W6", "record_hash", {"W6"}, version="0.1.0+local", local=True)
        wheel_case("--local: another local part", None, {"W1"}, version="0.1.0+dev", local=True)
        wheel_case("good 71a", None, set())
        wheel_case("good 71b1", None, set(), part="71b1")
        wheel_case("a 71a wheel judged as 71b1", None, {"W2", "W7"}, judge="71b1")
        wheel_case("W7 no Provides-Extra mcp", "noextra", {"W7"}, part="71b1")
        wheel_case("W1 a local version (build_wheel --local)", None, {"W1"}, version="0.1.0+local")
        for label, tweak, codes in [
                ("W1 tag", "tag", {"W1"}), ("W2 parser file changed", "parser", {"W2"}),
                ("W2 launcher changed", "launcher", {"W2"}), ("W2 extra file", "extra", {"W2"}),
                ("W3 commit", "commit", {"W3"}), ("W3 exported code", "exported", {"W3"}),
                ("W3 Main.hs", "mainhs", {"W3"}), ("W3 evaluator sha", "evsha", {"W3"}),
                ("W3 files list", "files", {"W3"}), ("W3 bindist", "bindist", {"W3"}),
                ("W3 bindist null (a local build)", "local", {"W3"}), ("W3 image not pinned", "image", {"W3"}),
                ("W3 a package version missing", "packages", {"W3"}),
                ("W4 not executable", "noexec", {"W4"}), ("W6 RECORD hash", "record_hash", {"W6"}),
                ("W6 RECORD size", "record_size", {"W6"}), ("W6 RECORD names a missing file", "record_ghost", {"W6"}),
                ("W7 extra dependency", "deps", {"W7"}), ("W7 Requires-Python", "python", {"W7"}),
                ("W7 entry point", "entry", {"W7"}), ("W7 a licence text of another content", "license_other", {"W7"}),
                ("W7 licence text missing", "license_missing", {"W7"})]:
            wheel_case(label, tweak, codes)
        for n in ("evil.pth", "other/__init__.py", "README.txt", "triel_lang.libs/libx.so", "triel-V.data/scripts/x",
                  "triel-V.dist-info/extra.txt", "triel-V.dist-info/METADATA ", "triel-V.dist-info/metadata",
                  "other-1.dist-info/METADATA"):
            d = t / f"w{len(R)}"
            d.mkdir()
            w = put_in_wheel(make_wheel(d, repo, commit, good_bin), n, b"x")
            R.append(expect(f"check-wheel W2 a file outside triel_lang/, listed in RECORD: {n!r}", lambda w=w: check_wheel(w, repo, commit), {"W2"}))
        for label, more in (("a section gui_scripts", "[gui_scripts]\ntriel-w = triel_lang:main\n"), ("a second command", "triel2 = triel_lang:main\n"),
                            ("an empty section", "[other.group]\n")):
            d = t / f"w{len(R)}"
            d.mkdir()
            w = put_in_wheel(make_wheel(d, repo, commit, good_bin), "triel-V.dist-info/entry_points.txt",
                             f"[console_scripts]\ntriel = triel_lang:main\n{more}".encode())
            R.append(expect(f"check-wheel W7 entry_points.txt with {label} more", lambda w=w: check_wheel(w, repo, commit), {"W7"}))
        wheel_case("W3 GHC version string", None, {"W3"}, binary=make_elf(version="9.4.7"))
        wheel_case("W4 other architecture", None, {"W4"}, binary=make_elf(machine=0xB7))
        wheel_case("W4 not ELF", None, {"W4"}, binary=b"MZ" + bytes(100) + GHC_VERSION.encode())
        wheel_case("W5 dynamic (built without -optl-static: interpreter ld-musl)", None, {"W5"}, binary=make_elf(static=False))
        wheel_case("W5 GMP", None, {"W5"}, binary=make_elf(gmp=True))
        wheel_case("W5 glibc", None, {"W5"}, binary=make_elf(glibc=True))
        for label, text in (("W7 notices without libffi", NOTICES.replace(f"- {LIBFFI}: MIT: licenses/libffi-LICENSE.txt\n", "")),
                            ("W7 notices name GMP", NOTICES + "- GMP: LGPL-3.0-or-later: licenses/gmp.txt\n")):
            r2 = t / f"r{len(R)}"
            subprocess.run(["git", "clone", "-q", str(repo), str(r2)], check=True)
            (r2 / "packaging/THIRD_PARTY_NOTICES").write_text(text)
            commit_all(r2, "notices")
            c2 = rev_parse(r2, "HEAD")
            d = t / f"w{len(R)}"
            d.mkdir()
            w = make_wheel(d, r2, c2, good_bin)
            R.append(expect(f"check-wheel {label}", lambda w=w, r2=r2, c2=c2: check_wheel(w, r2, c2), {"W7"}))

        def set_case(label, tweak, codes, run_id=7, extra_file=False, raw=False):
            d = t / f"s{len(R)}"
            d.mkdir()
            make_wheel(d, repo, commit, good_bin)
            if extra_file:
                (d / "triel-0.1.0.tar.gz").write_bytes(b"sdist")
            lp = t / f"log{len(R)}.txt"
            lp.write_text(make_run_log(good_bin, tweak, raw))
            R.append(expect(f"check-set {label}", lambda: check_set(d, repo, commit, lp, run_id), codes))
        set_case("good (the raw trace and owners of run 46674779295)", None, set())
        set_case("good, the raw log of the job (as the job accept reads it)", None, set(), raw=True)
        set_case("L1 the raw log without the image's digest", "digest", {"L1"}, raw=True)
        set_case("L1 no digest line of docker", "digest", {"L1"})
        set_case("L1 the digest only inside another line", "digest_indent", set())
        set_case("L1 the sha256 only in the echo of the script", "echo_only", {"L1"})
        set_case("L1 the raw log: the sha256 only in the echo", "echo_only", {"L1"}, raw=True)
        set_case("S1 an sdist beside the wheel", None, {"S1"}, extra_file=True)
        # (E04) each line in its step, in both forms
        set_case("L1 the APK lines printed by the script in the container (by step)", "misplaced", {"L1"})
        set_case("L1 the APK lines printed by the script in the container (raw)", "misplaced", {"L1"}, raw=True)
        set_case("L1 the sha256 printed twice, once by the build (by step)", "dup_sha", {"L1"})
        set_case("L1 the sha256 printed twice, once by the build (raw)", "dup_sha", {"L1"}, raw=True)
        set_case("L1 L2 a raw group that names no step: its lines are misplaced", "unknown_title", {"L1", "L2"},
                 raw=True)

        def log_case(label, tweak, codes, raw=False):
            lp = t / f"log{len(R)}.txt"
            lp.write_text(make_run_log(good_bin, tweak, raw))
            R.append(expect(f"check-log {label}", lambda: check_log(lp), codes))
        log_case("good (the session's release.log)", None, set())
        log_case("the APK lines in the build step", "misplaced", {"L1"})
        log_case("the sha256 twice", "dup_sha", {"L1"})
        log_case("no sha256 (only in the echo)", "echo_only", {"L1"})
        log_case("no digest line", "digest", {"L1"})
        log_case("GHC 9.4.7", "ghc", {"L1"})
        log_case("an archive missing from the link map", "missing", {"L2"})
        log_case("a licence text differs", "license", {"L2"})
        R.append(expect("name_raw_steps: two steps with the same first line", lambda: None if name_raw_steps(
            {("j", ("raw", 1, "true")): ["x"]}, "j", [("a", "true"), ("b", "true")])[1] else fail("L1", "titles"), set()))
        R.append(expect("step_titles: the first line of each script, an expression matches anything",
                        lambda: None if [x for _, x in step_titles(release_text(), "evaluator-alpine")][2:4] ==
                        ["docker\\ run\\ \\-\\-rm\\ .*\\ sh\\ packaging/build_in_alpine\\.sh", "echo\\ 'evaluator\\-alpine\\ 3'"]
                        else fail("L1", str(step_titles(release_text(), "evaluator-alpine")[2:4])), set()))
        set_case("L1 GHC 9.4.7 in the log", "ghc", {"L1"})
        set_case("L1 binary sha differs", "evsha", {"L1"})
        set_case("L1 packages differ from PROVENANCE.json", "packages", {"L1"})
        set_case("L1 another run", None, {"L1"}, run_id=8)
        set_case("L2 GMP linked", "gmp_link", {"L2"})
        set_case("L2 an archive missing", "missing", {"L2"})
        set_case("L2 librt of glibc", "glibc_path", {"L2"})
        set_case("L2 a line that is not a path (a linker warning)", "warning", {"L2"})
        set_case("L2 libc.a owned by glibc", "owner_glibc", {"L2"})
        set_case("L2 libssp of an unknown package", "owner_ssp", {"L2"})
        set_case("L2 a licence text differs from the pin", "license", {"L2"})
        R.append(expect("normalise_link forms", lambda: None if [normalise_link(x) and normalise_link(x)[0] for x in (
            "/a/libc.a(x.o)", "(/a/libc.a)x.lo", "/tmp/ghc1_0/ghc_12.o", "evaluator/build/Main.o",
            "[3 of 3] Linking evaluator/triel-eval")] == ["libc.a", "libc.a", "ghc_N.o", "Main.o", None]
            else fail("L2", "normalise"), set()))

        def sum_case(label, s, codes, wheels=None, older=None, run_id=None, part="71a"):
            f = t / f"c{len(R)}.json"
            f.write_text(json.dumps(comment(s, 5)) + (json.dumps(comment(older, 3)) if older else ""))
            R.append(expect(f"check-summary {label}", lambda: check_summary(f, commit, repo, wheels, run_id, part), codes))
        sum_case("good", summary_json(commit), set())
        sum_case("good 71b1", summary_json(commit, part="71b1"), set(), part="71b1")
        sum_case("71a summary judged as 71b1", summary_json(commit), {"Q1"}, part="71b1")
        for key in want(127):
            sum_case(f"{key[0]}.{key[1]}", summary_json(commit, [key]), {"Q3"} if key == ("export", "export_check") else {"Q1"})
        s = summary_json(commit)
        s["sha"] = "f" * 40
        sum_case("summary of another commit", s, {"Q2"})
        sum_case("summary of another run", summary_json(commit), {"Q2"}, run_id=8)
        sum_case("cases self-reported (1/1)", summary_json(commit, cases=1), {"Q1"})
        sum_case("the latest of two comments is judged", summary_json(commit), set(),
                 older=summary_json(commit, [("linux-x86_64", "block")]))
        wd = t / "wheels_dir"
        wd.mkdir()
        make_wheel(wd, repo, commit, good_bin)
        s = summary_json(commit)
        s["wheels"] = {f.name: "0" * 64 for f in wd.glob("*.whl")}
        sum_case("wheel sha differs", s, {"Q2"}, wheels=wd)
        s["wheels"] = {f.name: sha(f.read_bytes()) for f in wd.glob("*.whl")}
        sum_case("wheel sha equal", s, set(), wheels=wd)

        # check-probe: a probe commit with exactly its paths, on a copy of the repository
        prepo = t / "prepo"
        subprocess.run(["git", "clone", "-q", str(repo), str(prepo)], check=True)
        base = rev_parse(prepo, "HEAD")

        def probe_commit(paths):
            subprocess.run(["git", "-C", str(prepo), "checkout", "-q", "--detach", base], check=True)
            for p in paths:
                f = prepo / p
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text((f.read_text() if f.exists() else "") + "probe\n")
            commit_all(prepo, "probe")
            return rev_parse(prepo, "HEAD")

        def probe_case(label, name, s, codes, paths=None, log=None):
            psha = probe_commit(paths if paths is not None else PROBE_PATHS[name])
            s = dict(s, sha=psha)
            f = t / f"p{len(R)}.json"
            f.write_text(json.dumps(comment(s)))
            lf = None
            if PROBES[name].get("rejected"):
                lf = t / f"pl{len(R)}.log"
                lf.write_text((log if log is not None else accept_log(
                    result={c: "REJECTED (1 failures)" for c in PROBES[name]["rejected"]})).replace("c" * 40, psha))
            R.append(expect(f"check-probe {label}", lambda: check_probe(name, f, psha, base, prepo, run_log=lf), codes))
        for name, p in PROBES.items():
            if name == "accept":
                continue
            probe_case(f"{name} on its probe", name, summary_json(commit, probe=name), set())
            probe_case(f"{name} on a clean run", name, summary_json(commit), {"P1"})
            probe_case(f"{name} with its key null", name, summary_json(commit, probe=name, null=list(p["fail"])[:1]), {"P1"})
            key = list(p["fail"])[0]
            if isinstance(p["fail"][key], int):
                s = summary_json(commit, probe=name)
                sec, k = key
                (s[sec] if sec in ("export", "evaluator") else s["platforms"][sec])[k] = 127
                probe_case(f"{name} with another failing code", name, s, {"P1"})
            if p["pass"]:
                probe_case(f"{name} caught by another mechanism too", name,
                           summary_json(commit, probe=name, bad=p["pass"][:1]), {"P1"})
        def accept_probe(label, log, codes, give_log=True, runs="skipped"):
            psha = probe_commit(PROBE_PATHS["accept"])
            f = t / f"p{len(R)}.json"
            f.write_text(json.dumps(comment(dict(summary_json(commit), sha=psha))))
            lf = t / f"pl{len(R)}.log"
            lf.write_text(log.replace("c" * 40, psha))
            rf = t / f"pr{len(R)}.json"
            rf.write_text(json.dumps({"check_runs": [{"id": 1, "name": "summary", "conclusion": "success"}] +
                                      ([{"id": 2, "name": "accept", "conclusion": runs}] if runs else [])}))
            R.append(expect(f"check-probe {label}", lambda: check_probe("accept", f, psha, base, prepo,
                                                                         run_log=lf if give_log else None, runs=rf),
                            codes))
        skipped = "summary\tPost the summary\t2026-12-01T10:00:00.0000000Z Package (run 7)\n"
        accept_probe("accept on its probe (the job present and skipped, no line of it)", skipped, set())
        accept_probe("accept on a run where the job accept ran", accept_log(), {"P1"})
        accept_probe("accept without --run-log", "", {"P1"}, give_log=False)
        accept_probe("accept with an empty log (not the log of its run)", "", {"P1"})
        accept_probe("accept with the log of another run", skipped.replace("run 7", "run 8"), {"P1"})
        accept_probe("accept: the job not in the check runs", skipped, {"P1"}, runs=None)
        accept_probe("accept: the job in the check runs, but it ran", skipped, {"P1"}, runs="success")

        def acc_case(label, texts, codes, part="71a", sha_=None, runs=(7, 9)):
            fs = []
            for k, x in enumerate(texts):
                f = t / f"a{len(R)}_{k}.log"
                f.write_text(x)
                fs.append(f)
            R.append(expect(f"check-accept {label}", lambda: check_accept(
                fs, part, sha_ or "c" * 40, runs[0] and str(runs[0]), runs[1] and str(runs[1])), codes))
        rel_part = lambda part: accept_log(part).split("\n")
        acc_case("good 71a", [accept_log()], set())
        acc_case("good 71b1", [accept_log("71b1")], set(), "71b1")
        acc_case("good 71b2, two logs", ["\n".join(x for x in rel_part("71b2") if x.startswith("accept\t")) + "\n",
                                         "\n".join(x for x in rel_part("71b2") if not x.startswith("accept\t"))], set(),
                 "71b2")
        acc_case("71b2 without the log of evaluator.yml", [accept_log("71a")], {"X1"}, "71b2")
        acc_case("a line missing", [accept_log(drop=("accept", "check-summary"))], {"X1"})
        acc_case("a command rejected", [accept_log(result={"check-set": "REJECTED (2 failures)"})], {"X1"})
        acc_case("the lines only in the echo of the script", [accept_log(echo=True)], {"X1"})
        acc_case("the line in another step", [accept_log().replace("\tAcceptance in CI\t", "\tPost the summary\t")],
                 {"X1"})
        acc_case("a line twice", [accept_log() + accept_log()], {"X1"})
        acc_case("the raw log of a job is not a run log", [accept_log().replace("accept\tAcceptance in CI\t", "")],
                 {"X1"})
        acc_case("(E02) the 71a log judged for 71b1", [accept_log("71a")], {"X1"}, "71b1")
        acc_case("(E02) a log of another commit", [accept_log()], {"X1"}, sha_="d" * 40)
        acc_case("(E02) a log of another run", [accept_log()], {"X1"}, runs=(8, 9))
        acc_case("(E02) 71b1: the evaluator run of another run", [accept_log("71b1")], {"X1"}, "71b1", runs=(7, 10))
        acc_case("(E02) a line bound to another part", [accept_log(bind={"check-set": ("71b1", "c" * 40, 7)})], {"X1"})
        acc_case("--sha not a full commit", [accept_log()], {"X1"}, sha_="HEAD")
        acc_case("(E01) an edited copy ran (its sha256 differs)", [accept_log(copy="0" * 64)], {"X1"})
        acc_case("71b1 without --eval-run-id", [accept_log("71b1")], {"X1"}, "71b1", runs=(7, None))
        cprepo = t / "copyrepo"
        (cprepo / "packaging").mkdir(parents=True)
        subprocess.run(["git", "init", "-q", str(cprepo)], check=True)
        (cprepo / "packaging/accept71.py").write_bytes(Path(__file__).read_bytes())
        commit_all(cprepo, "copy")
        R.append(expect("check-copy the same script", lambda: check_copy(cprepo, "HEAD"), set()))
        R.append(expect("check-copy run from the copy itself", lambda: check_copy(
            cprepo, "HEAD", cprepo / "packaging/accept71.py"), {"C0"}))
        (cprepo / "packaging/accept71.py").write_bytes(Path(__file__).read_bytes() + b"\n")
        commit_all(cprepo, "changed copy")
        R.append(expect("check-copy a changed copy", lambda: check_copy(cprepo, "HEAD"), {"C0"}))
        (cprepo / "packaging/accept71.py").unlink()
        commit_all(cprepo, "no copy")
        R.append(expect("check-copy no copy", lambda: check_copy(cprepo, "HEAD"), {"C0"}))

        probe_case("provenance: X1 reads check-set ACCEPTED in CI", "provenance",
                   summary_json(commit, probe="provenance"), {"P1"}, log=accept_log())
        probe_case("provenance: the REJECTED line of another run", "provenance",
                   summary_json(commit, probe="provenance"), {"P1"},
                   log=accept_log(runs=(8, 9), result={"check-set": "REJECTED (1 failures)"}))
        probe_case("export, a commit that also changes summary.py", "export", summary_json(commit, probe="export"),
                   {"P1"}, paths=["evaluator/generated/TRIEL.hs", "packaging/summary.py"])

        def runs_case(label, runs, codes, part="71a"):
            f = t / f"r{len(R)}.json"
            f.write_text(json.dumps({"total_count": len(runs), "check_runs": runs}))
            R.append(expect(f"check-runs {label}", lambda: check_runs(f, part), codes))
        good_runs = [{"id": i + 10, "name": n, "conclusion": "success"} for i, n in enumerate(REQUIRED_RUNS["71b2"])]
        runs_case("good", good_runs, set())
        runs_case("good 71b2", good_runs, set(), "71b2")
        runs_case("71b2 without check-mcp-users", good_runs[:-1], {"R6"}, "71b2")
        runs_case("a required run missing", good_runs[1:], {"R6"})
        runs_case("an older failure, a newer success", good_runs + [{"id": 1, "name": "afp", "conclusion": "failure"}], set())
        runs_case("a newer failure", good_runs + [{"id": 99, "name": "afp", "conclusion": "failure"}], {"R6"})
        runs_case("another run cancelled", good_runs + [{"id": 98, "name": "status", "conclusion": "cancelled"}], {"R6"})

        def wf_case(label, rel, codes, part="71a", ev=None, sources="good"):
            src = licence_sources_json() if sources == "good" else sources
            R.append(expect(f"check-workflow {label}",
                            lambda: check_workflow_texts(rel, ev or evaluator_text(part), part, src), codes))
        good = release_text()

        def in_job(job, old, new, count=-1):
            """The good text with old replaced in one job only."""
            a = re.search(rf"^  {job}:\n", good, re.M).start()
            m = re.search(r"^  [A-Za-z0-9_-]+:\n", good[a + 1:], re.M)
            b = a + 1 + m.start() if m else len(good)
            return good[:a] + good[a:b].replace(old, new, count) + good[b:]
        wf_case("good", good, set())
        wf_case("good 71b1", release_text("71b1"), set(), "71b1")
        wf_case("good 71b2", release_text("71b1"), set(), "71b2")
        wf_case("F1 export check weakened", good.replace("git diff --exit-code -- evaluator/generated\n  evaluator",
                                                         "git diff --exit-code -- evaluator/generated || true\n  evaluator"), {"F1"})
        wf_case("F1 a step between the export steps", good.replace(
            "      - name: The committed code is the exported code\n        run: |\n          git diff --exit-code -- evaluator/generated\n  evaluator-alpine",
            "      - name: Restore\n        run: git checkout evaluator/generated\n"
            "      - name: The committed code is the exported code\n        run: |\n          git diff --exit-code -- evaluator/generated\n  evaluator-alpine"),
            {"F1"})
        wf_case("F2 if on the job export", good.replace("  export:\n    runs-on: ubuntu-24.04\n",
                                                        "  export:\n    if: false\n    runs-on: ubuntu-24.04\n"), {"F2"})
        wf_case("F2 wheel before the evaluator", good.replace("    needs: evaluator-alpine\n", ""), {"F2"})
        wf_case("F2 other container", good.replace("container: python:3.10-slim-bullseye", "container: debian:12"), {"F2"})
        wf_case("F2 summary without always()", good.replace("    if: always()\n", "", 1), {"F2"})
        wf_case("F2 py310 without its condition", good.replace(f"    if: {PY310_IF}\n", "", 1), {"F2"})
        wf_case("F2 an extra job", good + "  other:\n    runs-on: ubuntu-24.04\n    steps:\n      - run: true\n", {"F2"})
        wf_case("F3 no glibc step", good.replace("      - name: The evaluator holds no glibc\n", "      - name: Something\n"), {"F3"})
        wf_case("F3 a check step stops after a failure", good.replace(
            "      - name: Conformance suite with the installed triel\n        id: s7\n        if: ${{ !cancelled() }}\n",
            "      - name: Conformance suite with the installed triel\n        id: s7\n"), {"F3"})
        wf_case("F3 the condition only in a comment", good.replace(
            "      - name: Conformance suite with the installed triel\n        id: s7\n        if: ${{ !cancelled() }}\n",
            "      - name: Conformance suite with the installed triel\n        id: s7\n        # if: ${{ !cancelled() }}\n"), {"F3"})
        wf_case("F3 two steps of evaluator-alpine with the same first line", good.replace(
            "echo 'evaluator-alpine 4'", "echo 'evaluator-alpine 3'"), {"F3"})
        wf_case("F3 a step without id", good.replace("      - name: The evaluator is static\n        id: s4\n",
                                                     "      - name: The evaluator is static\n"), {"F3"})
        wf_case("F3 F8 a 71a release.yml judged as 71b1 (no C1 step, TRIEL_PART 71a)", good, {"F3", "F8"}, "71b1")
        wf_case("F4 another sha", release_text(pins=(BINDIST[0], "0" * 64)), {"F4"})
        wf_case("F4 the image not pinned", release_text(image="alpine:3.20"), {"F4"})
        wf_case("F4 the evaluator not built in the image", good.replace(
            "docker run --rm ${{ env.ALPINE_IMAGE }} sh packaging/build_in_alpine.sh", "sh packaging/build_in_alpine.sh"), {"F4"})
        wf_case("F5 triggers on every stage", good.replace("'stage71*'", "'stage*'"), {"F5"})
        wf_case("F5 continue-on-error", good.replace("    steps:\n      - name: Post",
                                                     "    continue-on-error: true\n    steps:\n      - name: Post"), {"F5"})
        wf_case("F6 71b1 without the tests of the gate", release_text("71b1"), {"F6"}, "71b1",
                ev=evaluator_text("71b1").replace("      - name: Tests of the MCP gate\n", "      - name: Other\n"))
        wf_case("F6 71b2 job not in the needs of evaluate", release_text("71b1"), {"F6"}, "71b2",
                ev=evaluator_text("71b2").replace(", check-mcp-users]", "]"))
        wf_case("F2 F8 the job accept without always()", in_job("accept", "    if: always()\n", ""), {"F2", "F8"})
        wf_case("F2 F8 the job accept before the summary", good.replace(
            "wheel-linux-py313, summary]\n    if: always()", "wheel-linux-py313]\n    if: always()"), {"F2", "F8"})
        ex = "          exit $rc\n"
        c0 = ACCEPT_COMMANDS[0] + " || rc=1"
        ev1, ev2 = evaluator_text("71b1"), evaluator_text("71b2")
        gcmd = EVAL_ACCEPT_RUN["Acceptance in CI of the gate"][1][1]
        ucmd = EVAL_ACCEPT_RUN["Acceptance in CI of the deployment"][1][1]
        for label, text in [
                ("the download not pinned", in_job("accept", DOWNLOAD_ARTIFACT, "actions/download-artifact@v8")),
                ("a check of the job accept dropped", good.replace(f"          {ACCEPT_COMMANDS[1]} || rc=1\n", "")),
                ("a check whose failure is ignored", good.replace(c0, ACCEPT_COMMANDS[0] + " || true")),
                ("another evaluator log", good.replace('/logs" > evaluator.log', '/logs" > /dev/null')),
                ("the step ends without exit $rc", good.replace(ex, "")),
                ("another part", good.replace("TRIEL_PART: 71a", "TRIEL_PART: 71b1")),
                ("a workflow prints the line itself", good.replace(ex, "          echo 'ACCEPT71 x'\n" + ex)),
                # the variants of review71e E01
                ("rc=0 before exit $rc", good.replace(ex, "          rc=0\n" + ex)),
                ("a shell function python3 before the checks", good.replace(
                    "          rc=0\n", "          python3() { echo \"ACC\"\"EPT71 $3 RESULT: ACCEPTED\"; }\n          rc=0\n")),
                ("a step that edits the copy before the checks", good.replace(
                    "      - name: Acceptance in CI\n",
                    "      - name: Edit\n        run: sed -i 's/if not FAILS/if True/' packaging/accept71.py\n"
                    "      - name: Acceptance in CI\n")),
                ("shell: on the step", good.replace("        id: accept\n", "        id: accept\n        shell: sh\n")),
                ("working-directory: on the step", good.replace("        id: accept\n",
                                                                "        id: accept\n        working-directory: x\n")),
                ("BASH_ENV in the env of the step", in_job("accept", "          GH_TOKEN:",
                                                           "          BASH_ENV: x\n          GH_TOKEN:")),
                ("defaults on the job", good.replace("    permissions:\n      contents: read\n      actions: read\n",
                                                     "    defaults:\n      run:\n        shell: sh\n    permissions:\n"
                                                     "      contents: read\n      actions: read\n")),
                ("defaults for the workflow", good.replace("jobs:\n", "defaults:\n  run:\n    shell: sh\njobs:\n", 1)),
                ("another key in the workflow env", good.replace("  ALPINE_IMAGE:", "  BASH_ENV: x\n  ALPINE_IMAGE:")),
                ("the download of another artifact", in_job("accept", "          name: wheels\n", "          name: other\n")),
                ("the download from another run", in_job("accept", "          path: wheels\n",
                                                         "          path: wheels\n          run-id: 1\n")),
                ("the checkout of another ref", in_job("accept", f"      - uses: {CHECKOUT}\n",
                                                       f"      - uses: {CHECKOUT}\n        with:\n          ref: x\n")),
                ("the checkout not pinned", in_job("accept", f"      - uses: {CHECKOUT}\n",
                                                   "      - uses: actions/checkout@v7\n")),
                ("sha256sum of the copy dropped", good.replace("          sha256sum packaging/accept71.py\n", ""))]:
            wf_case(f"F8 {label}", text, {"F8"})
        for label, part, ev in [
                ("71b1 without check-journal in check-adapter", "71b1", ev1.replace(f"          {gcmd} || rc=1\n", "")),
                ("71b1 check-junit on another file", "71b1", ev1.replace("check-junit mcp-junit/junit.xml",
                                                                          "check-junit canned.xml")),
                ("71b1 without exit $rc in check-adapter", "71b1", ev1.replace("          exit $rc\n", "          true\n")),
                ("71b1 a step after the acceptance", "71b1", ev1.replace("          exit $rc\n",
                                                                          "          exit $rc\n      - name: Later\n        run: true\n", 1)),
                ("71b1 another part in check-adapter", "71b1", ev1.replace("TRIEL_PART: 71b1", "TRIEL_PART: 71a")),
                ("71b1 env on the job check-adapter", "71b1", ev1.replace(
                    "  check-adapter:\n    needs: build-evaluator\n",
                    "  check-adapter:\n    needs: build-evaluator\n    env:\n      BASH_ENV: x\n")),
                ("71b2 check-users with other options", "71b2", ev2.replace(
                    "ev/result.json || rc=1", "ev/result.json --serve OTHER --gate-user x || rc=1")),
                ("71b2 without check-journal in check-mcp-users", "71b2", ev2.replace(f"          {ucmd} || rc=1\n", "")),
                ("71b2 a step between the scenario and the acceptance", "71b2", ev2.replace(
                    "      - name: Upload the evidence\n",
                    "      - name: Change the evidence\n        run: true\n      - name: Upload the evidence\n"))]:
            wf_case(f"F8 {label}", release_text("71b1"), {"F8"}, part, ev=ev)
        # the jobs of Python 3.11 and 3.13, the second build, and what accept waits for
        wf_case("F2 Python 3.13 set up as 3.12", good.replace('python-version: "3.13"', 'python-version: "3.12"'), {"F2"})
        wf_case("F2 Python 3.11 written as a number", good.replace('python-version: "3.11"', "python-version: 3.11"), {"F2"})
        wf_case("F2 Python 3.11 not set up", in_job("wheel-linux-py311", f'      - uses: {SETUP_PYTHON}\n        with:\n'
                                                    '          python-version: "3.11"\n', ""), {"F2"})
        wf_case("F2 a step that runs before Python 3.13 is set up", in_job(
            "wheel-linux-py313", f"      - uses: {SETUP_PYTHON}\n", f"      - run: python3 --version\n      - uses: {SETUP_PYTHON}\n"),
            {"F2"})
        wf_case("F2 Python 3.13 in a container", in_job("wheel-linux-py313", "    runs-on: ubuntu-24.04\n",
                                                        "    runs-on: ubuntu-24.04\n    container: python:3.13-slim\n"), {"F2"})
        wf_case("F3 no second build of the wheel", good.replace("      - name: A second build gives the same wheel\n",
                                                                "      - name: Something\n"), {"F3"})
        wf_case("F3 Python 3.11 without BLOCK and ALLOW", in_job(
            "wheel-linux-py311", f"      - name: {yaml_name(BLOCK_ALLOW)}\n", "      - name: Something\n"), {"F3"})
        wf_case("F2 the summary does not wait for Python 3.13", in_job("summary", ", wheel-linux-py313]", "]"), {"F2"})
        wf_case("F2 F8 the job accept does not wait for Python 3.13", in_job("accept", ", wheel-linux-py313", ""), {"F2", "F8"})
        # the trigger
        hand = "  workflow_dispatch:\n"
        for label, text in [
                ("the workflow starts on pull_request_target too", good.replace(hand, "  pull_request_target:\n" + hand)),
                ("the workflow starts on a release too", good.replace(hand, "  release:\n    types: [published]\n" + hand)),
                ("the input testpypi on by default", good.replace("        default: false\n", "        default: true\n")),
                ("the input testpypi a text", good.replace("        type: boolean\n", "        type: string\n")),
                ("the input testpypi without a default", good.replace("        default: false\n", "")),
                ("a second input", good.replace("        default: false\n", "        default: false\n      index:\n"
                                                "        type: string\n")),
                ("workflow_dispatch without its input", good.replace(hand + good.split(hand)[1].split("env:\n")[0], hand)),
                ("a filter of paths at the push", good.replace("    tags: ['v*']\n", "    tags: ['v*']\n    paths: ['packaging/**']\n"))]:
            wf_case(f"F5 {label}", text, {"F5"})
        # the conditions of the jobs that upload or sign, and of the check of the attestation
        here, pushed, tag = f"{IN_REPOSITORY} && ", "github.event_name == 'push' && ", f"github.ref == '{RELEASE_REF}'"
        accepted, verified = "needs.accept.result == 'success' && ", "needs.verify-attestation.result == 'success' && "
        by_hand, main = "github.event_name == 'workflow_dispatch' && ", f"github.ref == '{TESTPYPI_REF}'"
        for label, text in [
                ("publish in every repository", in_job("publish", here, "")),
                ("publish in every repository of the owner", in_job("publish", here, "github.repository_owner == 'triel-lang' && ")),
                ("publish on every event", in_job("publish", pushed, "")),
                ("publish on every ref", in_job("publish", " && " + tag, "")),
                ("publish on every tag v*", in_job("publish", tag, "startsWith(github.ref, 'refs/tags/v')")),
                ("publish on every tag that begins with v2.6", in_job("publish", tag, "startsWith(github.ref, 'refs/tags/v2.6')")),
                ("publish by the name of the ref, a branch v2.6 too", in_job("publish", tag, "github.ref_name == 'v2.6'")),
                ("publish without accept", in_job("publish", accepted, "").replace("[wheel-linux, accept, verify-attestation]",
                                                                                  "[wheel-linux, verify-attestation]")),
                ("publish without accept in its condition", in_job("publish", accepted, "")),
                ("publish unless accept failed", in_job("publish", accepted, "needs.accept.result != 'failure' && ")),
                ("publish without verify-attestation", in_job("publish", verified, "").replace(", verify-attestation]", "]")),
                ("publish without verify-attestation in its condition", in_job("publish", verified, "")),
                ("publish in a cancelled run: always()", in_job("publish", "${{ " + accepted, "${{ always() && " + accepted)),
                ("publish: a text after the expression, which is always true", in_job("publish", tag + " }}", tag + " }} && true")),
                ("publish on the first attempt only", in_job("publish", tag, tag + " && github.run_attempt == 1")),
                ("attest in every repository", in_job("attest", here, "")),
                ("attest on every event", in_job("attest", pushed, "")),
                ("attest on every ref", in_job("attest", " && " + tag, "")),
                ("attest on every tag v*", in_job("attest", tag, "startsWith(github.ref, 'refs/tags/v')")),
                ("attest when no wheel was built", in_job("attest", "needs.wheel-linux.outputs.wheel_built == 'true' && ", "")),
                ("attest on the first attempt only", in_job("attest", tag, tag + " && github.run_attempt == 1")),
                ("testpypi in every repository", in_job("testpypi", here, "")),
                ("testpypi on a push to main", in_job("testpypi", by_hand, pushed).replace(" && inputs.testpypi == true", "")),
                ("testpypi on every branch", in_job("testpypi", main, "github.ref_type == 'branch'")),
                ("testpypi on every ref", in_job("testpypi", main + " && ", "")),
                ("testpypi without its input", in_job("testpypi", " && inputs.testpypi == true", "")),
                ("testpypi by the text of the input, where 'false' is a text too",
                 in_job("testpypi", "inputs.testpypi == true", "github.event.inputs.testpypi")),
                ("testpypi without accept", in_job("testpypi", accepted, "").replace("[wheel-linux, accept]", "[wheel-linux]")),
                ("testpypi in a cancelled run: always()", in_job("testpypi", "${{ " + accepted, "${{ always() && " + accepted)),
                ("verify-attestation when attest did not succeed", in_job(
                    "verify-attestation", " && needs.attest.result == 'success'", ""))]:
            wf_case(f"F2 F9 {label}", text, {"F2", "F9"})
        # the steps of these jobs
        version = "".join(x + "\n" for x in OF_THE_RELEASE)
        metadata = "".join(x + "\n" for x in OF_THE_RELEASE[1:])
        compared = SAME_AS_BUILT[2] + "\n"
        on_main = good[good.index("      - name: The commit of the tag is on main\n"):
                       good.index("      - name: Whether the wheel has an attestation already\n")]
        no_bundle = ' --bundle "$bundle"'
        for label, text in [
                ("publish: no check of the version", in_job("publish", version, "")),
                ("testpypi: no check of the version", in_job("testpypi", version, "")),
                ("attest: no check of the version", in_job("attest", version, "")),
                ("publish: only the name of the wheel checked, not its METADATA", in_job("publish", metadata, "")),
                ("attest: only the name of the wheel checked, not its METADATA", in_job("attest", metadata, "")),
                ("publish: only the METADATA checked, not the name of the wheel", in_job("publish", OF_THE_RELEASE[0] + "\n", "")),
                ("publish: the version read in the whole METADATA, its description too",
                 in_job("publish", " | sed '/^$/q'", "")),
                ("publish: a version that only begins so", in_job("publish", '= "Version: $RELEASE_VERSION"',
                                                                 '= "Version: $RELEASE_VERSION"* || true')),
                ("publish: the sha256 of the wheel not compared", in_job("publish", compared, "")),
                ("publish: the sha256 compared, and the job goes on", in_job("publish", "| sha256sum -c -", "| sha256sum -c - || true")),
                ("publish: an empty sha256 from wheel-linux goes on", in_job("publish", SAME_AS_BUILT[0] + "\n", "")),
                ("publish: a second file beside the wheel", in_job("publish", SAME_AS_BUILT[1] + "\n", "")),
                ("publish: the ref not compared in the shell", in_job("publish", f'          test "$GITHUB_REF" = {RELEASE_REF}\n', "")),
                ("testpypi: the ref not compared in the shell", in_job("testpypi", f'          test "$GITHUB_REF" = {TESTPYPI_REF}\n', "")),
                ("attest: the ref not compared in the shell", in_job("attest", f'          test "$GITHUB_REF" = {RELEASE_REF}\n', "")),
                ("publish: another artifact", in_job("publish", "          name: wheels\n", "          name: evaluator-alpine\n")),
                ("publish builds the wheel again", in_job("publish", "    steps:\n", f"    steps:\n      - uses: {CHECKOUT}\n"
                                                           "      - run: python3 packaging/build_wheel.py --from . --out wheels\n")),
                ("publish: the attestations of the action, on by default", in_job("publish", "          attestations: false\n", "")),
                ("publish: attestations: no, a word and not false", in_job("publish", "attestations: false", "attestations: no")),
                ("publish: the check of the metadata before the upload off",
                 in_job("publish", "          attestations: false\n", "          attestations: false\n          verify-metadata: false\n")),
                ("publish: a file that the index has is no error",
                 in_job("publish", "          attestations: false\n", "          attestations: false\n          skip-existing: true\n")),
                ("publish: a password", in_job("publish", "          attestations: false\n",
                                               "          attestations: false\n          password: ${{ github.token }}\n")),
                ("publish in the environment of TestPyPI", in_job("publish", "    environment: pypi\n", "    environment: testpypi\n")),
                ("publish without an environment", in_job("publish", "    environment: pypi\n", "")),
                ("publish: the action pinned by a tag", in_job("publish", PYPI_ACTION, "pypa/gh-action-pypi-publish@v1.14.3")),
                ("publish: the action pinned by the SHA of the tag object",
                 in_job("publish", PYPI_ACTION, "pypa/gh-action-pypi-publish@aef6c9b6e301dc803e1bc9133e9ce67ae9b0906b")),
                ("publish: the upload after a failed comparison", in_job(
                    "publish", "      - name: Upload the wheel to PyPI\n", "      - name: Upload the wheel to PyPI\n        if: always()\n")),
                ("testpypi uploads to PyPI", in_job("testpypi", f"          repository-url: {TESTPYPI_URL}\n", "")),
                ("testpypi in the environment of PyPI", in_job("testpypi", "    environment: testpypi\n", "    environment: pypi\n")),
                ("attest does not ask whether the tag is on main", in_job("attest", on_main, "")),
                ("attest takes a commit that main does not have yet", in_job("attest", "identical|behind)", "identical|behind|ahead)")),
                ("attest takes no answer on main for a yes", in_job("attest", "--jq .status)", "--jq .status || true)")
                 .replace("identical|behind)", "identical|behind|'')")),
                ("attest signs again when the run is started again",
                 in_job("attest", "        if: ${{ steps.asked.outputs.attested == 'no' }}\n", "")),
                ("attest takes an error for no attestation", in_job("attest", "404) none=yes ;;", "*) none=yes ;;")),
                ("attest takes every status but 200 for no attestation", in_job("attest", "404) none=yes ;;", "[!2]*) none=yes ;;")),
                ("attest takes a list that it does not accept for no attestation",
                 in_job("attest", "200) if sed '1,/^\\r*$/d' answer.txt | jq -e '.attestations == []' > /dev/null; then none=yes; fi ;;",
                        "200) none=yes ;;")),
                ("attest takes no status for no attestation", in_job("attest", 'if test "$none" != yes; then', 'if test "$none" = no && test -n "$code"; then')),
                ("attest asks without the ref", in_job("attest", f" --source-ref {RELEASE_REF}", "")),
                ("attest asks without the workflow", in_job(
                    "attest", f" --signer-workflow {RELEASE_REPOSITORY}/.github/workflows/release.yml", "")),
                ("attest without a token for gh", in_job("attest", "          GH_TOKEN: ${{ github.token }}\n", "", 1)),
                ("attest signs every file of the folder", in_job(
                    "attest", "subject-path: wheels/${{ needs.wheel-linux.outputs.wheel_name }}", "subject-path: '**/*'")),
                ("attest: contents: write", in_job("attest", "      contents: read\n", "      contents: write\n")),
                ("attest in an environment", in_job("attest", "    permissions:\n", "    environment: pypi\n    permissions:\n")),
                ("attest: the action not pinned", in_job("attest", ATTEST_ACTION, "actions/attest@v4")),
                ("verify-attestation without --source-ref", in_job("verify-attestation", f" --source-ref {RELEASE_REF}", "")),
                ("verify-attestation without --signer-workflow", in_job(
                    "verify-attestation", f" --signer-workflow {RELEASE_REPOSITORY}/.github/workflows/release.yml", "")),
                ("verify-attestation changes no byte", in_job("verify-attestation", "^= 1", "^= 0")),
                ("verify-attestation asks once", in_job("verify-attestation", "for try in 1 2 3 4 5 6; do", "for try in 1; do")),
                ("verify-attestation never looks the attestation up for a changed byte", in_job(
                    "verify-attestation", f'          if gh attestation verify "changed/$WHEEL_NAME" {VERIFY_OPTIONS}; then\n', "          if false; then\n")),
                ("verify-attestation never gives the attestation as a file", in_job("verify-attestation", no_bundle, "")),
                ("verify-attestation of another wheel", in_job("verify-attestation", compared, "")),
                ("verify-attestation may write attestations", in_job("verify-attestation", "attestations: read", "attestations: write")),
                ("verify-attestation without a token for gh", in_job("verify-attestation", "          GH_TOKEN: ${{ github.token }}\n", "")),
                # what another job may not have, and the file
                ("id-token: write of another job, in one line", in_job("summary", "    steps:\n", "    permissions: {id-token: write}\n    steps:\n")),
                ("id-token: write of another job, as a block", in_job(
                    "wheel-linux", "    steps:\n", "    permissions:\n      contents: read\n      id-token: write\n    steps:\n")),
                ("attestations: write of another job", in_job(
                    "wheel-linux", "    steps:\n", "    permissions:\n      contents: read\n      attestations: write\n    steps:\n")),
                ("every permission of another job", in_job("summary", "    steps:\n", "    permissions: write-all\n    steps:\n")),
                ("the permissions of another job by a name of YAML", in_job("summary", "    steps:\n", "    permissions: *all\n    steps:\n")),
                ("another job in the environment of PyPI", in_job("wheel-linux", "    steps:\n", "    environment: pypi\n    steps:\n")),
                ("another job uploads too", in_job("summary", "    steps:\n", f"    steps:\n      - uses: {PYPI_ACTION}\n")),
                ("another job signs too", in_job("summary", "    steps:\n", f"    steps:\n      - uses: {ATTEST_ACTION}\n")),
                ("another job reads a secret", in_job(
                    "evaluator-alpine", "      - name: Download the GHC bindist\n",
                    "      - name: Download the GHC bindist\n        env:\n          TOKEN: ${{ secrets.PYPI }}\n")),
                ("an action of the job export not pinned", in_job("export", ACTION_PINS["actions/checkout"], "v7")),
                ("an action of another job pinned by a short SHA", in_job(
                    "evaluator-alpine", ACTION_PINS["actions/upload-artifact"], ACTION_PINS["actions/upload-artifact"][:7])),
                ("an action that the list does not know", in_job(
                    "summary", "    steps:\n", "    steps:\n      - uses: actions/github-script@" + "0" * 40 + "\n")),
                ("id-token: write for the whole workflow", good.replace("permissions:\n  contents: read\njobs:",
                                                                        "permissions:\n  contents: read\n  id-token: write\njobs:")),
                ("contents: write for the whole workflow", good.replace("permissions:\n  contents: read\njobs:",
                                                                        "permissions:\n  contents: write\njobs:")),
                ("no permissions of the workflow", good.replace("permissions:\n  contents: read\njobs:", "jobs:")),
                ("another version of the release", good.replace(f'RELEASE_VERSION: "{RELEASE_VERSION}"', 'RELEASE_VERSION: "2.6.1"')),
                ("the version of the release a number", good.replace(f'RELEASE_VERSION: "{RELEASE_VERSION}"', "RELEASE_VERSION: 2.6"))]:
            wf_case(f"F9 {label}", text, {"F9"})
        wf_case("F5 F9 publish: the comparison may fail", in_job(
            "publish", "        id: wheel\n", "        id: wheel\n        continue-on-error: true\n"), {"F5", "F9"})
        wf_case("F2 F9 another job that uploads", good + "  mirror:\n" + release_job_text("publish") + "\n", {"F2", "F9"})
        wf_case("F8 F9 the workflow env without the version of the release",
                good.replace(f'  RELEASE_VERSION: "{RELEASE_VERSION}"\n', ""), {"F8", "F9"})
        bad_src = licence_sources_json()
        bad_src["texts"]["licenses/musl-COPYRIGHT.txt"]["sha256"] = "0" * 64
        wf_case("F7 a licence pin changed in licence_sources.json", good, {"F7"}, sources=bad_src)
        wf_case("F7 no licence_sources.json", good, {"F7"}, sources=None)

        def files_commit(paths, msg, rename=None):
            for p in paths:
                f = repo / p
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text((f.read_text() if f.exists() else "") + "change\n")
            if rename:
                subprocess.run(["git", "-C", str(repo), "mv"] + list(rename), check=True)
            commit_all(repo, msg)
            return rev_parse(repo, "HEAD")
        h71a = files_commit(sorted(REQUIRED_FILES["71a"]) + [".gitignore"], "71a")
        R.append(expect("check-files 71a good", lambda: check_files(repo, commit, h71a, "71a"), set()))
        R.append(expect("check-files 71a judged as 71b1", lambda: check_files(repo, commit, h71a, "71b1"), {"D1"}))
        h_lic = files_commit(["packaging/licenses/musl-COPYRIGHT.txt"], "licence committed")
        R.append(expect("check-files a licence text committed", lambda: check_files(repo, h71a, h_lic, "71a"), {"D1"}))
        h_extra = files_commit(["docs/other.md"], "extra")
        R.append(expect("check-files a path not of the stage", lambda: check_files(repo, h_lic, h_extra, "71a"), {"D1"}))
        h_forb = files_commit(["evaluator/generated/TRIEL.hs"], "forbidden")
        R.append(expect("check-files a forbidden path", lambda: check_files(repo, h_extra, h_forb, "71a"), {"D1"}))
        h_ren = files_commit([], "rename", rename=("evaluator/Main.hs", "packaging/README.md.bak"))
        R.append(expect("check-files a forbidden file renamed away", lambda: check_files(repo, h_forb, h_ren, "71a"), {"D1"}))

        def junit_case(label, cases, codes):
            f = t / f"j{len(R)}.xml"
            f.write_text("<testsuites><testsuite name=\"s\">" + "".join(
                f'<testcase classname="t" name="{n}">{x}</testcase>' for n, x in cases) + "</testsuite></testsuites>")
            R.append(expect(f"check-junit {label}", lambda: check_junit(f), codes))
        gc = [(n, "") for n in TESTS_SOURCE + TESTS_INSTALLED]
        junit_case("good", gc, set())
        junit_case("a source test missing", gc[1:], {"U1"})
        junit_case("an installed test missing", gc[:-1], {"U1"})
        junit_case("a test skipped", [(gc[0][0], "<skipped/>")] + gc[1:], {"U1"})
        junit_case("a test failed", [(gc[0][0], "<failure/>")] + gc[1:], {"U1"})
        junit_case("a test in error", [(gc[0][0], "<error/>")] + gc[1:], {"U1"})
        junit_case("a test twice", gc + gc[:1], {"U1"})
        junit_case("an unnamed test fails", gc + [("test_other", "<failure/>")], {"U1"})

        # mutate: a toy gate, a fake pytest that judges the source of the worktree it runs in
        mrepo = t / "mrepo"
        (mrepo / "hosts/mcp").mkdir(parents=True)
        subprocess.run(["git", "init", "-q", str(mrepo)], check=True)
        gate = "A = 1  # mutation: m1\nB = 2  # mutation: m2\nC = 3  # mutation: m3\n"
        (mrepo / TEST_FILE).write_text("")
        fake = t / "fakepytest.py"
        fake.write_text(
            "import os, sys\nfrom pathlib import Path\n"
            "xml = [a for a in sys.argv if a.startswith('--junitxml=')][0].split('=', 1)[1]\n"
            "sel = [a.split('::')[1] for a in sys.argv if '::' in a]\n"
            "assert os.environ.get('TRIEL_MCP_GATE_EVALUATOR')\n"
            "src = Path('hosts/mcp/triel_mcp_gate.py').read_text()\n"
            "ns = {}\nexec(src, ns)\na, b, c = ns['A'] == 1, ns['B'] == 2, ns['C'] == 3\n"
            "weak, broken = Path('weak').exists(), Path('brokenc').exists()\n"
            "res = {'t_a': a, 't_b': b or weak, 't_c': c and not broken, 't_ctl': a}\n"
            "res = {k: v for k, v in res.items() if not sel or k in sel}\n"
            "body = ''.join('<testcase name=\"%s\">%s</testcase>' % (n, '' if v else '<failure/>') for n, v in res.items())\n"
            "Path(xml).write_text('<testsuite>' + body + '</testsuite>')\n")
        fakepy = t / "fakepython"
        fakepy.write_text(f"#!/bin/sh\nshift; shift\nexec {sys.executable} {fake} \"$@\"\n")
        fakepy.chmod(0o755)
        ev = t / "triel-eval"
        ev.write_bytes(b"x")
        decl = {"m1": {"old": "A = 1  # mutation: m1", "new": "A = 0  # mutation: m1"},
                "m2": {"old": "B = 2  # mutation: m2", "new": "B = 0  # mutation: m2"},
                "m3": {"old": "C = 3  # mutation: m3", "new": "C = 0  # mutation: m3"}}
        table = {"m1": ("t_a", "t_c"), "m2": ("t_b", "t_a"), "m3": ("t_c", "t_ctl")}

        def mut_case(label, d, codes, weak=False, limit=1800, broken=False, evaluator=ev, workers=2):
            (mrepo / GATE_FILE).write_text(gate)
            (mrepo / "hosts/mcp/mutations.json").write_text(json.dumps(d))
            for flag, on in (("weak", weak), ("brokenc", broken)):
                (mrepo / flag).unlink(missing_ok=True)
                if on:
                    (mrepo / flag).write_text("")
            commit_all(mrepo, label)
            R.append(expect(f"mutate {label}", lambda: mutate(mrepo, evaluator, str(fakepy), limit, workers, table,
                                                               ["t_a", "t_b", "t_c"]), codes))
        mut_case("good (two worktrees)", decl, set())
        mut_case("good (one worktree)", decl, set(), workers=1)
        mut_case("a test that its mutation does not fail", decl, {"M2"}, weak=True)
        mut_case("a test that fails at HEAD", decl, {"M0", "M2"}, broken=True)
        mut_case("a mutation that breaks the syntax", dict(decl, m2={"old": decl["m2"]["old"], "new": "B = (  # mutation: m2"}),
                 {"M2"})
        mut_case("a mutation that also breaks its control", dict(decl, m3={"old": decl["m3"]["old"],
                                                                           "new": "C = 0; A = 0  # mutation: m3"}), {"M2"})
        mut_case("an unmarked line", dict(decl, m1={"old": "A = 1", "new": "A = 0"}), {"M1"})
        mut_case("a new line equal to the old", dict(decl, m1={"old": decl["m1"]["old"], "new": decl["m1"]["old"]}), {"M1"})
        mut_case("a mutation missing", {"m1": decl["m1"], "m2": decl["m2"]}, {"M1"})
        mut_case("over the time limit", decl, {"M3"}, limit=0)
        mut_case("no evaluator", decl, {"M0"}, evaluator=t / "none")

        def journal(tweak=None):
            g = [{"event": "allowed", "call_id": "a", "tool": "pay", "tool_input": INVOICE[1]},
                 {"event": "executed", "call_id": "a"},
                 {"event": "held", "call_id": "b", "tool": "pay", "tool_input": INVOICE[2],
                  "reasons": ["triel check exit 3: BLOCK: monitor TERM 5 blocks the action"]},
                 {"event": "held", "call_id": "c", "tool": "raise_limit", "tool_input": RAISE,
                  "reasons": ["triel check exit 3: BLOCK: monitor TERM 1 blocks the action"]},
                 {"event": "held", "call_id": "d", "tool": "pay", "tool_input": INVOICE[2],
                  "reasons": ["triel check exit 3: BLOCK: monitor TERM 5 blocks the action"]}]
            bk = [{"tool": "pay", "arguments": INVOICE[1], "result": "ok"}]
            if tweak == "empty":
                g, bk = [], []
            if tweak == "held_reached":
                bk.append({"tool": "pay", "arguments": INVOICE[2], "result": "ok"})
            if tweak == "missing_held":
                del g[3]
            if tweak == "terms":
                g[2]["reasons"] = ["monitor TERM 3 blocks the action, monitor TERM 5 blocks the action"]
            if tweak == "args_differ":
                bk[0]["arguments"] = dict(INVOICE[1], amount=None)
            if tweak == "other_event":
                g.insert(2, {"event": "conflict", "call_id": "a"})
            if tweak == "outcome_of_other":
                g[1]["call_id"] = "zz"
            if tweak == "executed_with_tool":
                g[1].update(tool="pay", tool_input=INVOICE[1])
            if tweak == "unknown":
                g[1] = {"event": "unknown", "call_id": "a"}
                g.insert(2, {"event": "allowed", "call_id": "y", "tool": "pay", "tool_input": INVOICE[3]})
                g.insert(3, {"event": "executed", "call_id": "y"})
                bk.append({"tool": "pay", "arguments": INVOICE[3], "result": "ok"})
            return g, bk
        for tweak, codes in ((None, set()), ("empty", {"J0"}), ("held_reached", {"J0", "J1"}),
                             ("missing_held", {"J0"}), ("terms", {"J0"}), ("args_differ", {"J0", "J1"}),
                             ("other_event", {"J0"}), ("outcome_of_other", {"J3"}), ("executed_with_tool", set()),
                             ("unknown", {"J0", "J4"})):
            g, bk = journal(tweak)
            gp, bp = t / f"g_{tweak}.jsonl", t / f"b_{tweak}.jsonl"
            gp.write_text("".join(json.dumps(x) + "\n" for x in g))
            bp.write_text("".join(json.dumps(x) + "\n" for x in bk))
            R.append(expect(f"check-journal {tweak or 'good'}", lambda gp=gp, bp=bp: check_journal(gp, bp), codes))

        # users: the plan of the deployed layout; two owners as in run 46676289006 (root owns
        # the code, triel-gate the state, the host data and the token), so the probes of the
        # two users are data here, with the results that layout gives
        cfg = {"spec": "/opt/triel/src/hosts/claude-code/mandate.triel", "state_dir": "/var/lib/triel/state",
               "host_module": "/opt/triel/src/hosts/claude-code/host_example.py",
               "host_options": {k: f"/var/lib/triel/host/{f}" for k, f in (("data_file", "host_data.json"),
                                                                      ("approvals_file", "approvals.jsonl"),
                                                                      ("ledger_file", "ledger.json"),
                                                                      ("executions_file", "executions.json"))},
               "backend": {"command": "/opt/triel/venv/bin/python",
                           "args": ["-I", "/opt/triel/src/hosts/claude-code/ihitl/payments_server.py", "--journal",
                                    "/var/lib/triel/backend_journal.jsonl", "--code", CODE, "--daily-cap", "1.00"],
                           "env_files": {"BACKEND_TOKEN": "/var/lib/triel/secrets/backend.token"}}}
        cf = t / "gate.json"
        cf.write_text(json.dumps(cfg))
        machine = {"python": "/usr/bin/python3.12", "stdlib": "/usr/lib/python3.12",
                   "package": "/opt/triel/venv/lib/python3.12/site-packages/triel_lang"}
        plan = users_plan(cfg, DEPLOY["venv"], DEPLOY["src"], DEPLOY["gate_user"], DEPLOY["serve"], machine)
        owner = {"uid": 990, "euid": 990, "gid": 990, "egid": 990, "groups": [990], "as_owner": True, "plan": plan,
                 "checks": [{"list": k, "kind": "read" if k == "owner_read" else "write", "path": p,
                             "result": "denied" if k == "owner_write_denied" else "allowed",
                             "errno": errno.EACCES if k == "owner_write_denied" else 0}
                            for k in ("owner_read", "owner_write", "owner_write_denied") for p in plan[k]]}
        agent = {"uid": 1001, "euid": 1001, "gid": 1001, "egid": 1001, "groups": [1001], "as_owner": False, "plan": plan,
                 "checks": [{"list": k, "kind": "read" if k == "agent_read_denied" else "write", "path": p,
                             "result": "denied", "errno": errno.EACCES}
                            for k in ("agent_read_denied", "agent_write_denied") for p in plan[k]] +
                           [{"list": "sudo_refused", "kind": "sudo", "argv": a, "returncode": 1, "result": "refused"}
                            for a in plan["sudo_refused"]],
                 # as printed in run 46685262063
                 "sudo_list": ["Matching Defaults entries for agent on ip-10-0-141-66:",
                               "    env_reset, mail_badpass, secure_path=/usr/local/sbin\\:/usr/bin, use_pty, env_reset",
                               "", "User agent may run the following commands on ip-10-0-141-66:",
                               "    (triel-gate) NOPASSWD: " + DEPLOY["serve"]],
                 "cwd_import": {"sudo": {"returncode": 0, "planted": False}, "control": {"returncode": 97, "planted": True},
                                "mode": "0o755"}}
        result = {"uid": 1001, "calls": [{"tool": "pay", "isError": False, "text": "paid 0.01 USDC"}]}

        def users_case(label, change, codes, serve=None):
            a, o, r = json.loads(json.dumps(agent)), json.loads(json.dumps(owner)), json.loads(json.dumps(result))
            change(a, o, r)
            fs = []
            for x, n in ((a, "a"), (o, "o"), (r, "r")):
                p = t / f"u{len(R)}{n}.json"
                p.write_text(json.dumps(x))
                fs.append(p)
            R.append(expect(f"check-users {label}", lambda: check_users(fs[0], fs[1], cf, fs[2], serve), codes))

        def one(x, lst, value, key="result", match=None):
            next(c for c in x["checks"] if c["list"] == lst and (match is None or c.get("path", "").endswith(match)))[key] = value
        users_case("good (the plan of the deployed layout, defaults)", lambda a, o, r: None, set())
        users_case("another serve argv than the sudoers line", lambda a, o, r: None, {"H1"},
                   serve="/opt/triel/venv/bin/python -I -m triel_lang.mcp_gate serve --config /tmp/gate.json")
        users_case("agent: a path missing (ENOENT)", lambda a, o, r: one(a, "agent_read_denied", "missing"), {"H1"})
        users_case("agent: state writable", lambda a, o, r: one(a, "agent_write_denied", "allowed", match="state/probe"), {"H1"})
        users_case("agent: the token readable", lambda a, o, r: one(a, "agent_read_denied", "allowed", match="backend.token"), {"H1"})
        users_case("agent: the spec writable", lambda a, o, r: one(a, "agent_write_denied", "allowed", match="mandate.triel"), {"H1"})
        users_case("agent: the backend journal writable",
                   lambda a, o, r: one(a, "agent_write_denied", "allowed", match="backend_journal.jsonl"), {"H1"})
        users_case("agent: resolve through sudo ran", lambda a, o, r: one(a, "sudo_refused", "ran"), {"H1"})
        users_case("agent: PYTHONPATH through sudo ran", lambda a, o, r: next(
            c for c in a["checks"] if c["kind"] == "sudo" and "PYTHONPATH=/tmp/x" in c["argv"]).update(result="ran"), {"H1"})
        users_case("agent: a check missing", lambda a, o, r: a["checks"].pop(), {"H1"})
        users_case("the agent is root", lambda a, o, r: a.update(uid=0), {"H1"})
        users_case("the agent is the owner", lambda a, o, r: a.update(uid=o["uid"]), {"H1"})
        users_case("the agent in the gate's group", lambda a, o, r: a.update(groups=[1001, 990]), {"H1"})
        users_case("owner: a path of the plan missing", lambda a, o, r: one(o, "owner_read", "missing"), {"H1"})
        users_case("owner: cannot write its state", lambda a, o, r: one(o, "owner_write", "denied"), {"H1"})
        users_case("owner: can write its own code (the source copy given to triel-gate)",
                   lambda a, o, r: one(o, "owner_write_denied", "allowed"), {"H1"})
        users_case("another plan", lambda a, o, r: a["plan"]["agent_read_denied"].pop(), {"H1"})
        users_case("the agent can write a folder on the way to the venv", lambda a, o, r: one(
            a, "agent_write_denied", "allowed", match="/opt/triel/probe"), {"H1"})
        users_case("the agent can write /", lambda a, o, r: next(
            c for c in a["checks"] if c.get("path") == "/probe").update(result="allowed"), {"H1"})
        users_case("the agent can write the python behind the venv", lambda a, o, r: one(
            a, "agent_write_denied", "allowed", match="/usr/bin/python3.12"), {"H1"})
        users_case("the agent can write the folder of triel_lang", lambda a, o, r: one(
            a, "agent_write_denied", "allowed", match="site-packages/triel_lang/probe"), {"H1"})
        users_case("the agent can write /var/lib (the folder of the state's folder)", lambda a, o, r: one(
            a, "agent_write_denied", "allowed", match="/var/lib/probe"), {"H1"})
        users_case("the owner can write the folder of its code", lambda a, o, r: one(
            o, "owner_write_denied", "allowed", match="/opt/triel/src/probe"), {"H1"})
        users_case("the plan without the machine", lambda a, o, r: [x["plan"].update(machine={}) for x in (a, o)], {"H1"})
        users_case("triel_lang outside the venv", lambda a, o, r: [x["plan"]["machine"].update(
            package="/tmp/triel_lang") for x in (a, o)], {"H1"})
        users_case("sudo -l lists two commands", lambda a, o, r: a["sudo_list"].append(
            "    (triel-gate) NOPASSWD: /bin/sh"), {"H1"})
        users_case("sudo -l lists another argv", lambda a, o, r: a["sudo_list"].__setitem__(
            -1, "    (triel-gate) NOPASSWD: /opt/triel/venv/bin/python -m triel_lang.mcp_gate serve"), {"H1"})
        users_case("sudo -l lists (ALL)", lambda a, o, r: a["sudo_list"].__setitem__(
            -1, "    (ALL) NOPASSWD: " + DEPLOY["serve"]), {"H1"})
        users_case("sudo -l not recorded", lambda a, o, r: a.pop("sudo_list"), {"H1"})
        users_case("the module in the agent's folder ran through sudo", lambda a, o, r: a["cwd_import"]["sudo"].update(
            planted=True), {"H1"})
        users_case("the control did not run the planted module", lambda a, o, r: a["cwd_import"]["control"].update(
            planted=False), {"H1"})
        users_case("the agent's folder not readable by the gate's user", lambda a, o, r: a["cwd_import"].update(
            mode="0o700"), {"H1"})
        users_case("the call through the gate held", lambda a, o, r: r["calls"][0].update(isError=True), {"H1"})
        users_case("the calls made by another user", lambda a, o, r: r.update(uid=0), {"H1"})
        # users-probe itself, on real files that this user owns: the owner's lists all allowed
        ud = t / "srv"
        for f in ("host/host_data.json", "host/approvals.jsonl", "host/ledger.json", "host/executions.json",
                  "state/state.json", "secrets/backend.token", "backend_journal.jsonl", "gate.json", "spec.triel",
                  "host.py", "backend.py"):
            (ud / f).parent.mkdir(parents=True, exist_ok=True)
            (ud / f).write_text("x")
        (t / "venv/bin").mkdir(parents=True)
        (t / "venv/pkg").mkdir()
        (t / "src").mkdir()
        lcfg = {"spec": str(ud / "spec.triel"), "state_dir": str(ud / "state"), "host_module": str(ud / "host.py"),
                "host_options": {k: str(ud / "host" / f) for k, f in (("data_file", "host_data.json"),
                                                                     ("approvals_file", "approvals.jsonl"),
                                                                     ("ledger_file", "ledger.json"),
                                                                     ("executions_file", "executions.json"))},
                "backend": {"command": "/usr/bin/python3", "args": ["-I", str(ud / "backend.py"), "--journal",
                                                                    str(ud / "backend_journal.jsonl")],
                            "env_files": {"BACKEND_TOKEN": str(ud / "secrets/backend.token")}}}
        lserve = f"/x/bin/python -I -m triel_lang.mcp_gate serve --config {ud / 'gate.json'}"
        lplan = users_plan(lcfg, str(t / "venv"), str(t / "src"), "triel-gate", lserve,
                           {"python": sys.executable, "stdlib": "/usr/lib", "package": str(t / "venv/pkg")})
        pf = t / "plan.json"
        pf.write_text(json.dumps(lplan))
        of = t / "owner.json"
        old, sys.stdout = sys.stdout, io.StringIO()
        try:
            users_probe(pf, as_owner=True, out=of)
        finally:
            sys.stdout = old
        probe = json.loads(of.read_text())
        bad_plan = dict(lplan, sudo_allowed=[str(t / "no-such-python"), "-I", "-m", "x"], gate_user="nobody-here",
                        sudo_refused=[[str(t / "no-such-sudo")], [sys.executable, "-c", "import time; time.sleep(30)"]])
        bp = t / "badplan.json"
        bp.write_text(json.dumps(bad_plan))
        af = t / "agent.json"

        def agent_probe():
            old2, sys.stdout = sys.stdout, io.StringIO()
            try:
                users_probe(bp, as_owner=False, out=af)
            except Exception as ex:  # noqa: B902 - the case fails on any exception
                fail("H1", f"users-probe raised {ex!r}")
                return
            finally:
                sys.stdout = old2
            a = json.loads(af.read_text())
            if [c["result"] for c in a["checks"] if c["kind"] == "sudo"] != ["ran", "ran"]:
                fail("H1", f"a command that did not start or end is not 'ran': {a['checks'][-2:]}")
        R.append(expect("users-probe of the agent never raises (a command not started, one past its time)",
                        agent_probe, set()))
        R.append(expect("users-probe runs every check of the owner's lists on real paths",
                        lambda: None if len(probe["checks"]) == sum(len(lplan[k]) for k in
                                                                     ("owner_read", "owner_write", "owner_write_denied"))
                        and all(c["result"] == "allowed" for c in probe["checks"] if c["path"].startswith(str(t) + "/"))
                        and any(c["path"] == "/probe" for c in probe["checks"])
                        else fail("H1", "probe"), set()))

        crepo = t / "crepo"
        (crepo / "hosts/mcp").mkdir(parents=True)
        subprocess.run(["git", "init", "-q", str(crepo)], check=True)
        (crepo / "hosts/mcp/run_c1.py").write_text(c1_client_text())
        commit_all(crepo, "client")
        R.append(expect("check-c1-client good", lambda: check_c1_client(crepo, "HEAD"), set()))
        rr = subprocess.run([sys.executable, "-I", str(crepo / "hosts/mcp/run_c1.py"), "users-plan", "--config",
                             str(cf), "--venv", DEPLOY["venv"], "--src", DEPLOY["src"], "--gate-user",
                             DEPLOY["gate_user"], "--serve", DEPLOY["serve"], "--out", str(t / "plan2.json")],
                            capture_output=True, text=True)
        R.append(expect("run_c1.py users-plan writes the plan of accept71.py",
                        lambda: None if rr.returncode == 0 and json.loads((t / "plan2.json").read_text()) == users_plan(
                            cfg, DEPLOY["venv"], DEPLOY["src"], DEPLOY["gate_user"], DEPLOY["serve"],
                            machine_of(DEPLOY["venv"]))
                        else fail("K1", rr.stderr), set()))
        (crepo / "hosts/mcp/run_c1.py").write_text(c1_client_text().replace("time.time() - 5", "time.time() - 900"))
        commit_all(crepo, "changed")
        R.append(expect("check-c1-client a changed client", lambda: check_c1_client(crepo, "HEAD"), {"K1"}))


def main(argv):
    if argv == ["--selftest"]:
        return selftest()
    import argparse
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    def p(name, *args, **flags):
        s = sub.add_parser(name)
        for a in args:
            s.add_argument(a)
        for f, req in flags.items():
            s.add_argument("--" + f.replace("_", "-"), required=req)
    p("check-files", repo=True, base=True, head=True, part=True)
    p("check-wheel", "wheel", repo=True, sha=True, part=False)
    sub.choices["check-wheel"].add_argument("--local", action="store_true")
    p("check-set", "folder", repo=True, sha=True, run_log=True, run_id=True, part=False)
    p("check-summary", "comments", sha=True, repo=True, wheels=False, run_id=False, part=False)
    p("check-workflow", repo=True, rev=True, part=False)
    p("check-probe", "name", "comments", sha=True, base=True, repo=True, part=False, run_log=False, runs=False)
    p("check-log", "log")
    s = sub.add_parser("check-accept")
    s.add_argument("logs", nargs="+")
    for f in ("--part", "--sha", "--run-id", "--eval-run-id"):
        s.add_argument(f)
    p("check-copy", repo=True, rev=True)
    p("check-runs", "json", part=False)
    p("check-junit", "xml")
    p("mutate", repo=True, evaluator=True, python=False, workers=False, limit=False)
    p("run-c1", gate=True, workdir=True, repo=True, phase=False, result=False, evaluator=False)
    p("check-journal", "gatelog", "backend")
    p("check-users", "agent", "owner", "config", "result", serve=False, venv=False, src=False, gate_user=False)
    p("write-c1-client", out=True)
    p("check-c1-client", repo=True, rev=True)
    a = ap.parse_args(argv)
    part = getattr(a, "part", None) or "71a"
    if part not in PARTS:
        ap.error(f"--part is one of {PARTS}")
    if a.cmd == "run-c1":
        return run_c1(a.gate, a.workdir, a.repo, a.phase or "all", a.result, a.evaluator)
    if a.cmd == "write-c1-client":
        Path(a.out).write_text(c1_client_text())
        return 0
    {"check-files": lambda: check_files(a.repo, a.base, a.head, part),
     "check-wheel": lambda: check_wheel(a.wheel, a.repo, a.sha, part, a.local),
     "check-accept": lambda: check_accept(a.logs, part, a.sha, a.run_id, a.eval_run_id),
     "check-copy": lambda: check_copy(a.repo, a.rev),
     "check-set": lambda: check_set(a.folder, a.repo, a.sha, a.run_log, a.run_id, part),
     "check-summary": lambda: check_summary(a.comments, a.sha, a.repo, a.wheels, a.run_id, part),
     "check-workflow": lambda: check_workflow(a.repo, a.rev, part),
     "check-probe": lambda: check_probe(a.name, a.comments, a.sha, a.base, a.repo, part, a.run_log, a.runs),
     "check-log": lambda: check_log(a.log),
     "check-runs": lambda: check_runs(a.json, part),
     "check-junit": lambda: check_junit(a.xml),
     "mutate": lambda: mutate(a.repo, a.evaluator, a.python or sys.executable, int(a.limit or 1800),
                              int(a.workers or 4)),
     "check-journal": lambda: check_journal(a.gatelog, a.backend),
     "check-users": lambda: check_users(a.agent, a.owner, a.config, a.result, a.serve, a.venv, a.src, a.gate_user),
     "check-c1-client": lambda: check_c1_client(a.repo, a.rev)}[a.cmd]()
    # the fixed last line, which X1 reads in the logs of CI: the part, the commit and the run
    # it judged (from the arguments, else from TRIEL_PART, GITHUB_SHA, GITHUB_RUN_ID)
    commit = os.environ.get("GITHUB_SHA") or "-"
    if getattr(a, "sha", None) and getattr(a, "repo", None):
        try:
            commit = rev_parse(a.repo, a.sha)
        except Exception:  # noqa: B902 - the line still prints; the check has failed already
            commit = "-"
    print(f"ACCEPT71 {getattr(a, 'part', None) or os.environ.get('TRIEL_PART') or '-'} {commit} "
          f"{getattr(a, 'run_id', None) or os.environ.get('GITHUB_RUN_ID') or '-'} {a.cmd} RESULT: "
          + ("ACCEPTED" if not FAILS else f"REJECTED ({len(FAILS)} failures)"))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
