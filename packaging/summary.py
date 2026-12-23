#!/usr/bin/env python3
"""
The summary of a run of .github/workflows/release.yml: one comment on the
commit, posted by the job summary, and the same text in the log of the run.

Usage (the step "Post the summary"):
    NEEDS='${{ toJSON(needs) }}' python3 packaging/summary.py [--post]

NEEDS is the context needs of the job: the outputs of the jobs export,
evaluator-alpine, wheel-linux, wheel-linux-py310, wheel-linux-py311 and
wheel-linux-py313. The comment is

    Package (run N)

    ```json
    {"sha": SHA, "run_id": N, "wheels": {FILE: SHA256},
     "export": {"export_check": OUTCOME},
     "evaluator": {"bindist": OUTCOME, "export_sha_match": OUTCOME, "build": OUTCOME,
                   "static": OUTCOME, "no_gmp": OUTCOME, "no_glibc": OUTCOME,
                   "link_map": OUTCOME, "licences": OUTCOME, "ghc_version": "X.Y.Z"},
     "platforms": {
       "linux-x86_64": {"build_wheel": OUTCOME, "install": CODE, "provenance_verify": CODE,
                        "tamper_changed": CODE, "tamper_removed": CODE, "tamper_added": CODE,
                        "block": CODE, "allow": CODE, "json_last_block": WORD,
                        "block_posix_locale": CODE, "verdicts": "K/N passed",
                        "monitor": "K/N passed", "same_wheel": CODE},
       "linux-x86_64-py310": {"install": CODE, "provenance_verify": CODE, "block": CODE,
                              "allow": CODE},
       "linux-x86_64-py311": the keys of linux-x86_64-py310,
       "linux-x86_64-py313": the keys of linux-x86_64-py310}}
    ```

OUTCOME is the outcome of a step (success, failure, cancelled or skipped), CODE
an exit code (an integer), WORD the decision of the last JSON object of triel
check --last --json; same_wheel is 0 when the second build of the wheel is the
first, byte for byte, and 1 when it is not. A value that a job did not produce
is null. The first line
ties the log of a run to its comment. With --post the comment is posted with
gh api (GH_TOKEN, GITHUB_REPOSITORY, GITHUB_SHA, GITHUB_RUN_ID); without it the
body is only printed.
"""
import json
import os
import subprocess
import sys
import tempfile

OUTCOME, CODE, TEXT = "outcome", "code", "text"
KEYS = {
    "export": ("export", {"export_check": OUTCOME}),
    "evaluator": ("evaluator-alpine", {"bindist": OUTCOME, "export_sha_match": OUTCOME, "build": OUTCOME,
                                       "static": OUTCOME, "no_gmp": OUTCOME, "no_glibc": OUTCOME,
                                       "link_map": OUTCOME, "licences": OUTCOME, "ghc_version": TEXT}),
    "linux-x86_64": ("wheel-linux", {"build_wheel": OUTCOME, "install": CODE, "provenance_verify": CODE,
                                     "tamper_changed": CODE, "tamper_removed": CODE, "tamper_added": CODE,
                                     "block": CODE, "allow": CODE, "json_last_block": TEXT,
                                     "block_posix_locale": CODE, "verdicts": TEXT, "monitor": TEXT,
                                     "same_wheel": CODE}),
    "linux-x86_64-py310": ("wheel-linux-py310", {"install": CODE, "provenance_verify": CODE, "block": CODE,
                                                 "allow": CODE}),
}
for _v in ("py311", "py313"):  # the keys of Python 3.10
    KEYS[f"linux-x86_64-{_v}"] = (f"wheel-linux-{_v}", dict(KEYS["linux-x86_64-py310"][1]))


def converted(v, kind):
    if v is None or v == "":
        return None
    if kind == CODE:
        try:
            return int(v)
        except ValueError:
            return None
    return v


def summary(needs, sha, run_id):
    def outputs(job):
        return ((needs.get(job) or {}).get("outputs")) or {}
    s = {"sha": sha, "run_id": int(run_id), "wheels": {}}
    w = outputs("wheel-linux")
    if w.get("wheel_name") and w.get("wheel_sha256"):
        s["wheels"] = {w["wheel_name"]: w["wheel_sha256"]}
    platforms = {}
    for sec, (job, keys) in KEYS.items():
        vals = {k: converted(outputs(job).get(k), kind) for k, kind in keys.items()}
        if sec in ("export", "evaluator"):
            s[sec] = vals
        else:
            platforms[sec] = vals
    s["platforms"] = platforms
    return s


def body(s):
    return f"Package (run {s['run_id']})\n\n```json\n{json.dumps(s, indent=1)}\n```\n"


def main(argv) -> int:
    needs = json.loads(os.environ.get("NEEDS") or "{}")
    s = summary(needs, os.environ["GITHUB_SHA"], os.environ["GITHUB_RUN_ID"])
    text = body(s)
    print(text)
    if "--post" not in argv:
        return 0
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
        json.dump({"body": text}, f)
    r = subprocess.run(["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/commits/{s['sha']}/comments",
                        "--input", f.name], capture_output=True, text=True)
    os.unlink(f.name)
    if r.returncode:
        print(f"summary.py: the comment was not posted: {r.stderr}", file=sys.stderr)
        return 1
    print(f"summary.py: posted comment {json.loads(r.stdout).get('id')}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
