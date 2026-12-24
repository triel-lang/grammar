#!/usr/bin/env python3
"""
One approval by hash for the channel of approval (README.md, "Approvals by hash").

  python3 -I approve.py (--config FILE | --options JSON) --id ID --tool TOOL
                        --input JSON [--granted TIME]

prints one line of approvals_file: {"type": "approval", "id": ID, "tool": TOOL,
"action_hash": DIGEST, "granted": TIME}, with DIGEST the digest of TOOL and the
input under the option action_hash: of host_options in the configuration FILE of
the gate, or given as JSON with --options. The input is read as the gate reads
the input of a hook, and must be a JSON object. TIME is the time given (ISO-8601
UTC with Z, at most six digits of a fraction), or now, to the whole second below (an approval is then at most
one second older than it was granted, never younger). The command never writes
approvals_file: the channel appends the line itself.

Exit code: 0 with the line on standard output; 2 with the reason on standard
error when the options cannot be used, the input is not a JSON object or has no
digest, the time is not of the form the module reads, or the id or the tool is
empty or not printable text (a control character, or an argument that is not
UTF-8), which the line would carry into approvals_file. An input or options nested
too deeply for the recursion of Python end the command with a RecursionError on
standard error and exit code 1; it prints no line then either.
"""
import argparse
import json
import os
import re
import sys
from datetime import datetime, timezone

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import action_hash  # noqa: E402

TIME = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,6})?Z")


def _no_constant(c):
    raise ValueError(f"not JSON: {c}")


def main(argv=None):
    p = argparse.ArgumentParser(prog="approve.py")
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--config")
    src.add_argument("--options")
    p.add_argument("--id", required=True)
    p.add_argument("--tool", required=True)
    p.add_argument("--input", required=True)
    p.add_argument("--granted")
    a = p.parse_args(argv)
    try:
        for name, value in (("--id", a.id), ("--tool", a.tool)):
            if not (value and value.isprintable()):  # also a byte that is not UTF-8
                raise ValueError(f"{name} is not printable text")
        if a.config is not None:
            with open(a.config, encoding="utf-8") as f:
                cfg = json.load(f)
            host = cfg.get("host_options") if isinstance(cfg, dict) else None
            if isinstance(cfg, dict) and (host is None or isinstance(host, dict)) \
                    and "action_hash" not in (host or {}):
                print(f"approve.py: host_options of {a.config} has no key action_hash",
                      file=sys.stderr)
                return 2
            opts = cfg["host_options"]["action_hash"]
        else:
            opts = json.loads(a.options)
        opts = action_hash.options(opts)
        tool_input = json.loads(a.input, parse_constant=_no_constant)
        if not isinstance(tool_input, dict):
            raise ValueError("the input is not a JSON object")
        digest = action_hash.action_hash(a.tool, tool_input, opts)
        if a.granted is None:
            granted = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        elif TIME.fullmatch(a.granted):
            datetime.fromisoformat(a.granted[:-1] + "+00:00")  # a day and a time that exist
            granted = a.granted
        else:
            raise ValueError(f"not a time in ISO-8601 UTC with Z: {a.granted}")
    except action_hash.NoHash as e:
        print(f"approve.py: the input has no digest: {e}", file=sys.stderr)
        return 2
    except (OSError, KeyError, TypeError, ValueError) as e:
        print(f"approve.py: {type(e).__name__}: {e}", file=sys.stderr)
        return 2
    line = {"type": "approval", "id": a.id, "tool": a.tool, "action_hash": digest,
            "granted": granted}
    print(json.dumps(line, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
