#!/usr/bin/env python3
"""
The wall time of the hook pre of the gate on the example of a desktop (README.md
of this folder), as Claude Code runs a hook: hosts/claude-code/gate.py of this
clone run as a program, `python3 -I gate.py pre --config FILE`, with the input of
PreToolUse on standard input. The mandate is specs/pay66.triel under config.json
(design B: the gate asks the host module, mapped of screen_host.py, for the
action of each call of the server desktop). The call is a left click on the field
of the payee of the payment form, a step, which the gate allows. Each of the 9
runs is followed by its execution by the fake desktop (desktop_server.py, in
this process) and the hook post; neither is timed.

Usage:
    python3 measure_pre.py --evaluator EVAL --workdir DIR [--bound S]

DIR is a folder outside the repository; it may exist. The mandate is made in its
first subfolder run-N that does not exist yet. The clock is fixed, as in
e2e/run_e2e.py: the gate gets it with --now, the server reads it from clock.txt;
the activation is at 10:00:00 and run n at 10:00:00 + 5n seconds, when the server
writes the screen again with that stamp.

The first pre of the mandate translates the specification: triel check writes
core.json in the state_dir of the gate (--core), and each pre after it reads the
translation kept there. The median is of the 9 runs, the first one included.

Output: one line per run, "run N: T s", then "median: T s". With --bound S the
script exits 1 when the median is above S seconds (CI runs it with --bound 1.0),
and prints the bound. It exits 2 when the activation, a pre or a post fails: a
held call does not measure the time of a call that is allowed.
"""
import argparse
import json
import statistics
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE))

import desktop_server as ds  # noqa: E402 - the files of a desk

GATE = REPO / "hosts" / "claude-code" / "gate.py"
START = int(datetime(2026, 12, 11, 10, 0, 0, tzinfo=timezone.utc).timestamp())
OWNER = {"payees": ["acme-ltd", "globex"], "daily_limit": "100.00", "budget_limit": "500.00"}
RUNS = 9
CLICK = {"coordinate": [200, 415]}  # the field of the payee of the payment form: a step


def iso(n):
    return datetime.fromtimestamp(n, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def mandate(folder, evaluator):
    """The desk, the data of the host and the configuration of the gate in folder;
    returns the desk and the path of the configuration."""
    desk = ds.Desk(folder / "desk")
    desk.dir.mkdir(parents=True)
    desk.set_clock(iso(START))
    desk.new(ds.initial_state())
    (folder / "host").mkdir()
    cfg = json.loads((HERE / "config.json").read_text(encoding="utf-8"))
    cfg.update(repo=str(REPO), evaluator=evaluator, state_dir=str(folder / "gate"),
               spec=str(HERE / "specs" / "pay66.triel"),
               host_module=str(REPO / cfg["host_module"]))
    opts = cfg["host_options"]
    for k, v in list(opts.items()):
        if isinstance(v, str) and v.startswith("WORKDIR/desk/"):
            opts[k] = str(desk.dir / v[len("WORKDIR/desk/"):])
        elif isinstance(v, str) and v.startswith("WORKDIR/host/"):
            opts[k] = str(folder / "host" / v[len("WORKDIR/host/"):])
    opts.pop("permit_file", None)  # the server runs without a precondition
    Path(opts["owner_file"]).write_text(json.dumps(OWNER) + "\n", encoding="utf-8")
    Path(opts["approvals_file"]).write_text("", encoding="utf-8")
    config = folder / "config.json"
    config.write_text(json.dumps(cfg, indent=1) + "\n", encoding="utf-8")
    return desk, config


def gate(config, *args, data=None):
    return subprocess.run([sys.executable, "-I", str(GATE)] + [str(a) for a in args]
                          + ["--config", str(config)], input=data, capture_output=True, text=True)


def hook(event, tid, **extra):
    return json.dumps({"session_id": "measure", "transcript_path": "/dev/null", "cwd": "/",
                       "permission_mode": "default", "hook_event_name": event,
                       "tool_name": "mcp__desktop__left_click", "tool_input": CLICK,
                       "tool_use_id": tid, "mcp_server": {"name": "desktop", "source": "managed"},
                       **extra})


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--evaluator", required=True)
    ap.add_argument("--workdir", required=True)
    ap.add_argument("--bound", type=float, help="seconds: exit 1 when the median is above")
    args = ap.parse_args()
    work = Path(args.workdir).resolve()
    work.mkdir(parents=True, exist_ok=True)
    n = 1
    while (work / f"run-{n}").exists():
        n += 1
    desk, config = mandate(work / f"run-{n}", str(Path(args.evaluator).resolve()))
    r = gate(config, "activate", "--now", iso(START))
    if r.returncode != 0:
        print(f"activate failed: {r.stderr.strip()}", file=sys.stderr)
        return 2
    times = []
    for i in range(1, RUNS + 1):
        t, tid = START + 5 * i, f"measure-{i}"
        desk.set_clock(iso(t))
        desk.change(lambda st: None)  # the server writes the screen with its stamp
        data = hook("PreToolUse", tid)
        t0 = time.perf_counter()
        r = gate(config, "pre", "--now", iso(t), data=data)
        dt = time.perf_counter() - t0
        if r.returncode != 0:
            print(f"pre of run {i} exited {r.returncode}: {r.stderr.strip()}", file=sys.stderr)
            return 2
        times.append(dt)
        print(f"run {i}: {dt:.3f} s", flush=True)
        desk.set_clock(iso(t + 3))
        text, error = ds.Desktop(desk).tool("left_click", CLICK)
        r = gate(config, "post", "--now", iso(t + 4),
                 data=hook("PostToolUse", tid, duration_ms=1000,
                           tool_response=[{"type": "text", "text": text}]))
        if error or r.returncode != 0:
            print(f"run {i}: the server answered {text!r}, post exited {r.returncode}: "
                  f"{r.stderr.strip()}", file=sys.stderr)
            return 2
    med = statistics.median(times)
    print(f"median: {med:.3f} s", flush=True)
    if args.bound is not None:
        print(f"bound: {args.bound:.3f} s: the median is {'above' if med > args.bound else 'within'} it")
        if med > args.bound:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
