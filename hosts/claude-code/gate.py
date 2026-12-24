#!/usr/bin/env python3
"""
The TRIEL gate for Claude Code: hooks that hold a call of an MCP tool unless
triel check --last allows the action the call maps to, and the commands of the
operator of the host (README.md in this folder).

Hooks (managed settings, settings.json in this folder), each with
--config CONFIG, the JSON input of the hook on standard input:
  pre       PreToolUse: decide on the call
  post      PostToolUse: the call was executed, unless the host module answers
            that it was not (README.md, "The outcome of a call")
  failure   PostToolUseFailure: the call failed
  denied    PermissionDenied: auto mode denied the call
Commands of the operator, never available to the agent:
  activate                                 record the activation of the mandate, once
  resolve ID --executed --at TIME          the call ID was executed at TIME
  resolve ID --not-executed                the call ID was not executed (of a conflict:
                                           only when the host module agrees)
  resolve ID --drop-mark                   remove the marks of the call ID, nothing else
  record-effect ID --tool TOOL --input FILE
                                           an effect that was not a call, found by the
                                           host in the records, into the history
  status                                   print the state of the mandate
--now TIME fixes the host clock (ISO-8601 UTC, a fraction of a second allowed);
without it the clock of the system is read: by pre and activate once they hold
the lock, as the time they give the host module, and again once the module has
answered. For pre the second is the time of the decision, so that a reading its
source stamped while the module answered is not from the future; for activate
the first is the time of the activation, and the second only bounds the
readings, so that such a reading is later than the activation and not from the
future. post, failure and denied read it when they start, as the time the
event came. The gate reads nothing else from the environment; the interpreter
and the dynamic loader read theirs (README.md, "The command of the hook").

Every value of the input of the hook is read without an exception; a value
that the gate cannot write (a number that JSON cannot write, a string with a
lone surrogate, an integer too long to read) in the input of the call holds
the call, or leaves its event not recorded, and the gate writes no such value
to any file (README.md, "The outcome of a call"). A key that comes twice in
one object of the input of pre, or of a file of --input, holds the call, or
refuses the command: the gate would decide on the last value while a tool may
take the first. An event after a call with such a key is recorded as JSON
reads it, so that the fact of its execution is not lost (read_hook).

A call of a mapped server (the key mapped_servers of the configuration) is
decided as the action of the entry of actions that the host module maps it to:
pre asks mapped(call, options) of the module once, the mapping is kept with
the record of the call, and answers and executed get it under the key mapped,
beside the call of the agent. post, failure and denied never ask mapped;
they record every event of such a call, under the kept mapping, and ignore none
(README.md, "Mapped servers").

A call whose outcome is unknown after a failure, or after no event in time, is
told by outcome(fact, options) of the host module when it has that function: at
the failure and at every later pre (README.md, "The outcome of a call"). With the
key permit_file, pre writes the permit of a call it allows, with what permit(call,
options) of the module gives, before its pending record (README.md, "The permit").
executed(fact, options) of the module may answer that a call was not executed;
the gate takes that answer at a PostToolUse with the input of PreToolUse of a
pending call or of a call unknown by a failure, by the time or by a PreToolUse
that came again, at resolve --executed of a conflict that only the refusal of the
module made at such a PostToolUse, and at resolve --not-executed of a conflict
(README.md, "Commands of the operator"); elsewhere it is a refusal of the fact, a
conflict (README.md, "The outcome of a call").
record-effect puts an effect that was not a call into the history, and the
breaches of the reports go into the state and the journal (README.md, "Effects
that were not calls").

An event after a call (post, failure, denied) of a managed server creates its
mark, state_dir/unrecorded/<sha256 of the tool_use_id>.<post|failure|denied>,
before it waits for the lock, and removes it once the state with the event is
written. Each post and each failure has a mark of its own: when a mark of that
name is there, made by another event of the call, it creates
<sha256 of the tool_use_id>.post-<16 hexadecimal digits> (failure-...) at
random; a denied that finds its mark makes none. An event removes its own mark
and no other. While a mark is there every action is held: a mark whose event
still runs, until the event ends; a mark whose event ended without recording
it, until the operator runs resolve, which reads every mark of the call.

A call executed with another input than the one decided, or for which the
events after it give two inputs, enters the history with the executed input or
null and without the summands of the totals over an action (README.md,
"Another input than the one decided").

The state of the mandate is lost when state.json is not there and log.jsonl is
that of a mandate that was activated or, without such a journal,
state_dir/traces holds the trace of a decision (state_lost): activate is
refused, pre and record-effect give the reason, and an event after a call is
not recorded and keeps its mark, since the gate may have allowed the call. An
event that finds no state and neither sign of an activation removes its mark.
A state.json that does not know a call that log.jsonl records as executed is
older than its journal, put back from an earlier copy: every command that reads
the state is held (journal_ahead).

The journal does not show every older copy, so every state is written twice, the
same bytes, with the number of its update: state_dir/state.json and the last
state, STATE_DIR.last/state.json, in a folder beside state_dir (save_state,
last_path). A state.json of an earlier update than the last state is an older
copy: every command and every event after a call is held, and the reason says
where the last state is (load_state). So are they beside a last state that is
not there, is no state of the gate or is of another activation. resolve alone
works on the last state, and says so on standard output. The marks of the events
have their copies in STATE_DIR.last/unrecorded (copy_mark), which hold as the
marks do, and a state_dir that is gone whole beside a last state is a lost
state (state_lost).

A PostToolUse whose tool_response is an object with isError, with any value but
false, does not say whether the call did anything: with the tool and the input of
PreToolUse it leaves the outcome of the call unknown, the host module is asked,
and the operator decides (record, error_answer).

Exit code: 0 lets the call go on to the permission flow of Claude Code, with
nothing on standard output, or a command succeeded. 2 gives the reason on
standard error: before a call (pre) the call is held, and the first line is
"TRIEL gate: held: REASON"; after a call (post, failure, denied) its fact was
not recorded, or it was recorded and its line of the journal was not written,
and the first line is "TRIEL gate: not recorded: REASON"; a command of the
operator is refused, and the first line is "TRIEL gate: held: REASON". Any
failure of the gate itself, an import included, gives 2: every import but sys
is made inside the handler of main, an exception whose text cannot be printed
gives 2 too, and so does a standard error that cannot be written, or an
exception whose class has no readable name. A hook sends its standard output to
/dev/null for its whole run, so nothing that the host module prints there
reaches Claude Code. For the commands of the operator, what the module prints
through sys.stdout or writes to the file descriptor 1 while it runs is
discarded; what it leaves in a buffer of its own can still come out when the
command ends.
"""
import sys

HOLD = 2
# The values of mcp_server.source that name a scope of managed configuration,
# which the agent cannot write. Every other value, an unknown one included, is
# a scope the agent may be able to write (user, project, local, dynamic, plugin,
# claudeai, agent) or a server registered by an application (sdk).
UNWRITABLE_SOURCES = ("managed", "enterprise")
COMMANDS = ("pre", "post", "failure", "denied", "activate", "resolve", "record-effect", "status")
HOOKS = ("pre", "post", "failure", "denied")
# The events after a call, by the command of their hook, which ends the name of their mark.
EVENTS = {"post": "PostToolUse", "failure": "PostToolUseFailure", "denied": "PermissionDenied"}
MARK_KEYS = ("tool_use_id", "event", "came", "tool_name", "subject", "action", "tool_input",
             "input_written")
# The kinds of a value that the gate cannot write.
NOT_A_NUMBER = "a number that JSON cannot write"
NOT_UTF8 = "a string that UTF-8 cannot write"
TOO_LONG = "an integer too long to read"
CONFIG_KEYS = {"repo", "evaluator", "spec", "state_dir", "host_module", "host_options",
               "check_timeout_seconds", "pending_timeout_seconds",
               "execution_delay_flag_seconds", "managed_servers", "allowed_tools", "actions"}
# The keys that a configuration may have and need not have.
OPTIONAL_CONFIG_KEYS = {"mapped_servers", "permit_file"}
# The keys of an entry of mapped_servers.
MAPPED_SERVER_KEYS = ("name", "unknown_tool")
PATH_KEYS = ("repo", "evaluator", "spec", "state_dir", "host_module")
# The types of the arguments of an action, in the optional key args of an entry of
# actions (those of the declaration of parser/triel_host.py).
ARG_TYPES = ("Integer", "Decimal", "String", "Boolean", "DateTime", "Name")


class Held(Exception):
    """The call is held, or the command refused, for these reasons."""

    def __init__(self, reasons):
        super().__init__("; ".join(reasons))
        self.reasons = list(reasons)


class Older(Held):
    """state.json is an older copy: the last state, the one beside state_dir, is of
    a later update (load_state). pre gives the reason of a mark before it."""


class LongInteger:
    """An integer of the input of the hook with more digits than Python reads
    (sys.get_int_max_str_digits): the input is read without an exception, and
    the gate writes no such integer."""

    def __init__(self, text):
        self.text = text

    def __repr__(self):
        return f"<an integer of {len(self.text)} characters>"


def main(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    ctx = {"command": None}
    try:
        ctx["command"] = command_word(argv)
        return run(argv, ctx)
    except Held as e:
        say(e.reasons, ctx["command"])
        return HOLD
    except BaseException as e:  # noqa: B902 - any failure of the gate holds the call
        say([failed(e)], ctx["command"])
        return HOLD


def failed(e) -> str:
    """The reason of a failure of the gate, also for an exception whose text or
    whose class cannot be printed."""
    d = described(e)
    return "the gate failed" if d is None else f"the gate failed: {d}"


def described(e):
    """The class and the text of an exception; the class alone when its text cannot
    be printed; None when neither can."""
    try:
        return f"{type(e).__name__}: {e}"
    except BaseException:  # noqa: B902 - an exception whose text cannot be printed
        try:
            return f"{type(e).__name__}"
        except BaseException:  # noqa: B902 - nor the name of its class
            return None


def command_word(argv):
    """The command for the first line of a failure before the arguments are
    parsed: the first argument that is a command and does not stand right
    after --config, --now or --at. Once they are parsed, it is the command
    that argparse read."""
    value = False
    for a in argv:
        if not value and a in COMMANDS:
            return a
        value = a in ("--config", "--now", "--at")
    return None


def say(reasons, command=None):
    """The reasons on standard error. After a call (post, failure, denied) the
    fact of the call was not recorded; before it (pre) and for a command of the
    operator, the call or the command is held, and before a call also that it is
    not to be retried."""
    try:
        head = "not recorded" if command in ("post", "failure", "denied") else "held"
        lines = [f"TRIEL gate: {head}: {reasons[0]}"] + [f"  {r}" for r in reasons[1:]]
        if command == "pre":
            lines.append("  The call is held. Do not retry it; the operator of the host decides.")
        sys.stderr.write("\n".join(lines) + "\n")
    except BaseException:  # noqa: B902
        pass


def run(argv, ctx) -> int:
    import argparse

    class Arguments(argparse.ArgumentParser):
        def error(self, message):  # the reason on the first line, as for any refusal
            raise Held([f"the arguments: {message}"])

        def print_help(self, file=None):
            # The help that argparse prints for -h beside another argument, before it
            # exits 0: nothing is printed, whatever the length of the help, so that
            # nothing of it is on standard output when the command exits 2.
            pass

    ap = Arguments(prog="gate.py", description=__doc__,
                   formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=list(COMMANDS))
    ap.add_argument("id", nargs="?")
    ap.add_argument("--config", required=True)
    ap.add_argument("--now")
    ap.add_argument("--executed", action="store_true")
    ap.add_argument("--not-executed", action="store_true")
    ap.add_argument("--drop-mark", action="store_true")
    ap.add_argument("--at")
    ap.add_argument("--input")
    ap.add_argument("--tool")
    if argv == ["-h"] or argv == ["--help"]:
        # Help only as the only argument: with any other, argparse's help would exit 0 and
        # let the call of a hook go on. A help that cannot be written is a failure: 2; the
        # print_help of argparse would pass over it when the help is longer than the buffer.
        sys.stdout.write(ap.format_help())
        sys.stdout.flush()
        return 0
    args = ap.parse_args(argv)
    ctx["command"] = args.command
    if args.command in HOOKS:
        # A hook prints nothing on standard output, and Claude Code reads what a hook prints
        # there on exit 0 as its JSON output: whatever the host module writes, through
        # sys.__stdout__ or the stdio of C, goes to /dev/null for the whole run of the hook.
        import os
        null = os.open(os.devnull, os.O_WRONLY)
        if null != 1:  # 1 when the hook started with its standard output closed
            os.dup2(null, 1)
            os.close(null)
    cfg = load_config(args.config)
    sys.path.insert(0, cfg["repo"] + "/parser")
    import triel_host  # the library of the trace, from the clone of the configuration

    def now():
        return clock(args.now, triel_host)

    h = now()
    if args.command in HOOKS:
        # A key twice in one object holds a decision; an event after a call is read as JSON
        # reads it, since a fact of execution that is refused here would leave no mark.
        hook = read_hook(sys.stdin.buffer.read(), event=args.command != "pre")
        if not isinstance(hook, dict):
            raise Held(["the input of the hook is not a JSON object"])
        if args.command == "pre":
            return pre(cfg, hook, h, now)
        return after(cfg, hook, h, args.command)
    if args.command == "activate":
        return activate(cfg, now)
    if args.command == "resolve":
        return resolve(cfg, args, h)
    if args.command == "record-effect":
        return record_effect(cfg, args, now)
    return status(cfg, h)


# --- Clock and configuration ---------------------------------------------------

def clock(now, triel_host):
    """The host clock in exact seconds, to the microsecond."""
    from decimal import Decimal
    if now is not None:
        return triel_host.seconds(now)
    import time
    return Decimal(time.time_ns() // 1000) / 1000000


def load_config(path):
    import json
    import os
    if not os.path.isabs(path):
        raise Held([f"configuration: the path {path} is not absolute"])
    try:
        cfg = json.loads(open(path, encoding="utf-8").read())
    except (OSError, ValueError) as e:
        raise Held([f"configuration: cannot read {path}: {e}"]) from None
    errors = config_errors(cfg)
    if errors:
        raise Held([f"configuration: {e}" for e in errors])
    return cfg


def config_errors(cfg):
    """What is wrong with the configuration; empty if nothing."""
    import os
    if not isinstance(cfg, dict):
        return ["not a JSON object"]
    errors = [f"unknown key {k}" for k in sorted(set(cfg) - CONFIG_KEYS - OPTIONAL_CONFIG_KEYS)]
    errors += [f"missing key {k}" for k in sorted(CONFIG_KEYS - set(cfg))]
    if errors:
        return errors
    for k in PATH_KEYS:
        if not (isinstance(cfg[k], str) and os.path.isabs(cfg[k])):
            errors.append(f"{k}: the path {cfg[k]!r} is not absolute")
    for k in ("check_timeout_seconds", "pending_timeout_seconds", "execution_delay_flag_seconds"):
        if isinstance(cfg[k], bool) or not isinstance(cfg[k], (int, float)) or cfg[k] <= 0:
            errors.append(f"{k}: not a positive number")
    if not isinstance(cfg["host_options"], dict):
        errors.append("host_options: not a JSON object")
    if "permit_file" in cfg and not (isinstance(cfg["permit_file"], str)
                                     and os.path.isabs(cfg["permit_file"])):
        errors.append(f"permit_file: the path {cfg['permit_file']!r} is not absolute")

    def entries(key, fields, optional=()):
        xs = cfg[key]
        ok = isinstance(xs, list) and all(isinstance(x, dict) and set(x) - set(optional) == set(fields)
                                          and all(isinstance(x[f], str) for f in fields
                                                  if f != "atomic") for x in xs)
        if not ok:
            errors.append(f"{key}: a list of objects with the keys {', '.join(fields)}")
            return []
        return xs

    managed = entries("managed_servers", ("name", "source"))
    allowed = entries("allowed_tools", ("server", "source", "tool_name"))
    actions = entries("actions", ("server", "tool_name", "subject", "action", "atomic"),
                      optional=("args",))
    names = [m["name"] for m in managed]
    if len(set(names)) != len(names):
        errors.append("managed_servers: a server is listed twice")
    for m in managed:
        if m["source"] not in UNWRITABLE_SOURCES:
            errors.append(f"managed server {m['name']}: the source {m['source']} is not a scope of "
                          f"managed configuration ({', '.join(UNWRITABLE_SOURCES)}); "
                          "the agent may be able to write it")
    for a in allowed:
        if a["server"] in names:
            errors.append(f"allowed tool {a['tool_name']}: the server {a['server']} has the name "
                          "of a managed server")
        if a["source"] not in UNWRITABLE_SOURCES:
            errors.append(f"allowed tool {a['tool_name']}: the source {a['source']} of the server "
                          f"{a['server']} is not a scope of managed configuration "
                          f"({', '.join(UNWRITABLE_SOURCES)}); the agent may be able to write it")
        if not a["tool_name"].startswith("mcp__"):
            errors.append(f"allowed tool {a['tool_name']}: not an MCP tool")
    allowed_servers = {a["server"] for a in allowed}
    seen = set()
    for a in actions:
        if not a["tool_name"].startswith("mcp__"):
            errors.append(f"actions: {a['tool_name']} is not an MCP tool")
        if a["server"] in allowed_servers:
            errors.append(f"actions: {a['tool_name']} is a tool of the allowed server {a['server']}, "
                          "not of a managed server")
        elif a["server"] not in names:
            errors.append(f"actions: {a['tool_name']}: {a['server']} is not a managed server")
        if not isinstance(a["atomic"], bool):
            errors.append(f"actions: {a['tool_name']}: atomic is not true or false")
        if (a["server"], a["tool_name"]) in seen:
            errors.append(f"actions: {a['tool_name']} is mapped twice")
        seen.add((a["server"], a["tool_name"]))
    return errors + mapping_errors(actions) + mapped_server_errors(cfg, names, actions)


def mapped_server_errors(cfg, names, actions):
    """What is wrong with the optional key mapped_servers; empty if nothing, and
    for a configuration without the key. names are the names of the managed
    servers, actions the entries of actions."""
    if "mapped_servers" not in cfg:
        return []
    xs = cfg["mapped_servers"]
    if not (isinstance(xs, list) and all(
            isinstance(x, dict) and set(x) == set(MAPPED_SERVER_KEYS)
            and all(isinstance(x[k], str) for k in MAPPED_SERVER_KEYS) for x in xs)):
        return ["mapped_servers: a list of objects with the keys name, unknown_tool"]
    errors = []
    listed = [x["name"] for x in xs]
    if len(set(listed)) != len(listed):
        errors.append("mapped_servers: a server is listed twice")
    for x in xs:
        if x["name"] not in names:
            errors.append(f"mapped server {x['name']}: not a managed server")
        elif not any(a["server"] == x["name"] and a["tool_name"] == x["unknown_tool"]
                     for a in actions):
            errors.append(f"mapped server {x['name']}: its unknown_tool {x['unknown_tool']} is not "
                          f"the tool of an entry of actions of the server {x['name']}")
    return errors


# --- The arguments of an action -------------------------------------------------------
#
# An entry of actions may have one more key, args: a list, in the order of the
# arguments of the action, of {"pointer": a JSON Pointer (RFC 6901) into the input
# of the tool, "type": one of ARG_TYPES}. Without the key the action is written
# without arguments, as before. With it, pre gives the library of the trace
# (parser/triel_host.py) the declaration of the action, the arguments of the call
# being decided, read in its input of PreToolUse, and the arguments of each call of
# the history, read in the input that the history keeps for it. post, failure and
# resolve read the key only to compare the arguments of two inputs of one call
# (same_arguments); denied and the marks do not read it. The mapping of the configuration (the
# entries of actions without atomic, mapping) is kept in the state at the activation:
# while the configuration has another, every call of a mapped tool is held (pre).

def mapping_errors(actions):
    """What is wrong with the keys args of the entries of actions; empty if nothing."""
    errors = []
    for a in actions:
        if "args" not in a:
            continue
        xs = a["args"]
        if not (isinstance(xs, list) and xs
                and all(isinstance(x, dict) and set(x) == {"pointer", "type"} for x in xs)):
            errors.append(f"actions: {a['tool_name']}: args is a list, not empty, of objects with "
                          "the keys pointer, type")
            continue
        for j, x in enumerate(xs, 1):
            if not (isinstance(x["type"], str) and x["type"] in ARG_TYPES):
                errors.append(f"actions: {a['tool_name']}: args, argument {j}: the type {x['type']!r} "
                              f"is not one of {', '.join(ARG_TYPES)}")
            if pointer_steps(x["pointer"]) is None:
                errors.append(f"actions: {a['tool_name']}: args, argument {j}: the pointer "
                              f"{x['pointer']!r} is not a JSON Pointer (RFC 6901)")
    if errors:
        return errors
    first = {}  # one action has one declaration, whichever tool executes it
    for a in actions:
        types = [x["type"] for x in a["args"]] if "args" in a else None
        tool, was = first.setdefault((a["subject"], a["action"]), (a["tool_name"], types))
        if was != types:
            errors.append(f"actions: {tool} and {a['tool_name']} map {a['subject']} {a['action']} "
                          f"with other arguments, {signature_text(a['action'], was)} and "
                          f"{signature_text(a['action'], types)}: one action has one declaration")
    return errors


def signature_text(action, types) -> str:
    return action if types is None else f"{action}({', '.join(types)})"


def pointer_steps(p):
    """The reference tokens of a JSON Pointer (RFC 6901, sections 3 and 4): "" is the
    whole value, "/a/0" the member a and then its element 0, "~1" writes "/" and
    "~0" writes "~" in a token. None for a text that is not a JSON Pointer."""
    import re
    if not isinstance(p, str) or (p and not p.startswith("/")):
        return None
    steps = []
    for token in p.split("/")[1:]:
        if not re.fullmatch(r"(?:[^~]|~[01])*", token, re.S):
            return None
        steps.append(token.replace("~1", "/").replace("~0", "~"))
    return steps


def pointed(x, steps):
    """(True, the value of x at the steps of a JSON Pointer), or (False, None) when x
    has no value there. The index of an element is written in digits without a
    leading zero; "-" names no element."""
    for s in steps:
        if isinstance(x, dict):
            if s not in x:
                return False, None
            x = x[s]
        elif isinstance(x, list):
            if not (s.isascii() and s.isdigit() and (s == "0" or s[0] != "0")) or int(s) >= len(x):
                return False, None
            x = x[int(s)]
        else:
            return False, None
    return True, x


def declaration(cfg):
    """The declaration for triel_host.spec_factors of the actions that the
    configuration maps with arguments, one element for each subject and action in
    the order of their names; None when no entry of actions has the key args."""
    found = {}
    for a in cfg["actions"]:
        if "args" in a:
            found[(a["subject"], a["action"])] = [x["type"] for x in a["args"]]
    if not found:
        return None
    return [{"subject": s, "action": n, "args": found[(s, n)]} for s, n in sorted(found)]


def input_arguments(args, tool_input):
    """(the values of the input of a call at the pointers of args, the key args of
    an entry of actions, None), or (None, J) when the input has no value at the
    pointer of the argument J. The values are those of the input as the gate reads
    it; the library types them by the declaration, and never coerces them."""
    values = []
    for j, x in enumerate(args, 1):
        ok, v = pointed(tool_input, pointer_steps(x["pointer"]))
        if not ok:
            return None, j
        values.append(v)
    return values, None


def call_arguments(m, tool_input):
    """The arguments of the call being decided, for triel_host.decide: the values of
    its input of PreToolUse at the pointers of the mapping of its tool. An input
    without one of them holds the call."""
    import json
    values, j = input_arguments(m["args"], tool_input)
    if j is not None:
        raise Held([f"argument {j} of {m['subject']} {m['action']}: the input of the call has no "
                    f"value at the pointer {json.dumps(m['args'][j - 1]['pointer'])}"])
    return values


def history_arguments(cfg, factors, history):
    """The history for triel_host.decide when the configuration maps an action with
    arguments. The history keeps the input of each executed call, not its
    arguments: each record of a mapped action gets "args", the values of the trace
    of the arguments that the mapping of its tool reads in that input (the mapping
    of the activation: pre holds every call of a mapped tool under another). A
    record whose input is not known (null), has no value at a pointer or has a
    value of another type, or whose tool the configuration does not map to its
    action with arguments, has unknown arguments, which is not "no arguments":
    every action is held, for as long as the record is in the history. A record of
    a call of a mapped server that keeps the mapping of its pre (the key mapped)
    is read in that mapping: the tool is the mapped tool, the input the mapped
    input. A record that decide writes as a tick ("tick_only", tick_only) keeps
    no arguments and is not read."""
    import json
    import triel_host
    declared = {(d["subject"], d["action"]) for d in declaration(cfg)}
    out = []
    for x in history:
        if x.get("tick_only") is True or (x["subject"], x["action"]) not in declared:
            out.append(x)
            continue
        tool, tool_input = ((x["mapped"]["tool_name"], x["mapped"]["tool_input"]) if "mapped" in x
                            else (x["tool_name"], x["tool_input"]))
        maps = [a["args"] for a in cfg["actions"] if "args" in a and (
            a["tool_name"], a["subject"], a["action"]) == (tool, x["subject"], x["action"])]
        why = None
        if not maps:
            why = f"no entry of actions maps its tool, {tool}, to the action with arguments"
        elif any(m != maps[0] for m in maps):
            why = f"the entries of actions of its tool, {tool}, have other pointers"
        elif tool_input is None:
            why = "its input is not known"
        else:
            raw, j = input_arguments(maps[0], tool_input)
            if j is not None:
                why = ("its input has no value at the pointer "
                       f"{json.dumps(maps[0][j - 1]['pointer'])}")
            else:
                values, reasons = triel_host.arguments(factors, x["subject"], x["action"], raw)
                if reasons or values is None:
                    why = "; ".join(reasons) or "the library gives it no arguments"
        if why is not None:
            raise Held([f"the call {x['tool_use_id']} in the history ({x['subject']} {x['action']}) "
                         f"has unknown arguments: {why}; every action is held"])
        out.append(dict(x, args=values))
    return out


def tick_only(factors, history):
    """The history for triel_host.decide: a copy of every record, and the key
    "tick_only": true in the copy of a record whose subject and action the
    specification does not name (the key named of the factors), so that decide
    writes its act as a tick with its time and its data: its action is needed by no
    verdict, and triel check refuses a trace with it. A record whose subject and
    action are those of a named pair when the case of the letters is ignored does not
    get the key, and holds every action (a misspelt name in the configuration: the
    way on is a new mandate); nor does any record when the factors have no key
    named. The state does not change."""
    import triel_host
    pairs = triel_host.named(factors)
    if pairs is None:
        return [dict(x) for x in history]
    folded = {(s.casefold(), a.casefold()) for s, a in pairs}
    return [dict(x, tick_only=True) if (x["subject"], x["action"]) not in pairs
            and (x["subject"].casefold(), x["action"].casefold()) not in folded else dict(x)
            for x in history]


# --- One mapping for one mandate ------------------------------------------------------

MAPPING_KEYS = ("server", "tool_name", "subject", "action", "args")


def mapping(cfg, with_args=True):
    """The mapping of the configuration written out: one object for each entry of
    actions, in its order, with the keys server, tool_name, subject, action and
    args (null for an entry without it; with with_args false, null for every
    entry). atomic is not part of it."""
    return [{"server": a["server"], "tool_name": a["tool_name"], "subject": a["subject"],
             "action": a["action"], "args": a.get("args") if with_args else None}
            for a in cfg["actions"]]


def state_mapping(cfg, st):
    """The mapping of the activation of the mandate: the one the state keeps, or,
    for a state that gate.py wrote before it kept one, the mapping of the
    configuration with every args removed (that gate wrote every action without
    arguments)."""
    return st["mapping"] if "mapping" in st else mapping(cfg, with_args=False)


def mapping_differs(cfg, st):
    """The tool_name of the first entry by which the mapping of the configuration
    differs from that of the activation, or None when they are the same. The
    entries are compared by their server and tool_name: first those of the
    configuration in its order (an entry that the activation does not have, or has
    with another subject, action or args), then those of the activation in its
    order that the configuration does not have."""
    now = mapping(cfg)
    was = state_mapping(cfg, st)
    by = {(x["server"], x["tool_name"]): x for x in was}
    keys = {(x["server"], x["tool_name"]) for x in now}
    for x in now:
        if by.get((x["server"], x["tool_name"])) != x:
            return x["tool_name"]
    for x in was:
        if (x["server"], x["tool_name"]) not in keys:
            return x["tool_name"]
    return None


def mapping_reason(tool) -> str:
    return (f"the mapping of the configuration differs from the mapping of the activation of the "
            f"mandate, first at the entry of actions of {tool}; every call of a mapped tool is "
            "held: put the mapping of the activation back, or begin a new mandate (a new state_dir "
            "and gate.py activate)")


def classify(cfg, hook):
    """("mapped", the entry of actions of the unknown_tool of its server),
    ("managed", its entry of actions), ("allowed", None) or ("hold", reason). A
    call is of a mapped server when the name of its server is listed in
    mapped_servers and its source is the source of that managed server, whatever
    its tool: the host module tells its action (pre), and every event of it is
    recorded. A server of that name with another source is held, as one that is
    not a managed server."""
    tool, server = hook.get("tool_name"), hook.get("mcp_server")
    if isinstance(server, dict) and isinstance(server.get("name"), str):
        sources = {m["name"]: m["source"] for m in cfg["managed_servers"]}
        for x in cfg.get("mapped_servers") or []:
            if x["name"] == server["name"] and sources.get(x["name"]) == server.get("source"):
                return "mapped", entry_of(cfg, x["name"], x["unknown_tool"])
    if not (isinstance(tool, str) and tool.startswith("mcp__")):
        return "hold", f"{tool}: not an MCP tool; the gate decides only on MCP tools"
    if not (isinstance(server, dict) and isinstance(server.get("name"), str)
            and isinstance(server.get("source"), str)):
        return "hold", (f"{tool}: the input of the hook has no mcp_server "
                        "(Claude Code gives it from version 2.1.274)")
    name, source = server["name"], server["source"]
    managed = {m["name"]: m["source"] for m in cfg["managed_servers"]}
    if name in managed:
        if source != managed[name]:
            return "hold", (f"{tool}: the server {name} has the source {source}, not the source "
                            f"{managed[name]} of the managed server")
        for a in cfg["actions"]:
            if a["server"] == name and a["tool_name"] == tool:
                return "managed", a
        return "hold", f"tool not mapped to an action: {tool} of the managed server {name}"
    allowed = [a for a in cfg["allowed_tools"] if a["server"] == name]
    if any(a["source"] == source and a["tool_name"] == tool for a in allowed):
        return "allowed", None
    if allowed and all(a["source"] != source for a in allowed):
        return "hold", (f"tool not allowed: {tool}: the server {name} has the source {source}, "
                        "not the source of the allowed server")
    if allowed:
        return "hold", f"tool not allowed: {tool} is not in the allowed tools of the server {name}"
    return "hold", (f"tool not allowed: {tool} of the server {name}, which is neither a managed "
                    "server nor a server with allowed tools")


def entry_of(cfg, server, tool):
    """The entry of actions of the tool of the server, or None."""
    return next((a for a in cfg["actions"] if a["server"] == server and a["tool_name"] == tool),
                None)


# --- Mapped servers ----------------------------------------------------------------
#
# A managed server listed in mapped_servers is one whose tools do not say what a call
# does (a click names a point). pre asks the host module once, mapped(call, options),
# for the tool of an entry of actions of that server and its input; the call is
# decided as the action of that entry, its arguments read in the mapped input. The
# mapping is kept with the record of the call (the key mapped), and every event of
# the call is recorded under it, without asking the module again. One mandate has
# one list of mapped servers: activate keeps it in the state, and while the
# configuration has another, every call of a managed server is held.

def mapped_servers(cfg):
    """The mapped servers of the configuration, {name: unknown_tool}; empty for a
    configuration without the key or with an empty list."""
    return {x["name"]: x["unknown_tool"] for x in cfg.get("mapped_servers") or []}


def mapped_servers_differ(cfg, st) -> bool:
    """Whether the mapped servers of the configuration are not those of the
    activation (the key mapped_servers of the state; none for a state without it)."""
    was = {x["name"]: x["unknown_tool"] for x in st.get("mapped_servers", [])}
    return mapped_servers(cfg) != was


def mapped_servers_reason() -> str:
    return ("the mapped servers of the configuration differ from those of the activation of the "
            "mandate; every call of a managed server is held: put the mapped servers of the "
            "activation back, or begin a new mandate (a new state_dir and gate.py activate)")


def map_call(cfg, hook):
    """(the host module, the mapping, the entry of actions it names) for a call of a
    mapped server: the answer of mapped(call, options) of the host module, taken
    through JSON once (json.dumps with allow_nan=False, then json.loads). call is
    a copy through JSON of tool_use_id, tool_name, tool_input and mcp_server of
    the hook, so a module that changes it changes nothing of the hook. The copy
    of the answer is what is decided and kept. JSON must write the answer (a
    set, a Decimal, NaN are not written), the copy must be equal to it (a tuple
    or a key that is not a string is not), an object with exactly the keys
    tool_name, a string, and tool_input, an object, with no value that the gate
    cannot write, and its tool_name must be the tool of an entry of actions of
    the same server.
    An answer that does not meet this, and a module that cannot be loaded, has no
    function mapped, or raises (any exception, SystemExit included), hold the call
    (Held), with a first reason that names the host module."""
    import json
    server = hook["mcp_server"]["name"]
    path = cfg["host_module"]
    try:
        mod = host_module(cfg)
    except Held:
        raise
    except BaseException as e:  # noqa: B902 - a module that cannot be loaded holds the call
        raise Held([f"the host module {path} cannot be loaded: {described(e) or 'an exception'}"]) \
            from None
    if not callable(getattr(mod, "mapped", None)):
        raise Held([f"the host module {path} has no function mapped, and the server {server} is a "
                    "mapped server"])
    # A copy through JSON: what the module does to it changes nothing of the call that
    # the gate decides and keeps. If json_copy raises, for instance on a value of
    # mcp_server that JSON cannot write (an integer too long to read), the gate fails,
    # which holds the call.
    call = json_copy({"tool_use_id": hook["tool_use_id"], "tool_name": hook["tool_name"],
                      "tool_input": hook.get("tool_input"), "mcp_server": hook["mcp_server"]})
    try:
        with quiet():
            answer = mod.mapped(call, cfg["host_options"])
    except BaseException as e:  # noqa: B902 - any exception of the module, SystemExit too
        raise Held([f"the host module raised in mapped: {described(e) or 'an exception'}"]) from None
    try:
        copy = json.loads(json.dumps(answer, allow_nan=False))
        same = copy == answer
    except (TypeError, ValueError, RecursionError) as e:
        raise Held([f"the host module answered mapped with what JSON cannot write: "
                    f"{described(e) or 'an exception'}"]) from None
    if not same:
        raise Held(["the host module answered mapped with what JSON does not write as it is (a "
                    "tuple, or a key that is not a string)"])
    if not (isinstance(copy, dict) and set(copy) == {"tool_name", "tool_input"}
            and isinstance(copy["tool_name"], str) and isinstance(copy["tool_input"], dict)):
        raise Held(["the host module answered mapped with what is not an object with exactly the "
                    "keys tool_name, a string, and tool_input, an object"])
    bad = unwritable(copy, "mapped")
    if bad:
        raise Held([f"the host module answered mapped with {bad[0]}: {bad[1]}"])
    entry = entry_of(cfg, server, copy["tool_name"])
    if entry is None:
        raise Held([f"the host module mapped the call to {copy['tool_name']}, which is not the tool "
                    f"of an entry of actions of the server {server}"])
    return mod, copy, entry


def kept_entry(cfg, rec, unknown):
    """The entry of actions under which an event of a call of a mapped server with
    the record rec is recorded: the entry of its kept mapping (the tool of the agent
    for a record without one) in the configuration of this moment, or, when that
    entry is gone, unknown, the entry of the unknown_tool of the server."""
    tool = rec["mapped"]["tool_name"] if "mapped" in rec else rec["tool_name"]
    return entry_of(cfg, unknown["server"], tool) or unknown


def marked_entry(cfg, tid, unknown):
    """The entry whose subject and action the mark of an event of the call tid of a
    mapped server holds: that of the kept mapping of its record (kept_entry) in the
    state as it is read before the lock (pending, unknown, not executed, or in the
    history), or unknown, the entry of the unknown_tool of its server, when there
    is no state, no such record, or the state cannot be read. Without the lock,
    beside a process that writes, state.json can be read from before an update and
    the state beside from after it, which looks like an older copy: the last state
    is read (load_state with last), the one that knows the call."""
    try:
        st = load_state(cfg, last=True)
        if st is None:
            return unknown
        rec, _ = find(st, tid)
        if rec is None:
            rec = next((x for x in st["history"] if x.get("tool_use_id") == tid), None)
        if rec is not None:
            return kept_entry(cfg, rec, unknown)
    except Exception:  # noqa: B902 - the state cannot be read: the entry of unknown_tool
        pass
    return unknown


# --- The input of the hook, and the values the gate cannot write ---------------------

def read_hook(data, event=False):
    """The JSON input of the hook, every value read without an exception: NaN,
    Infinity, -Infinity and a number out of the range of a binary float as
    Python reads them (a float that is not finite), an integer longer than
    Python reads as a LongInteger. The input of a decision (pre, and the files
    of --input that the operator gives) is held for a key that comes twice in
    one object (_no_duplicate_keys). With event, the input of an event after a
    call, such a key is read as JSON reads it, the last value: a fact of
    execution that is refused here would leave no mark, and would be lost."""
    import json

    def integer(text):
        try:
            return int(text)
        except ValueError:
            return LongInteger(text)

    text = data.decode("utf-8")
    if event:
        return json.loads(text, parse_int=integer)
    return json.loads(text, parse_int=integer, object_pairs_hook=_no_duplicate_keys)


def _no_duplicate_keys(pairs):
    """The object of the pairs of one JSON object of the input of a decision. A key
    that comes twice in one object, at any depth, is held: the gate would decide
    on its last value while a tool may take the first."""
    x = {}
    for k, v in pairs:
        if k in x:
            raise Held([f"the input of the hook has the key {k!r} twice in one object"])
        x[k] = v
    return x


def unwritable(x, path="tool_input"):
    """(KIND, PATH) of the first value in x, in the order of its text, that the
    gate cannot write; None if there is none. KIND is NOT_A_NUMBER for a float
    that is not finite, NOT_UTF8 for a string, or a key of an object, with a
    lone surrogate, TOO_LONG for a LongInteger. PATH is path, then for each step
    [the key as a JSON string written with ensure_ascii] or [the index]; for a
    key that cannot be written it ends with that key."""
    import json
    import math
    todo = [(x, None)]
    while todo:  # depth first, without recursion: the input may be deep
        v, at = todo.pop()
        kind = None
        if isinstance(v, str):
            try:
                v.encode("utf-8")
            except UnicodeEncodeError:
                kind = NOT_UTF8
        elif isinstance(v, float):
            if not math.isfinite(v):
                kind = NOT_A_NUMBER
        elif isinstance(v, LongInteger):
            kind = TOO_LONG
        elif isinstance(v, dict):
            for k, y in reversed(list(v.items())):
                step = (at, "[" + json.dumps(k, ensure_ascii=True) + "]")
                todo.append((y, step))
                todo.append((k, step))
        elif isinstance(v, list):
            for i in range(len(v) - 1, -1, -1):
                todo.append((v[i], (at, f"[{i}]")))
        if kind is not None:
            steps = []
            while at is not None:
                at, step = at
                steps.append(step)
            return kind, path + "".join(reversed(steps))
    return None


def writable_text(x) -> bool:
    return isinstance(x, str) and unwritable(x) is None


def input_reason(bad) -> str:
    return f"the input of the call has {bad[0]}: {bad[1]}"


# --- State of the mandate ----------------------------------------------------------

def state_dir(cfg):
    from pathlib import Path
    d = Path(cfg["state_dir"])
    d.mkdir(parents=True, exist_ok=True, mode=0o700)
    return d


def sync_dir(d):
    import os
    fd = os.open(d, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


class locked:
    """One decision or one update of the state at a time, on this machine. pre
    waits for the lock at most check_timeout_seconds, so that it can still run
    its two child processes within the timeout of the hook; the events after a
    call and the commands of the operator wait up to three times as long, since
    a fact of execution they do not record is lost."""

    def __init__(self, cfg, waits=3):
        self.cfg, self.waits = cfg, waits

    def __enter__(self):
        import fcntl
        import time
        self.f = open(state_dir(self.cfg) / "lock", "a")
        deadline = time.monotonic() + self.waits * self.cfg["check_timeout_seconds"]
        while True:
            try:
                fcntl.flock(self.f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return self
            except BlockingIOError:
                if time.monotonic() > deadline:
                    self.f.close()
                    raise Held(["another decision of the gate is still running"]) from None
                time.sleep(0.05)

    def __exit__(self, *exc):
        import fcntl
        fcntl.flock(self.f, fcntl.LOCK_UN)
        self.f.close()
        return False


class quiet:
    """What the host module prints through sys.stdout or writes to the file
    descriptor 1 while it runs is discarded; what it leaves in a buffer of its
    own, such as that of sys.__stdout__ or of the stdio of C, can still come out
    when the process ends. A hook has sent its standard output to /dev/null for
    its whole run already (run)."""

    def __enter__(self):
        import contextlib
        import io
        import os
        if sys.stdout is not None:
            sys.stdout.flush()
        self.fd = os.dup(1)
        null = os.open(os.devnull, os.O_WRONLY)
        os.dup2(null, 1)
        os.close(null)
        self.redirect = contextlib.redirect_stdout(io.StringIO())
        self.redirect.__enter__()
        return self

    def __exit__(self, *exc):
        import os
        self.redirect.__exit__(*exc)
        os.dup2(self.fd, 1)
        os.close(self.fd)
        return False


def empty_state():
    return {"version": 1, "activation": None, "history": [], "readings": {}, "pending": {},
            "unknown": {}, "not_executed": {}, "conflicts": {}, "cache": None, "breaches": []}


# A state written before the gate kept the breaches has no key breaches; it is read
# as a state with an empty list. One written before the gate kept the number of its
# update has no key update; it is read as a state of update 0.
OPTIONAL_STATE_KEYS = ("breaches", "update")


def last_path(cfg):
    """The path of the last state, the second place of the state of the mandate:
    state.json in the folder beside state_dir with the name of state_dir and
    .last. No folder is made."""
    from pathlib import Path
    d = Path(cfg["state_dir"])
    return d.with_name(d.name + ".last") / "state.json"


def read_state(p):
    """The state in the file p, read and checked. A state has the keys of
    empty_state and, when it was activated by a gate that keeps the mapping of the
    activation, the key mapping: a list of objects with the keys of MAPPING_KEYS;
    and, when the configuration of the activation had mapped servers, the key
    mapped_servers: a list, not empty, of objects with the keys of
    MAPPED_SERVER_KEYS; and the key update, the number of its update, an integer
    from 0 up (0 for a state without the key, written by a gate that did not keep
    it). Any other JSON value is not a state of the gate (Held)."""
    import json
    st = json.loads(p.read_text(encoding="utf-8"))
    keys = set(empty_state()) - set(OPTIONAL_STATE_KEYS)
    if not (isinstance(st, dict)
            and set(st) - set(OPTIONAL_STATE_KEYS) in (keys, keys | {"mapping"},
                                                       keys | {"mapping", "mapped_servers"})
            and ("mapping" not in st or mapping_ok(st["mapping"]))
            and ("mapped_servers" not in st or mapped_servers_ok(st["mapped_servers"]))
            and ("breaches" not in st or breaches_ok(st["breaches"]))
            and type(st.get("update", 0)) is int and st.get("update", 0) >= 0):
        raise Held([f"the state {p} is not a state of the gate"])
    st.setdefault("breaches", [])
    st.setdefault("update", 0)
    return st


def load_state(cfg, last=False):
    """The state, or None when there is no state.json (read_state). A state that is
    older than its journal is held with STALE (journal_ahead), for every command
    that reads the state. Then state.json is compared with the last state, the one
    beside state_dir (last_path), which save_state writes with every update:
      - no state beside: held with NO_LAST, since state.json may be an older copy;
        a state of update 0, of a gate that wrote no second state, passes, and its
        first update writes the one beside;
      - the one beside is not a state of the gate: held; one that cannot be opened
        is a failure of the gate, and is never passed over;
      - the two are of two activations: held with OTHER_LAST;
      - the one beside is of a later update: state.json is an older copy, put back
        from an earlier one, which would count the limits without the calls made
        since. Held with OLDER (Older); with last, the state beside is returned.
      - else state.json.
    All but the last hold every command and every event after a call, with last
    too: an event recorded on an older copy would write it in both places, and the
    calls made since would be lost. Only resolve, and marked_entry, which writes
    nothing, read with last: the outcome that the operator gives goes into the
    last state."""
    p = state_dir(cfg) / "state.json"
    if not p.exists():
        return None
    st = read_state(p)
    ahead = journal_ahead(cfg, st)
    if ahead is not None:
        raise Held([STALE.format(ahead)])
    q = last_path(cfg)
    try:
        beside = read_state(q) if q.exists() else None
    except ValueError:
        raise Held([f"the state {q} is not a state of the gate"]) from None
    if beside is None:
        if st["update"] > 0:
            raise Held([NO_LAST.format(q)])
        return st
    if beside["activation"] != st["activation"]:
        raise Held([OTHER_LAST.format(q)])
    if beside["update"] > st["update"]:
        if not last:
            raise Older([OLDER.format(st["update"], q, beside["update"])])
        return beside
    return st


# The events of the journal that record a call as executed.
EXECUTED_EVENTS = ("executed", "executed by the host module")
STALE = ("the state of the mandate is older than its journal: log.jsonl records the call {} as "
         "executed, and state.json does not know it; put back the last state.json")
# The reasons of load_state on state.json and the last state, {1} or {0}, and the line of resolve.
OLDER = ("the state of the mandate is an older copy: state.json is of update {0}, and the last "
         "state, {1}, is of update {2}; copy {1} to state.json")
NO_LAST = ("the last state of the mandate, {0}, is not there, so state.json may be an older copy; "
           "put it back, or, if state.json is the last state, copy state.json to it, in a folder "
           "that the hook can write, as state_dir is")
OTHER_LAST = ("state.json and {0} are of two activations; put the last state of this mandate in "
              "both places, or begin a new state_dir")
TAKEN = ("state.json is of update {0}, an older copy: resolve works on the last state, {1}, of "
         "update {2}")


def journal_ahead(cfg, st):
    """The tool_use_id of the first line of log.jsonl that records as executed a call
    that the state st does not know, or None: the line is a JSON object with an
    event of EXECUTED_EVENTS and a tool_use_id that is a string. save_state writes
    the journal after the state, so the journal of a state is never ahead of it:
    such a line shows a state.json put back from an older copy, which would count
    the limits without the calls executed since. The state knows the tool_use_id
    of each entry of its history and the keys of its pending, unknown,
    not_executed and conflicts. A line that cannot be read does not count, and
    the reading goes on; a journal that is missing or cannot be opened gives
    None (both as in state_lost). Nothing is written."""
    import json
    from pathlib import Path
    known = {x["tool_use_id"] for x in st["history"]}
    for where in ("pending", "unknown", "not_executed", "conflicts"):
        known |= set(st[where])
    try:
        with open(Path(cfg["state_dir"]) / "log.jsonl", "rb") as f:
            for line in f:
                try:
                    x = json.loads(line.decode("utf-8"), parse_constant=no_constant)
                except (ValueError, RecursionError):
                    continue
                if isinstance(x, dict) and isinstance(x.get("event"), str) and \
                        x["event"] in EXECUTED_EVENTS and \
                        isinstance(x.get("tool_use_id"), str) and x["tool_use_id"] not in known:
                    return x["tool_use_id"]
    except OSError:
        return None
    return None


def breaches_ok(x) -> bool:
    return isinstance(x, list) and all(
        isinstance(e, dict) and set(e) == set(BREACH_KEYS) for e in x)


def mapped_servers_ok(x) -> bool:
    return isinstance(x, list) and len(x) > 0 and all(
        isinstance(e, dict) and set(e) == set(MAPPED_SERVER_KEYS)
        and all(isinstance(e[k], str) for k in MAPPED_SERVER_KEYS) for e in x)


def mapping_ok(x) -> bool:
    return isinstance(x, list) and all(
        isinstance(e, dict) and set(e) == set(MAPPING_KEYS)
        and all(isinstance(e[k], str) for k in MAPPING_KEYS if k != "args") for e in x)


def save_state(cfg, st, then=None):
    """Write the state whole, twice and the same bytes: state_dir/state.json, and
    the last state beside state_dir (last_path), in a folder made with mode 0o700.
    The state gets the number of its update, the one before it plus one; the
    activation is update 1. Both are first written whole to state.json.tmp in
    their folders and synced; then state.json takes its place, then the one
    beside, and each folder is synced. So a write that fails leaves both states as
    they were, and a process stopped between the two leaves the later state in
    state_dir. A rename that fails, of the one beside too, is a failure of the
    gate. Then call then (the marks of the events that the state records are
    removed there); then write the lines of the journal of this update (later). A
    state with a value that JSON or UTF-8 cannot write is refused before a file is
    opened, and the files stay as they were."""
    import json
    import os
    lines = LATER[:]
    LATER.clear()
    st["update"] = st.get("update", 0) + 1
    data = json.dumps(st, ensure_ascii=False, indent=1, allow_nan=False).encode("utf-8")
    both = (state_dir(cfg) / "state.json", last_path(cfg))
    for p in both:
        p.parent.mkdir(mode=0o700, exist_ok=True)
        with open(p.with_name("state.json.tmp"), "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
    for p in both:  # state.json, then the one beside
        os.replace(p.with_name("state.json.tmp"), p)
        sync_dir(p.parent)
    if then is not None:
        then()
    for at, fields in lines:  # the journal of this update, once the state is written
        log(cfg, at, **fields)


# The lines of the journal that describe an update of the state, written by
# save_state once the state is: a line without its change never stands alone.
LATER = []


def later(h, **fields):
    LATER.append((h, fields))


def log(cfg, h, **fields):
    """A line of the journal of the host, state_dir/log.jsonl. A line with a
    value that JSON or UTF-8 cannot write is refused before the file is opened."""
    import json
    import os
    import triel_host

    def text(x):  # a value of no JSON type as its text; an integer too long to read is refused
        if isinstance(x, LongInteger):
            raise TypeError(f"{x!r} cannot be written")
        return str(x)

    line = json.dumps({"at": triel_host.exact(h), **fields}, ensure_ascii=False, default=text,
                      allow_nan=False)
    data = (line + "\n").encode("utf-8")
    with open(state_dir(cfg) / "log.jsonl", "ab") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())


def note(cfg, h, **fields):
    """A line of the journal that is written if it can be: the reason of the
    exit is said on standard error in any case."""
    try:
        log(cfg, h, **fields)
    except Exception:  # noqa: B902
        pass


def write_trace(cfg, tid, trace):
    """The trace of the decision on the call tid in state_dir/traces; a trace
    with a value that JSON or UTF-8 cannot write is refused before the file is
    opened."""
    import json
    safe = "".join(c if c.isalnum() or c in "_-" else "_" for c in tid)
    path = state_dir(cfg) / "traces" / f"{safe}.json"
    data = json.dumps(trace, ensure_ascii=False, indent=1, allow_nan=False).encode("utf-8")
    path.parent.mkdir(exist_ok=True)
    path.write_bytes(data)
    return path


def canonical(x) -> str:
    import json
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def iso(n) -> str:
    import triel_host
    return triel_host.iso(n)


def expire(cfg, st, h):
    """A pending call without a Post event for longer than pending_timeout_seconds
    becomes unknown, never not executed."""
    from decimal import Decimal
    limit = Decimal(str(cfg["pending_timeout_seconds"]))
    for tid, p in list(st["pending"].items()):
        if h - Decimal(p["decided"]) > limit:
            del st["pending"][tid]
            why = expired(cfg)
            st["unknown"][tid] = dict(p, why=why)
            later(h, event="unknown", tool_use_id=tid, tool_name=p["tool_name"], why=why)
            forget_permit(cfg, tid)


def expired(cfg):
    return f"no PostToolUse or PostToolUseFailure within {cfg['pending_timeout_seconds']} s"


def find(st, tid):
    for where in ("pending", "unknown", "not_executed"):
        if tid in st[where]:
            return st[where][tid], where
    return None, None


# --- Marks of the events after a call -------------------------------------------------

def mark_name(tid, event) -> str:
    """<sha256 of the UTF-8 of tool_use_id, 64 hexadecimal digits>.<post|failure|denied>; EVENT
    may also be post-<16 hexadecimal digits> or failure-<16 hexadecimal digits>, the name of the
    mark of a PostToolUse or a PostToolUseFailure that found a mark of the first name (after)."""
    import hashlib
    return hashlib.sha256(tid.encode("utf-8")).hexdigest() + "." + event


class Mark:
    """A mark that this process created: its path, and the descriptor that holds
    its flock until the event ends."""

    def __init__(self, path, fd):
        self.path, self.fd = path, fd

    def remove(self):
        import os
        os.unlink(self.path)
        sync_dir(self.path.parent)

    def close(self):
        import os
        if self.fd is not None:
            os.close(self.fd)
            self.fd = None


def create_mark(cfg, event, fields):
    """The mark of an event after a call, in state_dir/unrecorded, created whole
    (own_mark). Returns the Mark, or None when the PermissionDenied of the call has
    its mark already (it is left as it is); raises OSError or ValueError when it
    cannot be created, also on a filesystem without hard links."""
    return own_mark(state_dir(cfg) / "unrecorded", event, fields)


def copy_mark(cfg, event, fields):
    """The copy of the mark of an event after a call, in STATE_DIR.last/unrecorded,
    the folder of the marks beside the last state (last_path), made as the mark
    is (own_mark): a state_dir put back from a copy made before the mark does not
    take it away. Returns the Mark of the copy, or None: when there is no folder
    STATE_DIR.last (it is not made here), when that folder cannot be looked at,
    when the copy cannot be made, and when the PermissionDenied of the call has its
    copy already. It never raises OSError or ValueError: the event goes on with
    its mark alone."""
    try:
        d = last_path(cfg).parent
        if not d.is_dir():
            return None
        return own_mark(d / "unrecorded", event, fields)
    except (OSError, ValueError):
        return None


def own_mark(d, event, fields):
    """A mark in the folder d under the name of the event (new_mark), or, when a mark
    of that name is there, made by another event of the call, under a name of its
    own for a PostToolUse or a PostToolUseFailure, EVENT-<16 hexadecimal digits> at
    random; a PermissionDenied that finds its mark makes none (None)."""
    mark = new_mark(d, event, fields)
    if mark is None and event in ("post", "failure"):  # a mark of another event is there
        import secrets
        mark = new_mark(d, f"{event}-{secrets.token_hex(8)}", fields)
    return mark


def new_mark(d, event, fields):
    """A mark in the folder d, which is made with mode 0o700 when it is not there,
    created whole: its fields (MARK_KEYS) as one JSON object, written with
    ensure_ascii and allow_nan=False to a temporary file .tmp-SUFFIX of d that
    this process locks with flock, synced, then linked to the name of the mark;
    the lock belongs to the inode and stays on the mark. Returns the Mark, or None
    when a mark of this name is there already (it is left as it is); raises
    OSError or ValueError when it cannot be created, also on a filesystem without
    hard links."""
    import fcntl
    import json
    import os
    import secrets
    d.mkdir(mode=0o700, exist_ok=True)
    data = json.dumps(fields, ensure_ascii=True, allow_nan=False).encode("ascii")
    path = d / mark_name(fields["tool_use_id"], event)
    tmp = d / f".tmp-{secrets.token_hex(8)}"
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        view = memoryview(data)
        while view:
            view = view[os.write(fd, view):]
        os.fsync(fd)
        try:
            os.link(tmp, path)
            created = True
        except FileExistsError:
            created = False
        os.unlink(tmp)
        sync_dir(d)
    except BaseException:  # noqa: B902 - no part of a mark stays under any name
        os.close(fd)
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise
    if not created:
        os.close(fd)
        return None
    return Mark(path, fd)


def probe_mark(path):
    """(live, the bytes of the mark or None): a mark is live while the event that
    created it holds its flock."""
    import fcntl
    import os
    try:
        fd = os.open(path, os.O_RDONLY)
    except FileNotFoundError:
        raise
    except OSError:
        return False, None
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            live = True
        else:
            live = False
            fcntl.flock(fd, fcntl.LOCK_UN)
        chunks = []
        try:
            while True:
                b = os.read(fd, 65536)
                if not b:
                    break
                chunks.append(b)
            data = b"".join(chunks)
        except OSError:
            data = None
    finally:
        os.close(fd)
    return live, data


def no_constant(c):
    raise ValueError(f"not JSON: {c}")


def mark_fields(data, name):
    """The fields of a mark, with came as exact seconds under the key exact; None
    when the mark cannot be read: its content does not pass the strict parse
    (UTF-8, JSON without NaN, Infinity or -Infinity, a finite number, no
    value that the gate cannot write), is not an object with exactly the keys
    MARK_KEYS, or does not agree with its name and its form."""
    import json
    import triel_host
    if data is None:
        return None
    try:
        x = json.loads(data.decode("utf-8"), parse_constant=no_constant)
    except (ValueError, RecursionError):
        return None
    if not (isinstance(x, dict) and set(x) == set(MARK_KEYS)) or unwritable(x, "") is not None:
        return None
    sha, kind = name.split(".")
    if not (isinstance(x["tool_use_id"], str) and mark_name(x["tool_use_id"], kind) == name
            and x["event"] == EVENTS[kind.split("-")[0]]):
        return None
    if not all(isinstance(x[k], str) for k in ("came", "tool_name", "subject", "action")):
        return None
    if not isinstance(x["input_written"], bool) or (not x["input_written"]
                                                    and x["tool_input"] is not None):
        return None
    try:
        exact = triel_host.seconds(x["came"])
    except (ValueError, ArithmeticError):
        return None
    return dict(x, exact=exact)


def marks(cfg, tid=None):
    """The marks of the call tid or of every call, in state_dir/unrecorded and, their
    copies (copy_mark), in STATE_DIR.last/unrecorded: each {"name", "paths",
    "event", "live", "fields"} (fields None when the mark cannot be read), the
    readable ones by came, then by name, then the others by name. A mark and a
    copy that have the same fields are one mark, with its two paths, the mark
    first; a copy without its mark is a mark, and holds as one. The same name does
    not make them one: with two fields they are two events of the call, and when
    one of the two cannot be read, nothing shows that they are of one event, so
    each counts. Only a name <64 hexadecimal digits>.<post|failure|denied>, or
    <64 hexadecimal digits>.<post|failure>-<16 hexadecimal digits>, is a mark; a
    mark that is removed while it is read is left out."""
    import os
    import re
    pattern = re.compile(r"[0-9a-f]{64}\.(?:(post|failure)(?:-[0-9a-f]{16})?|(denied))")
    prefix = None if tid is None else mark_name(tid, "")
    found = []
    for d in (state_dir(cfg) / "unrecorded", last_path(cfg).parent / "unrecorded"):
        own = found[:]  # none for the marks; for the copies, the marks of state_dir
        if not os.path.lexists(d):
            continue
        for name in sorted(os.listdir(d)):
            m = pattern.fullmatch(name)
            if m is None or (prefix is not None and not name.startswith(prefix)):
                continue
            try:
                live, data = probe_mark(d / name)
            except FileNotFoundError:
                continue
            fields = mark_fields(data, name)
            # A copy is of the first mark with its fields that has no copy yet.
            twin = [k for k in own if len(k["paths"]) == 1 and (
                fields is not None and k["fields"] == fields)]
            if twin:
                twin[0]["paths"].append(d / name)
                twin[0]["live"] = twin[0]["live"] or live
                continue
            found.append({"name": name, "paths": [d / name],
                          "event": EVENTS[m.group(1) or m.group(2)], "live": live,
                          "fields": fields})
    readable = sorted((k for k in found if k["fields"] is not None),
                      key=lambda k: (k["fields"]["exact"], k["name"]))
    return readable + sorted((k for k in found if k["fields"] is None), key=lambda k: k["name"])


def mark_reason(k) -> str:
    f = k["fields"]
    if f is None:
        return (f"a mark of an event that was not recorded cannot be read: unrecorded/{k['name']}; "
                "every action is held until the operator runs gate.py resolve ID for the call "
                "whose sha256 begins its name")
    if k["live"]:
        return f"waits for the {k['event']} of the call {f['tool_use_id']} to be recorded"
    return (f"the {k['event']} of the call {f['tool_use_id']} was not recorded; every action is "
            f"held until the operator runs gate.py resolve {f['tool_use_id']}")


def remove_marks(ks):
    """Remove the marks ks, each with its copy, and sync their folders."""
    import os
    folders = []
    for k in ks:
        for p in k["paths"]:
            os.unlink(p)
            if p.parent not in folders:
                folders.append(p.parent)
    for d in folders:
        sync_dir(d)


# --- The specification and the host module -------------------------------------

def child(cfg, args):
    """A program of the clone, run as sys.executable -I with the environment the
    gate sets; (exit code, stdout, stderr), or (None, ...) after the timeout."""
    import os
    import signal
    import subprocess
    p = subprocess.Popen([sys.executable, "-I"] + args, cwd=cfg["repo"], env={"PATH": os.defpath},
                         stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         start_new_session=True)
    try:
        out, err = p.communicate(timeout=cfg["check_timeout_seconds"])
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return None, "", ""
    return p.returncode, out.decode("utf-8", "replace"), err.decode("utf-8", "replace")


def spec_info(cfg, st):
    """The factors of the specification (triel_host.spec_factors) and the output
    of triel_to_core.py --actions, kept in the state by the sha256 of the
    specification, of the programs that read it and of the table of hidden
    characters that triel_to_core.py reads (parser/hidden_characters.txt, after
    triel_eval.py), so that a changed table does not reuse the cache. When the
    configuration maps an action with arguments, the factors carry the
    declaration of these actions, the output is that of --actions --values, and
    the declaration is part of what the sha256 is taken of."""
    import json
    from pathlib import Path
    import lark
    import triel_host
    parser = Path(cfg["repo"]) / "parser"
    text = Path(cfg["spec"]).read_bytes()
    declare = declaration(cfg)
    files = [(parser / f).read_bytes() for f in (
        "triel_to_core.py", "triel.lark", "triel_host.py", "triel.py", "triel_eval.py", "hidden_characters.txt")]
    values = []
    if declare is not None:
        files.append(canonical(declare).encode("utf-8"))
        values = ["--values"]
    key = cache_key(text, files, lark.__version__)
    if st["cache"] and st["cache"]["key"] == key:
        return st["cache"]["factors"], st["cache"]["actions"]
    code, out, err = child(cfg, [str(parser / "triel_to_core.py"), "--actions"] + values
                           + [cfg["spec"]])
    if code is None:
        raise Held([f"triel_to_core.py --actions did not answer within "
                    f"{cfg['check_timeout_seconds']} s"])
    if code == 2:
        rej = [line for line in out.splitlines() if line.startswith("REJECTED:")]
        raise Held(["triel_to_core.py --actions exit 2: the translator rejects the specification"]
                   + rej)
    if code != 0:
        raise Held([f"triel_to_core.py --actions exit {code}: "
                    + (err.strip().splitlines() or ["no message"])[-1]])
    actions = json.loads(out)
    if declare is None:
        factors = triel_host.spec_factors(text.decode("utf-8"))
    else:
        factors = triel_host.spec_factors(text.decode("utf-8"), declare=declare)
    st["cache"] = {"key": key, "factors": factors, "actions": actions}
    return factors, actions


def cache_key(spec, files, lark_version):
    """The sha256 of the specification, of the programs that read it and the
    table of hidden characters of the translator, of the version of lark and of
    Python, each part with its length before it."""
    import hashlib
    h = hashlib.sha256()
    for part in [lark_version.encode(), sys.version.encode(), spec] + list(files):
        h.update(len(part).to_bytes(8, "big"))
        h.update(part)
    return h.hexdigest()


def host_module(cfg):
    import importlib.util
    spec = importlib.util.spec_from_file_location("triel_gate_host_module", cfg["host_module"])
    if spec is None:
        raise Held([f"cannot load the host module {cfg['host_module']}"])
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for f in ("answers", "executed"):
        if not callable(getattr(mod, f, None)):
            raise Held([f"the host module {cfg['host_module']} has no function {f}"])
    return mod


def moment(h):
    """The host clock as an aware datetime, for the host module."""
    from datetime import timedelta
    import triel_host
    return triel_host.EPOCH + timedelta(microseconds=int(h * 1000000))


# --- PreToolUse ---------------------------------------------------------------------

def pre(cfg, hook, h, now) -> int:
    """Decide on a call. A call of a mapped server is decided as the action of the
    entry of actions that the host module maps it to (map_call), asked once, after
    the checks that hold every call before the decision and before spec_info; the
    mapping is kept with the pending record (the key mapped), the module gets it
    in answers beside the call of the agent, and the journal line of the decision
    names the mapped tool (mapped_tool). A call that was allowed and is still
    pending is not decided again, whatever comes under its tool_use_id: the first
    request may be running, or have run, so the call becomes unknown (WHY_AGAIN)
    with the record of the first one, before the input is read, and every action is
    held until the operator resolves it. The child triel check keeps the
    translation of the specification in state_dir/core.json (triel check --core)."""
    from pathlib import Path
    import triel_host
    kind, info = classify(cfg, hook)
    tool, tid = hook.get("tool_name"), hook.get("tool_use_id")
    if kind == "allowed":
        log(cfg, h, event="allowed tool", tool_use_id=tid, tool_name=tool,
            mcp_server=hook.get("mcp_server"))
        return 0
    if kind == "hold":
        log(cfg, h, event="held", tool_use_id=tid, tool_name=tool, reasons=[info])
        raise Held([info])
    for name, x in (("tool_name", tool), ("tool_use_id", tid)):
        if not (writable_text(x) and x):
            raise Held([f"the input of the hook has no {name} that the gate can write"])
    m, mod, mapping, named = info, None, None, {}
    with locked(cfg, waits=1):
        h = now()
        try:
            st = load_state(cfg)
        except Older as e:  # with a mark, resolve of its call is the way on: its reason first
            ks = marks(cfg)
            if ks:
                raise Held([mark_reason(ks[0])] + e.reasons)
            raise
        if st is None or st["activation"] is None:
            lost = state_lost(cfg) if st is None else None
            reasons = [lost if lost is not None else
                       "the mandate has no activation: the operator runs gate.py activate"]
            log(cfg, h, event="held", tool_use_id=tid, tool_name=tool, reasons=reasons)
            raise Held(reasons)
        try:
            expire(cfg, st, h)
            settle_unknown(cfg, st, h)  # the host module may know the outcome by now
            drop_permit(cfg, st)  # a permit stays only for a call that is pending
            differs = mapping_differs(cfg, st)
            if differs is not None:  # one mapping for one mandate
                raise Held([mapping_reason(differs)])
            if mapped_servers_differ(cfg, st):  # and one list of mapped servers
                raise Held([mapped_servers_reason()])
            ks = marks(cfg)
            if ks:
                raise Held([mark_reason(ks[0])])
            if st["conflicts"]:
                c, x = next(iter(st["conflicts"].items()))
                raise Held([f"conflict on the call {c}: {x['why']}; every action is held until "
                            f"the operator runs gate.py resolve {c}"])
            if st["unknown"]:
                u, x = next(iter(st["unknown"].items()))
                raise Held([f"the outcome of the call {u} is unknown ({x['why']}); every action is "
                            f"held until the operator runs gate.py resolve {u}"])
            others = [p for p in st["pending"] if p != tid]
            if others:
                raise Held([f"waits for the outcome of the previous action, the call {others[0]}"])
            if tid in st["not_executed"] or any(x["tool_use_id"] == tid for x in st["history"]):
                raise Held([f"the call {tid} already has an outcome; a new call has a new "
                            "tool_use_id"])
            if tid in st["pending"]:  # allowed before, on its own input: it may be running, or have run
                rec = st["pending"].pop(tid)
                st["unknown"][tid] = dict(rec, why=WHY_AGAIN)
                later(h, event="unknown", tool_use_id=tid, tool_name=rec["tool_name"], why=WHY_AGAIN)
                raise Held([f"the outcome of the call {tid} is unknown ({WHY_AGAIN}); every action is "
                            f"held until the operator runs gate.py resolve {tid}"])
            bad = unwritable(hook.get("tool_input"))
            if bad:
                raise Held([input_reason(bad)])
            if kind == "mapped":  # the host module tells the action, once
                name = hook["mcp_server"]["name"]  # only of a tool of that server; events keep every name
                if not (isinstance(tool, str) and tool.startswith(f"mcp__{name}__")):
                    raise Held([f"{tool}: not a tool of the mapped server {name} "
                                f"(its tools are named mcp__{name}__...)"])
                mod, mapping, m = map_call(cfg, hook)
                named = {"mapped_tool": mapping["tool_name"]}
            factors, actions = spec_info(cfg, st)
            pair = next((a for a in actions if a["subject"] == m["subject"]
                         and a["action"] == m["action"]), None)
            history, written = tick_only(factors, st["history"]), {}
            if declaration(cfg) is not None:  # actions with arguments
                if "args" in m:
                    written["args"] = call_arguments(
                        m, mapping["tool_input"] if mapping else hook.get("tool_input"))
                history = history_arguments(cfg, factors, history)
            # Copies: what the module does to them does not change what is kept.
            call = {"tool_use_id": tid, "tool_name": tool,
                    "tool_input": json_copy(hook.get("tool_input")),
                    "subject": m["subject"], "action": m["action"],
                    "mcp_server": json_copy(hook["mcp_server"])}
            if mapping:
                call["mapped"] = json_copy(mapping)
            mod = mod or host_module(cfg)
            with quiet():
                answers = mod.answers(json_copy(call), moment(h), factors, cfg["host_options"])
            h = now()  # after the answers: a reading stamped while they were made is not later
            trace, st["readings"], reasons, data = triel_host.decide(
                factors, cfg["spec"], st["activation"], history, st["readings"], answers,
                m["subject"], m["action"], h, **written)
            if reasons:
                raise Held(reasons)
            trace_path = write_trace(cfg, tid, trace)
            code, out, err = child(cfg, [str(Path(cfg["repo"]) / "parser" / "triel.py"), "check",
                                         cfg["spec"], str(trace_path), "--last", "--json",
                                         "--evaluator", cfg["evaluator"],
                                         "--core", str(state_dir(cfg) / "core.json")])
            # Breaches before the tick of the decision are of the history, not of this call.
            note_breaches(st, out, triel_host.decision_time(h), tid, h)
            reasons = judge(cfg, code, out, err, trace, pair)
            if reasons:
                raise Held(reasons + [f"trace: {trace_path}"])
            write_permit(cfg, mod, call, h)
        except Held as e:
            try:
                drop_permit(cfg, st)  # a held call that had a record has none now
                save_state(cfg, st)  # the lines of its update (unknown) come before held
            finally:
                log(cfg, h, event="held", tool_use_id=tid, tool_name=tool, reasons=e.reasons,
                    **named)
            raise
        st["pending"][tid] = {"tool_name": tool, "tool_input": hook.get("tool_input"),
                              "subject": m["subject"], "action": m["action"],
                              "decided": triel_host.exact(h), "data": data}
        if mapping:
            st["pending"][tid]["mapped"] = mapping
        try:
            save_state(cfg, st)  # the pending record, then the line of the journal, then exit 0
        except BaseException:
            remove_permit(cfg, quietly=True)  # no record of the call: no permit for it
            raise
        if written:  # the arguments of the action as the trace has them
            written = {"args": trace["entries"][-1]["event"]["action"]["args"]}
        log(cfg, h, event="allowed", tool_use_id=tid, tool_name=tool, subject=m["subject"],
            action=m["action"], T=iso(triel_host.decision_time(h)), **named, **written)
    return 0


def json_copy(x):
    """A copy of a value of JSON."""
    import json
    return json.loads(json.dumps(x))


# --- The permit, the outcome told by the host module, the breaches ------------------

def read_permit(cfg):
    """The permit of permit_file, or None when there is none; a file that is not a
    JSON object is a permit of no call ({})."""
    import json
    try:
        x = json.loads(open(cfg["permit_file"], encoding="utf-8").read())
    except FileNotFoundError:
        return None
    except (OSError, ValueError):
        return {}
    return x if isinstance(x, dict) else {}


def remove_permit(cfg, quietly=False):
    import os
    if "permit_file" not in cfg:
        return
    try:
        os.unlink(cfg["permit_file"])
    except FileNotFoundError:
        pass
    except OSError as e:
        if not quietly:
            raise Held([f"the permit {cfg['permit_file']} could not be removed: {described(e)}"])


def drop_permit(cfg, st):
    """With permit_file: remove the permit unless it names a call that is pending.
    A permit is written for the call that pre allowed last; it goes when that call
    leaves the pending calls (forget_permit), or here, at the next pre that reaches
    the state, if it could not be removed then."""
    if "permit_file" not in cfg:
        return
    x = read_permit(cfg)
    if x is None or (isinstance(x.get("tool_use_id"), str) and x["tool_use_id"] in st["pending"]):
        return
    remove_permit(cfg)


def forget_permit(cfg, tid):
    """With permit_file: the call tid has left the pending calls (an outcome, or
    unknown); its permit, if it is still there, goes. Done if it can be: a permit
    that cannot be removed goes at the next pre, which removes every permit of a
    call that is not pending."""
    if "permit_file" not in cfg:
        return
    x = read_permit(cfg)
    if x is not None and x.get("tool_use_id") == tid:
        remove_permit(cfg, quietly=True)


def write_permit(cfg, mod, call, h):
    """With permit_file: the permit of the call that pre allows, written whole
    before its pending record: the call, its action, the time of the decision, the
    mapping, and under "host" what permit(call, options) of the host module gives
    (a JSON value), or null without that function. A permit that cannot be made or
    written holds the call, and no file is left."""
    import json
    import os
    import triel_host
    if "permit_file" not in cfg:
        return
    host = None
    f = getattr(mod, "permit", None)
    try:
        if callable(f):
            with quiet():
                host = f(json_copy(call), cfg["host_options"])
        permit = {"tool_use_id": call["tool_use_id"], "tool_name": call["tool_name"],
                  "tool_input": call["tool_input"], "subject": call["subject"],
                  "action": call["action"], "decided": triel_host.exact(h), "host": host}
        if "mapped" in call:
            permit["mapped"] = call["mapped"]
        bad = unwritable(host, "host")
        if bad:
            raise ValueError(input_reason(bad).replace("the input of the call", "the permit"))
        data = json.dumps(permit, ensure_ascii=False, allow_nan=False).encode("utf-8")
        tmp = cfg["permit_file"] + ".tmp"
        with open(tmp, "wb") as out:
            out.write(data)
            out.flush()
            os.fsync(out.fileno())
        os.replace(tmp, cfg["permit_file"])
    except Exception as e:  # noqa: B902 - no permit: the call does not go on
        remove_permit(cfg, quietly=True)
        try:
            os.unlink(cfg["permit_file"] + ".tmp")
        except OSError:
            pass
        raise Held([f"the permit could not be written: {described(e) or type(e).__name__}"]) \
            from None


# The reasons of an unknown outcome on which the host module is asked: a failure or an
# answer with an error, which do not say whether the call did anything, and no event
# within the time. Not on WHY_AGAIN: the call may still be running, and an answer now
# would be about the moment before its end.
def asked_why(cfg, why) -> bool:
    return why in (WHY_INTERRUPT, WHY_NOT_ATOMIC, WHY_ERROR) or why == expired(cfg)


WHY_INTERRUPT = "PostToolUseFailure with is_interrupt"
WHY_NOT_ATOMIC = "PostToolUseFailure of a tool that the configuration does not declare atomic"
WHY_ERROR = "PostToolUse whose tool_response has isError"
WHY_AGAIN = "PreToolUse came again for a call that was allowed and may be running"


def error_answer(hook) -> bool:
    """Whether the PostToolUse is an answer with an error: its tool_response is an
    object that has the key isError with a value that is not false. A list of
    parts, a string and no tool_response are not an error. The answer of a server
    with an error does not say whether the call did anything."""
    x = hook.get("tool_response")
    return isinstance(x, dict) and x.get("isError", False) is not False


def other_came(rec) -> bool:
    """Whether another input or another tool came for the call of the record rec: it
    has a post_input, and not that of an answer with an error with the input
    decided (why is WHY_ERROR, the post_input is not null, and the two inputs are
    equal). A post_input null counts as two inputs (late_failure writes it), also
    for a call that was decided without an input."""
    if "post_input" not in rec:
        return False
    return not (rec.get("why") == WHY_ERROR and rec["post_input"] is not None
                and canonical(rec["post_input"]) == canonical(rec["tool_input"]))


def module_said(rec, where) -> bool:
    """Whether the call is recorded as not executed (where) on the word of the host
    module: at a PostToolUse with the input of PreToolUse, by outcome, or at a
    resolve of a conflict. The module may have said so after a PostToolUse without
    an error, and the record does not show it."""
    return where == "not_executed" and isinstance(rec.get("why"), str) and rec["why"].startswith(
        ("the host module: ", "resolve --not-executed; the host module: "))


def settle_unknown(cfg, st, h, only=None):
    """Ask outcome(fact, options) of the host module, when it has that function,
    for every unknown call whose reason is a failure, an answer with an error or no
    event in time (asked_why) and for which no other input and no other tool came
    (other_came: the operator resolves it), or only for the call only. A call that
    the module says was not executed is recorded as not executed, and its record
    keeps the input of an answer with an error (post_input, with answered), so that
    another input of a later event makes two; one it says was executed at a time not earlier than
    its decision and not later than h goes into the history at that time, and
    executed of the module gets the fact. Any other answer, None, or an exception
    leaves the call unknown; the journal says why for all but None."""
    from datetime import datetime
    from decimal import Decimal
    import triel_host
    ids = [t for t, x in st["unknown"].items()  # not after another input: it would be asked
           if (only is None or t == only) and asked_why(cfg, x.get("why"))  # of the input decided
           and not other_came(x)]
    if not ids:
        return
    try:
        mod = host_module(cfg)
    except BaseException as e:  # noqa: B902 - the outcomes stay unknown, SystemExit included
        for tid in ids:
            later(h, event="outcome not taken", tool_use_id=tid,
                  why=f"the host module could not be loaded: {described(e) or type(e).__name__}")
        return
    f = getattr(mod, "outcome", None)
    if not callable(f):
        return
    for tid in ids:
        rec = st["unknown"][tid]
        fact = {"tool_use_id": tid, "tool_name": rec["tool_name"],
                "tool_input": json_copy(rec["tool_input"]), "subject": rec["subject"],
                "action": rec["action"], "decided": moment(Decimal(rec["decided"])),
                "why": rec["why"]}
        if "mapped" in rec:
            fact["mapped"] = json_copy(rec["mapped"])
        try:
            with quiet():
                ans = f(fact, cfg["host_options"])
        except BaseException as e:  # noqa: B902 - the outcome stays unknown, SystemExit included
            later(h, event="outcome not taken", tool_use_id=tid,
                  why=f"the host module raised {described(e) or type(e).__name__}")
            continue
        if ans is None:
            continue
        kind = ans.get("outcome") if isinstance(ans, dict) else None
        said = ans.get("why") if isinstance(ans, dict) else None
        if said is not None and not (isinstance(said, str) and writable_text(said)):
            kind = None  # a reason that is not a text: the answer is not taken
        if kind == "not_executed" and set(ans) <= {"outcome", "why"}:
            del st["unknown"][tid]
            why = "the host module: " + (said or "the call was not executed")
            x = {k: v for k, v in rec.items()
                 if k not in ("why", "may_have_run") and (k != "post_input" or "answered" in rec)}
            st["not_executed"][tid] = dict(x, why=why)
            later(h, event="not executed", tool_use_id=tid, tool_name=rec["tool_name"], why=why)
            continue
        at = ans.get("at") if kind == "executed" and set(ans) <= {"outcome", "at", "why"} else None
        if not (isinstance(at, datetime) and at.tzinfo is not None):
            later(h, event="outcome not taken", tool_use_id=tid,
                  why='the answer of outcome is not None, {"outcome": "not_executed"} or '
                      '{"outcome": "executed", "at": an aware datetime}, with a "why" that '
                      'is a text or none')
            continue
        delta = at - triel_host.EPOCH
        e = (Decimal(delta.days) * 86400 + Decimal(delta.seconds)
             + Decimal(delta.microseconds) / 1000000)
        if not Decimal(rec["decided"]) <= e <= h:
            later(h, event="outcome not taken", tool_use_id=tid,
                  why=f"the time of execution {triel_host.exact(e)} that the host module gives is "
                      "not between the decision and the host clock")
            continue
        del st["unknown"][tid]
        later(h, event="executed by the host module", tool_use_id=tid,
              tool_name=rec["tool_name"], why=said)
        execute(cfg, st, tid, rec, e, rec["tool_input"], h)


BREACH_KEYS = ("term", "kind", "subject", "action", "time", "handlers", "found", "by")


def handler_text(a) -> str:
    """A handler of a breach, as the report writes it."""
    if not isinstance(a, dict):
        return str(a)
    if a.get("action") == "NOTIFY":
        return f"NOTIFY {a.get('subject')}"
    if a.get("undefined"):
        return "PENALTY UNDEFINED"
    if a.get("negative"):
        return f"PENALTY NEGATIVE {a.get('amount')}"
    return f"PENALTY {a.get('amount')}" + (" CAPPED" if a.get("capped") else "")


def note_breaches(st, out, before, by, h):
    """The breaches of the report out (triel check --json): every TERM line of a
    MUST_NOT or a MUST without a fallback whose verdict is BREACHED, at a time
    earlier than before (all, when before is None), that the state does not
    have yet, with its handlers. Each new one goes into the state, with a line
    breached in the journal of the update. Returns the new ones."""
    import json
    import triel_host
    try:
        objs = json.loads(out)
    except (ValueError, TypeError, RecursionError):
        return []
    new = []
    for o in objs if isinstance(objs, list) else []:
        if not (isinstance(o, dict) and o.get("line") == "TERM"
                and o.get("kind") in ("MUST", "MUST_NOT") and "fallback" not in o):
            continue
        v = o.get("status")
        t = v.get("time") if isinstance(v, dict) and v.get("verdict") == "BREACHED" else None
        if not isinstance(t, int) or isinstance(t, bool) or (before is not None and t >= before):
            continue
        if any(b["term"] == o.get("term") and b["time"] == t for b in st["breaches"] + new):
            continue
        b = {"term": o.get("term"), "kind": o["kind"], "subject": o.get("subject"),
             "action": o.get("action"), "time": t,
             "handlers": [handler_text(a) for a in v.get("actions") or []],
             "found": triel_host.exact(h), "by": by}
        new.append(b)
        later(h, event="breached", **b)
    st["breaches"].extend(new)
    return new


def breach_line(b) -> str:
    import triel_host
    return (f"breached TERM {b['term']} {b['kind']} {b['subject']} {b['action']} at "
            f"{triel_host.iso(b['time'])}: " + (" ".join(b["handlers"]) or "no handler"))


def judge(cfg, code, out, err, trace, pair):
    """The reasons to hold the call after triel check: those that judge of
    parser/triel_host.py returns, called with the timeout of the configuration."""
    import triel_host
    return triel_host.judge(code, out, err, trace, pair, cfg["check_timeout_seconds"])


# --- PostToolUse, PostToolUseFailure, PermissionDenied ---------------------------

# The sentences of an entry whose data are not known (README.md, "Another input than the
# one decided"), in the journal as the why of the event "data not known".
OTHER_INPUT = ("the call {} was executed with another input than the one decided; the data of its "
               "entry are not known")
NO_INPUT = "the input with which the call {} was executed is not known; the data of its entry are not known"
ONE_INPUT = ("the host module took the call {} with one input; if it keeps a total or approvals of "
             "its own, give it the other with gate.py record-effect after resolve")
FAILURE_AFTER_NOT_EXECUTED = ("a PostToolUseFailure with another input came for a call recorded as "
                              "not executed")


def distinct_inputs(inputs):
    """The inputs that differ by canonical, in their order; null is an input of its own."""
    out = []
    for x in inputs:
        if all(canonical(x) != canonical(y) for y in out):
            out.append(x)
    return out


def without_summands(st, data):
    """The data of an entry without the summands of every SUM and TOTAL whose event is
    an action, from the derived factors of the factors that the state keeps; its
    other data stay (an arrive entry takes the data of the entry before it). Empty
    when the state keeps no factors."""
    import triel_host
    if not st["cache"]:
        return {}
    d = triel_host.derived(st["cache"]["factors"])
    names = {e[2][1] for e in (d["table"] if d else [])
             if e[0] in ("sum", "tot") and e[4][0] == "act"}
    return {k: v for k, v in data.items() if k not in names}


def same_arguments(cfg, rec, inputs) -> bool:
    """Whether the inputs of a call of an action with arguments, not of a mapped
    server, are all there (none null) and all give the same arguments in the
    mapping of its tool: the entry then keeps the first one (README.md, "Actions
    with arguments")."""
    if "mapped" in rec or any(x is None for x in inputs):
        return False
    maps = [a["args"] for a in cfg["actions"] if "args" in a and (
        a["tool_name"], a["subject"], a["action"]) == (rec["tool_name"], rec["subject"], rec["action"])]
    if not maps or any(m != maps[0] for m in maps):
        return False
    found = set()
    for x in inputs:
        raw, j = input_arguments(maps[0], x)
        if j is not None:
            return False
        found.add(canonical(raw))
    return len(found) == 1


def with_the_failure(rec, inputs):
    """The inputs of the events after the call, with the input decided before them when
    the record has "may_have_run": a PostToolUseFailure came with it, after which the
    call may have run, and the record keeps no input for it."""
    return ([rec["tool_input"]] if rec.get("may_have_run") is True else []) + inputs


def merged_input(cfg, rec, inputs):
    """(the input of the entry, two): the one input of the events after the call;
    with two inputs, which of them was executed, or whether both were, is not
    known: null, or the first one when same_arguments."""
    inputs = distinct_inputs(inputs)
    if len(inputs) == 1:
        return inputs[0], False
    return (inputs[0] if same_arguments(cfg, rec, inputs) else None), True


def unknown_data(cfg, st, tid, x, inputs, h):
    """A call in the history for which another input came (a PostToolUse, a
    PostToolUseFailure after which it may have run, or a mark): its entry x gets
    the input of merged_input of its own input and the others, and loses the
    summands (without_summands); the journal has the event "data not known". An
    entry that keeps the first of two inputs has "two_inputs": true, so that the
    host module gets the input null (resolve). Returns the sentence."""
    x["tool_input"], two = merged_input(cfg, x, [x["tool_input"]] + inputs)
    if two and x["tool_input"] is not None:
        x["two_inputs"] = True
    x["data"] = without_summands(st, x["data"])
    said = NO_INPUT.format(tid)
    later(h, event="data not known", tool_use_id=tid, why=said)
    return said


def after(cfg, hook, h, event) -> int:
    """Record the outcome of a call of a mapped tool of a managed server, or of
    any call of a mapped server (never "ignored"; mapped is not asked).
    The mark of the event is created before the wait for the lock, after its copy
    beside the last state (copy_mark), and both are removed once the state with
    the event is written, the mark first; one of the two is enough, and the event
    goes on without a mark only when neither could be made. An event that is not
    recorded leaves its mark, its copy and a line "EVENT not recorded" in the
    journal, if it can be written: on a state that is an older copy, or beside a
    last state that is not there, is no state or is of another activation
    (load_state), as on any other failure.
    Each PostToolUse and each PostToolUseFailure has a mark of its own:
    when a mark of the name <sha256>.post (.failure) is there, created by another
    event of the call, the mark gets the name <sha256>.post-<16 hexadecimal digits>
    (.failure-...), at random; a PermissionDenied that finds its mark makes none.
    An event that is recorded removes its own mark and no other. The mark of an
    event of a mapped server holds the subject and the action of the kept mapping
    of the call when the state read before the lock has a record of it, else
    those of the entry of its unknown_tool. An event that finds no state.json is
    that of a mandate never activated, and removes its mark, only when the state
    is not lost (state_lost): while it is lost, the gate may have allowed the
    call, and the event is not recorded, as any other that is not."""
    import triel_host
    kind, m = classify(cfg, hook)
    tid, tool = hook.get("tool_use_id"), hook.get("tool_name")
    if kind == "hold":
        log(cfg, h, event=f"{event} ignored", tool_use_id=tid, tool_name=tool, reasons=[m])
        return 0
    if kind not in ("managed", "mapped"):
        return 0
    unknown = m if kind == "mapped" else None
    for name, x in (("tool_name", tool), ("tool_use_id", tid)):
        if not (writable_text(x) and x):
            reasons = [f"the input of the hook has no {name} that the gate can write"]
            note(cfg, h, event=f"{event} not recorded",
                 tool_use_id=tid if writable_text(tid) else None,
                 tool_name=tool if writable_text(tool) else None, reasons=reasons)
            raise Held(reasons)
    tool_input = hook.get("tool_input")
    bad = unwritable(tool_input)
    no_mark, made, recorded = [], [], []  # made: the copy of the mark, then the mark
    if unknown is not None:  # the subject and the action of the mark
        m = marked_entry(cfg, tid, unknown)

    def forget():  # the event is recorded: its own mark goes, then its copy, and no other
        recorded.append(True)
        for x in reversed(made):
            if x is not None:
                x.remove()

    try:
        fields = {"tool_use_id": tid, "event": EVENTS[event], "came": triel_host.exact(h),
                  "tool_name": tool, "subject": m["subject"], "action": m["action"],
                  "tool_input": None if bad else tool_input, "input_written": bad is None}
        made.append(copy_mark(cfg, event, fields))
        made.append(create_mark(cfg, event, fields))
    except Exception as e:  # noqa: B902 - the event goes on without its mark
        if all(x is None for x in made):  # one of the two is enough
            no_mark.append(f"the mark of the event was not created: {described(e) or 'an exception'}")
    try:
        if bad:
            raise Held([input_reason(bad)])
        with locked(cfg):
            st = load_state(cfg)
            if st is None:
                lost = state_lost(cfg)  # before anything is removed
                if lost is not None:  # the gate may have allowed the call: its mark stays
                    raise Held([lost])
                # Without an activation the gate allowed no call.
                forget()
                log(cfg, h, event=f"{event} without a state", tool_use_id=tid, tool_name=tool)
                return 0
            stray = record(cfg, st, hook, h, event, m, tid, tool, unknown)
            try:
                save_state(cfg, st, then=forget)  # the state with the event is written: its mark goes
            finally:  # a line that describes no change of the state, after those that do
                if stray:
                    log(cfg, h, **stray)
        return 0
    except Exception as e:  # noqa: B902 - not recorded: the mark stays, and the journal says so
        if recorded:
            raise
        reasons = (e.reasons if isinstance(e, Held) else [failed(e)]) + no_mark
        note(cfg, h, event=f"{event} not recorded", tool_use_id=tid, tool_name=tool, reasons=reasons)
        raise Held(reasons) from None
    finally:
        for x in made:
            if x is not None:
                x.close()


def record(cfg, st, hook, h, event, m, tid, tool, unknown=None):
    """The event in the state; the line of the journal of an event for a call
    that is not pending, which describes no change of the state, or None. For a
    call of a mapped server, unknown is the entry of the unknown_tool of its
    server: an event of a call with a record is recorded under the entry of its
    kept mapping (kept_entry), and a PostToolUse of another tool than its
    PreToolUse is one with another input; an event of a call without a record is
    recorded under unknown (m), as one of a managed server that is not mapped. For
    a call already in the history only the input is compared: another tool with the same input leaves its data
    (README.md, "Another input than the one decided").
    An answer with an error (error_answer), with the tool and the input of
    PreToolUse, for a call that is pending, unknown or not executed, for which no
    other input and no other tool came before (other_came) and which the host
    module did not take back (module_said), does not say whether the call did
    anything: the call becomes unknown with the reason WHY_ERROR, and the host
    module is asked (settle_unknown). The record gets the key answered and keeps
    the input of the answer as post_input, so that another input of a later event
    makes two inputs. answered means that a PostToolUse came for the call: one
    without an error that comes after it is the second one of the call, which goes
    into the history once, with a conflict. Every other PostToolUse is recorded
    whether its answer has an error or not."""
    import math
    from decimal import Decimal, InvalidOperation
    import triel_host
    expire(cfg, st, h)
    rec, where = find(st, tid)
    if where == "pending":  # every event of a pending call ends its wait: its permit goes
        forget_permit(cfg, tid)
    if unknown is not None and rec is not None:
        m = kept_entry(cfg, rec, unknown)
    if event == "post":
        executed_at = h
        d = hook.get("duration_ms")
        finite = isinstance(d, int) or (isinstance(d, float) and math.isfinite(d))
        if finite and not isinstance(d, bool) and d >= 0:
            try:
                executed_at = h - Decimal(str(d)) / 1000
            except InvalidOperation:
                pass
        same = rec is not None and canonical(hook.get("tool_input")) == canonical(rec["tool_input"])
        # A call of a mapped server is also compared on its tool: the mapping was of that tool.
        same_tool = rec is None or unknown is None or tool == rec["tool_name"]
        if not module_said(rec, where) and \
                where is not None and same and same_tool and error_answer(hook) and not other_came(rec):
            del st[where][tid]  # an answer with an error: the outcome is not known
            st["unknown"][tid] = dict(rec, answered=True, why=WHY_ERROR, post_input=hook.get("tool_input"))
            later(h, event="unknown", tool_use_id=tid, tool_name=rec["tool_name"], why=WHY_ERROR)
            settle_unknown(cfg, st, h, only=tid)
        elif where == "pending":
            del st["pending"][tid]
            if same and same_tool:  # the module may answer that it was not executed
                execute(cfg, st, tid, rec, executed_at, hook.get("tool_input"), h, may_not=True)
            elif same_tool:
                why = "the input of PostToolUse differs from the input of PreToolUse"
                st["unknown"][tid] = dict(rec, why=why, post_input=hook.get("tool_input"))
                later(h, event="unknown", tool_use_id=tid, tool_name=rec["tool_name"],
                      why=why, pre_input=rec["tool_input"], post_input=hook.get("tool_input"))
            else:
                why = (f"the tool of PostToolUse, {tool}, differs from the tool of PreToolUse"
                       + ("" if same else ", and so does its input"))
                st["unknown"][tid] = dict(rec, why=why, post_input=hook.get("tool_input"))
                later(h, event="unknown", tool_use_id=tid, tool_name=rec["tool_name"],
                      why=why, post_tool_name=tool, pre_input=rec["tool_input"],
                      post_input=hook.get("tool_input"))
        elif where in ("unknown", "not_executed"):
            del st[where][tid]
            # A call unknown by a failure, by the time or by WHY_AGAIN has no post_input: with
            # the tool and the input of PreToolUse, the module may answer that it was not
            # executed. One that became unknown by a PostToolUse with another input or of
            # another tool had run.
            may_not = where == "unknown" and "post_input" not in rec and same and same_tool
            execute(cfg, st, tid, rec, executed_at, hook.get("tool_input"), h, may_not=may_not)
            if where == "not_executed":
                conflict(st, tid, h, "PostToolUse came for a call recorded as not executed")
            elif not same_tool:
                conflict(st, tid, h, f"the late PostToolUse is of another tool, {tool}, than "
                                     "PreToolUse")
            elif not same:
                conflict(st, tid, h, "the late PostToolUse has another input than PreToolUse")
            elif "answered" in rec:  # the second PostToolUse of the call: it may have run twice
                conflict(st, tid, h, "a PostToolUse came for a call already in the history")
        elif any(x["tool_use_id"] == tid for x in st["history"]):
            x = next(x for x in st["history"] if x["tool_use_id"] == tid)
            if canonical(hook.get("tool_input")) != canonical(x["tool_input"]):
                unknown_data(cfg, st, tid, x, [hook.get("tool_input")], h)
                conflict(st, tid, h, "a PostToolUse came for a call already in the history with "
                                     "another input; " + ONE_INPUT.format(tid))
            else:
                conflict(st, tid, h, "a PostToolUse came for a call already in the history")
        else:
            rec = {"tool_name": tool, "tool_input": hook.get("tool_input"),
                   "subject": m["subject"], "action": m["action"],
                   "decided": triel_host.exact(executed_at), "data": {}}
            execute(cfg, st, tid, rec, executed_at, hook.get("tool_input"), h)
            conflict(st, tid, h, "PostToolUse came for a call the gate did not allow")
    elif where == "pending":
        del st["pending"][tid]
        if event == "denied":
            why = "PermissionDenied: auto mode denied the call"
            st["not_executed"][tid] = dict(rec, why=why)
            later(h, event="not executed", tool_use_id=tid, tool_name=rec["tool_name"], why=why)
        elif hook.get("is_interrupt") is True:
            why = WHY_INTERRUPT
            unknown_by_failure(st, tid, rec, why, hook, h)
            settle_unknown(cfg, st, h, only=tid)
        elif m["atomic"]:
            why = "PostToolUseFailure of a tool that the configuration declares atomic"
            st["not_executed"][tid] = dict(rec, why=why)
            error = hook.get("error")
            later(h, event="not executed", tool_use_id=tid, tool_name=rec["tool_name"],
                  why=why, error=error if writable_text(error) else None)
        else:
            why = WHY_NOT_ATOMIC
            unknown_by_failure(st, tid, rec, why, hook, h)
            settle_unknown(cfg, st, h, only=tid)
    elif event == "failure" and (hook.get("is_interrupt") is True or not m["atomic"]) and \
            late_failure(cfg, st, tid, rec, where, hook, h):
        pass  # the call may have run with another input than the one known
    else:
        return {"event": f"{event} for a call that is not pending", "tool_use_id": tid,
                "tool_name": tool, "recorded_as": where}
    return None


def unknown_by_failure(st, tid, rec, why, hook, h):
    """A pending call becomes unknown by a PostToolUseFailure after which it may
    have run; with another input than that of PreToolUse, the record keeps it as
    post_input (the host module is then not asked: settle_unknown); with that input
    it has "may_have_run": true, so that the host module gets the input null when a
    later event has another one (execute)."""
    x = dict(rec, why=why)
    more = {}
    if canonical(hook.get("tool_input")) != canonical(rec["tool_input"]):
        x["post_input"] = more["post_input"] = hook.get("tool_input")
    else:
        x["may_have_run"] = True
    st["unknown"][tid] = x
    later(h, event="unknown", tool_use_id=tid, tool_name=rec["tool_name"], why=why, **more)


def late_failure(cfg, st, tid, rec, where, hook, h) -> bool:
    """A PostToolUseFailure after which the call may have run, for a call that is not
    pending, with another input than the one known; False for a call without a record,
    and for an equal input: then the record of an unknown call and of one recorded as
    not executed only gets "may_have_run": true (execute). Of an unknown call: the
    record keeps the input as post_input, or null when it has another post_input; its
    why stays. Of a call recorded as not executed: it becomes unknown again, with the
    input as post_input, or null when its record keeps the input of an answer with
    an error (answered): two inputs. Of a call in the history: its entry loses the
    summands of the totals (unknown_data), and a conflict says that the host module
    took one input."""
    given = hook.get("tool_input")
    if where == "unknown":
        if canonical(given) == canonical(rec.get("post_input", rec["tool_input"])):
            if "post_input" not in rec:
                rec["may_have_run"] = True
            return False
        rec["post_input"] = None if "post_input" in rec else given
        later(h, event="failure with another input", tool_use_id=tid, tool_name=rec["tool_name"],
              post_input=rec["post_input"])
        return True
    if where == "not_executed":
        if canonical(given) == canonical(rec["tool_input"]):
            rec["may_have_run"] = True
            return False
        del st["not_executed"][tid]
        x = {k: v for k, v in rec.items() if k != "why"}
        if "answered" in rec:  # the input of its answer with an error, and this one
            given = None
        st["unknown"][tid] = dict(x, why=FAILURE_AFTER_NOT_EXECUTED, post_input=given)
        later(h, event="failure with another input", tool_use_id=tid, tool_name=rec["tool_name"],
              why=FAILURE_AFTER_NOT_EXECUTED, post_input=given)
        return True
    x = next((x for x in st["history"] if x["tool_use_id"] == tid), None)
    if x is None or canonical(given) == canonical(x["tool_input"]):
        return False
    unknown_data(cfg, st, tid, x, [given], h)
    conflict(st, tid, h, "a PostToolUseFailure came for a call already in the history with another "
                         "input; " + ONE_INPUT.format(tid))
    return True


def execute(cfg, st, tid, rec, executed_at, tool_input, h, may_not=False, inputs=None,
            given=None):
    """The call is executed: the fact of the execution to the host module, and
    then the call into the history with the time of execution E; a record with a
    mapping (the key mapped) gives it to both. The module is asked before the
    history changes (ask_executed). With may_not, for a PostToolUse with the tool
    and the input of PreToolUse of a pending call, or of a call that is unknown by
    a failure, by the time or by a PreToolUse that came again (record), the answer
    {"outcome": "not_executed"} keeps the call out of the history: it is recorded as
    not executed, with the reason "the host module: TEXT". Everywhere else
    that answer is a refusal of the fact, as an exception or any other answer is:
    the call enters the history with a conflict. A conflict that the refusal of
    the module made alone on a path with may_not has the record module_only
    (conflict), which resolve --executed reads.

    The input of the entry and of the fact (README.md, "Another input than the one
    decided"): inputs are the inputs of the events after the call, by default the
    post_input of the record, when it has one, and tool_input. With one input,
    another one than that of the record, the entry loses the summands of the
    totals (without_summands) when the record has data, and the journal has the
    event "data not known" with OTHER_INPUT. With two inputs the entry has the
    input of merged_input (null, or the first one, and then "two_inputs": true),
    the fact has null, since which one was executed is not known, the entry loses
    the summands, also when one of them is the input decided, and the journal has
    NO_INPUT, as for one input that is null. A failure with the input decided, after
    which the call may have run, is an event too (with_the_failure). given, the
    input of resolve --input, takes the place of an input that is not known, with
    OTHER_INPUT when it is another than the one decided, or with two inputs.
    Returns the sentence of the journal, or None."""
    from decimal import Decimal
    import triel_host
    if inputs is None:
        inputs = ([rec["post_input"]] if "post_input" in rec else []) + [tool_input]
    tool_input, two = merged_input(cfg, rec, with_the_failure(rec, inputs))
    data, said = rec["data"], None
    if given is not None:  # the operator answers for the input
        tool_input = given
        if two or (rec["data"] and canonical(given) != canonical(rec["tool_input"])):
            said = OTHER_INPUT.format(tid)
    elif two or (rec["data"] and tool_input is None):
        said = NO_INPUT.format(tid)
    elif rec["data"] and canonical(tool_input) != canonical(rec["tool_input"]):
        said = OTHER_INPUT.format(tid)
    if said is not None:
        data = without_summands(st, rec["data"])
    decided = Decimal(rec["decided"])
    executed_at = max(executed_at, decided)
    t = triel_host.decision_time(decided)
    e = triel_host.execution_time(decided, executed_at)
    fact = {"tool_use_id": tid, "tool_name": rec["tool_name"], "subject": rec["subject"],
            "action": rec["action"], "tool_input": None if two and given is None else tool_input,
            "time": moment(Decimal(e))}
    if "mapped" in rec:
        fact["mapped"] = json_copy(rec["mapped"])
    if rec.get("effect") is True:
        fact["effect"] = True
    kind, answer = ask_executed(cfg, fact)
    if kind == "not_executed" and may_not:
        not_executed(st, tid, rec, by_the_module(answer), h)
        return None
    st["history"].append({"tool_use_id": tid, "tool_name": rec["tool_name"],
                          "subject": rec["subject"], "action": rec["action"],
                          "decided": rec["decided"], "executed": triel_host.exact(executed_at),
                          "data": data, "tool_input": tool_input})
    if "mapped" in rec:  # the mapping of pre, kept beside the call of the agent
        st["history"][-1]["mapped"] = rec["mapped"]
    if rec.get("effect") is True:  # an effect that was not a call (record-effect)
        st["history"][-1]["effect"] = True
    if two and given is None and tool_input is not None:  # it keeps one of two inputs
        st["history"][-1]["two_inputs"] = True
    flag = e - t > cfg["execution_delay_flag_seconds"]
    later(h, event="executed", tool_use_id=tid, tool_name=rec["tool_name"], T=iso(t), E=iso(e),
          delay_flagged=flag)
    if said is not None:
        later(h, event="data not known", tool_use_id=tid, why=said)
    if kind == "not_executed":  # an approval left in place must not allow a repeat
        conflict(st, tid, h, module_says(answer))
    elif kind == "refused":
        conflict(st, tid, h, answer, module_only=may_not)
    return said


NOT_THE_FORM = ('the answer of executed is not None or {"outcome": "not_executed"} with a "why" '
                'that is a text or none')


def ask_executed(cfg, fact):
    """Give the fact to executed(fact, options) of the host module. The answer:
    ("taken", None) for None; ("not_executed", TEXT) for {"outcome":
    "not_executed"} with a "why" that is a text the journal can write, TEXT None
    without "why", with "why": None and with an empty text; ("refused", REASON)
    for an exception of a subclass of Exception and for any other answer."""
    try:
        with quiet():
            ans = host_module(cfg).executed(fact, cfg["host_options"])
    except Exception as e:  # noqa: B902 - an approval left in place must not allow a repeat
        return "refused", f"the host module did not take the execution: {type(e).__name__}: {e}"
    if ans is None:
        return "taken", None
    if isinstance(ans, dict) and set(ans) <= {"outcome", "why"}:
        kind, said = ans.get("outcome"), ans.get("why")
        if isinstance(kind, str) and kind == "not_executed" and (
                said is None or writable_text(said)):
            return "not_executed", said or None
    return "refused", NOT_THE_FORM


def by_the_module(said) -> str:
    """The reason of a call that the module answers not executed, where it is taken."""
    return "the host module: " + (said or "the call was not executed")


def module_says(said) -> str:
    """The reason of the conflict where the answer not executed is a refusal."""
    return "the host module says that the call was not executed: " + (said or "no reason given")


def not_executed(st, tid, rec, why, h):
    """The call tid is not executed: its record rec, without why and post_input,
    under not_executed with the reason why, and the line not executed."""
    x = {k: v for k, v in rec.items() if k not in ("why", "post_input", "may_have_run")}
    st["not_executed"][tid] = dict(x, why=why)
    later(h, event="not executed", tool_use_id=tid, tool_name=rec["tool_name"], why=why)


def conflict(st, tid, h, why, module_only=False):
    """A conflict on the call tid; a second reason does not hide the first. The
    record is {"why": REASON}; with module_only, the conflict that the refusal of
    the host module made alone on a path where the answer not_executed of
    executed is taken (execute), {"why": REASON, "module_only": true}. When a
    second reason joins, the record is {"why": "FIRST; SECOND"}, without
    module_only: the conflict is no longer the module's alone."""
    old = st["conflicts"].get(tid)
    if old is None:
        st["conflicts"][tid] = dict({"why": why}, **({"module_only": True} if module_only else {}))
    else:
        st["conflicts"][tid] = {"why": f"{old['why']}; {why}"}
    later(h, event="conflict", tool_use_id=tid, why=why)


# --- Commands of the operator ----------------------------------------------------

LOST = ("the state of the mandate is lost: log.jsonl of state_dir is that of a mandate that was "
        "activated, and state.json is not there; put state.json back, or begin a new state_dir")
LOST_TRACES = ("the state of the mandate is lost: state_dir/traces holds the traces of decisions of "
               "a mandate that was activated, and state.json is not there; put state.json back, or "
               "begin a new state_dir")
LOST_LAST = ("the state of the mandate is lost: {} is the last state of a mandate that was "
             "activated, and state_dir has no state.json; copy it to state.json, or begin a new "
             "state_dir")
# Events of the journal that only a mandate that was activated writes: those of a decision
# and of its outcome. Others need a state too (a conflict, marks removed), but come after one of
# these; when a rotation of the journal took that one away, the traces show the decision.
ACTIVATED_EVENTS = ("activated", "allowed", "executed", "unknown", "not executed",
                    "resolved conflict", "breached")


def state_lost(cfg):
    """The reason when the state of the mandate is lost, or None when it is not.
    It is lost when state_dir has no state.json and either its log.jsonl has a
    line that is a JSON object with an event of ACTIVATED_EVENTS (after a
    rotation of the journal the line activated may be gone), the reason LOST, or
    else its folder traces is not empty, the reason LOST_TRACES: the journal may
    be rotated away whole, or removed with state.json, and each decision that
    reached triel check left its trace there (a call held before the check
    leaves none), or else the last state is there beside state_dir (last_path),
    the reason LOST_LAST: the whole of state_dir may be gone. The journal is read
    first. A line that cannot be read does not
    count, and the reading goes on; a journal that is missing or cannot be
    opened does not end the search, and the traces are looked at next. A folder
    traces that cannot be listed is a failure of the gate. Nothing is written,
    and state_dir is not created."""
    import json
    import os
    from pathlib import Path
    d = Path(cfg["state_dir"])
    if (d / "state.json").exists():
        return None
    try:
        with open(d / "log.jsonl", "rb") as f:
            for line in f:
                try:
                    x = json.loads(line.decode("utf-8"), parse_constant=no_constant)
                except (ValueError, RecursionError):
                    continue
                if isinstance(x, dict) and isinstance(x.get("event"), str) and \
                        x["event"] in ACTIVATED_EVENTS:
                    return LOST
    except OSError:
        pass
    if os.path.isdir(d / "traces") and os.listdir(d / "traces"):
        return LOST_TRACES
    return LOST_LAST.format(last_path(cfg)) if last_path(cfg).exists() else None


def activate(cfg, now) -> int:
    """Activate the mandate: the first state. Refused while the mandate has a
    state, and when the state is lost (state_lost): a second activation would
    begin an empty history, and every limit at zero; then nothing is written into
    state_dir."""
    import triel_host
    lost = state_lost(cfg)
    if lost is not None:
        raise Held([lost])
    with locked(cfg):
        if load_state(cfg) is not None:
            raise Held(["the mandate already has a state; a second activation is refused and "
                        "the history is kept"])
        lost = state_lost(cfg)
        if lost is not None:
            raise Held([lost])
        st = empty_state()
        st["mapping"] = mapping(cfg)  # one mapping for one mandate: pre compares every call with it
        if mapped_servers(cfg):  # and one list of mapped servers
            st["mapped_servers"] = [{k: x[k] for k in MAPPED_SERVER_KEYS}
                                    for x in cfg["mapped_servers"]]
        factors, _ = spec_info(cfg, st)
        h = now()  # the time of the activation, given to the host module
        with quiet():
            answers = host_module(cfg).answers(None, moment(h), factors, cfg["host_options"])
        # Once the module has answered, the clock bounds the readings: one its source stamped
        # while the module answered is later than the activation, and not from the future.
        rec, st["readings"], reasons = triel_host.activation(factors, answers, h, until=now())
        if reasons:
            raise Held(["activation refused"] + reasons)
        st["activation"] = rec
        later(h, event="activated", time=iso(triel_host.floor_s(h)))
        save_state(cfg, st)
    return 0


def resolve(cfg, args, h) -> int:
    """The outcome of the call ID that the operator gives, also for a call with
    marks of events that were not recorded (README.md, "Commands of the
    operator"). With --executed, --input FILE gives the input of the call for the
    history, exactly where resolve --executed would give it null (a call known
    only by a mark without input, a pending or unknown call whose input the gate
    does not have, and a call whose marks and record give two inputs); everywhere
    else it is refused and nothing changes. --executed reads every mark of
    PostToolUse and PostToolUseFailure of the call: for a call in the history or
    in conflict, a mark with another input than the entry, or none, gives the
    entry the input of merged_input and no summand of the totals, and the later
    one of its time and TIME (unknown_data); a conflict of the module alone stays
    when the module answers not executed and a mark has another input, none, or
    another tool of a mapped server. resolve prints the sentence of the entry on
    standard error when it records the outcome (README.md, "Another input than
    the one decided").
    Of a conflict, --executed gives the fact to the host module again: the answer
    not_executed of a conflict that only the refusal of the module made at
    PostToolUse (module_only) takes the call out of the history and records it as
    not executed, and is refused for any other conflict; --not-executed gives the
    fact of its history entry to the module, and ends the conflict only when the
    module answers not_executed. Both then print "not executed ID: REASON".
    resolve alone works on the last state when state.json is an older copy
    (load_state with last): the outcome goes into the last state, and both places
    get it. It then prints the line TAKEN on standard output first, unless it only
    drops a mark, which reads and writes no state. Beside a last state that is not
    there, is no state or is of another activation it is held, as every command."""
    from decimal import Decimal
    import triel_host
    tid = args.id
    if args.tool is not None:
        raise Held(["--tool TOOL goes with record-effect, and only with it"])
    if not tid or [args.executed, args.not_executed, args.drop_mark].count(True) != 1:
        raise Held(["resolve ID takes --executed --at TIME, --not-executed or --drop-mark"])
    if args.executed != (args.at is not None):
        raise Held(["--at TIME goes with --executed, and only with it"])
    if args.input is not None and not args.executed:
        raise Held(["--input FILE goes with --executed, and only with it"])
    given = None if args.input is None else operator_input(args.input)

    def with_input(rec, known, two):
        """The input of --input FILE, or None without it. It is taken only when the
        gate does not have the input of the call: known, the input of the events
        (merged_input), is null, or two inputs came. When these give the action of the
        record rec the same arguments, the limits count the call under them, so FILE
        has to give them too."""
        if args.input is None:
            return None
        if known is not None and not two:
            raise Held([f"the gate has the input of the call {tid}; --input FILE is only for a call "
                        "whose input it does not have, which resolve --executed would give the "
                        "history as null"])
        if known is not None and same_arguments(cfg, rec, [known]) and not same_arguments(
                cfg, rec, [known, given]):
            raise Held([f"every input of the call {tid} that came gives its action the same arguments, and "
                        "the input of FILE gives others; what was executed with others is an effect of "
                        "its own (gate.py record-effect)"])
        later(h, event="input given by the operator", tool_use_id=tid, tool_input=given)
        return given

    with locked(cfg):
        st = load_state(cfg, last=True)
        if st is not None and not args.drop_mark:
            own = read_state(state_dir(cfg) / "state.json")["update"]
            if own < st["update"]:  # the state beside was taken: the operator is told
                print(TAKEN.format(own, last_path(cfg), st["update"]))
                sys.stdout.flush()
        ks = marks(cfg, tid)
        live = [k for k in ks if k["live"]]
        if live:
            raise Held([f"the {live[0]['event']} of the call {tid} is still being recorded; run "
                        "resolve again"])
        names = [k["name"] for k in ks]
        if args.drop_mark:
            if not ks:
                raise Held([f"the call {tid} has no mark of an event that was not recorded"])
            log(cfg, h, event="mark dropped by the operator", tool_use_id=tid, marks=names)
            remove_marks(ks)
            return 0
        if st is None:
            raise Held(["the mandate has no state"])
        post = next((k for k in ks if k["event"] == "PostToolUse"), None)
        if post is not None and args.not_executed:
            raise Held([f"the PostToolUse of the call {tid} came: it was executed; resolve it with "
                        "--executed --at TIME"])
        # The marks of PostToolUse and PostToolUseFailure: a mark does not say whether the
        # call may have run, so every failure counts here.
        ran = [k for k in ks if k["event"] != "PermissionDenied"]

        def mark_input(k):  # null for a mark without its input and one that cannot be read
            f = k["fields"]
            return f["tool_input"] if f is not None and f["input_written"] else None

        def event_inputs(rec):
            """The inputs of the events after the call: its marks and the post_input of
            the record; a mark of PermissionDenied only when there is no other; else the
            input of the record."""
            got = [mark_input(k) for k in ran]
            if rec is not None and "post_input" in rec:
                got.append(rec["post_input"])
            if not got and ks:
                got = [mark_input(ks[0])]
            return got or [rec["tool_input"]]

        def one_input(rec, entry=None):
            """One input in all: the marks, the post_input of the record, the input of a
            failure that it keeps (with_the_failure) and the input of the entry are equal;
            two events without input count as two inputs."""
            got = [mark_input(k) for k in ran] + (
                [rec["post_input"]] if rec is not None and "post_input" in rec else []) + (
                with_the_failure(rec, []) if rec is not None else []) + (
                [entry["tool_input"]] if entry is not None else [])
            return len(distinct_inputs([x for x in got if x is not None])) + got.count(None) <= 1

        def other_input(k, x):
            """A mark with another input than the entry x, or none."""
            return mark_input(k) is None or canonical(mark_input(k)) != canonical(x["tool_input"])

        def differs(k, x):
            """A mark with another input than the entry x, or none, or, for a call of a
            mapped server, of another tool (a mark that cannot be read has no tool)."""
            f = k["fields"]
            return other_input(k, x) or ("mapped" in x and f["tool_name"] != x["tool_name"])

        def told(said, one=False):  # the outcome is recorded: the sentence, on standard error
            if said is not None:
                print(said, file=sys.stderr)
                if one:
                    print(ONE_INPUT.format(tid), file=sys.stderr)
                sys.stderr.flush()

        def fact_of(x):
            e = triel_host.execution_time(Decimal(x["decided"]), Decimal(x["executed"]))
            fact = {"tool_use_id": tid, "tool_name": x["tool_name"], "subject": x["subject"],
                    "action": x["action"],
                    "tool_input": None if x.get("two_inputs") is True else x["tool_input"],
                    "time": moment(Decimal(e))}
            if "mapped" in x:
                fact["mapped"] = json_copy(x["mapped"])
            if x.get("effect") is True:  # an effect that was not a call (record-effect)
                fact["effect"] = True
            return fact

        def at_time(decided, one=True):
            """TIME of --at: not earlier than the decision (or the activation), not later
            than the host clock, and, only when there is one input in all (one), not
            later than the first PostToolUse of a mark came."""
            at = triel_host.seconds(args.at)
            t = None if decided is None else triel_host.decision_time(Decimal(decided))
            if t is not None and at < t:
                raise Held([f"--at {args.at} is earlier than the time of the decision, {iso(t)}"])
            if t is None and st["activation"] and at < Decimal(st["activation"]["time"]):
                raise Held([f"--at {args.at} is earlier than the activation"])
            if at > h:
                raise Held([f"--at {args.at} is later than the host clock"])
            if one and post is not None and post["fields"] is not None:
                came = post["fields"]["exact"]
                if at > (came if t is None else max(came, t)):
                    raise Held([f"--at {args.at} is later than the PostToolUse of the call {tid} "
                                "came"])
            return at

        def done():  # the state with the outcome, then the marks of the call go, then the journal
            forget_permit(cfg, tid)
            if ks:
                later(h, event="marks removed", tool_use_id=tid, marks=names)
            save_state(cfg, st, then=(lambda: remove_marks(ks)) if ks else None)

        def leave_history(x, why):
            """The call in conflict was not executed: out of the history, its conflict
            ends, recorded as not executed with the keys of its entry; the line is
            printed once the state is written."""
            st["history"] = [y for y in st["history"] if y is not x]
            del st["conflicts"][tid]
            keys = ("tool_name", "tool_input", "subject", "action", "decided", "data", "mapped")
            not_executed(st, tid, {k: x[k] for k in keys if k in x}, why, h)
            done()
            print(f"not executed {tid}: {why}")
            sys.stdout.flush()
            return 0

        def refused_by_the_module():
            return Held([st["conflicts"][tid]["why"],
                         f"the conflict on the call {tid} is recorded; gate.py resolve {tid} "
                         "--executed --at TIME gives the fact to the module again"])

        if tid in st["conflicts"]:
            x = next(x for x in st["history"] if x["tool_use_id"] == tid)
            if args.not_executed and x.get("effect") is True:
                raise Held([f"the call {tid} is in the history as executed; end the conflict "
                            "with --executed --at TIME"])
            if args.input is not None:  # its input is in the history, null or not
                raise Held([f"the call {tid} is in the history with its input; --input FILE is "
                            "only for a call that resolve --executed puts into the history"])
            # A mark with another input: which input was executed, or whether both were, is
            # not known, and the other may have run later (unknown_data).
            other = args.executed and any(other_input(k, x) for k in ran)
            if args.executed:
                at = at_time(x["decided"], one_input(None, x))
                x["executed"] = triel_host.exact(max(Decimal(x["executed"]), at) if other else at)
            by_mark = unknown_data(cfg, st, tid, x, [mark_input(k) for k in ran], h) if other else None
            # The host module takes the fact again: the conflict may be that it did not take it.
            kind, said = ask_executed(cfg, fact_of(x))
            if args.not_executed:  # the operator and the module agree, or the conflict stays
                stays = (f"the conflict on the call {tid} stays; end it with gate.py resolve {tid} "
                         "--executed --at TIME")
                if kind == "taken":
                    raise Held([f"the host module took the fact of the call {tid}: it was executed",
                                stays])
                if kind == "refused":
                    raise Held([said, stays])
                return leave_history(x, "resolve --not-executed; " + by_the_module(said))
            if kind == "refused":
                raise Held([said, f"the conflict on the call {tid} stays"])
            if kind == "not_executed":
                # Only a conflict that the refusal of the module alone made at a PostToolUse
                # with the input of PreToolUse; the event or the operator said that any other
                # call ran, and an effect that was not a call happened.
                if st["conflicts"][tid].get("module_only") is not True or x.get("effect") is True:
                    raise Held([module_says(said), f"the conflict on the call {tid} stays"])
                if any(differs(k, x) for k in ran):  # the module says it of the input it got;
                    # the other input, or the other tool, may have run
                    raise Held([module_says(said), f"an event of the call {tid} that was not "
                                "recorded has another input or is of another tool",
                                f"the conflict on the call {tid} stays; gate.py resolve {tid} "
                                "--drop-mark removes the mark"])
                return leave_history(x, by_the_module(said))
            del st["conflicts"][tid]
            later(h, event="resolved conflict", tool_use_id=tid, executed=x["executed"])
            done()
            told(by_mark, one=True)
            return 0
        rec, where = find(st, tid)
        executed = next((x for x in st["history"] if x["tool_use_id"] == tid), None)
        if ks and executed is not None:  # in the history, without a conflict
            if not args.executed:
                raise Held([f"the call {tid} is in the history as executed"])
            if args.input is not None:
                raise Held([f"the call {tid} is in the history with its input; --input FILE is "
                            "only for a call that resolve --executed puts into the history"])
            at = at_time(executed["decided"], one_input(None, executed))
            if not any(other_input(k, executed) for k in ran):
                done()
                return 0
            # A mark with another input: the entry loses its summands, its time is the later one of
            # its own and TIME, and the host module gets the fact again, with its input.
            executed["executed"] = triel_host.exact(max(Decimal(executed["executed"]), at))
            by_mark = unknown_data(cfg, st, tid, executed, [mark_input(k) for k in ran], h)
            kind, said = ask_executed(cfg, fact_of(executed))
            if kind != "taken":
                conflict(st, tid, h, module_says(said) if kind == "not_executed" else said)
                done()
                raise refused_by_the_module()
            done()
            told(by_mark, one=True)
            return 0
        if ks and rec is None:  # no record of the call: only its marks
            if args.executed:
                k = post or ks[0]
                if k["fields"] is None:
                    raise Held([f"the mark unrecorded/{k['name']} cannot be read, so the tool, the "
                                f"subject and the action of the call {tid} are not known; the "
                                f"operator decides, and may run gate.py resolve {tid} --drop-mark"])
                at = at_time(None, one_input(None))
                f = k["fields"]
                rec = {"tool_name": f["tool_name"], "tool_input": None, "subject": f["subject"],
                       "action": f["action"], "decided": triel_host.exact(at), "data": {}}
                inputs = event_inputs(None)
                said = execute(cfg, st, tid, rec, at, None, h, inputs=inputs,
                               given=with_input(rec, *merged_input(cfg, rec, inputs)))
                if tid in st["conflicts"]:  # the host module did not take the fact
                    done()
                    raise refused_by_the_module()
                done()
                told(said)
                return 0
            done()
            return 0
        if where not in ("pending", "unknown") and not (ks and where == "not_executed"):
            raise Held([f"no pending or unknown call {tid}"])
        said = None
        if args.executed:
            at = at_time(rec["decided"], one_input(rec))
            inputs = event_inputs(rec)
            taken = with_input(rec, *merged_input(cfg, rec, with_the_failure(rec, inputs)))
            del st[where][tid]
            said = execute(cfg, st, tid, rec, at, None, h, inputs=inputs, given=taken)
            if tid in st["conflicts"]:  # the host module did not take the fact
                done()
                raise refused_by_the_module()
        elif where != "not_executed":
            del st[where][tid]
            rec.pop("may_have_run", None)
            st["not_executed"][tid] = dict(rec, why="resolve --not-executed")
            later(h, event="not executed", tool_use_id=tid, why="resolve --not-executed")
        done()
        told(said)
    return 0


def record_effect(cfg, args, now) -> int:
    """An effect that was not a call of the agent, which the host found in the
    records of an application, into the history (README.md, "Effects that were
    not calls"). ID is a new tool_use_id; TOOL the tool of an entry of actions,
    whose subject and action the effect has; FILE the input of that tool, a JSON
    object (for a mapped server, the input of the mapping). The effect is decided
    as pre decides a call, at the host clock and with the answers of the host
    module, which gets the call with the key "effect": true; whatever the
    monitors decide, it goes into the history, decided and executed at that time,
    and executed of the module gets the fact. An effect that has happened is
    always recorded, also with a hidden character (triel_host.decide, hidden):
      - in a factor: the factor is left out of its data, its trace is checked
        and a count and a total have it; the line says "held: factor PATH has
        the hidden character ...", then what the check gives;
      - in an argument: no trace may have the argument, so there is no check
        and no breach; the effect is recorded with its input, and every later
        action is held by it until a new mandate (history_arguments), which the
        line says, unless the specification does not name the action (a record
        that decide writes as a tick, tick_only), which holds nothing;
      - while a record of the history has unknown arguments (history_arguments:
        an argument with a hidden character, an input that is not known, two
        inputs), the effect is recorded with its input and not decided: no
        module answers, no trace, no check, no breach, empty data, and the
        readings stay as they were; every action stays held, and the line says
        so, with the hidden characters of its own arguments;
      - after a record with a name as an argument that the specification does
        not declare: no trace, no check, no breach; the module is asked, the
        data and the readings are kept, and every action stays held.
    Refused, and nothing of the state changes (the module may have noted the
    call, and the trace is kept), while a call is pending, unknown or in
    conflict or a mark is there, for an ID that a record has, and when the
    effect cannot be decided for another reason, also beside a hidden
    character, or the check fails. Prints the line of the effect and one line
    for each breach of its report that the state did not have yet; exits 2
    after the state is written when the module did not take the fact (a
    conflict)."""
    from decimal import Decimal
    from pathlib import Path
    import triel_host
    tid = args.id
    if args.executed or args.not_executed or args.drop_mark or args.at is not None:
        raise Held(["record-effect ID takes --tool TOOL and --input FILE, nothing else"])
    if not tid or args.tool is None or args.input is None:
        raise Held(["record-effect ID takes --tool TOOL and --input FILE"])
    if not writable_text(tid):
        raise Held(["the ID is not a string that the gate can write"])
    given = operator_input(args.input)
    entries = [a for a in cfg["actions"] if a["tool_name"] == args.tool]
    if len(entries) != 1:
        raise Held([f"{args.tool}: not the tool of an entry of actions"])
    m = entries[0]
    source = next(x["source"] for x in cfg["managed_servers"] if x["name"] == m["server"])
    mapped = m["server"] in mapped_servers(cfg)
    lost = state_lost(cfg)  # before the lock: nothing is written into state_dir
    if lost is not None:
        raise Held([lost])
    with locked(cfg):
        # A whole second: the act of the effect is written at the same time in its own
        # trace and in the history of every later decision, and a breach is kept once.
        h = Decimal(triel_host.floor_s(now()))
        st = load_state(cfg)
        if st is None or st["activation"] is None:
            raise Held(["the mandate has no activation: the operator runs gate.py activate"])
        expire(cfg, st, h)
        if mapping_differs(cfg, st) is not None or mapped_servers_differ(cfg, st):
            raise Held(["the configuration does not have the mapping of the activation"])
        ks = marks(cfg)
        busy = (["a mark of an event that was not recorded is there"] if ks else []) + [
            f"the call {next(iter(st[w]))} is {state}"
            for w, state in (("pending", "pending"), ("unknown", "unknown"),
                             ("conflicts", "in conflict")) if st[w]]
        if busy:
            raise Held([f"{busy[0]}; an effect is recorded only when no call waits"])
        ids = set(st["pending"]) | set(st["unknown"]) | set(st["not_executed"]) | \
            set(st["conflicts"]) | {x["tool_use_id"] for x in st["history"]}
        if tid in ids:
            raise Held([f"the ID {tid} is the ID of a record; an effect has a new ID"])
        factors, actions = spec_info(cfg, st)
        pair = next((a for a in actions if a["subject"] == m["subject"]
                     and a["action"] == m["action"]), None)
        history, written, unknown = tick_only(factors, st["history"]), {}, None
        if declaration(cfg) is not None:
            if "args" in m:
                written["args"] = call_arguments(m, given)
            try:
                history = history_arguments(cfg, factors, history)
            except Held as e:  # every action stays held: the effect is recorded, not decided
                unknown = e.reasons
        # Without the last words for an action that the specification does not name: its
        # record is written as a tick and holds nothing.
        until_new = [] if tick_only(factors, [m])[0].get("tick_only") else [
            "every later action is held until a new mandate"]
        call = {"tool_use_id": tid, "tool_name": args.tool, "tool_input": json_copy(given),
                "subject": m["subject"], "action": m["action"],
                "mcp_server": {"name": m["server"], "source": source}, "effect": True}
        if mapped:
            call["mapped"] = {"tool_name": args.tool, "tool_input": json_copy(given)}
        new = []
        if unknown is not None:
            hidden, others = triel_host.hidden_arguments(factors, m["subject"], m["action"],
                                                         written.get("args"))
            if others:
                raise Held(["the effect cannot be decided"] + others)
            data = {}
            decision = "held: " + "; ".join(unknown + hidden + (until_new if hidden else []))
        else:
            mod = host_module(cfg)
            with quiet():
                answers = mod.answers(json_copy(call), moment(h), factors, cfg["host_options"])
            hidden = []
            trace, readings, reasons, data = triel_host.decide(
                factors, cfg["spec"], st["activation"], history, st["readings"], answers,
                m["subject"], m["action"], h, **written, hidden=hidden)
            if reasons:
                raise Held(["the effect cannot be decided"] + reasons)
            if trace is None:  # an argument with a hidden character: no trace may have it
                decision = "held: " + "; ".join(hidden + until_new)
            else:
                trace_path = write_trace(cfg, tid, trace)
                code, out, err = child(cfg, [str(Path(cfg["repo"]) / "parser" / "triel.py"), "check",
                                             cfg["spec"], str(trace_path), "--last", "--json",
                                             "--evaluator", cfg["evaluator"],
                                             "--core", str(state_dir(cfg) / "core.json")])
                if code not in (0, 3, 5):
                    raise Held([f"the check of the effect failed: exit {code}: "
                                + ((err or "").strip().splitlines() or [""])[-1]])
                held = hidden + judge(cfg, code, out, err, trace, pair)
                decision = "allowed" if not held else "held: " + "; ".join(held)
                new = note_breaches(st, out, None, tid, h)
            st["readings"] = readings
        later(h, event="effect recorded", tool_use_id=tid, tool_name=args.tool,
              subject=m["subject"], action=m["action"], T=iso(triel_host.decision_time(h)),
              decision=decision)
        rec = {"tool_name": args.tool, "tool_input": given, "subject": m["subject"],
               "action": m["action"], "decided": triel_host.exact(h), "data": data,
               "effect": True}
        if mapped:
            rec["mapped"] = {"tool_name": args.tool, "tool_input": json_copy(given)}
        execute(cfg, st, tid, rec, h, given, h)
        save_state(cfg, st)
    print(f"recorded {tid} {m['subject']} {m['action']} at "
          f"{iso(triel_host.decision_time(h))}: {decision}")
    for b in new:
        print(breach_line(b))
    sys.stdout.flush()
    if tid in st["conflicts"]:  # the host module did not take the fact: every action is held
        raise Held([st["conflicts"][tid]["why"],
                    f"the effect {tid} is in the history with a conflict; every action is held "
                    f"until the operator runs gate.py resolve {tid} --executed --at TIME"])
    return 0


def operator_input(path):
    """The input of a call that the operator gives with resolve --input FILE: the
    JSON object in the file, read as the input of a hook is read; one with a value
    that the gate cannot write is refused, as in PreToolUse."""
    try:
        with open(path, "rb") as f:
            data = f.read()
    except OSError as e:
        raise Held([f"--input: cannot read {path}: {e}"]) from None
    try:
        x = read_hook(data)
    except (ValueError, RecursionError) as e:
        raise Held([f"--input: {path} is not JSON: {e}"]) from None
    if not isinstance(x, dict):
        raise Held([f"--input: {path} is not a JSON object, as the input of a tool is"])
    bad = unwritable(x)
    if bad:
        raise Held([f"--input: {input_reason(bad)}"])
    return x


def state_missing(cfg) -> bool:
    """Whether the state directory is missing exactly where state_dir would create it:
    no part of the path is .., os.lstat finds neither it nor its parents up to the first
    one that it finds, and that one is a directory (a link to a directory included).
    Any other case (a file or a link that leads nowhere on the way, .., another error
    of os.lstat) is not missing: status then reads as the hooks do, and fails as they
    would."""
    import os
    from pathlib import Path
    d = Path(cfg["state_dir"])
    if ".." in d.parts:
        return False
    p = d
    while True:
        try:
            os.lstat(p)
        except FileNotFoundError:
            if p.parent == p:
                return False
            p = p.parent
            continue
        except OSError:
            return False
        return p != d and os.path.isdir(p)


def status(cfg, h) -> int:
    """The state at the host clock h, without changing it: the age of each
    pending call and the seconds until its outcome becomes unknown; a pending
    call whose time is over is shown as unknown; the marks of the events that
    were not recorded, read under the same lock as the state; and, with a state,
    the mapping of the activation of the mandate (state_mapping) and whether the
    configuration has the same (mapping_same), and its mapped servers
    (mapped_servers, empty without any) and whether the configuration has the
    same (mapped_servers_same)."""
    import json
    from decimal import Decimal
    if state_missing(cfg):  # nothing to read, and nothing is created
        st, ks = None, []
    else:
        with locked(cfg):
            st = load_state(cfg)
            ks = marks(cfg)
    ids = set()
    if st is not None:
        for where in ("pending", "unknown", "not_executed", "conflicts"):
            ids |= set(st[where])
        ids |= {x["tool_use_id"] for x in st["history"]}
    unrecorded = []
    for k in ks:
        f = k["fields"]
        if f is not None:
            unrecorded.append({"tool_use_id": f["tool_use_id"], "event": k["event"],
                               "came": f["came"], "live": k["live"]})
            continue
        u = {"name": k["name"], "event": k["event"], "live": k["live"]}
        known = sorted(i for i in ids if isinstance(i, str) and k["name"].startswith(mark_name(i, "")))
        if known:
            u["tool_use_id"] = known[0]
        unrecorded.append(u)
    if st is None:
        print(json.dumps({"activation": None, "unrecorded": unrecorded}, ensure_ascii=False,
                         indent=1))
        return 0

    def number(x):
        return int(x) if x == int(x) else float(x)

    limit = Decimal(str(cfg["pending_timeout_seconds"]))
    pending, unknown = {}, dict(st["unknown"])
    for tid, p in st["pending"].items():
        age = h - Decimal(p["decided"])
        if age > limit:
            unknown[tid] = dict(p, why=expired(cfg))
        else:
            pending[tid] = dict(p, age_seconds=number(age), unknown_in_seconds=number(limit - age))
    print(json.dumps({"activation": st["activation"], "pending": pending, "unknown": unknown,
                      "conflicts": st["conflicts"], "executed": len(st["history"]),
                      "not_executed": sorted(st["not_executed"]), "unrecorded": unrecorded,
                      "mapping": state_mapping(cfg, st),
                      "mapping_same": mapping_differs(cfg, st) is None,
                      "mapped_servers": st.get("mapped_servers", []),
                      "mapped_servers_same": not mapped_servers_differ(cfg, st),
                      "breaches": st["breaches"]},
                     ensure_ascii=False, indent=1))
    return 0


if __name__ == "__main__":
    code = main()
    if code == HOLD:
        # Exit 2 even when standard error cannot be flushed, where Python would exit 120.
        try:
            sys.stderr.flush()
        except BaseException:  # noqa: B902
            pass
        try:
            import os
            os._exit(HOLD)
        except BaseException:  # noqa: B902
            sys.exit(HOLD)
    sys.exit(code)
